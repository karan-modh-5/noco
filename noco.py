#!/usr/bin/env python3
"""noco: no co-channel overlap.  Wi-Fi scanning, 5 GHz channel planning and coverage maps.

  noco --scan      scan here and append to wifi_networks.csv
  noco --plan      recommend channel and width per AP (channel_plan.csv, overlap_report.csv)
  noco --topology  build the coverage map (topology_map.html)

Each mode has its own options:  noco --scan --help, noco --plan --help, ...
The mode flag comes first.  Without one, noco scans, as wifi_scanner.py did.

Typical run
  noco --scan --location loc-1        (repeat at every location)
  noco --plan --ssid Office --channels 36-64,149-165
  noco --topology --ssid Office --floorplan office.png

Vendor names use oui.csv next to the script or .exe.  --plan and --topology
read an optional ap_inventory.csv (bssid, ap_name, max_width).  Nothing is ever
changed on an access point.
"""

from __future__ import annotations

import argparse
import base64
import csv
import ctypes
import fnmatch
import io
import itertools
import json
import locale
import math
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from collections import defaultdict
from dataclasses import dataclass, field
from datetime import datetime
from itertools import combinations
from pathlib import Path
from statistics import median
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple


# ==========================================================================
# SCAN
# ==========================================================================

#!/usr/bin/env python3



DEFAULT_CSV = "wifi_networks.csv"

CSV_FIELDS: Sequence[str] = (
    "timestamp",
    "location",
    "ssid",
    "hidden",
    "bssid",
    "vendor",
    "signal_percent",
    "signal_dbm",
    "channel",
    "frequency_mhz",
    "band",
    "radio_type",
    "max_rate_mbps",
    "security",
    "encryption",
    "network_type",
    "interface",
    # appended for channel planning (blank when the backend cannot supply them)
    "channel_width_mhz",
    "center_freq_mhz",
    "station_count",
    "channel_util_percent",
    "signal_source",
)

# Older releases wrote these layouts; prepare_csv() migrates them in place.
LEGACY_CSV_HEADERS: Sequence[Sequence[str]] = (
    tuple(CSV_FIELDS[:-5]),  # layout with 'vendor', before channel width/load
    (
        "timestamp",
        "location",
        "ssid",
        "hidden",
        "bssid",
        "signal_percent",
        "signal_dbm",
        "channel",
        "frequency_mhz",
        "band",
        "radio_type",
        "max_rate_mbps",
        "security",
        "encryption",
        "network_type",
        "interface",
    ),
)
_LEGACY_CSV_HEADER_TUPLES = tuple(tuple(header) for header in LEGACY_CSV_HEADERS)

NMCLI_FIELDS = (
    "SSID,BSSID,CHAN,FREQ,RATE,SIGNAL,BARS,SECURITY,WPA-FLAGS,RSN-FLAGS,DEVICE"
)

AIRPORT_PATH = (
    "/System/Library/PrivateFrameworks/Apple80211.framework/"
    "Versions/Current/Resources/airport"
)

# (record key, table header, alignment, display width cap; None = uncapped)
TABLE_COLUMNS: Sequence[tuple] = (
    ("ssid", "SSID", "left", 28),
    ("bssid", "BSSID", "left", 17),
    ("vendor", "VENDOR", "left", 24),
    ("signal_percent", "SIG%", "right", 5),
    ("signal_dbm", "dBm", "right", 5),
    ("channel", "CH", "right", 4),
    ("frequency_mhz", "MHz", "right", 6),
    ("band", "BAND", "left", 8),
    ("security", "SECURITY", "left", 20),
    ("encryption", "CIPHER", "left", 12),
    ("radio_type", "RADIO", "left", 10),
    ("max_rate_mbps", "RATE", "right", 6),
)


class ScanError(RuntimeError):
    """Raised when a scan cannot produce any records."""


# --------------------------------------------------------------------------
# small helpers
# --------------------------------------------------------------------------


def _run(cmd: Sequence[str], timeout: float = 45.0) -> subprocess.CompletedProcess:
    try:
        return subprocess.run(
            list(cmd), stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout
        )
    except subprocess.TimeoutExpired as exc:
        raise ScanError(f"{cmd[0]} timed out after {timeout:.0f}s") from exc
    except OSError as exc:
        raise ScanError(f"cannot run {cmd[0]}: {exc}") from exc


def _decode(raw: bytes) -> str:
    if not raw:
        return ""
    for enc in ("utf-8", locale.getpreferredencoding(False), "cp437"):
        try:
            return raw.decode(enc)
        except (UnicodeDecodeError, LookupError):
            continue
    return raw.decode("latin-1", errors="replace")


def _first_int(text: Optional[str]) -> Optional[int]:
    m = re.search(r"-?\d+", text or "")
    return int(m.group()) if m else None


def _first_float(text: Optional[str]) -> Optional[float]:
    m = re.search(r"-?\d+(?:\.\d+)?", text or "")
    return float(m.group()) if m else None


def _band_from_channel(channel: int) -> str:
    if channel < 1:
        return ""
    if channel <= 14:
        return "2.4 GHz"
    if 32 <= channel <= 177:
        return "5 GHz"
    return "6 GHz"


def _band_from_freq(freq: int) -> str:
    if freq < 3000:
        return "2.4 GHz"
    if freq < 5925:
        return "5 GHz"
    if freq <= 7125:
        return "6 GHz"
    return ""


def _freq_from_channel(channel: int, band: str) -> Optional[int]:
    if band == "2.4 GHz":
        return 2484 if channel == 14 else 2407 + 5 * channel
    if band == "5 GHz":
        return 5000 + 5 * channel
    if band == "6 GHz":
        return 5950 + 5 * channel
    return None


def _channel_from_freq(freq: int, band: str) -> Optional[int]:
    if band == "2.4 GHz":
        return 14 if freq == 2484 else round((freq - 2407) / 5)
    if band == "5 GHz":
        return round((freq - 5000) / 5)
    if band == "6 GHz":
        return round((freq - 5950) / 5)
    return None


def _dbm_to_percent(dbm: float) -> float:
    return max(0.0, min(100.0, 2 * (dbm + 100)))


def _cipher_from_flags(flags: str) -> str:
    ciphers: List[str] = []
    for m in re.finditer(r"pairwise:\s*([^;)]+)", flags or ""):
        for c in m.group(1).split():
            if c and c not in ciphers:
                ciphers.append(c)
    return ", ".join(ciphers)


# --------------------------------------------------------------------------
# Windows: WLAN API (wlanapi.dll) with netsh fallback
#
# `netsh wlan show networks` only prints what the WLAN service has cached -- on
# Windows 11 it does not trigger a scan, so the list stays stale until the
# network flyout refreshes it.  The primary backend calls WlanScan() and waits
# for the scan-complete notification, then reads WlanGetNetworkBssList(), which
# also carries the true RSSI in dBm (WLAN_BSS_ENTRY.lRssi) that netsh omits.
# --------------------------------------------------------------------------

_NETSH_IFACE_RE = re.compile(r"^Interface name\s*:\s*(.*)$")
_NETSH_SSID_RE = re.compile(r"^SSID\s+\d+\s*:\s*(.*)$")
_NETSH_BSSID_RE = re.compile(
    r"^\s*BSSID(?:\s+\d+)?\s*:\s*([0-9a-fA-F]{2}(?::[0-9a-fA-F]{2}){5})\s*$"
)
_NETSH_KEY_RE = re.compile(r"^\s*([A-Za-z][A-Za-z0-9 ()\-/\.]*?)\s*:\s*(.*)$")


def parse_netsh_output(text: str) -> List[Dict[str, Any]]:
    """Parse English `netsh wlan show networks mode=bssid` output."""
    records: List[Dict[str, Any]] = []
    interface = ""
    ssid = ""
    ssid_level = {"network_type": "", "security": "", "encryption": ""}
    current: Optional[Dict[str, Any]] = None

    for line in text.splitlines():
        if not line.strip():
            continue

        m = _NETSH_IFACE_RE.match(line)
        if m:
            interface = m.group(1).strip()
            current = None
            continue

        m = _NETSH_SSID_RE.match(line)
        if m:
            ssid = m.group(1).strip()
            ssid_level = {"network_type": "", "security": "", "encryption": ""}
            current = None
            continue

        m = _NETSH_BSSID_RE.match(line)
        if m:
            bssid = m.group(1).lower()
            if bssid == "00:00:00:00:00:00":  # placeholder Windows emits without scan data
                current = None
                continue
            current = {
                "ssid": ssid,
                "hidden": 1 if not ssid else 0,
                "bssid": bssid,
                "signal_percent": None,
                "signal_dbm": None,
                "channel": None,
                "frequency_mhz": None,
                "band": "",
                "radio_type": "",
                "max_rate_mbps": None,
                "security": ssid_level["security"],
                "encryption": ssid_level["encryption"],
                "network_type": ssid_level["network_type"],
                "interface": interface,
            }
            records.append(current)
            continue

        m = _NETSH_KEY_RE.match(line)
        if not m:
            continue
        key = m.group(1).strip().lower()
        value = m.group(2).strip()

        if current is None:  # keys declared once per SSID, before its BSSIDs
            if key == "network type":
                ssid_level["network_type"] = value
            elif key == "authentication":
                ssid_level["security"] = value
            elif key == "encryption":
                ssid_level["encryption"] = value
            continue

        if key == "signal":
            current["signal_percent"] = _first_int(value)
        elif key == "radio type":
            current["radio_type"] = value
        elif key == "channel":
            current["channel"] = _first_int(value)
        elif key == "band":
            current["band"] = value
        elif key.endswith("rates (mbps)"):
            rates = [float(x) for x in re.findall(r"\d+(?:\.\d+)?", value)]
            if rates and (current["max_rate_mbps"] is None or max(rates) > current["max_rate_mbps"]):
                current["max_rate_mbps"] = max(rates)

    return records


WLAN_NOTIFICATION_SOURCE_ACM = 0x00000008
WLAN_NOTIFICATION_ACM_SCAN_COMPLETE = 7
WLAN_NOTIFICATION_ACM_SCAN_FAIL = 8
DOT11_BSS_TYPE_ANY = 3

_DOT11_BSS_TYPE_NAMES = {1: "Infrastructure", 2: "Ad-hoc", 3: "Any"}
_DOT11_PHY_NAMES = {
    0: "", 1: "FHSS", 2: "DSSS", 3: "IR", 4: "802.11a", 5: "802.11b",
    6: "802.11g", 7: "802.11n", 8: "802.11ac", 9: "802.11ad",
    10: "802.11ax", 11: "802.11be",
}
_DOT11_AUTH_NAMES = {
    1: "Open", 2: "Shared", 3: "WPA-Enterprise", 4: "WPA-Personal",
    5: "WPA-None", 6: "WPA2-Enterprise", 7: "WPA2-Personal",
    8: "WPA3-Enterprise-192", 9: "WPA3-Personal", 10: "WPA3-Enterprise", 11: "OWE",
}
_DOT11_CIPHER_NAMES = {
    0: "None", 1: "WEP40", 2: "TKIP", 4: "CCMP", 5: "WEP104", 6: "BIP",
    8: "GCMP", 9: "GCMP-256", 10: "CCMP-256", 11: "BIP-GMAC-128",
    12: "BIP-GMAC-256", 13: "BIP-CMAC-256", 0x100: "Group", 0x101: "WEP",
}


class WlanApiError(ScanError):
    """A WLAN API call failed."""


class WlanApiUnavailable(WlanApiError):
    """wlanapi.dll cannot be used here (non-Windows, or library missing)."""


class _GUID(ctypes.Structure):
    _fields_ = [
        ("Data1", ctypes.c_uint32),
        ("Data2", ctypes.c_uint16),
        ("Data3", ctypes.c_uint16),
        ("Data4", ctypes.c_ubyte * 8),
    ]


class _DOT11_SSID(ctypes.Structure):
    _fields_ = [("uSSIDLength", ctypes.c_uint32), ("ucSSID", ctypes.c_ubyte * 32)]


class _WLAN_INTERFACE_INFO(ctypes.Structure):
    _fields_ = [
        ("InterfaceGuid", _GUID),
        ("strInterfaceDescription", ctypes.c_wchar * 256),
        ("isState", ctypes.c_uint32),
    ]


class _WLAN_INTERFACE_INFO_LIST(ctypes.Structure):
    _fields_ = [
        ("dwNumberOfItems", ctypes.c_uint32),
        ("dwIndex", ctypes.c_uint32),
        ("InterfaceInfo", _WLAN_INTERFACE_INFO * 1),
    ]


class _WLAN_RATE_SET(ctypes.Structure):
    _fields_ = [
        ("uRateSetLength", ctypes.c_uint32),
        ("usRateSet", ctypes.c_uint16 * 126),
    ]


class _WLAN_BSS_ENTRY(ctypes.Structure):
    _fields_ = [
        ("dot11Ssid", _DOT11_SSID),
        ("uPhyId", ctypes.c_uint32),
        ("dot11Bssid", ctypes.c_ubyte * 6),
        ("dot11BssType", ctypes.c_uint32),
        ("dot11BssPhyType", ctypes.c_uint32),
        ("lRssi", ctypes.c_int32),
        ("uLinkQuality", ctypes.c_uint32),
        ("bInRegDomain", ctypes.c_ubyte),
        ("usBeaconPeriod", ctypes.c_uint16),
        ("ullTimestamp", ctypes.c_uint64),
        ("ullHostTimestamp", ctypes.c_uint64),
        ("usCapabilityInformation", ctypes.c_uint16),
        ("ulChCenterFrequency", ctypes.c_uint32),
        ("wlanRateSet", _WLAN_RATE_SET),
        ("ulIeOffset", ctypes.c_uint32),
        ("ulIeSize", ctypes.c_uint32),
    ]


class _WLAN_BSS_LIST(ctypes.Structure):
    _fields_ = [
        ("dwTotalSize", ctypes.c_uint32),
        ("dwNumberOfItems", ctypes.c_uint32),
        ("wlanBssEntries", _WLAN_BSS_ENTRY * 1),
    ]


class _WLAN_AVAILABLE_NETWORK(ctypes.Structure):
    _fields_ = [
        ("strProfileName", ctypes.c_wchar * 256),
        ("dot11Ssid", _DOT11_SSID),
        ("dot11BssType", ctypes.c_uint32),
        ("uNumberOfBssids", ctypes.c_uint32),
        ("bNetworkConnectable", ctypes.c_uint32),
        ("wlanNotConnectableReason", ctypes.c_uint32),
        ("uNumberOfPhyTypes", ctypes.c_uint32),
        ("dot11PhyTypes", ctypes.c_uint32 * 8),
        ("bMorePhyTypes", ctypes.c_uint32),
        ("wlanSignalQuality", ctypes.c_uint32),
        ("bSecurityEnabled", ctypes.c_uint32),
        ("dot11DefaultAuthAlgorithm", ctypes.c_uint32),
        ("dot11DefaultCipherAlgorithm", ctypes.c_uint32),
        ("dwFlags", ctypes.c_uint32),
        ("dwReserved", ctypes.c_uint32),
    ]


class _WLAN_AVAILABLE_NETWORK_LIST(ctypes.Structure):
    _fields_ = [
        ("dwNumberOfItems", ctypes.c_uint32),
        ("dwIndex", ctypes.c_uint32),
        ("Network", _WLAN_AVAILABLE_NETWORK * 1),
    ]


class _WLAN_NOTIFICATION_DATA(ctypes.Structure):
    _fields_ = [
        ("NotificationSource", ctypes.c_uint32),
        ("NotificationCode", ctypes.c_uint32),
        ("InterfaceGuid", _GUID),
        ("dwDataSize", ctypes.c_uint32),
        ("pData", ctypes.c_void_p),
    ]


class _WlanApi:
    """Thin ctypes wrapper around wlanapi.dll."""

    def __init__(self) -> None:
        if sys.platform != "win32":
            raise WlanApiUnavailable("the WLAN API is Windows-only")
        try:
            self.lib = ctypes.WinDLL("wlanapi")
        except OSError as exc:
            raise WlanApiUnavailable(f"cannot load wlanapi.dll: {exc}") from exc

        self.callback_type = ctypes.WINFUNCTYPE(
            None, ctypes.POINTER(_WLAN_NOTIFICATION_DATA), ctypes.c_void_p
        )
        self.null_callback = self.callback_type()

        lib = self.lib
        lib.WlanOpenHandle.argtypes = [
            ctypes.c_uint32, ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_void_p),
        ]
        lib.WlanOpenHandle.restype = ctypes.c_uint32
        lib.WlanCloseHandle.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        lib.WlanCloseHandle.restype = ctypes.c_uint32
        lib.WlanEnumInterfaces.argtypes = [
            ctypes.c_void_p, ctypes.c_void_p,
            ctypes.POINTER(ctypes.POINTER(_WLAN_INTERFACE_INFO_LIST)),
        ]
        lib.WlanEnumInterfaces.restype = ctypes.c_uint32
        lib.WlanScan.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(_GUID),
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ]
        lib.WlanScan.restype = ctypes.c_uint32
        lib.WlanRegisterNotification.argtypes = [
            ctypes.c_void_p, ctypes.c_uint32, ctypes.c_int, self.callback_type,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32),
        ]
        lib.WlanRegisterNotification.restype = ctypes.c_uint32
        lib.WlanGetAvailableNetworkList.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(_GUID), ctypes.c_uint32, ctypes.c_void_p,
            ctypes.POINTER(ctypes.POINTER(_WLAN_AVAILABLE_NETWORK_LIST)),
        ]
        lib.WlanGetAvailableNetworkList.restype = ctypes.c_uint32
        lib.WlanGetNetworkBssList.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(_GUID), ctypes.c_void_p, ctypes.c_uint32,
            ctypes.c_int, ctypes.c_void_p,
            ctypes.POINTER(ctypes.POINTER(_WLAN_BSS_LIST)),
        ]
        lib.WlanGetNetworkBssList.restype = ctypes.c_uint32
        lib.WlanFreeMemory.argtypes = [ctypes.c_void_p]
        lib.WlanFreeMemory.restype = None

    def make_scan_notification_callback(self, state):
        """Return a callback that records scan_complete/scan_fail for any interface."""
        def _on_notification(data_ptr, _context):
            try:
                data = data_ptr.contents
                if data.NotificationCode in (
                    WLAN_NOTIFICATION_ACM_SCAN_COMPLETE,
                    WLAN_NOTIFICATION_ACM_SCAN_FAIL,
                ):
                    guid = data.InterfaceGuid
                    key = (guid.Data1, guid.Data2, guid.Data3, bytes(guid.Data4))
                    with state["lock"]:
                        state["finished"].add(key)
                    state["event"].set()
            except Exception:
                pass  # never let a Python exception cross the C callback boundary
        return self.callback_type(_on_notification)


_WLAN_API: Optional[_WlanApi] = None


def _wlan_api() -> _WlanApi:
    global _WLAN_API
    if _WLAN_API is None:
        _WLAN_API = _WlanApi()
    return _WLAN_API


def _wlan_err(rc: int) -> str:
    hints = {
        5: "access denied - turn on Settings > Privacy & security > Location",
        1062: "WLAN AutoConfig service (WlanSvc) is not running",
    }
    detail = f"error {rc}"
    if rc in hints:
        detail += f" ({hints[rc]})"
    return detail


def _dot11_ssid_text(value: _DOT11_SSID) -> str:
    length = int(value.uSSIDLength)
    if not 0 <= length <= 32:
        return ""  # driver artifact: not a valid 802.11 SSID length
    text = bytes(value.ucSSID[:length]).decode("utf-8", errors="replace")
    return text.split("\x00", 1)[0]  # an SSID cannot contain NUL


def _struct_array(
    ptr, count_field: str, array_field, struct_type, extract=None
) -> List[Any]:
    """Copy the trailing `T x[1]` array of a WLAN API list structure.

    The items are real copies, so they stay valid after WlanFreeMemory().
    With `extract`, returns (copy, extract(original)) pairs for data that must
    be read while the API buffer is still alive.
    """
    count = int(getattr(ptr.contents, count_field))
    if not count:
        return []
    base = ctypes.addressof(ptr.contents) + array_field.offset
    items = ctypes.cast(base, ctypes.POINTER(struct_type * count)).contents
    if extract:
        return [(struct_type.from_buffer_copy(i), extract(i)) for i in items]
    return [struct_type.from_buffer_copy(i) for i in items]


def _wlan_interfaces(lib, handle) -> List[_WLAN_INTERFACE_INFO]:
    ptr = ctypes.POINTER(_WLAN_INTERFACE_INFO_LIST)()
    rc = lib.WlanEnumInterfaces(handle, None, ctypes.byref(ptr))
    if rc != 0:
        raise WlanApiError(f"WlanEnumInterfaces failed with {_wlan_err(rc)}")
    try:
        return _struct_array(
            ptr, "dwNumberOfItems", _WLAN_INTERFACE_INFO_LIST.InterfaceInfo,
            _WLAN_INTERFACE_INFO,
        )
    finally:
        lib.WlanFreeMemory(ptr)


def _security_map(lib, handle, guid) -> Dict[str, Any]:
    """Per-SSID default authentication/cipher, from WlanGetAvailableNetworkList."""
    ptr = ctypes.POINTER(_WLAN_AVAILABLE_NETWORK_LIST)()
    rc = lib.WlanGetAvailableNetworkList(
        handle, ctypes.byref(guid), 0, None, ctypes.byref(ptr)
    )
    if rc != 0:
        raise WlanApiError(f"WlanGetAvailableNetworkList failed with {_wlan_err(rc)}")
    try:
        entries = _struct_array(
            ptr, "dwNumberOfItems", _WLAN_AVAILABLE_NETWORK_LIST.Network,
            _WLAN_AVAILABLE_NETWORK,
        )
    finally:
        lib.WlanFreeMemory(ptr)

    result: Dict[str, Any] = {}
    for net in entries:
        ssid = _dot11_ssid_text(net.dot11Ssid)
        auth = _DOT11_AUTH_NAMES.get(int(net.dot11DefaultAuthAlgorithm), "")
        cipher = _DOT11_CIPHER_NAMES.get(int(net.dot11DefaultCipherAlgorithm), "")
        result[ssid] = (auth, cipher)
    return result


def _iter_ies(data: bytes):
    """Yield (element_id, body) from a beacon's information elements."""
    pos = 0
    while pos + 2 <= len(data):
        eid, length = data[pos], data[pos + 1]
        body = data[pos + 2 : pos + 2 + length]
        if len(body) < length:
            return  # truncated element
        yield eid, body
        pos += 2 + length


def parse_channel_ies(data: bytes, primary: Optional[int]) -> Dict[str, Any]:
    """5 GHz operating width, center frequency and BSS load from beacon IEs."""
    result: Dict[str, Any] = {}
    if not data or not primary:
        return result
    ht = vht = eht = None
    for eid, body in _iter_ies(data):
        if eid == 11 and len(body) >= 3:  # BSS Load
            result["station_count"] = int.from_bytes(body[:2], "little")
            result["channel_util_percent"] = round(body[2] * 100 / 255)
        elif eid == 61 and len(body) >= 2:  # HT Operation
            ht = body
        elif eid == 192 and len(body) >= 3:  # VHT Operation
            vht = body
        elif eid == 255 and len(body) >= 9 and body[0] == 106 and body[1] & 1:
            eht = body[6:9]  # EHT Operation Information: control, CCFS0, CCFS1

    width, center = 20, primary
    if ht is not None:
        offset = ht[1] & 0x03
        if offset in (1, 3):  # secondary channel above / below
            width, center = 40, primary + (2 if offset == 1 else -2)
    if vht is not None and vht[0]:
        mode, seg0, seg1 = vht[0], vht[1], vht[2]
        if mode == 1 and seg1 and abs(seg1 - seg0) == 8:
            width, center = 160, seg1
        elif mode == 2:
            width, center = 160, seg0
        else:  # 80 MHz (for rare 80+80, only the primary segment)
            width, center = 80, seg0
    if eht is not None:
        code = eht[0] & 0x07
        if code <= 3:
            width = 20 << code
            center = eht[2] if code == 3 else eht[1]
    result["channel_width_mhz"] = width
    result["center_freq_mhz"] = 5000 + 5 * center
    return result


def _bss_entry_record(
    entry: _WLAN_BSS_ENTRY, security, interface: str, ies: bytes = b""
) -> Optional[Dict[str, Any]]:
    bssid = ":".join(f"{byte:02x}" for byte in entry.dot11Bssid)
    if bssid == "00:00:00:00:00:00":
        return None
    ssid = _dot11_ssid_text(entry.dot11Ssid)
    frequency = int(entry.ulChCenterFrequency) // 1000 or None
    band = _band_from_freq(frequency) if frequency else ""
    rate_count = min(int(entry.wlanRateSet.uRateSetLength), 126)
    rates = [
        (value & 0x7FFF) * 0.5
        for value in entry.wlanRateSet.usRateSet[:rate_count]
        if value & 0x7FFF
    ]
    authentication, encryption = security.get(ssid, ("", ""))
    channel = _channel_from_freq(frequency, band) if frequency else None
    record = {
        "ssid": ssid,
        "hidden": 1 if not ssid else 0,
        "bssid": bssid,
        "signal_percent": int(entry.uLinkQuality) or None,
        "signal_dbm": int(entry.lRssi) or None,  # true RSSI in dBm
        "channel": channel,
        "frequency_mhz": frequency,
        "band": band,
        "radio_type": _DOT11_PHY_NAMES.get(int(entry.dot11BssPhyType), ""),
        "max_rate_mbps": max(rates) if rates else None,
        "security": authentication,
        "encryption": encryption,
        "network_type": _DOT11_BSS_TYPE_NAMES.get(int(entry.dot11BssType), ""),
        "interface": interface,
    }
    if band == "5 GHz":
        record.update(parse_channel_ies(ies, channel))
    return record


def _bss_list(lib, handle, guid, security, interface: str) -> List[Dict[str, Any]]:
    ptr = ctypes.POINTER(_WLAN_BSS_LIST)()
    rc = lib.WlanGetNetworkBssList(
        handle, ctypes.byref(guid), None, DOT11_BSS_TYPE_ANY, False, None,
        ctypes.byref(ptr),
    )
    if rc != 0:
        raise WlanApiError(f"WlanGetNetworkBssList failed with {_wlan_err(rc)}")
    try:
        end = ctypes.addressof(ptr.contents) + ptr.contents.dwTotalSize

        def read_ies(entry) -> bytes:
            start = ctypes.addressof(entry) + entry.ulIeOffset
            if start + entry.ulIeSize > end:
                return b""
            return ctypes.string_at(start, entry.ulIeSize)

        entries = _struct_array(
            ptr, "dwNumberOfItems", _WLAN_BSS_LIST.wlanBssEntries, _WLAN_BSS_ENTRY,
            extract=read_ies,
        )
    finally:
        lib.WlanFreeMemory(ptr)
    records = []
    for entry, ies in entries:
        record = _bss_entry_record(entry, security, interface, ies)
        if record:
            records.append(record)
    return records


def scan_windows_wlanapi(rescan: bool = True):
    """Force a scan through the WLAN API; returns (records, warnings)."""
    api = _wlan_api()
    lib = api.lib
    handle = ctypes.c_void_p()
    negotiated = ctypes.c_uint32()
    rc = lib.WlanOpenHandle(2, None, ctypes.byref(negotiated), ctypes.byref(handle))
    if rc != 0:
        raise WlanApiError(f"WlanOpenHandle failed with {_wlan_err(rc)}")
    try:
        interfaces = _wlan_interfaces(lib, handle)
        if not interfaces:
            raise WlanApiError("no wireless interface found")
        targets = [
            (info.InterfaceGuid, info.strInterfaceDescription or "wireless adapter")
            for info in interfaces
        ]

        warnings: List[str] = []
        state = {"finished": set(), "lock": threading.Lock(), "event": threading.Event()}
        callback = api.make_scan_notification_callback(state)  # keep the reference alive
        previous = ctypes.c_uint32()
        registered = lib.WlanRegisterNotification(
            handle, WLAN_NOTIFICATION_SOURCE_ACM, True, callback, None, None,
            ctypes.byref(previous),
        ) == 0
        try:
            pending = 0
            if rescan:
                for guid, description in targets:
                    rc = lib.WlanScan(handle, ctypes.byref(guid), None, None, None)
                    if rc != 0:
                        warnings.append(f"{description}: WlanScan failed with {_wlan_err(rc)}")
                    else:
                        pending += 1
            if pending:
                if registered:
                    deadline = time.monotonic() + 10.0
                    while len(state["finished"]) < pending and time.monotonic() < deadline:
                        state["event"].clear()
                        state["event"].wait(0.25)
                else:
                    time.sleep(2.0)  # no notifications available; let the scan settle

            records: List[Dict[str, Any]] = []
            for guid, description in targets:
                try:
                    security = _security_map(lib, handle, guid)
                except WlanApiError as exc:
                    warnings.append(f"{description}: {exc}")
                    security = {}
                try:
                    records.extend(_bss_list(lib, handle, guid, security, description))
                except WlanApiError as exc:
                    warnings.append(f"{description}: {exc}")
            if not records:
                raise WlanApiError("the WLAN API returned no visible networks")
            return records, warnings
        finally:
            if registered:
                lib.WlanRegisterNotification(
                    handle, 0, False, api.null_callback, None, None, None
                )
    finally:
        lib.WlanCloseHandle(handle, None)


def scan_windows_netsh() -> List[Dict[str, Any]]:
    """Fallback: parse `netsh wlan show networks mode=bssid` (cached results)."""
    exe = shutil.which("netsh") or shutil.which("netsh.exe")
    if not exe:
        raise ScanError("netsh not found; run on Windows or pass --backend for another platform")
    proc = _run([exe, "wlan", "show", "networks", "mode=bssid"], timeout=25)
    out = _decode(proc.stdout)
    err = _decode(proc.stderr)
    records = parse_netsh_output(out)
    if not records:
        detail = (out.strip() or err.strip() or "no output")[:400]
        raise ScanError(
            "netsh reported no visible networks.\n"
            "Check: Wi-Fi adapter enabled, WLAN AutoConfig service running, and\n"
            "(on Windows 11) Settings > Privacy & security > Location turned on.\n"
            f"netsh said: {detail}"
        )
    return records


def scan_windows(rescan: bool = True) -> List[Dict[str, Any]]:
    problems: List[str] = []
    try:
        records, warnings = scan_windows_wlanapi(rescan=rescan)
        for warning in warnings:
            print(f"note: {warning}", file=sys.stderr)
        return records
    except WlanApiUnavailable as exc:
        problems.append(f"WLAN API unavailable: {exc}")
    except WlanApiError as exc:
        problems.append(f"WLAN API scan failed: {exc}")

    try:
        records = scan_windows_netsh()
    except ScanError as exc:
        problems.append(str(exc))
        records = []
    if records:
        print(
            "note: fell back to `netsh wlan show networks` (cached list; dBm "
            "estimated from signal %)",
            file=sys.stderr,
        )
        return records

    raise ScanError(
        "\n".join(problems)
        + "\nHints: Wi-Fi adapter enabled, WLAN AutoConfig service running, and\n"
        "(on Windows 11) Settings > Privacy & security > Location turned on."
    )


# --------------------------------------------------------------------------
# Linux: nmcli
# --------------------------------------------------------------------------


def _split_terse(line: str) -> List[str]:
    """Split nmcli --terse output on colons that are neither escaped nor inside
    brackets.  Escaping alone is not enough: WPA/RSN flag groups such as
    ``(pairwise: CCMP; group: CCMP)`` contain raw colons on some nmcli builds."""
    fields: List[str] = []
    buf: List[str] = []
    escaped = False
    depth = 0
    for ch in line:
        if escaped:
            buf.append(ch)
            escaped = False
        elif ch == "\\":
            escaped = True
        elif ch in "([{":
            depth += 1
            buf.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
        elif ch == ":" and depth == 0:
            fields.append("".join(buf))
            buf = []
        else:
            buf.append(ch)
    if escaped:
        buf.append("\\")
    fields.append("".join(buf))
    return fields


def parse_nmcli_output(text: str) -> List[Dict[str, Any]]:
    records: List[Dict[str, Any]] = []
    nfields = len(NMCLI_FIELDS.split(","))
    for line in text.splitlines():
        if not line.strip():
            continue
        fields = _split_terse(line)
        if len(fields) < nfields:
            continue
        ssid, bssid, chan, freq, rate, signal, _bars, security, wpa, rsn, device = fields[:11]
        if not bssid or bssid == "--":
            continue
        hidden = 0
        if not ssid or ssid == "--":
            ssid, hidden = "", 1
        records.append(
            {
                "ssid": ssid,
                "hidden": hidden,
                "bssid": bssid.lower(),
                "signal_percent": _first_int(signal),
                "signal_dbm": None,
                "channel": _first_int(chan),
                "frequency_mhz": _first_int(freq),
                "band": "",
                "radio_type": "",
                "max_rate_mbps": _first_float(rate),
                "security": "" if security in ("", "--") else security,
                "encryption": _cipher_from_flags(rsn) or _cipher_from_flags(wpa),
                "network_type": "Infrastructure",
                "interface": device,
            }
        )
    return records


def scan_linux(rescan: bool = True) -> List[Dict[str, Any]]:
    exe = shutil.which("nmcli")
    if exe is None:
        if shutil.which("netsh.exe"):  # WSL with a Windows Wi-Fi adapter
            return scan_windows()
        raise ScanError("nmcli not found (install NetworkManager); no netsh.exe fallback either")

    cmd = [exe, "-t", "-f", NMCLI_FIELDS, "device", "wifi", "list"]
    if rescan:
        cmd += ["--rescan", "yes"]
    proc = _run(cmd, timeout=60)
    out = _decode(proc.stdout)
    err = _decode(proc.stderr)
    records = parse_nmcli_output(out)
    if not records:
        detail = (err.strip() or out.strip() or "no output")[:400]
        raise ScanError(f"nmcli returned no visible networks.\nnmcli said: {detail}")
    return records


# --------------------------------------------------------------------------
# macOS: airport -s
# --------------------------------------------------------------------------

_AIRPORT_LINE_RE = re.compile(
    r"^(?P<ssid>.*?)\s+"
    r"(?P<bssid>[0-9a-fA-F]{2}(?::[0-9a-fA-F]{2}){5})\s+"
    r"(?P<rssi>-?\d+)\s+"
    r"(?P<chan>\d+)(?:,[+-]\d+)?\s+"
    r"(?P<rest>.*)$"
)


def parse_airport_output(text: str) -> List[Dict[str, Any]]:
    records: List[Dict[str, Any]] = []
    for line in text.splitlines():
        m = _AIRPORT_LINE_RE.match(line.rstrip())
        if not m:
            continue
        ssid = m.group("ssid").strip()
        tokens = m.group("rest").split()
        if tokens and tokens[0] in ("Y", "N"):  # HT capability column
            tokens = tokens[1:]
        if tokens and re.fullmatch(r"[A-Za-z]{2}|--", tokens[0]):  # country code
            tokens = tokens[1:]
        security = " ".join(tokens)

        auth, encryption = security, ""
        sm = re.match(r"([A-Za-z0-9\-]+)\(([^)]*)\)", security)
        if sm:
            parts = [p.strip() for p in sm.group(2).split("/")]
            auth = sm.group(1)
            if "PSK" in parts:
                auth += "-Personal"
            elif "MGT" in parts or "802.1X" in parts:
                auth += "-Enterprise"
            if len(parts) > 1:
                encryption = parts[1]

        rssi = int(m.group("rssi"))
        records.append(
            {
                "ssid": ssid,
                "hidden": 1 if not ssid else 0,
                "bssid": m.group("bssid").lower(),
                "signal_percent": round(_dbm_to_percent(rssi)),
                "signal_dbm": rssi,
                "channel": int(m.group("chan")),
                "frequency_mhz": None,
                "band": "",
                "radio_type": "",
                "max_rate_mbps": None,
                "security": auth,
                "encryption": encryption,
                "network_type": "Infrastructure",
                "interface": "",
            }
        )
    return records


def scan_macos() -> List[Dict[str, Any]]:
    if not os.path.exists(AIRPORT_PATH):
        raise ScanError(
            "the airport utility is unavailable (Apple removed it in recent macOS);\n"
            "run this script on Windows/Linux or use a supported scan tool"
        )
    proc = _run([AIRPORT_PATH, "-s"], timeout=30)
    out = _decode(proc.stdout)
    records = parse_airport_output(out)
    if not records:
        raise ScanError(f"airport returned no visible networks.\nairport said: {out.strip()[:400]}")
    return records


# --------------------------------------------------------------------------
# dispatch, enrichment, output
# --------------------------------------------------------------------------


def select_backend(requested: str) -> str:
    if requested != "auto":
        return requested
    system = platform.system().lower()
    if system == "windows":
        return "windows"
    if system == "darwin":
        return "macos"
    return "linux"


def scan(backend: str, rescan: bool = True) -> List[Dict[str, Any]]:
    if backend == "windows":
        return scan_windows(rescan=rescan)
    if backend == "macos":
        return scan_macos()
    return scan_linux(rescan=rescan)


def finalize(records: List[Dict[str, Any]], location: str) -> List[Dict[str, Any]]:
    """Stamp scan metadata and derive band/frequency/signal fields where missing."""
    timestamp = datetime.now().astimezone().isoformat(timespec="seconds")
    for rec in records:
        rec["timestamp"] = timestamp
        rec["location"] = location
        # drivers occasionally return control characters in SSIDs: keep the
        # table and CSV parseable
        ssid = rec.get("ssid")
        if ssid:
            rec["ssid"] = "".join(ch if ch.isprintable() else "?" for ch in ssid)

        channel, freq = rec.get("channel"), rec.get("frequency_mhz")
        if channel and not freq:
            if not rec.get("band"):
                # netsh has no band column: channels 32-177 map to 5 GHz,
                # everything above to 6 GHz (best effort; 6 GHz reuses
                # low channel numbers, so a 6 GHz AP on ch <= 177 shows as 5 GHz).
                rec["band"] = _band_from_channel(channel)
            estimated = _freq_from_channel(channel, rec.get("band") or "")
            if estimated:
                rec["frequency_mhz"] = estimated
        elif freq and not rec.get("band"):
            rec["band"] = _band_from_freq(freq)

        pct, dbm = rec.get("signal_percent"), rec.get("signal_dbm")
        rec["signal_source"] = "measured" if dbm is not None else "estimated"
        if pct is not None and dbm is None:
            rec["signal_dbm"] = round(pct / 2 - 100)  # -50 dBm .. -100 dBm
        elif dbm is not None and pct is None:
            rec["signal_percent"] = round(_dbm_to_percent(dbm))
    return records


def filter_records(
    records: List[Dict[str, Any]],
    ssid_patterns: Optional[Sequence[str]] = None,
    channels: Optional[Set[int]] = None,
    bands: Optional[Set[str]] = None,
) -> List[Dict[str, Any]]:
    """Keep records matching every given filter.

    SSID patterns are case-insensitive and may use * and ? wildcards; a pattern
    without wildcards is an exact-name match.  Records without a known channel
    (or band) are dropped once that filter is set.  Hidden networks (empty
    SSID) only match wildcard patterns such as "*".
    """
    selected = []
    for rec in records:
        if ssid_patterns:
            ssid = str(rec.get("ssid") or "")
            if not any(
                fnmatch.fnmatchcase(ssid.casefold(), pattern.casefold())
                for pattern in ssid_patterns
            ):
                continue
        if channels and rec.get("channel") not in channels:
            continue
        if bands and rec.get("band") not in bands:
            continue
        selected.append(rec)
    return selected


# --------------------------------------------------------------------------
# OUI vendor identification (BSSID -> access point make/brand)
# --------------------------------------------------------------------------

OUI_REGISTRY_URL = "https://standards-oui.ieee.org/oui/oui.csv"

# Vendor cell values that stand for themselves rather than for an OUI owner.
RANDOMIZED_MAC = "Randomized MAC"
VIRTUAL_BSSID_SUFFIX = " (virtual BSSID)"


def _parse_oui_text(text: str) -> Dict[str, str]:
    """Parse an IEEE registry CSV (Registry, Assignment, Organization Name,...)."""
    entries: Dict[str, str] = {}
    for row in csv.reader(io.StringIO(text)):
        if len(row) < 3 or row[0] == "Registry":
            continue
        assignment = re.sub(r"[^0-9A-Fa-f]", "", row[1]).upper()
        name = row[2].strip()
        if assignment and name:
            entries[assignment] = name
    return entries


def lookup_vendor(bssid: str, entries: Dict[str, str]) -> str:
    """Map a BSSID to its vendor name; '' when the OUI is unknown."""
    hexmac = re.sub(r"[^0-9a-fA-F]", "", bssid or "").upper()
    if len(hexmac) < 12:
        return ""
    if int(hexmac[:2], 16) & 0x02:  # locally administered bit: randomized MAC
        return RANDOMIZED_MAC
    for size in (9, 7, 6):  # MA-S (36-bit), MA-M (28-bit), MA-L (24-bit)
        name = entries.get(hexmac[:size])
        if name:
            return name
    return ""


# An access point that serves several SSIDs usually derives the extra BSSIDs
# from its base MAC: the locally administered bit is set and an index is added
# to a few low bits, so a virtual BSSID keeps the OUI tail and differs from its
# base in a handful of bits, while two unrelated 48-bit addresses differ in ~24
# bits on average.
_LOCALLY_ADMINISTERED_BIT = 1 << 41
_MAX_DERIVED_BITS = 8


def _mac48(value: str) -> Optional[int]:
    hexmac = re.sub(r"[^0-9a-fA-F]", "", value or "")
    if len(hexmac) != 12:
        return None
    return int(hexmac, 16)


def _mac_text(value: int) -> str:
    return ":".join(f"{value >> shift & 0xFF:02x}" for shift in range(40, -1, -8))


def _is_locally_administered(value: int) -> bool:
    return bool(value & _LOCALLY_ADMINISTERED_BIT)


def resolve_virtual_vendor(
    bssid: str, base_vendors: Sequence[Tuple[int, str]], entries: Dict[str, str]
) -> str:
    """Vendor for a locally administered BSSID; '' when it stays unexplained.

    A locally administered address is not automatically a randomized client
    MAC: APs derive their virtual BSSIDs from the base MAC.  Match the closest
    globally administered BSSID of this scan first (bases that are switched off
    or out of range are missed), then fall back to the registry with the
    locally administered bit cleared.
    """
    value = _mac48(bssid)
    if value is None:
        return ""
    best_distance = _MAX_DERIVED_BITS + 1
    best_vendor = ""
    for base_value, vendor in base_vendors:
        if (value >> 16) & 0xFFFF != (base_value >> 16) & 0xFFFF:
            continue  # a derived BSSID keeps the OUI tail of its base
        distance = (value ^ base_value).bit_count()
        if distance < best_distance:
            best_distance, best_vendor = distance, vendor
    if not best_vendor:
        best_vendor = lookup_vendor(
            _mac_text(value & ~_LOCALLY_ADMINISTERED_BIT), entries
        )
        if not best_vendor or best_vendor == RANDOMIZED_MAC:
            return ""
    return best_vendor + VIRTUAL_BSSID_SUFFIX


def annotate_vendors(
    records: List[Dict[str, Any]], entries: Dict[str, str]
) -> List[Dict[str, Any]]:
    """Set every record's `vendor`, virtual BSSIDs included.

    Derived BSSIDs are matched against the base BSSIDs seen in the same scan,
    so they are named after their real vendor instead of being written off as
    randomized addresses.
    """
    raw: Dict[str, str] = {}
    base_vendors: List[Tuple[int, str]] = []
    for rec in records:
        bssid = str(rec.get("bssid") or "")
        if bssid in raw:
            continue
        vendor = lookup_vendor(bssid, entries)
        raw[bssid] = vendor
        value = _mac48(bssid)
        if value is not None and not _is_locally_administered(value) and vendor:
            base_vendors.append((value, vendor))
    cache: Dict[str, str] = {}
    for rec in records:
        bssid = str(rec.get("bssid") or "")
        if bssid not in cache:
            vendor = raw.get(bssid, "")
            if vendor == RANDOMIZED_MAC:
                vendor = resolve_virtual_vendor(bssid, base_vendors, entries) or vendor
            cache[bssid] = vendor
        rec["vendor"] = cache[bssid]
    return records


def _app_dir() -> Path:
    """Directory that owns runtime data (the oui.csv cache).

    Frozen builds (PyInstaller onefile) run from a temporary extraction
    directory that disappears on exit, so data files belong next to the
    executable instead of next to the module.
    """
    if getattr(sys, "frozen", False):
        return Path(sys.executable).resolve().parent
    return Path(__file__).resolve().parent


def _bundled_oui() -> Optional[Path]:
    """oui.csv shipped inside the executable as a data file, if any."""
    base = getattr(sys, "_MEIPASS", None)
    if not base:
        return None
    candidate = Path(base) / "oui.csv"
    return candidate if candidate.is_file() else None


def _seed_bundled_oui(cache: Path) -> Path:
    """Materialise the bundled OUI registry next to the executable.

    Returns the path to read from: the cache when it exists or was just
    seeded, otherwise the bundled copy (read-only install directory), and
    finally the plain cache path so the caller reports 'unavailable'.
    """
    if cache.exists() and cache.stat().st_size:
        return cache
    bundled = _bundled_oui()
    if bundled is None:
        return cache
    try:
        temp = cache.with_name(cache.name + ".part")
        temp.write_bytes(bundled.read_bytes())
        os.replace(temp, cache)
    except OSError:
        return bundled
    return cache


def _download_oui(url: str, destination: Path) -> None:
    request = urllib.request.Request(url, headers={"User-Agent": "wifi-scanner/1.0"})
    try:
        with urllib.request.urlopen(request, timeout=60) as response:
            data = response.read()
    except (urllib.error.URLError, OSError) as exc:
        raise ScanError(f"cannot download OUI registry from {url}: {exc}") from exc
    if not data:
        raise ScanError(f"OUI registry download from {url} returned no data")
    temp = destination.with_name(destination.name + ".part")
    try:
        temp.write_bytes(data)
        os.replace(temp, destination)
    except OSError as exc:
        raise ScanError(f"cannot write OUI registry to {destination}: {exc}") from exc


def load_oui_database(
    path_override: Optional[str],
    url: str,
    update: bool,
    fetch_missing: bool = True,
) -> Tuple[Dict[str, str], Optional[str]]:
    """Return (entries, note): --oui-file, else the oui.csv cache next to the
    script (or executable), else the bundled copy inside the executable.

    When no registry is cached yet (fresh clone, first run of the executable)
    the IEEE registry is downloaded once, unless fetch_missing is False or
    --oui-file was given; --update-oui always re-downloads."""
    cache = (
        Path(path_override).expanduser()
        if path_override
        else _seed_bundled_oui(_app_dir() / "oui.csv")
    )
    if path_override and not update and not cache.exists():
        raise ScanError(f"OUI database not found: {cache}")
    note = None
    if update:
        _download_oui(url, cache)
        note = f"OUI registry updated: {cache}"
    elif not (cache.exists() and cache.stat().st_size):
        if path_override or not fetch_missing:
            return {}, (
                "vendors unavailable: no OUI registry cached "
                "(run --update-oui to fetch the IEEE registry); "
                "randomized MACs are still labelled"
            )
        try:
            _download_oui(url, cache)
        except ScanError as exc:
            return {}, (
                f"vendors unavailable: {exc}; randomized MACs are still labelled"
            )
        note = f"OUI registry downloaded: {cache}"
    try:
        text = cache.read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
        raise ScanError(f"cannot read OUI registry {cache}: {exc}") from exc
    entries = _parse_oui_text(text)
    if not entries:
        if path_override:
            raise ScanError(f"no OUI entries found in {cache}")
        return {}, f"{cache} contained no OUI entries; vendor lookup disabled"
    return entries, note


def _cell(value: Any) -> str:
    if value is None:
        return ""
    if isinstance(value, float) and value.is_integer():
        return str(int(value))
    return str(value)


def render_table(records: List[Dict[str, Any]]) -> str:
    headers = [header for _, header, _, _ in TABLE_COLUMNS]
    rows: List[List[str]] = []
    for rec in records:
        row = []
        for key, _, _, cap in TABLE_COLUMNS:
            text = _cell(rec.get(key))
            if key == "ssid" and not text and rec.get("hidden"):
                text = "<hidden>"
            if cap and len(text) > cap:
                text = text[: cap - 2] + ".."
            row.append(text)
        rows.append(row)

    widths = [
        max(len(headers[i]), *(len(row[i]) for row in rows)) if rows else len(headers[i])
        for i in range(len(headers))
    ]
    lines = [
        "  ".join(h.ljust(widths[i]) for i, h in enumerate(headers)),
        "  ".join("-" * w for w in widths),
    ]
    for row in rows:
        lines.append(
            "  ".join(
                cell.rjust(widths[i]) if TABLE_COLUMNS[i][2] == "right" else cell.ljust(widths[i])
                for i, cell in enumerate(row)
            )
        )
    return "\n".join(lines)


def prepare_csv(path: Path) -> Optional[str]:
    """Validate the CSV header, migrating known older layouts in place.

    Returns a note describing the migration, or None when nothing changed.
    """
    if not path.exists() or path.stat().st_size == 0:
        return None
    try:
        with path.open("r", newline="", encoding="utf-8-sig") as handle:
            reader = csv.DictReader(handle)
            header = reader.fieldnames
            rows = (
                list(reader)
                if header is not None and tuple(header) in _LEGACY_CSV_HEADER_TUPLES
                else None
            )
    except OSError as exc:
        raise ScanError(f"cannot read {path}: {exc}") from exc
    if header == list(CSV_FIELDS):
        return None
    if header is not None and rows is not None:
        try:
            with path.open("w", newline="", encoding="utf-8-sig") as handle:
                writer = csv.DictWriter(
                    handle, fieldnames=CSV_FIELDS, extrasaction="ignore"
                )
                writer.writeheader()
                writer.writerows(rows)
        except OSError as exc:
            raise ScanError(f"cannot migrate {path}: {exc}") from exc
        return f"migrated {path} to the current column layout (added 'vendor' and channel width/load columns)"
    raise ScanError(
        f"{path} has an incompatible header; use a different --csv file or rename it"
    )


def append_csv(path: Path, records: List[Dict[str, Any]]) -> bool:
    """Append records; returns True when the header (and file) was created."""
    is_new = not path.exists() or path.stat().st_size == 0
    if path.parent and not path.parent.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
    encoding = "utf-8-sig" if is_new else "utf-8"
    with path.open("a", newline="", encoding=encoding) as handle:
        writer = csv.DictWriter(handle, fieldnames=CSV_FIELDS, extrasaction="ignore")
        if is_new:
            writer.writeheader()
        writer.writerows(records)
    return is_new


def prompt_location() -> str:
    try:
        while True:
            location = input("Enter scan location (e.g. Home, Office-3F): ").strip()
            if location:
                return location
            print("Location cannot be empty.")
    except (EOFError, KeyboardInterrupt):
        print("\nNo location provided; rerun with --location.", file=sys.stderr)
        raise SystemExit(2)


def prompt_view_ssids() -> Optional[List[str]]:
    try:
        text = input("Your SSID(s) to show, comma-separated (Enter = all): ")
    except (EOFError, KeyboardInterrupt):
        return None
    return [_strip_quotes(p) for p in text.split(",") if p.strip()] or None


def _strip_quotes(value: str) -> str:
    """Tolerate quotes that cmd.exe/PowerShell pass through literally."""
    value = value.strip()
    while len(value) >= 2 and value[0] == value[-1] and value[0] in ("'", '"'):
        value = value[1:-1].strip()
    return value


def _ssid_filter(value: str) -> str:
    """argparse type for --ssid: strips shell-literal quotes."""
    return _strip_quotes(value)


_BAND_ALIASES = {
    "2.4": "2.4 GHz", "2.4ghz": "2.4 GHz", "2.4g": "2.4 GHz", "2ghz": "2.4 GHz",
    "5": "5 GHz", "5ghz": "5 GHz", "5g": "5 GHz",
    "6": "6 GHz", "6ghz": "6 GHz", "6g": "6 GHz",
}


def _band_filter(value: str) -> Set[str]:
    """argparse type for --band: '2.4', '5 GHz', '6', comma-separated allowed."""
    bands: Set[str] = set()
    for part in _strip_quotes(value).split(","):
        key = part.strip().lower().replace(" ", "")
        if not key:
            continue
        if key not in _BAND_ALIASES:
            raise argparse.ArgumentTypeError(
                f"invalid band: {part.strip()!r} (use 2.4, 5 or 6)"
            )
        bands.add(_BAND_ALIASES[key])
    if not bands:
        raise argparse.ArgumentTypeError("no bands given")
    return bands


def _channel_filter(value: str) -> Set[int]:
    """argparse type for --channel: '6', '1,6,11', '1-14' or combinations."""
    channels: Set[int] = set()
    for part in _strip_quotes(value).split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            low, _, high = part.partition("-")
            if not (low.strip().isdigit() and high.strip().isdigit()):
                raise argparse.ArgumentTypeError(f"invalid channel range: {part!r}")
            low_number, high_number = int(low), int(high)
            if low_number < 1 or high_number < low_number:
                raise argparse.ArgumentTypeError(f"invalid channel range: {part!r}")
            channels.update(range(low_number, high_number + 1))
        elif part.isdigit() and int(part) > 0:
            channels.add(int(part))
        else:
            raise argparse.ArgumentTypeError(f"invalid channel: {part!r}")
    if not channels:
        raise argparse.ArgumentTypeError("no channels given")
    return channels


def _describe_filters(
    ssid_patterns: Optional[Sequence[str]],
    channels: Optional[Set[int]],
    bands: Optional[Set[str]],
) -> str:
    parts = []
    if ssid_patterns:
        parts.append("ssid=" + ",".join(ssid_patterns))
    if bands:
        parts.append("band=" + ",".join(sorted(bands)))
    if channels:
        parts.append("channels=" + ",".join(str(c) for c in sorted(channels)))
    return "; ".join(parts)


def scan_main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Scan Wi-Fi networks, print a table, and append results to a CSV file."
    )
    parser.add_argument(
        "-l", "--location", help="scan location label; skips the interactive prompt"
    )
    parser.add_argument(
        "--csv",
        default=DEFAULT_CSV,
        help=f"CSV file to append to (default: {DEFAULT_CSV})",
    )
    parser.add_argument(
        "--backend",
        choices=("auto", "windows", "linux", "macos"),
        default="auto",
        help="force a specific scan backend (default: auto-detect)",
    )
    parser.add_argument(
        "--oui-file",
        metavar="PATH",
        help="OUI registry CSV to use instead of the cached oui.csv",
    )
    parser.add_argument(
        "--oui-url",
        metavar="URL",
        default=OUI_REGISTRY_URL,
        help=f"OUI registry URL used by --update-oui (default: {OUI_REGISTRY_URL})",
    )
    parser.add_argument(
        "--update-oui",
        action="store_true",
        help="download the full IEEE OUI registry to oui.csv next to the "
        "script/executable",
    )
    parser.add_argument(
        "--no-oui-download",
        action="store_true",
        help="do not download the IEEE OUI registry when none is cached yet "
        "(offline machines; vendor names stay empty)",
    )
    parser.add_argument(
        "-s",
        "--ssid",
        action="append",
        type=_ssid_filter,
        metavar="NAME",
        help="only include networks whose SSID matches NAME (case-insensitive; "
        "* and ? wildcards allowed; repeat for multiple patterns; surrounding "
        "quotes are tolerated)",
    )
    parser.add_argument(
        "-b",
        "--band",
        action="append",
        type=_band_filter,
        metavar="BAND",
        help="only include networks on these bands: 2.4, 5 or 6 (GHz suffix "
        "optional; repeatable, comma-separated allowed)",
    )
    parser.add_argument(
        "-c",
        "--channel",
        action="append",
        type=_channel_filter,
        metavar="LIST",
        help="only include networks on these channels, e.g. 6 / 1,6,11 / 1-14 "
        "(repeatable)",
    )
    parser.add_argument(
        "--no-rescan",
        action="store_true",
        help="use cached results instead of triggering a fresh scan "
        "(Windows WLAN API and Linux/nmcli)",
    )
    args = parser.parse_args(argv)

    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")

    location = args.location if args.location is not None else prompt_location()
    # display only: every network is still saved, the planner needs neighbors
    view = None
    if args.location is None and not args.ssid:
        view = prompt_view_ssids()
    csv_path = Path(args.csv).expanduser()
    channels = set().union(*args.channel) if args.channel else None
    bands = set().union(*args.band) if args.band else None

    try:
        migration = prepare_csv(csv_path)
        if migration:
            print(f"note: {migration}", file=sys.stderr)
        oui_entries, oui_note = load_oui_database(
            args.oui_file,
            args.oui_url,
            args.update_oui,
            fetch_missing=not args.no_oui_download,
        )
        if oui_note:
            print(f"note: {oui_note}", file=sys.stderr)
        backend = select_backend(args.backend)
        print(f"Scanning wireless networks ({backend})...")
        records = scan(backend, rescan=not args.no_rescan)
        if not records:
            print("No wireless networks found.", file=sys.stderr)
            return 1
        scanned = len(records)
        # Before filtering: a virtual BSSID is matched against every base
        # BSSID the scan saw, including bases the filter would drop.
        annotate_vendors(records, oui_entries)
        records = filter_records(records, args.ssid, channels, bands)
        if not records:
            print(
                "No networks matched the filter "
                f"({_describe_filters(args.ssid, channels, bands)}); "
                f"scanned {scanned} BSSID(s).",
                file=sys.stderr,
            )
            return 1
        finalize(records, location)
        records.sort(key=lambda r: r.get("signal_percent") or -1, reverse=True)
        created = append_csv(csv_path, records)
    except ScanError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 3

    if scanned != len(records):
        print(
            f"Filter ({_describe_filters(args.ssid, channels, bands)}) "
            f"kept {len(records)} of {scanned} BSSID(s)."
        )

    visible_ssids = {r["ssid"] for r in records if r["ssid"]}
    print(
        f"\nFound {len(records)} BSSID(s) across {len(visible_ssids)} SSID(s) "
        f"at location '{location}':\n"
    )
    shown = filter_records(records, view) if view else records
    if view:
        print(f"Showing {len(shown)} BSSID(s) for {', '.join(view)}; all are saved to CSV.\n")
    print(render_table(shown))
    print(
        f"\n{'Created' if created else 'Appended to'} {csv_path.resolve()} "
        f"({len(records)} row(s), header {'written' if created else 'already present'})."
    )
    return 0


# ==========================================================================
# PLAN
# ==========================================================================

#!/usr/bin/env python3



# 20 MHz channels, split into the segments that may be bonded together
SEGMENTS = (range(36, 65, 4), range(100, 145, 4), range(149, 178, 4))
VALID_CHANNELS = [c for seg in SEGMENTS for c in seg]
DEFAULT_CHANNELS = "36-48,149-165"
WIDTHS = (20, 40, 80, 160)

# Tunables
CONTENTION_DBM = -82      # overlap report threshold
FLOOR_DBM = -90           # signals at or below this are ignored by the score
DEFAULT_ACTIVITY = 0.5    # assumed airtime use when no BSS Load was captured
CONTENTION_WEIGHT = 3.0   # higher favours separation over width
ADJACENT_PENALTY = 0.1
CHANGE_PENALTY = 0.05     # avoids reshuffling for trivial gains
PRIMARY_PENALTY = 0.1     # extra cost of moving an AP to another primary channel
EXHAUSTIVE_LIMIT = 50_000

Config = Tuple[int, int]  # (primary channel, width in MHz)


def block(primary: int, width: int) -> Optional[frozenset]:
    """The 20 MHz channels of the standard bonded block holding `primary`."""
    size = width // 20
    for segment in SEGMENTS:
        if primary in segment:
            start = segment.index(primary) // size * size
            chunk = segment[start : start + size]
            return frozenset(chunk) if len(chunk) == size else None
    return None


def parse_channels(text: str) -> Set[int]:
    """'36-48,149,153' -> set of 20 MHz channel numbers."""
    chosen: Set[int] = set()
    for part in filter(None, (p.strip() for p in text.split(","))):
        low, _, high = part.partition("-")
        first, last = int(low), int(high or low)
        found = [c for c in VALID_CHANNELS if first <= c <= last]
        if not found:
            raise ValueError(f"no 5 GHz channel in {part!r}")
        chosen.update(found)
    if not chosen:
        raise ValueError("no channels given")
    return chosen


def ask_channels() -> Set[int]:
    print("Which 5 GHz channels may be used? Check your AP and country rules.")
    print(f"  Valid: {', '.join(map(str, VALID_CHANNELS))}")
    print("  52-144 are usually DFS. Ranges are accepted, e.g. 36-64,149-165")
    while True:
        try:
            text = input(f"Channels [{DEFAULT_CHANNELS}]: ").strip()
            return parse_channels(text or DEFAULT_CHANNELS)
        except ValueError as exc:
            print(f"Invalid input: {exc}")
        except (EOFError, KeyboardInterrupt):
            raise SystemExit("\nNo channels chosen.")


def candidates(allowed: Set[int], max_width: int) -> List[Config]:
    result = []
    for width in WIDTHS:
        if width > max_width:
            continue
        for primary in sorted(allowed):
            channels = block(primary, width)
            if channels and channels <= allowed:
                result.append((primary, width))
    return result


# --------------------------------------------------------------------------
# loading and normalising
# --------------------------------------------------------------------------


def _number(text: Optional[str]) -> Optional[float]:
    try:
        return float(text) if text not in (None, "") else None
    except ValueError:
        return None


def load_rows(path: Path, since: str = "") -> List[dict]:
    with path.open(newline="", encoding="utf-8-sig") as handle:
        return [
            row for row in csv.DictReader(handle)
            if row.get("band") == "5 GHz"
            and _number(row.get("channel")) in VALID_CHANNELS
            and _number(row.get("signal_dbm")) is not None
            and row.get("timestamp", "") >= since
        ]


@dataclass
class Radio:
    bssids: List[str]
    name: str
    controlled: bool
    primary: int
    channels: frozenset
    width: int
    width_known: bool
    max_width: Optional[int]
    signal: Dict[str, float]        # location -> median dBm
    activity: float
    scans: int
    measured: bool
    ssids: List[str] = field(default_factory=list)


def _mac(bssid: str) -> List[int]:
    return [int(x, 16) for x in bssid.split(":")]


def _signals(rows: List[dict]) -> Dict[str, float]:
    by_location = defaultdict(list)
    for row in rows:
        by_location[row["location"]].append(float(row["signal_dbm"]))
    return {loc: median(values) for loc, values in by_location.items()}


def _same_radio(a: List[dict], b: List[dict]) -> bool:
    """Virtual BSSIDs: same channel, near-identical MAC, similar signal."""
    if a[-1]["channel"] != b[-1]["channel"]:
        return False
    x, y = _mac(a[-1]["bssid"]), _mac(b[-1]["bssid"])
    if x[1:3] != y[1:3]:
        return False
    near = x[3:5] == y[3:5] and abs(x[5] - y[5]) < 16
    # some vendors vary the 1st and 4th octets for extra SSIDs
    local = bool((x[0] | y[0]) & 0x02) and x[4:] == y[4:]
    if not (near or local):
        return False
    sa, sb = _signals(a), _signals(b)
    shared = sa.keys() & sb.keys()
    return bool(shared) and median(abs(sa[l] - sb[l]) for l in shared) <= 6


def build_radios(rows: List[dict], inventory: Dict[str, dict]) -> List[Radio]:
    by_bssid = defaultdict(list)
    for row in sorted(rows, key=lambda r: r["timestamp"]):
        by_bssid[row["bssid"].lower()].append(row)

    groups: List[List[str]] = []
    for bssid in sorted(by_bssid):
        name = inventory.get(bssid, {}).get("ap_name", "")
        for group in groups:
            first = by_bssid[group[0]]
            other = inventory.get(group[0], {}).get("ap_name", "")
            if name and other and name != other:
                continue
            same_channel = first[-1]["channel"] == by_bssid[bssid][-1]["channel"]
            if (name and name == other and same_channel) or _same_radio(first, by_bssid[bssid]):
                group.append(bssid)
                break
        else:
            groups.append([bssid])

    radios = []
    for group in groups:
        data = sorted((r for b in group for r in by_bssid[b]), key=lambda r: r["timestamp"])
        entries = [inventory.get(b, {}) for b in group]
        latest = data[-1]
        primary = int(float(latest["channel"]))
        # current configuration: the newest row for this primary that has a width
        sized = [r for r in data if _number(r.get("channel_width_mhz"))
                 and _number(r.get("channel")) == primary]
        channels, width, known = None, 80, False
        if sized:
            width = int(float(sized[-1]["channel_width_mhz"]))
            channels, known = block(primary, width), True
        if not channels:  # unknown: assume the widest common block, up to 80
            known = False
            width = next(w for w in (80, 40, 20) if block(primary, w))
            channels = block(primary, width)
        loads = [v for v in (_number(r.get("channel_util_percent")) for r in data) if v is not None]
        limits = [int(e["max_width"]) for e in entries if (e.get("max_width") or "").strip()]
        radios.append(Radio(
            bssids=group,
            name=next((e["ap_name"] for e in entries if e.get("ap_name")), "")
                 or latest.get("ssid") or group[0],
            controlled=any(e.get("controlled", "").strip().lower() in ("yes", "y", "1", "true")
                           for e in entries),
            primary=primary, channels=channels, width=width, width_known=known,
            max_width=min(limits) if limits else None,
            signal=_signals(data),
            activity=max(0.1, median(loads) / 100) if loads else DEFAULT_ACTIVITY,
            ssids=sorted({r.get("ssid") or "<hidden>" for r in data}),
            scans=len({(r["location"], r["timestamp"]) for r in data}),
            measured=all(r.get("signal_source") == "measured" for r in data),
        ))
    return radios


def load_inventory(path: Path) -> Dict[str, dict]:
    if not path.exists():
        return {}
    with path.open(newline="", encoding="utf-8-sig") as handle:
        return {r["bssid"].strip().lower(): r for r in csv.DictReader(handle)}


def ask_ssids(rows: List[dict]) -> List[str]:
    names = sorted({r.get("ssid", "") for r in rows} - {""})
    print("SSIDs seen on 5 GHz:")
    for number, name in enumerate(names, 1):
        print(f"  {number:>3}. {name}")
    while True:
        try:
            text = input("Your SSID(s), as numbers or names, comma-separated: ")
        except (EOFError, KeyboardInterrupt):
            raise SystemExit("\nNo SSID chosen.")
        chosen = []
        for part in filter(None, (p.strip() for p in text.split(","))):
            if part not in names and part.isdigit() and 0 < int(part) <= len(names):
                part = names[int(part) - 1]
            chosen.append(part)
        if select(rows, chosen):
            return chosen
        print("No match, try again.")


def select(rows: List[dict], patterns: List[str]) -> Set[str]:
    """BSSIDs broadcasting any of the SSIDs (case-insensitive, * and ? allowed)."""
    return {
        r["bssid"].lower() for r in rows
        if any(fnmatch.fnmatchcase(r.get("ssid", "").casefold(), p.casefold()) for p in patterns)
    }


def own_radios(rows: List[dict], patterns: List[str], inventory: Dict[str, dict]) -> List[Radio]:
    """All radios; those broadcasting a chosen SSID are marked as yours."""
    mine = select(rows, patterns)
    radios = build_radios(rows, inventory)
    number = 0
    for radio in sorted(radios, key=lambda r: min(r.bssids)):
        radio.controlled = bool(mine & set(radio.bssids))
        named = [inventory[b]["ap_name"] for b in radio.bssids
                 if inventory.get(b, {}).get("ap_name")]
        if radio.controlled:
            number += 1
            radio.name = named[0] if named else f"AP{number}"
        else:
            radio.name = f"{radio.ssids[0]} [{min(radio.bssids)}]"
    return radios


# --------------------------------------------------------------------------
# interference model
# --------------------------------------------------------------------------


def _strength(dbm: float) -> float:
    return max(0.0, min(1.0, (dbm - FLOOR_DBM) / 40))


def coupling(a: Radio, b: Radio) -> float:
    """How strongly b is heard across the area where a is heard (0..1)."""
    total = sum(_strength(v) for v in a.signal.values())
    if not total:
        return 0.0
    return sum(_strength(v) * _strength(b.signal.get(loc, FLOOR_DBM))
               for loc, v in a.signal.items()) / total


def overlap_factor(p1: int, c1: frozenset, p2: int, c2: frozenset) -> float:
    shared = c1 & c2
    if shared:
        return 1.0 if p1 in c2 else len(shared) / len(c1)
    adjacent = any(abs(x - y) == 4 for x in c1 for y in c2)
    return ADJACENT_PENALTY if adjacent else 0.0


class Model:
    def __init__(self, radios: List[Radio]):
        self._pairs: Dict[bool, list] = {}
        self.outsiders: Set[int] = set()  # your APs with no current overlap
        self.radios = radios
        self.mine = [i for i, r in enumerate(radios) if r.controlled]
        self.weight = {
            (i, j): coupling(radios[i], b) * b.activity
            for i in self.mine for j, b in enumerate(radios) if i != j
        }
        self.current = {i: (r.primary, r.width) for i, r in enumerate(radios)}

    def shape(self, i: int, plan: Dict[int, Config]) -> Tuple[int, frozenset]:
        radio = self.radios[i]
        if i in plan and plan[i] != self.current[i]:
            return plan[i][0], block(*plan[i])
        return radio.primary, radio.channels

    def pressure(self, i: int, plan: Dict[int, Config]) -> Dict[int, float]:
        primary, channels = self.shape(i, plan)
        return {
            j: self.weight[i, j] * overlap_factor(primary, channels, *self.shape(j, plan))
            for j in range(len(self.radios)) if j != i
        }

    def utility(self, i: int, plan: Dict[int, Config]) -> float:
        width = plan[i][1]
        signal = median(self.radios[i].signal.values())
        noise = -174 + 10 * math.log10(width * 1e6) + 7
        efficiency = min(8.0, math.log2(1 + 10 ** ((signal - noise) / 10)))
        contention = sum(self.pressure(i, plan).values())
        return math.log(width * max(efficiency, 0.01) / (1 + CONTENTION_WEIGHT * contention))

    def found(self, plan: Dict[int, Config], neighbors: bool = False) -> Set[Tuple[str, int, int]]:
        """(location, i, j) where your AP i and radio j are both heard and share spectrum."""
        if neighbors not in self._pairs:
            self._pairs[neighbors] = [
                (i, j, locs) for i in self.mine for j, other in enumerate(self.radios)
                if (not other.controlled if neighbors else other.controlled and i < j)
                and (locs := [
                    loc for loc, dbm in self.radios[i].signal.items()
                    if min(dbm, other.signal.get(loc, FLOOR_DBM)) >= CONTENTION_DBM
                ])
            ]
        return {
            (loc, i, j)
            for i, j, locs in self._pairs[neighbors]
            if self.shape(i, plan)[1] & self.shape(j, plan)[1]
            for loc in locs
        }

    def key(self, plan: Dict[int, Config]) -> Tuple[int, int, int, float]:
        """Higher is better: fewest own overlaps, fewest new ones, fewest
        non-overlapping APs touched, then score."""
        now = self.found(plan)
        score = sum(
            self.utility(i, plan)
            - (CHANGE_PENALTY if plan[i] != self.current[i] else 0)
            - (PRIMARY_PENALTY if plan[i][0] != self.current[i][0] else 0)
            for i in self.mine
        )
        touched = sum(plan[i] != self.current[i] for i in self.outsiders)
        return -len(now), -len(now - self.found({})), -touched, score


def optimise(model: Model, options: Dict[int, List[Config]], restarts: int = 8) -> Dict[int, Config]:
    ids = model.mine
    if math.prod(len(options[i]) for i in ids) <= EXHAUSTIVE_LIMIT:
        plans = (dict(zip(ids, combo)) for combo in itertools.product(*(options[i] for i in ids)))
        return max(plans, key=model.key)

    rng = random.Random(0)  # repeatable results
    best: Dict[int, Config] = {}
    best_key = None
    for attempt in range(restarts):
        plan = {
            i: model.current[i] if attempt == 0 and model.current[i] in options[i]
            else rng.choice(options[i])
            for i in ids
        }
        key = model.key(plan)
        improved = True
        while improved:
            improved = False
            for i in ids:
                for choice in options[i]:
                    trial = {**plan, i: choice}
                    trial_key = model.key(trial)
                    if trial_key > key:
                        plan, key, improved = trial, trial_key, True
        if best_key is None or key > best_key:
            best, best_key = plan, key
    return best


def plan_channels(model: Model, options: Dict[int, List[Config]]) -> Dict[int, Config]:
    """Widest possible plan in which no co-heard pair of your APs shares spectrum."""
    ids = model.mine
    # location -> your APs heard there strongly enough to contend
    heard = defaultdict(set)
    for i in ids:
        for loc, dbm in model.radios[i].signal.items():
            if dbm >= CONTENTION_DBM:
                heard[loc].add(i)
    rivals = {i: set().union(*(g for g in heard.values() if i in g), set()) - {i} for i in ids}
    spectrum = 20 * len(set().union(*(block(*c) for i in ids for c in options[i])))

    def neighbor_cost(i: int, config: Config) -> float:
        return sum(
            model.weight[i, j] * overlap_factor(config[0], block(*config), other.primary, other.channels)
            for j, other in enumerate(model.radios) if not other.controlled
        )

    # per AP and width: one best primary for each bonded block
    blocks: Dict[int, Dict[int, Dict[frozenset, Tuple[Config, float]]]] = {}
    for i in ids:
        blocks[i] = {}
        current = model.current[i]
        ranked = sorted(options[i], key=lambda c: (c[0] != current[0], neighbor_cost(i, c), c[0]))
        for config in ranked:
            blocks[i].setdefault(config[1], {}).setdefault(
                block(*config), (config, neighbor_cost(i, config)))

    def solutions(widths: Dict[int, int]):
        """Every overlap-free block assignment for these widths (backtracking)."""
        if any(sum(widths[i] for i in group) > spectrum for group in heard.values()):
            return
        order = sorted(ids, key=lambda i: (-widths[i], -len(rivals[i]), i))
        chosen: Dict[int, frozenset] = {}

        def place(n):
            if n == len(order):
                yield dict(chosen)
                return
            i = order[n]
            for channels in blocks[i][widths[i]]:
                if all(not channels & chosen[j] for j in rivals[i] if j in chosen):
                    chosen[i] = channels
                    yield from place(n + 1)
                    del chosen[i]

        yield from place(0)

    def feasible(widths):
        return next(solutions(widths), None) is not None

    if len(ids) <= 10:  # exact: try width combinations, best first
        vectors = sorted(itertools.product(*(sorted(blocks[i]) for i in ids)),
                         key=sorted, reverse=True)
        best_profile, winners = None, []
        for vector in vectors:
            if best_profile and sorted(vector) != best_profile:
                break
            widths = dict(zip(ids, vector))
            if feasible(widths):
                best_profile = sorted(vector)
                winners.append(widths)
    else:  # many APs: widen one step at a time, narrowest first
        widths = {i: min(blocks[i]) for i in ids}
        winners = [widths] if feasible(widths) else []
        grew = bool(winners)
        while grew:
            grew = False
            for i in sorted(ids, key=lambda i: widths[i]):
                bigger = [w for w in sorted(blocks[i]) if w > widths[i]]
                if bigger and feasible({**widths, i: bigger[0]}):
                    widths[i], grew = bigger[0], True
                    break

    # APs overlapping today: give them equal widths when the choice is free
    clashing = [(i, j) for _, i, j in model.found({})]
    best, best_cost = None, None
    for widths in winners:
        for found in itertools.islice(solutions(widths), 3000):
            picks = {i: blocks[i][widths[i]][found[i]] for i in ids}
            plan = {i: pick[0] for i, pick in picks.items()}
            cost = (
                sum(widths[i] != widths[j] for i, j in set(clashing)),
                sum(bool(found[i] & found[j]) for i, j in itertools.combinations(ids, 2)),
                round(sum(pick[1] for pick in picks.values()), 1),
                sum(plan[i] != model.current[i] for i in ids),
                sum(plan[i][0] != model.current[i][0] for i in ids),
            )
            if best_cost is None or cost < best_cost:
                best, best_cost = plan, cost
    # not enough channels even at 20 MHz: minimise the overlaps instead
    return best if best is not None else optimise(model, options)


def align_primaries(model: Model, options: Dict[int, List[Config]], plan: Dict[int, Config]) -> Dict[int, Config]:
    """Give APs planned on the same block the same primary.  Blocks and widths
    are not touched.  Picks the primary that changes the fewest APs."""
    sharing = defaultdict(list)
    for i in model.mine:
        sharing[block(*plan[i])].append(i)
    result = dict(plan)
    for channels, members in sharing.items():
        if len(members) < 2:
            continue
        width = plan[members[0]][1]
        usable = [p for p in sorted(channels) if all((p, width) in options[i] for i in members)]
        if usable:
            primary = min(usable, key=lambda p: (
                sum((p, width) != model.current[i] for i in members),
                sum(p != model.current[i][0] for i in members),
                p,
            ))
            result.update({i: (primary, width) for i in members})
    return result


# --------------------------------------------------------------------------
# reporting
# --------------------------------------------------------------------------


def _range(channels: frozenset) -> str:
    """Occupied channels, e.g. '36-48' (a single number for 20 MHz)."""
    low, high = min(channels), max(channels)
    return str(low) if low == high else f"{low}-{high}"


def _label(config: Config, channels: frozenset) -> str:
    return f"ch {config[0]} / {config[1]} MHz ({_range(channels)})"


def _with_locations(model: Model, found, i: int) -> str:
    others = defaultdict(list)
    for loc, a, b in sorted(found):
        if i in (a, b):
            others[b if a == i else a].append(loc)
    return "; ".join(
        f"{model.radios[j].name} at {', '.join(locs)}" for j, locs in sorted(others.items())
    )


def recommend(model: Model, plan: Dict[int, Config]) -> List[dict]:
    before, after = model.found({}), model.found(plan)
    near_before, near_after = model.found({}, True), model.found(plan, True)
    result = []
    for i in model.mine:
        radio, new = model.radios[i], plan[i]
        if radio.width_known and radio.measured and radio.scans >= 3:
            confidence = "high"
        elif radio.width_known:
            confidence = "medium"
        else:
            confidence = "low (current width assumed)"
        result.append({
            "ap_name": radio.name,
            "ssids": ", ".join(radio.ssids),
            "bssids": " ".join(radio.bssids),
            "current_channel": radio.primary,
            "current_width_mhz": radio.width,
            "current_range": _range(radio.channels),
            "new_channel": new[0],
            "new_width_mhz": new[1],
            "new_range": _range(model.shape(i, plan)[1]),
            "action": "change" if new != model.current[i] else "keep",
            "overlaps_now": _with_locations(model, before, i) or "none",
            "overlaps_after": _with_locations(model, after, i) or "none",
            "other_networks_now": len({j for _, a, j in near_before if a == i}),
            "other_networks_after": len({j for _, a, j in near_after if a == i}),
            "confidence": confidence,
        })
    return result


def overlap_rows(model: Model, plan: Dict[int, Config]) -> List[dict]:
    before, after = model.found({}), model.found(plan)
    rows = []
    for loc, i, j in sorted(before | after):
        a, b = model.radios[i], model.radios[j]
        item = (loc, i, j)
        rows.append({
            "location": loc,
            "ap_a": a.name, "dbm_a": a.signal[loc],
            "current_a": _label(model.current[i], model.radios[i].channels),
            "new_a": _label(plan[i], model.shape(i, plan)[1]),
            "ap_b": b.name, "dbm_b": b.signal[loc],
            "current_b": _label(model.current[j], model.radios[j].channels),
            "new_b": _label(plan[j], model.shape(j, plan)[1]),
            "status": "new" if item not in before else
                      "remaining" if item in after else "resolved",
        })
    return rows


def print_report(model: Model, result: List[dict], rows: List[dict]) -> None:
    print("\nOVERLAPS NOW (between your APs)")
    now = [r for r in rows if r["status"] != "new"]
    for r in now:
        print(f"  {r['location']}: {r['ap_a']} ({r['current_a']}) <-> {r['ap_b']} ({r['current_b']})")
    if not now:
        print("  none")

    print("\nPLAN")
    for r in result:
        verb = "CHANGE to" if r["action"] == "change" else "KEEP at"
        print(f"  {r['ap_name']} [{r['ssids']}] {r['bssids'].split()[0]}")
        print(f"    now ch {r['current_channel']} / {r['current_width_mhz']} MHz ({r['current_range']}) -> "
              f"{verb} ch {r['new_channel']} / {r['new_width_mhz']} MHz ({r['new_range']})")
        print(f"    overlaps now:   {r['overlaps_now']}")
        print(f"    overlaps after: {r['overlaps_after']}")
        print(f"    other networks sharing spectrum: {r['other_networks_now']} -> "
              f"{r['other_networks_after']} | confidence: {r['confidence']}")

    print("\nCHECK BY LOCATION (overlaps between your APs: now -> after plan)")
    locations = sorted({loc for i in model.mine for loc in model.radios[i].signal})
    for loc in locations:
        here = [r for r in rows if r["location"] == loc]
        old = sum(r["status"] != "new" for r in here)
        new = sum(r["status"] != "resolved" for r in here)
        print(f"  {loc}: {old} -> {new}")
    created = sum(r["status"] == "new" for r in rows)
    left = sum(r["status"] != "resolved" for r in rows)
    for a, b in itertools.combinations(result, 2):
        first = block(a["new_channel"], a["new_width_mhz"])
        if first & block(b["new_channel"], b["new_width_mhz"]):
            print(f"  Reuse: {a['ap_name']} and {b['ap_name']} share spectrum "
                  "(never heard together in the scans)")
    print(f"\n{left} overlap(s) left, {created} newly created.")
    if left:
        print("To clear more, allow more channels (rerun and add DFS or upper channels).")


def write_csv(path: Path, rows: List[dict], fields: List[str]) -> None:
    with path.open("w", newline="", encoding="utf-8-sig") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)


def plan_main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Recommend 5 GHz channels and widths.")
    parser.add_argument("--csv", default="wifi_networks.csv", help="scanner history")
    parser.add_argument("--ssid", action="append", help="your SSID (repeatable; skips the prompt)")
    parser.add_argument("--inventory", default="ap_inventory.csv", help="optional names/limits")
    parser.add_argument("--channels", help="allowed channels, e.g. 36-64,149-165 (skips the prompt)")
    parser.add_argument("--max-width", type=int, choices=WIDTHS, default=80)
    parser.add_argument("--since", default="", metavar="YYYY-MM-DD", help="ignore older scans")
    parser.add_argument("--out", default="channel_plan.csv")
    parser.add_argument("--overlaps", default="overlap_report.csv")
    args = parser.parse_args(argv)

    try:
        rows = load_rows(Path(args.csv), args.since)
        if not rows:
            print("error: no usable 5 GHz rows in the CSV", file=sys.stderr)
            return 1
        patterns = args.ssid or ask_ssids(rows)
        model = Model(own_radios(rows, patterns, load_inventory(Path(args.inventory))))
        radios = model.radios
        if not model.mine:
            print(f"error: no 5 GHz AP broadcasts {patterns}", file=sys.stderr)
            return 1
        allowed = parse_channels(args.channels) if args.channels else ask_channels()

        options = {}
        for i in model.mine:
            options[i] = candidates(allowed, min(args.max_width, radios[i].max_width or args.max_width))
            if not options[i]:
                print(f"error: no valid channel for {radios[i].name}", file=sys.stderr)
                return 1
        plan = align_primaries(model, options, plan_channels(model, options))
        result = recommend(model, plan)
        found = overlap_rows(model, plan)
        write_csv(Path(args.out), result, list(result[0]))
        write_csv(Path(args.overlaps), found,
                  ["location", "ap_a", "dbm_a", "current_a", "new_a",
                   "ap_b", "dbm_b", "current_b", "new_b", "status"])
    except (OSError, ValueError, KeyError) as exc:
        print(f"error: {exc!r}", file=sys.stderr)
        return 3

    print_report(model, result, found)
    print(f"\nWrote {args.out} and {args.overlaps}.")
    return 0


# ==========================================================================
# TOPOLOGY
# ==========================================================================

#!/usr/bin/env python3



P0 = -40.0      # assumed dBm at 1 m
N = 3.0         # assumed path-loss exponent (indoor)
SIGMA = 6.0     # typical signal error in dB
HEARD = -82     # an AP that was not heard is assumed weaker than this
TRIALS = 30     # perturbed refits used for confidence


def predict(a, b):
    return P0 - 10 * N * math.log10(max(math.dist(a, b), 1.0))


def fit(points, n_aps, readings, silent, steps=1200):
    """Adam descent. points = APs then locations; returns (cost, points)."""
    pts = [list(p) for p in points]
    m = [[0.0, 0.0] for _ in pts]
    v = [[0.0, 0.0] for _ in pts]
    cost = 0.0
    for t in range(1, steps + 1):
        grad = [[0.0, 0.0] for _ in pts]
        cost = 0.0
        terms = [(a, loc, rssi, False) for (a, loc), rssi in readings.items()]
        terms += [(a, loc, HEARD, True) for a, loc in silent]
        for a, loc, rssi, is_silent in terms:
            i, j = a, n_aps + loc
            dx, dy = pts[i][0] - pts[j][0], pts[i][1] - pts[j][1]
            d = max(math.hypot(dx, dy), 1.0)
            err = (predict(pts[i], pts[j]) - rssi) / SIGMA
            if is_silent:
                err = max(err, 0.0) * 0.5  # weak evidence: only "not this close"
            cost += err * err
            g = 2 * err * (-10 * N / (math.log(10) * d * d)) / SIGMA
            for k, delta in enumerate((dx, dy)):
                grad[i][k] += g * delta
                grad[j][k] -= g * delta
        rate = 0.6 * (1 - t / steps) + 0.02
        for p, g, mi, vi in zip(pts, grad, m, v):
            for k in range(2):
                mi[k] = 0.9 * mi[k] + 0.1 * g[k]
                vi[k] = 0.99 * vi[k] + 0.01 * g[k] * g[k]
                p[k] -= rate * (mi[k] / (1 - 0.9 ** t)) / (math.sqrt(vi[k] / (1 - 0.99 ** t)) + 1e-8)
    return cost, pts


def align(points, ref):
    """Rotate/mirror/shift points onto ref (the map has no orientation)."""
    def centred(ps):
        cx, cy = sum(p[0] for p in ps) / len(ps), sum(p[1] for p in ps) / len(ps)
        return [(p[0] - cx, p[1] - cy) for p in ps], (cx, cy)

    a, _ = centred(points)
    b, (bx, by) = centred(ref)
    best = None
    for mirror in (1, -1):
        c = [(x, y * mirror) for x, y in a]
        angle = math.atan2(sum(p[0] * q[1] - p[1] * q[0] for p, q in zip(c, b)),
                           sum(p[0] * q[0] + p[1] * q[1] for p, q in zip(c, b)))
        cos, sin = math.cos(angle), math.sin(angle)
        out = [(x * cos - y * sin + bx, x * sin + y * cos + by) for x, y in c]
        err = sum(math.dist(p, q) ** 2 for p, q in zip(out, ref))
        if best is None or err < best[0]:
            best = (err, out)
    return best[1]


def components(aps):
    """Group APs that are linked through shared scan locations."""
    groups = []
    for i, ap in enumerate(aps):
        members, locs = [i], set(ap.signal)
        for g in [g for g in groups if g[1] & locs]:
            members += g[0]
            locs |= g[1]
            groups.remove(g)
        groups.append((members, locs))
    return [(sorted(a), sorted(l)) for a, l in groups]


def place(aps, members, locs):
    """Fit one connected group, or explain why it cannot be positioned."""
    readings = {(a, l): aps[i].signal[loc] for a, i in enumerate(members)
                for l, loc in enumerate(locs) if loc in aps[i].signal}
    unknowns = 2 * (len(members) + len(locs)) - 3
    if len(members) < 3 or len(locs) < 3 or len(readings) < unknowns:
        return None, (f"{len(readings)} readings for {unknowns} unknowns "
                      f"({len(members)} APs, {len(locs)} locations). Needs at least 3 APs, "
                      f"3 locations and as many readings as unknowns.")
    silent = [(a, l) for a in range(len(members)) for l in range(len(locs)) if (a, l) not in readings]
    rng = random.Random(0)
    count = len(members) + len(locs)
    starts = [[(rng.uniform(-15, 15), rng.uniform(-15, 15)) for _ in range(count)] for _ in range(8)]
    best = min((fit(s, len(members), readings, silent) for s in starts), key=lambda r: r[0])[1]
    runs = []
    for t in range(TRIALS):
        noisy = {k: v + rng.gauss(0, SIGMA) for k, v in readings.items()}
        start = best if t % 2 else starts[t % 8]
        runs.append(align(fit(start, len(members), noisy, silent, 700)[1], best))
    spread = [math.sqrt(sum(math.dist(r[a], best[a]) ** 2 for r in runs) / TRIALS)
              for a in range(count)]
    span = max(math.dist(p, q) for p, q in combinations(best, 2)) or 1.0
    confidence = []
    for a, i in enumerate(members):
        seen, rel = len(aps[i].signal), spread[a] / span
        confidence.append("unplaced" if seen < 2 else
                          "high" if seen >= 4 and rel < 0.15 else
                          "medium" if seen >= 3 and rel < 0.3 else "low")
    return (best, spread, confidence), ""


def load_plan(path, aps):
    if not path.exists():
        return None
    with path.open(newline="", encoding="utf-8-sig") as handle:
        by_bssid = {b: block(int(r["new_channel"]), int(r["new_width_mhz"]))
                    for r in csv.DictReader(handle) for b in r["bssids"].split()}
    return [next((by_bssid[b] for b in ap.bssids if b in by_bssid), ap.channels) for ap in aps]


def span_text(channels):
    return f"{min(channels)}-{max(channels)}" if len(channels) > 1 else str(min(channels))


def layout(aps, groups):
    """Starting positions on a 1000 x 700 map; groups sit side by side."""
    ap_xy, spots, low = {}, {}, set()
    width = 1000 / len(groups)
    for g, (members, locs) in enumerate(groups):
        placed, why = place(aps, members, locs)
        names = ", ".join(aps[i].name for i in members)
        print(f"{names}: {why or 'positioned'}")
        if placed:
            pts = placed[0]
            low.update(i for i, level in zip(members, placed[2]) if level in ("low", "unplaced"))
            for i, level in zip(members, placed[2]):
                print(f"  {aps[i].name}: {level} confidence")
        else:
            low.update(members)
            ring = [(math.cos(2 * math.pi * k / len(members)), math.sin(2 * math.pi * k / len(members)))
                    for k in range(len(members))]
            for loc in locs:  # weighted towards the APs heard most strongly there
                w = [10 ** (aps[i].signal[loc] / 20) if loc in aps[i].signal else 0 for i in members]
                ring.append(tuple(sum(wi * p[d] for wi, p in zip(w, ring)) / sum(w) for d in (0, 1)))
            pts = ring
        xs, ys = [p[0] for p in pts], [p[1] for p in pts]
        scale = min((width - 140) / (max(xs) - min(xs) or 1), 540 / (max(ys) - min(ys) or 1))
        xy = [[g * width + width / 2 + (x - (max(xs) + min(xs)) / 2) * scale,
               350 + (y - (max(ys) + min(ys)) / 2) * scale] for x, y in pts]
        ap_xy.update({i: xy[k] for k, i in enumerate(members)})
        spots.update({loc: xy[len(members) + k] for k, loc in enumerate(locs)})
    return ap_xy, spots, low


PAGE = r"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>Wi-Fi coverage map</title>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700&display=swap">
<style>
:root{--bg:#0d1420;--panel:#172130;--line:#2b3849;--ink:#e6edf6;--mute:#8d9bb0;--blue:#3b82f6;--amber:#f0a33a;color-scheme:dark}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:14px/1.45 Inter,"Segoe UI",system-ui,sans-serif}
header{display:flex;gap:14px;align-items:center;padding:14px 22px;border-bottom:1px solid var(--line);font-size:17px}
header b{font-size:18px}header span{color:var(--mute)}header svg{color:var(--blue)}
.bar{display:flex;flex-wrap:wrap;gap:10px;align-items:center;padding:12px 22px;border-bottom:1px solid var(--line)}
.chip,button,.file{display:inline-flex;align-items:center;gap:8px;height:36px;padding:0 12px;border:1px solid var(--line);border-radius:8px;background:var(--panel);color:var(--ink);font:inherit;font-weight:500;cursor:pointer}
.chip{cursor:default;color:var(--mute)}button.on{border-color:var(--blue);background:#1b3257;color:#9cc3ff}.primary{background:var(--blue);border-color:var(--blue)}
select,input[type=number],input[type=search]{background:transparent;border:0;color:var(--ink);font:inherit;font-weight:600}
option{background:var(--panel)}input[type=number]{width:52px}input[type=file]{display:none}
#warn{display:none;border-color:#7a561f;background:#33270f;color:var(--amber)}.push{margin-left:auto}
.app{display:grid;grid-template-columns:290px minmax(0,1fr);gap:18px;padding:18px 22px}.app.closed{grid-template-columns:52px minmax(0,1fr)}
.closed aside>:not(.head){display:none}.closed aside h2{display:none}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;overflow:hidden}
.head{display:flex;justify-content:space-between;align-items:center;gap:10px;padding:12px 14px;border-bottom:1px solid var(--line)}
h2{margin:0;font-size:16px}input[type=search]{border:1px solid var(--line);border-radius:8px;padding:8px 10px;font-weight:400}
aside input[type=search]{margin:12px 14px;width:calc(100% - 28px)}
.row{display:flex;gap:10px;align-items:center;padding:11px 14px;border-top:1px solid var(--line)}.row small{display:block;color:var(--mute)}.row b{font-weight:600}
.ic{display:grid;place-items:center;width:34px;height:34px;border-radius:8px;background:#22324a;color:#8ab8ff}.ic.low{background:#3a2c14;color:var(--amber)}
.sw{margin-left:auto;appearance:none;width:38px;height:21px;border-radius:20px;background:#3a475a;position:relative;cursor:pointer;flex:none}
.sw:before{content:"";position:absolute;width:15px;height:15px;border-radius:50%;background:#fff;top:3px;left:3px}.sw:checked{background:var(--blue)}.sw:checked:before{left:20px}
.tag{display:inline-block;color:var(--amber);background:#3a2c14;border-radius:20px;padding:0 8px;font-size:12px}
.strip{display:flex;flex-wrap:wrap;gap:8px;align-items:center;justify-content:flex-end;padding:10px 12px}
#stage{overflow:auto;height:68vh;min-height:420px;background:#0f1724;border-block:1px solid var(--line);display:grid;place-items:safe center}
canvas{display:block;touch-action:none;cursor:grab}
.legend{width:300px}.legend i{display:block;height:9px;border-radius:6px;background:linear-gradient(90deg,#e5484d,#f5803e,#f2c94c,#3fb56b,#4a86d8)}
.legend div{display:flex;justify-content:space-between;color:var(--mute);font-size:12px}
.data{grid-column:1/-1}.scroll{overflow-x:auto;padding:14px}table{width:100%;border-collapse:collapse}
th,td{text-align:left;padding:10px 14px;border-bottom:1px solid var(--line)}th{background:#202c3e}td.no{color:var(--mute)}
.best{background:#17402d;color:#6fe0a0;border-radius:20px;padding:2px 10px}
@media(max-width:800px){.app,.app.closed{grid-template-columns:1fr}}
</style>
<header><svg width="30" height="30"><use href="#wifi"/></svg><b>Wi-Fi Scanner</b><span id="crumb"></span></header>
<svg width="0" height="0" style="position:absolute"><symbol id="wifi" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><path d="M2 9a15 15 0 0 1 20 0M5.5 13a10 10 0 0 1 13 0M9 16.5a5 5 0 0 1 6 0M12 20h.01"/></symbol></svg>
<div class="bar">
<label class="chip">View: <select id="view"></select></label><span class="chip">Band: 5 GHz</span>
<label class="file">Upload floor plan<input type="file" id="file" accept="image/*"></label>
<label class="chip">Map width: <input type="number" id="metres" value="40" min="5">m</label>
<button id="reset">Reset positions</button><span class="chip" id="warn"></span>
<label class="file push">Load layout<input type="file" id="load" accept=".json"></label>
<button id="png">Export image</button><button id="save" class="primary">Save layout</button>
</div>
<div class="app" id="app">
<aside class="card"><div class="head"><h2 id="apTitle"></h2><button id="fold" aria-label="Collapse panel">«</button></div>
<input type="search" id="find" placeholder="Search access points"><div id="apList"></div>
<div class="head" style="border-top:1px solid var(--line)"><h2 id="spTitle"></h2></div><div id="spList"></div></aside>
<section class="card">
<div class="strip"><label class="chip">Heatmap opacity <input type="range" id="opacity" min="0" max="100" value="75"><output id="pct"></output></label>
<button data-t="heat" class="on">Heatmap</button><button data-t="labels" class="on">Labels</button><button data-t="grid" class="on">Grid</button><button data-t="invert">Invert plan</button></div>
<div class="strip" style="justify-content:flex-start"><button data-m="move" class="on">Move</button><button data-m="wall">Draw wall</button><button id="undo">Undo wall</button><button data-m="ruler">Measure</button>
<button id="out" aria-label="Zoom out">−</button><button id="in" aria-label="Zoom in">+</button><button id="fit">Fit</button><span id="hint" class="push" style="color:var(--mute)"></span></div>
<div id="stage"><canvas id="c" width="1000" height="700"></canvas></div>
<div class="strip"><span id="ovText" style="flex:1;color:var(--mute)"></span><div class="legend" id="sigLegend">Signal (dBm)<i></i><div><span>-25</span><span>-45</span><span>-55</span><span>-65</span><span>-75</span></div></div></div>
</section>
<section class="card data"><div class="head"><h2>Measured signal (dBm)</h2><span><input type="search" id="q" placeholder="Search locations"> <button id="csv">Export CSV</button></span></div><div class="scroll" id="table"></div></section>
</div>
<script>
const D=__DATA__,$=id=>document.getElementById(id),cv=$("c"),g=cv.getContext("2d");
const esc=t=>String(t).replace(/[&<>"]/g,c=>"&#"+c.charCodeAt(0)+";");
const KEY="wifimap2:"+D.aps.map(a=>a.id).join(),WALL_DB=6;
const fresh=()=>({aps:D.aps.map(a=>a.xy.slice()),spots:D.spots.map(s=>s.xy.slice()),walls:[],metres:40});
const valid=s=>s&&s.aps&&s.aps.length===D.aps.length&&s.spots.length===D.spots.length;
let st=fresh();try{const s=JSON.parse(localStorage.getItem(KEY));if(valid(s))st={...st,...s}}catch(e){}
const on=D.aps.map(()=>true),used=D.spots.map(()=>true),show={heat:true,labels:true,grid:true,invert:false};
let mode="move",zoom=1,drag=null,line=null,img=null;
const store=()=>{try{localStorage.setItem(KEY,JSON.stringify(st))}catch(e){}};
const sy=()=>cv.height/700,P=p=>[p[0],p[1]*sy()];
const clamp=p=>{p[0]=Math.min(950,Math.max(50,p[0]));p[1]=Math.min(700-60/sy(),Math.max(28/sy(),p[1]))};
const views=[["all","Strongest signal"],...D.aps.map((a,i)=>[i,a.name+" only"]),["now","Channel overlap now"]];
if(D.aps.some(a=>a.plan+""!==a.now+""))views.push(["plan","Channel overlap after plan"]);
for(const[v,t]of views)$("view").add(new Option(t,v));
$("crumb").textContent="/  "+D.ssid+"  /  Coverage map";
const STOPS=[[-85,58,92,170],[-75,74,134,216],[-65,63,181,107],[-55,242,201,76],[-45,245,128,62],[-25,229,72,77]];
function colour(v){let i=STOPS.findIndex(s=>v<=s[0]);if(i===0)return STOPS[0].slice(1);if(i<0)return STOPS[5].slice(1);
const a=STOPS[i-1],b=STOPS[i],t=(v-a[0])/(b[0]-a[0]);return[1,2,3].map(k=>a[k]+(b[k]-a[k])*t)}
const mpu=()=>Math.max(5,+st.metres||40)/1000;
const side=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
const crosses=(a,b,c,d)=>side(a,b,c)*side(a,b,d)<0&&side(c,d,a)*side(c,d,b)<0;
function models(){const m=mpu(),walls=st.walls.map(w=>[P(w[0]),P(w[1])]);
const dist=(p,q)=>Math.max(1,Math.hypot(p[0]-q[0],p[1]-q[1])*m);
return D.aps.map((a,i)=>{const p=P(st.aps[i]),seen=[];
D.spots.forEach((s,l)=>{if(used[l]&&a.signal[s.name]!=null)seen.push([P(st.spots[l]),a.signal[s.name]])});
const loss=q=>30*Math.log10(dist(p,q))+walls.filter(w=>crosses(p,q,...w)).length*WALL_DB;
const p0=seen.length?seen.reduce((t,[q,v])=>t+v+loss(q),0)/seen.length:-40;
const base=q=>Math.min(-25,p0-loss(q)),res=seen.map(([q,v])=>[q,v-base(q)]);
return q=>{let w=0,r=0,near=0;for(const[s,e]of res){const d=dist(s,q),k=1/(d*d);w+=k;r+=k*e;near=Math.max(near,Math.exp(-d*d/50))}
return base(q)+(w?near*r/w:0)}})}
const heat=document.createElement("canvas");
const isOv=v=>v==="now"||v==="plan";
const shares=(i,j,v)=>D.aps[i][v].some(c=>D.aps[j][v].includes(c));
/* same rule as --plan: overlap = shared spectrum AND both measured >= -82 at a scan point */
const heardAt=(i,j)=>D.spots.filter(s=>Math.min(D.aps[i].signal[s.name]??-999,D.aps[j].signal[s.name]??-999)>=-82).map(s=>s.name);
const span=c=>c.length>1?Math.min(...c)+"-"+Math.max(...c):""+c[0];
/* one fixed colour per channel block, the same in both overlap views */
const BLOCKS=[...new Set(D.aps.flatMap(a=>[span(a.now),span(a.plan)]))].sort((a,b)=>parseInt(a)-parseInt(b));
const PAL=[[59,130,246],[34,197,154],[168,110,240],[234,179,8],[219,39,190],[14,190,220],[140,190,60],[245,130,60]];
const rgb=(i,v)=>PAL[BLOCKS.indexOf(span(D.aps[i][v]))%PAL.length];
const ZONE_M=5; /* stripes stay this close to the scan point that measured the overlap */
const clashes=v=>D.aps.flatMap((a,i)=>D.aps.map((b,j)=>({i,j,at:i<j&&on[i]&&on[j]&&shares(i,j,v)?heardAt(i,j):[]}))).filter(c=>c.at.length);
function computeHeat(){const view=$("view").value,f=models(),W=250,H=Math.round(cv.height/4);heat.width=W;heat.height=H;
const o=heat.getContext("2d"),bad=isOv(view)?clashes(view):[],zone=D.spots.flatMap((s,l)=>bad.filter(c=>c.at.includes(s.name)).map(c=>({p:P(st.spots[l]),col:rgb(c.i,view)}))),im=o.createImageData(W,H),ids=D.aps.map((a,i)=>i).filter(i=>on[i]);
for(let y=0;y<H;y++)for(let x=0;x<W;x++){const q=[x*4,y*4];let col=[0,0,0],al=0;
if(view==="now"||view==="plan"){const s=ids.map(i=>[i,f[i](q)]).filter(p=>p[1]>=-82).sort((a,b)=>b[1]-a[1]);
const near=zone.find(z=>Math.hypot(q[0]-z.p[0],q[1]-z.p[1])*mpu()<=ZONE_M);
if(s.length){col=near?((x+y)%10<5?[229,50,60]:near.col):rgb(s[0][0],view);al=near?255:190}}
else{const list=view==="all"?ids:ids.filter(i=>i==view);if(list.length){const s=Math.max(...list.map(i=>f[i](q)));col=colour(s);al=s<-85?0:255}}
im.data.set([...col,al],(y*W+x)*4)}
o.putImageData(im,0,0)}
function box(x,y,w,h,fill,stroke){g.beginPath();g.roundRect(x,y,w,h,7);g.fillStyle=fill;g.fill();g.strokeStyle=stroke;g.lineWidth=1;g.stroke()}
function tag(t,x,y,low){const w=g.measureText(t).width+18;box(x-w/2,y-15,w,22,low?"#4a3510":"#152032",low?"#f0a33a":"#3a4a63");g.fillStyle=low?"#ffd08a":"#fff";g.fillText(t,x,y)}
function seg(a,b,c,w){g.strokeStyle=c;g.lineWidth=w;g.beginPath();g.moveTo(...a);g.lineTo(...b);g.stroke()}
function paint(){const H=cv.height,view=$("view").value;g.clearRect(0,0,1000,H);g.fillStyle="#182234";g.fillRect(0,0,1000,H);
if(img&&!show.invert)g.drawImage(img,0,0,1000,H);
if(show.heat){g.globalAlpha=$("opacity").value/100;g.drawImage(heat,0,0,1000,H);g.globalAlpha=1}
if(img&&show.invert){g.filter="invert(1) grayscale(1)";g.globalCompositeOperation="screen";g.globalAlpha=.7;g.drawImage(img,0,0,1000,H);g.filter="none";g.globalCompositeOperation="source-over";g.globalAlpha=1}
if(show.grid)for(let i=50;i<1000;i+=50){seg([i,0],[i,H],"rgba(200,220,255,.09)",1);seg([0,i],[1000,i],"rgba(200,220,255,.09)",1)}
for(const w of st.walls)seg(P(w[0]),P(w[1]),"#e6edf6",5);
const bad=isOv(view)?clashes(view):[];
if(isOv(view)){g.setLineDash([3,7]);D.aps.forEach((a,i)=>D.aps.forEach((b,j)=>{if(i<j&&on[i]&&on[j]&&shares(i,j,view)&&!heardAt(i,j).length)seg(P(st.aps[i]),P(st.aps[j]),"#f2be3c",2)}))}
for(const s of D.spots)if(bad.some(c=>c.at.includes(s.name))){g.beginPath();g.arc(...P(st.spots[D.spots.indexOf(s)]),ZONE_M/mpu(),0,7);g.strokeStyle="#ff3b42";g.lineWidth=3;g.stroke()}
g.setLineDash([9,7]);for(const c of bad)seg(P(st.aps[c.i]),P(st.aps[c.j]),"#ff3b42",4);g.setLineDash([]);
g.textAlign="center";g.font="600 13px Inter,'Segoe UI',sans-serif";
D.spots.forEach((s,l)=>{if(!used[l])return;const[x,y]=P(st.spots[l]);const here=bad.some(c=>c.at.includes(s.name));
box(x-25,y-18,50,42,here?"#5a1d22":"#152032",here?"#ff3b42":"#3a4a63");
g.fillStyle="#3b82f6";g.beginPath();g.arc(x,y-4,6,0,7);g.fill();g.fillStyle="#fff";g.fillText(s.name,x,y+17);
bad.filter(c=>c.at.includes(s.name)).forEach((c,n)=>tag(D.aps[c.i].name+" + "+D.aps[c.j].name+" on ch "+span(D.aps[c.i][view].filter(v=>D.aps[c.j][view].includes(v))),x,y+42+n*25))});
D.aps.forEach((a,i)=>{if(!on[i])return;const[x,y]=P(st.aps[i]),c=isOv(view)?`rgb(${rgb(i,view)})`:a.low?"#f0a33a":"#6ea8ff";
g.fillStyle=a.low?"rgba(240,163,58,.3)":"rgba(59,130,246,.3)";g.beginPath();g.arc(x,y,27,0,7);g.fill();
g.fillStyle="#152032";g.beginPath();g.arc(x,y,20,0,7);g.fill();g.strokeStyle=c;g.lineWidth=2.5;g.stroke();
for(const r of[6,11]){g.beginPath();g.arc(x,y+5,r,3.9,5.5);g.stroke()}g.fillStyle=c;g.beginPath();g.arc(x,y+5,2,0,7);g.fill();
if(show.labels)tag(a.name+" ch "+(view==="plan"?a.planText:a.nowText),x,y+46,a.low)});
if(line){const[a,b]=line;seg(a,b,mode==="wall"?"#e6edf6":"#3b82f6",mode==="wall"?5:2);
if(mode==="ruler")tag((Math.hypot(a[0]-b[0],a[1]-b[1])*mpu()).toFixed(1)+" m",(a[0]+b[0])/2,(a[1]+b[1])/2)}}
function summary(){const v=$("view").value,el=$("ovText");$("sigLegend").style.display=isOv(v)?"none":"";
if(!isOv(v)){el.innerHTML="";return}
const list=clashes(v).map(c=>D.aps[c.i].name+" + "+D.aps[c.j].name+" at "+c.at.join(", "));
const moved=D.aps.filter(a=>a.plan+""!==a.now+"").map(a=>a.name+" "+span(a.now)+" → "+span(a.plan));
const keys=[...new Set(D.aps.map(a=>span(a[v])))].map(b=>`<span style="display:inline-block;margin-right:14px"><i style="display:inline-block;width:11px;height:11px;border-radius:3px;background:rgb(${PAL[BLOCKS.indexOf(b)%PAL.length]})"></i> ch ${b}</span>`).join("");
el.innerHTML=keys+"<br>"+esc((v==="now"?"Now: ":"After plan: ")+(list.length?"overlap "+list.join("; "):"no overlaps at any scan point")+(moved.length?". Plan changes: "+moved.join(", "):""))+". Striped circle: the two APs named under that scan point were both measured there on shared channels. Background colour: channel of the strongest AP. Amber dotted line: same channels, never heard together."}
function draw(){[...st.aps,...st.spots].forEach(clamp);computeHeat();paint();summary()}
function size(){const s=$("stage"),w=Math.min(s.clientWidth,s.clientHeight*1000/cv.height)*zoom;cv.style.width=w+"px"}
function setImage(src){const i=new Image();i.onload=()=>{img=i;cv.height=Math.round(1000*i.height/i.width);
const t=document.createElement("canvas");t.width=t.height=20;const c=t.getContext("2d");c.drawImage(i,0,0,20,20);
const px=c.getImageData(0,0,20,20).data;let sum=0;for(let k=0;k<px.length;k+=4)sum+=px[k]+px[k+1]+px[k+2];
show.invert=sum/1200>140;document.querySelector('[data-t=invert]').classList.toggle("on",show.invert);size();draw()};i.src=src}
function lists(){const find=$("find").value.toLowerCase();$("apTitle").textContent="Access points ("+D.aps.length+")";
$("apList").innerHTML=D.aps.map((a,i)=>{const v=Object.values(a.signal),r=Math.max(...v),w=Math.min(...v),label=a.name+" (ch "+a.nowText+")";
return label.toLowerCase().includes(find)?`<div class="row"><span class="ic ${a.low?"low":""}"><svg width="18" height="18"><use href="#wifi"/></svg></span><div><b>${esc(label)}</b><small>Heard at ${v.length} point(s), ${r===w?r:r+" to "+w} dBm</small>${a.low?'<span class="tag">Position uncertain</span>':""}</div><input type="checkbox" class="sw" data-ap="${i}" ${on[i]?"checked":""} aria-label="Show ${esc(a.name)}"></div>`:""}).join("");
$("spTitle").textContent="Scan points ("+D.spots.length+")";
$("spList").innerHTML=D.spots.map((s,l)=>`<label class="row"><input type="checkbox" data-sp="${l}" ${used[l]?"checked":""}>${esc(s.name)}</label>`).join("")}
function table(){const q=$("q").value.toLowerCase();
$("table").innerHTML="<table><tr><th>Location</th>"+D.aps.map(a=>`<th>${esc(a.name)}</th>`).join("")+"</tr>"+D.spots.filter(s=>s.name.toLowerCase().includes(q)).map(s=>{
const best=Math.max(...D.aps.map(a=>a.signal[s.name]??-999));
return`<tr><td>${esc(s.name)}</td>`+D.aps.map(a=>{const v=a.signal[s.name];return v==null?'<td class="no">not heard</td>':`<td><span class="${v===best?"best":""}">${v} dBm</span></td>`}).join("")+"</tr>"}).join("")+"</table>"}
function download(name,url){const a=document.createElement("a");a.href=url;a.download=name;a.click()}
const blob=(t,type)=>URL.createObjectURL(new Blob([t],{type}));
const at=e=>{const r=cv.getBoundingClientRect();return[(e.clientX-r.left)*1000/r.width,(e.clientY-r.top)*cv.height/r.height]};
cv.onpointerdown=e=>{const p=at(e);cv.setPointerCapture(e.pointerId);
if(mode!=="move"){line=[p,p];return}
const items=[...st.aps.filter((_,i)=>on[i]),...st.spots.filter((_,i)=>used[i])];
const hit=items.find(q=>Math.hypot(q[0]-p[0],P(q)[1]-p[1])<28);
drag=hit?{item:hit}:{pan:[e.clientX,e.clientY]}};
cv.onpointermove=e=>{const p=at(e);if(line){line[1]=p;paint()}else if(drag&&drag.item){drag.item[0]=p[0];drag.item[1]=p[1]/sy();draw()}
else if(drag){$("stage").scrollBy(drag.pan[0]-e.clientX,drag.pan[1]-e.clientY);drag.pan=[e.clientX,e.clientY]}};
cv.onpointerup=()=>{if(line&&mode==="wall"){st.walls.push(line.map(p=>[p[0],p[1]/sy()]));line=null;draw()}drag=null;store()};
const HINT={move:"Drag APs and scan points. Drag empty space to pan.",wall:"Drag to draw a wall (about "+WALL_DB+" dB loss).",ruler:"Drag to measure a distance."};
document.querySelectorAll("[data-m]").forEach(b=>b.onclick=()=>{mode=b.dataset.m;line=null;document.querySelectorAll("[data-m]").forEach(x=>x.classList.toggle("on",x===b));$("hint").textContent=HINT[mode];paint()});
document.querySelectorAll("[data-t]").forEach(b=>b.onclick=()=>{show[b.dataset.t]=!show[b.dataset.t];b.classList.toggle("on",show[b.dataset.t]);paint()});
$("app").onchange=e=>{const d=e.target.dataset;if(d.ap){on[d.ap]=e.target.checked;draw()}if(d.sp){used[d.sp]=e.target.checked;draw()}};
$("find").oninput=lists;$("q").oninput=table;$("view").onchange=draw;
$("metres").oninput=e=>{st.metres=+e.target.value;draw();store()};
$("opacity").oninput=e=>{$("pct").textContent=e.target.value+"%";paint()};
$("undo").onclick=()=>{st.walls.pop();draw();store()};
$("in").onclick=()=>{zoom=Math.min(4,zoom*1.25);size()};$("out").onclick=()=>{zoom=Math.max(1,zoom/1.25);size()};$("fit").onclick=()=>{zoom=1;size()};
$("fold").onclick=()=>{const c=$("app").classList.toggle("closed");$("fold").textContent=c?"»":"«";size()};
$("reset").onclick=()=>{st=fresh();$("metres").value=st.metres;store();draw()};
$("file").onchange=e=>{if(e.target.files[0])setImage(URL.createObjectURL(e.target.files[0]))};
$("load").onchange=async e=>{try{const s=JSON.parse(await e.target.files[0].text());if(!valid(s))throw 0;st={...fresh(),...s};$("metres").value=st.metres;store();draw()}catch(x){$("hint").textContent="That layout file does not match these APs and scan points."}e.target.value=""};
$("save").onclick=()=>download("wifi_layout.json",blob(JSON.stringify(st),"application/json"));
$("png").onclick=()=>download("coverage_map.png",cv.toDataURL("image/png"));
$("csv").onclick=()=>{const cell=v=>`"${String(v).replace(/^[=+@]/,"'$&").replace(/"/g,'""')}"`;
download("measured_signal.csv",blob([["location",...D.aps.map(a=>a.name)],...D.spots.map(s=>[s.name,...D.aps.map(a=>a.signal[s.name]??"not heard")])].map(r=>r.map(cell).join(",")).join("\r\n"),"text/csv"))};
const low=D.aps.filter(a=>a.low).map(a=>a.name);if(low.length){$("warn").style.display="inline-flex";$("warn").textContent="⚠ "+low.join(", ")+": not enough data for position, place manually"}
$("metres").value=st.metres;$("pct").textContent="75%";$("hint").textContent=HINT.move;lists();table();size();draw();
addEventListener("resize",size);document.fonts.ready.then(paint);if(D.floor)setImage(D.floor);
</script></html>"""


def topology_main(argv=None):
    parser = argparse.ArgumentParser(description="Draw an inferred AP topology map.")
    parser.add_argument("--csv", default="wifi_networks.csv")
    parser.add_argument("--ssid", action="append")
    parser.add_argument("--inventory", default="ap_inventory.csv")
    parser.add_argument("--plan-file", default="channel_plan.csv", help="plan written by --plan")
    parser.add_argument("--since", default="", metavar="YYYY-MM-DD")
    parser.add_argument("--out", default="topology_map.html")
    parser.add_argument("--floorplan", help="PNG or JPG to draw under the heatmap")
    args = parser.parse_args(argv)
    try:
        rows = load_rows(Path(args.csv), args.since)
        if not rows:
            print("error: no usable 5 GHz rows in the CSV", file=sys.stderr)
            return 1
        patterns = args.ssid or ask_ssids(rows)
        aps = [r for r in own_radios(rows, patterns, load_inventory(Path(args.inventory)))
               if r.controlled]
        if not aps:
            print("error: no AP broadcasts that SSID", file=sys.stderr)
            return 1
        aps.sort(key=lambda r: r.name)
        plan = load_plan(Path(args.plan_file), aps)

        ap_xy, spots, low = layout(aps, components(aps))
        floor = None
        if args.floorplan:
            image = Path(args.floorplan)
            kind = "png" if image.suffix.lower() == ".png" else "jpeg"
            floor = f"data:image/{kind};base64,{base64.b64encode(image.read_bytes()).decode()}"
        planned = plan or [ap.channels for ap in aps]
        data = {
            "floor": floor,
            "ssid": ", ".join(patterns),
            "spots": [{"name": n, "xy": xy} for n, xy in sorted(spots.items())],
            "aps": [{"name": ap.name, "id": ap.bssids[0], "xy": ap_xy[i], "signal": ap.signal, "low": i in low,
                     "now": sorted(ap.channels), "plan": sorted(planned[i]),
                     "nowText": span_text(ap.channels), "planText": span_text(planned[i])}
                    for i, ap in enumerate(aps)],
        }
        page = PAGE.replace("__DATA__", json.dumps(data).replace("<", "\\u003c"))
        Path(args.out).write_text(page, encoding="utf-8")
    except (OSError, ValueError, KeyError) as exc:
        print(f"error: {exc!r}", file=sys.stderr)
        return 3
    print(f"Wrote {args.out}. Open it in a browser.")
    return 0


# ==========================================================================
# COMMAND LINE
# ==========================================================================

MODES = {"--scan": scan_main, "--plan": plan_main, "--topology": topology_main}


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args and args[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    mode = args.pop(0) if args and args[0] in MODES else "--scan"
    sys.argv[0] = f"noco {mode}"  # shown in each mode's --help and errors
    return MODES[mode](args)


if __name__ == "__main__":
    sys.exit(main())