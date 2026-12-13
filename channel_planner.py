#!/usr/bin/env python3
"""Recommend 5 GHz channel and width per AP from wifi_scanner.py CSV history.

Usage
  python channel_planner.py          # asks for your SSID(s), then channels
  python channel_planner.py --ssid Office --ssid Office-Guest --channels 36-64,149-165

APs broadcasting one of the SSIDs are yours; their other SSIDs (virtual
BSSIDs) are merged into the same AP.  Every other network is treated as a
fixed neighbor: it influences the plan but is never reassigned.

The plan is rebuilt for ALL your APs, using ALL locations:
  1. no two of your APs heard at the same location share spectrum;
  2. then the narrowest AP is as wide as possible, then the next narrowest, etc.
     (APs with no overlap today are widened too);
  3. then APs that overlap today get equal widths, and channel reuse,
     neighbor interference and number of changes are kept low.
APs never heard at the same location may reuse a channel.  channel_plan.csv and
overlap_report.csv hold the details.  Nothing is changed on any AP; rescan after
applying to confirm the result.

Optional ap_inventory.csv (columns bssid, ap_name, max_width) sets friendly
names, forces BSSIDs into one AP, or limits an AP's width.
"""

from __future__ import annotations

import argparse
import csv
import fnmatch
import itertools
import math
import random
import sys
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path
from statistics import median
from typing import Dict, List, Optional, Set, Tuple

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


def main(argv: Optional[List[str]] = None) -> int:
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


if __name__ == "__main__":
    sys.exit(main())