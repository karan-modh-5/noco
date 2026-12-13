# noco: no co-channel overlap

Survey your Wi-Fi, find where your own access points (APs) share spectrum, get a
5 GHz channel and width for each one, and see the result on a coverage map.

One script, three modes:

| Command | What it does | Output |
| --- | --- | --- |
| `noco --scan` | Scans at your current spot and appends every network to a CSV history. | `wifi_networks.csv` |
| `noco --plan` | Recommends a channel and width for each of your APs. | `channel_plan.csv`, `overlap_report.csv` |
| `noco --topology` | Draws your APs, signal heatmap and channel overlaps. | `topology_map.html` |

## The problem it solves

When nearby APs use the same or overlapping channels, they have to take turns,
and users get slower connections. Finding this by reading scan results by hand
gets unmanageable as APs, SSIDs and survey locations grow:

- one AP with several SSIDs shows up as several BSSIDs;
- neighbors' networks clutter the results;
- two APs may collide at one location and not at another;
- "80 MHz on channel 149" and "80 MHz on channel 157" look different but are
  the same spectrum;
- fixing one overlap by hand can create another.

noco reads all your locations together, proposes a plan with no overlap between
your APs where the allowed channels permit it, and uses the widest channels it
can.

## Requirements

- Python 3.8 or newer. No extra packages are needed to run it.
- **Windows is recommended.** Channel width and load are only captured through
  the Windows WLAN API.

## Quick start

On Windows, keep `noco.cmd` next to `noco.py`. Run `noco` from `cmd.exe`, or
`.\noco` from PowerShell. On Linux and macOS use `python3 noco.py`.

### 1. Scan every location

Stand at each spot and scan. Use a different label for each one.

```
noco --scan --location loc-1
noco --scan --location loc-2
noco --scan --location loc-3
```

Without `--location`, noco asks for the label, then which SSIDs to show on
screen. All networks are saved either way, because the planner needs to know
about neighbors.

### 2. Get a channel plan

```
noco --plan
```

It asks for your SSID(s), then the channels you may use. Or give both up front:

```
noco --plan --ssid Office --ssid Office-Guest --channels 36-48,149-165
```

Example, with four APs that all hear each other (shortened to two APs):

```
OVERLAPS NOW (between your APs)
  hall: AP1 (ch 36 / 80 MHz (36-48)) <-> AP2 (ch 36 / 80 MHz (36-48))
  hall: AP3 (ch 149 / 80 MHz (149-161)) <-> AP4 (ch 157 / 80 MHz (149-161))

PLAN
  AP1 [Office] aa:bb:cc:dd:ee:01
    now ch 36 / 80 MHz (36-48) -> CHANGE to ch 36 / 40 MHz (36-40)
    overlaps now:   AP2 at hall
    overlaps after: none
  AP2 [Office] aa:bb:cc:dd:ee:02
    now ch 36 / 80 MHz (36-48) -> CHANGE to ch 44 / 40 MHz (44-48)
    overlaps now:   AP1 at hall
    overlaps after: none

CHECK BY LOCATION (overlaps between your APs: now -> after plan)
  hall: 2 -> 0

0 overlap(s) left, 0 newly created.
```

Apply the changes on your APs yourself, scan the same locations again, and
compare.

### 3. View the map

Run the planner first if you want the "after plan" view.

```
noco --topology --ssid Office --floorplan office.png
```

Open `topology_map.html` in a browser, then:

1. Drag each AP and scan point to its real position.
2. Set **Map width** to the real width of the floor plan in metres.
3. Choose a view: strongest signal, a single AP, overlap now, or overlap after
   the plan.

## Features

### Scanning

- Real scans with true dBm signal through the Windows WLAN API, with fallbacks
  to `netsh`, `nmcli` (Linux) and `airport` (macOS).
- One CSV row per BSSID per scan. Older CSV layouts are migrated in place.
- Vendor identification from the IEEE OUI registry, including virtual BSSIDs
  and randomized MAC addresses.
- Filters by SSID, band and channel.
- On Windows, 5 GHz channel width, center frequency, station count and channel
  utilization.

### Channel planning (5 GHz only)

- You choose your SSIDs and the allowed channels.
- Extra SSIDs from the same AP are merged into one AP.
- Neighbor networks are never reassigned, but they influence the choice.
- All locations are solved together, in this order of priority:
  1. no two of your APs heard at the same location share spectrum;
  2. the narrowest AP is as wide as possible, then the next narrowest;
  3. APs that overlap today get equal widths, and channel reuse, neighbor
     interference and the number of changes are kept low.
- APs never heard at the same location may reuse a channel. They then get the
  same primary channel.

An **overlap** means two APs share spectrum and both are heard at -82 dBm or
stronger at the same scan point.

### Coverage map

- Heatmap over your floor plan, with adjustable opacity, zoom and labels.
- Overlap views with a color per channel block. A striped circle marks a scan
  point where an overlap was measured and names the two APs.
- Draw walls (each assumed to cost 6 dB) and measure distances.
- Signal table with search and CSV export.
- Export the map as an image, and save or load AP positions and walls.

## Options

Each mode has its own help, for example `noco --plan --help`. The mode flag goes
first. With no mode flag, noco scans.

### `--scan`

| Option | Description |
| --- | --- |
| `-l`, `--location LABEL` | Location label; skips the prompts. |
| `--csv PATH` | CSV file to append to (default: `wifi_networks.csv`). |
| `--backend {auto,windows,linux,macos}` | Force a scan backend. |
| `-s`, `--ssid PATTERN` | Keep only matching SSIDs (`*`/`?` wildcards, repeatable). |
| `-b`, `--band BAND` | Keep 2.4, 5 or 6 GHz (repeatable, comma-separated). |
| `-c`, `--channel LIST` | Keep these channels, e.g. `36,40` or `36-48`. |
| `--no-rescan` | Use cached results (Windows WLAN API and Linux). |
| `--oui-file PATH` | Use a specific OUI registry CSV. |
| `--oui-url URL` | Registry download address. |
| `--update-oui` | Download the latest OUI registry. |
| `--no-oui-download` | Never download the registry. |

`--ssid`, `--band` and `--channel` also limit what is **saved**. Leave them off
for survey scans, or the planner cannot see neighbors.

### `--plan`

| Option | Description |
| --- | --- |
| `--ssid NAME` | Your SSID (repeatable). Asked if omitted. |
| `--channels LIST` | Allowed channels, e.g. `36-64,149-165`. Asked if omitted. |
| `--max-width {20,40,80,160}` | Widest channel to suggest (default: 80). |
| `--since YYYY-MM-DD` | Ignore older scans. |
| `--csv PATH` | Scan history to read. |
| `--inventory PATH` | Optional AP names and limits (default: `ap_inventory.csv`). |
| `--out PATH` | Plan file (default: `channel_plan.csv`). |
| `--overlaps PATH` | Overlap report (default: `overlap_report.csv`). |

`ap_inventory.csv` is optional. Its columns are `bssid`, `ap_name` and
`max_width`. Use it to name APs, to join BSSIDs into one AP (same `ap_name`), or
to limit an AP's width.

### `--topology`

| Option | Description |
| --- | --- |
| `--ssid NAME` | Your SSID (repeatable). Asked if omitted. |
| `--floorplan PATH` | PNG or JPG drawn with the heatmap. |
| `--plan-file PATH` | Plan to compare against (default: `channel_plan.csv`). |
| `--since YYYY-MM-DD` | Ignore older scans. |
| `--csv PATH` | Scan history to read. |
| `--inventory PATH` | Same file as for `--plan`. |
| `--out PATH` | Map file (default: `topology_map.html`). |

Exit codes: `0` success; `1` nothing found or nothing matched; `2` wrong option
or, for `--scan`, no location given; `3` scan or file error.

## CSV columns

| Column | Description |
| --- | --- |
| `timestamp` | Local scan time, ISO 8601 with UTC offset. |
| `location` | Location label. |
| `ssid`, `hidden` | Network name; `hidden` is `1` when it is not broadcast. |
| `bssid`, `vendor` | AP MAC address and its maker. |
| `signal_percent`, `signal_dbm` | Signal strength. |
| `channel`, `frequency_mhz`, `band` | Primary channel, its frequency and band. |
| `radio_type`, `max_rate_mbps` | PHY type and maximum rate. |
| `security`, `encryption` | Authentication and cipher. |
| `network_type`, `interface` | Network type and the adapter used. |
| `channel_width_mhz`, `center_freq_mhz` | Operating width and center (5 GHz, Windows WLAN API). |
| `station_count`, `channel_util_percent` | AP load, when the AP advertises it. |
| `signal_source` | `measured`, or `estimated` when dBm is derived from percent. |

## Limitations

**Planning**

- Only 5 GHz is planned. 2.4 GHz and 6 GHz are not.
- The plan is based on what your laptop heard at the scan points, not on what
  one AP hears from another. Poorly chosen scan points can hide overlaps, so
  also scan between APs.
- Without captured width (`netsh`, Linux, macOS, old CSV rows), the planner
  assumes up to 80 MHz and marks confidence as low.
- Virtual BSSID merging is inferred from MAC addresses and signal. Check the
  BSSIDs listed for each AP.
- With more APs than the allowed channels can separate, some get narrower
  channels or overlaps remain.
- With more than 10 APs, the widths are chosen by a faster method that may not
  find the best plan.
- noco does not know your country's rules or your APs' supported channels. Enter
  only permitted channels. DFS channels can switch when radar is detected.

**Map**

- The heatmap is an estimate, not a measured coverage survey.
- AP positions are estimated only with enough data: at least 3 APs, 3 scan
  points and enough readings. Otherwise place them by hand. Estimated positions
  can be several metres out.
- One floor per map.
- The 6 dB wall value is a rough assumption.
- The striped circle has a fixed 5 m radius. It marks where the overlap was
  measured, not how far interference reaches.
- Saved layouts do not include the floor plan image.
- The map's web font needs internet access; otherwise a system font is used.

**noco changes nothing on your APs.** You apply the recommendations yourself.

## OUI vendor data

Vendor names come from the IEEE registry, cached as `oui.csv` next to the script
or executable. The first scan without it downloads it (about 4 MB). Use
`--no-oui-download` on offline machines and `--update-oui` to refresh it.

## Building the executable

```
python -m pip install pyinstaller
pyinstaller --onefile --name noco --add-data "oui.csv:." noco.py
```

The result is in `dist/`. `oui.csv` must be present before building; run
`noco --scan --update-oui` once to get it. This needs PyInstaller 6 or newer.

## Project layout

```
noco.py       scanner, channel planner and coverage map
noco.cmd      Windows shortcut so you can type "noco"
README.md
LICENSE
```

## Responsible use

Use noco only to audit your own networks and for passive site surveys where you
are authorized.

## License

[MIT](LICENSE)