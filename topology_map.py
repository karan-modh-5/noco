#!/usr/bin/env python3
"""Wi-Fi coverage heatmap and inferred AP positions from wifi_scanner.py history (writes one HTML file).
 
  python topology_map.py                  # asks for your SSID(s)
  python topology_map.py --ssid RMA --plan channel_plan.csv
 
Positions are estimates from a simple path-loss model on ONE floor.  They have
no true orientation, may be mirrored, and their scale is assumed.
"""
from __future__ import annotations
 
import argparse
import base64
import csv
import html
import json
import math
import random
import sys
from itertools import combinations
from pathlib import Path
from statistics import median
 
import channel_planner as cp
 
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
        by_bssid = {b: cp.block(int(r["new_channel"]), int(r["new_width_mhz"]))
                    for r in csv.DictReader(handle) for b in r["bssids"].split()}
    return [next((by_bssid[b] for b in ap.bssids if b in by_bssid), ap.channels) for ap in aps]
 
 
def span_text(channels):
    return f"{min(channels)}-{max(channels)}" if len(channels) > 1 else str(min(channels))
 
 
def layout(aps, groups):
    """Starting positions on a 1000 x 700 map; groups sit side by side."""
    ap_xy, spots, notes = {}, {}, []
    width = 1000 / len(groups)
    for g, (members, locs) in enumerate(groups):
        placed, why = place(aps, members, locs)
        names = ", ".join(aps[i].name for i in members)
        print(f"{names}: {why or 'positioned'}")
        if placed:
            pts = placed[0]
            for i, level in zip(members, placed[2]):
                print(f"  {aps[i].name}: {level} confidence")
        else:
            notes.append(f"{names}: not enough data to estimate positions, drag them into place.")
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
    return ap_xy, spots, notes
 
 
def table(aps, locs):
    head = "".join(f"<th>{html.escape(a.name)}</th>" for a in aps)
    rows = []
    for loc in locs:
        cells = []
        for ap in aps:
            dbm = ap.signal.get(loc)
            if dbm is None:
                cells.append("<td>not heard</td>")
            else:
                alpha = max(0.08, min(0.75, (dbm + 90) / 55))
                cells.append(f'<td style="background:rgba(20,150,140,{alpha:.2f})">{dbm:.0f}</td>')
        rows.append(f"<tr><th>{html.escape(loc)}</th>{''.join(cells)}</tr>")
    return f"<div class='scroll'><table><tr><th>Location</th>{head}</tr>{''.join(rows)}</table></div>"
 
 
PAGE = """<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>Wi-Fi coverage map</title>
<style>
body{margin:0 auto;max-width:1100px;padding:20px;font:15px/1.5 "Segoe UI",system-ui,sans-serif;background:#f4f5f6;color:#1d252b}
.bar{display:flex;flex-wrap:wrap;gap:14px;align-items:center;margin-bottom:10px}
#map{position:relative}canvas{display:block;width:100%;background:#fff;touch-action:none;cursor:grab}
#legend{position:absolute;right:12px;top:50%;transform:translateY(-50%);background:rgba(55,45,38,.88);color:#ddd;border-radius:8px;padding:10px 14px;font-size:13px}
#ramp{display:flex;gap:10px;height:220px;margin-top:8px}
#ramp i{width:12px;background:linear-gradient(#f23a22 0 12%,#fbbf1c 27%,#7dcb0c 55%,#2fd06a 72%,#00d9a6 88%)}
#ramp div{display:flex;flex-direction:column;justify-content:space-between;padding:8px 0}
table{border-collapse:collapse;background:#fff;color:#1d252b}td,th{border:1px solid #9bb;padding:4px 12px;text-align:left}.scroll{overflow-x:auto}
</style>
<h1>Wi-Fi coverage map</h1>
<p>Drag APs (round icons) and scan points (squares) to where they really are. The heatmap is an estimate from your scans and does not model walls. __NOTES__</p>
<div class="bar">
<label>Show <select id="view"></select></label>
<label>Floor plan <input type="file" id="file" accept="image/*"></label>
<label>Map width in metres <input type="number" id="metres" value="40" min="5" style="width:70px"></label>
<button id="reset">Reset positions</button>
</div>
<div id="map"><canvas id="c" width="1000" height="700"></canvas>
<div id="legend">Signal<br>(dBm)<div id="ramp"><i></i><div><span>-25</span><span>-45</span><span>-65</span><span>-75</span></div></div></div></div>
<h2>Measured signal (dBm)</h2>__TABLE__
<script>
const D=__DATA__,$=id=>document.getElementById(id),cv=$("c"),g=cv.getContext("2d");
const KEY="wifimap:"+D.aps.map(a=>a.id).join();
let pos={aps:D.aps.map(a=>a.xy.slice()),spots:D.spots.map(s=>s.xy.slice())},plan=null,drag=null;
const start=JSON.stringify(pos);
try{const s=JSON.parse(localStorage.getItem(KEY));if(s&&s.spots.length===pos.spots.length)pos=s}catch(e){}
const views=[["all","Strongest signal"],...D.aps.map((a,i)=>[i,a.name+" only"]),["now","Channel overlap now"]];
if(D.aps.some(a=>a.plan!==a.now))views.push(["plan","Channel overlap after plan"]);
for(const[v,t]of views)$("view").add(new Option(t,v));
const STOPS=[[-85,0,200,170],[-75,0,217,166],[-65,95,202,58],[-55,156,204,18],[-42,251,191,28],[-33,245,80,31],[-25,242,58,34]];
function colour(v){let i=STOPS.findIndex(s=>v<=s[0]);if(i===0)return STOPS[0].slice(1);if(i<0)return STOPS[6].slice(1);
const a=STOPS[i-1],b=STOPS[i],t=(v-a[0])/(b[0]-a[0]);return[1,2,3].map(k=>a[k]+(b[k]-a[k])*t)}
function models(){const m=$("metres").value/1000||.04;
const dist=(p,x,y)=>Math.max(1,Math.hypot(p[0]-x,p[1]-y)*m);
return D.aps.map((a,i)=>{const p=pos.aps[i],seen=[];
D.spots.forEach((s,l)=>{if(a.signal[s.name]!=null)seen.push([pos.spots[l],a.signal[s.name]])});
const p0=seen.reduce((t,[q,v])=>t+v+30*Math.log10(dist(p,...q)),0)/seen.length;
const base=(x,y)=>Math.min(-25,p0-30*Math.log10(dist(p,x,y)));
const res=seen.map(([q,v])=>[q,v-base(...q)]);
/* model, corrected towards the measurements near each scan point */
return(x,y)=>{let w=0,r=0,near=0;for(const[q,e]of res){const d=dist(q,x,y),k=1/(d*d);w+=k;r+=k*e;near=Math.max(near,Math.exp(-d*d/50))}
return base(x,y)+(w?near*r/w:0)}})}
let img=null;
function setImage(src){const i=new Image();i.onload=()=>{img=i;const h=Math.round(1000*i.height/i.width);cv.height=h;draw()};i.src=src}
function draw(){const view=$("view").value,f=models(),W=250,H=Math.round(cv.height/4);
const off=document.createElement("canvas");off.width=W;off.height=H;const o=off.getContext("2d"),im=o.createImageData(W,H);
for(let y=0;y<H;y++)for(let x=0;x<W;x++){const v=f.map(fn=>fn(x*4,y*4));let col,alpha=170;
if(view==="now"||view==="plan"){const on=v.map((s,i)=>s>=-82?i:-1).filter(i=>i>=0);
const clash=on.some(i=>on.some(j=>i<j&&D.aps[i][view].some(c=>D.aps[j][view].includes(c))));
col=clash?[220,40,40]:[60,170,120];alpha=on.length?(clash?170:70):0}
else{const s=view==="all"?Math.max(...v):v[view];col=colour(s);if(s<-85)alpha=0}
im.data.set([...col,alpha],(y*W+x)*4)}
o.putImageData(im,0,0);g.clearRect(0,0,1000,cv.height);if(img)g.drawImage(img,0,0,1000,cv.height);
g.drawImage(off,0,0,1000,cv.height);g.textAlign="center";g.font="600 14px system-ui";
D.spots.forEach((s,l)=>{const[x,y]=pos.spots[l];g.fillStyle="#24323b";g.fillRect(x-5,y-5,10,10);g.fillText(s.name,x,y+22)});
D.aps.forEach((a,i)=>{const[x,y]=pos.aps[i];g.fillStyle="#fff";g.shadowColor="rgba(0,0,0,.35)";g.shadowBlur=8;
g.beginPath();g.arc(x,y,19,0,7);g.fill();g.shadowBlur=0;g.strokeStyle="#1667b7";g.lineWidth=2;
for(const r of[5,10]){g.beginPath();g.arc(x,y+5,r,3.9,5.5);g.stroke()}g.fillStyle="#1667b7";g.beginPath();g.arc(x,y+5,2,0,7);g.fill();
g.fillStyle="#111";g.fillText(a.name+"  ch "+a[view==="plan"?"planText":"nowText"],x,y+36)})}
const at=e=>{const r=cv.getBoundingClientRect();return[(e.clientX-r.left)*1000/r.width,(e.clientY-r.top)*cv.height/r.height]};
cv.onpointerdown=e=>{const[x,y]=at(e);drag=[...pos.aps,...pos.spots].find(p=>Math.hypot(p[0]-x,p[1]-y)<22);if(drag)cv.setPointerCapture(e.pointerId)};
cv.onpointermove=e=>{if(!drag)return;[drag[0],drag[1]]=at(e);draw()};
cv.onpointerup=()=>{drag=null;try{localStorage.setItem(KEY,JSON.stringify(pos))}catch(e){}};
$("view").onchange=$("metres").oninput=draw;
$("reset").onclick=()=>{pos=JSON.parse(start);try{localStorage.removeItem(KEY)}catch(e){}draw()};
$("file").onchange=e=>{if(e.target.files[0])setImage(URL.createObjectURL(e.target.files[0]))};
draw();if(D.floor)setImage(D.floor);
</script></html>"""
 
 
def main(argv=None):
    parser = argparse.ArgumentParser(description="Draw an inferred AP topology map.")
    parser.add_argument("--csv", default="wifi_networks.csv")
    parser.add_argument("--ssid", action="append")
    parser.add_argument("--inventory", default="ap_inventory.csv")
    parser.add_argument("--plan", default="channel_plan.csv")
    parser.add_argument("--since", default="", metavar="YYYY-MM-DD")
    parser.add_argument("--out", default="topology_map.html")
    parser.add_argument("--floorplan", help="PNG or JPG to draw under the heatmap")
    args = parser.parse_args(argv)
    try:
        rows = cp.load_rows(Path(args.csv), args.since)
        if not rows:
            print("error: no usable 5 GHz rows in the CSV", file=sys.stderr)
            return 1
        patterns = args.ssid or cp.ask_ssids(rows)
        aps = [r for r in cp.own_radios(rows, patterns, cp.load_inventory(Path(args.inventory)))
               if r.controlled]
        if not aps:
            print("error: no AP broadcasts that SSID", file=sys.stderr)
            return 1
        aps.sort(key=lambda r: r.name)
        plan = load_plan(Path(args.plan), aps)
 
        ap_xy, spots, notes = layout(aps, components(aps))
        floor = None
        if args.floorplan:
            image = Path(args.floorplan)
            kind = "png" if image.suffix.lower() == ".png" else "jpeg"
            floor = f"data:image/{kind};base64,{base64.b64encode(image.read_bytes()).decode()}"
        planned = plan or [ap.channels for ap in aps]
        data = {
            "floor": floor,
            "spots": [{"name": n, "xy": xy} for n, xy in sorted(spots.items())],
            "aps": [{"name": ap.name, "id": ap.bssids[0], "xy": ap_xy[i], "signal": ap.signal,
                     "now": sorted(ap.channels), "plan": sorted(planned[i]),
                     "nowText": span_text(ap.channels), "planText": span_text(planned[i])}
                    for i, ap in enumerate(aps)],
        }
        page = (PAGE.replace("__NOTES__", html.escape(" ".join(notes)))
                .replace("__TABLE__", table(aps, sorted(spots)))
                .replace("__DATA__", json.dumps(data).replace("<", "\\u003c")))
        Path(args.out).write_text(page, encoding="utf-8")
    except (OSError, ValueError, KeyError) as exc:
        print(f"error: {exc!r}", file=sys.stderr)
        return 3
    print(f"Wrote {args.out}. Open it in a browser.")
    return 0
 
 
if __name__ == "__main__":
    sys.exit(main())
 