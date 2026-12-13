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
/* same rule as channel_planner.py: overlap = shared spectrum AND both measured >= -82 at a scan point */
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


if __name__ == "__main__":
    sys.exit(main())