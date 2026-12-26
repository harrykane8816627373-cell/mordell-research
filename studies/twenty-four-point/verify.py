"""Reconstruct the pointwise inequalities, the Taylor bounds and the exact comparison."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from hashlib import sha256
import json
from math import prod
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import phase
from distance import converted
from pair import (B, CARDS, CYCLES, EXTRA, F, HERE, PI_LO, TAGS, boxes, encode,
                  SHAPE_GAP, need, surviving)


def compare(floor):
    rows = json.loads((HERE.parent/"symmetry-breaking"/"integer_witnesses.json").read_bytes())["rows"]
    (points,) = [r["integer_points"] for r in rows if r["n"] == 24]
    need(len(points) == 24 and all(len(p) == 2 and all(type(x) == int for x in p)
                                   for p in points), "old witness")
    mass = sum(x*x+y*y for x,y in points)-F(sum(sum(c)**2 for c in zip(*points)),24)
    old = (24/mass)**276 * prod((points[i][0]-points[j][0])**2+
                                (points[i][1]-points[j][1])**2 for i,j in phase.edge)
    lower = F(int(floor),10**30)
    need(F(6133653,10**21) < lower/old-1 < (lower+F(1,10**30))/old-1
         < F(6133654,10**21), "relative improvement")
    return [6133653,6133654]


def geometry():
    def atan(q,n):
        return sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(n))
    need(16*atan(5,14)-4*atan(239,5) > PI_LO, "Machin")
    pi_hi = 16*atan(5,15)-4*atan(239,4)
    widths = list(map(F,(".39",".224",".85")))
    for k,name in enumerate(("inner-angle","outer-angle","center-angle")):
        t = EXTRA[name]
        n = [8,14,2][k]
        need(2*F(t[0])/F(t[k+1]) < widths[k]**2 and widths[k]*n < PI_LO, "steps")
    for name,values in CYCLES.items():
        need(list(map(F,values[:3])) == widths, "arc hypotheses")
    for x,n in [(F(204,1024),8),(F(58,512),14)]:
        need(2*(x-x**3/3+x**5/5-x**7/7)>pi_hi/n, "angle coverage")
    need(22*F(".213")**2 < 1 and 700*F(".003")**2 < F(".03"), "absorption")
    need(F(CYCLES["upper"][3]) == 0 and F(CYCLES["upper"][4]) < F(".005")-F(".005")**2/2,
         "relative global gap")
    need(SHAPE_GAP < F(".008865") == F(".04925")*F(CYCLES["shape"][3]),
         "shape cost")
    t = F(".0053")
    small,large = F(".203"),F(".283")
    need(F(".209")-t>small and F(".273")+t<large, "edge test radii")
    need((1-12*large**2)*small**2/8>F(1,6400), "turn exclusion")
    a,b,e = F(".0175"),F(".290"),F(".0171")
    need(2*t*t < (F(".44")*(a-a**3/6))**2 and b-b**3/3>a+F(".264"),
         "edge angle transfer")
    need(2*t*t < F(".0075")**2 and F(".0075") < F(".44")*e, "edge length transfer")
    need(F(".281")*F(".44")-F(".0075")>F(".116"), "actual displacement")
    need(F(".774")**2<F(".600") and F("1.397")**2>F("1.950"), "stretch")
    need(F(".774")/(1+e)>F(".760") and F("1.397")/(1-e)<F("1.422"), "stretch transfer")
    need(F("1.397")*e/(1-e)<F(".025"), "components")
    return dict(step_widths=list(map(str,widths)))


def verify_box(arg):
    exe,name,item = arg
    scale = ["1",".04","2"] if name=="diameter" and item[1]==3 else []
    p = subprocess.run([exe,*scale],input=encode(name,item),capture_output=True,text=True)
    fields = p.stdout.split()
    need(p.returncode == 0 and len(fields) == 5 and fields[0] == "PASS",
         f"{name} {item} {p.stdout} {p.stderr}")
    nodes,cut,good,depth = map(int,fields[1:])
    need(nodes == 2*(cut+good)-1 and depth <= 85, "subdivision tree")
    return name,[*map(str,item),nodes,cut,good,depth]


def defect_bounds():
    # In each row D <= d forces either the peak or a defect strictly above b.
    rows = []
    for d,b in [(220,77),(240,66),(260,54),(273,47),(280,42),(289,37),(300,29),(310,20),(313,17)]:
        x,y,s = F("9.4")*F(d+3,1000)**2,18*F(b,1000)**2,F(".987")
        need(d+b<=330 and x<s and (s-x)*(s-y)>=9*x*y, "defect threshold")
        rows.append([d,b])
    return rows


def run(work,jobs):
    exe = {}
    for label in ("cover","mesh"):
        exe[label] = work/(label + (".exe" if os.name == "nt" else ""))
        subprocess.run([os.environ.get("CXX","g++"), "-O3", "-std=c++20",
                        HERE/(label+".cpp"),"-o",exe[label]],check=True)
    data = dict(B=str(B), surviving=surviving(), geometry=geometry(), peak=phase.peak(),
                template=converted())
    data["relative_gain_times_10^21"] = compare(data["peak"]["floor_product_times_10^30"])
    print("PASS reference and geometric inequalities",flush=True)
    cards = {name:[] for name in [*CYCLES,*CARDS,*TAGS,*EXTRA,"diameter"]}
    tasks = [(exe["cover"],name,item) for name in cards for item in boxes(name)]
    with ProcessPoolExecutor(jobs) as pool:
        results = pool.map(verify_box,tasks,chunksize=3)
        shards = min(8,jobs)
        inputs = phase.mesh_input()
        def part(index):
            r = subprocess.run([exe["mesh"],str(index),str(shards)],input=inputs,capture_output=True,text=True)
            fields = r.stdout.split()
            need(r.returncode == 0 and len(fields)==12 and fields[0]=="PASS", f"mesh {index} {r.stderr}")
            return list(map(int,fields[1:]))
        with ThreadPoolExecutor(shards) as workers:
            rows = list(workers.map(part,range(shards)))
        for k in (5,8,10):
            need(len({row[k] for row in rows})==1,"same scalar tables")
        cells, excluded, local, depth, dist, scalar, count, shift, extra, turns, sectors = [
            (max if k in (3,4,5,7,8,10) else sum)(column) for k,column in enumerate(zip(*rows))]
        need(3*cells+4096 == 4*(excluded+local) and local>0, "phase cover")
        print("PASS phase mesh",cells,excluded,local,depth,dist,flush=True)
        data["mesh"] = dict(cells=cells, excluded=excluded, local=local, depth=depth, scalar_nodes=scalar)
        need(count>=16384 and (count-16384)%4==0 and 0<shift*1000<=3*(1<<49), "parity cover")
        data["parity"] = dict(cells=count, leaves=(3*count+16384)//4, scalar_nodes=extra,
                              defect_table_times_1000=defect_bounds())
        print("PASS opposite pairs",count,shift,flush=True)
        need(turns>=16384 and (turns-16384)%4==0 and sectors>0,"turn cover")
        data["turn"] = dict(cells=turns, leaves=(3*turns+16384)//4, scalar_nodes=sectors)
        print("PASS short edges",turns,flush=True)
        for name,row in results:
            cards[name].append(row)
            if len(cards[name]) == len(boxes(name)):
                print("PASS",name,flush=True)
    need(all(len(rows) == len(boxes(name)) for name,rows in cards.items()), "missing box")
    data["columns"] = "a b [step for cycles] segment_lo_or_index segment_hi_or_zero nodes exclusions positive_leaves depth"
    data["cards"] = cards
    data["nodes"] = sum(row[-4] for rows in cards.values() for row in rows)
    data["sha256"] = {name:sha256((HERE/name).read_bytes()).hexdigest() for name in
                      ["pair.py","arcs.py","phase.py","distance.py","verify.py","cover.cpp","mesh.cpp","anglebound.hpp",
                       "parity.hpp","spectrum.py","peak.json"]+[name+".json" for name in cards]}
    return data


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(Path(tmp),args.jobs)
    report = HERE/"verification_report.json"
    if args.record:
        report.write_bytes((json.dumps(result,indent=2)+"\n").encode())
    else:
        need(result == json.loads(report.read_bytes()), "report mismatch")
    print("PASS",result["nodes"],"nodes and phase cover.")
