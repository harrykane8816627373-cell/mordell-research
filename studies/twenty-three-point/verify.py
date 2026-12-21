"""Reconstruct the pointwise inequalities, the Taylor bounds and the exact comparison."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from math import prod
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import phase
from pair import (B, CARDS, CYCLES, EXTRA, F, HERE, PI_LO, TAGS, boxes, encode,
                  need, surviving)


def compare(floor):
    rows = json.loads((HERE.parent/"symmetry-breaking"/"integer_witnesses.json").read_bytes())["rows"]
    (points,) = [r["integer_points"] for r in rows if r["n"] == 23]
    need(len(points) == 23 and all(len(p) == 2 and all(type(x) == int for x in p)
                                   for p in points), "old witness")
    mass = sum(x*x+y*y for x,y in points)-F(sum(sum(c)**2 for c in zip(*points)),23)
    old = (23/mass)**253 * prod((points[i][0]-points[j][0])**2+
                                (points[i][1]-points[j][1])**2 for i,j in phase.edge)
    lower = F(int(floor),10**24)
    need(F(11783466,10**16) < lower/old-1 < (lower+F(1,10**24))/old-1
         < F(11783467,10**16), "relative improvement")
    return [11783466,11783467]


def geometry():
    def atan(q,n):
        return sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(n))
    need(16*atan(5,14)-4*atan(239,5) > PI_LO, "Machin")
    wi,wo = F(".545"),F("1.675")
    A,D,H,e = map(F,(".6399","1.18694",".00986",".00234"))
    x,y,k,g = map(F,CYCLES["cycle"])
    u,v,l,r = map(F,CYCLES["tube"])
    for name,i,d,n in [("inner-angle",1,x,8),("outer-angle",2,y,14)]:
        t = EXTRA[name]
        need(2*F(t[0])/F(t[i]) < d*d and d*n < PI_LO, "step separation")
    need(u <= x and v <= y and F("2.646")**2 > 7 and F("3.742")**2 > 14,
         "widths and roots")
    delta = F(".0062")
    loss = wo*8*e
    need(e*F("2.646") < delta, "angle offset")
    s2 = g/k+loss*y*y/2
    need(2*s2 < wi*u*u and (v/F("1.415")-delta)**2*wo > s2, "narrower steps")
    t,eps = F("1.64"), F(".000012")
    need(wo-t-loss > 0 and loss*delta**2+(loss*delta)**2/(wo-t-loss) < eps,
         "absorb angular remainder")
    s,a,b = map(F,(".096",".131",".082"))
    need(r/l+eps < s*s < min(wi*a*a,t*(b-delta)**2), "weighted errors")
    q = 8*H
    need(q*delta+4*H*F("2.646")*a*a < F(".0023") and
         4*e*F("2.646")*a*a < F(".00043"), "outer template")
    c,f = F("1.027")**2,F("1.604")
    need(A*F(".81") < wi and (D+H)*F("1.34") < f and
         (c-1)*(c*t-f-q*q) > q*q, "two variable bound")
    need(f < F("1.27")**2 and F("1.27")*F(".00043") < F(".00056")
         and F("3.742")*(H*e+(D+H)*e**2/2) < F(".00011"), "angle conversion")
    for n,R,d,z,root,cap in [(8,A,s,a,"2.829",".0027"), (14,D,F(".133"),b,"3.742",".0007")]:
        need(F(root)**2 > n and d*z+R*z**3/6 < F(cap)*(n*R-F(root)*d-R*z*z/2), "gauge")
    need(s+F("3.742")*H < F(".133") and 7*(H*H+(D*e)**2) < F(".028")**2 and
         F(".028")*(F(".0007")+8*F(".0034")) < F(".001"), "phase recentering")
    bound = F("1.027")*s+sum(map(F,(".0023",".00056",".00011",".001",".0021")))
    need(bound < F(".105"), "phase tube")
    p = F(".0281")
    need(2*(p-p**3/3) > F(22,7*56) and 2*p/(1+p*p) > F(".056"), "phase range")
    second = 23*(6*F(".154")**2/F(".48")**4+2*F(".018")/F(".48")**3)
    need(second+30*(F(".0033")+F(".057")**2) < 71 and F(71,8*80**2) < F(".002"),
         "interpolation")
    need(77*F(".105")**2 < F(".98")*F(".87"), "quartic absorption")
    return {"first_sigma_squared_upper":str(s2), "distance_upper":str(bound)}


def verify_box(arg):
    exe,name,item = arg
    p = subprocess.run([exe],input=encode(name,item),capture_output=True,text=True)
    fields = p.stdout.split()
    need(p.returncode == 0 and len(fields) == 5 and fields[0] == "PASS",
         f"{name} {item} {p.stdout} {p.stderr}")
    nodes,cut,good,depth = map(int,fields[1:])
    need(nodes == 2*(cut+good)-1 and depth <= 85, "subdivision tree")
    return name,[*map(str,item),nodes,cut,good,depth]


def run(work,jobs):
    exe = {}
    for label in ("cover","schur"):
        exe[label] = work/(label + (".exe" if os.name == "nt" else ""))
        subprocess.run([os.environ.get("CXX","g++"), "-O3", "-std=c++20",
                        HERE/(label+".cpp"),"-o",exe[label]],check=True)
    q,tau = phase.read_curve(8)
    data = dict(B=str(B), surviving=surviving(), geometry=geometry(), peak=phase.candidate(q))
    data["relative_gain_times_10^16"] = compare(data["peak"]["floor_delta_times_10^24"])
    print("PASS reference and geometric inequalities",flush=True)
    cards = {name:[] for name in [*CYCLES,*CARDS,*TAGS,*EXTRA]}
    tasks = [(exe["cover"],name,item) for name in cards for item in boxes(name)]
    with ProcessPoolExecutor(jobs) as pool:
        results = pool.map(verify_box,tasks,chunksize=3)
        data["force_error_exponent"] = phase.series(q,tau,8)
        data["phase_panels"] = [phase.scan(q,i,exe["schur"]) for i in range(4)]
        print("PASS torque, curvature and quartic forms",flush=True)
        for name,row in results:
            cards[name].append(row)
            if len(cards[name]) == len(boxes(name)):
                print("PASS",name,flush=True)
    need(all(len(rows) == len(boxes(name)) for name,rows in cards.items()), "missing box")
    data["columns"] = "a b [step for cycle/tube] segment_lo_or_index segment_hi_or_zero nodes exclusions positive_leaves depth"
    data["cards"] = cards
    data["nodes"] = sum(row[-4] for rows in cards.values() for row in rows)
    data["sha256"] = {name:sha256((HERE/name).read_bytes()).hexdigest() for name in
                      ["pair.py","arcs.py","phase.py","verify.py","cover.cpp","schur.cpp",
                       "path.json"]+[name+".json" for name in cards]}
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
    print("PASS",result["nodes"],"nodes and all four phase panels.")
