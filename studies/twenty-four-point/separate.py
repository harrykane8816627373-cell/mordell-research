"""24 points: bound the joint cost, produce multipliers and replay them in an integer-only build.

First replay verify.py. This final step uses only the standard library and C++20.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from math import comb, factorial
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from arcs import base
from distance import distance_bound
from pair import CYCLES, F, HERE, read_cycle, poly, need
import phase

S = 1 << 44
FILES = ["separate.py", "separate.cpp", "edge_search.hpp", "edge_bounds.hpp",
         "verification_report.json", "short_edges.py"]


def cost(k):
    right = F(k, 1000)
    price, allowance = map(F, CYCLES["h33"][3:])
    _, d, _ = distance_bound(right, True, True)
    upper = allowance-price*(right-F(1, 1000))+F(".091")*d*d
    need(upper < F(".00703"), "joint upper bound")
    return [k, str(d), str(upper)]


def geometry():
    previous = json.loads((HERE/"verification_report.json").read_bytes())
    for name, digest in previous["sha256"].items():
        need(sha256((HERE/name).read_bytes()).hexdigest() == digest, name)
    t = previous["template"]
    need(F(t["split_lower"]) == F(".024") and F(t["split_cost_upper"]) < F(".045")
         and F(t["split_upper"]) < F(".273"), "input inequalities")
    x = F(".270")
    need(x-x**3/3+x**5/5 < F(".264") and 1+x*x < F("1.04")**2, "normal")
    need(F(".668")*F("1.422") < F(".95"), "stretch")
    need(F(".276") + F(".025") + F(".025") < F(".35")
         and F(".159") + F(".004") < F(".20")
         and F(".41") + F(".161") + F(".04") + F(".025") < F(".70"), "vertex domains")
    c = F(".41")
    need(F(169,459)*(c-c**3/6+c**5/120)/(1-c*c/2) < F(".161"), "central gauge")
    need(22 < 7*8*F(".4") and 22 < 7*14*F(".25"), "orientation rectangle")
    src = (HERE/"mesh.cpp").read_text(encoding="utf8")
    rows = src.split("constexpr Mode modes[]={")[1].split("};")[0].strip().splitlines()
    modes = []
    rates = [[0]*4 for _ in range(3)]
    for row in rows:
        m = re.fullmatch(r"\{([012]),(-?\d+),(-?\d+),(-?\d+)\},", row.strip())
        need(m is not None, "mode")
        g, p, q, h = map(int, m.groups())
        modes.append((g, p, q, h))
        need(p%2 == q%2 == 0 and abs(p) <= 8 and abs(q) <= 18, "mode frequencies")
        u, v = p+int(g == 2), q+int(g != 1)
        for k, f in enumerate((u, v, u*u, v*v)):
            rates[g][k] += abs(f*h)
    caps = [[136,799,341,1443], [77,243,187,1725], [227,227,227,227]]
    for g in range(3):
        need(all(r <= 1000*b for r,b in zip(rates[g],caps[g])), "point speeds")
        need(sum(abs(h) for j,p,q,h in modes if j == g) < 1300000, "amplitudes")
    for k, a in enumerate((600,2500,1300,8000)):
        need(sum(n*caps[g][k]**2 for g,n in enumerate((8,14,2))) < a*a, "speeds")
    need(F(33,20)**17/factorial(17) < F(2,10**11), "angular remainder")
    return modes


def radial(a,b,d,l):
    # Degree-five Bernstein coefficient l of ((1-x)*a+x*b)^d.
    return sum(a**(d-i)*b**i*comb(l,i)*comb(5-l,d-i) for i in range(d+1))/comb(5,d)


def integers(modes):
    spec, _ = read_cycle("h33")
    need(len(spec["Q"]) == 34 and spec["box"] ==
         [[F(".53"),F(".84")], [F("1.066"),F("1.33")], [F(".145"),F(".314")]], "domain")
    for matrix in spec["Q"]:
        for i in range(12):
            matrix[i][i] += F(1,500000000)
        poly.positive(matrix)
        for row in matrix:
            for q in row:
                v = q*10**13
                need(v.denominator == 1 and abs(v) <= 2*10**13, "matrix input")
                yield int(v)
    for v in phase.mesh_input().split()[:48]:
        yield round(F(int(v),32))
    yield len(modes)
    for row in modes:
        yield from row
    for (a,b),(c,d) in zip(spec["box"], spec["dom"]):
        for l in range(6):
            x,y = [(2*q-c-d)/(d-c) for q in (a,b)]
            _,u,v,w = [radial(x,y,j,l) for j in range(4)]
            _,h,i,j,k,m = [radial(a,b,o,l) for o in range(6)]
            for t in (1,u,2*v-1,4*w-3*u,h,i,j,k-F(45,23)*i,m-F(44,23)*j):
                yield round(S*t)
    for k in range(34):
        for j,row in enumerate(base(16)):
            for part in range(2):
                q = sum(F(row[h]*(-1)**(h//2),comb(16,j)*factorial(h))*F(k,20)**h
                        for h in range(part,17,2))
                yield round(q*S)


def run(args, work):
    need(1 <= args.jobs <= 64, "jobs")
    modes = geometry()
    data = " ".join(map(str, integers(modes)))+"\n"
    with ProcessPoolExecutor(args.jobs) as pool:
        budget = list(pool.map(cost, range(25,46)))
    print("PASS 21 cost intervals", flush=True)
    env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
    packet = args.check or args.save or work/"proof.bin"
    if args.save:
        need(not packet.exists(), "output already exists")
    results = []
    for suggest in (True, False):
        if suggest and args.check:
            continue
        exe = work/(("search" if suggest else "check") + (".exe" if os.name == "nt" else ""))
        flags = ["-O3", "-std=c++20"]
        if not args.serial:
            flags.append("-fopenmp")
        if suggest:
            flags.extend(["-DPROPOSE", "-fno-trapping-math", "-fassociative-math",
                          "-fno-signed-zeros"])
        subprocess.run([os.environ.get("CXX","g++"), *flags, HERE/"separate.cpp",
                        "-o", exe], check=True)
        print("Generating integer multipliers" if suggest else "Checking integer multipliers", flush=True)
        result = subprocess.run([exe, packet], input=data, capture_output=True, text=True, env=env)
        print(result.stdout, end="", flush=True)
        need(result.returncode == 0, result.stderr)
        fields = result.stdout.splitlines()[-1].split()
        need(len(fields) == 6 and fields[0] == "PASS", "missing certificate")
        cases, visited, skipped, passed, margin = map(int, fields[1:])
        need(packet.stat().st_size == cases*830*8 and passed > 0 and
             3*visited+57200 == 4*(skipped+passed) and F(margin,S) > F(".0071"), "coverage")
        results.append(fields)
    need(results[0] == results[-1], "integer replay mismatch")
    return dict(sha256={n:sha256((HERE/n).read_bytes()).hexdigest() for n in FILES},
                cost_columns=["1000 x right endpoint", "distance upper", "joint upper"],
                cost_intervals=budget, required_lower="71/10000", initial_cells=57200,
                run=dict(vertices_with_edge_and_sign=cases, cells=visited, excluded=skipped,
                         certified=passed, minimum_lower=str(F(margin,S))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--serial", action="store_true", help="compile C++ without OpenMP")
    parser.add_argument("--record", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--save", type=Path, help="keep the generated multipliers at a new path")
    group.add_argument("--check", type=Path, help="only use the integer build on these multipliers")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        proof = run(args, Path(folder))
    report = HERE/"separation_report.json"
    if args.record:
        report.write_bytes((json.dumps(proof,indent=2)+"\n").encode())
    else:
        old = json.loads(report.read_bytes())
        # Different floating proposals can yield different subdivision trees.
        for key in set(old) | set(proof):
            if key != "run":
                need(proof[key] == old[key], key)
    print("PASS separation of all competing global maximizers")
