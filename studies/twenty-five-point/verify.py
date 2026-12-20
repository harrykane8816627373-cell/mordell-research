"""Replay all bounds. Requires Python 3.10+ and a C++20 compiler with __int128."""
from concurrent.futures import ProcessPoolExecutor
from argparse import ArgumentParser
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
from math import factorial
import json
import os
import subprocess
import balls
from pair import (HERE, CARDS, TAGS, EXTRA, B, boxes, task, surviving, radial_ranges,
                  need, PI_LO, F, RATIO_GAP, TRIANGLE_GAP, TRIANGLE_COST)


def geometry():
    """Strict inequalities used by the separating-line argument."""
    def cos_lo(x):
        t = F(x)
        need(0 < t < 2, "cosine interval")
        return sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(6))

    limits = [TRIANGLE_GAP / TRIANGLE_COST]
    for name,n,k,g in [("middle-angle",8,1,"1.46"), ("outer-angle",14,2,".87")]:
        c = EXTRA[name]
        L = F(c[0])/F(c[k])
        limits.append(L)
        margin = F(g)-2*F(22,7)/n
        need(margin > 0 and margin**2 > 2*L, "angle gap")
    need(F("1.032")*cos_lo(".435") > F(".88"), "outer support")
    h, p, r, s = map(F, (".42", ".435", ".565", ".406"))
    need(r*cos_lo(".73") > h and r*cos_lo(".69") > p, "middle support")
    need(r*cos_lo(".77") > F(".4") and p*p-h*h < F(".114")**2, "abscissa")
    need(r*r-p*p > F(".114")**2, "ordinate sign")
    need((p-F(".4"))**2+s*s < F(1,6), "separation")
    need((p*p-s*s)/(2*h*s) < cos_lo("1.46"), "contradiction")
    return [str(x) for x in limits]


def verify_box(arg):
    exe, name, item = arg
    raw = task(name, item)
    proc = subprocess.run([exe], input=raw, capture_output=True, text=True)
    fields = proc.stdout.split()
    need(proc.returncode == 0 and len(fields) == 5 and fields[0] == 'PASS',
         f"{name} {item} {proc.stdout} {proc.stderr}")
    nodes, cut, good, depth = map(int, fields[1:])
    need(nodes == 2*(cut+good)-1 and depth <= 85, "subdivision tree")
    a,b,l,h = item
    return name, [a,b,str(l),str(h),nodes,cut,good,depth]


def run(work, jobs):
    exe = {}
    for label in ("cover", "schur"):
        exe[label] = work/(label + (".exe" if os.name == "nt" else ""))
        subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++20",
                        HERE/(label+".cpp"), "-o", exe[label]], check=True)
    data = {"B": str(B), "balls": balls.run(exe["schur"])}
    print("PASS candidate and five quartic bounds", flush=True)
    # Machin's identity with alternating lower and upper partial sums.
    def arc(k, n):
        return sum(F((-1)**j, k**(2*j+1)*(2*j+1)) for j in range(n))
    need(16*arc(5,14)-4*arc(239,5) > PI_LO, "pi lower bound")
    data["surviving_counts_and_initial_gap"] = surviving()
    data["open_intervals_inner_middle_outer"] = radial_ranges()
    need(balls.e_bounds(RATIO_GAP)[1] < F("1.016129"), "product ratio")
    data["final_log_gap"] = str(RATIO_GAP)
    data["angular_squared_error_limits"] = geometry()
    data["radial_squared_error_limit"] = str(F(EXTRA["radii"][0])/F(EXTRA["radii"][3]))
    cards = {name: [] for name in [*CARDS, *TAGS, "triangle", *EXTRA]}
    tasks = [(exe["cover"], name, item) for name in cards
             for item in boxes(name)]
    with ProcessPoolExecutor(jobs) as pool:
        for name, entry in pool.map(verify_box, tasks):
            cards[name].append(entry)
            if len(cards[name]) == len(boxes(name)):
                print("PASS", name, flush=True)
    need(all(len(rows) == len(boxes(name)) for name, rows in cards.items()),
         "complete cover")
    data["columns"] = "a b segment_lo segment_hi nodes distance_exclusions positive_leaves depth"
    data["cards"] = cards
    data["nodes"] = sum(row[4] for rows in cards.values() for row in rows)
    data["global_orbit_proved"] = False
    data["sha256"] = {name: sha256((HERE/name).read_bytes()).hexdigest() for name in
                      ["pair.py", "balls.py", "verify.py", "cover.cpp", "schur.cpp",
                       "comparisons.json"]+[name+".json" for name in cards]}
    return data


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(Path(tmp), args.jobs)
    report = HERE/"verification_report.json"
    if args.record:
        report.write_bytes((json.dumps(result, indent=2)+"\n").encode())
    else:
        need(result == json.loads(report.read_bytes()), "report mismatch")
    print("PASS", result["nodes"], "nodes. Global orbit uniqueness remains open.")
