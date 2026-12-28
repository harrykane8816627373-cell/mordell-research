"""Integer replay for Fourier displacement and vector bounds at 25 points."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from math import comb, factorial
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from cycles import read_cycle
from arcs import base
from concurrent.futures import ThreadPoolExecutor
import refine
import obstruction
from pair import F, HERE, poly, need, FINAL
import phase

S = 1 << 44


def geometry():
    src = (HERE/"mesh.cpp").read_text(encoding="utf8")
    rows = src.split("constexpr Mode modes[]={")[1].split("};")[0].strip().splitlines()
    modes = []
    rates = [[0]*4 for _ in range(3)]
    for row in rows:
        m = re.fullmatch(r"\{([012]),(-?\d+),(-?\d+),(-?\d+)\},", row.strip())
        need(m is not None, "mode")
        g, p, q, h = map(int, m.groups())
        modes.append((g, p, q, h))
        need(abs(p) <= 16 and abs(q) <= 28, "mode frequencies")
        u, v = p+int(g == 2), q+int(g != 1)
        for k, f in enumerate((u, v, u*u, v*v)):
            rates[g][k] += abs(f*h)

    caps = [[229,985,1047,4139], [134,443,533,4600], [359,389,770,1634]]
    for g in range(3):
        need(all(r <= 1000*b for r,b in zip(rates[g],caps[g])), "point speeds")
        need(sum(abs(h) for j,p,q,h in modes if j == g) < 1300000, "amplitudes")
    for k, a in enumerate((1200,3400,4000,21100)):
        need(sum(n*caps[g][k]**2 for g,n in enumerate((8,14,3))) < a*a,"speeds")
    return modes


def radial(a,b,d,l):
    # Degree-five Bernstein coefficient l of ((1-x)*a+x*b)^d.
    return sum(a**(d-i)*b**i*comb(l,i)*comb(5-l,d-i) for i in range(d+1))/comb(5,d)


def integers(modes):
    spec, gap = read_cycle("shape")
    need(len(spec["Q"]) == 24 and spec["box"] == FINAL and gap == F(".0241"),"inputs")
    for block in spec["Q"]:
        matrix = [row[:] for row in block]
        for i in range(12):
            matrix[i][i] += F(1,1000000000)
        poly.positive(matrix)
        for row in matrix:
            for q in row:
                v = q*10**13
                need(v.denominator == 1 and abs(v) <= 2*10**13, "matrix input")
                yield int(v)
    for v in phase.inputs().split()[:50]:
        yield round(F(int(v),32))
    yield len(modes)
    for row in modes:
        yield from row
    for (a,b),(c,d) in zip(spec["box"], spec["dom"]):
        for l in range(6):
            x,y = [(2*q-c-d)/(d-c) for q in (a,b)]
            _,u,v,w = [radial(x,y,j,l) for j in range(4)]
            _,h,i,j,k,m = [radial(a,b,o,l) for o in range(6)]
            for t in (1,u,2*v-1,4*w-3*u,h,i,j,k-F(47,24)*i,m-F(46,24)*j):
                yield round(S*t)
    for k in range(24):
        for j,row in enumerate(base(16)):
            for part in range(2):
                q = sum(F(row[h]*(-1)**(h//2),comb(16,j)*factorial(h))*F(k,20)**h
                        for h in range(part,17,2))
                yield round(q*S)


def constants():
    refine.geometry()
    previous = json.loads((HERE/"refinement_report.json").read_bytes())
    for name,digest in previous["sha256"].items():
        need(sha256((HERE/name).read_bytes()).hexdigest() == digest, name)
    need(F(22,7) < min(24*F(".132"),14*F(".225")), "phase range")
    for g,(n,v,y,t,b,step,cap) in enumerate((
            (8,F(1569,15500),298,900,35,45,400),
            (14,F(1498,34000),203,786,9,0,250),
            (3,F(4,15),422,895,205,89,800))):
        l,r = FINAL[g]
        A = F((737,1204,299)[g],1000)
        need(F(143,1000)*r*A < F((930,2400,195)[g],10000), "angle cost")
        h = F(y,1000)
        need((n-1)*v < n*h*h and n*v < F(t,1000)**2, "angle deviation")
        need((r-l)*F(t,2000)+r*h*v/6 < F(b,1000)*n*l*(1-h*h/2), "phase drift")
        need(y+b+step < cap, "vertex sector")
        if g != 1:
            need(n*r*A < F((5200,0,391)[g],1000), "cost interpolation")
    need(F(".0241")-F(".0006") < F(".117")*F(".449")**2, "D")
    need(285**2+118**2 < 309**2 and 885**2+365**2 < 960**2, "octagons")
    need(2*60**2 < 85**2 and 1050-85 == 965, "change of reference")
    need(940**2+210**2 < 965**2 and 885**2+365**2 < 965**2, "moving frame")
    need(422+205 < 650 and 25000+11000+11250 < 50000, "overlap")
    need(1315+2600+1374 < 5500 and 1315+2600+2*1374+5773 < 13000, "moving normal")
    need(2*749**2 > 1050**2 and 2*2249**2 > 3180**2, "scalar parameters")
    need(F("4.8")*F(".455")**2 < 1 and 6*154**2 > 40*1000, "absorption")


def excess_counts():
    need(2*759**2 > 1060**2 and 2*959**2 > 1335**2 and 2*2219**2 > 3125**2, "bins")
    need(F(".008")*154**2*6 > 1000, "residual")
    need(2*679**2 > 950**2 and 2*1209**2 > 1700**2 and 170*56 >= 9500, "relative bins")
    need((170-161)*4600 > 1161*35 and 161**2 > 100**2+11*120**2//10, "relative transfer")
    need(946**2+392**2 < 1025**2 and 865+35 == 900, "branches")
    need(F(".12")*F(".216")**2-F(1,6000) > F(".0054"), "triplet exclusion")
    result = {}
    for m in (130, 116, 110, 106, 103):
        t = F(10*m+35, 10000)**2
        lower = (F(".12")*F(".154")**2-F(1,6000))/(F("14.2")*t*(t-F(".09")**2))
        result[str(m)] = 1+lower.numerator//lower.denominator
    return result


def short_cover(work, jobs):
    # Extend the second phase cover. Keep mesh.cpp unchanged for the earlier replay.
    src = (HERE/"mesh.cpp").read_text(encoding="utf8")
    for key, replacement in (
        ("h*coeff/(2*T)", "h*coeff/(20*T)"),
        ("Y[i][j]=Y[j][i]=c*.5", "Y[i][j]=Y[j][i]=c*.05"),
        ("I step=0){", "I step=0,I margin=25,bool relative=false){"),
        ("I fac=up(step,step);", """
            I limit=relative ? max(step,17*root(d[i][j]+2)/100+1) : step;
            I fac=up(limit,limit);"""),
        ("T/40+400", "margin*T/1000+400"),
        ("I templateError(Chart &Z){", "V defect[n]; I templateError(Chart &Z){"),
        ("a+=(Z.w[i]*t-Z.z[i]).mass()+2;", """
        defect[i]=Z.w[i]*t-Z.z[i];
        a+=defect[i].mass()+2;"""),
        ("// Second cover.", '#include "excess.hpp"\n// Second cover.'),
        ("Z.quartic(2,140,99*S/1000+1);", "checkExcess(Z,dx,dy);"),
        ("    fillCaps(R0);", ""),
    ):
        need(src.count(key) == 1, key)
        src = src.replace(key, replacement)
    src = src[:src.index("    for(int i=shard")] + """
    I initial=scalarNodes;
    initExcess();
""" + src[src.rindex("    for(int i=shard"):]
    path = work/"short.cpp"
    path.write_bytes(src.encode())
    exe = compile_cpp(work, path, "short", [])
    data = phase.inputs()

    def shard(i):
        v = refine.invoke([exe, str(i), "32"], data, 9)
        need(v[:6] == [0]*6 and 3*v[6]+128 == 4*v[7] and v[8] > 0, "short cover")
        return v[6:]

    with ThreadPoolExecutor(jobs) as pool:
        rows = list(pool.map(shard, range(32)))
    need(len({v[2] for v in rows}) == 1, "scalar subdivision")
    return dict(phase_nodes=sum(v[0] for v in rows), phase_leaves=sum(v[1] for v in rows),
                scalar_nodes=rows[0][2])


def compile_cpp(work, path, stem, flags):
    exe = work/(stem+(".exe" if os.name == "nt" else ""))
    subprocess.run([os.environ.get("CXX","g++"), "-std=c++20", "-O3", "-I", HERE,
                    *flags, path, "-o", exe], check=True)
    return exe


def run(args, work):
    need(1 <= args.jobs <= 64, "jobs")
    constants()
    modes = geometry()
    obstruction_bounds = obstruction.verify(modes)
    print("PASS affine obstruction", obstruction_bounds, flush=True)
    three_fixed = obstruction.verify(modes, True)
    print("PASS three fixed sites", three_fixed, flush=True)
    data = " ".join(map(str, integers(modes)))+"\n"
    env = dict(os.environ, OMP_NUM_THREADS=str(args.jobs))
    packet = args.check or args.save or work/"proof.bin"
    axis = Path(str(packet)+".axial")
    if args.save:
        need(not packet.exists() and not axis.exists(), "output already exists")
    results = []
    for suggest in (True, False):
        if suggest and args.check:
            continue
        flags = [] if args.serial else ["-fopenmp"]
        if suggest:
            flags.extend(["-DPROPOSE", "-ffast-math", "-march=native"])
        exe = compile_cpp(work, HERE/"vectors.cpp", "search" if suggest else "check", flags)
        print("Generating multipliers" if suggest else "Integer replay", flush=True)
        result = subprocess.run([exe, packet], input=data, capture_output=True, text=True, env=env)
        print(result.stdout, end="", flush=True)
        need(result.returncode == 0, result.stderr)
        fields = result.stdout.splitlines()[-1].split()
        need(len(fields) == 7 and fields[0] == "PASS", "missing certificate")
        cases,visited,skipped,passed,margin,distance = map(int, fields[1:])
        need(packet.stat().st_size == cases*590*8 and passed > 0 and
             3*visited+72030 == 4*(skipped+passed) and F(margin,S) > F(".0241") and
             F(distance,S) > F(".0006"), "coverage")
        process = subprocess.run([exe,axis,"axial"], input=data, capture_output=True,
                                 text=True, env=env)
        print("Axial", process.stdout, end="", flush=True)
        extra = process.stdout.split()
        need(process.returncode == 0 and len(extra) == 4 and extra[0] == "PASS", process.stderr)
        vertices,cells,axial = map(int,extra[1:])
        need(vertices == 13*41*27 and cells == 12*40*27 and axis.stat().st_size == vertices*590*8
             and F(axial,S) > F(".0241"), "axial cover")
        results.append(fields+extra)
    need(results[0] == results[-1], "integer replay mismatch")
    print("Checking the three edge ranges", flush=True)
    short = short_cover(work, args.jobs)
    print("PASS weighted excess", short, flush=True)
    files = ["refinement_report.json", "vectors.py", "vectors.cpp", "vector_bounds.hpp",
             "vector_search.hpp", "obstruction.py", "doublet.json", "triplet.json", "excess.hpp"]
    return dict(sha256={n:sha256((HERE/n).read_bytes()).hexdigest() for n in files},
                initial_cells=72030, scale=S, distance_required=".0006", projection_required=".0241",
                run=dict(packets=cases, cells=visited, excluded_by_length=skipped, certified=passed,
                         minimum_projection=margin, minimum_distance=distance, minimum_axial=axial),
                axial=dict(edge=[0,22], bound='.094', central_bound='.086', packets=vertices,
                           cells=cells, strips=27),
                short_cover=short, projection_bounds=dict(edge_upper="1.409", axis=".285",
                    diagonal=".403", norm=".309"),
                other_orbit_necessary=dict(D_lower=".160", D_upper=".449",
                    template_edge_upper="1.044", change_lower=".1025",
                    joint=dict(change_lower=".0915", relative_lower=".161"),
                    excess_if_at_most=".130", edge_transfer=".0035", count_above=".0865",
                    counts_by_maximum_in_thousandths=excess_counts()),
                affine_relaxation_only_upper_millionths=obstruction_bounds,
                three_fixed=dict(affine_upper_millionths=three_fixed, count_at_least=17,
                                 weighted_sum_upper=".004", required_above=".0054"),
                global_orbit_proved=False)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--serial", action="store_true", help="compile without OpenMP")
    parser.add_argument("--record", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--save", type=Path, help="write packets to a new file and its .axial companion")
    group.add_argument("--check", type=Path, help="read saved multipliers without the search build")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        proof = run(args, Path(folder))
    report = HERE/"vector_report.json"
    if args.record:
        report.write_bytes((json.dumps(proof,indent=2)+"\n").encode())
    else:
        old = json.loads(report.read_bytes())
        # The solver may propose other packets and trigger different splits.
        for key in set(old) | set(proof):
            if key != "run":
                need(proof[key] == old[key], key)
    print("PASS necessary conditions. Global optimality and uniqueness remain open.")
