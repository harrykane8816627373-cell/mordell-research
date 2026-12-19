"""Replay the eighteen-point proof with Python integers and the integer C++ cover."""

from pathlib import Path
from fractions import Fraction as F
import json, os, sys, tempfile, subprocess, hashlib
import concurrent.futures
from kernels import B, HERE, need, task, jobs, PARAM
import phase as ph
from bounds import scalars
import ward_test
import verify_all as local  # phase imports the sibling validated-maxima directory


ORDER = [11, 12, 13, 14, 15, 16, *range(11), 17]


def endpoint_matrix(boxes):
    # y_6=0 after relabeling. Matrix in the real-first coordinate convention.
    keep = [i for i in range(36) if i != 24]
    H = ph.matrix(boxes, [])[0]
    T = ph.lower([[H[i][j] for j in keep] for i in keep])
    for i in range(35):
        T[i][i] -= (ph.A + 9999999) // 10000000
    return T


def root_check(q):
    raw = json.loads((HERE / "roots.json").read_bytes())
    r, rival = raw["rows"]
    need(r["n"] == rival["n"] == 18, "point count")
    need(raw["center_exponent"] == 256 and raw["radius_exponent"] == 80
         and raw["matrix_exponent"] == 192 and ph.S == 2**384, "root box")
    need(r["classification"] == "strict_local_maximum_mod_rotation", "local certificate")
    broad = local.verify_row(r, raw)
    w2 = F(sum(a*a for line in r["whitener_numerators"] for a in line), 2**384)
    need(F(broad["whitened_negative_hessian_lower"]) > w2/10000000, "broad curvature")
    v = local.verify_row(r, dict(raw, radius_exponent=240))
    lo, hi = map(F, v["delta_interval"])
    L = "6458758177121349859461064577.75288072872811185495515559789841664275415"
    U = "6458758177121349859461064577.75288072872811185495515559789841664275416"
    old = local.verify_row(rival, dict(raw, radius_exponent=240))
    old_lo, old_hi = map(F, old["delta_interval"])
    need(F(old["positive_quadratic_form_lower"]) > 0, "unstable rival branch")
    need(1-old_hi/lo > F("2.76808e-10") and hi/old_lo-1 < F("2.76809e-10"), "rival log gap")
    need(F(L) < lo <= hi < F(U), "product bounds")
    # Positive Taylor terms, with a geometric bound starting at term 161.
    term = total = F(1)
    for k in range(1, 161):
        term = term * B / k
        total += term
    need(total + term * B / 161 / (1 - B / 162) < lo, "strict baseline")
    need(sorted(ORDER) == list(range(18)) and ORDER[6] == 0, "labeling")

    def coord(n):
        return ph.I.dyadic(n, 256) + ph.I(-(ph.S >> 240), ph.S >> 240)

    def branch(row, winner):
        mirror = ([0, 5, 4, 3, 2, 1] if winner else [5, 4, 3, 2, 1, 0]) + [6, *range(16,6,-1), 17]
        a = list(row["center_numerators"])
        a.insert(1, 0)
        centers = [(a[2*i], a[2*i + 1]) for i in ORDER]
        boxes = [ph.C(coord(x), coord(y)) for x, y in centers]
        for i, (x, y) in enumerate(centers):
            need(centers[mirror[i]] == (x, -y) and mirror[mirror[i]] == i,
                 "center reflection")
            need(boxes[i].norm().hi * 25 < 16*ph.S if i < 6 or i == 17 else
                 boxes[i].norm().lo * 25 > 16*ph.S, "radial group")
            if i != mirror[i]:
                need(abs(y) > 2**16, "off-axis vertex")
        need(boxes[0].a.lo > 0 and boxes[3].a.hi < 0 and boxes[6].a.lo > ph.S, "axial orientation")
        need(boxes[17].a.hi * 200 < -ph.S and boxes[17].a.lo * 1000 > -6*ph.S,
             "off-centre innermost point")
        return boxes

    branch(rival, False)
    boxes = branch(r, True)
    z = ph.world(q, ph.zero)[2]
    need(sum((a-b).size() for a, b in zip(z, boxes))*10**60 < ph.S, "curve at zero")
    need(max(b.norm().hi for b in boxes) < 4*ph.S, "radii")
    need(min((boxes[i]-boxes[j]).norm().lo for i, j in ph.edge)*10000 > 3136*ph.S,
         "endpoint distances")
    levels = [[17], [0], [1,5], [2,4], [3], [7,16], [9,14], [11,12], [10,13], [8,15], [6]]
    for first, second in zip(levels, levels[1:]):
        need(max(boxes[i].norm().hi for i in first) < min(boxes[j].norm().lo for j in second),
             "radial level separation")

    ph.eliminate(endpoint_matrix(boxes))
    return [L, U]


def coverage():
    # Generate inputs afresh. The solver does not read a saved tree or report.
    with tempfile.TemporaryDirectory() as td:
        binary = Path(td) / ("cover.exe" if os.name == "nt" else "cover")
        compiler = os.environ.get("CXX", "g++")
        subprocess.run(
            [compiler, "-std=c++20", "-O3", str(HERE / "cover.cpp"), "-o", str(binary)], check=True
        )

        def run(item):
            name, j, data = item
            res = subprocess.run(
                [str(binary)], input=data, capture_output=True, text=True
            )
            need(res.returncode == 0 and res.stdout.startswith("PASS "), name + str(j) + res.stderr)
            n, out, ok, h = map(int, res.stdout.split()[1:])
            need(n == 2 * (out + ok) - 1 and h <= 75, "full binary tree")
            return dict(kernel=name, domain=j, nodes=n, excluded=out, accepted=ok, depth=h)

        inputs = [(n, j, task(n, e)) for n in PARAM for j, e in enumerate(jobs(n))]
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
            return list(pool.map(run, inputs))


def main():
    q, tau = ph.read_curve()
    result = {"product_interval": root_check(q), "bootstrap": scalars()}
    result["ward_test"] = ward_test.check()
    result["angle_test"] = ward_test.angle_witness()
    print("Local certificate, symmetry, endpoint curvature and scalar checks passed.", flush=True)
    result["trees"] = coverage()
    need(len(result["trees"]) == 93, "all pair domains")
    result["total_nodes"] = sum(r["nodes"] for r in result["trees"])
    print("All pair domains passed:", result["total_nodes"], "nodes.", flush=True)
    result["residual_power_upper"] = ph.series(q, tau)
    result["template_millionths_upper"] = ph.scan(q, 128)
    result.update(
        root_halfwidth="2^-240",
        torque_intervals=1000,
        phase_intervals=128,
        curve_degree=100,
        quartic_matrix_dimension=666,
        force_error_upper="1e-53",
        rival_log_gap=["2.76808e-10", "2.76809e-10"],
        unresolved=0,
    )
    inputs = [
        HERE / x
        for x in [
            *[name + ".json" for name in PARAM],
            "roots.json",
            "arcs.py",
            "path.json",
            "kernels.py",
            "bounds.py",
            "cover.cpp",
            "phase.py",
            "verify.py",
            "ward_test.py",
            "audit.py",
        ]
    ]
    inputs.extend(
        HERE.parent / "validated-maxima" / x
        for x in ["dyadic.py", "verify_all.py"]
    )
    result["sha256"] = {
        f.relative_to(HERE.parent).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest()
        for f in inputs
    }
    if sys.argv[1:] == ["--record"]:
        (HERE / "verification_report.json").write_bytes((json.dumps(result, indent=2) + "\n").encode())
    print("PASS. All finite checks in the eighteen-point proof succeeded.", flush=True)


if __name__ == "__main__":
    main()
