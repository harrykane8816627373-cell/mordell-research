"""Replay the fourteen-point proof with Python integers and the integer C++ cover."""

from pathlib import Path
from fractions import Fraction as F
import json, os, sys, tempfile, subprocess, hashlib
import concurrent.futures
from kernels import B, HERE, need, task, jobs, PARAM
import phase as ph
from bounds import scalars
import ward_test
import verify_all as local  # phase imports the sibling validated-maxima directory


ORDER = [2, 4, 5, 6, 0, 3, 7, 8, 9, 1, 10, 11, 12, 13]


def endpoint_matrix(boxes):
    # y_4=0 after relabeling. Matrix in the real-first coordinate convention.
    keep = [i for i in range(28) if i != 18]
    H = ph.matrix(boxes, [])[0]
    T = ph.lower([[H[i][j] for j in keep] for i in keep])
    for i in range(27):
        T[i][i] -= (ph.A + 499) // 500
    return T


def root_check(q):
    raw = json.loads((HERE.parent / "validated-maxima/certificates.json").read_bytes())
    r = next(r for r in raw["rows"] if r["n"] == 14)
    need(raw["center_exponent"] == 256 and raw["radius_exponent"] == 80
         and raw["matrix_exponent"] == 192 and ph.S == 2**384, "root box")
    need(r["classification"] == "strict_local_maximum_mod_rotation", "local certificate")
    broad = local.verify_row(r, raw)
    w2 = F(sum(a*a for line in r["whitener_numerators"] for a in line), 2**384)
    need(F(broad["whitened_negative_hessian_lower"]) > w2/500, "broad curvature")
    v = local.verify_row(r, dict(raw, radius_exponent=240))
    lo, hi = map(F, v["delta_interval"])
    L = "3163671705335223847.03904496156452519192613582348918380274923948871218"
    U = "3163671705335223847.03904496156452519192613582348918380274923948871220"
    need(F(L) < lo <= hi < F(U), "product bounds")
    # Positive Taylor terms, with a geometric bound starting at term 161.
    term = total = F(1)
    for k in range(1, 161):
        term = term * B / k
        total += term
    need(total + term * B / 161 / (1 - B / 162) < lo, "strict baseline")
    a = list(r["center_numerators"])
    a.insert(1, 0)
    need(sorted(ORDER) == list(range(14)) and ORDER[4] == 0, "labeling")
    centers = [(a[2*i], a[2*i + 1]) for i in ORDER]
    mirror = [0, 3, 2, 1, 4, 13, 12, 11, 10, 9, 8, 7, 6, 5]
    half = [2, 3, 0, 1, 9, 10, 11, 12, 13, 4, 5, 6, 7, 8]
    for i, (x, y) in enumerate(centers):
        need(centers[mirror[i]] == (x, -y) and centers[half[i]] == (-x, -y),
             "center symmetries")
        need(half[half[i]] == i and half[i] != i and mirror[mirror[i]] == i, "permutations")

    def coord(n):
        return ph.I.dyadic(n, 256) + ph.I(-(ph.S >> 240), ph.S >> 240)

    boxes = [ph.C(coord(x), coord(y)) for x, y in centers]
    z = ph.world(q, ph.zero)[2]
    need(sum((a-b).size() for a, b in zip(z, boxes))*10**50 < ph.S, "curve at zero")
    need(boxes[4].a.lo > ph.S and max(b.norm().hi for b in boxes) < 4*ph.S, "radii")
    need(min((boxes[i]-boxes[j]).norm().lo for i, j in ph.edge)*10000 > 4624*ph.S,
         "endpoint distances")
    levels = [[0, 2], [1, 3], [5, 8, 10, 13], [6, 7, 11, 12], [4, 9]]
    for first, second in zip(levels, levels[1:]):
        need(max(boxes[i].norm().hi for i in first) < min(boxes[j].norm().lo for j in second),
             "radial level separation")
    need(10*2**80 < 2**240, "regauging")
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
    print("Local certificate, symmetry, endpoint curvature and scalar checks passed.", flush=True)
    result["trees"] = coverage()
    need(len(result["trees"]) == 12, "all pair domains")
    result["total_nodes"] = sum(r["nodes"] for r in result["trees"])
    print("All pair domains passed:", result["total_nodes"], "nodes.", flush=True)
    result["residual_power_upper"] = ph.series(q, tau)
    result["template_millionths_upper"] = ph.scan(q, 256)
    result.update(
        root_halfwidth="2^-240",
        torque_intervals=1000,
        phase_intervals=256,
        curve_degree=100,
        force_error_upper="1e-34",
        unresolved=0,
    )
    inputs = [
        HERE / x
        for x in [
            "ex.json",
            "rad.json",
            "angle.json",
            "mix.json",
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
        for x in ["dyadic.py", "verify_all.py", "certificates.json"]
    )
    result["sha256"] = {
        f.relative_to(HERE.parent).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest()
        for f in inputs
    }
    if sys.argv[1:] == ["--record"]:
        (HERE / "verification_report.json").write_bytes((json.dumps(result, indent=2) + "\n").encode())
    print("PASS. All finite checks in the fourteen-point proof succeeded.", flush=True)


if __name__ == "__main__":
    main()
