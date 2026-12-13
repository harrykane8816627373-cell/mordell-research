"""Replay the thirteen-point proof with Python integers and the integer C++ cover."""

from pathlib import Path
from fractions import Fraction as F
import json, os, sys, tempfile, subprocess, hashlib
import concurrent.futures
from kernels import B, HERE, need, task, jobs, PARAM
import phase as ph
from bounds import scalars
import verify_all as local  # phase imports the sibling validated-maxima directory


def root_check(q):
    raw = json.loads((HERE.parent / "validated-maxima/certificates.json").read_bytes())
    r = next(r for r in raw["rows"] if r["n"] == 13)
    need(raw["center_exponent"] == 256 and raw["radius_exponent"] == 80, "root box")
    need(r["classification"] == "strict_local_maximum_mod_rotation", "local certificate")
    local.verify_row(r, raw)
    v = local.verify_row(r, dict(raw, radius_exponent=240))
    lo, hi = map(F, v["delta_interval"])
    L = "24573385435537039.9506665450671653252534925895022786168171695686640044"
    U = "24573385435537039.9506665450671653252534925895022786168171695686640046"
    need(F(L) < lo <= hi < F(U), "product bounds")
    # exp(B) <= sum to 160 + a geometric bound starting at term 161.
    term = F(1)
    total = term
    for k in range(1, 161):
        term = term * B / k
        total += term
    need(total + term * B / 161 / (1 - B / 162) < lo, "strict baseline")
    a = list(r["center_numerators"])
    a.insert(1, 0)
    order = [9, 10, 11, 7, 12, 0, 1, 2, 3, 4, 5, 6, 8]
    mirror = [3, 2, 1, 0, 4, 12, 11, 10, 9, 8, 7, 6, 5]

    def coord(n):
        return ph.I.dyadic(n, 256) + ph.I(-(ph.S >> 240), ph.S >> 240)

    z = ph.world(q, ph.zero)[2]
    boxes = [ph.C(coord(a[2 * i]), coord(a[2 * i + 1])) for i in order]
    unit = boxes[4].conj() * (1 / ph.sqrt_ball(boxes[4].norm()))
    need(
        sum((a - unit * b).size() for a, b in zip(z, boxes)) * 10**50 < ph.S,
        "rotated root and curve",
    )
    for i, j in enumerate(mirror):
        need((q[0][i] - q[0][j].conj()).size() == 0, "reflection of endpoint")
        for k in range(i):
            if k != j:
                A, D = boxes[i].norm(), boxes[k].norm()
                need(A.hi < D.lo or D.hi < A.lo, "distinct radial levels")
    eps = ph.S // 10**10 + 1
    e = ph.I(-eps, eps)
    T = ph.lower(ph.matrix([v + ph.C(e, e) for v in z], [z])[0])
    for i in range(26):
        T[i][i] -= (ph.A + 99999) // 100000
    ph.eliminate(T)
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
            c = "0.4" if name == "tube" and j >= 2 else "2"
            res = subprocess.run(
                [str(binary), "1", "1", c], input=data, capture_output=True, text=True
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
    print("Local certificate, symmetry, endpoint curvature and scalar checks passed.", flush=True)
    result["trees"] = coverage()
    need(len(result["trees"]) == 15, "all pair domains")
    result["total_nodes"] = sum(r["nodes"] for r in result["trees"])
    print("All pair domains passed:", result["total_nodes"], "nodes.", flush=True)
    ph.series(q, tau)
    ph.scan(q, 128)
    result.update(
        root_halfwidth="2^-240",
        torque_intervals=1000,
        phase_intervals=128,
        curve_degree=70,
        force_error_upper="1e-34",
        unresolved=0,
    )
    inputs = [
        HERE / x
        for x in [
            "ex.json",
            "rad.json",
            "angle.json",
            "tube.json",
            "path.json",
            "kernels.py",
            "bounds.py",
            "cover.cpp",
            "phase.py",
            "verify.py",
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
        (HERE / "verification_report.json").write_text(
            json.dumps(result, indent=2) + "\n", encoding="utf-8"
        )
    print("PASS. All finite checks in the thirteen-point proof succeeded.", flush=True)


if __name__ == "__main__":
    main()
