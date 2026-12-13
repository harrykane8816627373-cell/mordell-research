"""Replay the eleven-point certificate from the repository root or any cwd."""

from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import json, os, sys, tempfile, subprocess, hashlib
import concurrent.futures
from kernels import B, HERE, need, task, jobs
import phase as ph
import verify_all as local  # phase imports the sibling validated-maxima directory


def root_check(q):
    raw = json.loads((HERE.parent / "validated-maxima/certificates.json").read_text())
    r = next(r for r in raw["rows"] if r["n"] == 11)
    need(raw["center_exponent"] == 256 and raw["radius_exponent"] == 80, "root box")
    need(r["classification"] == "strict_local_maximum_mod_rotation", "local certificate")
    v = local.verify_row(r, raw)
    lo, hi = map(F, v["delta_interval"])
    L = "3188832084931.503822348"
    U = "3188832084931.503822351"
    need(F(L) < lo <= hi < F(U), "product bounds")
    # exp(B) <= sum to 130 + a geometric bound starting at term 131.
    term = F(1)
    total = term
    for k in range(1, 131):
        term = term * B / k
        total += term
    need(total + term * B / 131 / (1 - B / 132) < lo, "strict baseline")
    a = list(r["center_numerators"])
    a.insert(1, 0)
    for i, j in enumerate([0, 2, 1, 5, 4, 3, 10, 9, 8, 7, 6]):
        need(a[2 * i] == a[2 * j] and a[2 * i + 1] == -a[2 * j + 1], "reflection")
    order = [4, 2, 1, 0, 5, 6, 7, 8, 9, 10, 3]

    def coord(n):
        return ph.I.dyadic(n, 256) + ph.I(-(ph.S >> 80), ph.S >> 80)

    z = ph.world(q, ph.zero)[2]
    boxes = [ph.C(coord(a[2 * i]), coord(a[2 * i + 1])) for i in order]
    need(sum((a - b).size() for a, b in zip(z, boxes)) * 10**20 < ph.S, "local root and curve")
    # Compare every pair apart from the reflection partners.
    for i, j in enumerate([0, 2, 1, 3, 10, 9, 8, 7, 6, 5, 4]):
        for k in range(i):
            if k == j:
                continue
            A, D = boxes[i].norm(), boxes[k].norm()
            need(A.hi < D.lo or D.hi < A.lo, "distinct radial levels")
    eps = ph.S // 10**8 + 1
    e = ph.I(-eps, eps)
    T = ph.lower(ph.matrix([v + ph.C(e, e) for v in z], [z])[0])
    for i in range(22):
        T[i][i] -= (ph.A + 1249) // 1250
    ph.eliminate(T)
    return [L, U]


def scalars():
    need(
        F(".00345") / F(".23") == F(".015") and F(".00151") / F(".095") < F(".016"),
        "first two bounds",
    )
    need(F(".001") / F(".2") == F(".005"), "tube bound")
    need(len(jobs("t2")) == 6, "cycle classes")

    # Check the pair-angle and sector bounds. All cos arguments here are < 1.4.
    def cos_up(t):
        return 1 - t * t / 2 + t**4 / 24

    def cos_lo(t):
        return cos_up(t) - t**6 / 720

    need(cos_up(3 * F(".46")) < F(".2"), "inner angle")
    need(F(".933") ** 2 < 1 - 2 * 256 * F(".016") / 64, "outer mean")
    need(2 * (1 - cos_up(4 * F(".19"))) > 8 * (1 - F(".933")), "outer angle")
    need(F(".26") ** 2 + (F(".59") * F(".46")) ** 2 < F(".4"), "inner separation")
    need(F(".34") ** 2 + (F("1.31") * F(".19")) ** 2 < F(".4"), "outer separation")
    need(F(".707") * (cos_lo(F(".19")) - F(".19")) > F(".55"), "outer step lower")
    need(F(".708") * (cos_up(F(".19")) + F(".19")) < F(".84"), "outer step upper")
    need(cos_lo(F(".19")) > F(".98"), "step four")
    need(-cos_lo(F(".46")) / 2 + F(".867") * F(".46") < -F(".02"), "inner upper")
    need(-cos_up(F(".46")) / 2 - F(".867") * F(".46") > -F(".89"), "inner lower")
    need(F(".016") * 27 * (F(".5") - (3 * F(".46")) ** 2 / 24) > F(".18"), "inner weight")
    need(F(".015") < F(".128") ** 2 and F(".015") < F(".126") ** 2, "radius cuts")
    need(
        min(F("1.138") - F(".041") - F(".97"), F("1.31") - F("1.138") - F(".041")) > F(".126"),
        "outer radius slack",
    )
    need(
        F(16, 3) * F(".19") ** 2 < F(".193") and F(".936") ** 2 > F(7, 8), "angular fourth moments"
    )
    need(F(".005") + F(".265") * F(28, 8) * F(".19") ** 2 < F(".4") ** 2, "initial norm bound")
    # Bootstrap the joint norm by rounding UP to a multiple of .0001.
    H = F(".4")
    steps = []
    for _ in range(9):
        b = H + F(".048")
        coeff = min(F(".193"), F(16, 3) * ((F(".024") + F(".936") * H) ** 2 + F(3, 8) * b * b))
        R = F(".005") + (F(".072") + coeff) * b * b
        H = F(1 + isqrt(int(10**8 * R)), 10000)
        need(H * H > R, "outward rounding")
        steps.append(str(H))
    need(H < F(".093"), "joint norm")
    s = F(".093")
    a = F(".22")
    b = F(".141")
    need(s * s < F(".18") * a * a and s + F(".048") == b, "angle norms")
    need(
        F(".123") * b + F(".174") * a * a < F(".026") and F(".072") * a * a < F(".0035"),
        "mixed bounds",
    )
    need(F("1.55") * s * s + F("2.82") * F(".026") ** 2 < F(".1245") ** 2, "template combination")
    need(F(".1245") + F("1.245") * F(".0035") < F(".129"), "template norm")
    need(
        F(".129") + F(".00375") + F(".14") * (F(".004") + 3 * F(".014")) + F(".02") < F(".165"),
        "slice radius",
    )
    need(F("1.733") ** 2 > 3 and F("2.829") ** 2 > 8 and F("1.415") ** 2 > 2, "radical bounds")
    need(F(".041") * F("1.5") * F("2.829") < F(".174"), "averaged cosine")
    need(
        F(".458") * F(".59") < F("1.55") * F(".18") and F("1.31") * F("1.179") < F("1.55"),
        "polar metric",
    )
    need(F(".55") * F("1.82") > 1 and F("1.245") ** 2 > F("1.55"), "completion of squares")
    need(
        F("2.829") * (F(".041") * F(".024") + F("1.179") * F(".024") ** 2 / 2) < F(".00375"),
        "linear template",
    )
    need(
        s * s / (2 * F(".424")) + F(".458") * a**3 / 6
        < F(".010") * (F("1.374") - F("1.733") * s - F(".458") * a * a / 2)
        and F(".424") ** 2 < F(".18"),
        "inner change of gauge",
    )
    d = s + F(".041") * F("2.829")
    need(
        d * b + F("1.138") * b**3 / 6
        < F(".004") * (F("9.104") - F("2.829") * d - F("1.138") * b * b / 2),
        "outer change of gauge",
    )
    need(
        2 * (F(".066") - F(".066") ** 3 / 3) > F(22, 7) / 24
        and F(".132") / (1 + F(".066") ** 2) > F(".13"),
        "phase range and derivative",
    )
    x = F(".325")
    need(F("1.415") * F(".165") / F(".72") < x, "pair perturbation")
    factor = F(".5") + F(".8") * x + 2 * x * x / (1 - x)
    need(32 * F(".165") ** 2 * factor < F(".94"), "fourth order bound")
    err = F(1, 10**26)
    need(
        4 * err * 4 / F(".06") < F("3e-24") and 4 * err * F("3e-24") / 3 < F("1e-48"),
        "stationary comparison",
    )
    need(
        F(".13") * F("1.3") * F(".00002") > F("3e-6")
        and 2 * F(".132") * F("1.5") * F("1e-6") + 6 * err < F("4e-7"),
        "derivative constants",
    )
    need(
        F("3e-6") * F(".6") ** 2 - 6 * err - F(".4") * F("4e-7") > F("9e-7"), "late phase exclusion"
    )
    t = F("3e-20")
    need(
        t * (F("3e-6") * t - 6 * err) > F("1e-48") and 3 * t + F("3e-24") < F("1e-18"),
        "early phase bound",
    )
    return steps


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
            c = "0.4" if name == "t2" and j >= 2 else "2"
            res = subprocess.run(
                [str(binary), "1", "1", c], input=data, capture_output=True, text=True
            )
            need(res.returncode == 0 and res.stdout.startswith("PASS "), name + str(j) + res.stderr)
            n, out, ok, h = map(int, res.stdout.split()[1:])
            need(n == 2 * (out + ok) - 1 and h <= 75, "full binary tree")
            return dict(kernel=name, domain=j, nodes=n, excluded=out, accepted=ok, depth=h)

        inputs = [
            (n, j, task(n, e)) for n in ["ex", "rad", "angle", "t2"] for j, e in enumerate(jobs(n))
        ]
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
            return list(pool.map(run, inputs))


def main():
    q, tau = ph.read_curve()
    result = {"product_interval": root_check(q), "bootstrap": scalars()}
    print("Local certificate, symmetry, endpoint curvature and scalar checks passed.", flush=True)
    result["trees"] = coverage()
    result["total_nodes"] = sum(r["nodes"] for r in result["trees"])
    print("All pair domains passed:", result["total_nodes"], "nodes.", flush=True)
    ph.series(q, tau)
    ph.scan(q, 128)
    result.update(phase_intervals=128, curve_degree=70, force_error_upper="1e-26", unresolved=0)
    inputs = [
        HERE / x
        for x in [
            "ex.json",
            "rad.json",
            "angle.json",
            "t2.json",
            "path.json",
            "kernels.py",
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
    print("PASS. All finite checks in the eleven-point proof succeeded.", flush=True)


if __name__ == "__main__":
    main()
