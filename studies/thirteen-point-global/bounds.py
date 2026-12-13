"""Rational checks on every dimension-dependent scalar used after the pair covers."""

from fractions import Fraction as F
from math import isqrt
from kernels import need, jobs, PARAM
import phase as ph


def scalars():
    need(
        PARAM
        == {
            "ex": ("-.008", "0", 1),
            "rad": (".0057", ".17", 1),
            "angle": (".00139", ".1", 3),
            "tube": (".000702", ".135", 2),
        },
        "kernel targets",
    )
    need(F(24, 13) < F("1.36") ** 2 and F(1, 3) > F(".333"), "initial cuts")
    need(F(".0057") / F(".17") < F(".184") ** 2, "radial localization")
    need(F(".504") - F(".184") >= F(".32") and F(".504") + F(".184") <= F(".69"), "inner band")
    need(F("1.153") - F(".026") - F(".184") >= F(".94"), "outer band")
    need(F(".00139") / F(".1") == F(".0139") and F(".000702") / F(".135") == F(".0052"), "costs")

    def cup(t):
        return 1 - t * t / 2 + t**4 / 24

    def clo(t):
        return cup(t) - t**6 / 720

    inner = F(".33")
    outer = F(".175")
    for n, floor, cost, limit in [
        (4, F(".898"), F(".0139") / F(".009"), inner),
        (9, F(".935"), F(".0139") * 729 / 2, outer),
    ]:
        need(1 - 2 * cost / n**2 > floor**2, "circular mean")
        need(n * (1 - floor) < 2 * (1 - cup(n * limit / 2)) < 1, "phase diameter")
    need(F(".37") ** 2 + F(".69") ** 2 * inner**2 < F(1, 3), "inner separation")
    need(F(".42") ** 2 + F("1.36") ** 2 * outer**2 < F(1, 3), "outer separation")
    bands = jobs("tube")
    need(
        len(bands) == 6
        and bands[:2] == [(0, 0, 0, -1, ".35"), (0, 1, 0, -1, 1)]
        and inner < F(".35"),
        "band list",
    )
    # On each of the four outer arcs the cosine is decreasing.
    t = outer
    for j, (a, b, k, l, h) in enumerate(bands[2:], 1):
        need((a, b, k) == (1, 1, j), "step")
        w = ph.u[4 + j]
        lo, hi = F(w.a.lo, ph.S), F(w.a.hi, ph.S)
        s = F(w.b.hi, ph.S)
        need(0 < t < F(3, 9) and 0 < w.b.lo, "arc in (0, pi)")
        need(F(l) < min(lo * clo(t), lo * cup(t)) - s * t, "cosine lower")
        need(F(h) > max(hi * clo(t), hi * cup(t)) + s * t, "cosine upper")
    weight = F(".218")
    need(F(".008") * 64 * (F(1, 2) - (4 * inner) ** 2 / 24) > weight, "inner coefficient")
    need((9 * outer) ** 2 / 12 < F(".207") and F(".943") ** 2 > F(8, 9), "outer remainder")
    need(
        F(".014") ** 2 * F(9, 2) == 9 * F(".000098") and F(".007") * 8 == F(".056"),
        "angular square",
    )
    need(F(".03") ** 2 > F(".014") ** 2 * F(9, 2), "sine norm")
    H = F(".4")
    need(F(".0052") + F(".263") * 4 * outer**2 < H * H, "initial norm")
    steps = []
    for _ in range(8):
        b = H + F(".03")
        e = min(F(".207"), F("6.75") * ((F(".014") + F(".943") * H) ** 2 + b * b / 3))
        r = F(".0052") + (F(".056") + e) * b * b
        H = F(isqrt(int(10**8 * r)) + 1, 10**4)
        need(H * H > r, "outward rounding")
        steps.append(str(H))
    s, a, b = F(".085"), F(".183"), F(".115")
    need(H < s and s * s < weight * a * a and s + F(".03") == b, "angular norms")
    need(F(".104") * b + F(".156") * a * a < F(".018"), "radius error")
    need(
        F("2.122") ** 2 > F(9, 2) and F(".014") * 2 * F("2.122") * a * a < F(".002"), "angle error"
    )
    need(
        F(".504") * F(".69") < F("1.61") * weight and F("1.36") * F("1.179") < F("1.61"),
        "polar metric",
    )
    need(F(".61") * F("1.64") > 1 and F("1.27") ** 2 > F("1.61"), "completed square")
    need(
        F("1.61") * s * s + F("2.64") * F(".018") ** 2 < (F(".115") - F("1.27") * F(".002")) ** 2,
        "template",
    )
    need(
        F("1.153") * F(".014") == F(".016142")
        and 3 * (F(".026") * F(".014") + F("1.179") * F(".014") ** 2 / 2) < F(".0015"),
        "linearization",
    )
    need(
        F(".466") ** 2 < weight
        and s * s / (2 * F(".466")) + F(".504") * a**3 / 6
        < F(".005") * (F("2.016") - 2 * s - F(".504") * a * a / 2),
        "inner gauge",
    )
    d = s + F(".026") * 3
    need(
        d * b + F("1.153") * b**3 / 6 < F(".002") * (F("10.377") - 3 * d - F("1.153") * b * b / 2),
        "outer gauge",
    )
    need(F(9, 2) * (F(".026") ** 2 + F(".016142") ** 2) < F(".065") ** 2, "size and derivative")
    R = F(".16")
    need(
        F(".115") + F(".0015") + F(".065") * (F(".002") + 4 * F(".007")) + F(".027") < R,
        "distance to curve",
    )
    p = F(".044")
    need(
        2 * (p - p**3 / 3) > F(22, 7) / 36 and F(".088") / (1 + p * p) > F(".087"),
        "phase range and derivative",
    )
    need(
        1 + p * p < F("1.01") ** 2 and F("1.01") < 2 * F(".68") and 1 + 14 * F(".088") < 3,
        "curve estimates",
    )
    x = F(".334")
    need(2 * R**2 < (F(".68") * x) ** 2, "pair perturbation")
    need(28 * R**2 * (F(".5") + F(".8") * x + 2 * x * x / (1 - x)) < F(".8"), "quartic bound")
    err = F("1e-34")
    need(
        4 * err * 4 / F(".2") < F("1e-31") and 4 * err * F("1e-31") / 3 < F("1e-64"),
        "stationary comparison",
    )
    need(
        F(".087") * F("1.9") * F("2e-7") > F("3e-8")
        and 2 * F(".088") * F("2.1") * F("1e-8") + 6 * err < F("4e-9"),
        "torque",
    )
    need(F("3e-8") * F(".6") ** 2 - 6 * err - F(".4") * F("4e-9") > F("9e-9"), "late phases")
    t = F("1e-25")
    need(
        t * (F("3e-8") * t - 6 * err) > F("1e-64") and 3 * t + F("1e-31") < F("1e-24"),
        "early phases",
    )
    return steps
