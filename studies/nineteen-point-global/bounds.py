"""Rational checks of the localization and error budgets used in the proof."""

from fractions import Fraction as F
from kernels import PARAM, B, S, need, jobs


def scalars():
    spec = {
        "count": ("-.002", "0", 1, -1, "0 .8 .8 1.38"),
        "hole": ("-.09", "0", 1, 7, ".235 .8 .8 1.38"),
        "offset": ("-.007", "0", 1, 6, ".235 .8 .8 1.38 .14 .235"),
        "radial": (".009", ".5", 3, 6, ".331 .8 .8 1.38 0 .14"),
        "radius": (".0054", ".55", 3, 6, ".47 .785 .99 1.36 0 .14"),
        "angles": (".00052", ".35", 13, 6, ".525 .727 1.055 1.301 0 .1"),
    }
    need(set(PARAM) == set(spec) and B == F("70.03586529715"), "baseline and kernels")
    for name, (eta, lam, stage, count, bands) in spec.items():
        entry = PARAM[name]
        need(
            (eta, lam, stage, count) == entry[:4]
            and [F(v) for pair in entry[-1] for v in pair] == list(map(F, bands.split())),
            name,
        )
        g = len(entry[-1])
        need(
            sorted(jobs(name)) == [(a, b, -1, 1) for a in range(g) for b in range(a, g) if a != 2],
            "edge types",
        )
    need(S == 2**42 and 1 + 75 * 23 < 2048, "rounding")
    low, y = F(4 * S // 18, S), F(".78")
    need(
        F(7, 9) < y
        and (1 - low) / (1 + low) < y
        and 2 * y**151 / (151 * (1 - y * y)) < F(1, S)
        and 1 / (2 * low) < 3
        and 10 * 10000 + 100 + 2048 * 6 + 1 < 300000,
        "log error",
    )
    need(
        F(36, 19) < F("1.38") ** 2 < 2
        and 2 * F(".235") < F(".471")
        and F(".471") ** 2 < F(2, 9)
        and F(".471") - F(".14") == F(".331"),
        "support",
    )
    r, s, h = F(".62584"), F("1.1777"), F(".02266")
    for name, width, nxt in [("radial", ".135", "radius"), ("radius", ".1", "angles")]:
        w = F(width)
        (a, b), (c, d), (_, e) = PARAM[nxt][-1]
        need(
            F(PARAM[name][0]) / F(PARAM[name][1]) < w * w
            and F(a) < r - w
            and r + w < F(b)
            and F(c) < s - w - h
            and s + w + h < F(d)
            and w <= F(e),
            "radial bootstrap",
        )
    E = F(".00052") / F(".35")
    need(E < F(".0015") and E < F(".039") ** 2, "joint error")
    for k, cost, gap, maxr, spread, factor, loss in [
        (6, ".002", ".53", ".727", ".202", 97, ".09"),
        (12, ".0005", ".75", "1.301", ".246", 690, ".067"),
    ]:
        t = F(gap)
        need(1 - 2 * E / F(cost) / k**2 > F(".978") ** 2, "resultant")
        need(k * F(".022") < t * t / 2 - t**4 / 24, "angular lift")
        need(F(spread) ** 2 + (F(maxr) * 2 * t / k) ** 2 < F(2, 9), "distinct slots")
        need(
            (F(1, 2) - (2 * t) ** 2 / 24) * k**3 > factor and E < F(cost) * factor * F(loss) ** 2,
            "variance",
        )
    a, b = F(".09"), F(".067")
    need(F("3.465") ** 2 > 12 and F("2.45") ** 2 > 6 and F("3.465") * h < F(".079"), "amplitude")
    need(6 * h * b + 3 * h * F("3.465") * a * a < F(".012"), "radial approximation")
    K = F("2.15")
    need(
        F(".727") * r < K * K * 97 * F(".002") and F("1.301") * (s + h) < K * K * 690 * F(".0005"),
        "chord distances",
    )
    for k, ref, d, e, root, bound in [
        (6, r, F(".039"), a, F("2.45"), F(".002")),
        (12, s, F(".118"), b, F("3.465"), F(".001")),
    ]:
        need(
            d * e + ref * e**3 / 6 < bound * (k * ref - root * d - ref * e**2 / 2),
            "gauge adjustment",
        )
    du = F(".132") / 256
    need(2 * (F(".132") - F(".132") ** 3 / 3) > F(22, 7) / 12 and du < F(".000516"), "phase cover")
    need(
        F(".079") * (F(".001") + 6 * (F(".003") + du)) < F(".002")
        and r * F("2.45") * du < F(".001"),
        "template adjustment",
    )
    R = F(".14")
    need(K * F(".039") + F(".012") + F(".002") + F(".001") + F(".032") < R, "reference radius")
    p = F(".001")
    need(F(".727") * F("2.45") * du < p and 2 * R * R < F(".04") and F(".20") < F(".57"), "normal")
    err = 4 * (F(".006") * F("2.45") * p + F("1e-8") * R) + 15 * p * p
    need(
        err < F(".000076") < 3 * F(".0004")
        and 1 - 18 * R * R / F(".6") > F(".4")
        and F(".000076") < F(".4") * F(".6") * F(".018") ** 2,
        "transverse gain",
    )
    L = F(".118")
    need(
        F(".082") + F(".018") < L and 2 * L * L < F(".028") < F(".168") ** 2 and 70 * L * L < 1,
        "local uniqueness",
    )
    return dict(
        angular_budget=str(E),
        reference_radius=str(R),
        local_radius=str(L),
        gain_numerator_upper=str(err),
    )
