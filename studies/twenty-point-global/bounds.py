"""Rational scalar and domain checks for the two possible populations."""

from fractions import Fraction as F
from kernels import B, S, PARAM, PI_LO, ANG, need, jobs
from arcs import segments


def scalars():
    def atan(x):
        return sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(20))

    a, b = F(1, 5), F(1, 239)
    need(
        PI_LO < 16 * atan(a) - 4 * (atan(b) + b**41 / 41)
        and 16 * (atan(a) + a**41 / 41) - 4 * atan(b) < F(22, 7),
        "Machin bounds",
    )
    need(B == F("76.156508644568") and F(19, 10) < F("1.38") ** 2 < 2, "support")
    need(
        2 * F(".229") == F(".458")
        and F(".458") ** 2 < F(4, 19)
        and F(".458") - F(".14") == F(".318"),
        "one central point",
    )
    wide = "0 .82 .82 1.38"
    hole = ".229 .82 .82 1.38"
    mid = ".318 .82 .82 1.38 0 .14"
    b6 = ".395 .82 .955 1.38 0 .14"
    b7 = ".395 .82 .92 1.38 0 .14"
    c6 = ".48 .74 1 1.34 0 .13"
    c7 = ".425 .78 .955 1.38 0 .14"
    expected = {
        "cnt": ("-.006", "0", 1, -1, wide),
        "six": ("-.015", "0", 1, 6, wide),
        "hole6": ("-.012", "0", 1, 7, hole),
        "hole7": ("-.04", "0", 1, 8, hole),
        "off6": ("-.0003", "0", 1, 6, hole + " .14 .229"),
        "off7": ("-.002", "0", 1, 7, hole + " .14 .229"),
        "cross": ("-.001", "0", 1, 6, mid + " .78 .955"),
        "thin6": (".016", ".4", 3, 6, ".318 .82 .955 1.38 0 .14"),
        "r7": (".0255", ".4", 3, 7, mid),
        "tight6": (".0072", ".45", 3, 6, b6),
        "tight7": (".021", ".43", 3, 7, b7),
        "ina6": (".010", ".28", 1, 6, c6),
        "ang6": (".009", ".5", 1, 6, c6),
        "ina7": (".0143", ".22", 1, 7, b7),
        "ang7": (".0134", ".48", 1, 7, b7),
        "cyc6": (".0046", ".27", 9, 6, c6),
        "cyc7": (".0069", ".27", 9, 7, c7),
    }
    need(set(expected) == set(PARAM) and ANG == dict(ina6=0, ina7=0, ang6=1, ang7=1), "kernel list")
    for name, (eta, lam, kind, pop, bands) in expected.items():
        x = PARAM[name]
        need(
            x[:4] == (eta, lam, kind, pop)
            and [F(v) for pair in x[-1] for v in pair] == list(map(F, bands.split())),
            "kernel data",
        )
        pairs = [(0, 1)]
        if len(x[-1]) >= 3:
            pairs.extend([(0, 2), (1, 2)])
        if len(x[-1]) == 4:
            pairs.extend([(0, 3), (1, 3), (2, 3)])
        want = [(i, j, 0, -1, 1) for i, j in pairs]
        for a, m in enumerate((pop, 19 - pop)):
            if kind == 9:
                h, centres = segments(pop, a)
                n = (6, 4)[a]
                need(list(centres) == list(range(1 - n, n, 2)), "contiguous arcs")
                want.extend((a, a, j, t, 0) for j in range(1, 1 + m // 2) for t in centres)
            elif ANG.get(name) == a:
                need(40 * F(2, 25) > F(22, 7), "variance domain")
                want.extend((a, a, -1, j, 0) for j in range(1, 40, 2))
            else:
                want.append((a, a, 0, -1, 1))
        need(sorted(want) == sorted(jobs(name)), "pair domains")
    need(S == 2**42 and 4 + 75 * 23 < 2048, "net rounding")
    y = F(".78")
    low = F(4 * S // 19, S)
    need(
        F(7, 9) < y
        and (1 - low) / (1 + low) < y
        and 2 * y**151 / (151 * (1 - y**2)) < F(1, S)
        and 1 / (2 * low) < 3
        and 10 * 10000 + 100 + 2048 * 6 + 1 < 300000,
        "log error",
    )

    def lim(name):
        return F(PARAM[name][0]) / F(PARAM[name][1])

    need(lim("thin6") == F(".2") ** 2 and F(".609") - F(".2") > F(".395"), "first six")
    need(
        lim("r7") < F(".253") ** 2
        and F(".6498") - F(".253") > F(".395")
        and F("1.1915") - F(".253") - F(".0127") > F(".92"),
        "first seven",
    )
    need(
        lim("tight6") < F(".127") ** 2
        and F(".48") < F(".609") - F(".127")
        and F(".609") + F(".127") < F(".74")
        and F("1.1687") - F(".1545") > 1
        and F("1.1687") + F(".1545") < F("1.34"),
        "final six",
    )
    need(
        lim("tight7") < F(".222") ** 2
        and F(".6498") - F(".222") > F(".425")
        and F("1.1915") - F(".222") - F(".0127") > F(".955"),
        "final seven",
    )
    R = F(".215")
    for k, constants in [
        (
            6,
            ".609 1.1687 .0275 .0056 .46 1.575 .74 1.34 .135 .20 .135 .031 .0018 .0082 2.45 3.606 2.55",
        ),
        (
            7,
            ".6498 1.1915 .0127 .0059 .51 1.68 .78 1.38 .166 .233 .168 .021 .0028 .006 2.646 3.465 2.45",
        ),
    ]:
        A, D, H, e, wi, wo, r, s, sigma, a, b, dr, dy, err, rk, rh, half = map(F, constants.split())
        h = 19 - k
        need(rk**2 > k and rh**2 > h and half**2 > F(h, 2), "square roots")
        for side, m, key in [(0, k, "ina"), (1, h, "ang")]:
            step, midpoints = segments(k, side)
            width = step * len(midpoints)
            need(2 * lim(key + str(k)) < width**2 and m * width < PI_LO, "angular labels")
        need(
            lim("ang" + str(k)) < b * b
            and lim("cyc" + str(k)) + wo * e * k * b * b < sigma * sigma < wi * a * a,
            "completed square",
        )
        need(
            H * k * b + H * k * half * a * a / 2 < dr and e * k * half * a * a / 2 < dy,
            "mean Taylor errors",
        )
        need(
            A * r < wi * F("1.01") ** 2
            and s * (D + H) < wo * F("1.01") ** 2
            and s * (D + H) < F("1.3") ** 2,
            "polar comparison",
        )
        need(rh * (H * e + (D + H) * e * e / 2) < F(".001"), "template linearization")
        for r0, x, d, n, c, limit in [
            (A, a, sigma, k, rk, F(".010")),
            (D, b, sigma + rh * H, h, rh, F(".003")),
        ]:
            need(d * x + r0 * x**3 / 6 < limit * (n * r0 - c * d - r0 * x * x / 2), "mean angle")
        need(
            F(h, 2) * (H**2 + (D * e) ** 2) < F(".073") ** 2
            and F(".073") * (F(".003") + k * F(".013")) < F(".007"),
            "gauge correction",
        )
        need(
            F("1.01") * sigma + dr + F("1.3") * dy + F(".001") + F(".007") + err < R,
            "transverse radius",
        )
    p = F(".0203")
    need(2 * (p - p**3 / 3) > F(22, 7) / 78 and 2 * p / (1 + p * p) > F(".040"), "sector")
    need(1 + p * p < F("1.01") ** 2 and F("1.01") < 2 * F(".54") and 1 + 22 * 2 * p < 3, "speed")
    need(
        2 * R * R < F(".093") < F(".305") ** 2 < F(".54") ** 2
        and 19 * R * R / F(".89") < F(".988"),
        "remainder",
    )
    eps = F("1e-53")
    need(16 * eps / F(".012") < F("2e-50") and 4 * eps * F("2e-50") / 3 < F("3e-103"), "transverse")
    need(
        4 * p * 5 * F("1e-7") + 6 * eps < F("1e-7")
        and F("1e-7") + F("1e-56") + F("3e-103") < F("4.1914e-5"),
        "branch exclusion",
    )
    need(
        F(".040") * F("3.6") * F("3.8e-10") > F("5.4e-11")
        and 4 * p * 5 * F("1e-11") + 6 * eps < F("5e-12"),
        "phase derivative",
    )
    need(F("5.4e-11") * F(".6") ** 2 - 6 * eps - F(".4") * F("5e-12") > F("1e-11"), "late phase")
    t = F("1e-41")
    need(
        t * (F("5.4e-11") * t - 6 * eps) > F("3e-103")
        and 3 * t + F("2e-50") + F("1e-60") < F("1e-40"),
        "early phase",
    )
    need(11 * F("1e-40") + F(1, 2**240) < F(1, 2**80), "endpoint cube")
    return dict(tube_radius=str(R), phase_upper="1e-41", endpoint_halfwidth="2^-80")
