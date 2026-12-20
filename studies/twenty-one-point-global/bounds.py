"""Exact arithmetic for the geometric implications of the 21-point certificates."""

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
    need(B == F("82.55716571337") and F(40, 21) < F("1.39") ** 2 < 2, "support")
    need((2 * F(".223")) ** 2 < F(1, 5), "at most one central point")
    wide = "0 .82 .82 1.39"
    mid = ".37 .82 .95 1.39 0 .14"
    tight = ".48 .82 1.01 1.39 0 .14"
    expected = {
        "count": ("-.008", "0", 1, -1, wide),
        "seven": ("-.008", "0", 1, 7, wide),
        "nine": ("-.02", "0", 1, 9, wide),
        "hole": ("-.025", "0", 1, 8, ".223 .82 .82 1.39"),
        "small": ("-.015", "0", 1, 6, ".223 .82 .82 1.39 0 .223 .223 .37"),
        "offset": ("-.003", "0", 1, 7, ".37 .82 .82 1.39 .14 .223"),
        "split": ("-.008", "0", 1, 7, ".37 .82 .82 1.39 0 .223 .82 .95"),
        "floorI": ("-.006", "0", 1, 6, mid + " .37 .486"),
        "floorO": ("-.014", "0", 1, 7, mid + " .95 1.01"),
        "inner": (".018", ".25", 1, 7, tight),
        "outer": (".0148", ".54", 1, 7, mid),
        "cycle": (".0064", ".28", 9, 7, tight),
    }
    need(set(expected) == set(PARAM) and ANG == dict(inner=0, outer=1), "kernel list")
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
        for a, m in enumerate((7, 13)):
            if kind == 9:
                h, centres = segments(7, a)
                n = (6, 4)[a]
                need(
                    list(centres) == list(range(1 - n, n, 2)) and n * h == F((".404", ".24")[a]),
                    "contiguous arcs",
                )
                want.extend((a, a, j, t, 0) for j in range(1, 1 + m // 2) for t in centres)
            elif ANG.get(name) == a:
                need(40 * F(2, 25) > F(22, 7), "variance domain")
                want.extend((a, a, -1, j, 0) for j in range(1, 40, 2))
            else:
                want.append((a, a, 0, -1, 1))
        if name == "nine":
            want = [(i, j, 0, x, x + 1) for i, j, _, _, _ in want for x in (-1, 0)]
        need(sorted(want) == sorted(jobs(name)), "pair domains")
    need(S == 2**42 and 4 + 75 * 23 < 2048, "net rounding")
    y = F(".78")
    low = F(4 * S // 20, S)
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

    k, h = 7, 13
    A, D, H, e, wi, wo = map(F, ".6332 1.18293 .01555 .004 .485 1.65".split())
    r, s, sigma, a, b, dr, dy, err, rk, rh, half = map(
        F, ".82 1.39 .156 .225 .166 .026 .0019 .0125 2.646 3.606 2.55".split()
    )
    need(rk**2 > k and rh**2 > h and half**2 > F(h, 2), "square roots")
    for m, key, w in [(k, "inner", ".404"), (h, "outer", ".24")]:
        need(2 * lim(key) < F(w) ** 2 and m * F(w) < PI_LO, "angular labels")
    need(
        lim("outer") < b * b and lim("cycle") + wo * e * k * b * b < sigma * sigma < wi * a * a,
        "completed square",
    )
    need(
        H * k * b + H * k * half * a * a / 2 < dr and e * k * half * a * a / 2 < dy,
        "mean Taylor errors",
    )
    need(
        A * r < wi * F("1.035") ** 2
        and s * (D + H) < wo * F("1.035") ** 2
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
        F(h, 2) * (H**2 + (D * e) ** 2) < F(".042") ** 2
        and F(".042") * (F(".003") + k * F(".013")) < F(".004"),
        "gauge correction",
    )
    R = F(".215")
    need(
        F("1.035") * sigma + dr + F("1.3") * dy + F(".001") + F(".004") + err < R,
        "transverse radius",
    )
    p = F(".0173")
    need(2 * (p - p**3 / 3) > F(22, 7) / 91 and 2 * p / (1 + p * p) > F(".034"), "sector")
    need(1 + p * p < F("1.01") ** 2 and F("1.01") < 2 * F(".54") and 1 + 24 * 2 * p < 3, "speed")
    need(
        2 * R * R < F(".093") < F(".305") ** 2 < F(".54") ** 2
        and 19 * R * R / F(".89") < F(".988"),
        "remainder",
    )
    eps = F("1e-53")
    need(16 * eps / F(".012") < F("2e-50") and 4 * eps * F("2e-50") / 3 < F("3e-103"), "transverse")
    need(
        F(".034") * F("4.2") * F("2.5e-10") > F("3.5e-11")
        and 4 * p * 5 * F("1e-11") + 6 * eps < F("4e-12"),
        "phase derivative",
    )
    need(F("3.5e-11") * F(".6") ** 2 - 6 * eps - F(".4") * F("4e-12") > F("1e-11"), "late phase")
    t = F("1e-41")
    need(
        t * (F("3.5e-11") * t - 6 * eps) > F("3e-103")
        and 3 * t + F("2e-50") + F("1e-60") < F("1e-40"),
        "early phase",
    )
    need(11 * F("1e-40") + F(1, 2**240) < F(1, 2**80), "endpoint cube")
    return dict(tube_radius=str(R), phase_upper="1e-41", endpoint_halfwidth="2^-80")
