"""Exact arithmetic for the geometric implications of the 22-point certificates."""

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
    need(B == F("89.08592167541") and F(42, 22) < F("1.39") ** 2 < 2, "support")
    need((F(".17") + F(".266")) ** 2 < F(4, 21), "separation for nine")
    need((F(".14") + F(".296")) ** 2 < F(4, 21), "separation for eight")
    need(
        all(((2 * m - 17) ** 2 >= 49) == (m not in range(6, 12)) for m in range(23)),
        "integral count",
    )
    wide = "0 .82 .82 1.39"
    mid = ".37 .82 .95 1.39 0 .14"
    tight = ".48 .82 1.01 1.39 0 .14"
    expected = {
        "count": ("-.009", "0", 1, -1, wide),
        "six": ("-.009", "0", 1, 6, wide),
        "seven": ("-.009", "0", 1, 7, wide),
        "ten": ("-.012", "0", 1, 10, wide),
        "eleven": ("-.03", "0", 1, 11, wide),
        "nineHole": ("-.002", "0", 1, 9, ".17 .82 .82 1.39"),
        "nine": ("-.006", "0", 1, 8, ".266 .82 .82 1.39 0 .17"),
        "center": ("-.004", "0", 1, 8, ".14 .82 .82 1.39"),
        "middle": ("-.008", "0", 1, 6, ".296 .82 .82 1.39 0 .14 .296 .37"),
        "split": ("-.003", "0", 1, 7, ".37 .82 .82 1.39 0 .14 .82 .95"),
        "floorI": ("-.008", "0", 1, 6, mid + " .37 .486"),
        "floorO": ("-.0025", "0", 1, 7, mid + " .95 1.01"),
        "inner": (".016", ".25", 1, 7, tight),
        "outer": (".011", ".54", 1, 7, tight),
        "cycle": (".004", ".28", 9, 7, tight),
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
        for a, m in enumerate((7, 14)):
            if kind == 9:
                h, centres = segments(7, a)
                n = (6, 4)[a]
                need(
                    list(centres) == list(range(1 - n, n, 2)) and n * h == F((".414", ".218")[a]),
                    "contiguous arcs",
                )
                want.extend((a, a, j, t, 0) for j in range(1, 1 + m // 2) for t in centres)
            elif ANG.get(name) == a:
                need(40 * F(2, 25) > F(22, 7), "variance domain")
                want.extend((a, a, -1, j, 0) for j in range(1, 40, 2))
            else:
                want.append((a, a, 0, -1, 1))
        if name in ("ten", "eleven"):
            want = [(i, j, 0, x, x + 1) for i, j, _, _, _ in want for x in (-1, 0)]
        need(sorted(want) == sorted(jobs(name)), "pair domains")
    need(S == 2**42 and 4 + 75 * 23 < 2048, "net rounding")
    y = F(".78")
    low = F(4 * S // 21, S)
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

    k, h = 7, 14
    A, D, H, wi, wo = map(F, ".6181 1.17482 .0202 .485 1.65".split())
    r, s, sigma, a, b, dr, rk, rh = map(F, ".82 1.39 .12 .173 .094 .022 2.646 3.742".split())
    need(rk**2 > k and rh**2 > h, "square roots")
    for m, key, w in [(k, "inner", ".414"), (h, "outer", ".218")]:
        need(2 * lim(key) < F(w) ** 2 and m * F(w) < PI_LO, "angular labels")
    need(lim("cycle") < sigma**2 < min(wi * a * a, wo * b * b), "tube norm")
    need(H * k * (b + rh * a * a / 2) < dr, "Taylor error")
    factor = F("1.03")
    need(A * r < wi * factor**2 and s * (D + H) < wo * factor**2, "polar comparison")
    for r0, x, d, n, c, limit in [
        (A, a, sigma, k, rk, F(".006")),
        (D, b, sigma + rh * H, h, rh, F(".002")),
    ]:
        need(d * x + r0 * x**3 / 6 < limit * (n * r0 - c * d - r0 * x * x / 2), "mean angle")
    p, dt = F(".113"), F(".000442")
    need(2 * (p - p**3 / 3) > F(22, 7) / 14 and p / 256 < dt, "sector and grid")
    need(H * rh * (F(".002") + k * (F(".008") + dt)) < F(".005"), "gauge correction")
    need(rk * r * dt < F(".001") and A < r, "projection error")
    R, local = F(".17"), F(".13")
    need(factor * sigma + dr + F(".005") + F(".001") + F(".015") < R, "tube")
    need(2 * R**2 < F(".058") and 2 * R**2 < F(".241") ** 2 < F(".51") ** 2, "tube weights")
    need(2 * local**2 < F(".034") and 2 * local**2 < F(".184") ** 2, "local weights")
    err = F(".000122")
    need(4 * (F(".01") * rk * F(".001") + R / 10**8) + F(".000015") < err, "linear term")
    need(1 - 21 * R**2 / F(".67") > F(".09") and err < 3 * F(".0004"), "far cells")
    need(err < F(".09") * F(".6") * F(".048") ** 2, "near cells")
    need(F(".048") + F(".064") < local and 45 * local**2 < 1, "identity")
    return dict(tube_radius=str(R), local_radius=str(local), phase_width=str(dt))
