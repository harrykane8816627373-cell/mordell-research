"""Scalar implications in the fifteen-point proof, over the rationals."""

from fractions import Fraction as F
from kernels import need, B, PARAM, jobs, S


def scalars():
    need(B == F("47.58224312350") and PARAM == {
        "cut": ("-.02", "0", 1), "five": ("-.001", "0", 1),
        "rad": (".0024", ".095", 1), "angle": (".00068", ".12", 3),
        "mix": (".00077", ".14", 4)}, "target bounds")
    for key in PARAM:
        need(jobs(key) == [(0, 0, 0, -1, 1), (0, 1, 0, -1, 1), (1, 1, 0, -1, 1)],
             "full radial and cosine domains")
    need(F(28, 15) < F("1.37")**2 < 2, "support")
    y = F(".78")
    need(S == 2**42 and 1 + 75*23 < 2048 and F((4*S)//14, S) > F(".285"),
         "net and distance rounding")
    need(F(7, 9) < y and 2*y**151 / (151*(1-y**2)) < F(1, S)
         and 10*10000+100+2048*5+1 < 300000, "log error and leaf margin")

    h = F(".16")
    need(F(".0024")/F(".095") < h*h, "radial penalty")
    for r, width, lo, hi in [(F(".467"), h, F(".30"), F(".65")),
                             (F("1.133"), h+F(".033"), F(".93"), F("1.34"))]:
        need(lo < r-width and r+width < hi, "radius band")
    angle = F(".00068") / F(".12")
    for n, cost, m, diameter, lo, hi in [
        (4, F(".009"), F(".959"), F(".22"), F(".30"), F(".65")),
        (11, F(".0015"), F(".968"), F(".11"), F(".93"), F("1.34"))
    ]:
        need(1 - 2*angle/(n*n*cost) > m*m, "circular mean")
        t = n * diameter / 2
        need(0 < t < 1 and n*(1-m) < t*t - t**4/12 < 1, "phase diameter")
        need((hi-lo)**2 + hi**2*diameter**2 < F(4, 14), "injective labels")

    w, z = F(".239"), F(".875")
    need(F(".008")*4**3*(F(1, 2) - (4*F(".22"))**2/24) > w, "inner coercivity")
    need(F(".0015")*11**3*(F(1, 2) - (11*F(".11"))**2/24) > z, "outer coercivity")
    need(4*F(".004") == 2*F(".008") and F(11,2)*F(".008")**2 == 11*F(".000032"),
         "mixed square")
    loss = 8*F(".004")+1-z
    budget = F(".00077") / F(".14")
    sigma, a, b = F(".081"), F(".166"), F(".081")
    need(budget == F(".0055") and loss == F(".157"), "joint constants")
    need(angle/z < b*b and budget+loss*b*b < sigma*sigma < w*a*a, "norm bounds")
    eleven, half = F("3.317"), F("2.346")
    need(eleven**2 > 11 and half**2 > F(11,2), "square roots")
    need(F(".132")*b+F(".066")*eleven*a*a < F(".017")
         and F(".016")*half*a*a < F(".0011"), "averaged template")
    need(F(".467")*F(".65") < F("1.251")**2*w and
         F("1.34")*F("1.166") < F("1.251")**2, "polar norms")
    need(F("1.251")*(sigma+F(".0011"))+F(".017") < F(".12"), "template norm")
    need(F("1.133")*F(".008") == F(".009064") and
         eleven*(F(".033")*F(".008")+F("1.166")*F(".008")**2/2) < F(".0011"),
         "template linearization")
    for r, x, s, k, c, bound in [
        (F(".467"), a, sigma, 4, 2, F(".009")),
        (F("1.133"), b, sigma+eleven*F(".033"), 11, eleven, F(".002"))
    ]:
        need(s*x+r*x**3/6 < bound*(k*r-c*s-r*x*x/2), "angle of weighted mean")
    need(F(11,2)*(F(".033")**2+F(".009064")**2) < F(".081")**2
         and F(".081")*(F(".002")+4*F(".011")) < F(".0038"), "template rotation")

    R, x = F(".14"), F(".325")
    need(F(".12")+F(".0011")+F(".0038")+F(".012") < R, "curve proximity")
    p = F(".036")
    need(2*(p-p**3/3) > F(22, 7)/44 and F(".072")/(1+p*p) > F(".071"),
         "fundamental sector")
    need(1+p*p < F("1.01")**2 and F("1.01") < 2*F(".61")
         and 1+16*F(".072") < 3, "residual and derivative")
    need(2*R**2 < (F(".61")*x)**2, "relative perturbation")
    need(26*R**2*(F(".5")+F(".8")*x+2*x*x/(1-x)) < F(".55"), "cubic cancellation")
    eps = F("1e-60")
    need(4*eps*4/F(".45") < F("1e-58") and 4*eps*F("1e-58")/3 < F("2e-118"),
         "distance and value errors")
    need(F(".071")*F("1.8")*F("4e-8") > F("5e-9")
         and 2*F(".072")*F("2.1")*F("2e-9")+6*eps < F("7e-10"), "phase derivative")
    need(F("5e-9")*F(".6")**2-6*eps-F(".4")*F("7e-10") > F("1.5e-9"), "late phases")
    t = F("1e-50")
    need(t*(F("5e-9")*t-6*eps) > F("2e-118") and
         3*t+F("1e-58")+F("1e-60") < F("1e-49"), "early phases")
    mu, rho = F("2e-6"), F(".61")
    t = F(1, 8)
    need(2/(3*(1-t))+t*(2+t)**4/(4*(1-t)**2) < 2, "P3 error")
    need(F("5e-9") < min(rho/12,mu*rho**3/(6*15)), "endpoint radius")
    need(9*F("1e-49") < F("5e-9"), "endpoint gauge")
    return {"tube_radius": str(R), "phase_upper": "1e-50", "endpoint_radius": "5e-9"}
