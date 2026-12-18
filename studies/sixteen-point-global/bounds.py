"""Scalar implications in the sixteen-point proof, over the rationals."""

from fractions import Fraction as F
from kernels import need, B, PARAM, jobs, S


def scalars():
    need(B == F("52.863440666223") and PARAM == {
        "ex": ("-.005", "0", 1), "rad": (".0022", ".095", 1),
        "angle": (".00064", ".12", 3), "mix": (".00070", ".14", 4)}, "target bounds")
    for key in PARAM:
        need(jobs(key) == [(0, 0, 0, -1, 1), (0, 1, 0, -1, 1), (1, 1, 0, -1, 1)],
             "full radial and cosine domains")
    need(F(30, 16) < F("1.37")**2 < 2, "support")
    y = F(".78")
    need(S == 2**42 and 1 + 75*23 < 2048 and F((4*S)//15, S) > F(".266"),
         "net and distance rounding")
    need(F(7, 9) < y and 2*y**151 / (151*(1-y**2)) < F(1, S)
         and 10*10000+100+2048*5+1 < 300000, "log error and leaf margin")

    h = F(".153")
    need(F(".0022")/F(".095") < h*h, "radial penalty")
    for r, width, lo, hi in [(F(".518"), h, F(".36"), F(".68")),
                             (F("1.154"), h+F(".021"), F(".97"), F("1.34"))]:
        need(lo < r-width and r+width < hi, "radius band")
    angle = F(".00064") / F(".12")
    for n, cost, m, diameter, lo, hi in [
        (5, F(".006"), F(".963"), F(".18"), F(".36"), F(".68")),
        (11, F(".0015"), F(".968"), F(".11"), F(".97"), F("1.34"))
    ]:
        need(1 - 2*angle/(n*n*cost) > m*m, "circular mean")
        t = n * diameter / 2
        need(0 < t < 1 and n*(1-m) < t*t - t**4/12 < 1, "phase diameter")
        need((hi-lo)**2 + hi**2*diameter**2 < F(4, 15), "injective labels")

    w, z = F(".29"), F(".875")
    need(F(".005")*5**3*(F(1, 2) - (5*F(".18"))**2/24) > w, "inner coercivity")
    need(F(".0015")*11**3*(F(1, 2) - (11*F(".11"))**2/24) > z, "outer coercivity")
    need(5*F(".0024") == 2*F(".006") and F(11,2)*F(".006")**2 == 11*F(".000018"),
         "mixed square")
    loss = F(25,2)*F(".0024")+1-z
    budget = F(".00070") / F(".14")
    sigma, a, b = F(".078"), F(".145"), F(".079")
    need(budget == F(".005") and loss == F(".155"), "joint constants")
    need(angle/z < b*b and budget+loss*b*b < sigma*sigma < w*a*a, "norm bounds")
    eleven, half = F("3.317"), F("2.346")
    need(F("2.237")**2 > 5 and eleven**2 > 11 and half**2 > F(11,2), "square roots")
    need(F(".105")*b+F(".0525")*eleven*a*a < F(".0121")
         and F(".015")*half*a*a < F(".00075"), "averaged template")
    need(F(".518")*F(".68") < F("1.255")**2*w and
         F("1.34")*F("1.175") < F("1.255")**2, "polar norms")
    need(F("1.255")*(sigma+F(".00075"))+F(".0121") < F(".112"), "template norm")
    need(F("1.154")*F(".006") == F(".006924") and
         eleven*(F(".021")*F(".006")+F("1.175")*F(".006")**2/2) < F(".00075"),
         "template linearization")
    for r, x, s, k, c, bound in [
        (F(".518"), a, sigma, 5, F("2.237"), F(".008")),
        (F("1.154"), b, sigma+eleven*F(".021"), 11, eleven, F(".002"))
    ]:
        need(s*x+r*x**3/6 < bound*(k*r-c*s-r*x*x/2), "angle of weighted mean")
    need(F(11,2)*(F(".021")**2+F(".006924")**2) < F(".055")**2
         and F(".055")*(F(".002")+5*F(".010")) < F(".0029"), "template rotation")

    R, x = F(".125"), F(".295")
    need(F(".112")+F(".00075")+F(".0029")+F(".004") < R, "curve proximity")
    p = F(".029")
    need(2*(p-p**3/3) > F(22,7)/55 and F(".058")/(1+p*p) > F(".057"),
         "fundamental sector")
    need(1+p*p < F("1.01")**2 and F("1.01") < 2*F(".60")
         and 1+18*F(".058") < 3, "residual and derivative")
    need(2*R**2 < (F(".60")*x)**2, "relative perturbation")
    need(44*R**2*(F(".5")+F(".8")*x+2*x*x/(1-x)) < F(".7"), "cubic cancellation")
    eps = F("1e-60")
    need(4*eps*4/F(".30") < F("1e-58") and 4*eps*F("1e-58")/3 < F("2e-118"),
         "distance and value errors")
    need(F(".057")*F("2.5")*F("2e-11") > F("2.8e-12")
         and 2*F(".058")*F("2.7")*F("1e-12")+6*eps < F("3.2e-13"), "phase derivative")
    need(F("2.8e-12")*F(".6")**2-6*eps-F(".4")*F("3.2e-13") > F("8e-13"), "late phases")
    t = F("1e-47")
    need(t*(F("2.8e-12")*t-6*eps) > F("2e-118") and
         3*t+F("1e-58")+F("1e-60") < F("1e-46"), "early phases")
    mu, rho = F("1.5e-9"), F(".60")
    t = F(1, 8)
    need(2/(3*(1-t))+t*(2+t)**4/(4*(1-t)**2) < 2, "P3 error")
    need(F("3e-12") < min(rho/12,mu*rho**3/(6*16)), "endpoint radius")
    need(9*F("1e-46") < F("3e-12"), "endpoint gauge")
    return {"tube_radius": str(R), "phase_upper": "1e-47", "endpoint_radius": "3e-12"}
