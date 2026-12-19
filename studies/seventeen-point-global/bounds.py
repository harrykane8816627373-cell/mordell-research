"""Rational checks for every numerical implication used in the proof."""

from fractions import Fraction as F
from kernels import B, S, PARAM, need, jobs
from arcs import segments


def scalars():
    need(B == F("58.290127815836") and F(32,17) < F("1.38")**2 < 2, "support")
    expected = {
        "count": ("-.003", "0", 1, -1, "0 .8 .8 1.38"),
        "five": ("-.003", "0", 1, 5, "0 .8 .8 1.38"),
        "hole": ("-.01", "0", 1, 6, ".25 .8 .8 1.38"),
        "offset": ("-.001", "0", 1, 5, ".25 .8 .8 1.38 .14 .25"),
        "radial": (".0041", ".21", 3, 5, ".36 .8 .8 1.38 0 .14"),
        "angle": (".00283", ".14", 4, 5, ".44 .78 .99 1.37 0 .16"),
        "narrow": (".00227", ".25", 3, 5, ".47 .76 .99 1.35 0 .14"),
        "cycle": (".00036", ".2", 5, 5, ".52 .715 1.04 1.302 0 .097"),
    }
    need(set(PARAM) == set(expected), "kernel list")
    for name, (eta, lam, kind, pop, bands) in expected.items():
        x = PARAM[name]
        need(x[:4] == (eta, lam, kind, pop) and
             [F(v) for pair in x[-1] for v in pair] == list(map(F, bands.split())), "kernel data")
        pairs = [(0,1)] + ([(0,2),(1,2)] if len(x[-1]) == 3 else [])
        want = [(a,b,0,-1,1) for a,b in pairs]
        if name != "cycle":
            want += [(a,a,0,-1,1) for a in (0,1)]
        else:
            for a, k, length, pieces in [(0,5,F(".37"),4),(1,11,F(".23"),2)]:
                h, centres = segments(a)
                need(h*pieces == length and centres == tuple(range(1-pieces,pieces,2)), "arcs")
                want += [(a,a,j,t,0) for j in range(1,1+k//2) for t in centres]
        need(sorted(want) == sorted(jobs(name)), "pair coverage")
    y = F(".78")
    need(S == 2**42 and 4+75*23 < 2048, "net rounding")
    need(F(7,9) < y and F(3,5) < y and 2*y**151/(151*(1-y**2)) < F(1, S)
         and 10*10000+100+2048*5+1 < 300000, "log error")
    need(F(".5")-F(".14") == F(".36"), "centre separation")
    for eta, lam, width, rlo, rhi, slo, shi in [
        (".0041",".21",".14",".47",".76",".99","1.35"),
        (".00227",".25",".096",".52",".715","1.04","1.302")
    ]:
        w = F(width)
        need(F(eta)/F(lam) < w**2, "radial bound")
        need(F(rlo) < F(".617")-w and F(".617")+w < F(rhi)
             and F(slo) < F("1.171")-w-F(".0335") and F("1.171")+w+F(".0335") < F(shi),
             "narrower bands")
    angle = F(".00283")/F(".14")
    for k, cost, m, diameter, low, high in [
        (5, F(".006"), F(".854"), F(".37"), F(".52"), F(".715")),
        (11, F(".0015"), F(".881"), F(".23"), F("1.04"), F("1.302"))
    ]:
        need(1-2*angle/(k*k*cost) > m*m, "circular mean")
        t = k*diameter/2
        need(0 < t < F(3,2) and k*(1-m) < t*t-t**4/12 < 2, "phase diameter")
        need((high-low)**2+high**2*diameter**2 < F(1,4), "injective labels")
        need(diameter < F(3,k), "oriented class")
    # Quadratic and quartic estimates for Y.
    y0 = F(".0015")*11**3/2
    w = (11*F(".23"))**2
    need(y0 == F(".99825") and y0*(1-w/12+w*w/360-w**3/20160) > F(".56")
         and -F(1,12)+w/180 < 0, "outer coarse")
    need(F(".0015")*11**4*13/24 < 12 and 1-y0 < F(".002"), "outer refined")
    budget = F(".00036")/F(".2")
    need(budget == F(".0018") and 5*F(".0056") == 2*F(".014")
         and F(25,2)*F(".0056") == F(".07")
         and F(11,2)*F(".014")**2 == 11*F(".000098") == F(".001078"), "joint square")
    d0 = F(".03285")
    need(d0*d0 > F(".001078"), "sine norm")
    loss = F(".51")
    for b in map(F, (".145",".11",".095",".09")):
        need((1-loss)*b > d0 and
             (1-loss)*b*b-2*d0*b+F(".001078") > budget, "angular bootstrap")
        loss = F(".072")+12*b*b
    sigma, a = F(".057"), F(".10")
    need(budget+loss*b*b < sigma**2, "joint radius")
    w = F(".006")*5**3/2
    need(w*(1-(5*F(".37"))**2/12) > F(".268")
         and sigma**2 < F(".268")*F(".111")**2, "inner coarse")
    need(w*(1-50*F(".111")**2/12) > F(".35") and sigma**2 < F(".35")*a*a, "inner refined")
    root11, half = F("3.317"), F("2.346")
    need(root11**2 > 11 and half**2 > F(11,2) and F("2.237")**2 > 5, "roots")
    need(F(".1675")*b+F(".08375")*root11*a*a < F(".018")
         and F(".035")*half*a*a < F(".00083"), "averaging")
    need(F(".617")*F(".715") < F(".35")*F("1.254")**2 and
         F("1.302")*F("1.2045") < F("1.254")**2, "polar distance")
    need(F("1.254")*(sigma+F(".00083"))+F(".018") < F(".091"), "template")
    need(F("1.171")*F(".014") == F(".016394") and
         root11*(F(".0335")*F(".014")+F("1.2045")*F(".014")**2/2) < F(".002"), "linearization")
    for r, x, s, k, c, bound in [
        (F(".617"), a, sigma, 5, F("2.237"), F(".0021")),
        (F("1.171"), b, sigma+root11*F(".0335"), 11, root11, F(".0013"))
    ]:
        need(s*x+r*x**3/6 < bound*(k*r-c*s-r*x*x/2), "mean angle")
    need(F(11,2)*(F(".0335")**2+F(".016394")**2) < F(".088")**2
         and F(".088")*(F(".0013")+5*F(".0034")) < F(".002"), "frame change")
    R, x = F(".12"), F(".288")
    need(F(".091")+2*F(".002")+F(".023") < R, "tube")
    p = F(".029")
    need(2*(p-p**3/3) > F(22,7)/55 and F(".058")/(1+p*p) > F(".057"), "sector")
    need(1+p*p < F("1.01")**2 and F("1.01") < 2*F(".59") and 1+18*F(".058") < 3, "speed")
    need(2*R**2 < (F(".59")*x)**2, "relative distance")
    need(70*R**2*(F(".5")+F(".8")*x+x*x+F("1.2")*x**3+2*x**4/(1-x)) < F(".88"),
         "cubic cancellation")
    eps = F("1e-53")
    need(4*eps*4/F(".12") < F("2e-51") and 4*eps*F("2e-51")/3 < F("3e-104"),
         "distance and value errors")
    need(F(".057")*3*F("1e-7") > F("1.7e-8")
         and 2*F(".058")*F("3.2")*F("6e-9")+6*eps < F("2.3e-9"), "phase derivative")
    need(F("1.7e-8")*F(".6")**2-6*eps-F(".4")*F("2.3e-9") > F("5e-9"), "late phase")
    t = F("1e-43")
    need(t*(F("1.7e-8")*t-6*eps) > F("3e-104")
         and 3*t+F("2e-51")+F("1e-60") < F("1e-42"), "early phase")
    t = F(1,8)
    need(2/(3*(1-t))+t*(2+t)**4/(4*(1-t)**2) < 2, "P3")
    need(11*F("1e-42") < F("1e-8") < min(F(".59")/12,F("6e-6")*F(".59")**3/102),
         "endpoint radius")
    return {"tube_radius": str(R), "phase_upper": "1e-43", "endpoint_radius": "1e-8"}
