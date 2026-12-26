"""Check the conversion from the shape certificate to the phase template."""

from math import isqrt
import re
import json
import phase as ph

from pair import CYCLES, EXTRA, F, HERE, SHAPE_GAP, need


def root(x):
    return F(isqrt(int(x*10**24))+1, 10**12)


def aligned(modes):
    raw = json.loads((HERE/"peak.json").read_bytes())
    norm2 = ph.zero
    for g,n in enumerate((8,14,2)):
        w = ph.C(ph.one)
        for j in range(n):
            t = ph.C()
            for (h,p,q),v in modes.items():
                if h != g:
                    continue
                f = (q-p,-q,p)[g]
                a = ph.C(ph.one)
                for _ in range(f%n):
                    a = a*w
                t = t+a*(ph.num(v.numerator)/v.denominator)
            x,y = raw[(0,8,22)[g]+j]
            z = ph.C(ph.I.dyadic(x,300),ph.I.dyadic(y,300))*w.conj()
            need(z.a.lo>ph.S//5 and 10*z.b.magnitude()<z.a.lo, "order and mean directions")
            norm2 += (z-t).norm()
            w = w*ph.unit(n)
    need(norm2.hi*10**6<ph.S, "peak template distance")


def distance_bound(limit, fitted=False, split=False):
    a,b = F(".276"),F(".159")
    for j,name,cap in [(1,"inner-angle",a*a),(2,"outer-angle",b*b),(3,"center-angle",F(1,3))]:
        t = EXTRA[name]
        need(F(t[0])/F(t[j]) <= cap, "sorted angular errors")
    need(root(7*34)<F("15.43"), "mixed derivative")
    r8,y8 = (F(".0134"),F(".00465")) if fitted else (F(".021"),F(".002"))
    shift8 = root(7*(F(".018")**2+y8**2))
    speed = F(".026")+8*r8
    mixed = 2*F(".013")*r8
    loss8 = F(".036")+8*y8
    def polar(x,y):
        return (limit+F(".65")*F(".034")*x*x+F("1.75")*loss8*y*y
                +mixed*(F("15.43")*y+34*y*y))
    energy = polar(a,b)
    for _ in range(4):
        a = min(a,F(".034")+root(energy/F(".65")))
        b = min(b,shift8+root(energy/F("1.75")))
        energy = polar(a,b)
    need(energy<F(".24")**2, "polar errors")
    kappa = F("1.08")
    for k,w,c in [(F(".132"),F(".65"),F(".751")*F(".84")),
                  (speed,F("1.75"),F("1.231")*F("1.33"))]:
        need((kappa**2-1)*(kappa**2*w-c-k*k)>k*k, "angular shear")
    need(F(".227")*F(".314")<F(".095"), "central angular weight")
    need(shift8 < F(".05"), "outer shift")
    # Linearize R(t) exp(i t) at 0, then evaluate the affine function at xi.
    remainder = root(((F(".312")/2+F(".132")+F(".751")/2)*F(".017")*F(".034"))**2
                     +(((F(".052")+64*r8)/2+speed+F("1.231")/2)*(F(".018")+y8)*shift8)**2)
    # Use the total radial errors when bounding the two mean directions.
    tilt=[]
    for n,dev,x,r,h,cap in [
            (8,root(4*F(".054")**2+8*F(".006")**2)+F(".132")*a,a,".6906",".84",".025"),
            (14,root(7*(F(".013")**2+r8**2))+speed*b,b,"1.197","1.33",".004")]:
        r,h,cap = map(F,(r,h,cap))
        d = root(energy)+dev
        weight,shift = (F(".65"),F(".034")) if n==8 else (F("1.75"),shift8)
        cross = min(x*root(energy), shift*root(energy)+energy*root(1/weight)/2)
        tilt.append((cross+dev*x+r*x**3/6)/(n*r-root(n)*d-h*x*x/2))
        need(tilt[-1]<cap,"group orientation")
    need((8*a)**3/48<F(".225"), "eighth harmonic imaginary part")
    need(F(".417")**2<F(4,23), "sum of central radii")
    # 1 - cos t + sin t - t first increases, then decreases.
    end = F("2.208")
    need(8*a <= end and end**2/2-end**4/24+end**6/720-end**8/40320
         - end**3/6+end**5/120-end**7/5040 > 0, "eighth harmonic sector")
    inner = EXTRA["inner-angle"]
    need(4*F(inner[0])/F(inner[1]) < F(".304"), "eighth harmonic average")

    # Keep both signs of every Fourier mode.
    src = (HERE/"mesh.cpp").read_text(encoding="utf8")
    table = src.split("constexpr Mode modes[]={")[1].split("};")[0].strip().splitlines()
    modes = {}
    for row in table:
        m = re.fullmatch(r"\{([012]),(-?\d+),(-?\d+),(-?\d+)\},",row.strip())
        need(m is not None, "mode format")
        g,p,q,v = map(int,m.groups())
        need((g,p,q) not in modes and p%2==0 and q%2==0, "distinct even frequencies")
        need((g!=0 or q%14==0) and (g!=1 or (q-p)%8==0) and
             (g!=2 or p==q==0), "cyclic relabeling")
        modes[g,p,q] = F(v,10**6)
    aligned(modes)
    U = {(0,0,0):F(".6906"),(1,0,0):F("1.197"),(2,0,0):F(".227")}
    for g in (0,1):
        radial,angle = {},{}
        for e in [-1,1]:
            if g==0:
                radial[e*2,0],radial[e*4,0] = F(".027"),F("-.003")
                angle[e*2,0] = -e*F(".017")/2
            else:
                radial[e*2,e*2],radial[0,e*8] = F(".013")/2,r8/2
                angle[e*2,e*2],angle[0,e*8] = -e*F(".009"),-e*y8/2
        for (p,q),v in radial.items():
            U[g,p,q] = U.get((g,p,q),0)+v
        for (l,m),t in angle.items():
            U[g,l,m] += U[g,0,0]*t
            for (p,q),v in radial.items():
                key = (g,p+l,q+m)
                U[key] = U.get(key,0)+t*v*(1-(p-q if g==0 else q))
    terms = [[F(0)]*8,[F(0)]*14]
    changing = []
    for key in modes.keys() | U.keys():
        g,p,q = key
        if g==2:
            continue
        j = (q-p,-q)[g]%len(terms[g])
        t,u = modes.get(key,0),U.get(key,0)
        angle = abs(int(g==0)-p+q)*tilt[0]+abs(int(g==1)-q)*tilt[1]
        if not p and not q:
            error = abs(u-t)
        elif not u or not t or u*t<0 or g==1 and abs(q-p)>8:
            error = abs(u)+abs(t)
        elif g==1 and abs(q-p)==8:
            changing.append((g,j,abs(p),u,t,angle,True))
            continue
        else:
            need((g==0 or q==p) and abs(p) in (2,4,6), "mean factor")
            changing.append((g,j,abs(p),u,t,angle,False))
            continue
        terms[g][j]+=error
    need(modes[2,0,0]==F(".226913"), "C coefficient")
    need(2*max(F(".314")-F(".227"),F(".227")-F(".145"))**2<F(".13")**2,"C radii")
    if fitted:
        kappa = F("1.092")
        def absorb(w,h,b,g,t,k,c):
            # Reserve just the angular weight needed by the shear estimate.
            margin = w-h-c/kappa**2-k*k/(kappa**2-1)
            need(margin>0, "angular absorption")
            return h*b*b+g*t+(2*h*b+g)**2/(4*margin)
        loss = (absorb(F(".65"),F(".65")*F(".034"),F(".034"),0,0,
                       F(".132"),F(".751")*F(".84"))
                +absorb(F("1.75"),F("1.75")*loss8+34*mixed,shift8,
                        mixed*F("15.43"),root(7)*y8,speed,F("1.231")*F("1.33")))
        need(loss < F(".00114"), "completed squares")
        energy = limit+loss
    if split:
        need(fitted, "split cost")
        return split_bound(limit, a, terms, changing, remainder)
    worst = F(0)
    count = 0
    for i in range(41):
        l,h=F(i,100),F(i+1,100)
        tan_upper=(h-h**3/6+h**5/120)/(1-h*h/2)
        attenuation = {k:(1-(k*h)**2/2+(k*h)**4/24-(k*h)**6/720,
                          min(F(1),1-(k*l)**2/2+(k*l)**4/24)) for k in (0,2,4,6)}
        for j in range(13):
            r,s = F(j,100),F(j+1,100)
            pair = r*r+F(".19")*l*l
            if energy<=pair:
                continue
            count += 1
            shift = min(F(169,459),root(2)*s/F(".417"))*tan_upper
            budget = [row[:] for row in terms]
            for group,col,k,u,t,v,eighth in changing:
                angle = v+k*shift
                if eighth:
                    need(k in (0,2) and u*t>0 and attenuation[k][0]>0, "eighth term")
                    # |Im B8| <= 1 - Re B8.
                    cap = min(F(".304"),4*a*a)
                    imag = min(cap,(8*a)**3/48)
                    error = max(root((u*f*(1-c)-t)**2+(u*f*d)**2+
                                     u*f*t*((1-c)*angle**2+2*d*angle))
                                for f in attenuation[k]
                                for c,d in [(0,0),(imag,imag),(cap,imag)])
                else:
                    error = max(root((u*f-t)**2+max(0,u*t*f)*angle**2)
                                for f in attenuation[k])
                budget[group][col]+=error
            transfer = root(sum(len(row)*sum(t*t for t in row) for row in budget))
            active = kappa*root(energy-pair)+remainder
            central = (s+root(2)*F(".000087"))**2 + 2*F(".314")*F(".227")*h*h
            result = root((active+transfer)**2+central)
            worst = max(worst,result)
    return energy,worst,count



def sharp_loss(kappa):
    # Group I. R is increasing in cos(2u). Bound its angular derivative.
    for j in range(-500,500):
        x,y = F(j,500),F(j+1,500)
        need((1-min(x*x,y*y))*(F(".108")-F(".048")*x)**2 < F(".118")**2, "inner derivative")
    need(F(".6906")+F(".054")-F(".006") < F(".739"), "inner radius")
    m = F(".65")-F(".0221")-F(".739")*F(".84")/kappa**2-F(".118")**2/(kappa**2-1)
    need(m>0,"inner absorption")
    inner = F(".0221")*F(".034")**2+(F(".0221")*F(".034"))**2/m
    # Group O. Gradient at the reference, before Taylor remainders.
    w,t,r,mu = map(F,("1.75",".018",".00465",".0003484"))
    need(mu==2*F(".013")*F(".0134") and F("1.197") + F(".013") + F(".0134")<F("1.224"),
         "outer parameters")
    z = root(7*(t*t+r*r))
    a,b = w*2*t*t,w*8*r*r
    c,d = 3*mu-w*(2*t*r-8*r*t),5*mu-w*(2*t*r+8*r*t)
    tail = w*(4*t+64*r)*(t+r)
    linear = root(7*((a+abs(d))**2+b*b+c*c))+(tail+68*mu)*z
    constant = F(7,2)*((abs(c)+3*mu)*r+b*t)+(tail/3+34*mu)*z*z
    h = w*(2*t+8*r)+34*mu
    m = w-h-F("1.224")*F("1.33")/kappa**2-F(".1332")**2/(kappa**2-1)
    need(m>0 and linear<F(".00825") and constant<F(".000108"), "outer absorption")
    loss = inner + constant + linear**2/(4*m)
    need(loss<F(".000339"),"split losses")
    return loss


def split_bound(limit, a, terms, changing, remainder):
    kappa = F("1.08")
    loss = sharp_loss(kappa)
    t = F(".41")
    r = (1-t*t/6+t**4/120)/(1-t*t/2)
    need(root(2)*r < F("4.16")*2*F(".417")*F(".435") and F(".435")**2 < F(".19"),
         "central tilt")
    # H = central part of the cost. Split the inner angular norm as well.
    energy = limit+loss
    worst = F(0)
    count = 0
    need(0 < energy < F(".05") and a<=F(".276"), "split ranges")
    for i in range(100):
        H = F(i,2000)
        if H>=energy:
            break
        L = energy-H
        U = H+F(1,2000)
        shift = F("4.16")*U
        c2 = min(F(1,6),U/F(".19"))
        low = {k:max(F(-1),1-k*k*c2/2) for k in (0,2,4,6)}
        for j in range(28):
            x = F(j,100)
            if x>a:
                break
            # A lower bound for the inner share including its loss allowance.
            y = min(a,x+F(".01"))
            floor = max(F(0), F(".65")*max(F(0),x-F(".034"))**2-F(".0221")*y*y)
            if floor>L:
                continue
            count += 1
            budget = [row[:] for row in terms]
            cap = min(F(".304"),4*y*y)
            imag = min(cap,(8*y)**3/48)
            for group,col,k,u,t,v,eighth in changing:
                angle = v+k*shift
                if eighth:
                    need(k in (0,2) and u*t>0 and low[k]>0, "eighth mode")
                    error = max(root((u*f*(1-c)-t)**2+(u*f*d)**2+
                                     u*f*t*((1-c)*angle**2+2*d*angle))
                                for f in (low[k],1)
                                for c,d in [(0,0),(imag,imag),(cap,imag)])
                else:
                    error = max(root((u*f-t)**2+max(0,u*t*f)*angle**2)
                                for f in (low[k],1))
                budget[group][col]+=error
            I,O = [root(len(row)*sum(t*t for t in row)) for row in budget]
            cross = (root(L*(I*I+O*O)) if floor*(I*I+O*O) <= L*I*I
                     else I*root(floor)+O*root(L-floor))
            active = root(kappa*kappa*L+I*I+O*O+2*kappa*cross)+remainder
            central = (root(U)+root(2)*F(".000087"))**2
            result = root(active*active+central)
            worst = max(worst,result)
    return energy,worst,count


def converted():
    energy,worst,count = distance_bound(SHAPE_GAP/F(CYCLES["shape"][3]))
    _,small,_ = distance_bound(F(".013"))
    need(0<worst<F(".313") and 0<small<F(".2"), "distance bounds")
    lam0,cap0 = map(F,CYCLES["tight"][3:])
    lam1,cap1 = map(F,CYCLES["joint"][3:])
    high,low = cap0/lam0,F(".0216")
    budget,far,_ = distance_bound(high,True)
    _,near,_ = distance_bound(low,True)
    need(0<far<F(".289") and 0<near<F(".209"), "recalibrated distance")
    gap = cap1-lam1*low
    r = F(".00384")
    need(0<gap==F(".0038308")<r-r*r/2, "improved global bound")
    lam,cap = map(F,CYCLES["h33-shape"][3:])
    price,bound = map(F,CYCLES["h33"][3:])
    threshold = F(".024")
    _,outer,n1 = distance_bound(cap/lam,True,True)
    _,inner,n2 = distance_bound(threshold,True,True)
    need(0<inner<F(".209") and 0<outer<F(".273"), "split distance bounds")
    ratio = F(".002927")
    new_gap = bound-price*threshold
    need(new_gap==F(".002922") < ratio-ratio*ratio/2, "degree 33 relative gap")
    return dict(split_upper=str(outer),split_at_threshold=str(inner),split_boxes=[n1,n2],
                split_lower=str(threshold),split_cost_upper=str(cap/lam),log_gap_33=str(new_gap),
                polar_squared=str(energy), distance_upper=str(worst),
                unique_within="209/1000", central_boxes=count, at_cost_013=str(small),
                fitted_budget=str(budget), fitted_lower=str(low), fitted_upper=str(high),
                at_lower=str(near), at_upper=str(far), global_log_gap=str(gap))
