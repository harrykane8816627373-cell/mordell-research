// For z = (increment)/(reference edge), write u=|z|, h=Re(z)/u,
// k=2h+u and a=1+uk. The exact remainder divided by |z|^4 is
// 1/2 - k^2/a + k^4 * integral_0^1 s^3/(1-s+sa)^2 ds.
struct Caps { I radial, transverse; };
Caps caps[267]{};
I scalarNodes=0;
I integralCap(I a){
    constexpr int grids=4096, steps=4096;
    static I values[4*grids]{};
    int k=a/(S/grids);
    need(k>0&&k<4*grids,"integral range");
    if(values[k])return values[k];
    a=k*(S/grids);
    W total=0;
    for(int i=1;i<=steps;i++){
        I s=i*(S/steps),d=S-s+product(s,a);
        total+=ratio(product(product(s,s),s),product(d,d))+1;
    }
    return values[k]=total/steps+1;
}
bool certify(I x,I y,I l,I r,I amin,Caps cap,int depth){
    ++scalarNodes;
    I lo=2*l+x,hi=2*r+y;
    I a=S+min(product(lo,x),product(lo,y))-1;
    I b=S+max(product(hi,x),product(hi,y))+1;
    if(b<amin)return true;
    a=max(a,amin);
    I upper=integralCap(a);
    auto value=[&](I v){return S/2-ratio(v,b)+up(up(v,v),upper);};
    auto squareLo=[](I x,I y){return x<=0&&0<=y?0LL:min(product(x,x),product(y,y));};
    I rhs=max(value(squareLo(lo,hi)),value(max(product(lo,lo),product(hi,hi))+1));
    I p=squareLo(l,r),q=S-max(product(l,l),product(r,r))-1;
    q=max(0LL,q);
    I lhs=(product(cap.radial,product(p,p))+product(cap.transverse,product(q,q)))/2;
    if(cap.transverse==0){
        // The only uncovered case must meet all four restrictions:
        // length ratio squared, real part, transverse size, and angle.
        I realHi=max(product(r,x),product(r,y))+1;
        I transverse=product(product(x,x),q);
        if(a>600*S/1000+1 && b<1950*S/1000 && realHi<73*S/1000 &&
           transverse>up(281*S/1000+1,281*S/1000+1) &&
           transverse>up(up(290*S/1000+1,290*S/1000+1),up(S+realHi,S+realHi)))
            return true;
        if(rhs<=lhs || product(42*S/1000,q)>=up(rhs-lhs,up(y,y)))return true;
    }
    if(lhs>=rhs)return true;
    if(depth==0)return false;
    if(y-x>(r-l)*3){
        I z=(x+y)/2;
        return certify(x,z,l,r,amin,cap,depth-1)&&certify(z,y,l,r,amin,cap,depth-1);
    }
    I z=(l+r)/2;
    return certify(x,y,l,z,amin,cap,depth-1)&&certify(x,y,z,r,amin,cap,depth-1);
}
void fillCaps(I R,I start=44,bool sector=false){
    for(I k=start;k<=265;k++){
        I l=k*S/100,h=(k+1)*S/100+1;
        I amin=ratio(4*S/23,up(h,h));
        I U=ratio(root(2*up(R,R)),l)+1;
        I t=min(U,S-ratio(root(4*S/23)-1,h));
        I rad=0;
        for(I j=1;j<=1024;j++){
            I s=j*(S/1024),d=S-up(s,t);
            rad+=ratio(product(product(s,s),s),product(d,d))+1;
        }
        Caps cap{rad/256+S/100,S+up(7*S/10,up(U,U))+S/100};
        if(sector && k<66)cap.transverse=0;
        for(int it=0;!certify(0,U,-S,S,amin,cap,32);it++){
            need(it<32,"scalar cover");
            if(cap.transverse==0){cap.radial+=S/100;continue;}
            cap.transverse+=S/100;
            if(it%4==3)cap.radial+=S/100;
        }
        need(cap.radial>0 && cap.transverse>=0 && cap.radial<4*S && cap.transverse<4*S,"cap bounds");
        caps[k]=cap;
    }
}
