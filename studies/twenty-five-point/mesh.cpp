// Local comparisons on the two-dimensional space of orientations.
// Floating point proposes centers and approximate inverses. The tests use integers.
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <iostream>
#include <stdexcept>
using namespace std;
using I = long long;
using W = __int128;
using C = complex<double>;
constexpr int n=25, N=50;
constexpr I S=1LL<<49, T=1LL<<35;
constexpr int first[]={0,8,22}, sizes[]={8,14,3};
void need(bool ok,const char* msg){ if(!ok)throw runtime_error(msg); }
I checked(W x) {
    need(x>=-(W(1)<<61)&&x<=(W(1)<<61),"integer bound");
    return I(x);
}
I product(I a,I b){return checked(W(a)*b/S);}
I ratio(I a,I b){need(b>0,"division");return checked(W(a)*S/b);}
I up(I a,I b){need(a>=0&&b>=0,"upper product");return product(a,b)+1;}
I root(I a){
    need(a>=0,"root");
    I x=I(sqrt(double(a)*S));
    while(W(x)*x<W(a)*S)++x;
    while(x>0&&W(x-1)*(x-1)>=W(a)*S)--x;
    return x;
}
struct V {
    I x=0,y=0;
    V operator+(V b)const{return {x+b.x,y+b.y};}
    V operator-(V b)const{return {x-b.x,y-b.y};}
    V operator*(V b)const{return {product(x,b.x)-product(y,b.y),product(x,b.y)+product(y,b.x)};}
    V conj()const{return {x,-y};}
    I mass()const{return product(x,x)+product(y,y);}
    C dbl()const{return C(double(x)/S,double(y)/S);}
};
V unit[n],peak[n];
int g(int i){return i<8?0:i<22?1:2;}
V rot(I x){
    I a=product(x,x);
    return {ratio(S-a,S+a),ratio(2*x,S+a)};
}
I logd(I a){
    need(a>S/6 && a<8*S,"log domain");
    I z=ratio(a-S,a+S),q=z,total=0;
    for(int j=1;j<=123;j+=2){total+=q/j;q=product(product(q,z),z);}
    return 2*total;
}
using Mat=array<array<I,N>,N>;
using DMat=array<array<double,N>,N>;
using Vec=array<I,N>;
void positive(Mat M,int size=N){
    for(int k=0;k<size;k++){
        I pivot=M[k][k];
        need(pivot>0,"nonpositive pivot");
        for(int i=k+1;i<size;i++){
            for(int j=k+1;j<=i;j++)
                M[i][j]=checked(W(M[i][j])-W(M[i][k])*M[j][k]/pivot);
            M[i][i]-=size;
        }
    }
}
I encode(double x,I scale){
    need(isfinite(x) && abs(x)<8,"bad proposal");
    return llround(x*scale);
}

// Projected critical point. The result is only a proposal.
void propose(V w[],V z[]){
    C a[n],u[n];
    for(int i=0;i<n;i++){
        u[i]=w[i].dbl();
        double r=i<8?.737:i<22?1.204:.299;
        a[i]=r*u[i];
    }
    constexpr int m=N+3;
    for(int it=0;it<12;it++){
        double M[m][m+1]={};
        for(int i=0;i<n;i++){
            M[i][i]=M[i+n][i+n]=12.0;
            M[i][m]=-12.0*a[i].real();
            M[i+n][m]=-12.0*a[i].imag();
            int k=N+g(i);
            M[k][i]=M[i][k]=-u[i].imag();
            M[k][i+n]=M[i+n][k]=u[i].real();
            M[k][m]-=imag(conj(u[i])*a[i]);
        }
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            C v=1./(a[i]-a[j]),h=v*v;
            M[i][m]+=v.real();M[i+n][m]-=v.imag();
            M[j][m]-=v.real();M[j+n][m]+=v.imag();
            for(int l:{i,j})for(int r:{i,j}){
                int s=l==r?1:-1;
                M[l][r]+=s*h.real(); M[l+n][r+n]-=s*h.real();
                M[l+n][r]-=s*h.imag(); M[l][r+n]-=s*h.imag();
            }
        }
        for(int i=0;i<m;i++){
            for(int k=i+1;k<m;k++)if(abs(M[k][i])>abs(M[i][i]))swap(M[k],M[i]);
            for(int k=i+1;k<m;k++){
                double b=M[k][i]/M[i][i];
                for(int j=i+1;j<=m;j++)M[k][j]-=b*M[i][j];
            }
        }
        for(int i=m-1;i>=0;i--){
            for(int j=i+1;j<m;j++)M[i][m]-=M[i][j]*M[j][m];
            M[i][m]/=M[i][i];
        }
        double err=0;
        for(int i=0;i<n;i++){
            C b(M[i][m],M[i+n][m]);a[i]+=b;err+=norm(b);
        }
        if(err<1e-28)break;
    }
    for(int i=0;i<n;i++)z[i]={encode(a[i].real(),S),encode(a[i].imag(),S)};
}

// The floating CG iteration only proposes a positive Lyapunov witness.
#include "anglebound.hpp"
using Weights=array<array<array<I,5>,n>,n>;
DMat action(const DMat& A,const Weights& w,I c,const DMat& X){
    DMat Y{};
    for(int i=0;i<N;i++)for(int h=0;h<N;h++){
        double k=A[i][h];
        for(int j=0;j<N;j++)Y[i][j]+=k*X[h][j];
    }
    for(int i=0;i<N;i++)for(int j=0;j<=i;j++)
        Y[i][j]=Y[j][i]=c*.5*(Y[i][j]+Y[j][i]);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        auto &u=w[i][j];
        double t[3]{};
        for(int p:{0,n})for(int q:{0,n}){
            double x=(X[i+p][i+q]+X[j+p][j+q]-X[i+p][j+q]-X[j+p][i+q])/T;
            for(int h=0;h<3;h++)t[h]+=u[h+(p+q)/n]*x;
        }
        for(int p:{0,n})for(int q:{0,n}){
            double h=t[(p+q)/n];
            Y[i+p][i+q]-=h;Y[j+p][j+q]-=h;
            Y[i+p][j+q]+=h;Y[j+p][i+q]+=h;
        }
    }
    return Y;
}
double dot(const DMat& A,const DMat& B){
    double d=0;
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)d+=A[i][j]*B[i][j];
    return d;
}
Mat witness(const Mat& A,const Weights& w,I c){
    DMat a{},R{},X{};
    for(int i=0;i<N;i++){
        R[i][i]=1;
        for(int j=0;j<N;j++)a[i][j]=double(A[i][j])/T;
    }
    DMat D=R;
    double r=dot(R,R);
    for(int k=0;k<160;k++){
        DMat Y=action(a,w,c,D);
        double alpha=r/dot(D,Y);
        for(int i=0;i<N;i++)for(int j=0;j<N;j++){
            X[i][j]+=alpha*D[i][j];
            R[i][j]-=alpha*Y[i][j];
        }
        double next=dot(R,R);
        if(next<.2)break;
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)D[i][j]=R[i][j]+next/r*D[i][j];
        r=next;
    }
    Mat Q{};
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)
        Q[i][j]=encode((X[i][j]+X[j][i])*.5,T);
    return Q;
}

// Bounds on one reference, with coordinates on the S lattice.
struct Chart {
    V w[n],z[n],f[n];
    I d[n][n]{},tau[3]{},gap=0;
    Mat H{},P{};
    Chart(I a,I b){
        V B=rot(b),C0=rot(a)*B;
        for(int i=0;i<n;i++)w[i]=unit[i]*(i<8?B:i<22?V{S,0}:C0);
        propose(w,z);
        Mat h{};
        I energy=300*S, mass=0;
        for(int i=0;i<n;i++){
            need(abs(z[i].x)<2*S&&abs(z[i].y)<2*S,"coordinate range");
            mass+=z[i].mass();
            f[i]={-12*z[i].x,-12*z[i].y};
            h[i][i]=h[i+n][i+n]=12*S;
        }
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            V e=z[i]-z[j];
            I m=d[i][j]=e.mass();
            need(m>S/5 && m<7*S,"reference separation");
            energy+=logd(m);
            V t{ratio(e.x,m),ratio(e.y,m)};
            f[i]=f[i]+t;f[j]=f[j]-t;
            V l=t*t;
            for(int p:{i,j})for(int q:{i,j}){
                int sign=p==q?1:-1;
                h[p][q]+=sign*l.x;h[p+n][q+n]-=sign*l.x;
                h[p+n][q]+=sign*l.y;h[p][q+n]+=sign*l.y;
            }
        }
        gap=I(W(11006571312309LL)*S/100000000000LL)-(energy-12*mass)-1000000;
        I residual=0;
        for(int k=0;k<3;k++){
            Vec u{};
            I h0=0,l=0;
            for(int j=first[k];j<first[k]+sizes[k];j++){
                u[j]=-w[j].y;u[j+n]=w[j].x;
                h0+=(w[j].conj()*z[j]).y;
                l+=(w[j].conj()*f[j]).y;
            }
            tau[k]=l/sizes[k];
            need(abs(tau[k])<S/10&&abs(h0)<10000,"projected gauge");
            for(int i=first[k];i<first[k]+sizes[k];i++){
                residual+=abs(f[i].x-product(u[i],tau[k]))+abs(f[i].y-product(u[i+n],tau[k]));
                for(int j=first[k];j<first[k]+sizes[k];j++)
                    for(int r:{i,i+n})for(int s:{j,j+n})
                        P[r][s]=product(u[r],u[s])/sizes[k];
            }
        }
        need(residual<100000,"projected residual");
        H=h;
    }
    Mat lower(I beta,I shift){
        Mat A{};
        for(int i=0;i<N;i++)for(int j=0;j<N;j++){
            I a=(H[i][j]+product(beta,P[i][j]))/(S/T);
            need(abs(a)<100*T,"matrix range");
            A[i][j]=a-(i==j?256+shift:0);
        }
        return A;
    }

    array<I,5> coefficients(int i,int j){
        V e=z[i]-z[j];
        W m=W(e.x)*e.x+W(e.y)*e.y;
        I k=I(sqrt(double(m))*100/S);
        need(k>=46 && k<=265 && W(k)*k*S*S<=10000*m &&
             W(k+1)*(k+1)*S*S>10000*m, "length bin");
        auto cap=caps[k];
        V r{ratio(e.x,d[i][j]),ratio(e.y,d[i][j])};
        array<I,5> w{};
        for(int h=0;h<=4;h++){
            I a=cap.radial,b=cap.transverse;
            for(int p=0;p<4;p++){
                a=product(a,p<h?r.y:r.x);
                b=product(b,p<h?r.x:-r.y);
            }
            w[h]=(a+b)/(2*(S/T));
            need(abs(w[h])<100*T,"coefficient");
        }
        return w;
    }
    void quartic(I coeff,int cut=0,I step=0){
        Mat A=lower(32*S,0),M{};
        positive(A);
        Weights w{};
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            V e=z[i]-z[j];
            W m=W(e.x)*e.x+W(e.y)*e.y;
            if(!cut || m*10000>=W(cut)*cut*S*S) {
                w[i][j]=coefficients(i,j);
                continue;
            }
            I k=I(sqrt(double(m))*100/S);
            need(k>=46 && k<cut && W(k)*k*S*S<=10000*m &&
                 W(k+1)*(k+1)*S*S>10000*m,"bin");
            I v[]={ratio(e.x,d[i][j]),ratio(e.y,d[i][j])};
            auto cap=caps[k];
            I fac=up(step,step);
            fac=ratio(fac,d[i][j])+1;
            for(int p:{0,1})for(int q:{0,1}){
                I a=product(cap.radial,product(v[p],v[q]));
                I b=product(cap.transverse,product(v[1-p],v[1-q]));
                I l=product(fac,a+(p==q?b:-b))/(2*(S/T));
                A[i+p*n][i+q*n]-=l;A[j+p*n][j+q*n]-=l;
                A[i+p*n][j+q*n]+=l;A[j+p*n][i+q*n]+=l;
            }
        }
        if(cut){
            for(int k=0;k<N;k++)A[k][k]-=T/40+400;
            positive(A);
        }
        Mat Q=witness(A,w,coeff);
        positive(Q);
        // Check c(AQ+QA)/2 - sum_e w_e B_e Q B_e > 0 exactly.
        for(int i=0;i<N;i++)for(int j=0;j<=i;j++){
            W h=0;
            for(int k=0;k<N;k++)h+=W(A[i][k])*Q[k][j]+W(Q[i][k])*A[k][j];
            M[i][j]=M[j][i]=checked(h*coeff/(2*T))-(i==j?100000:0);
        }
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            W t[3]{};
            for(int p:{0,n})for(int q:{0,n}){
                I x=Q[i+p][i+q]+Q[j+p][j+q]-Q[i+p][j+q]-Q[j+p][i+q];
                for(int h=0;h<3;h++)t[h]+=W(w[i][j][h+(p+q)/n])*x;
            }
            for(int p:{0,n})for(int q:{0,n}){
                I h=checked(t[(p+q)/n]/T);
                M[i+p][i+q]-=h;M[j+p][j+q]-=h;
                M[i+p][j+q]+=h;M[j+p][i+q]+=h;
            }
        }
        positive(M);
    }
    I peakDistance(){
        I a=0;
        for(int i=0;i<n;i++)a+=(z[i]-peak[i]).mass()+2;
        return root(a)+1000;
    }
};


constexpr I R0=168*S/1000, coeff=35;
constexpr I err=S/1000000000+1;
int shard=0, shards=1;
I cases=0, skipped=0, closePeak=0, maxDepth=0, worst=0;
struct Mode { int group, a, b, amplitude; };
constexpr Mode modes[]={
    {0,0,0,735833},
    {0,-3,0,30822},
    {0,3,0,13321},
    {0,3,-14,-4759},
    {0,6,0,-3280},
    {0,-6,0,1272},
    {0,-3,-14,-1203},
    {0,-9,0,1190},
    {0,0,14,-1164},
    {0,9,-14,-959},
    {0,-3,14,909},
    {0,6,-14,-876},
    {0,-3,28,-495},
    {0,-9,14,471},
    {0,3,-28,467},
    {0,0,-14,-385},
    {0,9,0,-306},
    {0,-12,0,249},
    {0,3,14,-231},
    {0,6,-28,-208},
    {0,-3,-28,194},
    {0,15,0,-188},
    {0,0,-28,151},
    {0,3,28,-113},
    {0,-15,0,112},
    {0,12,0,-106},
    {0,-6,14,102},
    {0,-12,14,66},
    {0,-6,28,-62},
    {1,0,0,1206691},
    {1,0,-8,12526},
    {1,3,-5,9508},
    {1,-3,-3,8901},
    {1,-3,13,-5099},
    {1,0,8,3864},
    {1,3,-13,3337},
    {1,-3,5,1695},
    {1,3,11,-1091},
    {1,3,3,-1072},
    {1,-6,10,-905},
    {1,3,-21,901},
    {1,0,-16,-849},
    {1,-6,-6,-835},
    {1,6,-2,653},
    {1,6,6,-584},
    {1,-6,2,-564},
    {1,-3,-11,492},
    {1,0,16,481},
    {1,6,-18,401},
    {1,-3,21,373},
    {1,3,19,-290},
    {1,9,-7,275},
    {1,6,-10,239},
    {1,-3,-19,181},
    {1,12,-4,151},
    {1,-6,-22,-146},
    {1,-6,18,136},
    {1,-9,-1,115},
    {1,9,1,-83},
    {1,6,22,69},
    {1,12,-20,59},
    {1,-9,7,-59},
    {2,0,0,298824},
    {2,2,-14,-2975},
    {2,-8,0,-2334},
    {2,-10,14,-1447},
    {2,8,0,1206},
    {2,-2,14,-751},
    {2,-4,28,320},
    {2,-16,0,-282},
    {2,10,-14,-211},
    {2,6,14,-72},
    {2,-6,-14,-72},
    {2,16,0,-58},
};

void derivatives(){
    I da[3]{},db[3]{},sumA=0,sumB=0;
    for(auto [k,p,q,c]:modes){
        da[k]+=abs(c*(p+(k==2)));
        db[k]+=abs(c*(q+(k!=1)));
    }
    for(int k=0;k<3;k++){
        sumA+=sizes[k]*da[k]*da[k];
        sumB+=sizes[k]*db[k]*db[k];
    }
    need(sumA<1200000LL*1200000 && sumB<3400000LL*3400000,"template derivatives");
}
V power(V w,int p){
    if(p<0)return power(w.conj(),-p);
    V z{S,0};
    while(p>0){
        if(p%2)z=z*w;
        p/=2;
        if(p)w=w*w;
    }
    return z;
}
I templateError(Chart &Z){
    I a=0;
    for(int i=0;i<n;i++){
        V in=g(i)==0?Z.w[i]:Z.w[0],out=g(i)==1?Z.w[i]:Z.w[8];
        V c=g(i)==2?Z.w[i]:Z.w[22],u=c*in.conj(),v=in*out.conj(),t{};
        for(auto [k,p,q,b]:modes)if(k==g(i)){
            V term=power(u,p)*power(v,q);
            t=t+V{checked(W(term.x)*b/1000000),checked(W(term.y)*b/1000000)};
        }
        a+=(Z.w[i]*t-Z.z[i]).mass()+2;
    }
    return root(a)+err;
}
void visit(I a,I b,I dx,I dy,int level){
    ++cases;
    maxDepth=max(maxDepth,I(level));
    Chart Z(a,b);
    positive(Z.lower(2*S,2*T/5+1));
    I dist=templateError(Z);
    worst=max(worst,dist);
    I R=160*S/1000+1+dist+12*dx/5+1+34*dy/5+1;
    if(R>R0){
        need(level<16 && dx%2==0 && dy%2==0,"entry radius");
        for(int i:{-1,1})for(int j:{-1,1})visit(a+i*dx/2,b+j*dy/2,dx/2,dy/2,level+1);
        return;
    }
    Z.quartic(coeff);
    I p[3]={5*dy+err,err,8*(dx+dy)/5+1+err};
    I M=4*err,p2=0;
    for(int k=0;k<3;k++){
        p2+=up(p[k],p[k]);
        M+=4*up(up(abs(Z.tau[k]),root(sizes[k]*S)),p[k]);
    }
    for(int it=0;it<10;it++){
        I u=coeff*up(R,R);
        need(u<S,"absorption");
        I num=M+up(2*S+30*u,p2);
        if(3*Z.gap>num){++skipped;return;}
        R=min(R,root(ratio(num,2*(S-u)/5)+1));
    }
    if(Z.peakDistance()+R<28*S/1000){++closePeak;return;}
    need(level<16 && dx%2==0 && dy%2==0,"depth");
    for(int i:{-1,1})for(int j:{-1,1})visit(a+i*dx/2,b+j*dy/2,dx/2,dy/2,level+1);
}
// Second cover. A putative different orbit must change a short edge.
I edgeCount=0,edgeLeaves=0;
void edge(I a,I b,I dx,I dy,int level){
    ++edgeCount;
    Chart Z(a,b);
    I transfer=templateError(Z)+12*dx/5+1+34*dy/5+1;
    I p[3]={5*dy+err,err,8*(dx+dy)/5+1+err};
    I M=4*err,p2=0;
    for(int k=0;k<3;k++){
        p2+=up(p[k],p[k]);
        M+=4*up(up(abs(Z.tau[k]),root(sizes[k]*S)),p[k]);
    }
    if(transfer>6*S/1000 || M+32*p2>=S/6000){
        need(level<8 && dx%2==0 && dy%2==0,"edge depth");
        for(int i:{-1,1})for(int j:{-1,1})edge(a+i*dx/2,b+j*dy/2,dx/2,dy/2,level+1);
        return;
    }
    // Distance from the proposed center to the three regular polygons.
    I total=0;
    for(int j=0;j<n;j++){
        I q=(g(j)==0?737:g(j)==1?1204:299)*S/1000;
        total+=(Z.z[j]-Z.w[j]*V{q,0}).mass()+2;
    }
    need(root(total)+err<129*S/1000,"regular comparison");
    Z.quartic(2,140,99*S/1000+1);
    ++edgeLeaves;
}
int main(int argc,char** argv){
    if(argc==3){shard=stoi(argv[1]);shards=stoi(argv[2]);}
    need(0<=shard && shard<shards && shards<=32,"mesh shard");
    derivatives();
    fillCaps(R0);
    for(V *u:{unit,peak})for(int i=0;i<n;i++){
        need(bool(cin>>u[i].x>>u[i].y),"input");
        need(abs(u[i].x)<2*S&&abs(u[i].y)<2*S,"input size");
    }
    constexpr I dx=68*S/65536, dy=58*S/65536;
    for(int i=shard;i<32;i+=shards)for(int j=-64;j<64;j++){
        try{visit((2*i+1)*dx,(2*j+1)*dy,dx,dy,0);}
        catch(exception &e){cerr<<i<<" "<<j<<" "<<cases<<" "<<worst/double(S)<<" "<<e.what()<<"\n";return 1;}
    }
    I initial=scalarNodes;
    fillCaps(71*S/1000,46,139);
    fillCaps(58*S/100,140);
    for(int i=shard;i<32;i+=shards)for(int j=-64;j<64;j++){
        try{edge((2*i+1)*dx,(2*j+1)*dy,dx,dy,0);}
        catch(exception &e){cerr<<"edge "<<i<<" "<<j<<" "<<edgeCount<<" "<<e.what()<<"\n";return 1;}
    }
    cout<<"PASS "<<cases<<" "<<skipped<<" "<<closePeak<<" "<<maxDepth<<" "<<worst
        <<" "<<initial<<" "<<edgeCount<<" "<<edgeLeaves<<" "<<scalarNodes-initial<<"\n";
}
