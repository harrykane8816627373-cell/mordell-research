// Integer Bernstein subdivision. Compile as C++20, with signed __int128.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using I=long long;
using W=__int128;
constexpr I S=1LL<<42;
struct Node { I h,d,q; };
int n[3],st[3],num;
I boxes=0,excluded=0,good=0; int height=0;
I logApprox(I a){
    // a/S in [0.307,8]. Truncated atanh, fixed-point error < 10000/S.
    I y=W(a-S)*S/(a+S), t=y, l=0;
    for(int j=1;j<151;j+=2){
        l+=t/j;
        t=(W(t)*y)/S;
        t=(W(t)*y)/S;
    }
    return 2*l;
}
Node mid(Node a,Node b){
    return {(a.h+b.h)>>1,(a.d+b.d)>>1,(a.q+b.q)>>1};
}
void split(const Node *p,Node *L,Node *R,int axis){
    int k=st[axis],m=n[axis];
    for(int j=0;j<num;j+=k*(m+1))
    for(int h=j;h<j+k;h++){
        Node t[24];
        for(int i=0;i<=m;i++)t[i]=p[h+i*k];
        for(int i=0;i<=m;i++){
            L[h+i*k]=t[0]; R[h+(m-i)*k]=t[m-i];
            for(int u=0;u<m-i;u++)t[u]=mid(t[u],t[u+1]);
        }
    }
}
bool check(const Node *p,int depth,array<double,3> size,array<double,3> lo){
    ++boxes;height=max(height,depth);
    I a=8*S,b=-8*S;
    for(int i=0;i<num;i++){a=min(a,p[i].d);b=max(b,p[i].d);}
    if(b+2048<4*S/13){++excluded;return true;}
    a=max(4*S/13,a);
    I l=logApprox(a),m=W(S)*S/(2*a);
    bool pass=true;
    for(int i=0;i<num;i++){
        const auto &v=p[i];
        if(W(S)*(v.h+a/2-300000) <= W(l)*v.d+W(m)*v.q){pass=false;break;}
    }
    if(pass){++good;return true;}
    if(depth>=75){
        cerr<<"unresolved at "<<lo[0]<<" "<<lo[1]<<" "<<lo[2]<<" width "<<size[0]<<" "<<size[1]<<" "<<size[2]<<"\n";
        return false;
    }
    int axis=max_element(size.begin(),size.end())-size.begin();
    size[axis]*=.5;
    vector<Node> buf(2*num);
    split(p,buf.data(),buf.data()+num,axis);
    if(!check(buf.data(),depth+1,size,lo))return false;
    lo[axis]+=size[axis];
    return check(buf.data()+num,depth+1,size,lo);
}
int main(int argc,char **argv){
    num=1;
    for(int &x:n){if(!(cin>>x)||x<1||x>23)return 2;num*=x+1;}
    st[2]=1;st[1]=n[2]+1;st[0]=(n[1]+1)*st[1];
    vector<Node> p(num);
    for(auto &v:p){
        if(!(cin>>v.h>>v.d>>v.q)||v.h < -10000*S||v.h>10000*S||
            v.d< -10*S||v.d>10*S||v.q< -100*S||v.q>100*S)return 3;
    }
    array<double,3> sz={1,1,2};
    if(argc==4)for(int i=0;i<3;i++)sz[i]=stod(argv[i+1]);
    bool ok=check(p.data(),0,sz,{0,0,0});
    cout<<(ok?"PASS":"FAIL")<<" "<<boxes<<" "<<excluded<<" "<<good<<" "<<height<<"\n";
    return ok?0:1;
}
