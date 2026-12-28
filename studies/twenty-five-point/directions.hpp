// A rational upper bound on the inverse of a positive matrix A/T.
// An approximate inverse is only a proposal. Check (AB+BA)/2 > I.
Mat upperInverse(const Mat &A){
    DMat L{},U{};
    for(int i=0;i<N;i++)for(int j=0;j<=i;j++){
        double v=double(A[i][j])/T;
        for(int r=0;r<j;r++)v-=L[i][r]*L[j][r];
        L[i][j]=i==j?sqrt(v):v/L[j][j];
    }
    for(int j=0;j<N;j++)for(int i=j;i<N;i++){
        double v=i==j?1:0;
        for(int r=j;r<i;r++)v-=L[i][r]*U[r][j];
        U[i][j]=v/L[i][i];
    }
    Mat B{},M{};
    for(int i=0;i<N;i++)for(int j=0;j<=i;j++){
        double v=0;
        for(int r=i;r<N;r++)v+=U[r][i]*U[r][j];
        B[i][j]=B[j][i]=encode(v+(i==j?0.00001:0),T);
    }
    for(int i=0;i<N;i++)for(int j=0;j<=i;j++){
        W v=0;
        for(int r=0;r<N;r++)v+=W(A[i][r])*B[r][j]+W(B[i][r])*A[r][j];
        M[i][j]=checked(v/(2*T))-(i==j?T+64:0);
    }
    positive(M);
    return B;
}

// Each table bounds the squared operator norm of the weighted edge map.
// Entries are in tenths, indexed by an integer reference-length bin.
struct Layer {
    I step, radius, coeff;
    I small[6], large[6];
    Caps local[104];
};
Layer layers[]={
    {82,117,24,{255,170,100,80,40,20},{320,220,120,100,60,20},{}},
    {67,96,23,{200,140,80,60,30,14},{260,180,95,75,48,16},{}}
};
Caps full[267];
void prepare(){
    fillCaps(222*S/1000,46,139);
    fillCaps(456*S/1000,140);
    copy(caps,caps+267,full);
    for(auto &row:layers){
        fillCaps(row.radius*S/1000,46,103);
        copy(caps,caps+104,row.local);
    }
    copy(full,full+267,caps);
}

// Use unnormalised real and imaginary edge coordinates.
// U has rows (ex,ey), (-ey,ex). G is U times the edge compression of B times U^t.
void compression(const Mat &B,int i,int j,V e,I m,const Layer &row,int bin){
    constexpr I L=1LL<<28;
    I x=e.x/(S/L),y=e.y/(S/L);
    I u[2][2]={{x,y},{-y,x}},G[2][2]{};
    for(int a=0;a<2;a++)for(int b=0;b<2;b++){
        W h=0;
        for(int r=0;r<2;r++)for(int s=0;s<2;s++){
            I v=B[i+r*n][i+s*n]+B[j+r*n][j+s*n]-B[i+r*n][j+s*n]-B[j+r*n][i+s*n];
            h+=W(v)*u[a][r]*u[b][s];
        }
        G[a][b]=checked(h/(L*L))+(a==b?T/10000:0);
    }
    I cube=product(product(m,m),m);
    int t=(bin>=49)+(bin>=55)+(bin>=62)+(bin>=75)+(bin>=95);
    auto check=[&](I value,Caps c){
        auto bound=[&](I cap){
            need(cap>S/2,"positive cap");
            return checked(W(value)*cube*T/(5*cap));
        };
        I a=bound(c.radial)-G[0][0],b=bound(c.transverse)-G[1][1];
        need(a>0 && b>0 && W(a)*b>W(G[0][1])*G[0][1],"edge norm");
    };
    check(row.small[t],row.local[bin]);
    check(row.large[t],full[bin]);
}

int lengthBin(V e){
    W h=W(e.x)*e.x+W(e.y)*e.y;
    I k=I(sqrt(double(h))*100/S);
    need(k>=46 && k<=265 && W(k)*k*S*S<=10000*h &&
         W(k+1)*(k+1)*S*S>10000*h,"length bin");
    return int(k);
}

// Add a*x^2+b*y^2 in matrix units. Coefficients a,b use the S grid.
void addForm(Mat &A,int i,int j,V r,I a,I b){
    I v[]={r.x,r.y};
    for(int p=0;p<2;p++)for(int q=0;q<2;q++){
        I xx=product(v[p],v[q]), yy=product(v[1-p],v[1-q]);
        I val=(product(a,xx)+product(b,p==q?yy:-yy))/(S/T);
        A[i+p*n][i+q*n]+=val; A[j+p*n][j+q*n]+=val;
        A[i+p*n][j+q*n]-=val; A[j+p*n][i+q*n]-=val;
    }
}
void debit(Mat &A,I amount){
    for(int i=0;i<N;i++)A[i][i]-=amount+1024;
}

void checkLayer(Chart &Z,const Layer &row){
    Mat A=Z.lower(32*S,0);
    Weights w{};
    I p=row.step*S/1000+1;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        V e=Z.z[i]-Z.z[j];
        int k=lengthBin(e);
        if(k>=104){
            w[i][j]=Z.coefficients(i,j);
            continue;
        }
        I m=Z.d[i][j],v=ratio(up(p,p),m)+1;
        auto cap=row.local[k];
        addForm(A,i,j,{ratio(e.x,m),ratio(e.y,m)},-up(v,cap.radial)/2-1,-up(v,cap.transverse)/2-1);
    }
    debit(A,T/125);
    lyapunov(A,w,row.coeff);
    Mat B=upperInverse(A);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        V e=Z.z[i]-Z.z[j];
        int k=lengthBin(e);
        if(k<104)compression(B,i,j,e,Z.d[i][j],row,k);
    }
}

// Positive comparison in two different quadratic forms.
// Only the final tests of the rounded witness enter the proof.
DMat multiply(const DMat &A,const DMat &B){
    DMat Y{};
    for(int i=0;i<N;i++)for(int h=0;h<N;h++)for(int j=0;j<N;j++)
        Y[i][j]+=A[i][h]*B[h][j];
    return Y;
}
Mat proposeMetric(const Mat &A,const Mat &B,const Weights &w,I c){
    DMat a{},b{},R{},X{},zero{};
    for(int i=0;i<N;i++){
        R[i][i]=1;
        for(int j=0;j<N;j++){
            a[i][j]=double(A[i][j])/T;
            b[i][j]=double(B[i][j])/T;
        }
    }
    DMat D=R;
    double r=dot(R,R);
    for(int k=0;k<190;k++){
        DMat L=multiply(multiply(a,D),b);
        DMat Y=action(zero,w,0,D);
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)
            Y[i][j]+=(c/20.)*(L[i][j]+L[j][i]);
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
void checkMetric(const Mat &A,const Mat &B,const Weights &w,I c){
    positive(A);positive(B);
    Mat Q=proposeMetric(A,B,w,c),D{},M{};
    positive(Q);
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        need(abs(B[i][j])<100*T,"metric size");
        W h=0;
        for(int k=0;k<N;k++)h+=W(A[i][k])*Q[k][j];
        D[i][j]=checked(h/T);
        need(abs(D[i][j])<100000*T,"intermediate size");
    }
    for(int i=0;i<N;i++)for(int j=0;j<=i;j++){
        W h=0;
        for(int k=0;k<N;k++)h+=W(D[i][k])*B[k][j]+W(D[j][k])*B[k][i];
        M[i][j]=M[j][i]=checked(h*c/(20*T))-(i==j?500000:0);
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

void checkTurn(Chart &Z){
    Mat A=Z.lower(32*S,0),K=A,J{},E{};
    Vec s{};
    Weights w{};
    int count=0;
    constexpr I ymax=135*S/1000+1;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        V e=Z.z[i]-Z.z[j];
        int k=lengthBin(e);
        I m=Z.d[i][j];
        V r{ratio(e.x,m),ratio(e.y,m)};
        I step=(k<140?313:644)*S/1000+1;
        I fac=ratio(up(step,step),m)+1;
        auto cap=full[k];
        I vx=up(fac,cap.radial)/2+1,vy=up(fac,cap.transverse)/2+1;
        if(k<80){
            ++count;
            vy=up(up(ymax,ymax),cap.transverse)/2+1;
            addForm(A,i,j,r,0,-vy);
            addForm(J,i,j,r,0,S);
            addForm(E,i,j,r,-S,-S);
            s[i]+=r.x;s[j]-=r.x;s[i+n]+=r.y;s[j+n]-=r.y;
            caps[k].radial+=cap.transverse/50+1;
            need(caps[k].radial<5*S,"radial coefficient");
            vx=up(fac,caps[k].radial)/2+1;
            caps[k].transverse=0;
            w[i][j]=Z.coefficients(i,j);
            caps[k]=full[k];
        }else w[i][j]=Z.coefficients(i,j);
        addForm(K,i,j,r,-vx,-vy);
    }
    debit(A,T/100);
    W v=0;
    for(I x:s)v+=W(x)*x;
    need(count<=68 && v<W(16)*16*S*S,"short totals");
    for(int i=0;i<N;i++){
        E[i][i]+=32*T;
        for(int j=0;j<N;j++)J[i][j]+=K[i][j];
    }
    debit(J,0);
    debit(E,0);
    positive(E);
    checkMetric(A,J,w,9);
}

void verifyLeaf(Chart &Z,I dx,I dy){
    constexpr I da[]={229,134,359}, db[]={985,443,389};
    bool near[n][n]{};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        I motion=(2*dx*(da[g(i)]+da[g(j)])+2*dy*(db[g(i)]+db[g(j)]))/1000+1;
        I size=root((defect[i]-defect[j]).mass()+2)+2*err+motion;
        need(10000*size<35*S,"edge transfer");
        near[i][j]=near[j][i]=lengthBin(Z.z[i]-Z.z[j])<104;
    }
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(near[i][j]){
        int count=0;
        for(int k=0;k<n;k++)count+=near[i][k]&&near[j][k];
        need(count>=2,"triangles");
    }
    checkTurn(Z);
    for(auto &row:layers)checkLayer(Z,row);
}
