// Included after Chart and templateError in the displacement replay.
constexpr int cut=104;
Caps firstCaps[cut], secondCaps[cut], relativeCaps[cut];

void initExcess(){
    fillCaps(222*S/1000,cut,139);
    fillCaps(456*S/1000,140);
    fillCaps(68*S/1000,46,54);
    for(I k=55;k<cut;k++)fillCaps(121*(k+1)*S/100000,k,k);
    copy(caps,caps+cut,relativeCaps);
    fillCaps(76*S/1000,46,cut-1);
    copy(caps,caps+cut,firstCaps);
    fillCaps(96*S/1000,46,cut-1);
    copy(caps,caps+cut,secondCaps);
    for(I k=46;k<cut;k++){
        // max(a_k,b_k)/(2*(k/100)^4) < 14.2
        I v=max(caps[k].radial,caps[k].transverse);
        need(50*v<81*S,"length weight");
        need(W(5)*100000000*v<W(142)*k*k*k*k*S,"excess weight");
    }
}

void checkExcess(Chart &Z,I dx,I dy){
    // Pointwise angular speeds checked from the mode table by geometry().
    constexpr I da[]={229,134,359}, db[]={985,443,389};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        I motion=(2*dx*(da[g(i)]+da[g(j)])+2*dy*(db[g(i)]+db[g(j)]))/1000+1;
        I size=root((defect[i]-defect[j]).mass()+2)+2*err+motion;
        need(10000*size<35*S,"edge transfer");
    }
    copy(firstCaps,firstCaps+cut,caps);
    Z.quartic(48,cut,106*S/1000+1,8);
    copy(secondCaps,secondCaps+cut,caps);
    Z.quartic(48,cut,90*S/1000+1,120);
    copy(relativeCaps,relativeCaps+cut,caps);
    Z.quartic(48,cut,95*S/1000+1,8,true);
}
