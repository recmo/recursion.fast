// Directed occupancy and clipped-count bounds for one crossing.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
using namespace std;
using L=int64_t;
using I=__int128;
constexpr L Y=10000000000LL,A=500000000,P=10000000,U=1<<24,n=12582912,T=3200;
L down(I a,L b) {
    I q=a>=0?a/b:-((-a+b-1)/b);
    assert(INT64_MIN<=q && q<=INT64_MAX);
    return L(q);
}
L correction(L d,L v) {
    L x=d*d+v;
    L r=L(sqrt(double(x)));
    while (r*r<x) ++r;
    return -((r-d+1)/2);
}
struct Row {
    L m,k,c,b,t,trials;
    const L *dual,*data,*end;
    L v[T+1],cells=0;
    bool positive(L l,L h) {
        ++cells;
        L lo[T+1]={},hi[T+1]={},one[T+1],pl[T+1],ph[T+1];
        L x=A,y=A,s=0,w=0;
        for(L i=1;i<=t;i++){
            pl[i]=I(i)*l*y/(50*Y);
            ph[i]=min(P,-down(-I(i)*h*x,50*Y));
            s=(s*(Y-l)+l*x+Y-1)/Y;
            w=(w*(Y-h)+h*y)/Y;
            x=(x*(Y-l)+Y-1)/Y;
            y=y*(Y-h)/Y;
            lo[i]=max(0L,(A-x-s)/50);
            hi[i]=(A-y-w+49)/50;
            one[i]=(A-x)/50;
        }
        L a=P*k/m,upper=(P*k+m-1)/m;
        I total=I(dual[0])*down(I(P)*(m*Y-n*h),n*h)+I(dual[1])*down(I(P)*(m*l-k*Y),m*Y)
              + I(dual[2])*(lo[c]-upper)+I(dual[3])*(a-hi[b]);
        L B[T+1],C[T+1];
        for(L i=1;i<=t && trials;i++){
            B[i]=i<=c ? lo[i]+correction(lo[c]-hi[i],v[i])
                      : a+correction(lo[i]-hi[b],v[i]);
            C[i]=a+correction(one[i]-hi[b],v[i]);
        }
        auto p=data;
        for(L z=0;z<trials;z++){
            L wt=*p++, length=*p++, ca=*p++, fee=*p++, groups=*p++, i=1;
            I score=I(fee)*P;
            for(L j=0;j<groups;j++){
                L count=*p++,price=*p++,miss=*p++,beta=*p++,cb=*p++;
                for(L r=0;r<count;r++,i++,price-=miss){
                    score+=I(m)*(I(price)*(price>=0?pl[i]:ph[i])+I(beta)*lo[i]+I(cb)*B[i]+I(ca)*C[i]);
                }
            }
            assert(i==length);
            total+=I(wt)*down(score,U*(length-1)*k);
        }
        assert(p==end);
        return total>0;
    }
    L visit(L l,L h){
        if(positive(l,h))return 0;
        if(l+1==h)return h;
        L mid=(l+h)/2,err=visit(l,mid);
        return err?err:visit(mid,h);
    }
};
extern "C" L validate(const L* p,L size,L* count){
    Row r;
    r.end=p+size;
    r.m=*p++;r.k=*p++;r.c=*p++;r.b=*p++;r.t=*p++;r.trials=*p++;
    r.dual=p;p+=4;
    for(L i=1;i<=r.t;i++)r.v[i]=*p++;
    r.data=p;
    L err=r.visit(0,Y);
    *count=r.cells;
    return err;
}
