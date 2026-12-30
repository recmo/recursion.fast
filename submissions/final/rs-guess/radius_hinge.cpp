// Integer interval kernel for RadiusHinge.md. Built by radius_hinge.py.
// Each call checks one leaf, with cells shared across leaves.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
#include <map>
#include <array>
using namespace std;
using L=int64_t;
using I=__int128;
constexpr L Y=10000000000LL,P=10000000,A=500000000,U=1<<24,m=70100,k=24838,n=12582912;
constexpr int T=900;
L down(I a,L b){
 I z=a>=0?a/b:-((-a+b-1)/b);
 assert(INT64_MIN<=z && z<=INT64_MAX);
 return L(z);
}
L up(I a,L b){return -down(-a,b);}
// Lower bound for U log2(a/b) by binary squaring.
L loglo(L a,L b){
 int e=0;
 while(a<b)a*=2,--e;
 while(a>=2*b)b*=2,++e;
 I x=(I(a)<<60)/b;
 for(int i=0;i<24;i++){
   x=x*x>>60;e*=2;
   if(x>=(I(2)<<60)){e++;x>>=1;}
 }
 return e;
}
struct Cell{
 L ll,lh;
 int low[T*2],high[T*2],var[T*2],before[T+1],after[T+1];
 Cell(L l,L h){
  ll=down(P*loglo(k*Y,m*h),U);
  lh=up(-P*loglo(m*max(1L,l),k*Y),U);
  // a,c round zero and one hits up at l. b,d round down at h.
  L a=A,b=A,c=0,d=0;
  for(L i=1;i<=T;i++){
   int j=2*i-2;
   before[i]=a;after[i]=b;
   c=(c*(Y-l)+l*a+Y-1)/Y;
   d=(d*(Y-h)+h*b)/Y;
   a=(a*(Y-l)+Y-1)/Y;
   b=b*(Y-h)/Y;
   low[j]=max(0L,(A-a-c)/50);
   high[j]=(A-b-d+49)/50;
   low[j+1]=(A-a)/50;
   high[j+1]=(A-b+49)/50;
   L v=(high[j]*h+Y-1)/Y;
   v=(v*before[max(1L,i-1)]+A-1)/A;
   L variance=i==1?0:up(I(v)*(Y+(i-1)*h),Y);
   assert(0<=variance && variance<5*P);
   var[j]=variance;
   var[j+1]=(((high[j+1]*h+Y-1)/Y)*before[i]+A-1)/A;
  }
 }
};
map<pair<L,L>,Cell> cache;
struct Slot {L d,scale,idx,flip,c,b,h;};
struct Trial {
 L w,t,cb,ca,fee;
 vector<pair<L,L>> prices;
 vector<Slot> slots;
};
struct Leaf {
 int el,eh;
 vector<array<L,3>> cuts;
 vector<L> dual;
 vector<Trial> terms;
 L count=0;
 bool good(L l,L h){
   ++count;
   auto key=make_pair(l,h);
   auto it=cache.find(key);
   if(it==cache.end()){
     if(cache.size()>=30000)cache.clear();
     it=cache.try_emplace(key,l,h).first;
   }
   auto& g=it->second;
   L lo[80]={g.ll-2700000*eh,2700000*el-g.lh-10};
   for(unsigned i=0;i<cuts.size();i++){
    auto [j,c,sign]=cuts[i];
    lo[i+2]=sign>0?g.low[2*j-2]-c:c-g.high[2*j-2];
   }
   I total=I(dual[0])*down(I(P)*(m*Y-n*h),n*h)+I(dual[1])*down(I(P)*(m*l-k*Y),m*Y);
   for(unsigned i=2;i<dual.size();i++)total+=I(dual[i])*lo[i-2];
   for(auto& q:terms){
    // Even slots count two earlier hits, odd slots one earlier hit.
    L B[2]={};
    for(unsigned j=0;j<q.slots.size();j++){
      auto [d,scale,idx,flip,c,b,a]=q.slots[j];
      L u=g.low[j],top=g.high[j],v=g.var[j];
      // Correct the tail or its complement by the lower constraint
      // endpoint, then square the positive part. Offsets implement
      // floor division by a constant with nonnegative dividends.
      L z=max(0L,(flip?P-u:top)-(scale*lo[idx]+1000000000000000L)/100000+10000000000L);
      assert(z<=121*P);
      L sq=(z*z+P-1)/P+flip*(2*top-P);
      L bound=u*k/m;
      if(d<0){
        L second=sq+(111*v+999)/1000;
        bound=c+(b*u-a*second+1000000000000000000L)/100000-10000000000000L;
      }else if(d){
        L mom=(889*sq+111*u+999)/1000-2*k*u/m+(P*k*k+m*m-1)/(m*m)+(111*889*v+999999)/1000000;
        bound=(2*u+2*(P*k/m)-d-(mom*P+d-1)/d+40000000000000L)/4-10000000000000L;
      }
      B[j%2]+=bound;
    }
    L t=q.t;
    L lower=L(g.low[2*t-2])*Y/h;
    L upper=up(I(t)*(t-1)/2*h*P,Y);
    if(l)upper=min(upper,up(I(g.high[2*t-2])*Y,l));
    L hits=t*(A-g.before[t])/50,more=(t*(A-g.after[t])+49)/50;
    I price=-(I(1)<<100);
    for(auto [c,e]:q.prices)price=max(price,I(c)*(c>=0?lower:upper)+I(e)*(e>=0?hits:more));
    auto score=price+I(q.cb)*B[0]+I(q.ca)*B[1];
    // Deduct one unit to compensate for truncation toward zero.
    total+=q.w*(score*m+I(q.fee)*P)/(U*(t-1)*k)-1;
   }
   return total>0;
 }
 L visit(L l,L h){
   if((h<=2*l || h<=Y/T) && good(l,h))return 0;
   if(l+1==h)return h;
   L z=(l+h)/2;
   L first=visit(l,z);
   return first?first:visit(z,h);
 }
};
extern "C" L validate(const L* p,L size_words,L* count){
 auto end=p+size_words;
 Leaf f;
 f.el=*p++;f.eh=*p++;
 L size=*p++;
 for(int i=0;i<size;i++,p+=3)f.cuts.push_back({p[0],p[1],p[2]});
 f.dual.assign(p,p+size+4);p+=size+4;
 L num=*p++;
 for(int i=0;i<num;i++){
   Trial q;
   q.w=*p++;q.t=*p++;q.cb=*p++;q.ca=*p++;q.fee=*p++;
   L len=*p++;
   for(int j=0;j<len;j++,p+=2)q.prices.push_back({p[0],p[1]});
   for(int j=0;j<2*q.t-2;j++,p+=7)q.slots.push_back({p[0],p[1],p[2],p[3],p[4],p[5],p[6]});
   f.terms.push_back(move(q));
 }
 assert(p==end);
 auto ans=f.visit(0,Y);
 *count=f.count;
 return ans;
}
