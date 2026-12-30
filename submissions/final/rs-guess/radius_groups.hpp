struct Work {
 L corrections=0,slots=0,groups=0,runs=0,splits=0,zero=0;
};
Work accepted,attempt;
extern "C" void group_stats(L* stats){
 stats[0]=accepted.slots;stats[1]=accepted.groups;stats[2]=accepted.runs;
 stats[3]=accepted.splits;stats[4]=accepted.zero;
}
L clip_sum(const Slot& s,L r,L u,L top,L v,I radius){
 assert(radius>=0);
#ifdef COARSE
 // Combine the linear terms before choosing a directed endpoint.
 // For the moment bound the slope is (2*d+2*k/m-eta-2*z*(1-eta))/(4*d).
 constexpr L etaNum=middle?71:50;
 bool increasing=s.d<0 ? I(s.b)*P>=2*I(s.a)*s.z :
     I(1000*s.d-etaNum*P-2*s.z*(500-etaNum))*m+1000*I(k)*P>=0;
 if(increasing)top=u;
 else u=top;
#endif
 L sq=up(radius+I(s.z)*(2*top-r*s.z),P);
 constexpr L e=middle?71:50;
 if(s.d<0){
   L second=sq+up(I(e)*v,500);
   return r*s.c+down(I(s.b)*u-I(s.a)*second,100000);
 }
 L moment=up(I(500-e)*sq+I(e)*u,500)+up(I(e)*(500-e)*v,250000);
 L mom=moment-down(2*I(k)*u,m)+up(I(r)*P*k*k,m*m);
 return down(2*I(u)+down(2*I(r)*P*k,m)-r*s.d-up(I(mom)*P,s.d),4);
}

#ifdef JUMP
struct JumpInputs {
 L bot,tip,v,x,y,dl,dh,lo,hi;
 I scatter;
};
JumpInputs jump_inputs(const Powers& pow,int a,int b,int j){
   L v=0;
   L count=b-a;
   auto [g2,g3]=pow.gaps(a+1,b);
   L lowGap=g2,highGap=3*g3;
   if(j){lowGap=0;highGap=g2;} // one-hit tail is concave
   auto deficit=(pow.at(a).last*pow.sums(count).sum).below(j);
   L lo=down(count*unit-deficit.hi,unit/P);
   L hi=up(count*unit-deficit.lo,unit/P);
   L dl=up(lowGap,unit/P),dh=up(highGap,unit/P);
   // s_i/(1-y) decreases in i for i >= 2. First two-hit tail is zero.
   int start=max(a+1,2-j);
   if(start<=b){
#ifdef SIMPLE_HISTORY
     L miss=pow.left->at(start-2+j).last.miss.hi;
     L rate=up(I(miss)*pow.h,Y);
     if(!j)rate=up(I(rate)*(Y+(start-1)*pow.h),Y);
     v=up(I(rate)*(hi+count*dh),unit);
#else
     auto term=[&](int side){
       auto& p=(side?*pow.right:*pow.left);
       return p.at(start-2+j).last.miss.hi*(scale/unit);
     };
     Line freq{pow.l*(scale/Y),pow.h*(scale/Y)};
     Line factor{term(0),term(1)};
     if(!j)factor=factor.product(Line{scale,scale}+freq.times(start-1),true);
     Line rate=factor.product(freq,true);
     auto total=[&](int side){
       auto& p=(side?*pow.right:*pow.left);
       auto d=(p.at(a).last*p.sums(count).sum).below(j);
       return (count*unit-d.lo+count*highGap)*(scale/unit);
     };
     v+=up(rate.product(Line{total(0),total(1)},true).x[pow.z==pow.h],scale/P);
#endif
   }
   L x=down(unit-pow.at(a+1).last.below(j).hi,unit/P);
   L y=up(unit-pow.at(b).last.below(j).lo,unit/P);
   L bot=lo-count*dl,tip=hi+count*dh;
   L toHigh=count*(y+dh)-bot,fromLow=tip-count*(x-dl);
   assert(toHigh>=0 && fromLow>=0);
   I scatter=(I(toHigh)*fromLow+count-1)/count;
   return {bot,tip,v,x,y,dl,dh,lo,hi,scatter};
}
L group_clip(const Slot& s,const Powers& pow,int l,int h,L cp,L cn,int j,int band){
 L r=h-l;
 L u=0,top=0,v=0;
 I radius=0;
 auto stratum=[&](int a,int b){
   L count=b-a;
   auto [bot,tip,variance,x,y,dl,dh,lo,hi,scatter]=jump_inputs(pow,a,b,j);
   u+=bot;top+=tip;v+=variance;
   if(!s.d)return;
   ++attempt.runs;
#ifdef COARSE
   L q=max({0L,ceil_div(tip,count)-s.z-cp,s.z-cn-floor_div(bot,count)});
   if(!q)++attempt.zero;
   radius+=I(count)*q*q+scatter;
#else
   auto f=[&,dh=dh,dl=dl](L z){
     L p=max({0L,z+dh-s.z-cp,s.z-z+dl-cn});
     return I(p)*p;
   };
   I first=f(x),last=f(y);
   if(first==0 && last==0)++attempt.zero;
   radius+=count*first;
   if(x!=y){
     I num=(last-first)*((first<last?hi:lo)-count*x);
     radius+=num/(y-x)+(num%(y-x)>0);
   }
#endif
 };
#ifndef COARSE
 if(!middle && band==8 && h>l+1){
   stratum(l,(l+h)/2);
   l=(l+h)/2;
 }
#endif
 stratum(l,h);
 if(!s.d)return down(I(u)*k,m);
 return clip_sum(s,r,u,top,v,radius);
}
#else
// Prefix identities for RadiusGroups.md. All sums use half-open ranges.
struct TailSum {
 L lo,hi,v,dropLo,dropHi;
#ifndef SECANT_GROUPS
 I lo2,hi2;
#endif
};
struct PairSum { L lo,hi,ilo,ihi; };
struct Prefixes {
 TailSum tail[2][T+1];
 PairSum pair[T+1];
 explicit Prefixes(const Ends& g){
   pair[0]={};
   for(auto& row:tail)row[0]={};
   for(int i=0;i<T;i++){
     auto p=pair[i];
     L l=g.pairLow[i],h=g.pairHigh[i];
     pair[i+1]={p.lo+l,p.hi+h,p.ilo+i*l,p.ihi+i*h};
     for(int j=0;j<2;j++){
       int r=2*i+j;
       L x=g.low[r],y=g.high[r];
       auto s=tail[j][i];
       tail[j][i+1]={s.lo+x,s.hi+y,s.v+g.var[r],
          s.dropLo+(i?max(0L,g.low[r-2]-x):0),
          s.dropHi+(i?max(0L,g.high[r-2]-y):0),
#ifndef SECANT_GROUPS
          s.lo2+I(x)*x,s.hi2+I(y)*y
#endif
       };
     }
   }
 }
 I price(int l,int h,L base,L step) const {
   assert(step>=0);
   int mid=base>=0?l:step==0?h:l+min<L>(h-l,ceil_div(-base,step));
   auto a=pair[l],b=pair[mid],c=pair[h];
   return (I(base)-I(step)*l)*(b.hi-a.hi+c.lo-b.lo)
          +I(step)*(b.ihi-a.ihi+c.ilo-b.ilo);
 }
};
I radius_sum(const TailSum* t,int l,int h,L plus,L minus){
 // Bounds on every entry via the total downward variation inside the run.
 const auto &a=t[l],&b=t[h],&f=t[l+1],&e=t[h-1];
 L dl=b.dropLo-f.dropLo,dh=b.dropHi-f.dropHi;
 L xmin=f.lo-a.lo-dl,xmax=b.lo-e.lo+dl;
 L ymin=f.hi-a.hi-dh,ymax=b.hi-e.hi+dh;
 L count=h-l;
 if(ymax<=plus && xmin>=minus){++attempt.zero; ++attempt.runs;return 0;}
#ifdef SECANT_GROUPS
 ++attempt.runs;
 // Bound the squared maximum by two convex functions with a shared floor.
 L floor=max(0L,(minus-plus)/2);
 auto chord=[&](L x,L y,L sum){
   assert(x<=y && count*x<=sum && sum<=count*y);
   L p=max(x,floor),q=max(y,floor);
   I base=I(count)*p*p;
   if(p==q)return base;
   I num=I(q-p)*(q+p)*(sum-count*x);
   return base+(num+y-x-1)/(y-x);
 };
 I bound=chord(ymin-plus,ymax-plus,b.hi-a.hi-count*plus)
        +chord(minus-xmax,minus-xmin,count*minus-(b.lo-a.lo))-I(count)*floor*floor;
#ifdef CHECK_SECANTS
 I exact=0;
 for(int i=l;i<h;i++){
   L r=max({0L,t[i+1].hi-t[i].hi-plus,minus-(t[i+1].lo-t[i].lo)});
   exact+=I(r)*r;
 }
 assert(exact<=bound);
#endif
 return bound;
#else
 if(ymin-plus>=max(0L,minus-xmin)){
   ++attempt.runs;
   return b.hi2-a.hi2+I(plus)*(I(count)*plus-2*(b.hi-a.hi));
 }
 if(minus-xmax>=max(0L,ymax-plus)){
   ++attempt.runs;
   return b.lo2-a.lo2+I(minus)*(I(count)*minus-2*(b.lo-a.lo));
 }
 assert(count>1);
 ++attempt.splits;
 int mid=(l+h)/2;
 return radius_sum(t,l,mid,plus,minus)+radius_sum(t,mid,h,plus,minus);
#endif
}
L group_clip(const Slot& s,const TailSum* t,int l,int h,L cp,L cn,int band){
 const auto &x=t[l],&y=t[h];
 L u=y.lo-x.lo,top=y.hi-x.hi,v=y.v-x.v,r=h-l;
 if(!s.d)return down(I(u)*k,m);
 I radius=0;
#ifdef SECANT_GROUPS
 // Certificate partition. Any subdivision preserves the bound.
 if(!middle && band==8 && h-l>1){
   int mid=(l+h)/2;
   radius=radius_sum(t,l,mid,s.z+cp,s.z-cn);
   l=mid;
 }
#endif
 radius+=radius_sum(t,l,h,s.z+cp,s.z-cn);
 return clip_sum(s,r,u,top,v,radius);
}
#endif
