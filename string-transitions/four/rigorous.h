#include <cmath>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <cassert>
using namespace std;
constexpr double T=.08961455131258639, v=.5122806506121772578, PI=3.141592653589793;
constexpr int ns[]={0,5,7,11,13,23,25};
constexpr double q[]={.246616,.546477,.189236,.006889,.005197,.005585};
struct Box{double l[7],r[7];};
// Only this interval implementation is used for the certificate verification.
// Endpoints are IEEE binary64. Keep fast-math and contraction disabled.
#ifdef __FAST_MATH__
#error Fast math is incompatible with this checker
#endif
#ifdef NDEBUG
#error Compile with assertions enabled
#endif
#include <cfenv>
#include <cfloat>
static_assert(numeric_limits<double>::is_iec559 && DBL_MANT_DIG==53 && FLT_EVAL_METHOD==0);
struct I {
 double l,u;
 I():l(0),u(0){} I(double x):l(x),u(x){} I(double x,double y):l(x),u(y){}
};
inline I pad(double x,double y){return {x-(abs(x)*4e-16+1e-300),y+(abs(y)*4e-16+1e-300)};}
inline I operator+(I a,I b){return pad(a.l+b.l,a.u+b.u);}
inline I operator-(I a,I b){return pad(a.l-b.u,a.u-b.l);}
inline I operator*(I a,I b){
 double x=a.l*b.l,y=a.l*b.u,z=a.u*b.l,w=a.u*b.u;
 return pad(min(min(x,y),min(z,w)),max(max(x,y),max(z,w)));
}
inline I operator*(double x,I b){return x>=0?pad(x*b.l,x*b.u):pad(x*b.u,x*b.l);}
inline I square(I x){return pad(x.l*x.u<=0?0:min(x.l*x.l,x.u*x.u),max(x.l*x.l,x.u*x.u));}
inline I inv(I a){assert(a.l>0);return pad(1/a.u,1/a.l);}
inline I operator/(I a,I b){return a*inv(b);}
inline I sym(double r){return I(-r,r);}
inline double mag(I a){return max(abs(a.l),abs(a.u));}
inline I t0(){return pad(T,T);}
inline I freq(int i){return i?ns[i]*pad(v,v):I(1);}
I fact[24],odd[10];
void init(){
 assert(fegetround()==FE_TONEAREST);
 fact[0]=1;
 for(int i=1;i<24;i++)fact[i]=fact[i-1]/I(i);
 for(int i=0;i<10;i++)odd[i]=inv(I(2*i+1));
}
void trig(I x,I &c,I &s){
 int k=int((x.l+x.u)/PI+.5);
 // Reduce at the rounded center so that wide phase intervals are also legal.
 double m=(x.l+x.u)*.5;
 double rad=mag(x-I(m));
 I a=I(m)-double(k)*pad(PI/2,PI/2);
 assert(mag(a)<.8);
 I z=0-square(a);
 c=fact[20];s=fact[21];
 for(int i=18;i>=0;i-=2){c=fact[i]+c*z;s=fact[i+1]+s*z;}
 s=s*a;
 if(k&2){c=0-c;s=0-s;}
 if(k&1){swap(c,s);c=0-c;}
 for(I *p:{&c,&s}){
   *p=*p+sym(1e-20)+sym(rad);
   p->l=max(-1.,p->l);p->u=min(1.,p->u);
 }
}
I tanh_point(double t){
 I x=t0()*t;
 assert(mag(x)<.045);
 I z=square(x),c=fact[12],s=fact[13];
 for(int i=10;i>=0;i-=2){c=fact[i]+z*c;s=fact[i+1]+z*s;}
 return (x*s+sym(1e-25))/(c+sym(1e-25));
}
inline I arct(I x){
 assert(mag(x)<.11);
 I z=0-square(x),p=odd[8];
 for(int i=7;i>=0;i--)p=odd[i]+z*p;
 return p*x+sym(1e-19);
}
inline I rise(I x){return {tanh_point(x.l).l,tanh_point(x.u).u};}
void pure(I t,int sign,const I m[],const I y[],const I g[][3],I out[]){
 I d=0,G[7]{},H[7]{},tt=t0();
 for(int j=0;j<4;j++){
  I x=2*(t*y[j]+d),C,S; trig(x,C,S);
  I h=double(sign)*rise(m[j]);
  I z=h*S/(1-h*C);
  I step=I(arct(z.l).l,arct(z.u).u);
  d=d+step;
  I den=1+square(h)-2*h*C;
  I B=(1-square(h))/den;
  I Bp=(-4*B*h*S)/(den*tt);
  I co,si;trig(x+2*step,co,si);
  I E=double(sign)*si,A=double(2*sign)*co;
  for(int i=0;i<=3+j;i++){
   I f=i==3+j?t:I(0);
   I U=tt*G[i]+f;
   I e=i<3?g[j][i]:I(0);
   H[i]=B*H[i]+Bp*square(U)+A*e*(2*B*U+tt*E*e);
   G[i]=B*G[i]+(f/tt)*(B-1)+E*e;
  }
 }
 for(int i=0;i<7;i++)out[i]=H[i]/t;
}
I allowance(const Box &b,I wt[]){
 I x[7];for(int i=0;i<7;i++)x[i]=I(b.l[i],b.r[i]);
 I a=x[0],e=x[1],h=x[2],z=1-a-e;
 I m[]={a,z*h,z*(1-h),e};
 I g[][3]={{1,0,0},{0-h,0-h,z},{h-1,h-1,0-z},{0,1,0}};
 I H[7],L[7],W[7]{};
 pure(1,1,m,x+3,g,H);
 for(int j=0;j<6;j++)if(wt[j].u>0){
  pure(freq(j+1),-1,m,x+3,g,L);
  for(int i=0;i<7;i++)W[i]=W[i]+wt[j]*(H[i]-L[i]);
 }
 I p=0;
 for(int i=0;i<7;i++)p=p+.125*max(0.,-W[i].l)*square(I(b.r[i])-I(b.l[i]));
 return p;
}
I vertex(const Box&b,I wt[]){
 I masses[8][4];
 for(int k=0;k<8;k++){
   I a=k&1?b.r[0]:b.l[0],e=k&2?b.r[1]:b.l[1],h=k&4?b.r[2]:b.l[2];
   masses[k][0]=rise(a);masses[k][1]=rise((1-a-e)*h);masses[k][2]=rise((1-a-e)*(1-h));masses[k][3]=rise(e);
 }
 I base[128],val[128];
 I threshold=pad(.84039751845322819,.84039751845322819);
 for(int j=0;j<7;j++){
   if(j&&wt[j-1].u<=0)continue;
   I t=freq(j);
   double sign=j?1:-1;
   I R[128],S[128];for(int k=0;k<8;k++)R[k]=1;
   for(int i=0;i<4;i++){
     I c,s,d,f;trig(2*t*b.l[3+i],c,s);trig(2*t*b.r[3+i],d,f);
     int h=8<<i;
     for(int k=0;k<h;k++){
       I a=R[k],e=S[k],p=sign*masses[k%8][i];
       R[k+h]=a+p*(d*a-f*e);S[k+h]=e-p*(f*a+d*e);
       R[k]=a+p*(c*a-s*e);S[k]=e-p*(s*a+c*e);
     }
   }
   for(int k=0;k<128;k++){
     I f=arct(S[k]/R[k])/(t0()*t);
     if(!j)base[k]=f-threshold;
     else val[k]=val[k]+wt[j-1]*(base[k]-f);
   }
 }
 double mx=-1.e9;
 for(I x:val){assert(isfinite(x.u));mx=max(mx,x.u);}
 return mx;
}
