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
double crit=(PI-PI/(2*v))/T;
struct Box{double l[7],r[7];};
struct Pair{double co,si;};
inline double sq(double z){return z*z;}
inline double atan0(double a){
 double z=-a*a; double f=1./15;
 for(int i=13;i>=1;i-=2)f=1./i+z*f;
 return a*f;
}
inline double th(double x){
 double z=x*x;
 return x*(1+z*(-1./3+z*(2./15+z*(-17./315+z*(62./2835-z*1382./155925)))));
}
inline Pair trig(double x){
 int k=int(x*(2/PI)+.5);
 x-=k*(PI/2);
 double z=-x*x;
 double c=1./20922789888000.,s=1./355687428096000.;
 c=1./87178291200.+c*z; s=1./1307674368000.+s*z;
 c=1./479001600.+c*z; s=1./6227020800.+s*z;
 c=1./3628800.+c*z; s=1./39916800.+s*z;
 c=1./40320.+c*z; s=1./362880.+s*z;
 c=1./720.+c*z; s=1./5040.+s*z;
 c=1./24.+c*z; s=1./120.+s*z;
 c=1./2.+c*z; s=1./6.+s*z;
 c=1.+c*z;s=x*(1.+s*z);
 if(k&2)c=-c,s=-s;
 return k&1?Pair{-s,c}:Pair{c,s};
}
void verts(const Box&b,double out[][128]){
 double masses[8][4];
 for(int k=0;k<8;k++){
   double a=k&1?b.r[0]:b.l[0],e=k&2?b.r[1]:b.l[1],h=k&4?b.r[2]:b.l[2];
   masses[k][0]=th(T*a);masses[k][1]=th(T*(1-a-e)*h);masses[k][2]=th(T*(1-a-e)*(1-h));masses[k][3]=th(T*e);
 }
 double base[128];
 for(int j=0;j<7;j++){
   double t=j?ns[j]*v:1;
   double sign=j?1:-1;
   double R[128],S[128];for(int k=0;k<8;k++){R[k]=1;S[k]=0;}
   for(int i=0;i<4;i++){
     auto c=trig(2*t*b.l[3+i]),d=trig(2*t*b.r[3+i]);
     int h=8<<i;
     for(int k=0;k<h;k++){
       double a=R[k],e=S[k],p=sign*masses[k%8][i];
       R[k+h]=a+p*(d.co*a-d.si*e);S[k+h]=e-p*(d.si*a+d.co*e);
       R[k]=a+p*(c.co*a-c.si*e);S[k]=e-p*(c.si*a+c.co*e);
     }
   }
   for(int k=0;k<128;k++){
     double f=atan0(S[k]/R[k])/(T*t);
     if(!j)base[k]=f-crit;
     else out[j-1][k]=base[k]-f;
   }
 }
}
struct I{
 double l,u;
 I():l(0),u(0){} I(double x):l(x),u(x){} I(double x,double y):l(x),u(y){}
};
inline I pad(double x,double y){return {x-(1+abs(x))*1e-14,y+(1+abs(y))*1e-14};}
inline I operator+(I a,I b){return pad(a.l+b.l,a.u+b.u);}
inline I operator-(I a,I b){return pad(a.l-b.u,a.u-b.l);}
inline I operator*(I a,I b){
 double x=a.l*b.l,y=a.l*b.u,z=a.u*b.l,w=a.u*b.u;
 return pad(min(min(x,y),min(z,w)),max(max(x,y),max(z,w)));
}
inline I operator*(double x,I b){return x>=0?pad(x*b.l,x*b.u):pad(x*b.u,x*b.l);}
inline I square(I x){return pad(x.l*x.u<=0?0:min(x.l*x.l,x.u*x.u),max(x.l*x.l,x.u*x.u));}
inline I rg(double a,double r){return {max(-1.,a-r-1e-12),min(1.,a+r+1e-12)};}
inline void phaseI(double t, int sign, const I m[],const I y[],const I g[][3], I out[]){
 I d=0,G[7]{},H[7]{},tt=pad(t,t),tt0=pad(T,T);
 for(int j=0;j<4;j++){
  I x=2*(tt*y[j]+d); double r=.5*(x.u-x.l);
  assert(x.l>=0 && x.u<26);
  auto [c,s]=trig(.5*(x.l+x.u));
  I S=rg(s,r),C=rg(c,r);
  I h=double(sign)*I(th(T*m[j].l)-1e-13,th(T*m[j].u)+1e-13);
  I w=1-h*C, z=h*S*pad(1/w.u,1/w.l);
  assert(z.l>-.06&&z.u<.06);
  I step={atan0(z.l)-1e-14,atan0(z.u)+1e-14};
  d=d+step;
  I den=1+square(h)-2*h*C;
  I B=(1-square(h))*pad(1/den.u,1/den.l);
  B.l=max(B.l,.90);B.u=min(B.u,1.10);
  I Bp=pad(-4/T,-4/T)*B*h*S*pad(1/den.u,1/den.l);
  I b=x+2*step; r=.5*(b.u-b.l);
  assert(b.l>=0 && b.u<26);
  auto [cc,ss]=trig(.5*(b.l+b.u));
  I E=double(sign)*rg(ss,r), A=double(2*sign)*rg(cc,r);
  for(int i=0;i<=3+j;i++){
   I f=i==3+j?tt:I(0);
   I U=tt0*G[i]+f;
   I e=i<3?g[j][i]:I(0);
   H[i]=B*H[i]+Bp*square(U)+A*e*(2*B*U+tt0*E*e);
   G[i]=B*G[i]+pad(1/T,1/T)*f*(B-1)+E*e;
  }
 }
 for(int i=0;i<7;i++)out[i]=pad(1/t,1/t)*H[i];
}
void pads(const Box &b, double p[][7]){
 I x[7];for(int i=0;i<7;i++)x[i]={b.l[i],b.r[i]};
 I a=x[0],e=x[1],h=x[2],z=1-a-e;
 I m[]={a,z*h,z*(1-h),e};
 I g[][3]={{1,0,0},{0-h,0-h,z},{h-1,h-1,0-z},{0,1,0}};
 I H[7],L[7],W[7]{};
 phaseI(1,1,m,x+3,g,H);
 for(int j=0;j<6;j++){
  double t=ns[j+1]*v;
  phaseI(t,-1,m,x+3,g,L);
  for(int i=0;i<7;i++){
    double bound=i<3?.48*(1+1/t)*(i==2?sq(z.u):1):2.9*(1+t)*m[i-3].u;
    p[j][i]=(min(bound,max(0.,(L[i].u-H[i].l)*.5))+1e-10)*sq(b.r[i]-b.l[i])*.25;
    W[i]=W[i]+q[j]*(H[i]-L[i]);
  }
 }
 for(int i=0;i<7;i++)p[6][i]=(max(0.,-.5*W[i].l)+1e-10)*sq(b.r[i]-b.l[i])*.25;
}
