#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
using I = int64_t;
using J = __int128;
struct Check {
  int L,R; I beta;
  const I *lambda, *g, *k, *base, *pads;
  I *count;
  J val(int x,int y,int z) const{
     const I *l=lambda+9*x, *gy=g+9*y,*gz=g+9*z,*r=k+9*std::abs(y-z);
     J dot=0;
     for(int h=0;h<9;++h) dot+=J(l[h])*(base[h]+gy[h]+gz[h]+r[h]);
     return dot;
  }
  bool ok(int x,int y,int z,int h,int lev) const{
     if(x>y||y>z)return true;
     ++count[lev];
     // Input scale 10^12. Pads are rounded up in 10^-12.
     int n=int(x>L&&x+h<R)+int(y>L&&y+h<R)+int(z>L&&z+h<R);
     J limit= (J(n)*this->beta-J(3)*pads[lev])*1000000000000LL;
     for(int f=0;f<8;++f){
        int i=x+((f&1)?h:0),j=y+((f&2)?h:0),k=z+((f&4)?h:0);
        if(val(i,j,k)+val(j,k,i)+val(k,i,j)>=limit) {
           if(h==1){ printf("bad node %d %d %d, scaled score %.10g\n",i,j,k,double(val(i,j,k)+val(j,k,i)+val(k,i,j))/3e24); return false; }
           int u=h/2;
           for(int p=0;p<8;++p)
             if(!ok(x+((p&1)?u:0),y+((p&2)?u:0),z+((p&4)?u:0),u,lev+1))return false;
           return true;
        }
     }
     return true;
  }
};
extern "C" int boxes(int L,int R,I beta,int levels,int cells,int h,const I *lp,const I *g,const I *k,const I *base,const I *pads,I *counts){
   I P[64]; Check C{L,R,beta,lp,g,k,base,P,counts};
   for(int i=0;i<cells;++i)for(int j=i;j<cells;++j)for(int l=j;l<cells;++l)
      {
        for(int v=0;v<=levels;++v){
           I q=pads[i*(levels+1)+v]+pads[j*(levels+1)+v]+pads[l*(levels+1)+v];
           P[v]=(q+2)/3;
        }
        if(!C.ok(i*h,j*h,l*h,h,0))return 0;
      }
   return 1;
}
