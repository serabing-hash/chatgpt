#include <cstdint>
#include <cstdlib>
#include <algorithm>
using I = int64_t;
using J = __int128;
struct Check {
  const I *lambda, *g, *k, *base, *pads;
  I *count;
  J val(int x,int y,int z) const{
     const I *l=lambda+10*x, *gy=g+10*y,*gz=g+10*z,*r=k+10*std::abs(y-z);
     J dot=0;
     for(int h=0;h<10;++h) dot+=J(l[h])*(base[h]+gy[h]+gz[h]+r[h]);
     return dot;
  }
  bool ok(int x,int y,int z,int h,int lev) const{
     if(x>y||y>z)return true;
     ++count[lev];
     // Input scale 10^12. Pads are rounded up in 10^-12.
     J limit=-J(pads[lev])*3000000000000LL;
     for(int f=0;f<8;++f){
        int i=x+((f&1)?h:0),j=y+((f&2)?h:0),k=z+((f&4)?h:0);
        if(val(i,j,k)+val(j,k,i)+val(k,i,j)>=limit) {
           if(h==1)return false;
           int u=h/2;
           for(int p=0;p<8;++p)
             if(!ok(x+((p&1)?u:0),y+((p&2)?u:0),z+((p&4)?u:0),u,lev+1))return false;
           return true;
        }
     }
     return true;
  }
};
extern "C" int boxes(int cells,int h,const I *lp,const I *g,const I *k,const I *base,const I *pads,I *counts){
   Check C{lp,g,k,base,pads,counts};
   for(int i=0;i<cells;++i)for(int j=i;j<cells;++j)for(int l=j;l<cells;++l)
      if(!C.ok(i*h,j*h,l*h,h,0))return 0;
   return 1;
}
