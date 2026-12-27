#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using I=int64_t;
using J=__int128;
struct Tree {
   const I *l,*f,*k,*a,*pad;
   I *counts;
   J val(int x, int y, int z) const{
       J s=0;
       for (int j=0; j<8; j++) s+=J(l[x*8+j])*(a[j]+f[y*8+j]+f[z*8+j]+k[std::abs(y-z)*8+j]);
       return s;
   }
   bool check(int x,int y,int z,int h,int v){
       if (y<x || z<y) return true;
       counts[v]++;
       for (int b=0;b<8;b++){
          int i=x+h*((b>>2)&1),j=y+h*((b>>1)&1),q=z+h*(b&1);
          J V=val(i,j,q)+val(j,q,i)+val(q,i,j);
          if (V>=-J(30000000000LL)*pad[v]){
              if (h==1){
                 std::printf("failure at %d %d %d %.12g vs %.12g\n",i,j,q,double(V)/3e20,-double(pad[v])*1e-10);
                 std::fflush(stdout);return false;
              }
              for (int m=0;m<8;m++)
                 if (!check(x+(h/2)*((m>>2)&1),y+(h/2)*((m>>1)&1),z+(h/2)*(m&1),h/2,v+1))return false;
              break;
          }
       }
       return true;
   }
};
extern "C" int test(int depth,const I *l,const I *f,const I *k,const I *a,const I *pad,I *counts){
   Tree t{l,f,k,a,pad,counts};
   // Split at 3.2 before interpolation.
   int h=1<<(depth-1);
   for(int i=0;i<=1;i++)for(int j=i;j<=1;j++)for(int z=j;z<=1;z++)
      if (!t.check(i*h,j*h,z*h,h,1))return 0;
   return 1;
}
