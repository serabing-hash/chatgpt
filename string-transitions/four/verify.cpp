#include "rigorous.h"
const double ref[]={.370009904913442432,.2388750418556421,.3775744299083243,.420677767121153725,.67912448195224663,.7508464620446553,.9452732850242681};
constexpr double rad[]={1,1,6,1,1,1,1};
const Box start={{.3249,.1929,.0199,.40279,.55329,.72114,.91879},{.4471,.3151,.9401,.43959,.72079,.86359,.97059}};
long long nodes=0,leaves=0,nearby=0,bad=0; int depth=0;
double worst=-1e5;
void verify(Box b,int dep){
 ++nodes;
 depth=max(dep,depth);
 assert(dep<=150);
 char line[400];assert(fgets(line,400,stdin));
 if(line[1]=='\n'){
    int i=line[0]-48;assert(i>=0&&i<=7);
    if(i==7){
     nearby++;
     for(int k=0;k<7;k++)assert(mag(I(b.l[k],b.r[k])-I(ref[k]))<rad[k]*.0000185);
     return;
    }
    Box c=b;
    b.r[i]=c.l[i]=(b.l[i]+b.r[i])*.5;
    assert(c.l[i]>b.l[i]&&c.l[i]<c.r[i]);
    verify(b,dep+1);verify(c,dep+1);return;
 }
 long long w[7];
 assert(sscanf(line,"%lld %lld %lld %lld %lld %lld %lld",w,w+1,w+2,w+3,w+4,w+5,w+6)==7);
 long long n=0;for(long long x:w){assert(x>=0&&x<=8000000000000000LL);n+=x;}
 assert(n>0&&n<=8000000000000000LL);
 I wt[6];
 for(int i=0;i<6;i++)wt[i]=(w[i]||w[6])?(I(double(w[i]))+q[i]*I(double(w[6])))/I(double(n)):I(0);
 auto r=vertex(b,wt),s=allowance(b,wt);
 double g=(r+s).u;
 assert(isfinite(g));
 worst=max(worst,g); leaves++;
 if(!(g<0)){
   if(++bad<=3)printf("Fail %lld %.14g %.14g\n",nodes,r.u,s.u);
 }
}
int main(){
 init();
 for(int k=0;k<128;k++){
   Box b=start;
   for(int i=0;i<7;i++)(k>>i&1?b.l[i]:b.r[i])=ref[i];
   verify(b,0);
   if(k%8==7){printf("through %d: nodes %lld rejected %lld local %lld max upper %.10g unresolved %lld\n",k,nodes,leaves,nearby,worst,bad);fflush(stdout);}
 }
 assert(getchar()==EOF&&!ferror(stdin));
 assert(worst< -3.70e-13); assert(nodes==2*(leaves+nearby)-128&&bad==0);
 printf("PASS %lld nodes, %lld exterior, %lld local, depth %d\n",nodes,leaves,nearby,depth);
}
