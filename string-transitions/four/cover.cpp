#include "core.h"
#include "stop.h"
const double ref[]={.370009904913442432,.2388750418556421,.3775744299083243,.420677767121153725,.67912448195224663,.7508464620446553,.9452732850242681};
constexpr double rad[]={1,1,6,1,1,1,1};
const Box start={{.3249,.1929,.0199,.40279,.55329,.72114,.91879},{.4471,.3151,.9401,.43959,.72079,.86359,.97059}};
double local=1.8e-5;
double margin=4.e-13;
void emit(double *w){for(int i=0;i<7;i++)printf("%lld%c",llround(w[i]*1.e15),i==6?10:32);}
bool trycut(Box &b,int &j){
 double p[7][7],C[7][128],w[7]{},d=0;
 pads(b,p);
 verts(b,C);
 double scale=0;
 for(int k=0;k<128;k++){
  double s=0;
  for(int i=0;i<6;i++)s+=q[i]*C[i][k];
  C[6][k]=s;
 }
 for(int i=0;i<7;i++){
  double e=margin;for(int k=0;k<7;k++)e+=p[i][k];
  double f=-1e9;
  for(int k=0;k<128;k++){C[i][k]+=e;f=max(f,C[i][k]);scale=max(scale,abs(C[i][k]));}
  if(f<0){w[i]=1;emit(w);return true;}
 }
 for(int k=0;k<7;k++){
  double a=p[6][k]+.00008*sq(b.r[k]-b.l[k]);
  for(int i=0;i<6;i++)a+=.12*q[i]*p[i][k];
  if(a>d){j=k;d=a;}
 }
 for(auto &row:C)for(double &x:row)x*=.95/scale;
 if(!stop(C,7,w))return false;emit(w);return true;
}
void search(Box b,int dep){
 maxdepth=max(maxdepth,(long long)dep);nodes++;
 double d=0;
 for(int i=0;i<7;i++)d=max(d,max(abs(b.l[i]-ref[i]),abs(b.r[i]-ref[i]))/rad[i]);
 if(d<local){puts("7");full++;return;}
 if(nodes%100000==0)fprintf(stderr,"nodes %lld full %lld depth %lld loc %.5g\n",nodes,full,maxdepth,d);
 int j=-1;
 if(trycut(b,j))return;
 if(dep>160 || j<0 || nodes>10000000){
   fprintf(stderr,"FAIL %g\n",d);for(int i=0;i<7;i++)fprintf(stderr,"%d %.16g %.16g\n",i,b.l[i]-ref[i],b.r[i]-ref[i]);exit(1);
 }
 printf("%d\n",j);Box c=b;
 b.r[j]=c.l[j]=(b.l[j]+b.r[j])*.5;
 search(b,dep+1);search(c,dep+1);
}
int main(int argc,char** argv){
 if(argc>3)local=atof(argv[3]);
 for(int k=atoi(argv[1]);k<atoi(argv[2]);k++){
   fprintf(stderr,"orth %d nodes %lld full %lld dep %lld\n",k,nodes,full,maxdepth);
   Box b=start;
   for(int i=0;i<7;i++)(k>>i&1?b.l[i]:b.r[i])=ref[i];
   search(b,0);
 }
 fprintf(stderr,"Done %lld depth %lld full %lld\n",nodes,maxdepth,full);
}
