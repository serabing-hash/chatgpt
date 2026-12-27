long long nodes=0,full=0,maxdepth=0,levels[120]{};
constexpr int nR=7;
bool stop(double C[][128],int r,double *wt){
 // simplex in r variables with 128 inequalities:
 // maximise total mass w_j subject to sum_j (1+C_ji) w_j <=1
 double A[129][nR+1];
 int idx[nR],basis[128];
 for(int j=0;j<r;j++) {idx[j]=j;A[128][j]=-1;}
 A[128][r]=0;
 for(int i=0;i<128;i++){
    basis[i]=i+r;
    for(int j=0;j<r;j++) A[i][j]=1+C[j][i];
    A[i][r]=1.;
 }
 for(int it=0;it<30;it++){
   int b=-1; double down=-1.e-12;
   for(int j=0;j<r;j++) if(A[128][j]<down){b=j;down=A[128][j];}
   if(b<0)break;
   int a=-1; double rat=1.e8;
   for(int i=0;i<128;i++)if(A[i][b]>1.e-12 && A[i][r]<rat*A[i][b]){
     a=i;rat=A[i][r]/A[i][b];
   }
   if(a<0)break;
   swap(idx[b],basis[a]);
   double q=1/A[a][b];A[a][b]=1;
   for(int j=0;j<=r;j++)A[a][j]*=q;
   for(int i=0;i<129;i++)if(i!=a){
     double w=A[i][b];A[i][b]=0;
     for(int j=0;j<=r;j++)A[i][j]-=w*A[a][j];
   }
   if(A[128][r]>1.000000000001){
      double p[nR]{};for(int i=0;i<128;i++)
      if(basis[i]<r && A[i][r]>0 && A[i][r]<10)p[basis[i]]=A[i][r];
      bool ok=true;
      for(int k=0;k<128;k++){
        double b=0;for(int j=0;j<r;j++) b+=C[j][k]*p[j];
        if(!(b< -1e-12)){ok=false;break;}
      }
      if(ok){
for(int i=0;i<r;i++)wt[i]=p[i];return true;
      }
   }
 }
 return false;
}
