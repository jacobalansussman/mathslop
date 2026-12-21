// Independent coverage check using factorization of r-1 and divisor sums by prime powers.
// Inputs: allcost and finalreport. Does not reproduce the selection logic.
#include <bits/stdc++.h>
using namespace std;
constexpr int B=10000000;
int len(int x){int b=0;while(x){b++;x/=2;}return b;}
int main(){
 vector<int> sp(B+1),phi(B+1),cnt(B+1),bits(B+1),v(B+1),loss(B+1,-1);
 phi[1]=1;
 for(int i=2;i<=B;i++){
  if(!sp[i]){
   for(int j=i;j<=B;j+=i)if(!sp[j])sp[j]=i;
   for(int j=1;j<= (i-1)/j;j++)if((i-1)%j==0){
    int k=(i-1)/j;
    cnt[j]++;bits[j]+=len(i);
    if(k!=j){cnt[k]++;bits[k]+=len(i);}
   }
  }
  int p=sp[i],q=i/p;phi[i]=phi[q]*(q%p?p-1:p);
 }
 ifstream a("allcost"),b("finalreport");
 long long hits=0,sq=0,roots=0,pairs=0;
 for(int d,c,w,p,h,e;a>>d>>c>>w>>p>>h>>e;){
  assert(d>=3&&d<=6000&&c==cnt[d]&&loss[d]==-1&&w>=0);
  loss[d]=w;hits+=h;sq+=e;
 }
 int n=0,cu=0;
 for(int d,r,c;b>>d>>r>>c;){
  assert(d>6000&&d<=B&&r==cnt[d]&&loss[d]==-1&&c>=0&&c<=1);
  loss[d]=(4*bits[d]+2)/3+16;
  n++;cu+=c;roots+=1LL*(d-1)*r;pairs+=r;
 }
 assert(n==242280);
 for(int i=3;i<=B;i++)if(i%4){
  if(i<=6000)assert(loss[i]>=0);
  if(i>6000&&!cnt[i])loss[i]=0;
  if(loss[i]>=0)v[i]=max(0,phi[i]-1-(2*len(i)+2)/3-loss[i]);
 }
 // Zeta transform, one prime at a time, in ascending multiple order.
 for(int p=2;p<=B;p++)if(sp[p]==p)
  for(int j=1;j<=B/p;j++)v[j*p]+=v[j];
 int last=0,num=0,first=0,equal=0;
 for(int k=2;k<=B;k++)if(k%4){
  num++;if(100LL*v[k]<k-1)last=k;
  if(99LL*v[k]<k-1&&k>101){if(!first)first=k;equal++;}
 }
 cout<<"direct hits "<<hits<<" squares "<<sq<<"\n";
 cout<<"selected "<<n<<" pairs "<<pairs<<" orbit steps "<<roots<<" cubes "<<cu<<"\n";
 cout<<"lengths "<<num<<" last requiring trivial bound "<<last<<" first above 101 needing >99 "<<first<<" total "<<equal<<endl;
 assert(last<=101);
}
