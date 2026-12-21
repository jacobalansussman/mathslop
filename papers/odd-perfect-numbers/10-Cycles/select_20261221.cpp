// Stage one reads allcost and emits orders. Stage two also reads the lift report.
#include <bits/stdc++.h>
using namespace std;
constexpr int B=10000000;
int bits(int x){assert(x);return 32-__builtin_clz(x);}
int main(int argc,char**argv){
 const int K=argc>1?stoi(argv[1]):100;
 vector<int> ph(B+1),cap(B+1),cnt(B+1),u(B+1),loss(B+1,-1);
 iota(ph.begin(),ph.end(),0);
 for(int i=2;i<=B;i++)if(ph[i]==i)for(int j=i;j<=B;j+=i)ph[j]-=ph[j]/i;
 for(int d=3;d<=B;d++)if(d%4)
  for(int r=d+1;r<=B;r+=d)if(ph[r]==r-1)cap[d]+=bits(r),cnt[d]++;
 int rows=0;
 for(int d,c,y,b,h,e;cin>>d>>c>>y>>b>>h>>e;){
  assert(d>2&&d<=6000&&d%4&&loss[d]==-1&&cnt[d]==c);
  loss[d]=y;rows++;
 }
 assert(rows==4498);
 ifstream lifts;if(argc>2)lifts.open(argv[2]);
 long long work=0;int misses=0,sel=0,peak=0,at=0,top=0; long long primes=0,none=0;
 for(int d=3;d<=B;d++)if(d%4){
  int l=1+(2*bits(d)+2)/3;
  int take=0;
  if(d<=6000){
   if(d>2){assert(loss[d]>=0);take=ph[d]-l-loss[d];}
  }else if(!cnt[d]){take=ph[d]-l;none++;}
  else if((d<=80000)||1LL*K*u[d]<d-1){
   take=ph[d]-l-(4*cap[d]+2)/3-16;
   if(take>0){
    if(ph[d]==d-1)primes++;
    if(argc>2){int a,b,c;assert(lifts>>a>>b>>c);assert(a==d&&b==cnt[d]&&c>=0&&c<=1);}
    else cout<<d<<"\n";
    work+=1LL*d*cnt[d];sel++;
   }
  }
  if(take>0)for(int j=d;j<=B;j+=d)u[j]+=take;
  if(d>K+1&&1LL*K*u[d]<d-1){
   if(misses++<10)cerr<<"miss "<<d<<" "<<u[d]<<" "<<ph[d]<<" "<<cnt[d]<<"\n";
  }
  int z=u[d]?(d-2+u[d])/u[d]:d-1;
  if(z>peak)peak=z,at=d;
  if(1LL*K*u[d]<d-1)top=d;
 }
 cerr<<"K "<<K<<" work "<<work<<" rows "<<rows<<" selected "<<sel<<" primes "<<primes<<" absent "<<none<<" misses "<<misses<<" max "<<peak<<" at "<<at<<" trivial through "<<top<<endl;
 if(argc>2){int x;assert(!(lifts>>x));assert(!misses);}
}
