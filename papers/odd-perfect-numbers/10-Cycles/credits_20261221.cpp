#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using U=uint64_t;
constexpr int B=10000000;
int bits(int v){assert(v);return 32-__builtin_clz(v);}
U power(U a,int d,U m){
 U t=1;for(;d;d>>=1,a=(__uint128_t)a*a%m)if(d&1)t=(__uint128_t)t*a%m;return t;
}
int main(){
 vector<int> sp(B+1),phi(B+1),pr,cap(B+1),worst(B+1),loss(B+1,-1),A(B+1);
 phi[1]=1;
 for(int i=2;i<=B;i++){
  if(!sp[i]){
   pr.push_back(i);
   for(int j=i;j<=B;j+=i)if(!sp[j])sp[j]=i;
  }
  int p=sp[i],q=i/p;phi[i]=phi[q]*(q%p?p-1:p);
 }
 for(int d=6001;d<=B;d++)if(d%4)for(int r=d+1;r<=B;r+=d)if(sp[r]==r)cap[d]+=bits(r);
 // Small bases. Resolve every possible primitive contribution at large order.
 for(int p:pr)if(p>2&&p<32){
  vector<int> c(B+1);
  for(int r:pr)if(r>6000){
   int d=r-1;
   for(int x=d;x>1;){
    int q=sp[x];while(x%q==0)x/=q;
    while(d%q==0&&power(p,d/q,r)==1)d/=q;
   }
   if(d<=6000||d%4==0)continue;
   assert(power(p,d,r)==1);
   U m=U(r)*r;int e=1;
   if(power(p,d,m)==1){
    mpz_class M=m;
    for(;;){
     ++e; M*=r; mpz_class z=p;
     mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),d,M.get_mpz_t());
     if(z!=1)break;
    }
   }
   c[d]+=e*bits(r);
  }
  int b=bits(p)-1;
  for(int d=6001;d<=B;d++)worst[d]=max(worst[d],(c[d]+b-1)/b);
 }
 cerr<<"small-base maximum "<<*max_element(worst.begin(),worst.end())<<endl;
 ifstream f("allcost");
 int count=0;
 for(int d,n,w,p,h,e;f>>d>>n>>w>>p>>h>>e;){
  assert(d>=3&&d<=6000&&d%4&&w>=0&&loss[d]<0);
  count++;loss[d]=w;
 }
 assert(count==4498);
 int md=0,mx=0,miss=0,last=0;
 for(int d=3;d<=B;d++)if(d%4){
  if(d>6000)loss[d]=max(worst[d],(2*cap[d]+24+4)/5);
  assert(loss[d]>=0);
  int t=max(0,phi[d]-1-(2*bits(d)+2)/3-loss[d]);
  if(phi[d]-t>mx)mx=phi[d]-t,md=d;
  if(t)for(int j=d;j<=B;j+=d)A[j]+=t;
  if(2*A[d]<d-1){cout<<d<<"\n";miss++;last=d;}
 }
 cerr<<"max loss "<<mx<<" at "<<md<<" short cases "<<miss<<" last "<<last<<endl;
}
