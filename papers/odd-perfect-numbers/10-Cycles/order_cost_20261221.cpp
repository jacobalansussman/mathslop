// Enumerate all bases up to B with small primitive prime divisors at each order.
// Compile with assertions. Input is a list of orders, no repeated order.
#include <bits/stdc++.h>
#include <gmpxx.h>
#include <omp.h>
using namespace std;
using U=uint64_t; using W=__uint128_t;
const int B=10000000;
int bits(U x){assert(x);return 64-__builtin_clzll(x);}
U modpow(U x,U a,U n){
 U t=1;for(;a;a>>=1,x=(W)x*x%n)if(a&1)t=(W)t*x%n;return t;
}
int main(){
 vector<int> sp(B+1),D;
 for(int i=2;i<=B;++i)if(!sp[i])for(int j=i;j<=B;j+=i)if(!sp[j])sp[j]=i;
 for(int d;cin>>d;){assert(d>=3&&d<=B);D.push_back(d);}
 vector<array<U,6>> results(D.size());
 #pragma omp parallel
 {
 vector<int> cost(B+1);
 #pragma omp for schedule(dynamic,1)
 for(int i=0;i<int(D.size());i++){
  int d=D[i],ph=d;vector<int> fac;
  for(int x=d;x>1;){int l=sp[x];fac.push_back(l);ph-=ph/l;while(x%l==0)x/=l;}
  vector<bool> unit(d,true);for(int l:fac)for(int j=0;j<d;j+=l)unit[j]=false;
  int count=0,worst=0,base=0;U hits=0,squares=0;
  vector<int> used;
  for(int r=d+1;r<=B;r+=d)if(sp[r]==r){
   ++count;U g=0;
   for(int b=2;b<r;b++){
    g=modpow(b,(r-1)/d,r);
    if(all_of(fac.begin(),fac.end(),[&](int l){return modpow(g,d/l,r)!=1;}))break;
   }
   assert(modpow(g,d,r)==1);
   for(int l:fac)assert(modpow(g,d/l,r)!=1);
#ifdef BACKWARD
   g=modpow(g,d-1,r);
#endif
   U y=1;
   for(int j=1;j<d;j++){
    y=y*g%r;
    if(!unit[j])continue;
    for(int p=y;p<=B;p+=r)if(p>2&&sp[p]==p){
     ++hits;int e=1;
     U m=U(r)*r;
     if(modpow(p,d,m)==1){
      ++squares;mpz_class mod=m;
      do{
       ++e;mod*=r;mpz_class z=p;
       mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),d,mod.get_mpz_t());
       if(z!=1)break;
      }while(true);
     }
     if(!cost[p])used.push_back(p);
     cost[p]+=bits(r)*e;
    }
   }
   assert(y*g%r==1);
  }
  for(int p:used){
   int b=bits(p)-1,loss=(cost[p]+b-1)/b;
   if(loss>worst||(loss==worst&&p<base))worst=loss,base=p;
   cost[p]=0;
  }
  results[i]={U(d),U(count),U(worst),U(base),hits,squares};
 }
 }
 for(auto a:results){for(auto x:a)cout<<x<<" ";cout<<"\n";}
 return 0;
}
