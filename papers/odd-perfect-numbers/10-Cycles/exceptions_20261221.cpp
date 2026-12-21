// List precisely the nonsmooth rows with z^2 < p^(k-1), excluding 4 | sigma.
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using U=uint64_t;using Z=mpz_class;
constexpr int B=10000000;
int bits(int v){assert(v);return 32-__builtin_clz(v);}
U power(U a,int d,U m){
 U t=1;for(;d;d>>=1,a=(__uint128_t)a*a%m)if(d&1)t=(__uint128_t)t*a%m;return t;
}
struct Hit{int p,r;};
int main(){
 vector<int> sp(B+1),pr,D,K;
 for(int i=2;i<=B;i++)if(!sp[i]){
  if(i!=2)pr.push_back(i);
  for(int j=i;j<=B;j+=i)if(!sp[j])sp[j]=i;
 }
 for(int k;cin>>k;){assert(k>=3&&k<=810&&k%4);K.push_back(k);}
 assert(K.size()==98);
 vector<vector<Hit>> H(811);
 for(int d=3;d<=810;d++)if(any_of(K.begin(),K.end(),[&](int k){return k%d==0;}))D.push_back(d);
 #pragma omp parallel for schedule(dynamic,1)
 for(int i=0;i<(int)D.size();i++){
  int d=D[i];vector<int> fac;
  for(int a=d;a>1;){int l=sp[a];fac.push_back(l);while(a%l==0)a/=l;}
  for(int r=d+1;r<=B;r+=d)if(sp[r]==r){
   U g=0;
   for(int b=2;b<r;b++){
    g=power(b,(r-1)/d,r);
    if(all_of(fac.begin(),fac.end(),[&](int l){return power(g,d/l,r)!=1;}))break;
   }
   assert(power(g,d,r)==1);
   for(int l:fac)assert(power(g,d/l,r)!=1);
#ifdef BACKWARD
   g=power(g,d-1,r);
#endif
   U y=1;
   for(int j=1;j<d;j++){
    y=y*g%r;if(gcd(j,d)!=1)continue;
    for(int p=y;p<=B;p+=r)if(p>2&&sp[p]==p){
     H[d].push_back({p,r});
     U m=U(r)*r;
     if(power(p,d,m)==1){
      Z M=m;
      for(;;){
       H[d].push_back({p,r});
       M*=r;Z z=p;mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),d,M.get_mpz_t());
       if(z!=1)break;
      }
     }
    }
   }
   assert(y*g%r==1);
  }
 }
 ofstream recovered("recovered");
 long long checked=0,trials=0,exc=0,smooth=0;
 for(int k:K){
  vector<int> c(B+1);vector<int> test;
  for(int d:D)if(k%d==0)for(auto [p,r]:H[d])c[p]+=bits(r);
  for(int p:pr)if(k%2||p%4==1){
   checked++;
   int upper=c[p]+bits(k)+(k%2?0:bits(p+1));
   if(2*upper>(bits(p)-1)*(k-1)){c[p]=test.size();test.push_back(p);}
   else c[p]=-1;
  }
  vector<vector<int>> factors(test.size());
  for(int d:D)if(k%d==0)for(auto [p,r]:H[d])if(c[p]>=0&&(k%2||p%4==1))factors[c[p]].push_back(r);
  trials+=test.size();
  for(int p:test){
   vector<int>&F=factors[c[p]];
   Z X;mpz_ui_pow_ui(X.get_mpz_t(),p,k-1);Z z=(X*p-1)/(p-1);
   if(k%2==0)for(int a=p+1;a>1;a/=sp[a])F.push_back(sp[a]);
   for(int r:F){assert(z%r==0);z/=r;}
   for(int a=k;a>1;){
    int r=sp[a];while(a%r==0)a/=r;
    while(z%r==0)F.push_back(r),z/=r;
   }
   if(z==1){smooth++;sort(F.begin(),F.end());recovered<<p<<" "<<k-1;for(int r:F)recovered<<" "<<r;recovered<<"\n";continue;}
   assert(z>B);
   if(z*z<X){
    sort(F.begin(),F.end());exc++;
    cout<<p<<" "<<k-1<<" "<<z;for(int r:F)cout<<" "<<r;cout<<"\n";
   }
  }
 }
 cerr<<"orders "<<D.size()<<" checked "<<checked<<" exact trials "<<trials<<" smooth "<<smooth<<" exceptional "<<exc<<endl;
}
