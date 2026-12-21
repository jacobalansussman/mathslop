// Enumerate all orders d>6000, 4 not dividing d, for odd prime bases through B.
#include <bits/stdc++.h>
#include <gmpxx.h>
#include <omp.h>
using namespace std;
using U=uint64_t; using W=__uint128_t;
U power(U a,U b,U m){
 U t=1; for(;b;b>>=1,a=W(a)*a%m) if(b&1)t=W(t)*a%m;return t;
}
struct Mul{
 U m,i=1,g;
 Mul(U n,U a):m(n),g((W(a)<<64)%n){
  for(int k=0;k<6;k++)i*=2-m*i;
  assert(i*m==1 && m<(1ULL<<50));
 }
 inline U step(U x)const{
  W t=W(x)*g;U h=U(t)*i;
  U v=U(t>>64)-U((W(h)*m)>>64);
  return v>=m?v+m:v;
 }
};
int main(int argc,char**argv){
 const int B=argc==1?10000000:stoi(argv[1]);assert(B>=6000&&B<=10000000);
 vector<int> sp(B+1),pr;
 for(int i=2;i<=B;i++)if(!sp[i]){
  for(int j=i;j<=B;j+=i)if(!sp[j])sp[j]=i;
  if(i>6000)pr.push_back(i);
 }
 U steps=0,squares=0,groups=0;vector<array<int,3>> cubes;
 #pragma omp parallel for schedule(dynamic,32) reduction(+:steps,squares,groups)
 for(int ix=0;ix<(int)pr.size();ix++){
  int r=pr[ix],h=r-1;while(h%2==0)h/=2;
  int n=2*h;if(n<=6000)continue;
  vector<int> fac;
  for(int a=n;a>1;){int l=sp[a];fac.push_back(l);while(a%l==0)a/=l;}
  U m=U(r)*r,g=0;
  for(int a=2;a<r;a++){
   g=power(a,(r-1)/n,r);
   if(all_of(fac.begin(),fac.end(),[&](int l){return power(g,n/l,r)!=1;}))break;
  }
  g=power(g,r,m);
#ifdef BACKWARD
  g=power(g,n-1,m);
#endif
  assert(power(g,h,m)==m-1);
  for(int l:fac)assert(power(g,n/l,m)!=1);
  groups++;steps+=h;
  auto test=[&](U p,int j){
   if(p<3||p>U(B)||sp[p]!=int(p))return;
   int d=n/gcd(n,j); if(d<=6000)return;
   squares++;
   assert(power(p,d,m)==1);
   mpz_class z=p,M=mpz_class(m)*r;
   mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),d,M.get_mpz_t());
   if(z==1){
    M*=r;z=p;
    mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),d,M.get_mpz_t());assert(z!=1);
    #pragma omp critical
    cubes.push_back({d,r,int(p)});
   }
  };
  constexpr int L=8;
  U y[L];y[0]=1;
  for(int t=1;t<L;t++)y[t]=W(y[t-1])*g%m;
  Mul mul(m,power(g,L,m));
  const U span=2ULL*B;
  for(int j=0;j<h;j+=L){
   U flags=0;
   #pragma GCC unroll 8
   for(int t=0;t<L;t++)flags|=(y[t]+B<=span || y[t]+B>=m);
   if(flags)for(int t=0;t<L&&j+t<h;t++){
    if(y[t]<=U(B))test(y[t],j+t);
    if(y[t]>=m-B)test(m-y[t],j+t+h);
   }
   #pragma GCC unroll 8
   for(int t=0;t<L;t++)y[t]=mul.step(y[t]);
  }
  for(int t=0;t<L;t++)assert(y[t]==power(g,(h+L-1)/L*L+t,m));
 }
 sort(cubes.begin(),cubes.end());
 for(auto [d,r,p]:cubes)cout<<"cube "<<d<<" "<<r<<" "<<p<<"\n";
 cout<<"B "<<B<<" groups "<<groups<<" steps "<<steps<<" squares "<<squares<<" cubes "<<cubes.size()<<endl;
}
