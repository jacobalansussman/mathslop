// Input B. List odd prime d still possible for smooth Phi_d(p), p odd prime <= B.
// Large d are discarded only after an exhaustive search for exceptional lifts.
#include <bits/stdc++.h>
#include <gmpxx.h>
#include <omp.h>
using namespace std;
using U=uint64_t; using W=__uint128_t;
int bits(U a){assert(a);return 64-__builtin_clzll(a);}
U powm(U a,U b,U m){
 U r=1;
 for(;b;b>>=1,a=(W)a*a%m) if(b&1)r=(W)r*a%m;
 return r;
}
U gen(U r,U d){
 for(U a=2;a<r;++a){
  U g=powm(a,(r-1)/d,r);
  if(g!=1)return g;
 }
 abort();
}
struct Step{
 U n,inv,g;
 Step(U m,U a):n(m),inv(1),g(((W)a<<64)%m){
  for(int i=0;i<6;i++)inv*=2-n*inv;
  assert(inv*n==1 && n<(1ULL<<60));
 }
 inline U next(U x) const{
  W t=(W)x*g;
  U h=(U)t*inv;
  U z=(U)(t>>64)-(U)(((W)h*n)>>64);
  return z>=n?z+n:z; // negative high-word difference wraps
 }
};
int main(int argc,char**argv){
 assert(argc==2);
 int B=stoi(argv[1]);assert(B>=3&&B<=20000000);
 vector<int> sp(B+1),pr;
 for(int i=2;i<=B;++i)if(!sp[i]){
  for(int j=i;j<=B;j+=i)if(!sp[j])sp[j]=i;
  if(i>2)pr.push_back(i);
 }
 vector<int> cap(B+1);
 vector<pair<int,int>> todo;
 for(int r:pr)for(int a=r-1;a>1;){
  int d=sp[a];while(a%d==0)a/=d;
  if(d!=2){cap[d]+=2*bits(r);todo.emplace_back(r,d);}
 }
 vector<char> live(B+1);
 for(int d:pr)if(cap[d] && 2*(cap[d]+bits(d))>=3*(d-1)) live[d]=1;
 U lifts=0,squares=0,cubes=0;
 vector<array<int,3>> found;
 #pragma omp parallel for schedule(dynamic,32) reduction(+:lifts,squares,cubes)
 for(int i=0;i<(int)todo.size();++i){
  auto [r,d]=todo[i]; if(live[d])continue;
  U m=U(r)*r; U g=powm(gen(r,d),r,m);
#ifdef REVERSE_ROOTS
  g=powm(g,d-1,m);
#endif
  Step s(m,g);
  assert(g%r!=1 && powm(g,d,m)==1);
  U y=1;
  for(int j=1;j<d;j++){
   y=s.next(y);
   if(y<=U(B)){
    for(U p=y;p<=U(B);p+=m)if(p>2 && sp[p]==int(p)){
      ++squares;
      assert(powm(p,d,m)==1 && p%r!=1);
      mpz_class mod=mpz_class(m)*r, z=p;
      mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),d,mod.get_mpz_t());
      if(z==1){
       ++cubes;
       #pragma omp critical
       found.push_back({d,r,int(p)});
      }
    }
   }
  }
  assert(s.next(y)==1);lifts+=d-1;
 }
 for(auto [d,r,p]:found){live[d]=1;cerr<<"cube "<<d<<" "<<r<<" "<<p<<"\n";}
 cerr<<"B "<<B<<" odd primes "<<pr.size()<<" (r,d) "<<todo.size()<<" lifts "<<lifts<<" squares "<<squares<<" cubes "<<cubes<<"\n";
 int n=0,mx=0;for(int d:pr)if(live[d]){cout<<d<<"\n";mx=d;++n;}
 cerr<<"retained "<<n<<" max "<<mx<<"\n";
 return 0;
}
