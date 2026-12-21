#define main order_cost_unused
#include "order_cost_20261221.cpp"
#undef main
// Multiplication by g modulo odd m, using a 64-bit radix.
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
  return z>=n?z+n:z;
 }
};
int main(){
 vector<int> sp(B+1),D;
 for(int i=2;i<=B;i++)if(!sp[i])for(int j=i;j<=B;j+=i)if(!sp[j])sp[j]=i;
 for(int d;cin>>d;){assert(d>6000&&d<=B);D.push_back(d);}
 vector<array<int,3>> results(D.size());
 U squares=0;
 #pragma omp parallel for schedule(dynamic,1) reduction(+:squares)
 for(int i=0;i<int(D.size());i++){
  int d=D[i],count=0,cubes=0;vector<int> fac;
  for(int x=d;x>1;){int l=sp[x];fac.push_back(l);while(x%l==0)x/=l;}
  for(int r=d+1;r<=B;r+=d)if(sp[r]==r){
   ++count;U g=0;
   for(int b=2;b<r;b++){
    g=modpow(b,(r-1)/d,r);
    if(all_of(fac.begin(),fac.end(),[&](int l){return modpow(g,d/l,r)!=1;}))break;
   }
   U m=U(r)*r;g=modpow(g,r,m);
   assert(modpow(g,d,m)==1);
   for(int l:fac)assert(modpow(g,d/l,r)!=1);
#ifdef BACKWARD
   g=modpow(g,d-1,m);
#endif
   Step s(m,g);U y=1;
   assert(m>B);
   for(int j=1;j<d;j++){
    y=s.next(y);
    if(y<=B && y>2 && sp[y]==int(y) && gcd(j,d)==1){
     ++squares;assert(modpow(y,d,m)==1);
     mpz_class mod=mpz_class(m)*r,z=y;
     mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),d,mod.get_mpz_t());
     if(z==1){
      ++cubes;
      mod*=r;z=y;
      mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),d,mod.get_mpz_t());
      assert(z!=1);
      #pragma omp critical
      cerr<<"cube "<<d<<" "<<r<<" "<<y<<endl;
     }
    }
   }
   assert(s.next(y)==1);
  }
  results[i]={d,count,cubes};
 }
 for(auto a:results)cout<<a[0]<<" "<<a[1]<<" "<<a[2]<<"\n";
 cerr<<"square hits "<<squares<<endl;
}
