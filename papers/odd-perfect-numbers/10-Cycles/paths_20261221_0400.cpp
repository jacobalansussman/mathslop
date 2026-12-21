#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cmath>
#include <numeric>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
using Z=int64_t;
const int M=1000000;
const Z UNIT=100000000000000LL;
Z F(Z p){assert(p>=0 && p<=3000000000LL);return p*p+p+1;}
Z power(Z p,Z a,Z l){
 Z x=1;
 for(;a;a/=2,p=p*p%l)if(a%2)x=x*p%l;
 return x;
}
vector<int> primes;
vector<char> prime(M+1,1);
vector<pair<int,int>> roots;
bool test(Z p){
 if(p<=M)return prime[p];
 for(int t:primes){
  if(p%t==0)return false;
  if(Z(t)*t>p)return true;
 }
 for(Z t=M+1;t*t<=p;t+=2)if(p%t==0)return false;
 return true;
}
void init(){
 prime[0]=prime[1]=false;
 for(int p=2;p<=M;p++)if(prime[p]){
  primes.push_back(p);
  for(int i=2*p;i<=M;i+=p)prime[i]=false;
  if(p%3==1){
   Z r=1;
   for(int b=2;r==1;b++){assert(b<p);r=power(b,(p-1)/3,p);}
   assert(r>0 && r<p-1 && F(r)%p==0 && F(p-1-r)%p==0 && r!=p-1-r);
   roots.push_back({p,int(r)});roots.push_back({p,p-1-int(r)});
  }
 }
}
#include <map>
#include <set>
map<Z,Z> edges;
map<Z,vector<Z>> rev;
void add(Z p,Z l){
 assert(p>3 && p<5000000000000LL && l>3 && l<5000000000000LL);
 assert(F(p%l)%l==0);
 rev[l].push_back(p);
}
// A certified path to 7 with no appearance of q.
bool ordinary(Z p,Z q){
 while(p!=7){
  if(p==q || !edges.count(p))return false;
  p=edges.at(p);
 }
 return true;
}
bool excluded_as_special(Z q){
 if(q%12!=1)return true;
 Z h=(q+1)/2;
 for(int p:primes){
  if(Z(p)*p>h)break;
  if(h%p==0){
   if(ordinary(p,q))return true;
   while(h%p==0)h/=p;
  }
 }
 // A composite leftover cannot be a key, since all paths start at primes.
 return ordinary(h,q);
}
vector<char> excluded(M+1);
// Gather arrows, then verify all selected edges and termination independently.
void certify(){
 vector<char> has(M+1);
 for(auto [l,r]:roots)
  for(int p=r;p<=M;p+=l)if(p>3&&prime[p]){add(p,l);has[p]=1;}
 for(int p:primes)if(p>3&&!has[p]){
  Z v=F(p)/(p%3==1?3:1);
  assert(test(v));add(p,v);
  for(int l:primes)if(l%3==1 && F(v%l)%l==0){add(v,l);break;}
 }
 for(auto [p,l]: vector<pair<Z,Z>>{{3348577,3737657091169},{3737657091169,181},{1674289,934415109937},{934415109937,79}}){
  assert(test(p)&&test(l));add(p,l);
 }
 vector<Z> Q={7};edges[7]=0;
 for(size_t i=0;i<Q.size();i++){
  Z l=Q[i];
  for(Z p:rev[l])if(!edges.count(p)){
   edges[p]=l;Q.push_back(p);
  }
 }
 edges[5419]=31; edges[1009]=37;
 map<Z,bool> block;
 for(auto [p,l]:edges){
  assert(test(p));
  if(p!=7)assert(edges.count(l)&&F(p%l)%l==0);
  Z u=p;int d=0;
  while(u!=7){assert(++d<100);u=edges.at(u);}
 }
 for(auto [p,l]:edges)block[p]=excluded_as_special(p);
 Z mass=0;int count=0;
 for(int p:primes)if(p>3){
  Z u=p;
  while(u!=7&&edges.count(u)&&block.at(u))u=edges.at(u);
  if(u==7)excluded[p]=1;
  else{assert(p>=383);if(count<12)cout<<p<<" ";count++;mass+=(UNIT+p-2)/(p-1);}
 }
 assert(count==2854 && mass==3530000414996LL);
 cout<<"small "<<count<<" "<<mass<<endl;
}
// Tonelli-Shanks, verified roots only
Z root(Z a,Z l){
 if(!a)return 0;
 if(power(a,(l-1)/2,l)!=1)return -1;
 Z n=l-1,s=0;
 while(n%2==0){n/=2;s++;}
 Z g=2;
 while(power(g,(l-1)/2,l)!=l-1)g++;
 Z c=power(g,n,l),x=power(a,(n+1)/2,l),t=power(a,n,l);
 while(t!=1){
  Z i=0,w=t;
  while(w!=1){w=w*w%l;i++;assert(i<s);}
  Z b=power(c,1LL<<(s-i-1),l);
  x=x*b%l; c=b*b%l;t=t*c%l;s=i;
 }
 assert(x*x%l==a);return x;
}
int main(){
 init();certify();
 const Z Y=100000000000LL;
 const int W=3000000;
 vector<pair<int,int>> basic,extra[4];
 for(int p:primes)if(p>3&&Z(p)*p<=Y)basic.push_back({p,0});
 for(auto [l,r]:roots){
  basic.push_back({l,r});
  if(!excluded[l])continue;
  for(int d:{1,3}){
   Z b=root((4LL*d*r-3+l)%l,l);
   if(b<0)continue;
   for(Z t:{b,l-b}){
    Z x=((t+l-1)*((l+1)/2))%l;
    assert((F(x)-Z(d)*r)%l==0);
    extra[d].push_back({l,int(x)});
   }
  }
 }
 for(int p:primes)if(p>3&&!excluded[p]){
  if(p%12==1 && !excluded_as_special(p))assert(p>=9277);
  if(p%3==1)assert(p>=601);
  assert(p>=383);
 }
 for(int p:primes)if(p>3&&!excluded[p])cout<<"p "<<p<<"\n";
 for(int d:{1,3}){
  Z n=0,sum=0;
  auto tests=basic;
  tests.insert(tests.end(),extra[d].begin(),extra[d].end());
  #pragma omp parallel for reduction(+:n,sum) schedule(dynamic)
  for(Z block=0;block<Y/(6*W)+1;block++){
   Z a=block*6*W+(d==3?1:5);
   vector<char> yes(W,1);
   for(auto [p,r]:tests){
    Z k=(Z(r)-a)%p;
    if(k<0)k+=p;
    while(k%6)k+=p;
    for(int i=k/6;i<W;i+=p)yes[i]=0;
   }
   for(int i=0;i<W;i++)if(yes[i]){
    Z p=a+6*i;
    if(p>M&&p<=Y){n++;sum+=(UNIT+p-2)/(p-1);}
   }
  }
  cout<<"large "<<d<<" "<<n<<" "<<sum<<endl;
 }
}
