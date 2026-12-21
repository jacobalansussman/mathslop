#include <iostream>
#include <vector>
#include <cassert>
#include <algorithm>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
using Z=long long;
using Wide=__int128_t;
constexpr Z U=1000000000000000LL;
constexpr int N=100000000;
constexpr int J=26500;
Z pw(Z x,Z n,Z p){
 Z y=1;
 for(;n;n/=2,x=x*x%p)if(n%2)y=y*x%p;
 return y;
}
int main(){
 // units for indexing only, lower approximations of (1.001)^i
 Wide b=U;
 vector<Z> lo;
 for(int i=0;i<=J;i++){lo.push_back(b/U);b=b*1001/1000;}
 vector<bool> prime(N+1,true);
 vector<Z> bins[4];
 for(int d:{1,3,0})bins[d].resize(J+1);
 int i=0;
 for(int p=5;p<=N;p+=2)if(prime[p] && p%3){
  for(Z j=Z(p)*p;j<=N;j+=2*p)prime[j]=false;
  while(lo.at(i)<p)++i;
  Z z=1;
  if(p%3==1){
   for(int b=2;z==1;b++)z=pw(b,(p-1)/3,p);
   assert(z>1 && z<p-1 && (z*z+z+1)%p==0);
  }
  for(int d:{1,3,0}){
   int h=1;
   if(p%3==1){
    h=3;
    for(Z t:{z,p-1-z}){
     Z w=pw((4*d*t-3+p)%p,(p-1)/2,p);
     h+=w==0?1:w==1?2:0;
    }
    if((d*d+d+1)%p==0)h--;
    if(d==0)h=3; // omit the second polynomial for the basic sieve
   }
   assert(h<p && h>=1 && h<=7);
   bins[d][i]+=U*h/(p-h);
   assert(bins[d][i]>0 && bins[d][i]<10*U);
  }
 }
 for(int d:{1,3,0}){
  vector<Z> f(J+1);f[0]=U;
  for(int j=1;j<=J;j++)if(bins[d][j]){
   // Include at most one prime per logarithmic interval.
   for(int t=J;t>=j;t--){
    Wide v=f[t]+Wide(f[t-j])*bins[d][j]/U;
    assert(v>=0 && v<1000*U);
    f[t]=Z(v);
   }
  }
  Z total=0;
  for(int j=0;j<=J;j++){
   total+=f[j];assert(total>=U && total<1000*U);
   cout<<d<<" "<<j<<" "<<total<<"\n";
  }
 }
}
