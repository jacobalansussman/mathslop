#include <iostream>
#include <vector>
#include <cmath>
#include <cassert>
using namespace std;
using Z=long long;
Z pw(Z b,Z a,Z p){
 Z x=1;
 for(;a;a/=2,b=b*b%p)if(a%2)x=x*b%p;
 return x;
}
int main(){
 const int n=100000000;
 const Z U=1000000000000000LL;
 for(int d:{1,3}){
 vector<Z> f(n+1,U);vector<bool> pr(n+1,true);
 for(int p=5;p<=n;p+=2)if(pr[p]&&p%3){
  int h=1;
  if(p%3==1){
   h=3;
   Z z=1;
   for(int b=2;z==1;b++)z=pw(b,(p-1)/3,p);
   for(Z t:{z,p-1-z}){
    Z w=pw((4*d*t-3+p)%p,(p-1)/2,p);
    h+=w==0?1:w==1?2:0;
   }
   if((d*d+d+1)%p==0)h--;
  }
  assert(h<p);
  for(int j=p;j<=n;j+=p){pr[j]=false;f[j]=f[j]*h/(p-h);}
  for(Z j=Z(p)*p;j<=n;j+=Z(p)*p)f[j]=0;
 }
 Z s=0;
 int t=100;
 for(int i=1;i<=n;i++){
  if(i%2&&i%3)s+=f[i];
  if(i==t||i==500000||i==n){cout<<d<<" "<<i<<" "<<s<<endl;if(t==i)t+=t/200+1;}
 }
 }
}
