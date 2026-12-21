#include <cassert>
#include <iostream>
#include <vector>
#include <utility>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using L=long long;
constexpr L U=1000000000000000LL;
L pw(L a,int n,int p){
 L b=1;
 for(;n;n>>=1,a=a*a%p)if(n&1)b=b*a%p;
 return b;
}
int main(){
 for(int M:{2000000,10000000}){
 cout<<"M "<<M<<endl;
 vector<bool> prime(M+1,true);
 for(L i=2;i*i<=M;i++)if(prime[i])for(L j=i*i;j<=M;j+=i)prime[j]=false;
 vector<int> primes;
 vector<pair<int,int>> roots;
 for(int l=5;l<=M;l+=2)if(prime[l]){
  primes.push_back(l);
  if(l%3==1){
   L a=1;
   for(int b=2;a==1;b++)a=pw(b,(l-1)/3,l);
   assert(a>1 && a<l-1 && (a*a+a+1)%l==0);
   for(L b:{a,l-1-a})roots.push_back({l,int(b)});
  }
 }
 vector<char> nxt(M+1);
 for(auto [l,a]:roots)for(int p=a;p<=M;p+=l)nxt[p]=1;
 vector<vector<int>> back(M+1);
 for(auto [l,a]:roots)for(int p=a;p<=M;p+=l)if(p>3&&prime[p])back[l].push_back(p);
 #pragma omp parallel for schedule(dynamic)
 for(size_t j=0;j<primes.size();j++)if(!nxt[primes[j]]){
  int p=primes[j];
  L k=(L(p)*p+p+1)/(p%3==1?3:1);
  assert(k>M&&k<=L(M)*M);
  
  for(auto [l,a]:roots)if(k%l==a){
   #pragma omp critical
   back[l].push_back(p);break;}
 }

 vector<bool> dead(M+1);
 // The proof excludes 7 and 97 for special prime 5.
 vector<int> Q={7,97};dead[7]=dead[97]=1;
 for(size_t i=0;i<Q.size();i++){
  for(int p:back[Q[i]])if(!dead[p]){
   dead[p]=true;
   Q.push_back(p);
  }
 }
 L v=0,n=0,first=0;
 for(int p:primes)if(!dead[p]){
  v+=(U+p-2)/(p-1);n++;if(!first)first=p;
 }
 cout<<M<<" "<<n<<" "<<first<<" "<<v<<endl;
 const L cut[]={20000000,50000000,100000000,200000000,500000000,1000000000,2000000000,4000000000,6000000000,10000000000,20000000000};
 const L Y=M==2000000?cut[6]:cut[10];
 const int W=3000000;
 vector<pair<int,int>> tests;
 for(int p:primes)if(L(p)*p<=Y)tests.push_back({p,0});
 for(auto [l,a]:roots)if(dead[l])tests.push_back({l,a});
 L cnt[11]={},mass[11]={};
 #pragma omp parallel for reduction(+:cnt[:11],mass[:11]) schedule(dynamic)
 for(L block=0;block<2*(Y/(6*W)+1);block++){
  L a=block/2*(6*W)+1+4*(block%2);
  vector<char> ok(W,1);
  for(auto [l,r]:tests){
   L j=(r-a)%l;
   if(j<0)j+=l;
   while(j%6)j+=l;
   for(int i=j/6;i<W;i+=l)ok[i]=0;
  }
  for(int i=0;i<W;i++)if(ok[i]){
   L p=a+6*i;
   if(p>M&&p<=Y){
    int h=0;
    while(p>cut[h])h++;
    cnt[h]++;mass[h]+=(U+p-2)/(p-1);
   }
  }
 }
 for(int i=0;i<=10&&cut[i]<=Y;i++){
  n+=cnt[i];v+=mass[i];
  cout<<cut[i]<<" "<<n<<" "<<v<<endl;
 }
}
}
