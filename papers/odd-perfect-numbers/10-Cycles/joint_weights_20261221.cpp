// Input: all smooth rows with a>1 as p a [prime factors including multiplicities].
// Generate a rational witness and verify every row by integer arithmetic.
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using Z=mpz_class;
constexpr int B=10000000;
struct Row {int p,a; vector<int> f; double li; Z z=1; double logz=0;};
struct Case {int cut,c,h,odd;};
int loss(int p, Case t){return (2-t.cut)*(p==13?7:p==31?6:p==863?1:0);}
Z power(const Z& z,int a){Z w;mpz_pow_ui(w.get_mpz_t(),z.get_mpz_t(),a);return w;}
int main(int argc,char**argv){
 vector<int> sp(B+1);vector<double> L(B+1),w(B+1);
 vector<Row> A;
 for(int i=2;i<=B;i++)if(!sp[i]){
  L[i]=log(i);
  for(int j=i;j<=B;j+=i)if(!sp[j])sp[j]=i;
  if(i%4==1){
   Row v{i,1,{},log1p(1./i)};
   for(int z=(i+1)/2;z>1;z/=sp[z])v.f.push_back(sp[z]);
   A.push_back(v);
  }
 }
 cout<<"special exponent-one rows "<<A.size()<<endl;
 int count=0;
 string s;
 while(getline(cin,s)){
  istringstream in(s); int p,a,q;
  if(!(in>>p>>a))abort();
  assert(p>2&&p<=B&&sp[p]==p&&a>=2&&a<=48&&(!(a%2)||(p%4==1&&a%4==1)));
  Row v{p,a,{},log1p((1.-pow(1./p,a))/(p-1))};
  while(in>>q){
   assert(q>=2&&q<=B&&sp[q]==q);
   if(q!=2)v.f.push_back(q);
  }
  A.push_back(v);count++;
 }
 assert(count==263068);
 ifstream E("exceptions");int ne=0;int ce=0,co=0;
 while(getline(E,s)){
  istringstream in(s);int p,a,r;Z z;
  assert(in>>p>>a>>z);assert(p>2&&p<=B&&sp[p]==p&&a>=2&&a<=809&&(!(a%2)||(p%4==1&&a%4==1)));
  Row v{p,a,{},log1p((1.-pow(1./p,a))/(p-1)),z,log(z.get_d())};
  while(in>>r){assert(r>=2&&r<=B&&sp[r]==r);if(r!=2)v.f.push_back(r);}
  A.push_back(v);ne++;
  Z X=power(p,a);assert(z>B&&z*z<X&&power(z,a%2?9:8)>=X);
  if(a%2)co+=(power(z,8)<X);else ce+=(power(z,7)<X);
 }
 assert(ne==291561);
 cout<<"exceptional "<<ne<<" even above 7 "<<ce<<" odd above 8 "<<co<<endl;
 const Z S=power(10,14);
 vector<Z> W(B+1);
 for(Case t:vector<Case>{{1,7,180,30},{0,10,360,60}}){
  if(argc>1&&stoi(argv[1])!=t.cut)continue;
  fill(w.begin(),w.end(),0.);
  int it=0;
  for(;it<2000;it++){
   double change=0;
   for(auto &x:A){
    int p=x.p,a=x.a;
    if(p<=t.cut)continue;
    double y=(a-t.cut)*L[p]-(t.c+2)*x.logz-t.h*x.li-log(10.)*(loss(p,t)+(a%2)*t.odd);
    for(int r:x.f)y+=w[r];
    y=y/a+1e-7;
    if(y>w[p]){change=max(change,y-w[p]);w[p]=y;}
   }
   if(change<1e-10)break;
  }
  assert(it<2000);
  double largest=0;int where=0;
  for(int p=3;p<=B;p+=2)if(sp[p]==p){
   assert(isfinite(w[p])&&w[p]>=0&&w[p]<500);
   W[p]=w[p]==0?S:Z(exp(w[p])*1e14);
   if(w[p]/L[p]>largest)largest=w[p]/L[p],where=p;
   if(W[p]<S || W[p]>S*power(p,t.c)){cerr<<"failed cap "<<p<<" "<<w[p]/L[p]<<endl;return 1;}
  }
  int checked=0;
  for(auto &x:A){
   int p=x.p,a=x.a;
   if(p<=t.cut)continue;
   Z X=power(p,a), sig=(X*p-1)/(p-1);
   Z prod=x.z*((a%2)?2:1);
   Z left=power(p,a-t.cut)*power(S,a)*power(X,t.h);
   for(int r:x.f){prod*=r;left*=W[r];}
   assert(prod==sig);
   Z right=power(W[p],a)*power(S,x.f.size())*power(sig,t.h)*power(x.z,t.c+2)
     *power(10,loss(p,t)+(a%2)*t.odd);
   assert(left<=right);
   checked++;
  }
  cout<<"subtract "<<t.cut<<" c "<<t.c<<" h "<<t.h<<" odd "<<t.odd<<" checked "<<checked
      <<" passes "<<it+1<<" diagnostic max log ratio "<<largest<<" at "<<where<<endl;
 }
}
