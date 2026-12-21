// Exhaustive upper envelope for D <= 5,000,000, no shared prime above 10^7.
// Input factors lists all admissible B-smooth outputs at exponents >=2.
#include<bits/stdc++.h>
#include<gmpxx.h>
using namespace std;using Z=mpz_class;
constexpr int B=10000000;
struct Row{int p,a;vector<int> f;};
vector<Row>A;
int n[B+1],mx[B+1],odd[B+1],den[B+1],sp[B+1];
long long visited,work,ds,branches,failed,maxrows;
Z high=0,best=0;int hiD=0,bestD=1;
vector<int> peel(vector<int>S,int lo,int hi){
 for(;;){
 work+=S.size();
 for(int i:S){auto&r=A[i];mx[r.p]=n[r.p]=odd[r.p]=0;for(int q:r.f)mx[q]=0;}
 for(int i:S){auto&r=A[i];mx[r.p]=max(mx[r.p],r.a);int t=0,prev=0;
 for(int q:r.f){t=q==prev?t+1:1;prev=q;if(r.a%2)odd[q]=max(odd[q],t);else n[q]++;}}
 vector<int> R;R.reserve(S.size());
 for(int i:S){auto&r=A[i];int need=r.a-n[r.p]-(r.a%2?0:odd[r.p]);
 if(lo==hi){if(need>den[r.p]||den[r.p]>r.a)continue;}
 else if(need>0){
 long long y=1;while(need-->0&&y<=hi)y*=r.p;
 if(y>hi||hi/y==(lo-1)/y)continue;
 }
 long long rem=r.a%2?2:1;int t=0,prev=0;
 for(int q:r.f){t=q==prev?t+1:1;prev=q;if(t>mx[q]-den[q])rem*=q;if(rem>=2*hi)break;}
 if(rem<2*hi)R.push_back(i);
 }
 if(R.size()==S.size())return S;
 S.swap(R);
 }
}
Z pw(int x,int y){Z z;mpz_ui_pow_ui(z.get_mpz_t(),x,y);return z;}
Z champion=0,witness=0;int cd=1;
long long leaves=0,improved=0;
void score(vector<int> &R,int d,int o){
 map<int,vector<int>>opts;
 for(int i:R)opts[A[i].p].push_back(i);
 vector<vector<int>>groups;
 vector<Z> suffix={1};
 for(auto &[p,L]:opts){
  if(!den[p]&&(o<0||A[o].p!=p))L.push_back(-1);
  groups.push_back(L);suffix.push_back(suffix.back()*pw(p,mx[p]-1));
 }
 auto go=[&](auto&&self,int j,Z x,Z f,Z H)->void{
  if(H*suffix[j]*pw(cd,3)<=champion*pw(d,3))return;
  if(j==0){
   leaves++;if(f>=2*x||x!=d*gcd(x,f))return;
   assert(f%4!=0);
   champion=H;witness=x;cd=d;improved++;cout<<"record "<<x<<" H "<<H<<" D "<<d<<endl;return;
  }
  for(int i:groups[j-1])if(i==-1)self(self,j-1,x,f,H);
  else{auto&r=A[i];Z b=pw(r.p,r.a);
   self(self,j-1,x*b,f*((b*r.p-1)/(r.p-1)),H*(b/r.p));}
 };
 go(go,groups.size(),1,1,1);
}
void solve(const vector<int>&all,int lo,int hi){
 if(lo<hi){
  auto S=peel(all,lo,hi);
  int mid=lo+2*((hi-lo)/4);
  solve(S,lo,mid);solve(S,mid+2,hi);return;
 }
 visited++;int d=lo;
 vector<int>P;for(int f=d;f>1;f/=sp[f])if(!den[sp[f]]++)P.push_back(sp[f]);
 auto contains=[&](const vector<int>&v){
  for(int p:P)if(!any_of(v.begin(),v.end(),[&](int i){return A[i].p==p;}))return false;
  return true;
 };
 if(contains(all)){
 auto S=peel(all,d,d);
 if(contains(S)){
 ds++;vector<int>N,opts{-1};for(int i:S)if(A[i].a%2)opts.push_back(i);else N.push_back(i);
 for(int o:opts){
 auto M=N;if(o>=0){M.erase(remove_if(M.begin(),M.end(),[&](int i){return A[i].p==A[o].p;}),M.end());M.push_back(o);}
 auto R=peel(M,d,d);
 if(o>=0&&find(R.begin(),R.end(),o)==R.end())continue;
 if(!contains(R))continue;
 branches++;maxrows=max(maxrows,(long long)R.size());Z val=1;set<int> seen;
 for(int i:R){int p=A[i].p;if(seen.insert(p).second)val*=pw(p,mx[p]-1);}
 if(val*pw(cd,3)>champion*pw(d,3))score(R,d,o);
 if(high<val)high=val,hiD=d;
 if(val*pw(bestD,3)>best*pw(d,3))best=val,bestD=d;
 if(val>pw(10,16)*pw(d,3)){failed++;if(failed<6)cerr<<"unresolved "<<d<<" "<<o<<" "<<val<<endl;}
 }
 }}
 for(int p:P)den[p]=0;
}
int main(int argc,char**argv){
 int T=argc>1?stoi(argv[1]):5000000;assert(T>=3&&T<=5000000);
 for(int p=2;p<=B;p++)if(!sp[p]){
 for(int j=p;j<=B;j+=p)if(!sp[j])sp[j]=p;
 if(p%4==1){Row r{p,1,{}};for(int x=(p+1)/2;x>1;x/=sp[x])r.f.push_back(sp[x]);A.push_back(r);}
 }
 string s;
 while(getline(cin,s)){istringstream input(s);int p,a,x;assert(input>>p>>a);Row t{p,a,{}};while(input>>x)if(x!=2)t.f.push_back(x);assert(is_sorted(t.f.begin(),t.f.end()));A.push_back(t);}
 assert(A.size()==595248);
 vector<int>all(A.size());iota(all.begin(),all.end(),0);
 solve(all,3,T-(T%2==0));
 cout<<"T "<<T<<" visited "<<visited<<" row visits "<<work<<" surviving denominators "<<ds<<" branches "<<branches<<" max rows "<<maxrows<<" high "<<high<<" at "<<hiD<<" max ratio "<<best<<"/"<<bestD<<"^3 unresolved "<<failed<<endl;
 cout<<"leaves "<<leaves<<" improvements "<<improved<<" maximum "<<champion<<"/"<<cd<<"^3 at "<<witness<<endl;
 assert(visited==(T-1)/2&&failed==0);
}
