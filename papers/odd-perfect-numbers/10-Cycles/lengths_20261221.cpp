#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using Z=mpz_class;
const int B=10000000;
Z sig(int p,int k){Z x;mpz_ui_pow_ui(x.get_mpz_t(),p,k);return (x-1)/(p-1);}
Z prod(vector<Z>& f,int i,int j){if(i+1==j)return f[i];int m=(i+j)/2;return prod(f,i,m)*prod(f,m,j);}
struct Pair{int p,k;};
struct List{
 vector<Pair> v;
 vector<vector<Z>> tree;
 vector<Pair> run(Z &M){
  if(!v.size())return v;
  tree.emplace_back();for(auto [p,k]:v)tree[0].push_back(sig(p,k));
  while(tree.back().size()>1){
   vector<Z> n;
   auto& l=tree.back();
   for(int i=0;i<l.size();i+=2)n.push_back(i+1==l.size()?l[i]:Z(l[i]*l[i+1]));
   tree.push_back(move(n));
  }
  vector<Z> t{M};
  for(int i=tree.size()-1;i>=0;i--){
   vector<Z> u;for(int j=0;j<tree[i].size();j++)u.push_back(t[j/2]%tree[i][j]);t=move(u);
  }
  vector<Pair> out;
  for(int i=0;i<v.size();i++){
   Z x=tree[0][i],g;
   while(x>1){mpz_gcd(g.get_mpz_t(),x.get_mpz_t(),t[i].get_mpz_t());if(g==1)break;x/=g;}
   if(x==1)out.push_back(v[i]);
  }
  return out;
 }
};
int main(){
 vector<bool> ok(B+1,true);vector<Z> P;
 for(int i=2;i<=B;i++)if(ok[i]){
  P.emplace_back(i);
  for(int j=2*i;j<=B;j+=i)ok[j]=false;
 }
 Z M=prod(P,0,P.size());
 map<int,vector<int>> D;
 string s;
 while(getline(cin,s)){istringstream iss(s);int p,d;iss>>p>>d;D[p].push_back(d);}
 vector<Pair> curr;
 for(auto& [p,ds]:D){
  if(p%4==1)ds.push_back(2);sort(ds.begin(),ds.end());
  for(int d:ds)if(d!=2)curr.push_back({p,d});
  if(ds[0]==2)curr.push_back({p,2});
 }
 map<int,int> hist;int mx=0;
 while(!curr.empty()){
  List L;
  for(auto [p,k]:curr){
   if(k!=2){cout<<p<<" "<<k<<"\n";hist[k]++;mx=max(mx,k);}
   for(int d:D[p]){
    if(d==2)continue;
    if(any_of(D[p].begin(),D[p].end(),[&](int u){return u>d&&k%u==0;}))continue;
    assert(k*d<100000);L.v.push_back({p,k*d});
   }
  }
  cerr<<curr.size()<<" candidates "<<L.v.size()<<"\n";
  curr=L.run(M);
 }
 for(auto [k,n]:hist)cerr<<k<<":"<<n<<" ";cerr<<"\n";
}
