#include <bits/stdc++.h>
using namespace std;
constexpr int B=10000000;
using Pair=pair<int,int>;
using List=vector<Pair>;
List minimal(List L){
 sort(L.begin(),L.end());
 L.erase(unique(L.begin(),L.end()),L.end());
 if(L.size()&&L[0].second==0)return {{0,0}};
 List out;for(auto [a,b]:L)if(!a||(!binary_search(L.begin(),L.end(),Pair{0,a})&&!binary_search(L.begin(),L.end(),Pair{0,b})))out.emplace_back(a,b);
 return out;
}
List meet(const List& X,const List& Y){
 List W;
 for(auto [a,b]:X)for(auto [c,d]:Y){
  int i=a,j=b;
  auto add=[&](int t){if(!t||t==i||t==j)return true;if(i)return false;i=j;j=t;if(i>j)swap(i,j);return true;};
  if(add(c)&&add(d))W.emplace_back(i,j);
 }
 return minimal(move(W));
}
int main(){
 vector<int> sp(B+1),pr,id(B+1,-1);
 for(int p=2;p<=B;p++)if(!sp[p]){
  for(int j=p;j<=B;j+=p)if(!sp[j])sp[j]=p;
  if(p>2){id[p]=pr.size();pr.push_back(p);}
 }
 vector<vector<vector<int>>> rows(pr.size());
 string s;int ct=0;
 while(getline(cin,s)){
  istringstream x(s);int p,a,r;assert(x>>p>>a);
  if(a%2)continue;
  vector<int> H;
  while(x>>r){assert(id[r]>=0);H.push_back(id[r]);}
  sort(H.begin(),H.end());H.erase(unique(H.begin(),H.end()),H.end());assert(H.size());
  rows[id[p]].push_back(H);ct++;
 }
 vector<List> F(pr.size(),List{{0,0}}),G(F);
 for(int j=1;;j++){
  size_t total=0,mx=0,changes=0;
  for(int i=0;i<(int)F.size();i++){
   List T{{0,pr[i]}};
   for(auto &R:rows[i]){
    List X{{0,0}};
    for(int r:R){X=meet(X,F[r]);if(X.empty())break;}
    T.insert(T.end(),X.begin(),X.end());
   }
   G[i]=minimal(move(T));total+=G[i].size();mx=max(mx,G[i].size());changes+=G[i]!=F[i];
  }
  cerr<<j<<" total "<<total<<" max "<<mx<<" changed "<<changes<<endl;
  F.swap(G);if(!changes)break;
 }
 cerr<<"even rows "<<ct<<endl;
 for(int i=0;i<(int)F.size();i++)for(auto [a,b]:F[i]){
  assert(b);
  if(a||b!=pr[i])cout<<a<<" "<<b<<" "<<pr[i]<<"\n";
 }
}
