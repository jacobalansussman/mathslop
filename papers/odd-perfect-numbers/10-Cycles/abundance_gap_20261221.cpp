#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;using Z=mpz_class;using Q=mpq_class;
constexpr int B=10000000;
using V=vector<int>;using T=array<int,3>;
struct Row{int a;V f;};
vector<int> sp(B+1),pr,id(B+1);
vector<vector<Row>> rows;
map<T,V> gen;
vector<T> cores;
long long samples=0,leaves=0,calls=0,finals=0,hits=0;
Q threshold;
Q rat(long n,long d){Q z(n,d);z.canonicalize();return z;}
Z pw(int p,int a){Z z;mpz_ui_pow_ui(z.get_mpz_t(),p,a);return z;}
Q I(int p,int a){Z x=pw(p,a);Q z((x*p-1)/(p-1),x);z.canonicalize();return z;}
Q sup(int p){return rat(p,p-1);}
V fac(int x){V v;while(x>1){int p=sp[x];v.push_back(p);while(x%p==0)x/=p;}return v;}
bool has(const V&v,int p){return find(v.begin(),v.end(),p)!=v.end();}
V terms,inside,chosen;vector<pair<int,int>> picked;
bool fits(const V&F){for(int p:F)if(!has(terms,p)&&!has(chosen,p))return false;return true;}
int lim;bool relax,auxiliary;long long tied=0,screened=0;
Q target;
void finish(Q lower,Q upper){
 finals++;if(upper<threshold||lower>=2)return;
 if(auxiliary){hits++;return;}
 if(upper<target){screened++;return;}
 if(upper==target&&any_of(picked.begin(),picked.end(),[](auto x){return x.second<0;})){tied++;return;}
 Z z=1;
 for(auto [p,a]:picked){
  if(a>0)z*=(pw(p,a+1)-1)/(p-1);
  else if((-a)%2)z*=p+1;
 }
 for(auto [p,a]:picked){
  if(a<0){while(z%p==0)z/=p;continue;}
  for(int k=0;k<a&&z%p==0;k++)z/=p;
  if(z%p==0)return;
 }
 if(z%2==0)z/=2;
 if(z%2==0)return;
 if(z>1&&z<=B)return;
 for(int p:pr){if(p>10000)break;if(z%p==0)return;}
 if(hits++<5){
  cout<<setprecision(14)<<lower.get_d()<<" "<<upper.get_d()<<" | ";
  for(auto [p,a]:picked)cout<<p<<"^"<<a<<" ";cout<<"\n";
 }
}
void expo(int j,int q,Q low,Q high){
 if(low>=2||high<threshold)return;
 if(j==(int)terms.size()){finish(low,high);return;}
 int p=terms[j];bool special=p==q;
 Q L=low/I(p,special?1:2),H=high/sup(p);
 if(!relax&&special&&terms.size()==lim){
  for(auto &r:rows[id[p]])if(r.a%2&&fits(r.f)){
   auto t=I(p,r.a);picked.emplace_back(p,r.a);expo(j+1,q,L*t,H*t);picked.pop_back();
  }return;
 }
 for(int a=special?1:2;;a+=special?4:2){
  auto t=I(p,a);if(L*t>=2)break;
  bool tail=pw(p,a)>pw(10,15);
  picked.emplace_back(p,tail?-a:a);expo(j+1,q,L*t,tail?high:Q(H*t));picked.pop_back();
  if(tail)break;
 }
}
void check(const Q &base){
 leaves++;
 if(terms.empty())return;
 for(int i=(!relax&&terms.size()==lim)?0:-1;i<(int)terms.size();i++){
  int q=i<0?0:terms[i];
  if(q&&q%4!=1)continue;
  Q lo=base,hi=base;for(int p:terms){lo*=I(p,p==q?1:2);hi*=sup(p);}
  expo(0,q,lo,hi);
 }
}
void free_terms(int start,int budget,const Q& base,const Q& low,const Q& high){
 if(low>=2)return;
 if(high>=threshold)check(base);
 if(!budget)return;
 for(int j=start;j<(int)pr.size();j++){
  int p=pr[j];if(lim==3&&p>25000)break;if(has(terms,p)||has(chosen,p))continue;
  Q H=high*sup(p),cap=H;
  for(int i=1;i<budget;i++)cap*=sup(p);
  if(cap<threshold)break;
  if(low*rat(p+1,p)>=2)continue;
  terms.push_back(p);
  free_terms(j+1,budget-1,base,low*rat(p+1,p),H);
  terms.pop_back();
 }
}
void ordinary(int k,Q base,Q low,Q high,V need){
 calls++;
 if(low>=2||high<threshold)return;
 if(k==(int)inside.size()){
  int s=terms.size();
  for(int p:need)if(!has(terms,p)&&!has(chosen,p))terms.push_back(p);
  if(terms.size()<=lim){
   Q L=base,H=base;for(int p:terms){L*=rat(p+1,p);H*=sup(p);}
   free_terms(0,lim-terms.size(),base,L,H);
  }
  terms.resize(s);return;
 }
 int p=inside[k];high/=sup(p);
 if(!has(need,p)||terms.size()<lim)ordinary(k+1,base,low,high,need);
 for(auto &r:rows[id[p]])if(!(r.a%2)){
  V more=need;
  for(int q:r.f)if(!has(more,q)&&!has(terms,q))more.push_back(q);
  int outside=0;for(int q:more)if(!has(inside,q)||(!has(chosen,q)&&q<p))outside++;
  if(outside+terms.size()>lim)continue;
  Q u=I(p,r.a);
  chosen.push_back(p);picked.emplace_back(p,r.a);
  ordinary(k+1,base*u,low*u,high*u,move(more));
  chosen.pop_back();picked.pop_back();
 }
}
void core(T c){
 terms.clear();inside.clear();
 for(int x:c)if(x)terms.push_back(x);
 int h=terms.size();if(h>lim)return;
 for(int m=1;m<(1<<h);m++){
  T y{};int j=2;for(int i=h-1;i>=0;i--)if(m>>i&1)y[j--]=terms[i];
  auto it=gen.find(y);
  if(it!=gen.end())for(int x:it->second)if(!has(terms,x)&&!has(inside,x))inside.push_back(x);
 }
 if(!relax&&h==lim){
  bool ok=false;
  for(int p:terms)if(p%4==1){
    bool yes=true;for(int r:fac((p+1)/2))if(!has(inside,r)&&!has(terms,r))yes=false;
    if(yes){ok=true;break;}
  }
  if(!ok)return;
 }
 sort(inside.begin(),inside.end());
 Q H=1,L=1;for(int x:terms){H*=sup(x);L*=rat(x+1,x);}
 for(int x:inside)H*=sup(x);
 for(int j=h;j<lim;j++)H*=rat(3,2);
 if(H<threshold||L>=2)return;
 samples++;ordinary(0,Q(1),L,H,{});
}
int main(int argc,char**argv){

 for(int p=2;p<=B;p++)if(!sp[p]){
  for(int i=p;i<=B;i+=p)if(!sp[i])sp[i]=p;
  if(p>2){id[p]=pr.size();pr.push_back(p);rows.emplace_back();
   if(p%4==1)rows.back().push_back({1,fac((p+1)/2)});}
 }
 string s;ifstream f("factors");int count=0;
 while(getline(f,s)){istringstream in(s);int p,a,r;assert(in>>p>>a);Row x{a,{}};
  while(in>>r)if(r!=2&&!has(x.f,r))x.f.push_back(r);
  rows[id[p]].push_back(move(x));count++;}
 assert(count==263068);
 ifstream g("triples");T c;int p;
 while(g>>c[0]>>c[1]>>c[2]>>p)gen[c].push_back(p);
 assert(gen.size()==391947);
 V single;map<int,V> neigh;
 cores.push_back({});
 for(auto &[w,v]:gen){
  cores.push_back(w);
  auto [x,y,z]=w;if(x)continue;
  if(y)neigh[y].push_back(z),neigh[z].push_back(y);else single.push_back(z);
 }
 auto add=[](T t){sort(t.begin(),t.end());cores.push_back(t);};
 for(int i:single)for(int j:single)if(i<j){
  add({0,i,j});for(int k:single)if(j<k)add({i,j,k});
 }
 for(auto &[i,Y]:neigh)for(int j:Y){
  for(int k:Y)if(j<k)add({i,j,k});
  if(i<j)for(int k:single)if(i!=k&&j!=k)add({i,j,k});
 }
 sort(cores.begin(),cores.end());cores.erase(unique(cores.begin(),cores.end()),cores.end());
 cerr<<"cores "<<cores.size()<<endl;
 assert(cores.size()==1740431);
 auto run=[&](string label,int bound,bool unrestricted,Q limit,bool aux=false){
  lim=bound;relax=unrestricted;auxiliary=aux;threshold=target=limit;
  samples=leaves=calls=finals=hits=tied=screened=0;
  for(auto t:cores)core(t);
  cout<<label<<" "<<target<<" samples "<<samples<<" calls "<<calls<<" leaves "<<leaves<<" finals "<<finals<<" open endpoints "<<tied<<" unresolved "<<hits<<endl;
  assert(!hits);
 };
 run("aux",2,true,rat(3999,2000),true);
 run("T1",1,true,rat(1331,810));
 run("E1",2,false,rat(10374841,5259870));
 run("T2",2,true,rat(1419412514881L,714065625000L));
 run("E2",3,false,rat(2562362835925369L,1281253225330260L));
 run("T3",3,true,rat(606523,303264));
}
