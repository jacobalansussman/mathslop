#define main unused_roots_main
#include "roots_20261221.cpp"
#undef main
struct Hit{int r,e,prev;};
int main(int argc,char**argv){
 assert(argc==2);
 int B=stoi(argv[1]);assert(B>=3&&B<=20000000);
 vector<int> sp(B+1),ds;
 for(int i=2;i<=B;++i)if(!sp[i])
  for(int j=i;j<=B;j+=i)if(!sp[j])sp[j]=i;
 for(int d;cin>>d;){assert(d>=3&&d<=B&&sp[d]==d);ds.push_back(d);}
 assert(!ds.empty());
 U roots=0,hits=0,squares=0,trials=0,smooth=0;
 vector<string> lines;
 #pragma omp parallel reduction(+:roots,hits,squares,trials,smooth)
 {
 vector<int> head(B+1,-1),cost(B+1),used;
 vector<Hit> H;
 #pragma omp for schedule(dynamic,1)
 for(int i=0;i<int(ds.size());i++){
  int d=ds[i];
  used.clear();H.clear();
  for(int r=2*d+1;r<=B;r+=2*d)if(sp[r]==r){
   U g=gen(r,d),y=1;
#ifdef REVERSE_ROOTS
   g=powm(g,d-1,r);
#endif
   Step s(r,g);
   for(int j=1;j<d;j++){
    y=s.next(y);
    for(int p=int(y);p<=B;p+=r)if(p>2 && sp[p]==p){
     hits++; int e=1;
     U m=U(r)*r;
     if(powm(p,d,m)==1){
       squares++;
       mpz_class mod=m;
       do{
        ++e;mod*=r;
        mpz_class z=p;
        mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),d,mod.get_mpz_t());
        if(z!=1)break;
       }while(true);
     }
     if(head[p]==-1)used.push_back(p);
     H.push_back({r,e,head[p]});head[p]=int(H.size())-1;
     cost[p]+=bits(r)*e;
    }
   }
   assert(s.next(y)==1);roots+=d-1;
  }
  for(int p:used){
   if(cost[p]+bits(d)>(bits(p)-1)*(d-1)){
    trials++;
    mpz_class z;
    mpz_ui_pow_ui(z.get_mpz_t(),p,d);
    z-=1;z/=p-1;
    ostringstream out;out<<p<<" "<<d;
    if(p%d==1){assert(z%d==0);z/=d;out<<" "<<d;}
    for(int h=head[p];h>=0;h=H[h].prev){
     int r=H[h].r;
     for(int j=0;j<H[h].e;++j){assert(z%r==0);z/=r;}
     out<<" "<<r;
    }
    if(z==1){
      smooth++;
      #pragma omp critical
      lines.push_back(out.str());
    }
   }
   head[p]=-1;cost[p]=0;
  }
 }
 }
 sort(lines.begin(),lines.end());
 for(auto& x:lines)cout<<x<<"\n";
 cerr<<"B "<<B<<" retained d "<<ds.size()<<" roots "<<roots<<" hits "<<hits<<" squares "<<squares<<" trials "<<trials<<" smooth "<<smooth<<"\n";
}
