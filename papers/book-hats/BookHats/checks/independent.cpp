// Independent projection recurrence and majority certificate, including equality. C++17, no external libraries.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <map>
#include <tuple>
#include <set>
using namespace std;
using Vec = vector<int>;
const int INF = 100000000;
void require(bool ok) { if (!ok) throw runtime_error("certificate failed"); }
int M(int d) {
    int s=1;
    for(int i=1;i<=d;i++){
        int a=1;
        for(int j=0;j<i;j++) a*=i;
        s+=a;
    }
    return s;
}
// If a layer of size s costs at least F[s], a d-dimensional set costs
// at least the maximum layer size plus the sum of the layer costs.
Vec next_cost(const Vec& F) {
    int N=int(F.size())-1;
    Vec U(N+1,INF), out(N+1,INF);
    U[0]=out[0]=0;
    for(int b=1;b<=N;b++){
        // Unbounded knapsack, adding size b. U[t] is the minimum cost
        // of parts <= b summing to t, without a bound on the part count.
        for(int t=b;t<=N;t++){
            U[t]=min(U[t],U[t-b]+F[b]);
            out[t]=min(out[t],b+U[t]);
        }
    }
    return out;
}
// D[j][t] is the minimum sum of costs for j parts between lo and cap
// inclusive, with total size t. The caps only increase.
struct Table {
    int N,L,lo,cap;
    vector<Vec> D;
    Table(int n,int l,int a):N(n),L(l),lo(a),cap(a-1),D(l+1,Vec(n+1,INF)){
        D[0][0]=0;
    }
    void raise(int b,const Vec& F){
        while(cap<b) {
            ++cap;
            for(int j=1;j<=L;j++){
                int end=min(N,j*cap);
                for(int t=cap+(j-1)*lo;t<=end;t++)
                    D[j][t]=min(D[j][t],D[j-1][t-cap]+F[cap]);
            }
        }
    }
};

void certificate(int k,const Vec& F) {
    int lo=M(k-1), m0=M(k), N=m0+k*k-2*k, L=N/lo;
    // Choose p as the actual deletion projection size. We allow layers
    // up to p even if no layer has exactly that size.
    Table all(N,L,lo);
    map<int, vector<pair<int,int>>> tests; // number of layers -> (p,m)
    vector<int> total(N+1),checked(N+1);
    for(int p=lo;p<N;p++){
        all.raise(p,F);
        for(int l=1;l<=L;l++) for(int m=m0;m<=N;m++)
            if (p+all.D[l][m]<m) {
                tests[l].emplace_back(p,m);
                ++total[m];
            }
    }
    for(const auto& item:tests) {
        int l=item.first;
        Table large(N,l,lo),small(N,l,lo);
        for(auto [p,m]:item.second) {
            int need=k*k-max(0,m-m0-1), h=(need+k-1)/k;
            require(l>=h);
            int b=(l-1)*p/l;
            large.raise(p,F);
            small.raise(b,F);
            int cost=INF;
            for(int t=0;t<=m;t++){
                cost=min(cost,large.D[h-1][t]+small.D[l-h+1][m-t]);
            }
            // Fewer than h large layers would force at least m views.
            require(p+cost>=m);
            ++checked[m];
        }
    }
    cout<<"k="<<k<<"  M="<<m0<<"  C="<<m0+k*k<<"  lower bound checks (m,h,cases)"<<endl;
    for(int m=m0;m<=N;m++){
        // A projection profile from the explicit extremizer exists at m0.
        require(checked[m]==total[m] && (m>m0 || total[m]>0));
        cout<<m<<" "<<(k*k-max(0,m-m0-1)+k-1)/k<<" "<<total[m]<<"\n";
    }
}
int main(int argc,char** argv){
    int K=argc==1 ? 6 : stoi(argv[1]);
    require(3<=K && K<=6);
    int N=M(K)+K*K-2*K;
    Vec F(N+1,1),previous;
    F[0]=0;
    for(int d=1;d<=K;d++){
        if(d!=1) {
            previous=F;
            F=next_cost(previous);
            int first=M(d-1), last=M(d)/(d+1);
            require(first <= last);
            for(int t=first;t<=last;t++)
                require((previous[t]+F[M(d)-t]<M(d)) == (t==first));
            cout<<"ordinary first layer "<<first<<" forced"<<endl;
        }
        for(int t=1;t<M(d);t++) require(F[t]>=t);
        require(F[M(d)]==M(d)-1);
        cout<<"dimension "<<d<<" first possible deficit at "<<M(d)<<endl;
        if(d>=2 && d<K) certificate(d+1,F);
    }
    cout<<"PASS"<<endl;
}
