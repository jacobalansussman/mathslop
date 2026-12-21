// Exact search for divisor residues of reduced harmonic means on odd squares.
// g++ -std=c++17 -O3 -fopenmp verify_square_residues.cpp -o residues
// OMP_NUM_THREADS=4 ./residues 1000000000
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
static string dec(W x){if(x<10)return string(1,'0'+x);return dec(x/10)+char('0'+x%10);}
static void check(bool ok){ if(!ok)throw runtime_error("check failed"); }
int main(int argc,char **argv){
    U limit=argc>1?stoull(argv[1]):1000000;
    check(limit>=3 && limit<=1000000000);
    vector<U> primes;
    for(U p=3;p*p<=limit;p+=2){
        bool ok=true;
        for(U q:primes){if(q*q>p)break;if(p%q==0){ok=false;break;}}
        if(ok)primes.push_back(p);
    }
    U count=0, small=0, tested=0, trials=0,hits=0,proper=0,bone=0;
    vector<pair<U,string>> output;
    constexpr U BLOCK=65536;
    const U size=(limit-1)/2;
    #pragma omp parallel for schedule(dynamic) reduction(+:count,small,tested,trials,hits,proper,bone)
    for(U base=0;base<size;base+=BLOCK){
        U len=min(BLOCK,size-base);
        U first=2*base+3,last=first+2*(len-1);
        vector<U> rest(len),sigma(len,1),tau(len,1);
        for(U i=0;i<len;i++)rest[i]=first+2*i;
        for(U p:primes){
            if(p*p>last)break;
            U start=(first+p-1)/p*p;
            if(!(start&1))start+=p;
            for(U i=(start-first)/2;i<len;i+=p){
                U v=1,e=0;
                do{
                    v=(v*p+1)*p+1;
                    e+=2;rest[i]/=p;
                }while(rest[i]%p==0);
                sigma[i]*=v;tau[i]*=e+1;
            }
        }
        for(U i=0;i<len;i++){
            U r=first+2*i,m=r*r,s=sigma[i],t=tau[i],p=rest[i];
            if(p>1){s*=p*p+p+1;t*=3;}
            check(s>m && s<11*m && t<2*r && (s&t&1));
            W raw=W(m)*t;
            U g=gcd(U(raw%s),s),B=s/g;
            W A=raw/g;
            W c=2*A%B;
            if(!(c&1))c+=B;
            count++;small+=(B<t);bone+=(B==1);
            if(c*s>=2*raw)continue;
            tested++;
            for(;c*s<2*raw;c+=2*W(B)){
                trials++;
                bool hit=(A%c==0 && A/c>1);
                string row=to_string(r)+" "+to_string(s)+" "+to_string(t)+" "+dec(A)+" "+to_string(B)+" "+dec(c);
                if(hit){
                    W x=2*(A/c)-1;
                    W k=c*(x/B);
                    check(x%B==0 && (x&3)==1 && k*B==2*A-c);
                    hits++;
                    // For hits coprime to m, the required condition
                    // x = p^(v_p(m)+1) reduces to a primality test.
                    // Stop if a hit exceeds this specialized check.
                    if(gcd(U(x%m),m)==1 && x<1000000000000ULL){
                        bool prime=true;
                        for(U j=3;j*j<=x;j+=2)if(x%j==0){prime=false;break;}
                        proper+=prime;
                    }else throw runtime_error("hit needs additional prime-power test");
                    row+=" HIT "+dec(x)+" "+dec(k);
                }
                #pragma omp critical
                output.emplace_back(r,row);
            }
        }
    }
    sort(output.begin(),output.end());
    cout<<"r sigma tau A B c [HIT x k]\n";
    for(auto &entry:output)cout<<entry.second<<'\n';
    cout<<"through "<<limit<<" squares "<<count<<" B<tau "<<small<<" B=1 "<<bone<<" tested "<<tested<<" trials "<<trials<<" hits "<<hits<<" aligned "<<proper<<'\n';
    check(count==size);
}
