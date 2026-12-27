// Standalone verifier for an unrestricted noisy-W exclusion.
// Compile with a compiler supporting __int128, e.g. Clang or GCC, C++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using I=__int128_t;
using Word=uint32_t;
using Triple=array<int,3>;
static void require(bool yes,const char* msg){
    if(!yes){cerr<<"FAIL "<<msg<<'\n';exit(1);}
}
static string dec(I k){
    if(k<0)return "-"+dec(-k);
    if(k<10)return string(1,char('0'+k));
    return dec(k/10)+char('0'+k%10);
}
static FILE* input;
static I readN(int n,bool sign=false){
    I u=0;
    for(int i=0;i<n;++i){int c=getc(input);require(c>=0,"short input");u+=I(c)<<(8*i);}
    if(sign && (u>>(8*n-1)))u-=I(1)<<(8*n);
    return u;
}
static int edge(int i,int j){
    if(j<i)swap(i,j);
    require(i/3!=j/3,"wrong edge");
    return 9*(i/3+j/3-1)+3*(i%3)+j%3;
}
struct Lookup{
    Word a[3][512]={};
    explicit Lookup(vector<int> order){
        // Output bit j is input bit order[j].
        for(int j=0;j<(int)order.size();++j){
            int i=order[j];
            for(int t=0;t<512;t++)if((t>>(i%9))&1)a[i/9][t]|=Word(1)<<j;
        }
    }
    Word operator()(Word w)const{return a[0][w&511]|a[1][(w>>9)&511]|a[2][w>>18];}
};
int main(int argc,char**argv){
    require(argc==2,"supply one .bin certificate");
    input=fopen(argv[1],"rb");require(input!=nullptr,"open file");
    I a=readN(4),b=readN(4);
    require(a>0 && a<b && b<=10000000,"fraction");
    cout<<"Testing v = "<<dec(a)<<"/"<<dec(b)<<'\n';
    I den=24*b;
    // Center two arbitrary integer tables on their pivot under W_v.
    vector<I> T(1<<15),S(1<<17);
    I osc=0;
    for(auto *tab:{&T,&S}){
        I range=0;
        int stride=tab==&T?8:2;
        for(int i=0;i<(int)tab->size();i+=stride){
            I mean=0;
            for(int j=0;j<stride;j++){
                I entry=readN(8,true);(*tab)[i+j]=entry;
                I num=stride==8?3*(b-a)+((j==1||j==2||j==4)?8*a:0)
                              :4*(3*b+(j==0?a:-a));
                mean+=num*entry;
            }
            auto m=minmax_element(tab->begin()+i,tab->begin()+i+stride);
            range=max(range,*m.second-*m.first);
            for(int j=0;j<stride;j++)(*tab)[i+j]=den*(*tab)[i+j]-mean;
        }
        osc+=range;
    }
    cout<<"Sum of pivot oscillations "<<dec(osc)<<'\n';
    // One Gram block for each (A pattern, first column pattern) in the file.
    vector<vector<I>> blocks(512);
    bool used[512][64]={};
    int count=0,rows=0;
    while(true){
        int r=(int)readN(2),p=(int)readN(1),d=(int)readN(1);
        if(r==65535){require(p==0&&d==0,"terminator");break;}
        require(r<512&&p<64&&d>=1&&d<=64&&!used[r][p],"block");
        used[r][p]=true;
        if(blocks[r].empty())blocks[r].resize(1<<18);
        ++count;rows+=d;
        I *Q=blocks[r].data()+(p<<12);
        for(int k=0;k<d;k++){
            I f[64];for(auto& t:f)t=readN(4,true);
            for(int i=0;i<64;i++)for(int j=0;j<64;j++)Q[64*i+j]+=f[i]*f[j];
        }
        for(int j=0;j<4096;j++)Q[j]*=24*den;
    }
    require(getc(input)==EOF&&!ferror(input),"trailing data");
    fclose(input);
    cout<<"Gram blocks "<<count<<", factor rows "<<rows<<'\n';

    vector<int> tc={0,9,18},sc={0};
    for(int p=0;p<27;p++){
        int group=p/9,i=(p%9)/3,j=p%3;
        if(i>0 && j>0)tc.push_back(p);
        if(i>0 && (group!=0 || j>0))sc.push_back(p);
    }
    // Pinned column in high 6 bits, remaining columns in the lower bits.
    vector<int> col;
    for(int j:{2,1,0})for(int g:{1,2})for(int i=0;i<3;i++)col.push_back(g*9+i*3+j);
    Lookup tri(tc),one(sc),columns(col);
    vector<Triple> perm;Triple x={0,1,2};
    do{perm.push_back(x);}while(next_permutation(x.begin(),x.end()));
    vector<Lookup> group;group.reserve(1296);
    for(auto pi:perm)for(auto pa:perm)for(auto pb:perm)for(auto pc:perm){
        Triple local[]={pa,pb,pc};
        auto phi=[&](int i){return 3*pi[i/3]+local[i/3][i%3];};
        vector<int> ar(27);
        for(int i=0;i<9;i++)for(int j=i+1;j<9;j++)if(i/3!=j/3)
            ar[edge(i,j)]=edge(phi(i),phi(j));
        group.emplace_back(ar);
    }
    // For each previously unseen array, evaluate the sum over the entire group.
    // A zero or positive sum would invalidate strict separation.
    vector<uint64_t> seen(1<<21);
    I best=-(I(1)<<126),plain=best;Word arg=0;int n=0;
    for(Word w=0;w<(Word(1)<<27);w++){
        if((seen[w>>6]>>(w&63))&1)continue;
        n++;
        I val=0,gram=0;
        for(const auto& map:group){
            Word v=map(w);
            seen[v>>6]|=uint64_t(1)<<(v&63);
            val+=T[tri(v)]+S[one(v)];
            const auto& q=blocks[v&511];
            if(!q.empty())gram+=q[columns(v)];
        }
        plain=max(plain,val);val+=gram;
        if(val>best){best=val;arg=w;}
    }
    for(uint64_t w:seen)require(w==~uint64_t(0),"coverage");
    cout<<"Orbits "<<n<<", group size "<<group.size()<<'\n';
    cout<<"Maximum without Gram term "<<dec(plain)<<'\n';
    cout<<"Maximum with Gram term "<<dec(best)<<" at array "<<arg<<'\n';
    require(best<0,"no strict separation");
    cout<<"PASS: no classical binary triangle model at this visibility.\n";
}
