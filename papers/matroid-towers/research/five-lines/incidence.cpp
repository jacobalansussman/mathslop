// Check all triples of a five-line instance with noncommuting 2x2 entries.
// Compile as C++17 with assertions enabled. No libraries beyond the standard one.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
using Z=int64_t;
constexpr Z p=2147483647;  // Mersenne prime
struct Mat { Z a,b,c,d; };
Mat O{0,0,0,0},I{1,0,0,1};
Mat operator+(Mat x,Mat y){
 return {(x.a+y.a)%p,(x.b+y.b)%p,(x.c+y.c)%p,(x.d+y.d)%p};
}
Mat operator-(Mat x,Mat y){
 return {(x.a-y.a+p)%p,(x.b-y.b+p)%p,(x.c-y.c+p)%p,(x.d-y.d+p)%p};
}
Mat operator*(Mat x,Mat y){
 return {(x.a*y.a+x.b*y.c)%p,(x.a*y.b+x.b*y.d)%p,
         (x.c*y.a+x.d*y.c)%p,(x.c*y.b+x.d*y.d)%p};
}
bool operator==(Mat x,Mat y){
 return x.a==y.a&&x.b==y.b&&x.c==y.c&&x.d==y.d;
}
mt19937 gen(37137);
Z draw(){ return gen()%p; }
Mat randomMat(){ return {draw(),draw(),draw(),draw()}; }
using Row=array<Mat,3>;
vector<Row> rows;
vector<vector<int>> lines;
int point(Mat a, Mat b, Mat c){
 rows.push_back({a,b,c});
 return int(rows.size()-1);
}
int test(int i,int j,int k){
 Z A[6][6];
 int r=0;
 for(int t:{i,j,k}){
  for(int h=0;h<3;h++){
   auto z=rows[t][h];
   A[r][2*h]=z.a; A[r][2*h+1]=z.b;
   A[r+1][2*h]=z.c; A[r+1][2*h+1]=z.d;
  }
  r+=2;
 }
 int s=0;
 // Fraction-free row operations with nonzero pivot scale.
 for(int c=0;c<6;c++){
  int a=s; while(a<6&&!A[a][c])a++;
  if(a==6)continue;
  if(a!=s)for(int q=c;q<6;q++)swap(A[a][q],A[s][q]);
  for(int h=s+1;h<6;h++)if(A[h][c]){
   for(int q=c+1;q<6;q++)
    A[h][q]=(A[h][q]*A[s][c]-A[h][c]*A[s][q])%p;
   A[h][c]=0;
  }
  ++s;
 }
 return s;
}
int main(){
#ifdef NDEBUG
#error Recompile with assertions enabled
#endif
 Mat X{2,1,0,2},Y{3,0,1,3};
 assert(!(X*Y==Y*X));
 int U=point(I,O,O),V=point(O,I,O),W=point(O,O,I);
 vector<int> F; for(Mat a:{I,X,Y}) F.push_back(point(I,O,a));
 lines={{U,W,F[0],F[1],F[2]},{U,V},{V,W},{V,F[0]}};
 map<int,Mat> values{{U,O}};
 auto direction=[&](Mat c){
  int label=point(I,O-c,O);
  values[label]=c;lines[1].push_back(label);return label;
 };
 int unit=direction(I);
 // Two heights b0=Y and b1=XY. Encode X b0 - b1 = 0.
 // Include a second equation b0 - Y b2 = 0 with b2=1.
 vector<Mat> heights={Y,X*Y,I};
 vector<vector<vector<int>>> lab(3,vector<vector<int>>(3));
 for(int j=0;j<3;j++){
  Mat rem=heights[j];
  for(int t=0;t<4;t++){
   Mat b=(t==3?rem:randomMat()); rem=rem-b;
   int G=point(O,b,I);lines[2].push_back(G);
   int a=0;
   for(Mat A:{I,X,Y}){
    int c=direction(A*b);
    lab[j][a].push_back(c);
    lines.push_back({F[a],G,c});a++;
   }
  }
  assert(rem==O);
 }
 auto cycle=[&](vector<int> plus,vector<int> minus){
  int m=6*int(plus.size()+minus.size())+7;
  vector<int> edges(2*m,-1);
  int count=0;
  for(int s:{0,1}) for(int a:(s==0?plus:minus)){
   int pos=6*(count++)+2+s;
   edges[pos]=a; edges[pos+m]=U;
  }
  for(int i=0;i<m;i++)if(edges[i]<0)
   edges[i]=edges[i+m]=direction(randomMat());
  Mat start=randomMat(),current=start;
  vector<int> points;
  for(int i=0;i<2*m;i++){
   int side=i%2;
   int vertex=point(side?I:O,current,I);
   lines[2+side].push_back(vertex);points.push_back(vertex);
   Mat a=values.at(edges[i]);
   current=side?current+a:current-a;
  }
  assert(current==start);
  for(int i=0;i<2*m;i++)
    lines.push_back({points[i],points[(i+1)%(2*m)],edges[i]});
 };
 cycle(lab[0][1],lab[1][0]);
 cycle(lab[0][0],lab[2][2]);
 cycle(lab[2][0],{unit});
 int n=int(rows.size());
 vector<vector<int>> line(n,vector<int>(n,-1));
 for(int a=0;a<int(lines.size());a++)for(int i:lines[a])for(int j:lines[a])
  if(i!=j){assert(line[i][j]<0);line[i][j]=a;}
 int ordinary=0;
 for(int i=0;i<n;i++)if(i!=V&&line[i][V]<0){
  assert(i==F[1]||i==F[2]);ordinary++;
 }
 assert(ordinary==2);
 cout<<"points "<<n<<", prescribed lines "<<lines.size()<<"\n";
 cout<<"long line sizes at V "<<lines[1].size()<<", "<<lines[2].size()<<", "<<lines[3].size()<<", ordinary "<<ordinary<<"\n";
 int deps=0,bases=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
  bool dep=line[i][j]>=0&&line[i][j]==line[i][k];
  int a=test(i,j,k);
  if(a!=(dep?4:6)){
   cerr<<"unexpected triple "<<i<<" "<<j<<" "<<k<<" rank "<<a<<"\n";return 1;
  }
  if(dep)deps++;else bases++;
 }
 assert(deps+bases==int64_t(n)*(n-1)*(n-2)/6);
 cout<<"triples "<<deps+bases<<", rank four "<<deps<<", rank six "<<bases<<"\n";
}

