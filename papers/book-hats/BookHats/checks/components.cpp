// A second check of the 6-page strategy. No matching algorithm is used.
// Each surviving pair is an edge between a row view and a column view.
// Distinct endpoints can be assigned to all edges exactly when each
// connected component has at most as many edges as vertices. A tree can
// be oriented away from a root, and a unicyclic component away from a
// directed cycle. In both cases the heads are the required distinct views.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>

using Pages = std::array<int, 6>;
struct Pair { int x, y; Pages guesses; };

int main() {
    // Powers of a root of t^3+t+1, represented in the basis 1,t,t^2.
    // Use consecutive nontrivial powers to index the pages. Page order
    // is immaterial because all labeled assignments are enumerated.
    constexpr int exp[7] = {1,2,4,3,6,7,5};
    std::array<Pair,56> rows{};
    int size = 0;
    for (int x=0; x<8; ++x) for (int y=0; y<8; ++y) if (x!=y) {
        int d=0;
        while (exp[d] != (x^y)) ++d;
        Pair row{x,y,{}};
        int mask = (1<<x) | (1<<y);
        for (int j=0; j<6; ++j) {
            int g = x ^ exp[(d+j+1)%7];
            row.guesses[j]=g;
            mask |= 1<<g;
        }
        if (mask!=255) return 1;
        rows[size++] = row;
    }
    std::array<int,57> histogram{};
    int proper=0, rescue=0, maxEdges=0;
    for (int code=0; code<(1<<18); ++code) {
        Pages pages{};
        int used=0;
        for (int j=0; j<6; ++j) {
            pages[j]=(code>>(3*j))&7;
            used |= 1<<pages[j];
        }
        std::array<int,16> parent{}, vertices{}, edges{};
        std::iota(parent.begin(),parent.end(),0);
        vertices.fill(1);
        auto root = [&](int a) {
            while (a!=parent[a]) a=parent[a];
            return a;
        };
        int survivors=0;
        for (const auto &p : rows) {
            if ((used>>p.x & 1) || (used>>p.y & 1)) continue;
            ++proper;
            bool rescued=false;
            for (int j=0; j<6; ++j)
                if (pages[j]==p.guesses[j]) { rescued=true; break; }
            if (rescued) continue;
            ++survivors;
            int a=root(p.x), b=root(8+p.y);
            if (a!=b) {
                parent[b]=a;
                edges[a]+=edges[b];
                vertices[a]+=vertices[b];
            }
            if (++edges[a]>vertices[a]) {
                std::cerr<<"Too many edges in a component, assignment "<<code<<"\n";
                return 2;
            }
        }
        rescue+=survivors;
        maxEdges=std::max(maxEdges,survivors);
        ++histogram[survivors];
    }
    std::cout<<"Page vectors "<<std::accumulate(histogram.begin(),histogram.end(),0)
             <<", no component with more edges than vertices\n"
             <<"Proper colorings "<<proper<<", all pages miss "<<rescue<<"\n"
             <<"Surviving pairs through "<<maxEdges<<", frequencies";
    for (int i=0; i<=maxEdges; ++i) std::cout<<" "<<histogram[i];
    std::cout<<"\n";
    if (maxEdges!=9 || proper!=2612736 || rescue!=875000) return 3;
    return 0;
}
