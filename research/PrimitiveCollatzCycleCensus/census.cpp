#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using U = uint64_t;
using Wide = unsigned __int128;
constexpr unsigned B = 16;
constexpr U width = U(1) << B, mask = width - 1;
struct Block { U multiplier, offset; bool canBeMinimum; };

Block build(U r) {
    U y = r, multiplier = 1, offset = 0;
    bool keep = true;
    for (unsigned j = 0; j < B; ++j) {
        if (y & 1) {
            y = (3*y - 1) / 2;
            multiplier *= 3;
            offset = 3*offset + (U(1) << j);
        } else y /= 2;
        if (multiplier <= (U(1) << (j+1))) keep = false;
    }
    if (multiplier*r - offset != width*y) throw std::logic_error("block");
    return {multiplier, offset, keep};
}
void replay(U k, U x) {
    if (std::gcd(k,x) != 1) return;
    Wide y=x;
    U odds=0, period=0;
    do {
        if (y < x) return;
        if (y > (~Wide(0))/3) throw std::overflow_error("replay");
        if (y&1) { y=(3*y-k)/2; odds++; } else y/=2;
        ++period;
    } while (y!=x);
    std::cout << "cycle " << k << ' ' << x << ' ' << odds << ' ' << period << '\n';
}
int main(int argc,char** argv) {
    if (argc<3) return 2;
    U limit=std::stoull(argv[1]);
    std::vector<Block> table(width);
    for (U r=0;r<width;r++) table[r]=build(r);
    for (int i=2;i<argc;i++) {
        U k=std::stoull(argv[i]);
        if (!(k&1) || k>100000 || limit> (U(1)<<48)) return 3;
        std::vector<Block> blocks(width);
        std::vector<U> candidates;
        for (U r=0;r<width;r++) {
            U residue=r*k & mask;
            blocks[residue]=table[r];
            blocks[residue].offset*=k;
            if (table[r].canBeMinimum) candidates.push_back(residue);
        }
        std::sort(candidates.begin(),candidates.end());
        U checked=0, tooLarge=0, otherCycle=0;
        for (U base=0;base<=limit;base+=width) for (U d:candidates) {
            U x=base+d;
            if (x<=k || x>limit) continue;
            ++checked;
            U y=x, anchor=x, span=1, elapsed=0;
            while (true) {
                const auto& b=blocks[y&mask];
                Wide product=Wide(y)*b.multiplier;
                if (product<=b.offset) break;
                Wide z=(product-b.offset)>>B;
                if (z<x) break;
                if (z==x) { replay(k,x); break; }
                if (z>UINT64_MAX) { std::cout<<"large "<<k<<' '<<x<<'\n'; ++tooLarge; break; }
                y=U(z);
                if (y==anchor) { ++otherCycle; break; }
                if (++elapsed==span) { anchor=y; span*=2; elapsed=0; }
            }
        }
        std::cout<<"end "<<k<<' '<<limit<<' '<<candidates.size()<<' '<<checked<<' '<<tooLarge<<' '<<otherCycle<<std::endl;
    }
}
