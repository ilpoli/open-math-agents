#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <gmpxx.h>
#include <stdexcept>
#include <string>
#include <vector>

using I = mpz_class;
std::string digits(const I &x) { return x.get_str(); }
struct Interval { I left, right; };
using Intervals = std::vector<Interval>;
const I unit = I(1) << 32;
const I half = unit / 2;

void append(Intervals &out, Interval v) {
    if (v.left >= v.right) return;
    if (!out.empty() && v.left <= out.back().right)
        out.back().right = std::max(out.back().right, v.right);
    else out.push_back(v);
}

void image(Interval v, Intervals &lower, Intervals &upper) {
    while (v.left < v.right) {
        I cell = v.left >> 31;
        I edge = (cell+1) << 31;
        I end = std::min(v.right,edge);
        bool high = mpz_odd_p(cell.get_mpz_t());
        I a = v.left, b = end;
        if (high) {
            a = 3*a+unit;
            b = 3*b+unit;
        }
        // Floor the left endpoint and ceil the excluded right endpoint.
        append(high ? upper : lower, {a >> 1, (b+1) >> 1});
        v.left = end;
    }
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    I inner = I(argv[1]), outer = I(argv[2]);
    int cap = std::stoi(argv[3]);
    if (inner < 1 || outer <= inner || outer > 1000000000 || cap < 1) return 2;
    I boundary = inner * unit, negative_boundary = -boundary;
    Intervals active = {{-outer*unit,-boundary},{boundary,outer*unit}}, low, high, next;
    size_t max_parts = active.size();
    I peak = outer * unit;
    for (int step=1; step<=cap; ++step) {
        low.clear(); high.clear(); next.clear();
        for (auto v : active) image(v,low,high);
        size_t i=0, j=0;
        while (i<low.size() || j<high.size()) {
            bool left = j==high.size() || (i<low.size() && low[i].left <= high[j].left);
            Interval v = left ? low[i++] : high[j++];
            append(next,{v.left,std::min(v.right,negative_boundary)});
            append(next,{std::max(v.left,boundary),v.right});
        }
        active.swap(next);
        if (active.empty()) {
            std::printf("covered [%lld,%lld) via [%lld,%lld) in <= %d steps, peak <= %s, max parts %zu\n",
                        (long long)-outer.get_si(),(long long)outer.get_si(),(long long)-inner.get_si(),(long long)inner.get_si(),step,digits((peak+unit-1)/unit).c_str(),max_parts);
            return 0;
        }
        max_parts=std::max(max_parts,active.size());
        I left_magnitude = -active.front().left;
        peak=std::max({peak,left_magnitude,active.back().right});
    }
    std::printf("survive %zu bounds %.12f %.12f peak %s\n",active.size(), active.front().left.get_d()/unit.get_d(),active.back().right.get_d()/unit.get_d(),digits((peak+unit-1)/unit).c_str());
    for (size_t i=0; i<std::min<size_t>(20,active.size()); ++i)
        std::printf("%s %s\n", digits(active[i].left).c_str(), digits(active[i].right).c_str());
    return 1;
}
