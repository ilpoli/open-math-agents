#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>

using Nat = std::uint64_t;
using Wide = unsigned __int128;
constexpr Nat bound = 1'000'000'000'000'000ULL;

static Nat factor(Wide value) {
    constexpr Nat factors[] = {4, 1, 2};
    return factors[value % 3];
}

static Wide step(Wide value) {
    return factor(value) * (value / 3) + (value % 3 == 2);
}

static std::string decimal(Wide n) {
    std::string digits;
    do {
        digits.push_back(static_cast<char>('0' + n % 10));
        n /= 10;
    } while (n);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

struct Search {
    Nat nodes = 0, leaves = 0, longest = 0, longest_seed = 0;
    Wide maximum = 0;

    // A seed modulus*q + residue has current image slope*q + image.
    bool visit(Nat modulus, Nat residue, Wide slope, Wide image, Nat depth) {
        ++nodes;
        if (residue >= bound) return true;
        // For a nonempty prefix, slope is a power of 2 and modulus a
        // positive power of 3. Equality is impossible. The offset in
        // 3^depth * image <= slope * residue has the decreasing sign.
        if (depth && slope <= modulus) return true;
        if (modulus >= bound) {
            ++leaves;
            if (residue == 0) return true;
            while (image >= residue) {
                if (depth >= 3000 || image >= static_cast<Wide>(-1)/4)
                    return false;
                maximum = std::max(maximum, image);
                image = step(image);
                ++depth;
            }
            if (depth > longest) {
                longest = depth;
                longest_seed = residue;
            }
            return true;
        }
        // At this fixed bound the recursion depth is at most 32.
        // Moduli and residues fit in 64 bits, slopes and images in 128.
        for (Nat digit = 0; digit < 3; ++digit) {
            Wide z = image + digit*slope;
            if (!visit(3*modulus, residue+digit*modulus, slope*factor(z),
                       step(z), depth+1)) return false;
        }
        return true;
    }
};

int main() {
    Search search;
    if (!search.visit(1, 0, 1, 0, 0)) {
        std::cerr << "A branch did not certify descent.\n";
        return 1;
    }
    std::cout << "bound " << bound << ", nodes " << search.nodes
              << ", individual leaves " << search.leaves
              << ", maximum image in individual tails " << decimal(search.maximum)
              << ", longest checked tail endpoint at return step " << search.longest
              << ", seed " << search.longest_seed << '\n';
}
