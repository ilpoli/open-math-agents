#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <gmpxx.h>

using U = unsigned __int128;
using W = uint64_t;
std::string digits(U n) {
    if (n < 10) return std::to_string(int(n));
    return digits(n / 10) + char('0' + n % 10);
}
// For x < 2^62, the true fixed-point product lies in [p,p+x).
W floor_root(W x) {
    constexpr W inv = 8249634742471189717ULL;
    U p = U(x)*inv;
    W q = W(p >> 64);
    if (W(p) > UINT64_MAX-x && 5*U(q+1)*(q+1) <= U(x)*x) ++q;
    return q;
}
U floor_big(U x) {
    mpz_class z;
    mpz_import(z.get_mpz_t(),1,1,sizeof(x),0,0,&x);
    z *= z;
    z /= 5;
    mpz_sqrt(z.get_mpz_t(),z.get_mpz_t());
    U out=0;
    mpz_export(&out,nullptr,1,sizeof(out),0,0,z.get_mpz_t());
    return out;
}
U step(U n) {
    if(n < (U(1)<<62)-6) {
        W x = W(n);
        W t = floor_root(x+2);
        t -= (t^x)&1;
        if(floor_root(x+6)>=t+2 && floor_root(x+1)<=t)
            return (5*U(t)-x)/2;
        return 2*n;
    }
    if(n>(~U(0))/5) throw std::overflow_error("128-bit limit");
    U t = floor_big(n+2);
    t -= (t^n)&1;
    return (floor_big(n+6)>=t+2 && floor_big(n+1)<=t) ? (5*t-n)/2 : 2*n;
}
int main(int argc,char** argv) {
    if(argc!=3) return 1;
    W lo=std::stoull(argv[1]), hi=std::stoull(argv[2]), total=0, peakSeed=0,longSeed=0;
    U peak=0; int longest=0;
    for(W n=lo;n<=hi;++n) {
        if(n==2 || n==5 || n==23 || n==70) continue;
        U x=n; int t=0;
        do {
            x=step(x); ++t;
            if(x>peak) {peak=x;peakSeed=n;}
            if((x%5==0)!=(n%5==0)) throw std::runtime_error("basin mismatch");
            if(x==2 || x==5 || x==23 || x==70) break;
            if(t>=100000 || x==n) {std::cout<<"candidate "<<n<<" "<<digits(x)<<" "<<t<<std::endl;return 2;}
        } while(x>=n);
        total+=t;
        if(t>longest) {longest=t;longSeed=n;}
        if(n%100000000==0 || n==hi) std::cout<<lo<<".."<<n<<" steps "<<total<<" longest "<<longest<<" at "<<longSeed<<" peak "<<digits(peak)<<" at "<<peakSeed<<std::endl;
    }
}
