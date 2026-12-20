// Lower enclosures for Schur complements in integer arithmetic.
#include <iostream>
#include <vector>
using I = long long;
using W = __int128;
constexpr int n = 1275;
constexpr I limit = 1LL << 60;
I M[n][n];

int main() {
    for (int i = 0; i < n; ++i)
        for (int j = 0; j <= i; ++j)
            if (!(std::cin >> M[i][j]) || M[i][j] < -limit || M[i][j] > limit)
                return 2;
    I smallest = limit;
    std::vector<int> nz;
    for (int k = 0; k < n; ++k) {
        I p = M[k][k];
        if (p <= 0) {
            std::cerr << "nonpositive pivot " << k << "\n";
            return 1;
        }
        if (p < smallest) smallest = p;
        nz.clear();
        for (int i = k+1; i < n; ++i)
            if (M[i][k]) nz.push_back(i);
        for (int i : nz) {
            M[i][i] -= I(nz.size());
            for (int j : nz) {
                if (j > i) break;
                // Truncation to zero. Each entry error is < 1 in absolute value.
                W a = W(M[i][j]) - W(M[i][k])*M[j][k]/p;
                if (a < -limit || a > limit) return 3;
                M[i][j] = I(a);
            }
        }
    }
    std::cout << "PASS " << n << " " << smallest << "\n";
}
