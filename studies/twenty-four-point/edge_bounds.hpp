#include <cstdint>
#include <stdexcept>
// All angles in a vertex address are in millionths of a radian.
// S scales coordinates and dual coefficients, F scales the trig table.
constexpr int N = 24;
int group(int i) { return i < 8 ? 0 : i < 22 ? 1 : 2; }
using I = long long;
using W = __int128;
constexpr I S = 1LL << 44, F = 1LL << 32, QS = 10000000000000LL;
void need(bool x, const char *msg) {
    if (!x)
        throw runtime_error(msg);
}
I mul(I a, I b) { return W(a) * b / S; }
I scale(I a, I b, I d) { return W(a) * b / d; }
struct Pair {
    I x = 0, y = 0;
    Pair operator+(Pair p) const { return {x + p.x, y + p.y}; }
    Pair operator-(Pair p) const { return {x - p.x, y - p.y}; }
    Pair operator*(Pair p) const { return {mul(x, p.x) - mul(y, p.y), mul(y, p.x) + mul(x, p.y)}; }
    Pair scaled(I a, I b = S) const { return {scale(x, a, b), scale(y, a, b)}; }
    I square() const { return mul(x, x) + mul(y, y); }
};
Pair phase(I x) {
    need(abs(x) <= 2 * S, "argument");
    Pair u{S, 0}, z = u;
    for (int j = 1; j <= 22; j++) {
        u = {-scale(u.y, x, j * S), scale(u.x, x, j * S)};
        z = z + u;
    }
    return z;
}
struct Mode {
    int g, p, q, h;
};
vector<Mode> modes;
I A[34][12][12], radial[3][6][9];
Pair ray[N], basic[34][17];
int pieces[] = {7, 4, 14};
void load() {
    for (auto &m : A)
        for (auto &r : m)
            for (auto &x : r) {
                cin >> x;
                need(-2 * QS <= x && x <= 2 * QS, "Q");
            }
    for (auto &v : ray) {
        cin >> v.x >> v.y;
        need(v.square() < 2 * S, "unit root");
    }
    int n;
    cin >> n;
    for (int j = 0; j < n; j++) {
        int g, p, q, h;
        cin >> g >> p >> q >> h;
        modes.push_back({g, p, q, h});
    }
    for (auto &a : radial)
        for (auto &r : a)
            for (auto &x : r) {
                cin >> x;
                need(-5 * S <= x && x <= 5 * S, "radial");
            }
    for (auto &k : basic)
        for (auto &z : k) {
            cin >> z.x >> z.y;
            need(abs(z.x) < 6 * S && abs(z.y) < 6 * S, "Bernstein");
        }
    need(bool(cin), "input");
}
struct Anchor {
    Pair z[N]{}, w[N]{};
    Anchor(int alpha, int beta) {
        I a = scale(S, alpha, 1000000), b = scale(S, beta, 1000000);
        for (int i = 0; i < N; i++) {
            int g = group(i), n = g == 0 ? 8 : g == 1 ? 14 : 2;
            w[i] = ray[i] * phase(g == 0 ? b : g == 1 ? 0 : a + b);
            for (auto m : modes)
                if (m.g == g) {
                    int s = g == 0 ? m.q - m.p : g == 1 ? -m.q : m.p;
                    Pair u = phase(a), v = phase(b);
                    if (m.p < 0)
                        u.y = -u.y;
                    if (m.q < 0)
                        v.y = -v.y;
                    Pair t{S, 0};
                    for (int j = 0; j < abs(m.p); j++)
                        t = t * u;
                    for (int j = 0; j < abs(m.q); j++)
                        t = t * v;
                    for (int j = 0; j < (s % n + n) % n; j++)
                        t = t * ray[i];
                    z[i] = z[i] + (t * w[i]).scaled(m.h, 1000000);
                }
        }
    }
};
using Row = array<I, 68>;
using Strip = array<Row, 17>;
// Bernstein coefficients of the two trigonometric factors on each
// interval of width 0.1. The analytic error is debited at the end.
struct Trig {
    vector<Strip> data[N];
    void init(const Anchor &u) {
        for (int i = 0; i < N; i++) {
            int n = pieces[group(i)];
            data[i].resize(n);
            for (int j = 0; j < n; j++) {
                Pair w = u.w[i] * phase((2 * j + 1 - n) * S / 20), z{S, 0};
                for (int k = 0; k < 34; k++, z = z * w)
                    for (int t = 0; t < 17; t++) {
                        Pair v = z * basic[k][t];
                        need(abs(v.x) < 8 * S && abs(v.y) < 8 * S, "trig table");
                        data[i][j][t][2 * k] = v.x / (S / F);
                        data[i][j][t][2 * k + 1] = v.y / (S / F);
                    }
            }
        }
    }
};
// Bidegree (5,16). All midpoints round down. The cutoff and the
// choice of axis affect sharpness but never the validity of a leaf.
struct Net {
    I a[6][17];
    void split(Net &l, Net &r, bool angle) const {
        if (angle) {
            for (int j = 0; j < 6; j++) {
                I t[17];
                copy(a[j], a[j] + 17, t);
                for (int h = 0; h < 17; h++) {
                    l.a[j][h] = t[0];
                    r.a[j][16 - h] = t[16 - h];
                    for (int i = 0; i < 16 - h; i++)
                        t[i] = (t[i] + t[i + 1]) >> 1;
                }
            }
        } else {
            for (int j = 0; j < 17; j++) {
                I t[6];
                for (int k = 0; k < 6; k++)
                    t[k] = a[k][j];
                for (int h = 0; h < 6; h++) {
                    l.a[h][j] = t[0];
                    r.a[5 - h][j] = t[5 - h];
                    for (int i = 0; i < 5 - h; i++)
                        t[i] = (t[i] + t[i + 1]) >> 1;
                }
            }
        }
    }
    I bound(I &best, I tol, int depth) const {
        I low = a[0][0];
        for (auto &r : a)
            for (I x : r)
                low = min(low, x);
        best = min({best, a[0][0], a[0][16], a[5][0], a[5][16]});
        if (low >= best - tol || depth >= 20)
            return low;
        Net l, r;
        split(l, r, depth % 2);
        I x = l.bound(best, tol, depth + 1), y = r.bound(best, tol, depth + 1);
        return min(x, y);
    }
};
struct Bound {
    I lower, mu, B[3];
};
// The checker receives *only* integers proposed for these multipliers.
// No minimizers, norm estimates or decisions about coverage are inputs.
struct Packet {
    Pair h[34][12];
    I ward[9], B[3], mu, tol;
};
static_assert(sizeof(Packet) == 830 * sizeof(I));
struct Exact {
    Row p[3][6]{};
    Pair dual[34][12];
    I penalty = 0;
    Bound cert{};
    void extract(const Packet &packet) {
        const auto &h = packet.h;
        const auto &ward = packet.ward;
        need(packet.mu >= 0 && packet.mu <= 4 * S && packet.tol >= 1 && packet.tol <= S,
             "multipliers");
        cert.mu = packet.mu;
        for (I x : ward)
            need(x >= -4 * S && x <= 4 * S, "moment");
        for (int j = 0; j < 3; j++) {
            cert.B[j] = packet.B[j];
            need(cert.B[j] >= -4 * S && cert.B[j] <= 4 * S, "gauge");
        }
        W norm = 0;
        for (int k = 0; k < 34; k++) {
            for (auto a : h[k])
                need(a.x >= -128 * S && a.x <= 128 * S && a.y >= -128 * S && a.y <= 128 * S,
                     "dual input");
            for (int i = 0; i < 12; i++) {
                W x = 0, y = 0;
                for (int j = 0; j < 12; j++) {
                    x += W(A[k][i][j]) * h[k][j].x;
                    y += W(A[k][i][j]) * h[k][j].y;
                }
                auto &g = dual[k][i];
                g = {I(x / QS), I(y / QS)};
                need(abs(g.x) < S && abs(g.y) < S, "dual");
                norm += W(g.x) * h[k][i].x + W(g.y) * h[k][i].y;
            }
        }
        penalty = I(norm / (2 * S));
        for (int g = 0; g < 3; g++)
            for (int r = 0; r < 6; r++) {
                I *b = radial[g][r];
                auto &u = p[g][r];
                for (int k = 0; k < 34; k++)
                    for (int j = 0; j < 4; j++) {
                        u[2 * k] += mul(b[j], dual[k][4 * g + j].x);
                        u[2 * k + 1] += mul(b[j], dual[k][4 * g + j].y);
                    }
                for (int j = 0; j < 2; j++) {
                    u[2 + j] += mul(ward[j], b[4]) + mul(ward[2 + j], b[6]);
                    u[4 + j] += mul(ward[4 + j], b[7]);
                    u[6 + j] += mul(ward[6 + j], b[8]);
                }
                u[0] += mul(ward[8], b[5] - S) + scale(b[5], 91, 1000);
            }
    }
    Bound prove(const Anchor &u, const Trig &trig, int i, int j, int sign, const Packet &packet) {
        extract(packet);
        Pair dir = Pair{-270 * S / 1000, sign * S} * (u.z[i] - u.z[j]);

        I total = -penalty;
        for (int k = 0; k < N; k++) {
            int g = group(k);
            I bias = scale(u.z[k].square(), 91, 1000);
            Pair linear = Pair{-u.w[k].y, u.w[k].x}.scaled(cert.B[g]) - u.z[k].scaled(182, 1000) -
                          dir.scaled(cert.mu * ((k == i) - (k == j)));
            Row val[6];
            for (int r = 0; r < 6; r++) {
                val[r] = p[g][r];
                val[r][0] += bias;
                val[r][2] += mul(radial[g][r][4], linear.x);
                val[r][3] += mul(radial[g][r][4], linear.y);
                I norm = 0;
                for (auto x : val[r])
                    norm += abs(x);
                need(norm < 10 * S, "radial norm");
            }
            I best = 100 * S, lower = best;
            for (auto &strip : trig.data[k]) {
                Net net;
                for (int t = 0; t < 17; t++)
                    for (int r = 0; r < 6; r++) {
                        W sum = 0;
                        for (int h = 0; h < 68; h++)
                            sum += W(val[r][h]) * strip[t][h];
                        net.a[r][t] = I(sum / F);
                    }
                lower = min(lower, net.bound(best, packet.tol, 0));
            }
            total += lower;
        }
        // Allow 1e-5 for arithmetic, trig approximation, and orientation errors.
        cert.lower = total - (S / 100000 + 1);
        return cert;
    }
};
