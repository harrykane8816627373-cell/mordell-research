// Floating search only. None of this code is present in the independent checker.
#include <cmath>
#include <complex>
I fix(double x) {
    need(isfinite(x) && abs(x) < 256, "proposal");
    return llround(x * S);
}
using C = complex<double>;
constexpr int dim = 24 * 12 * 2, D = dim + 16, M = 300;
using Vec = array<double, D>;

double dot(C x, C y) { return (x * conj(y)).real(); }
double ip(const Vec &x, const Vec &y) {
    double s = 0;
    for (int k = 0; k < D; k++)
        s += x[k] * y[k];
    return s;
}
void add(Vec &x, const Vec &y, double a) {
    for (int k = 0; k < D; k++)
        x[k] += a * y[k];
}

double lo[] = {.565, 1.032, .202}, hi[] = {.88, 1.335, .435}, orig[] = {.68, 1.145, .23},
       delta[] = {.22, .245, .23};
double Q[24][12][12]; // lower triangular square root of Q_k/2
struct Sample {
    int i;
    C p;
    double c;
    Vec v{};
};
struct Model {
    C z[N], w[N];
    Vec v0{};
    Sample start[N];
    double lam,sub; C reg[N];
    double gauge = 1., ward = 1.;
    Sample raw(int i, C p) {
        int g = group(i);
        double r = abs(p), a = (r - orig[g]) / delta[g];
        double B[] = {1, a, 2 * a * a - 1, 4 * a * a * a - 3 * a};
        Sample s{i, p, lam * norm(p - reg[i])-sub*norm(p-z[i])};
        C m = 1, phase = p / r;
        for (int k = 0; k < 24; k++, m *= phase) {
            for (int f = 0; f < 12; f++) {
                double x = 0;
                for (int h = 0; h < 4; h++)
                    x += B[h] * Q[k][4 * g + h][f];
                s.v[k * 24 + 2 * f] = m.real() * x;
                s.v[k * 24 + 2 * f + 1] = m.imag() * x;
            }
        }
        int id = dim;
        for (C y : {p, p * r * r, p * p * (r * r - 47. / 24), p * p * p * (r * r - 46. / 24)}) {
            s.v[id++] = y.real() * ward;
            s.v[id++] = y.imag() * ward;
        }
        s.v[id++] = ward * (r * r - 1);
        s.v[id + g] = gauge * imag(p * conj(w[i]));
        return s;
    }
    Sample make(int i, C p) {
        Sample s = raw(i, p);
        add(s.v, start[i].v, -1);
        return s;
    }
};
// Active-set minimization over mixtures at the 25 sites. The upper
// left block of the saddle system enforces the 25 mass constraints.
// Each insertion or deletion updates the inverse by one Schur step.
struct Solver {
    int n;
    double inv[M][M], weight[M], rhs[M]; // first 25 multipliers, next weights
    Sample act[M];
    Vec v0{};
    int it = 0;
    void init(const Vec &vec) {
        v0 = vec;
        n = N;
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++)
                inv[i][j] = 0;
    }
    void bootstrap(Sample a[]) {
        n = 2 * N;
        for (int i = 0; i < N; i++) {
            act[N + i] = a[i];
            weight[N + i] = 1;
            rhs[N + i] = -ip(v0, a[i].v) - .5 * a[i].c;
            rhs[i] = 1;
            for (int j = 0; j < N; j++) {
                inv[i][j] = -ip(a[i].v, a[j].v);
                inv[i + N][j + N] = 0;
                inv[i][j + N] = inv[i + N][j] = (i == j);
            }
            inv[i][i] -= 1e-10;
        }
    }
    bool insert(Sample s) {
        double row[M]{}, v[M]{};
        row[s.i] = 1;
        for (int i = N; i < n; i++)
            row[i] = ip(act[i].v, s.v);
        double h = ip(s.v, s.v) + 1e-10;
        for (int i = 0; i < n; i++) {
            double a = 0;
            for (int j = 0; j < n; j++)
                a += inv[i][j] * row[j];
            v[i] = a;
            h -= a * row[i];
        }
        if (h < 1e-10)
            return false;
        double b = 1 / h;
        for (int i = 0; i < n; i++) {
            double z = b * v[i];
            for (int j = 0; j < n; j++)
                inv[i][j] += z * v[j];
            inv[i][n] = inv[n][i] = -z;
        }
        inv[n][n] = b;
        rhs[n] = -ip(v0, s.v) - .5 * s.c;
        weight[n] = 0;
        act[n++] = s;
        return true;
    }
    void remove(int k) {
        --n;
        if (k != n) {
            for (int j = 0; j <= n; j++)
                swap(inv[n][j], inv[k][j]);
            for (int i = 0; i <= n; i++)
                swap(inv[i][n], inv[i][k]);
            weight[k] = weight[n];
            act[k] = act[n];
            rhs[k] = rhs[n];
        }
        double b = 1 / inv[n][n];
        for (int i = 0; i < n; i++) {
            double x = inv[i][n] * b;
            for (int j = 0; j < n; j++)
                inv[i][j] -= x * inv[n][j];
        }
    }
    void optimize() {
        for (int step = 0; step < M; step++) {
            double d[M], f = 1;
            int id = -1;
            for (int i = N; i < n; i++) {
                double x = 0;
                for (int j = 0; j < n; j++)
                    x += inv[i][j] * rhs[j];
                d[i] = x - weight[i];
                if (x < -1e-7 && weight[i] < -d[i] * f) {
                    f = weight[i] / (-d[i]);
                    id = i;
                }
            }
            for (int i = N; i < n; i++)
                weight[i] = max(0., weight[i] + f * d[i]);
            if (id < 0)
                return;
            remove(id);
        }
    }
    Vec current(double r[]) {
        Vec v = v0;
        for (int i = N; i < n; i++)
            add(v, act[i].v, weight[i]);
        for (int i = 0; i < N; i++)
            r[i] = 1e6;
        for (int i = N; i < n; i++)
            r[act[i].i] = min(r[act[i].i], 2 * ip(act[i].v, v) + act[i].c);
        return v;
    }
};
// Recover one trigonometric polynomial per group. Grid minima followed
// by local quadratic fits supply new columns, never certified bounds.
struct Grid : Model {
    int src = -1, dst = -1;
    C dir;
    double scale = 4;
    double g(int i, C p) { return scale * dot(p - z[i], dir) * ((i == src) - (i == dst)); }
    struct FF {
        double c[3][6][48]; // polynomials in radius
        double x[N], y[N], bias[N];
    } f;
    void prep(const Vec &v) {
        double P[3][4][4]{};
        for (int g = 0; g < 3; g++) {
            double a = 1 / delta[g], b = -orig[g] * a;
            P[g][0][0] = 1;
            P[g][1][0] = b;
            P[g][1][1] = a;
            for (int j = 2; j <= 3; j++)
                for (int l = 0; l <= j; l++)
                    P[g][j][l] = 2 * b * P[g][j - 1][l] + (l ? 2 * a * P[g][j - 1][l - 1] : 0) -
                                 P[g][j - 2][l];
        }
        double R[3][4][48]{};
        for (int k = 0; k < 24; k++)
            for (int h = 0; h < 12; h++) {
                double x = 0, y = 0;
                for (int j = 0; j < 12; j++) {
                    x += Q[k][h][j] * v[24 * k + 2 * j];
                    y += Q[k][h][j] * v[24 * k + 2 * j + 1];
                }
                R[h / 4][h % 4][2 * k] = 2 * x;
                R[h / 4][h % 4][2 * k + 1] = 2 * y;
            }
        f = {};
        for (int g = 0; g < 3; g++) {
            for (int k = 0; k < 4; k++)
                for (int h = k; h < 4; h++)
                    for (int j = 0; j < 48; j++)
                        f.c[g][k][j] += P[g][h][k] * R[g][h][j];
            for (int h = 0; h <= 1; h++) {
                f.c[g][1][2 + h] += 2 * ward * v[dim + h];
                f.c[g][3][2 + h] += 2 * ward * v[dim + 2 + h];
                f.c[g][4][4 + h] += 2 * ward * v[dim + 4 + h];
                f.c[g][2][4 + h] -= 2 * ward * v[dim + 4 + h] * 47 / 24.;
                f.c[g][5][6 + h] += 2 * ward * v[dim + 6 + h];
                f.c[g][3][6 + h] -= 2 * ward * v[dim + 6 + h] * 46 / 24.;
            }
            f.c[g][2][0] += lam -sub + 2 * ward * v[dim + 8];
            f.c[g][0][0] -= 2 * ward * v[dim + 8];
        }
        for (int i = 0; i < N; i++) {
            C p = 2. * (v[D - 1] * scale * dir * double((i == src) - (i == dst)) +
                        gauge * v[dim + 9 + group(i)] * C(0, 1) * w[i] - lam * reg[i]+sub*z[i]);
            f.x[i] = p.real();
            f.y[i] = p.imag();
            f.bias[i] =
                lam * norm(reg[i])-sub*norm(z[i]) - 2 * (ip(start[i].v, v) + v[D - 1] * scale * dot(z[i], dir) *
                                                                ((i == src) - (i == dst)));
        }
    }
    static constexpr int K = 38, RN = 18;
    double table[N][K + 1][48], da[3] = {.4, .25, .8};
    double center = 0;
    bool restricted = false;
    double angle(int i, double t) {
        return i == 22 && restricted ? center+.05*t : da[group(i)]*t;
    }
    void initgrid(int a=0, int b=N) {
        for (int i = a; i < b; i++)
            for (int j = 0; j <= K; j++) {
                C m = 1, p = w[i] * polar(1., angle(i, j * 2. / K - 1));
                for (int h = 0; h < 24; h++, m *= p) {
                    table[i][j][2 * h] = m.real();
                    table[i][j][2 * h + 1] = m.imag();
                }
            }
    }
    C oracle(int i, double &val) {
        int g = group(i);
        double r0 = lo[g], dr = (hi[g] - r0) / RN;
        auto &c = f.c[g];
        double yy[K + 1][RN + 1];
        double best = 1e9;
        int jt = 0, jr = 0;
        for (int j = 0; j <= K; j++) {
            double *h = table[i][j], a[6]{};
            for (int p = 0; p < 6; p++)
                for (int k = 0; k < (p >= 4 ? 8 : 48); k++)
                    a[p] += h[k] * c[p][k];
            a[0] += f.bias[i];
            a[1] += f.x[i] * h[2] + f.y[i] * h[3];
            for (int k = 0; k <= RN; k++) {
                double r = r0 + k * dr;
                yy[j][k] = a[0] + r * (a[1] + r * (a[2] + r * (a[3] + r * (a[4] + r * a[5]))));
            }
            for (int k = 0; k <= RN; k++)
                if (yy[j][k] < best) {
                    jt = j;
                    jr = k;
                    best = yy[j][k];
                }
        }
        int j = clamp(jt, 1, K - 1), k = clamp(jr, 1, RN - 1);
        double x = jt - j, y = jr - k;
        double u = yy[j][k], G = (yy[j + 1][k] - yy[j - 1][k]) * .5,
               H = (yy[j][k + 1] - yy[j][k - 1]) * .5;
        double A = yy[j + 1][k] + yy[j - 1][k] - 2 * u, B = yy[j][k + 1] + yy[j][k - 1] - 2 * u;
        double V =
            (yy[j + 1][k + 1] + yy[j - 1][k - 1] - yy[j - 1][k + 1] - yy[j + 1][k - 1]) * .25;
        if (A * B > V * V && A > 0) {
            x = clamp((V * H - B * G) / (A * B - V * V), -1., 1.);
            y = clamp(-(H + V * x) / B, -1., 1.);
            x = clamp(-(G + V * y) / A, -1., 1.);
        }
        val = min(best, u + x * (G + .5 * A * x + V * y) + y * (H + .5 * B * y));
        return w[i] * polar(r0 + (k + y) * dr, angle(i, (j + x) * 2. / K - 1));
    }
    Vec proposal{};
    double run(Solver &s, double target) {
        s.init(v0);
        s.it = 0;
        Sample base[N];
        for (int i = 0; i < N; i++)
            base[i] = make(i, i == 22 && restricted ? w[i]*polar(abs(z[i]),center) : z[i]);
        s.bootstrap(base);
        double best = -1e5;
        for (int it = 0; it < 44 && s.n < M - 2; it++) {
            s.it++;
            double r[N];
            Vec v = s.current(r);
            prep(v);
            double val = 2 * ip(v, v0) - ip(v, v);
            C ps[N];
            double gaps[N];
            int order[N];
            for (int i = 0; i < N; i++) {
                double vv;
                ps[i] = oracle(i, vv);
                val += min(r[i], vv);
                gaps[i] = r[i] - vv;
                order[i] = i;
            }
            if (v[D - 1] <= 0 && best < val) {
                best = val;
                proposal = v;
            }
            if (best >= target)
                break;
            sort(order, order + N, [&](int a, int b) { return gaps[a] > gaps[b]; });
            bool changed = false;
            for (int l = 0; l < N && s.n < M - 2; l++) {
                int i = order[l];
                if (gaps[i] < 2e-8)
                    break;
                Sample a = make(i, ps[i]);
                a.v[D - 1] = g(i, a.p);
                if (a.c + 2 * ip(a.v, v) > r[i] - 1e-8)
                    continue;
                if (s.insert(a)) {
                    changed = true;
                    s.optimize();
                }
            }
            if (!changed)
                break;
        }
        return best;
    }
};


void setup() {
    for (int k = 0; k < 24; k++)
        for (int i = 0; i < 12; i++)
            for (int j = 0; j <= i; j++) {
                double a = double(A[k][i][j]) / (2. * QS);
                for (int h = 0; h < j; h++)
                    a -= Q[k][i][h] * Q[k][j][h];
                Q[k][i][j] = i == j ? sqrt(a) : a / Q[k][j][j];
            }
}
C realPair(Pair a) { return C(double(a.x) / S, double(a.y) / S); }
struct Search {
    Grid f{};
    explicit Search(const Anchor &u, bool distance) {
        f.lam = .143;
        f.sub = distance ? sub/1000. : 0.;
        for (int i = 0; i < N; i++) {
            f.z[i] = realPair(u.z[i]);
            f.w[i] = realPair(u.w[i]);
            f.reg[i] = f.w[i]*(radii[group(i)]/1000.);
            f.start[i] = f.raw(i, f.z[i]);
            add(f.v0, f.start[i].v, 1.);
        }
        f.initgrid();
    }
    Packet find(Solver &s, int i, int j, int sg) {
        f.src=i; f.dst=j;
        f.scale=sg<0 ? 0. : sg==8 ? 6. : 4.;
        f.dir=sg<0 ? C() : sg==8 ? f.w[0] : realPair(normal(sg));
        f.v0[D-1]=sg<0 ? -1e-10 : -f.scale*threshold(sg)/S;
        f.proposal={};
        f.run(s, sg<0 ? .005 : .031);
        auto &v = f.proposal;
        Packet result{};
        result.mu = max(0LL, fix(-2*f.scale*v[D-1]));
        result.tol = fix(1e-6);
        for (int k = 0; k < 24; k++)
            for (int i = 11; i >= 0; i--) {
                C a(v[24 * k + 2 * i], v[24 * k + 2 * i + 1]);
                for (int j = i + 1; j < 12; j++)
                    a -= Q[k][j][i] * realPair(result.h[k][j]);
                a /= Q[k][i][i];
                result.h[k][i] = {fix(a.real()), fix(a.imag())};
            }
        for (int j = 0; j < 9; j++)
            result.ward[j] = fix(2 * v[dim + j]);
        for (int j = 0; j < 3; j++)
            result.B[j] = fix(2 * v[dim + 9 + j]);
        return result;
    }
};
