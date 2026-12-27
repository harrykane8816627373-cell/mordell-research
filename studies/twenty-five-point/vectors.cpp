// Two builds: propose integer witnesses, or check externally supplied
// witnesses with integer arithmetic and reconstruct the entire cover.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
#include "vector_bounds.hpp"
#ifdef PROPOSE
#include "vector_search.hpp"
#endif
using Key = tuple<int, int, int, int, int>;
using Cell = tuple<int, int, int, int, int>;
constexpr int da = 44000, db = 45000;
I up(I a, I b) {
    need(a >= 0 && b >= 0, "negative upper factor");
    return mul(a, b) + 1;
}
I num(I t) { return t * S / 1000 + 1; }
I rate[3][4] = {{229,985,1047,4139}, {134,443,533,4600}, {359,389,770,1634}};
// Bilinear interpolation at the four vertices. Bound the loss from
// the distance, angle-gauge and signed direction terms separately.
struct Box {
    int a, b, x, y;
    I u, v, uu, vv, cost;
    Box(int a, int b, int d) : a(a), b(b) {
        x = da >> d;
        y = db >> d;
        need((x << d) == da && (y << d) == db, "mesh precision");
        u = I(W(x) * S / 2000000) + 1;
        v = I(W(y) * S / 2000000) + 1;
        uu = up(u, u);
        vv = up(v, v);
        cost = up(num(143), up(num(5200), vv) + up(num(391), up(u+v,u+v)));
    }
    array<int, 2> vertex(int k) { return {a + x * (k % 2), b + y * (k / 2)}; }
    I speed(int i, int j, int k) { return num(rate[group(i)][k] + rate[group(j)][k]); }
    I extent(int i, int j) {
        return num(1409) + up(u, speed(i, j, 0)) + up(v, speed(i, j, 1)) + S / 1000000;
    }
    I error(Bound l[4], int i, int j, int sg) {
        I loss = cost;
        if (sg < 0)
            loss += up(num(117), up(num(552),up(num(4000),uu)+up(num(21100),vv)));
        for (int term : {0, 2, 3}) {
            I c[4]{};
            for (int k = 0; k < 4; k++)
                c[k] = term == 3 ? l[k].mu : l[k].B[term];
            I m = max({abs(c[0]), abs(c[1]), abs(c[2]), abs(c[3])});
            I aa = max(abs(c[0] - c[1]), abs(c[2] - c[3]));
            I bb = max(abs(c[0] - c[2]), abs(c[1] - c[3]));
            if (term == 3) {
                I t = up(m, up(speed(i, j, 2), uu) + up(sg==8 ? num(13000) : speed(i, j, 3), vv));
                t += up(aa, up(speed(i, j, 0), u)) + up(bb, up(sg==8 ? num(5500) : speed(i, j, 1), v));
                loss += up(sg<4 || sg==8 ? S : num(1415), t / 2 + 1);
            } else {
                I r = (term == 0 ? 0 : u) + v;
                I t = (up(bb, v) + (term == 0 ? 0 : up(aa, u))) / 2 + 1 +
                      up(m, up(up(r, r), r)) / 6 + 1;
                loss += up(num(term == 0 ? 7040 : 1305), t);
            }
        }
        return loss;
    }
};
// At each vertex test the component of edge 0-22 along the middle ray.
// Cover the angle of X_22 by overlapping strips of width .1 radian.
int axial(const char *file) {
#ifdef PROPOSE
    ofstream stream(file, ios::binary);
#else
    ifstream stream(file, ios::binary);
#endif
    need(bool(stream), "axial packet file");
    constexpr int na = 12, nb = 40, nq = 27;
    constexpr int stepA = da / 4, stepB = db / 4;
    static_assert(na * stepA == 132000 && nb * stepB == 450000);
    const int count = (na + 1) * (nb + 1) * nq;
    vector<Bound> values(count);
    vector<Packet> packets(count);
#ifndef PROPOSE
    stream.read(reinterpret_cast<char *>(packets.data()), count * sizeof(Packet));
    need(bool(stream) && stream.peek() == char_traits<char>::eof(), "axial file size");
#endif
    auto address = [](int i, int j, int q) { return ((nb+1)*i + j)*nq + q; };
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 1)
#endif
    for (int r = 0; r < count/nq; r++) {
        Anchor u((r/(nb+1))*stepA, (r%(nb+1))*stepB-225000);
        Trig tr;
        tr.init(u);
#ifdef PROPOSE
        auto search = make_unique<Search>(u,false);
        auto solver = make_unique<Solver>();
#endif
        for (int q = 0; q < nq; q++) {
            int k = r*nq + q;
            tr.set(u,22,q-13,1);
#ifdef PROPOSE
            search->f.restricted = true;
            search->f.center = (q-13)*.05;
            search->f.initgrid(22,23);
            packets[k] = search->find(*solver,0,22,8);
#endif
            Exact check{};
            values[k] = check.prove(u,tr,0,22,8,packets[k]);
        }
    }
#ifdef PROPOSE
    stream.write(reinterpret_cast<const char *>(packets.data()), count * sizeof(Packet));
    need(bool(stream), "axial write");
#endif
    I minimum = S;
    for (int i = 0; i < na; i++)
        for (int j = 0; j < nb; j++)
            for (int q = 0; q < nq; q++) {
                Box box(i*stepA,j*stepB-225000,2);
                Bound l[4];
                I low = S;
                for (int k = 0; k < 4; k++) {
                    l[k] = values[address(i+k%2,j+k/2,q)];
                    low = min(low,l[k].lower);
                }
                // The same packet at a lower threshold loses at most
                // max(mu) times the difference of the thresholds.
                I mu = max({l[0].mu,l[1].mu,l[2].mu,l[3].mu});
                bool central = i < 4 && j >= 16 && j < 24;
                I debit = up(mu, (central ? 95 : 15)*S/10000+1);
                I value = low - box.error(l,0,22,8) - debit;
                minimum = min(minimum,value);
            }
    need(minimum > 241*S/10000+1, "axial cover");
    cout << "PASS " << count << " " << na*nb*nq << " " << minimum << endl;
    return 0;
}

map<Key, Bound> saved;
int main(int argc, char **argv) {
    load();
    need(argc == 2 || argc == 3, "packet file");
#ifdef PROPOSE
    setup();
#endif
    if (argc == 3) {
        need(string(argv[2]) == "axial", "mode");
        return axial(argv[1]);
    }
#ifdef PROPOSE
    ofstream stream(argv[1], ios::binary);
#else
    ifstream stream(argv[1], ios::binary);
#endif
    need(bool(stream), "packet file");
    constexpr int levels = 4;
    I minimum = S, distance = S;
    long long visited = 0, passed = 0, pruned = 0;
    vector<Cell> cells;

    for (int a = 0; a < 132000; a += da)
        for (int b = -225000; b < 225000; b += db) {
            cells.emplace_back(a,b,0,0,-1);
            for (int i = 0; i < N; i++)
                for (int j = 0; j < i; j++)
                    for (int s = 0; s < 8; s++)
                        cells.emplace_back(a, b, i, j, s);
        }
    I initial=cells.size();
    for (int d = 0; d < levels; d++) {
        map<array<int, 2>, Anchor> coords;
        map<array<int, 2>, set<array<int, 3>>> tasks;
        vector<Cell> pending;
        for (auto [a, b, i, j, s] : cells) {
            Box cell(a, b, d);
            bool ok = false;
            I extent = cell.extent(i, j);
            for (int k = 0; k < 4; k++) {
                auto pt = cell.vertex(k);
                auto &u = coords.try_emplace(pt, pt[0], pt[1]).first->second;
                if ((u.z[i] - u.z[j]).square() <= up(extent, extent))
                    ok = true;
            }
            if (!ok)
                continue;
            pending.emplace_back(a, b, i, j, s);
            for (int k = 0; k < 4; k++) {
                auto pt = cell.vertex(k);
                if (!saved.count({pt[0], pt[1], i, j, s}))
                    tasks[pt].insert({i, j, s});
            }
        }
        using Task = pair<array<int, 2>, vector<array<int, 3>>>;
        vector<Task> jobs;
        int count = 0;
        for (auto &kv : tasks) {
            jobs.push_back({kv.first, {kv.second.begin(), kv.second.end()}});
            count += kv.second.size();
        }
        cout << "level " << d << " cells " << cells.size() << " pending " << pending.size()
             << " queries " << count << " jobs " << jobs.size() << endl;
        // Ordered vertex list and ordered edges, independent of thread count.
        vector<vector<Packet>> packets(jobs.size());
        vector<vector<Bound>> bounds(jobs.size());
        for (size_t k = 0; k < jobs.size(); k++) {
            size_t length = jobs[k].second.size();
            packets[k].resize(length);
            bounds[k].resize(length);
#ifndef PROPOSE
            stream.read(reinterpret_cast<char *>(packets[k].data()), length * sizeof(Packet));
            need(bool(stream), "missing packets");
#endif
        }
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 1)
#endif
        for (int k = 0; k < int(jobs.size()); k++) {
            auto [a, b] = jobs[k].first;
            const auto &u = coords.at({a, b});
            Trig tr;
            tr.init(u);
#ifdef PROPOSE
            auto search = make_unique<Search>(u,false);
            auto solver = make_unique<Solver>();
#endif
            for (size_t m = 0; m < jobs[k].second.size(); m++) {
                auto [i, j, sg] = jobs[k].second[m];
#ifdef PROPOSE
                if (sg<0){
                    auto global = make_unique<Search>(u,true);
                    packets[k][m] = global->find(*solver, i,j,sg);
                } else packets[k][m] = search->find(*solver, i, j, sg);
#endif
                Exact check{};
                bounds[k][m] = check.prove(u, tr, i, j, sg, packets[k][m]);
            }
        }
        for (size_t k = 0; k < jobs.size(); k++) {
#ifdef PROPOSE
            stream.write(reinterpret_cast<const char *>(packets[k].data()),
                         packets[k].size() * sizeof(Packet));
            need(bool(stream), "write");
#endif
            auto [a, b] = jobs[k].first;
            for (size_t m = 0; m < jobs[k].second.size(); m++) {
                auto [i, j, s] = jobs[k].second[m];
                saved.emplace(Key{a, b, i, j, s}, bounds[k][m]);
            }
        }
        vector<Cell> next;
        visited += cells.size();
        pruned += cells.size() - pending.size();
        for (auto [a, b, i, j, s] : pending) {
            Box cell(a, b, d);
            Bound l[4];
            I low = S;
            for (int k = 0; k < 4; k++) {
                auto [x, y] = cell.vertex(k);
                l[k] = saved.at(Key{x, y, i, j, s});
                low = min(low, l[k].lower);
            }
            I val = low - cell.error(l, i, j, s);

            I required = s<0 ? S*6/10000+1 : S*241/10000+1;
            if (val <= required) {
                for (int k = 0; k < 4; k++)
                    next.emplace_back(a + (k % 2) * cell.x / 2, b + (k / 2) * cell.y / 2, i, j, s);
            } else {
                if(s<0) distance=min(distance,val);
                else minimum = min(minimum, val);
                passed++;
            }
        }
        if (next.empty()) {
#ifndef PROPOSE
            need(stream.peek() == char_traits<char>::eof(), "trailing packets");
#endif
            need(3 * visited + initial == 4 * (pruned + passed) && passed > 0 &&
                     minimum > 241 * S / 10000 && distance > 6*S/10000,
                 "cover");
            cout << "PASS " << saved.size() << " " << visited << " " << pruned << " " << passed
                 << " " << minimum << " " << distance << endl;
            return 0;
        }
        cells.swap(next);
    }
    return 1;
}
