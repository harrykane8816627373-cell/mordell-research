// Two builds: propose integer witnesses, or check externally supplied
// witnesses with integer arithmetic and reconstruct the entire cover.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
#include "edge_bounds.hpp"
#ifdef PROPOSE
#include "edge_search.hpp"
#endif
using Key = tuple<int, int, int, int, int>;
using Cell = tuple<int, int, int, int, int>;
constexpr int da = 40000, db = 25000;
int mate(int j) { return j < 8 ? (j + 4) % 8 : j < 22 ? 8 + (j - 8 + 7) % 14 : 45 - j; }
I up(I a, I b) {
    need(a >= 0 && b >= 0, "negative upper factor");
    return mul(a, b) + 1;
}
I num(I t) { return t * S / 1000 + 1; }
I rate[3][4] = {{136, 799, 341, 1443}, {77, 243, 187, 1725}, {227, 227, 227, 227}};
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
        I h = (up(num(1300), uu) + up(num(8000), vv)) / 2 + 1;
        cost = up(num(91), up(num(546), h) + up(h, h) + up(num(360), uu) + up(num(6250), vv));
    }
    array<int, 2> vertex(int k) { return {a + x * (k % 2), b + y * (k / 2)}; }
    I speed(int i, int j, int k) { return num(rate[group(i)][k] + rate[group(j)][k]); }
    I extent(int i, int j) {
        return num(668) + up(u, speed(i, j, 0)) + up(v, speed(i, j, 1)) + S / 1000000;
    }
    I error(Bound l[4], int i, int j) {
        I loss = cost;
        for (int term : {0, 2, 3}) {
            I c[4]{};
            for (int k = 0; k < 4; k++)
                c[k] = term == 3 ? l[k].mu : l[k].B[term];
            I m = max({abs(c[0]), abs(c[1]), abs(c[2]), abs(c[3])});
            I aa = max(abs(c[0] - c[1]), abs(c[2] - c[3]));
            I bb = max(abs(c[0] - c[2]), abs(c[1] - c[3]));
            if (term == 3) {
                I t = up(m, up(speed(i, j, 2), uu) + up(speed(i, j, 3), vv));
                t += up(aa, up(speed(i, j, 0), u)) + up(bb, up(speed(i, j, 1), v));
                loss += up(num(950), up(num(1040), t / 2 + 1));
            } else {
                I r = (term == 0 ? 0 : u) + v;
                I t = (up(bb, v) + (term == 0 ? 0 : up(aa, u))) / 2 + 1 +
                      up(m, up(up(r, r), r)) / 6 + 1;
                loss += up(num(term == 0 ? 6720 : 628), t);
            }
        }
        return loss;
    }
};
map<Key, Bound> saved;
int main(int argc, char **argv) {
    load();
    need(argc == 2, "packet file");
#ifdef PROPOSE
    setup();
    ofstream stream(argv[1], ios::binary);
#else
    ifstream stream(argv[1], ios::binary);
#endif
    need(bool(stream), "packet file");
    constexpr int levels = 4;
    I minimum = S;
    long long visited = 0, passed = 0, pruned = 0;
    vector<Cell> cells;

    for (int a = 0; a < 400000; a += da)
        for (int b = -250000; b < 250000; b += db) {
            for (int i = 0; i < N; i++)
                for (int j = 0; j < i; j++) {
                    int p = mate(i), q = mate(j);
                    if (p < q)
                        swap(p, q);
                    if (j >= 22 || make_pair(i, j) > make_pair(p, q))
                        continue;
                    for (int s : {-1, 1})
                        cells.emplace_back(a, b, i, j, s);
                }
        }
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
            auto search = make_unique<Search>(u);
            auto solver = make_unique<Solver>();
#endif
            for (size_t m = 0; m < jobs[k].second.size(); m++) {
                auto [i, j, sg] = jobs[k].second[m];
#ifdef PROPOSE
                packets[k][m] = search->find(*solver, i, j, sg);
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
            I val = low - cell.error(l, i, j);

            if (val <= 710 * S / 100000 + 1) {
                for (int k = 0; k < 4; k++)
                    next.emplace_back(a + (k % 2) * cell.x / 2, b + (k / 2) * cell.y / 2, i, j, s);
            } else {
                minimum = min(minimum, val);
                passed++;
            }
        }
        if (next.empty()) {
#ifndef PROPOSE
            need(stream.peek() == char_traits<char>::eof(), "trailing packets");
#endif
            need(3 * visited + 57200 == 4 * (pruned + passed) && passed > 0 &&
                     minimum > 710 * S / 100000,
                 "cover");
            cout << "PASS " << saved.size() << " " << visited << " " << pruned << " " << passed
                 << " " << minimum << endl;
            return 0;
        }
        cells.swap(next);
    }
    return 1;
}
