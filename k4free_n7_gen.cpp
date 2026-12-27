#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <queue>
#include <unordered_set>
#include <vector>

// Exact incremental S_7 canonical generator for all non-isomorphic K_4^(3)-free
// 3-uniform hypergraphs on [7] for m = 1..7, plus fast exact integer Dinic
// Picard min-cut screening at k = 7 (2^7 = 128 nodes).

static constexpr int N = 7;
static constexpr int NUM_TRIPLES = 35;  // C(7, 3)

struct Triple {
    uint8_t a, b, c;
    uint8_t vmask;
};

static std::array<Triple, NUM_TRIPLES> TRIPLES;
static std::array<std::array<std::array<int8_t, N>, N>, N> TRIPLE_IDX;
static std::array<uint64_t, 35> K4_MASKS;  // C(7, 4) = 35 quadruples

void init_tables() {
    for (auto &x : TRIPLE_IDX)
        for (auto &y : x)
            y.fill(-1);
    int idx = 0;
    for (uint8_t a = 0; a < N; ++a) {
        for (uint8_t b = a + 1; b < N; ++b) {
            for (uint8_t c = b + 1; c < N; ++c) {
                uint8_t vm = (1u << a) | (1u << b) | (1u << c);
                TRIPLES[idx] = {a, b, c, vm};
                TRIPLE_IDX[a][b][c] = idx;
                TRIPLE_IDX[a][c][b] = idx;
                TRIPLE_IDX[b][a][c] = idx;
                TRIPLE_IDX[b][c][a] = idx;
                TRIPLE_IDX[c][a][b] = idx;
                TRIPLE_IDX[c][b][a] = idx;
                ++idx;
            }
        }
    }
    int qidx = 0;
    for (int a = 0; a < N; ++a)
        for (int b = a + 1; b < N; ++b)
            for (int c = b + 1; c < N; ++c)
                for (int d = c + 1; d < N; ++d) {
                    uint64_t qm = 0;
                    qm |= (1ULL << TRIPLE_IDX[a][b][c]);
                    qm |= (1ULL << TRIPLE_IDX[a][b][d]);
                    qm |= (1ULL << TRIPLE_IDX[a][c][d]);
                    qm |= (1ULL << TRIPLE_IDX[b][c][d]);
                    K4_MASKS[qidx++] = qm;
                }
}

inline bool is_k4_free(uint64_t eb) {
    for (uint64_t qm : K4_MASKS) {
        if ((eb & qm) == qm) return false;
    }
    return true;
}

inline void extract_edges(uint64_t eb, int *edges, int &cnt) {
    cnt = 0;
    uint64_t tmp = eb;
    while (tmp) {
        int i = __builtin_ctzll(tmp);
        edges[cnt++] = i;
        tmp &= tmp - 1;
    }
}

// Exact S_7 canonical form using exact color-refinement partition (guaranteed
// isomorphism-invariant: equal graphs ALWAYS get identical partitions & min mask).
uint64_t canon_35(uint64_t eb) {
    int edges[16];
    int m = 0;
    extract_edges(eb, edges, m);

    std::array<uint8_t, N> deg{};
    std::array<std::array<uint8_t, N>, N> pd{};
    for (int k = 0; k < m; ++k) {
        const auto &t = TRIPLES[edges[k]];
        deg[t.a]++; deg[t.b]++; deg[t.c]++;
        pd[t.a][t.b]++; pd[t.b][t.a]++;
        pd[t.a][t.c]++; pd[t.c][t.a]++;
        pd[t.b][t.c]++; pd[t.c][t.b]++;
    }

    // Round 0 color: (deg[v], sorted pair degrees pd[v][u])
    std::array<uint32_t, N> col{};
    for (int v = 0; v < N; ++v) {
        std::array<uint8_t, N - 1> row{};
        int r = 0;
        for (int u = 0; u < N; ++u) if (u != v) row[r++] = pd[v][u];
        std::sort(row.begin(), row.end(), std::greater<uint8_t>());
        uint32_t c = deg[v];
        for (uint8_t x : row) c = (c << 4) | x;
        col[v] = c;
    }

    // 2 rounds of exact 1-WL color refinement using neighbor (col[u], pd[v][u])
    std::array<std::pair<uint32_t, std::array<uint64_t, N - 1>>, N> sig;
    for (int round = 0; round < 2; ++round) {
        for (int v = 0; v < N; ++v) {
            int r = 0;
            for (int u = 0; u < N; ++u) {
                if (u == v) continue;
                sig[v].second[r++] = (uint64_t(col[u]) << 8) | pd[v][u];
            }
            std::sort(sig[v].second.begin(), sig[v].second.end(), std::greater<uint64_t>());
            sig[v].first = col[v];
        }
        std::array<int, N> ord;
        std::iota(ord.begin(), ord.end(), 0);
        std::sort(ord.begin(), ord.end(), [&](int a, int b) { return sig[a] > sig[b]; });
        std::array<uint32_t, N> ncol{};
        uint32_t cid = 0;
        for (int i = 0; i < N; ++i) {
            if (i > 0 && sig[ord[i]] != sig[ord[i - 1]]) ++cid;
            ncol[ord[i]] = cid;
        }
        col = ncol;
        if (cid == N - 1) break;  // discrete!
    }

    // Order vertices by col ascending (0..cid)
    std::array<int, N> ord;
    std::iota(ord.begin(), ord.end(), 0);
    std::sort(ord.begin(), ord.end(), [&](int a, int b) { return col[a] < col[b]; });

    // Bucket boundaries
    std::vector<std::pair<int, int>> buckets;
    int s = 0;
    while (s < N) {
        int e = s;
        while (e < N && col[ord[e]] == col[ord[s]]) ++e;
        buckets.emplace_back(s, e);
        s = e;
    }

    // Enumerate permutations within each bucket, assigning ord[pos] -> pos
    // Wait: to guarantee canonical image, map the chosen vertex v_pos to label `pos`.
    uint64_t best = std::numeric_limits<uint64_t>::max();
    std::array<uint8_t, N> perm{};  // perm[old_v] = new_v

    auto eval_perm = [&]() {
        uint64_t nm = 0;
        for (int k = 0; k < m; ++k) {
            const auto &t = TRIPLES[edges[k]];
            nm |= (1ULL << TRIPLE_IDX[perm[t.a]][perm[t.b]][perm[t.c]]);
        }
        if (nm < best) best = nm;
    };

    // Recursively permute each bucket
    auto rec = [&](auto &&self, size_t bi) -> void {
        if (bi == buckets.size()) {
            eval_perm();
            return;
        }
        auto [l, r] = buckets[bi];
        if (r - l == 1) {
            perm[ord[l]] = uint8_t(l);
            self(self, bi + 1);
            return;
        }
        // Sort bucket slice for std::next_permutation
        std::sort(ord.begin() + l, ord.begin() + r);
        do {
            for (int p = l; p < r; ++p) perm[ord[p]] = uint8_t(p);
            self(self, bi + 1);
        } while (std::next_permutation(ord.begin() + l, ord.begin() + r));
    };

    rec(rec, 0);
    return best;
}

// Fast exact integer Dinic for k = 7 (128 nodes + S + T = 130 nodes)
struct Dinic {
    struct Edge {
        int to, rev;
        int64_t cap;
    };
    int n;
    std::vector<std::vector<Edge>> adj;
    std::vector<int> level, it;

    explicit Dinic(int n_) : n(n_), adj(n_), level(n_), it(n_) {}

    void add_edge(int u, int v, int64_t cap) {
        adj[u].push_back({v, (int)adj[v].size(), cap});
        adj[v].push_back({u, (int)adj[u].size() - 1, 0});
    }

    bool bfs(int s, int t) {
        level.assign(n, -1);
        std::queue<int> q;
        level[s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (const auto &e : adj[u]) {
                if (e.cap > 0 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q.push(e.to);
                }
            }
        }
        return level[t] >= 0;
    }

    int64_t dfs(int u, int t, int64_t f) {
        if (u == t || f == 0) return f;
        for (int &i = it[u]; i < (int)adj[u].size(); ++i) {
            Edge &e = adj[u][i];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                int64_t tr = dfs(e.to, t, std::min(f, e.cap));
                if (tr > 0) {
                    e.cap -= tr;
                    adj[e.to][e.rev].cap += tr;
                    return tr;
                }
            }
        }
        return 0;
    }

    int64_t max_flow(int s, int t) {
        int64_t flow = 0;
        const int64_t INF = (1LL << 60);
        while (bfs(s, t)) {
            it.assign(n, 0);
            while (int64_t p = dfs(s, t, INF)) flow += p;
        }
        return flow;
    }
};

// Returns min_{closed A} sum_{A in A} (2 * sum_{i in A} w_num[i] - W)
// where W = sum w_num[i] (so profit = W - 2*sum w_num[i] -> >=0 iff FC under w!)
int64_t picard_min_cut_int(uint64_t eb, const std::array<int64_t, N> &w_num) {
    int64_t W = 0;
    for (int i = 0; i < N; ++i) W += w_num[i];
    const int M = 1 << N;
    const int S = M, T = M + 1;
    Dinic d(M + 2);
    const int64_t INF = (1LL << 45);
    int64_t c_pos = 0;
    int edges[16], cnt = 0;
    extract_edges(eb, edges, cnt);
    uint8_t vmasks[16];
    for (int k = 0; k < cnt; ++k) vmasks[k] = TRIPLES[edges[k]].vmask;

    for (int mask = 0; mask < M; ++mask) {
        int64_t sw = 0;
        for (int i = 0; i < N; ++i) if ((mask >> i) & 1) sw += w_num[i];
        int64_t prof = W - 2 * sw;
        if (prof > 0) {
            d.add_edge(S, mask, prof);
            c_pos += prof;
        } else if (prof < 0) {
            d.add_edge(mask, T, -prof);
        }
        for (int k = 0; k < cnt; ++k) {
            int nxt = mask | vmasks[k];
            if (nxt != mask) d.add_edge(mask, nxt, INF);
        }
    }
    return d.max_flow(S, T) - c_pos;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_tables();

    std::vector<std::vector<uint64_t>> levels(9);
    levels[1].push_back(1ULL << 0);

    std::cout << "=== Exact K_4^(3)-free 3-Uniform Hypergraph Census on [7] (m = 1..8) ===\n";
    for (int m = 2; m <= 8; ++m) {
        auto tm = std::chrono::steady_clock::now();
        std::unordered_set<uint64_t> nxt;
        nxt.reserve(levels[m - 1].size() * 12 + 16);
        for (uint64_t eb : levels[m - 1]) {
            for (int i = 0; i < NUM_TRIPLES; ++i) {
                if ((eb >> i) & 1ULL) continue;
                uint64_t cand = eb | (1ULL << i);
                if (!is_k4_free(cand)) continue;
                nxt.insert(canon_35(cand));
            }
        }
        levels[m].assign(nxt.begin(), nxt.end());
        std::sort(levels[m].begin(), levels[m].end());

        size_t cnt_md1 = 0, cnt_md2 = 0, cnt_md1_nocommon = 0;
        size_t cnt_unif_fc = 0, cnt_deg_fc = 0, cnt_apex_fc = 0;
        std::vector<uint64_t> cand_exact;
        std::vector<std::pair<std::string, uint64_t>> fc_hits;

        std::array<int64_t, N> w_unif;
        w_unif.fill(1);

        for (uint64_t eb : levels[m]) {
            int edges[16], ec = 0;
            extract_edges(eb, edges, ec);
            std::array<int, N> deg{};
            for (int k = 0; k < ec; ++k) {
                const auto &t = TRIPLES[edges[k]];
                deg[t.a]++; deg[t.b]++; deg[t.c]++;
            }
            int mind = *std::min_element(deg.begin(), deg.end());
            int maxd = *std::max_element(deg.begin(), deg.end());
            if (mind >= 1) {
                ++cnt_md1;
                if (mind >= 2) ++cnt_md2;
                if (maxd < m) {
                    ++cnt_md1_nocommon;
                    if (m >= 6) {
                        int64_t mv_u = picard_min_cut_int(eb, w_unif);
                        if (mv_u >= 0) {
                            ++cnt_unif_fc;
                            fc_hits.emplace_back("unif", eb);
                        } else {
                            std::array<int64_t, N> w_deg;
                            for (int v = 0; v < N; ++v) w_deg[v] = deg[v];
                            int64_t mv_d = picard_min_cut_int(eb, w_deg);
                            if (mv_d >= 0) {
                                ++cnt_deg_fc;
                                fc_hits.emplace_back("deg", eb);
                            } else {
                                bool hit_apex = false;
                                if (m == 8) {
                                    for (int av = 0; av < N; ++av) {
                                        if (deg[av] != maxd) continue;
                                        std::array<int64_t, N> w_apex;
                                        w_apex.fill(1);
                                        w_apex[av] = 2;
                                        if (picard_min_cut_int(eb, w_apex) >= 0) {
                                            hit_apex = true;
                                            break;
                                        }
                                    }
                                }
                                if (hit_apex) {
                                    ++cnt_apex_fc;
                                    fc_hits.emplace_back("apex", eb);
                                } else {
                                    cand_exact.push_back(eb);
                                }
                            }
                        }
                    }
                }
            }
        }

        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - tm).count();
        std::cout << "  m=" << m
                  << ": total=" << levels[m].size()
                  << " | min_deg>=1: " << cnt_md1
                  << " | min_deg>=2: " << cnt_md2
                  << " | md>=1 & no_common: " << cnt_md1_nocommon;
        if (m >= 6) {
            std::cout << " | unif_FC=" << cnt_unif_fc
                      << " deg_FC=" << cnt_deg_fc
                      << " apex_FC=" << cnt_apex_fc
                      << " remaining=" << cand_exact.size();
        }
        std::cout << "  (" << dt << "s)\n";

        if (m == 6 || m == 7 || m == 8) {
            std::string fname = "results/n7_m" + std::to_string(m) + "_candidates.txt";
            std::ofstream ofs(fname);
            for (uint64_t eb : cand_exact) {
                int edges[16], ec = 0;
                extract_edges(eb, edges, ec);
                for (int k = 0; k < ec; ++k) {
                    if (k) ofs << ' ';
                    ofs << (int)TRIPLES[edges[k]].vmask;
                }
                ofs << '\n';
            }
            if (!fc_hits.empty()) {
                std::string ffname = "results/n7_m" + std::to_string(m) + "_fc.txt";
                std::ofstream ffs(ffname);
                for (const auto &[tag, eb] : fc_hits) {
                    ffs << tag;
                    int edges[16], ec = 0;
                    extract_edges(eb, edges, ec);
                    for (int k = 0; k < ec; ++k) ffs << ' ' << (int)TRIPLES[edges[k]].vmask;
                    ffs << '\n';
                }
            }
        }
    }
    double total_t = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Total elapsed: " << total_t << "s\n";
    return 0;
}
