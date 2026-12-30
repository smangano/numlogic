// Seed scan for regular (compressible) escaping orbits of a 3-state scanner.
// Usage: seedscan CODE MODE LO HI TICKS THREADS OUT [LZCUT LZ2CUT [MERGEW TABLOG]]
//   MODE 0: every seed x in [LO, HI); a seed is skipped as soon as its orbit
//           falls below the seed (that orbit is covered from the smaller seed)
//           or returns to the seed, or enters any cycle within TICKS ticks
//           (found with one saved row, so memory stays constant).
//   MODE 2: as MODE 0 for maps whose orbits merge (1611, 20358): a seed is also
//           skipped when the first row of its orbit of width >= MERGEW was
//           already produced by an earlier seed (shared key table of
//           2^TABLOG entries, 8 bytes each; default 96 and 26 = 512 MB; the table lasts for one invocation,
//           so give the whole range in one call).
//   MODE 1: patterned seeds u v^k w (low bits first), index range [LO, HI) of
//           the enumeration in pat_seed(); no skipping below the seed.
// For every seed that survives TICKS ticks (or passes MAXBITS) it computes
//   gain  = final width - start width
//   per   = least exact period (<= 700) of the last half of the symbol
//           sequence, 0 if none
//   lz    = number of LZ78 phrases of the symbol sequence, per 1000 symbols
//   lz2   = number of LZ78 phrases of the last 1000 symbols (catches a late start)
// with symbol = (width change, two low bits).  Seeds with per > 0 or
// lz <= LZCUT or lz2 <= LZ2CUT or gain <= ticks/40 are written to OUT.  A histogram of lz and
// of gain per tick is printed at the end, so the cut can be judged.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <memory>
typedef uint64_t u64;
static const int NW = 34;          // words; MAXBITS below must leave 2 spare
static const int MAXBITS = 2000;
static uint8_t NXT[3][256], OUTB[3][256];
static void build(long code) {
  int nx[6], ob[6];
  for (int i = 0; i < 6; i++) { int v = code % 6; code /= 6; nx[i] = v / 2; ob[i] = v & 1; }
  for (int q = 0; q < 3; q++) for (int b = 0; b < 256; b++) {
    int s = q, o = 0;
    for (int i = 0; i < 8; i++) { int r = 2 * s + ((b >> i) & 1); o |= ob[r] << i; s = nx[r]; }
    NXT[q][b] = s; OUTB[q][b] = o;
  }
}
static inline int width(const u64 *w, int n) {
  for (int i = n - 1; i >= 0; i--) if (w[i]) return 64 * i + 64 - __builtin_clzll(w[i]);
  return 0;
}
// one tick in place; bl = bit length of x; returns new bit length
static inline int tick(u64 *w, int bl) {
  int nbytes = (bl + 2 + 7) / 8 + 1;          // covers bits 0 .. bl+1 and more
  int nwords = (nbytes + 7) / 8;
  uint8_t *p = (uint8_t *)w;
  int q = 0;
  for (int i = 0; i < nbytes; i++) { int b = p[i]; p[i] = OUTB[q][b]; q = NXT[q][b]; }
  // keep emissions 1 .. bl+1 only
  int top = bl + 2;                            // clear bits >= top
  for (int i = top / 64; i <= nwords && i < NW; i++) {
    if (i == top / 64) w[i] &= (top % 64) ? ((1ULL << (top % 64)) - 1) : 0; else w[i] = 0;
  }
  for (int i = 0; i < nwords; i++) w[i] = (w[i] >> 1) | (i + 1 < NW ? w[i + 1] << 63 : 0);
  return width(w, nwords + 1 < NW ? nwords + 1 : NW);
}
struct Res { int gain, per, lz, lz2, n; };
// MODE 2: shared set of 64-bit keys (lock-free, fixed size).  The key of a
// seed is a hash of the first row of its orbit that is at least MERGEW bits
// wide.  Two seeds with the same key have the same orbit from there on, so
// only the first one is measured.  When the table is 3/4 full nothing more is
// inserted (later seeds are all measured: slower, still sound).
static std::atomic<u64> *TAB = nullptr; static u64 TABMASK = 0; static int MERGEW = 0;
static std::atomic<u64> TABUSED(0);
// per-thread counters (summed at the end; nothing shared is written per seed)
static thread_local u64 T_MERGED = 0, T_CYCLE = 0, T_BELOW = 0;
static u64 NMERGED = 0, NCYCLE = 0, NBELOW = 0;
static inline u64 mix(u64 h, u64 v) { h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); h *= 0xff51afd7ed558ccdULL; h ^= h >> 33; return h; }
// returns true if the key was already present
static bool seen_before(const u64 *w, int bl) {
  u64 h = 0x243f6a8885a308d3ULL; int nw = (bl + 63) / 64;
  for (int i = 0; i < nw; i++) h = mix(h, w[i]);
  h = mix(h, (u64)bl); if (!h) h = 1;
  if (TABUSED.load(std::memory_order_relaxed) > (TABMASK + 1) / 4 * 3) return false;
  for (u64 i = h & TABMASK;; i = (i + 1) & TABMASK) {
    u64 cur = TAB[i].load(std::memory_order_relaxed);
    if (cur == h) return true;
    if (cur == 0) {
      if (TAB[i].compare_exchange_strong(cur, h)) { TABUSED.fetch_add(1, std::memory_order_relaxed); return false; }
      if (cur == h) return true;
    }
  }
}
// LZ78 phrase count.  The trie lives in a fixed per-thread open-addressing
// table (no allocation, no library call: every per-seed step must stay free
// of process-wide locks, see README "The restart of 28 December").
struct Trie { uint32_t key[8192]; uint16_t val[8192]; uint32_t stamp[8192]; uint32_t epoch = 0; };
static int lz78(const uint8_t *s, int n, Trie &tr) {
  if (++tr.epoch == 0) { memset(tr.stamp, 0, sizeof tr.stamp); tr.epoch = 1; }
  uint32_t node = 0, nodes = 1; int phrases = 0;
  for (int i = 0; i < n; i++) {
    uint32_t key = (node << 8) | s[i];
    uint32_t h = (key * 2654435761u) >> 19;
    for (;;) {
      if (tr.stamp[h] != tr.epoch) {
        tr.stamp[h] = tr.epoch; tr.key[h] = key; tr.val[h] = (uint16_t)nodes++; phrases++; node = 0; break;
      }
      if (tr.key[h] == key) { node = tr.val[h]; break; }
      h = (h + 1) & 8191;
    }
  }
  return phrases;
}
static int period(const uint8_t *s, int n) {
  int h = n / 2; const uint8_t *t = s + n - h;
  for (int p = 1; p <= 700 && 2 * p <= h; p++) {
    int ok = 1;
    for (int i = 0; i + p < h; i++) if (t[i] != t[i + p]) { ok = 0; break; }
    if (ok) return p;
  }
  return 0;
}
// returns 0 skipped, 1 measured
static int run(const u64 *seed, int sw, int ticks, int mode, Res &r, uint8_t *sym, Trie &tr) {
  u64 w[NW + 1]; memset(w, 0, sizeof w);
  int nw0 = (sw + 63) / 64; memcpy(w, seed, 8 * nw0);
  int bl = sw, n = 0, sbl = -1; u64 snap[NW + 1];
  int keyed = (mode == 2 && sw < MERGEW) ? 0 : 1;
  for (int t = 0; t < ticks; t++) {
    int nb = tick(w, bl);
    int d = nb - bl; if (d < -30) d = -30; if (d > 30) d = 30;
    sym[n++] = (uint8_t)(((d + 30) << 2) | (w[0] & 3));
    bl = nb;
    // cycle not through the seed (maps that are not one-to-one): Brent's
    // method, one saved row, refreshed at ticks 1, 2, 4, 8, ...
    if (bl == sbl && !memcmp(w, snap, 8 * ((bl + 63) / 64))) { T_CYCLE++; return 0; }
    if (keyed == 0 && bl >= MERGEW) { keyed = 1; if (seen_before(w, bl)) { T_MERGED++; return 0; } }
    if (((t + 1) & t) == 0) { sbl = bl; memcpy(snap, w, 8 * ((bl + 63) / 64)); }
    if (bl <= sw) {
      // compare with the seed
      int c = 0;
      for (int i = nw0 - 1; i >= 0 && !c; i--) c = (w[i] < seed[i]) ? -1 : (w[i] > seed[i]);
      if (bl < sw) c = -1;
      if (c == 0) { T_CYCLE++; return 0; }                 // cycle
      if (c < 0 && mode != 1) { T_BELOW++; return 0; }     // covered by a smaller seed
    }
    if (bl > MAXBITS) break;
  }
  r.n = n; r.gain = bl - sw; r.per = period(sym, n); r.lz = (int)(1000.0 * lz78(sym, n, tr) / n);
  r.lz2 = n >= 1000 ? lz78(sym + n - 1000, 1000, tr) : 1000;
  return 1;
}
// patterned seeds: index -> (u, v, k, w); lu<=6 bits, lv 1..12, lw 1..6 (top bit set), k in {12, 13}
static const int KS[2] = {12, 13};
static u64 pat_count() {
  u64 c = 0;
  for (int lu = 0; lu <= 6; lu++) for (int lv = 1; lv <= 12; lv++) for (int lw = 1; lw <= 6; lw++)
    c += (1ULL << lu) * (1ULL << lv) * (1ULL << (lw - 1)) * 2;
  return c;
}
// desc may be null: the text is built only for seeds that are reported
static int pat_seed(u64 idx, u64 *s, char *desc) {
  for (int lu = 0; lu <= 6; lu++) for (int lv = 1; lv <= 12; lv++) for (int lw = 1; lw <= 6; lw++) {
    u64 c = (1ULL << lu) * (1ULL << lv) * (1ULL << (lw - 1)) * 2;
    if (idx >= c) { idx -= c; continue; }
    int k = KS[idx & 1]; idx >>= 1;
    u64 u = idx & ((1ULL << lu) - 1); idx >>= lu;
    u64 v = idx & ((1ULL << lv) - 1); idx >>= lv;
    u64 wv = idx | (1ULL << (lw - 1));
    memset(s, 0, 8 * 4);
    int pos = 0;
    auto put = [&](u64 val, int len) { for (int i = 0; i < len; i++, pos++) if ((val >> i) & 1) s[pos / 64] |= 1ULL << (pos % 64); };
    put(u, lu); for (int j = 0; j < k; j++) put(v, lv); put(wv, lw);
    if (desc) sprintf(desc, "u=%llu/%d v=%llu/%d k=%d w=%llu/%d", (unsigned long long)u, lu, (unsigned long long)v, lv, k, (unsigned long long)wv, lw);
    return pos;
  }
  return 0;
}
int main(int argc, char **argv) {
  if (argc < 8) { fprintf(stderr, "usage: seedscan CODE MODE LO HI TICKS THREADS OUT [LZCUT LZ2CUT]\n"); return 2; }
  long code = atol(argv[1]); int mode = atoi(argv[2]);
  u64 lo = strtoull(argv[3], 0, 10), hi = strtoull(argv[4], 0, 10);
  int ticks = atoi(argv[5]), nt = atoi(argv[6]); int lzcut = argc > 8 ? atoi(argv[8]) : 0; int lz2cut = argc > 9 ? atoi(argv[9]) : 0;
  if (mode == 2) {
    MERGEW = argc > 10 ? atoi(argv[10]) : 96; int tl = argc > 11 ? atoi(argv[11]) : 26;
    TAB = new std::atomic<u64>[1ULL << tl]; TABMASK = (1ULL << tl) - 1;
    for (u64 i = 0; i <= TABMASK; i++) TAB[i].store(0, std::memory_order_relaxed);
  }
  if (mode == 1 && hi > pat_count()) hi = pat_count();
  build(code);
  FILE *out = fopen(argv[7], "a");
  std::atomic<u64> next(lo); std::mutex mu;
  std::vector<u64> hl(1001, 0), hl2(1001, 0), hg(64, 0); u64 measured = 0, flagged = 0;
  const u64 CH = 4096;
  auto work = [&]() {
    std::vector<uint8_t> sym(ticks + 1);
    std::unique_ptr<Trie> tr(new Trie()); memset(tr->stamp, 0, sizeof tr->stamp);
    std::vector<u64> ml(1001, 0), ml2(1001, 0), mg(64, 0); u64 mm = 0, mf = 0;
    for (;;) {
      u64 a = next.fetch_add(CH); if (a >= hi) break;
      u64 b = a + CH < hi ? a + CH : hi;
      for (u64 x = a; x < b; x++) {
        u64 s[4] = {0, 0, 0, 0}; char desc[96]; int sw;
        if (mode != 1) { if (!x) continue; s[0] = x; sw = 64 - __builtin_clzll(x); }
        else sw = pat_seed(x, s, nullptr);
        Res r;
        if (!run(s, sw, ticks, mode, r, sym.data(), *tr)) continue;
        mm++; ml[r.lz > 1000 ? 1000 : r.lz]++; ml2[r.lz2 > 1000 ? 1000 : r.lz2]++;
        int g = (int)(32.0 * r.gain / r.n) + 16; mg[g < 0 ? 0 : g > 63 ? 63 : g]++;
        if (r.per > 0 || r.lz <= lzcut || r.lz2 <= lz2cut || r.gain * 40 <= r.n) {
          mf++;
          if (mode != 1) sprintf(desc, "x=%llu", (unsigned long long)x); else pat_seed(x, s, desc);
          std::lock_guard<std::mutex> l(mu);
          fprintf(out, "%ld %s n=%d gain=%d per=%d lz=%d lz2=%d\n", code, desc, r.n, r.gain, r.per, r.lz, r.lz2); fflush(out);
        }
      }
    }
    std::lock_guard<std::mutex> l(mu);
    measured += mm; flagged += mf; NMERGED += T_MERGED; NCYCLE += T_CYCLE; NBELOW += T_BELOW;
    for (int i = 0; i <= 1000; i++) { hl[i] += ml[i]; hl2[i] += ml2[i]; }
    for (int i = 0; i < 64; i++) hg[i] += mg[i];
  };
  std::vector<std::thread> th; for (int i = 0; i < nt; i++) th.emplace_back(work);
  for (auto &t : th) t.join();
  printf("done code %ld mode %d range [%llu,%llu) ticks %d measured %llu flagged %llu\n", code, mode,
         (unsigned long long)lo, (unsigned long long)hi, ticks, (unsigned long long)measured, (unsigned long long)flagged);
  printf("skipped: fell below the seed %llu, cycle %llu, same orbit as an earlier seed %llu; keys stored %llu of %llu\n",
         (unsigned long long)NBELOW, (unsigned long long)NCYCLE, (unsigned long long)NMERGED,
         (unsigned long long)TABUSED.load(), (unsigned long long)(TABMASK ? TABMASK + 1 : 0));
  printf("lz per 1000 symbols (value:count):");
  for (int i = 0; i <= 1000; i++) if (hl[i]) printf(" %d:%llu", i, (unsigned long long)hl[i]);
  printf("\nlz2 of the last 1000 symbols (value:count):");
  for (int i = 0; i <= 1000; i++) if (hl2[i]) printf(" %d:%llu", i, (unsigned long long)hl2[i]);
  printf("\ngain per tick in 1/32 (value:count):");
  for (int i = 0; i < 64; i++) if (hg[i]) printf(" %d:%llu", i - 16, (unsigned long long)hg[i]);
  printf("\n"); fclose(out); return 0;
}
