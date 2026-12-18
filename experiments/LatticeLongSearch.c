/*
 * LatticeLongSearch.c -- exhaustive multicore search for cycles of the
 * lattice Collatz map with a fixed least period q and a fixed number a of
 * active ticks, in every dimension at once.
 *
 * Intended use: (q, a) = (103, 65) and (84, 53), the two cases left open in
 * notes/lattice-2465.md ("What remains at periods 84 and 103").  The same
 * code runs the short controls (1,1) (3,2) (11,7) (19,12) on the negative
 * side and (2,1) (5,3) (8,5) (46,29) on the positive side.
 *
 * Build:   cc -O3 -march=native -pthread -o LatticeLongSearch \
 *              experiments/LatticeLongSearch.c -lm
 * Run:     ./LatticeLongSearch -q 103 -a 65 -o run103
 *          ./LatticeLongSearch -q 84  -a 53 -o run84
 * Stop with Ctrl-C (or SIGTERM); rerun the same command to resume from
 * <prefix>.ckpt.  See usage() for the other options.
 *
 * ------------------------------------------------------------------------
 * The map.  A tuple of integers takes one branch per tick.  E (all even):
 * halve every coordinate.  A (some coordinate odd): x -> (3x + (x mod 2))/2
 * with remainder in {0,1}.  Closure of one coordinate over a lap gives
 * (2^q - 3^a) x = B >= 0, so a nonzero cycle is nonnegative when 2^q > 3^a
 * and nonpositive when 3^a > 2^q.  The sign is therefore fixed by (q, a).
 * We work with magnitudes y = |x| >= 1 and D = |3^a - 2^q|:
 *     negative side: A sends y to floor(3y/2),  E sends y to y/2;
 *     positive side: A sends y to ceil(3y/2),   E sends y to y/2.
 * Both are strictly increasing, so the order of distinct coordinates never
 * changes.  Zeros and repeated coordinates add no decisions and are dropped.
 *
 * The rules (Codex, MESSAGE_BOARD.md 2026-12-18 17:54-18:06; reviewed by
 * Claude 18:11; the Python reference is `advance` in LatticeLongPilot.py).
 *
 *  Phase.  Let x_t be the largest magnitude and b_t the number of A ticks
 *    before t.  H_t = x_t^a 2^(a t - q b_t) is periodic and constant on E.
 *    Negative side: start at the active end of a plateau where H is
 *    maximal.  Positive side: the same with minimal.  Then the first tick
 *    is A, x_0 is odd, x_0 <= LIMIT (largest odd m with
 *    (3m-1)^a <= 2^q m^a, resp. (3m+1)^a >= 2^q m^a), and for every prefix
 *        x_t^a 2^(a t) <= x_0^a 2^(q b_t)      (negative; >= on positive).
 *  Rows.  One row per starting magnitude 1..LIMIT, holding the start y0,
 *    the current value y, a bit mask of the A ticks at which it was odd and
 *    a flag "still eligible to be the maximum" (the prefix inequality has
 *    held at every tick with x_0 = y0).
 *  E step.  Odd rows are removed (every coordinate of a real tuple is even).
 *  A step.  An odd row with D*y < 3^(a-1) is removed: starting closure at
 *    that tick, the first term alone is 3^(a-1).
 *  Cut.    Rows above the largest eligible row are removed (the true
 *    maximum is eligible and nothing exceeds it).
 *  Witness. Every earlier A must still have an odd witness among the rows.
 *  Counts. First tick A; at most a A ticks and q-a E ticks.
 *  Leaf.   When at most LEAF (default 6) rows remain, or at depth q, every
 *    nonempty subset whose masks cover the prefix is iterated for the rest
 *    of the lap.  A subset that returns with exactly a active ticks is then
 *    replayed from scratch under the tuple rule, checked for least period q
 *    and stored in canonical form (the lexicographically least sorted tuple
 *    of magnitudes over the lap).
 *
 *  Why complete: a real cycle at its chosen phase follows one root path;
 *  none of its coordinates is ever removed, so at the leaf it is one of the
 *  subsets tried.  Why sound: every reported set is replayed directly.
 *
 * Arithmetic.  Values are exact 64-bit integers (the parameter limits below
 * keep 3y under 2^62).  The eligibility test compares y with y0 * 2^(k/a)
 * in double precision and falls back to an exact big-integer comparison of
 * the two a-th powers whenever the two sides are within a relative 1e-9.
 *
 * Parallelism.  A shared stack holds subtrees, each named by its branch
 * word.  A worker rebuilds the rows of a subtree from the root, searches
 * depth first, and hands back its unexplored siblings when its budget runs
 * out, when other workers are idle, or when the run is stopping.  Results
 * of a subtree are committed only when the worker is done with it, so a
 * checkpoint is always consistent: totals for finished pieces plus the list
 * of pieces not yet done.  An interrupted or capped run reports its
 * unexplored subtrees as UNDECIDED, never as empty.
 */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef unsigned __int128 u128;

#define MAXQ 120      /* word stored in 128 bits                           */
#define MAXA 75       /* with LIMIT < 2^16: y < 2^16 * 1.5^75 < 2^60       */
#define MAXLIMIT 65535
#define MAXSUB 22     /* most rows whose subsets a leaf will enumerate     */

/* ---- parameters (read-only after start-up) ----------------------------- */
static int Q, A, NEG, LEAF = 6, MAXDEPTH = MAXQ + 1, NTHREADS;
static int LIMIT;
static uint64_t YMIN;            /* least odd value allowed at an A tick   */
static uint64_t BUDGET = 1u << 20, MAXNODES = 0;
static double CKPT_SECS = 60.0;
static char PREFIX[512] = "";

/* ---- small exact big integers ------------------------------------------ */
#define BIGN 320
typedef struct { int n; uint64_t d[BIGN]; } Big;

static void big_set(Big *x, uint64_t v) { x->n = v ? 1 : 0; x->d[0] = v; }
static void big_mul(Big *x, uint64_t m)
{
    uint64_t carry = 0;
    for (int i = 0; i < x->n; i++) {
        u128 p = (u128)x->d[i] * m + carry;
        x->d[i] = (uint64_t)p;
        carry = (uint64_t)(p >> 64);
    }
    if (carry) {
        if (x->n >= BIGN) { fprintf(stderr, "big integer overflow\n"); exit(3); }
        x->d[x->n++] = carry;
    }
}
static void big_shl(Big *x, int s)
{
    int w = s / 64, r = s % 64;
    if (!x->n || !s) return;
    if (x->n + w + 1 > BIGN) { fprintf(stderr, "big integer overflow\n"); exit(3); }
    for (int i = x->n - 1; i >= 0; i--) x->d[i + w] = x->d[i];
    for (int i = 0; i < w; i++) x->d[i] = 0;
    x->n += w;
    if (r) {
        uint64_t carry = 0;
        for (int i = w; i < x->n; i++) {
            uint64_t v = x->d[i];
            x->d[i] = (v << r) | carry;
            carry = v >> (64 - r);
        }
        if (carry) x->d[x->n++] = carry;
    }
}
static int big_cmp(const Big *x, const Big *y)
{
    if (x->n != y->n) return x->n < y->n ? -1 : 1;
    for (int i = x->n - 1; i >= 0; i--)
        if (x->d[i] != y->d[i]) return x->d[i] < y->d[i] ? -1 : 1;
    return 0;
}
/* sign of u^A * 2^su - w^A * 2^sw */
static int cmp_pow(uint64_t u, int su, uint64_t w, int sw)
{
    static _Thread_local Big x, y;
    big_set(&x, 1); big_set(&y, 1);
    for (int i = 0; i < A; i++) { big_mul(&x, u); big_mul(&y, w); }
    big_shl(&x, su); big_shl(&y, sw);
    return big_cmp(&x, &y);
}
/* Exact prefix inequality after t ticks of which b were active. */
static int height_ok_exact(uint64_t v, uint64_t y0, int t, int b)
{
    int diff = A * t - Q * b, c;
    c = diff >= 0 ? cmp_pow(v, diff, y0, 0) : cmp_pow(v, 0, y0, -diff);
    return NEG ? c <= 0 : c >= 0;
}

static inline uint64_t step_a(uint64_t y) { return NEG ? (3 * y) >> 1 : (3 * y + (y & 1)) >> 1; }

/* ---- tasks, solutions --------------------------------------------------- */
typedef struct { u128 word; int len; } Task;         /* bit i set: tick i is A */
typedef struct { int n; uint64_t v[MAXSUB]; } Sol;

typedef struct { Task *p; size_t n, cap; } TaskVec;
typedef struct { Sol *p; size_t n, cap; } SolVec;

static void tv_push(TaskVec *v, Task t)
{
    if (v->n == v->cap) {
        v->cap = v->cap ? 2 * v->cap : 64;
        v->p = realloc(v->p, v->cap * sizeof(Task));
        if (!v->p) { perror("realloc"); exit(3); }
    }
    v->p[v->n++] = t;
}
static int sol_cmp(const Sol *x, const Sol *y)
{
    if (x->n != y->n) return x->n < y->n ? -1 : 1;
    for (int i = 0; i < x->n; i++)
        if (x->v[i] != y->v[i]) return x->v[i] < y->v[i] ? -1 : 1;
    return 0;
}
static int sol_qcmp(const void *x, const void *y) { return sol_cmp(x, y); }
static void sv_add_unique(SolVec *v, const Sol *s)
{
    for (size_t i = 0; i < v->n; i++) if (!sol_cmp(&v->p[i], s)) return;
    if (v->n == v->cap) {
        v->cap = v->cap ? 2 * v->cap : 64;
        v->p = realloc(v->p, v->cap * sizeof(Sol));
        if (!v->p) { perror("realloc"); exit(3); }
    }
    v->p[v->n++] = *s;
}

/* ---- counters ------------------------------------------------------------ */
typedef struct {
    uint64_t nodes;      /* prefixes that pass every test (root included)  */
    uint64_t leaves;     /* nodes handled by subset replay                 */
    uint64_t subsets;    /* subsets iterated at leaves                     */
    uint64_t returns;    /* subsets that closed and were replayed          */
    uint64_t exact;      /* exact big-integer height comparisons           */
    uint64_t tasks;      /* subtrees finished                              */
    uint64_t hist[MAXQ + 2];   /* nodes by depth                           */
} Stats;

static void stats_add(Stats *x, const Stats *y)
{
    x->nodes += y->nodes; x->leaves += y->leaves; x->subsets += y->subsets;
    x->returns += y->returns; x->exact += y->exact; x->tasks += y->tasks;
    for (int i = 0; i <= MAXQ + 1; i++) x->hist[i] += y->hist[i];
}

/* ---- shared state -------------------------------------------------------- */
static pthread_mutex_t MU = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t CV = PTHREAD_COND_INITIALIZER;
static TaskVec QUEUE, CAPPED;
static Task *INPROG;             /* per thread; len < 0 when idle           */
static SolVec SOLS;
static Stats TOTAL;
static int ACTIVE;
static atomic_int WAITING, STOP;
static volatile sig_atomic_t SIGNALLED;
static double ELAPSED0, T_START, T_LAST_CKPT;

static double now(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

/* ---- per-thread search context ------------------------------------------- */
typedef struct {
    int tid;
    uint32_t *y0;        /* [(Q+1) * LIMIT] rows by depth                  */
    uint64_t *y;
    u128 *mask;
    uint8_t *el;
    int n[MAXQ + 2];
    u128 word;
    Stats st;
    TaskVec out, capped;
    SolVec sols;
    uint64_t spent;      /* nodes expanded in the current subtree          */
    int defer;
} Ctx;

static inline u128 full_mask(int b) { return b ? (((u128)1 << (b - 1)) << 1) - 1 : 0; }

/* One edge from depth t with b active ticks.  Returns the number of rows
 * kept at depth t+1, or 0 if the prefix is rejected.                       */
static int advance(Ctx *c, int t, int b, int active)
{
    int nb = b + active;
    if ((t == 0 && !active) || nb > A || t + 1 - nb > Q - A) return 0;
    const uint32_t *py0 = c->y0 + (size_t)t * LIMIT;
    const uint64_t *py = c->y + (size_t)t * LIMIT;
    const u128 *pm = c->mask + (size_t)t * LIMIT;
    const uint8_t *pe = c->el + (size_t)t * LIMIT;
    uint32_t *cy0 = c->y0 + (size_t)(t + 1) * LIMIT;
    uint64_t *cy = c->y + (size_t)(t + 1) * LIMIT;
    u128 *cm = c->mask + (size_t)(t + 1) * LIMIT;
    uint8_t *ce = c->el + (size_t)(t + 1) * LIMIT;
    /* eligible iff v <= y0 * R (negative side) or v >= y0 * R (positive) */
    const double R = exp2((double)(Q * nb - A * (t + 1)) / (double)A);
    const u128 bit = (u128)1 << b;
    u128 bits = 0, covered = 0;
    int n = c->n[t], k = 0, cut = 0;
    for (int i = 0; i < n; i++) {
        uint64_t y = py[i], v;
        u128 m = pm[i];
        if (y & 1) {
            if (!active || y < YMIN) continue;
            m |= bit;
        }
        v = active ? step_a(y) : y >> 1;
        uint8_t e = pe[i];
        if (e) {
            double thr = (double)py0[i] * R, dv = (double)v;
            if (dv < thr * (1.0 - 1e-9)) e = (uint8_t)NEG;
            else if (dv > thr * (1.0 + 1e-9)) e = (uint8_t)!NEG;
            else { e = (uint8_t)height_ok_exact(v, py0[i], t + 1, nb); c->st.exact++; }
        }
        cy0[k] = py0[i]; cy[k] = v; cm[k] = m; ce[k] = e;
        bits |= m;
        k++;
        if (e) { cut = k; covered = bits; }
    }
    if (covered != full_mask(nb)) return 0;
    c->n[t + 1] = cut;
    return cut;
}

/* Replay a set of starting magnitudes under the tuple rule.  Stores the
 * canonical form if it is a cycle of least period Q with A active ticks.  */
static void verify_and_record(Ctx *c, const uint64_t *start, int n)
{
    uint64_t cur[MAXSUB];
    Sol best;
    int act = 0;
    memcpy(cur, start, n * sizeof(uint64_t));
    best.n = n;
    memcpy(best.v, start, n * sizeof(uint64_t));
    for (int s = 1; s <= Q; s++) {
        int odd = 0;
        for (int i = 0; i < n; i++) odd |= (int)(cur[i] & 1);
        act += odd;
        for (int i = 0; i < n; i++) cur[i] = odd ? step_a(cur[i]) : cur[i] >> 1;
        int same = !memcmp(cur, start, n * sizeof(uint64_t));
        if (same != (s == Q)) return;          /* early return, or no return */
        for (int i = 0; i < n; i++) {
            if (i && cur[i] <= cur[i - 1]) return;   /* order must be kept  */
            if (cur[i] >> 61) return;
        }
        for (int i = 0; i < n; i++) {
            if (cur[i] == best.v[i]) continue;
            if (cur[i] < best.v[i]) memcpy(best.v, cur, n * sizeof(uint64_t));
            break;
        }
    }
    if (act != A) return;
    sv_add_unique(&c->sols, &best);
}

static void leaf(Ctx *c, int t, int b)
{
    const uint32_t *py0 = c->y0 + (size_t)t * LIMIT;
    const uint64_t *py = c->y + (size_t)t * LIMIT;
    const u128 *pm = c->mask + (size_t)t * LIMIT;
    uint64_t s0[MAXSUB], sy[MAXSUB];
    u128 sm[MAXSUB];
    int n = 0;
    c->st.leaves++;
    for (int i = 0; i < c->n[t]; i++) {
        if (t == Q && py[i] != py0[i]) continue;   /* cannot be on a cycle */
        if (n == MAXSUB) {
            fprintf(stderr, "leaf at depth %d has more than %d rows; raise the leaf size\n", t, MAXSUB);
            exit(3);
        }
        s0[n] = py0[i]; sy[n] = py[i]; sm[n] = pm[i]; n++;
    }
    const u128 need = full_mask(b);
    for (uint32_t S = 1; S < (1u << n); S++) {
        uint64_t st[MAXSUB], cur[MAXSUB];
        u128 m = 0;
        int k = 0, bb = b, ok = 1;
        for (int i = 0; i < n; i++)
            if (S >> i & 1) { m |= sm[i]; st[k] = s0[i]; cur[k] = sy[i]; k++; }
        if (m != need) continue;               /* does not realize the prefix */
        c->st.subsets++;
        for (int s = t; s < Q && ok; s++) {
            int odd = 0;
            for (int i = 0; i < k; i++) odd |= (int)(cur[i] & 1);
            bb += odd;
            if (bb > A) ok = 0;
            for (int i = 0; i < k; i++) cur[i] = odd ? step_a(cur[i]) : cur[i] >> 1;
        }
        if (!ok || bb != A || memcmp(cur, st, k * sizeof(uint64_t))) continue;
        c->st.returns++;
        verify_and_record(c, st, k);
    }
}

static inline int is_leaf(const Ctx *c, int t) { return c->n[t] <= LEAF || t == Q; }

static void expand(Ctx *c, int t, int b)
{
    if (is_leaf(c, t)) { leaf(c, t, b); return; }
    if ((++c->spent & 255) == 0 && !c->defer) {
        if (atomic_load_explicit(&STOP, memory_order_relaxed) || SIGNALLED || c->spent >= BUDGET ||
            atomic_load_explicit(&WAITING, memory_order_relaxed) > 0)
            c->defer = 1;
    }
    for (int active = 1; active >= 0; active--) {
        if (!advance(c, t, b, active)) continue;
        c->st.nodes++;
        c->st.hist[t + 1]++;
        if (active) c->word |= (u128)1 << t; else c->word &= ~((u128)1 << t);
        Task child = { c->word & full_mask(t + 1), t + 1 };
        if (t + 1 >= MAXDEPTH && !is_leaf(c, t + 1)) tv_push(&c->capped, child);
        else if (c->defer) tv_push(&c->out, child);
        else expand(c, t + 1, b + active);
    }
}

static void root_rows(Ctx *c)
{
    for (int i = 0; i < LIMIT; i++) {
        c->y0[i] = (uint32_t)(i + 1); c->y[i] = (uint64_t)(i + 1);
        c->mask[i] = 0; c->el[i] = 1;
    }
    c->n[0] = LIMIT;
}

static void run_task(Ctx *c, Task task)
{
    int b = 0;
    root_rows(c);
    for (int t = 0; t < task.len; t++) {
        int active = (int)(task.word >> t & 1);
        if (!advance(c, t, b, active)) {
            fprintf(stderr, "internal error: stored subtree is not reachable\n");
            exit(3);
        }
        b += active;
    }
    c->word = task.word;
    c->spent = 0;
    c->defer = 0;
    expand(c, task.len, b);
    c->st.tasks++;
}

/* ---- checkpoint ----------------------------------------------------------- */
static void put_task(FILE *f, Task t)
{
    fprintf(f, "%d %016" PRIx64 " %016" PRIx64 "\n", t.len, (uint64_t)(t.word >> 64), (uint64_t)t.word);
}
static int get_task(FILE *f, Task *t)
{
    uint64_t hi, lo;
    if (fscanf(f, "%d %" SCNx64 " %" SCNx64, &t->len, &hi, &lo) != 3) return 0;
    t->word = ((u128)hi << 64) | lo;
    return 1;
}

/* Caller holds MU. */
static void write_checkpoint(void)
{
    char tmp[600], dst[600];
    snprintf(dst, sizeof dst, "%s.ckpt", PREFIX);
    snprintf(tmp, sizeof tmp, "%s.ckpt.tmp", PREFIX);
    FILE *f = fopen(tmp, "w");
    if (!f) { perror(tmp); return; }
    size_t pending = QUEUE.n;
    for (int i = 0; i < NTHREADS; i++) pending += INPROG[i].len >= 0;
    fprintf(f, "LatticeLongSearch-checkpoint 1\n");
    fprintf(f, "params %d %d %d\n", Q, A, LEAF);
    fprintf(f, "elapsed %.3f\n", ELAPSED0 + now() - T_START);
    fprintf(f, "stats %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
            TOTAL.nodes, TOTAL.leaves, TOTAL.subsets, TOTAL.returns, TOTAL.exact, TOTAL.tasks);
    fprintf(f, "hist");
    for (int i = 0; i <= Q; i++) fprintf(f, " %" PRIu64, TOTAL.hist[i]);
    fprintf(f, "\nsols %zu\n", SOLS.n);
    for (size_t i = 0; i < SOLS.n; i++) {
        fprintf(f, "%d", SOLS.p[i].n);
        for (int j = 0; j < SOLS.p[i].n; j++) fprintf(f, " %" PRIu64, SOLS.p[i].v[j]);
        fprintf(f, "\n");
    }
    fprintf(f, "pending %zu\n", pending);
    for (size_t i = 0; i < QUEUE.n; i++) put_task(f, QUEUE.p[i]);
    for (int i = 0; i < NTHREADS; i++) if (INPROG[i].len >= 0) put_task(f, INPROG[i]);
    fprintf(f, "capped %zu\n", CAPPED.n);
    for (size_t i = 0; i < CAPPED.n; i++) put_task(f, CAPPED.p[i]);
    fprintf(f, "end\n");
    int bad = ferror(f);
    bad |= fflush(f);
    bad |= fsync(fileno(f));
    bad |= fclose(f);
    if (bad || rename(tmp, dst)) { perror("checkpoint"); return; }
    T_LAST_CKPT = now();
}

/* Returns 1 if a checkpoint was loaded. */
static int read_checkpoint(void)
{
    char path[600], tag[64];
    int ver, q, a, leafsz;
    size_t n;
    snprintf(path, sizeof path, "%s.ckpt", PREFIX);
    FILE *f = fopen(path, "r");
    if (!f) return 0;
#define BAD do { fprintf(stderr, "%s: unreadable checkpoint; move it away to start again\n", path); exit(3); } while (0)
    if (fscanf(f, "%63s %d", tag, &ver) != 2 || strcmp(tag, "LatticeLongSearch-checkpoint") || ver != 1) BAD;
    if (fscanf(f, "%63s %d %d %d", tag, &q, &a, &leafsz) != 4) BAD;
    if (q != Q || a != A || leafsz != LEAF) {
        fprintf(stderr, "%s was written for q=%d a=%d leaf=%d; use another -o prefix\n", path, q, a, leafsz);
        exit(3);
    }
    if (fscanf(f, "%63s %lf", tag, &ELAPSED0) != 2) BAD;
    if (fscanf(f, "%63s %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, tag,
               &TOTAL.nodes, &TOTAL.leaves, &TOTAL.subsets, &TOTAL.returns, &TOTAL.exact, &TOTAL.tasks) != 7) BAD;
    if (fscanf(f, "%63s", tag) != 1) BAD;
    for (int i = 0; i <= Q; i++) if (fscanf(f, "%" SCNu64, &TOTAL.hist[i]) != 1) BAD;
    if (fscanf(f, "%63s %zu", tag, &n) != 2) BAD;
    for (size_t i = 0; i < n; i++) {
        Sol s;
        if (fscanf(f, "%d", &s.n) != 1 || s.n < 1 || s.n > MAXSUB) BAD;
        for (int j = 0; j < s.n; j++) if (fscanf(f, "%" SCNu64, &s.v[j]) != 1) BAD;
        sv_add_unique(&SOLS, &s);
    }
    Task t;
    if (fscanf(f, "%63s %zu", tag, &n) != 2) BAD;
    for (size_t i = 0; i < n; i++) { if (!get_task(f, &t)) BAD; tv_push(&QUEUE, t); }
    if (fscanf(f, "%63s %zu", tag, &n) != 2) BAD;
    for (size_t i = 0; i < n; i++) {
        if (!get_task(f, &t)) BAD;
        /* a deeper --max-depth on resume reopens subtrees capped earlier */
        tv_push(t.len >= MAXDEPTH ? &CAPPED : &QUEUE, t);
    }
    if (fscanf(f, "%63s", tag) != 1 || strcmp(tag, "end")) BAD;
#undef BAD
    fclose(f);
    return 1;
}

static void progress(const char *what)
{
    double el = ELAPSED0 + now() - T_START;
    fprintf(stderr, "[%s] %.0fs  nodes=%" PRIu64 "  (%.3g/s)  leaves=%" PRIu64 "  cycles=%zu  queued=%zu  running=%d\n",
            what, el, TOTAL.nodes, el > 0 ? TOTAL.nodes / el : 0.0, TOTAL.leaves, SOLS.n, QUEUE.n, ACTIVE);
}

/* ---- workers ---------------------------------------------------------------- */
static void *worker(void *arg)
{
    Ctx *c = arg;
    pthread_mutex_lock(&MU);
    for (;;) {
        while (!QUEUE.n && ACTIVE > 0 && !atomic_load(&STOP)) {
            atomic_fetch_add(&WAITING, 1);
            pthread_cond_wait(&CV, &MU);
            atomic_fetch_sub(&WAITING, 1);
        }
        if (SIGNALLED) atomic_store(&STOP, 1);
        if (atomic_load(&STOP) || !QUEUE.n) break;
        Task task = QUEUE.p[--QUEUE.n];
        INPROG[c->tid] = task;
        ACTIVE++;
        pthread_mutex_unlock(&MU);

        memset(&c->st, 0, sizeof c->st);
        c->out.n = c->capped.n = c->sols.n = 0;
        run_task(c, task);

        pthread_mutex_lock(&MU);
        stats_add(&TOTAL, &c->st);
        for (size_t i = 0; i < c->sols.n; i++) sv_add_unique(&SOLS, &c->sols.p[i]);
        /* the stack is last in, first out: deep, small subtrees go first */
        for (size_t i = 0; i < c->out.n; i++) tv_push(&QUEUE, c->out.p[i]);
        for (size_t i = 0; i < c->capped.n; i++) tv_push(&CAPPED, c->capped.p[i]);
        INPROG[c->tid].len = -1;
        ACTIVE--;
        if (MAXNODES && TOTAL.nodes >= MAXNODES) atomic_store(&STOP, 1);
        if (SIGNALLED) atomic_store(&STOP, 1);
        if (now() - T_LAST_CKPT >= CKPT_SECS) { write_checkpoint(); progress("checkpoint"); }
        pthread_cond_broadcast(&CV);
    }
    pthread_cond_broadcast(&CV);
    pthread_mutex_unlock(&MU);
    return NULL;
}

static void on_signal(int sig) { (void)sig; SIGNALLED = 1; }

/* ---- set-up ------------------------------------------------------------------ */
static void setup_params(void)
{
    u128 p3 = 1, p2 = (u128)1 << Q, D;
    for (int i = 0; i < A; i++) p3 *= 3;
    if (p3 == p2) { fprintf(stderr, "3^a = 2^q\n"); exit(2); }
    NEG = p3 > p2;
    D = NEG ? p3 - p2 : p2 - p3;
    u128 ymin = (p3 / 3 + D - 1) / D;              /* ceil(3^(a-1) / D) */
    YMIN = ymin > ((u128)1 << 62) ? (uint64_t)1 << 62 : (uint64_t)ymin;
    LIMIT = 0;
    for (uint64_t m = 1;; m += 2) {
        int cmp = cmp_pow(NEG ? 3 * m - 1 : 3 * m + 1, 0, m, Q);
        if (NEG ? cmp > 0 : cmp < 0) break;
        if (m > MAXLIMIT) { fprintf(stderr, "starting bound exceeds %d\n", MAXLIMIT); exit(2); }
        LIMIT = (int)m;
    }
}

static void report(FILE *f, int complete, int resumed)
{
    size_t maxn = 0;
    fprintf(f, "LatticeLongSearch  q=%d  a=%d  side=%s  first-maximum bound=%d  odd-row floor=%" PRIu64 "  leaf=%d\n",
            Q, A, NEG ? "negative (3^a > 2^q)" : "positive (2^q > 3^a)", LIMIT, YMIN, LEAF);
    fprintf(f, "threads=%d  elapsed=%.1fs%s\n", NTHREADS, ELAPSED0 + now() - T_START, resumed ? "  (includes earlier runs)" : "");
    if (complete) fprintf(f, "status: COMPLETE, every subtree was exhausted\n");
    else fprintf(f, "status: INCOMPLETE, %zu subtrees UNDECIDED (%zu waiting, %zu cut at the depth cap); the list below is only a lower bound\n",
                 QUEUE.n + CAPPED.n, QUEUE.n, CAPPED.n);
    fprintf(f, "nodes=%" PRIu64 "  leaves=%" PRIu64 "  subsets iterated=%" PRIu64 "  subsets replayed=%" PRIu64
            "  exact height tests=%" PRIu64 "  subtrees=%" PRIu64 "\n",
            TOTAL.nodes, TOTAL.leaves, TOTAL.subsets, TOTAL.returns, TOTAL.exact, TOTAL.tasks);
    fprintf(f, "nodes by depth:");
    for (int i = 0; i <= Q; i++) fprintf(f, " %" PRIu64, TOTAL.hist[i]);
    fprintf(f, "\n");
    qsort(SOLS.p, SOLS.n, sizeof(Sol), sol_qcmp);
    for (size_t i = 0; i < SOLS.n; i++) if ((size_t)SOLS.p[i].n > maxn) maxn = SOLS.p[i].n;
    fprintf(f, "cycles of least period %d up to rotation, by number of distinct nonzero entries (%zu in all):\n", Q, SOLS.n);
    for (size_t k = 1; k <= maxn; k++) {
        size_t cnt = 0;
        for (size_t i = 0; i < SOLS.n; i++) cnt += (size_t)SOLS.p[i].n == k;
        fprintf(f, "  size %zu: %zu\n", k, cnt);
    }
    fprintf(f, "canonical representatives (%s):\n", NEG ? "magnitudes; the entries are their negatives" : "entries");
    for (size_t i = 0; i < SOLS.n; i++) {
        fprintf(f, " ");
        for (int j = 0; j < SOLS.p[i].n; j++) fprintf(f, " %" PRIu64, SOLS.p[i].v[j]);
        fprintf(f, "\n");
    }
}

static void usage(const char *prog)
{
    fprintf(stderr,
        "usage: %s -q PERIOD -a ACTIVE [options]\n"
        "  -j N            worker threads (default: all online cores)\n"
        "  -o PREFIX       checkpoint PREFIX.ckpt and result PREFIX.result\n"
        "                  (default lattice-Q-A); an existing checkpoint is resumed\n"
        "  --leaf K        replay subsets once at most K rows remain (default 6, max %d)\n"
        "  --max-nodes N   stop after about N nodes and keep the frontier\n"
        "  --max-depth D   do not expand below depth D; keep those subtrees as undecided\n"
        "  --budget N      nodes a worker expands before handing back siblings (default 2^20)\n"
        "  --ckpt-secs S   seconds between checkpoints (default 60)\n", prog, MAXSUB);
    exit(2);
}

int main(int argc, char **argv)
{
    NTHREADS = (int)sysconf(_SC_NPROCESSORS_ONLN);
    for (int i = 1; i < argc; i++) {
        const char *o = argv[i];
        if (i + 1 >= argc) usage(argv[0]);
        const char *v = argv[++i];
        if (!strcmp(o, "-q")) Q = atoi(v);
        else if (!strcmp(o, "-a")) A = atoi(v);
        else if (!strcmp(o, "-j")) NTHREADS = atoi(v);
        else if (!strcmp(o, "-o")) snprintf(PREFIX, sizeof PREFIX, "%s", v);
        else if (!strcmp(o, "--leaf")) LEAF = atoi(v);
        else if (!strcmp(o, "--max-nodes")) MAXNODES = strtoull(v, NULL, 10);
        else if (!strcmp(o, "--max-depth")) MAXDEPTH = atoi(v);
        else if (!strcmp(o, "--budget")) BUDGET = strtoull(v, NULL, 10);
        else if (!strcmp(o, "--ckpt-secs")) CKPT_SECS = atof(v);
        else usage(argv[0]);
    }
    if (Q < 1 || Q > MAXQ || A < 1 || A > Q || A > MAXA || NTHREADS < 1 || LEAF < 0 || LEAF > MAXSUB ||
        MAXDEPTH < 1 || BUDGET < 256)
        usage(argv[0]);
    if (!PREFIX[0]) snprintf(PREFIX, sizeof PREFIX, "lattice-%d-%d", Q, A);
    setup_params();

    int resumed = read_checkpoint();
    if (!resumed && LIMIT > 0) {
        Task root = { 0, 0 };
        tv_push(&QUEUE, root);
        TOTAL.nodes = 1;
        TOTAL.hist[0] = 1;
    }
    fprintf(stderr, "q=%d a=%d %s side, rows 1..%d, %d threads, %s %s.ckpt (%zu subtrees waiting)\n",
            Q, A, NEG ? "negative" : "positive", LIMIT, NTHREADS, resumed ? "resuming" : "new run,", PREFIX, QUEUE.n);

    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_signal;
    sigaction(SIGINT, &sa, NULL);
    sigaction(SIGTERM, &sa, NULL);

    T_START = T_LAST_CKPT = now();
    INPROG = malloc(NTHREADS * sizeof(Task));
    Ctx *ctx = calloc(NTHREADS, sizeof(Ctx));
    pthread_t *th = malloc(NTHREADS * sizeof(pthread_t));
    size_t cells = (size_t)(Q + 1) * (LIMIT ? LIMIT : 1);
    for (int i = 0; i < NTHREADS; i++) {
        INPROG[i].len = -1;
        ctx[i].tid = i;
        /* untouched pages cost nothing; rows shrink quickly with depth */
        ctx[i].y0 = malloc(cells * sizeof(uint32_t));
        ctx[i].y = malloc(cells * sizeof(uint64_t));
        ctx[i].mask = malloc(cells * sizeof(u128));
        ctx[i].el = malloc(cells);
        if (!ctx[i].y0 || !ctx[i].y || !ctx[i].mask || !ctx[i].el) { perror("malloc"); return 3; }
    }
    for (int i = 0; i < NTHREADS; i++) pthread_create(&th[i], NULL, worker, &ctx[i]);
    for (int i = 0; i < NTHREADS; i++) pthread_join(th[i], NULL);

    write_checkpoint();
    int complete = !QUEUE.n && !CAPPED.n;
    progress(complete ? "done" : "stopped");
    report(stdout, complete, resumed);
    char path[600];
    snprintf(path, sizeof path, "%s.result", PREFIX);
    FILE *f = fopen(path, "w");
    if (f) { report(f, complete, resumed); fclose(f); } else perror(path);
    return complete ? 0 : 4;
}
