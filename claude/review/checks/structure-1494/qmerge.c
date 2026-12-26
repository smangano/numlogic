/* Merged search over the words that obey the gap rule and follow Q (notes/1494-columns.md, Section 11).
   Same question as qstay.c (longest stay on Q over all rule words of W letters), answered by cases instead of words.
   Two words of the same length are one case when they leave the same bits in the cells above them, the same
   frontier column, the same number of ticks since the frontier moved, and the same time since their last
   state other than A (mod 3).  Nothing else enters the future, so one case has one fate.
   After the last letter the bottom arrives (letter A enters one column higher each tick) and cases go on merging.
   The word count of a case is a double; it is exact below 2^53.
   ./qmerge WMAX [WFROM [word [detail]]]
   prints for every length W up to WMAX the number of cases and of words that have followed Q for W ticks, and from
   WFROM on the number of cases still alive after each whole period (ticks 18, 36, ... that lie after the word)
   and the longest stay; with a third argument also one word of that length with the longest stay (replay it
   with qword.py); with a fourth argument also, after each count, how many cases left Q and how many merged
   with another case during that period; with a fifth argument also, at each whole period, the row held by every
   case alive there, in binary from the top ("ROW W tick words bits"; the rows are real rows, see qrows.py).  gcc -O2 -o qmerge qmerge.c.  ./qmerge 46 6 takes 0.1 s and must agree with
   qstay-rule.log; ./qmerge 76 6 word takes 7 minutes and 5 GB (log: qmerge-1494.log). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define NW 3
typedef struct { uint64_t b[NW]; uint16_t K; uint8_t r, since; uint32_t used; double cnt; uint32_t id; } Cls;
typedef struct { uint32_t parent; uint8_t letter; } Node;
typedef struct { Cls *a; uint64_t cap, n; } Tab;
static const uint8_t SEND[2][3] = {{0,2,0},{1,0,0}};
static const int QW[21] = {1,0,2,1,0,2,1,0,1,0,2,1,0,1,0,2,1,0,1,0,2};
static void tinit(Tab *t, uint64_t cap){ uint64_t c = 1 << 12; while (c < cap) c <<= 1; t->a = calloc(c, sizeof(Cls)); t->cap = c; t->n = 0; if (!t->a){ fprintf(stderr, "out of memory\n"); exit(1); } }
static Cls *tadd(Tab *t, const Cls *c){
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < NW; i++){ h ^= c->b[i]; h *= 1099511628211ULL; h ^= h >> 29; }
    h ^= ((uint64_t)c->K << 16) | (c->r << 8) | c->since; h *= 0x9E3779B97F4A7C15ULL; h ^= h >> 32;
    uint64_t m = t->cap - 1, p = h & m;
    for (;;){
        Cls *e = &t->a[p];
        if (!e->used){ *e = *c; e->used = 1; t->n++; return e; }
        if (e->K == c->K && e->r == c->r && e->since == c->since && !memcmp(e->b, c->b, sizeof e->b)){ e->cnt += c->cnt; return 0; }
        p = (p + 1) & m;
    }
}
static inline int topbit(const uint64_t *b){ for (int i = NW - 1; i >= 0; i--) if (b[i]) return 64 * i + 63 - __builtin_clzll(b[i]); return -1; }
/* one tick: letter x enters relative cell 0; krel = K - (index of relative cell 0).  Returns 0 if Q is contradicted. */
static int cascade(Cls *c, int x, int krel){
    int top = topbit(c->b), j = 0; c->r++;
    for (;;){
        if (j > krel){
            if (!x) break;
            if (c->r != QW[c->K % 21]) return 0;
            c->K++; krel = j; c->r = 0;
        }
        if (j >= 64 * NW){ fprintf(stderr, "bit vector too short\n"); exit(1); }
        int b = (c->b[j >> 6] >> (j & 63)) & 1, out = SEND[b][x];
        if (x) c->b[j >> 6] ^= 1ULL << (j & 63);
        x = out; j++;
        if (!x && j > top) break;
    }
    return c->r < QW[c->K % 21];
}
static void shift1(uint64_t *b){ for (int i = 0; i < NW; i++) b[i] = (b[i] >> 1) | (i + 1 < NW ? b[i + 1] << 63 : 0); }
int main(int argc, char **argv){
    if (argc < 2){ fprintf(stderr, "usage: qmerge WMAX [WFROM [word [detail [rows]]]]\n"); return 1; }
    int wmax = atoi(argv[1]), wfrom = argc > 2 ? atoi(argv[2]) : 1, keep = argc > 3, detail = argc > 4, rows = argc > 5;
    Node **lev = calloc(wmax + 2, sizeof(Node *));      /* with "word": one parent and one letter per case and length */
    Tab cur; tinit(&cur, 16);
    if (keep) lev[1] = malloc(2 * sizeof(Node));
    for (int s = 1; s <= 2; s++){
        Cls c; memset(&c, 0, sizeof c); c.cnt = 1; c.r = 255;
        if (!cascade(&c, s, 0)) continue;
        c.since = 0; c.id = (uint32_t)cur.n;
        Cls *e = tadd(&cur, &c);
        if (keep && e){ lev[1][e->id].parent = 0; lev[1][e->id].letter = (uint8_t)s; }
    }
    for (int m = 1; m <= wmax; m++){
        double words = 0; for (uint64_t i = 0; i < cur.cap; i++) if (cur.a[i].used) words += cur.a[i].cnt;
        printf("W %3d  classes %10llu  words %.0f", m, (unsigned long long)cur.n, words);
        if (m >= wfrom && cur.n){                                  /* the bottom arrives: tick m, m+1, ... */
            Tab e; tinit(&e, 2 * cur.n); int base = 0, t = m, last = m - 1; uint32_t champ = 0; unsigned long long died = 0, merged = 0; int second = 0;
            for (uint64_t i = 0; i < cur.cap; i++) if (cur.a[i].used) tadd(&e, &cur.a[i]);
            printf("  cases alive after each whole period:");
            while (e.n){
                Tab f; tinit(&f, 2 * e.n); base++;
                for (uint64_t i = 0; i < e.cap; i++) if (e.a[i].used){ champ = e.a[i].id; break; }
                unsigned long long before = died;
                for (uint64_t i = 0; i < e.cap; i++) if (e.a[i].used){
                    Cls c = e.a[i]; c.used = 0; c.since = 0; shift1(c.b);
                    if (!cascade(&c, 0, c.K - base)) died++;
                    else if (!tadd(&f, &c)) merged++;
                }
                if (died > before && f.n) second = t;              /* some case left Q at this tick and another lives on */
                free(e.a); e = f; last = t; t++;
                if (t % 18 == 0){
                    if (e.n) printf(" %llu", (unsigned long long)e.n);
                    if (rows) for (uint64_t i = 0; i < e.cap; i++) if (e.a[i].used){   /* the real row held by each case */
                        const Cls *c = &e.a[i]; int tb = topbit(c->b); printf("\nROW %d %d %.0f ", m, t, c->cnt);
                        for (int j = tb; j >= 0; j--) putchar('0' + (int)((c->b[j >> 6] >> (j & 63)) & 1));
                    }
                    if (rows) printf("\nEND");
                    if (e.n && detail){
                        double alive = 0; for (uint64_t i = 0; i < e.cap; i++) if (e.a[i].used) alive += e.a[i].cnt;
                        printf("(%llu left Q, %llu merged, %.0f words)", died, merged, alive);
                    }
                    died = merged = 0;
                }
            }
            free(e.a);
            printf("  longest stay %d (%.2f W)", last + 1, (double)(last + 1) / m);
            if (detail) printf("  next longest %d", second ? second + 1 : 0);   /* 0: every case alive at W letters ends together */
            if (keep){                                             /* one word of this length with the longest stay */
                char *w = malloc(m + 1); uint32_t id = champ; w[m] = 0;
                for (int k = m; k >= 1; k--){ w[k - 1] = "ABC"[lev[k][id].letter]; id = lev[k][id].parent; }
                printf("  word %s", w); free(w);
            }
        }
        printf("\n"); fflush(stdout);
        if (m == wmax) break;
        Tab nxt; tinit(&nxt, 4 * cur.n);
        if (keep) lev[m + 1] = malloc((3 * cur.n + 1) * sizeof(Node));
        for (uint64_t i = 0; i < cur.cap; i++) if (cur.a[i].used){
            for (int s = 0; s < 3; s++){
                if (s && (cur.a[i].since + 1) % 3 != s) continue;
                Cls c = cur.a[i]; c.used = 0;
                if (!cascade(&c, s, c.K)) continue;
                c.since = s ? 0 : (cur.a[i].since + 1) % 3;
                c.id = (uint32_t)nxt.n;
                Cls *e = tadd(&nxt, &c);
                if (keep && e){ lev[m + 1][e->id].parent = cur.a[i].id; lev[m + 1][e->id].letter = (uint8_t)s; }
            }
        }
        free(cur.a); cur = nxt;
    }
    return 0;
}
