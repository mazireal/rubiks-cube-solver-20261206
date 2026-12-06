// Two-phase Rubik's Cube solver core (Kociemba's algorithm), compiled to
// WebAssembly and driven from main.ts. Deterministic: searches are budgeted
// by counted nodes, never by the clock.
#include <stdint.h>
#include <stddef.h>

typedef struct { uint8_t cp[8], co[8], ep[12], eo[12]; } Cube;

// Clockwise quarter turns of U R F D L B as cubie permutations.
static const uint8_t BASIC_CP[6][8] = {
  {3,0,1,2,4,5,6,7},{4,1,2,0,7,5,6,3},{1,5,2,3,0,4,6,7},
  {0,1,2,3,5,6,7,4},{0,2,6,3,4,1,5,7},{0,1,3,7,4,5,2,6}};
static const uint8_t BASIC_CO[6][8] = {
  {0,0,0,0,0,0,0,0},{2,0,0,1,1,0,0,2},{1,2,0,0,2,1,0,0},
  {0,0,0,0,0,0,0,0},{0,1,2,0,0,2,1,0},{0,0,1,2,0,0,2,1}};
static const uint8_t BASIC_EP[6][12] = {
  {3,0,1,2,4,5,6,7,8,9,10,11},{8,1,2,3,11,5,6,7,4,9,10,0},
  {0,9,2,3,4,8,6,7,1,5,10,11},{0,1,2,3,5,6,7,4,8,9,10,11},
  {0,1,10,3,4,5,9,7,8,2,6,11},{0,1,2,11,4,5,6,10,8,9,3,7}};
static const uint8_t BASIC_EO[6][12] = {
  {0,0,0,0,0,0,0,0,0,0,0,0},{0,0,0,0,0,0,0,0,0,0,0,0},
  {0,1,0,0,0,1,0,0,1,1,0,0},{0,0,0,0,0,0,0,0,0,0,0,0},
  {0,0,0,0,0,0,0,0,0,0,0,0},{0,0,0,1,0,0,0,1,0,0,1,1}};

static Cube MOVES[18];

static void mul(const Cube *a, const Cube *b, Cube *out) {
  for (int i = 0; i < 8; i++) { int f = b->cp[i]; out->cp[i] = a->cp[f]; out->co[i] = (a->co[f] + b->co[i]) % 3; }
  for (int i = 0; i < 12; i++) { int f = b->ep[i]; out->ep[i] = a->ep[f]; out->eo[i] = (a->eo[f] + b->eo[i]) & 1; }
}
static void ident(Cube *c) {
  for (int i = 0; i < 8; i++) { c->cp[i] = i; c->co[i] = 0; }
  for (int i = 0; i < 12; i++) { c->ep[i] = i; c->eo[i] = 0; }
}

static const int CNK[13][13] = {
  {1,0,0,0,0,0,0,0,0,0,0,0,0},{1,1,0,0,0,0,0,0,0,0,0,0,0},
  {1,2,1,0,0,0,0,0,0,0,0,0,0},{1,3,3,1,0,0,0,0,0,0,0,0,0},
  {1,4,6,4,1,0,0,0,0,0,0,0,0},{1,5,10,10,5,1,0,0,0,0,0,0,0},
  {1,6,15,20,15,6,1,0,0,0,0,0,0},{1,7,21,35,35,21,7,1,0,0,0,0,0},
  {1,8,28,56,70,56,28,8,1,0,0,0,0},{1,9,36,84,126,126,84,36,9,1,0,0,0},
  {1,10,45,120,210,252,210,120,45,10,1,0,0},
  {1,11,55,165,330,462,462,330,165,55,11,1,0},
  {1,12,66,220,495,792,924,792,495,220,66,12,1}};
static const int FACT[9] = {1,1,2,6,24,120,720,5040,40320};

static int twistOf(const Cube *c) { int t = 0; for (int i = 0; i < 7; i++) t = t * 3 + c->co[i]; return t; }
static int flipOf(const Cube *c) { int t = 0; for (int i = 0; i < 11; i++) t = t * 2 + c->eo[i]; return t; }
static int sliceOf(const Cube *c) {
  int p[4], k = 0;
  for (int i = 0; i < 12; i++) if (c->ep[i] >= 8) p[k++] = i;
  return CNK[11-p[3]][1] + CNK[11-p[2]][2] + CNK[11-p[1]][3] + CNK[11-p[0]][4];
}
static int permRank(const uint8_t *p, int n) {
  int r = 0, mask = 0;
  for (int i = 0; i < n; i++) {
    int x = p[i];
    int below = mask & ((1 << x) - 1);
    int pc = 0; while (below) { pc += below & 1; below >>= 1; }
    r += (x - pc) * FACT[n - 1 - i];
    mask |= 1 << x;
  }
  return r;
}
static void permFromRank(int r, int n, uint8_t *p) {
  int used[8] = {0};
  for (int i = 0; i < n; i++) {
    int x = r / FACT[n - 1 - i]; r -= x * FACT[n - 1 - i];
    int j = -1; while (x >= 0) { j++; if (!used[j]) x--; }
    p[i] = j; used[j] = 1;
  }
}

#define NT 2187
#define NF 2048
#define NS 495
#define NC 40320
#define NSP 24

static uint16_t twistMove[NT * 18], flipMove[NF * 18], sliceMove[NS * 18];
static uint16_t cornerMove[NC * 18], udEdgeMove[NC * 18];
static uint8_t slicePermMove[NSP * 18];
static uint8_t prunTS[NT * NS], prunFS[NF * NS], prunTF[NT * NF];
static uint8_t prunCS[NC * NSP], prunES[NC * NSP];

static const uint8_t P2[10] = {0,1,2,9,10,11,4,13,7,16};
static const uint8_t OPP[6] = {3,4,5,0,1,2};

static void bfsPair(int nA, const uint16_t *moveA, int nB, const uint16_t *moveB,
                    const uint8_t *moves, int nm, uint8_t *dist, int32_t *queue) {
  int size = nA * nB;
  for (int i = 0; i < size; i++) dist[i] = 255;
  int head = 0, tail = 0;
  dist[0] = 0; queue[tail++] = 0;
  while (head < tail) {
    int x = queue[head++];
    int a = x / nB, b = x % nB, d = dist[x] + 1;
    for (int i = 0; i < nm; i++) {
      int m = moves[i];
      int y = moveA[a * 18 + m] * nB + moveB[b * 18 + m];
      if (dist[y] == 255) { dist[y] = d; queue[tail++] = y; }
    }
  }
}
static void bfsPair8(int nA, const uint16_t *moveA, int nB, const uint8_t *moveB,
                     const uint8_t *moves, int nm, uint8_t *dist, int32_t *queue) {
  int size = nA * nB;
  for (int i = 0; i < size; i++) dist[i] = 255;
  int head = 0, tail = 0;
  dist[0] = 0; queue[tail++] = 0;
  while (head < tail) {
    int x = queue[head++];
    int a = x / nB, b = x % nB, d = dist[x] + 1;
    for (int i = 0; i < nm; i++) {
      int m = moves[i];
      int y = moveA[a * 18 + m] * nB + moveB[b * 18 + m];
      if (dist[y] == 255) { dist[y] = d; queue[tail++] = y; }
    }
  }
}

// Phase-2 meet-in-the-middle hash (exact distances to depth 7).
#define MT_BITS 22
#define MT_SIZE (1 << MT_BITS)
#define MT_MASK (MT_SIZE - 1)
static uint64_t mtKey[MT_SIZE];
static uint32_t mtPacked[MT_SIZE];
static uint8_t mtLen[MT_SIZE];
static int mtHash(int c, int e, int s) { return (int)(((uint32_t)(c * NSP + s) * 1000003u) ^ (uint32_t)e) & MT_MASK; }
static int mtGet(int c, int e, int s) {
  uint64_t key = ((uint64_t)c * NC + e) * NSP + s + 1;
  int h = mtHash(c, e, s);
  while (1) {
    uint64_t k = mtKey[h];
    if (k == key) return h;
    if (k == 0) return -1;
    h = (h + 1) & MT_MASK;
  }
}

static int32_t bfsQueue[NT * NF];

void init(void) {
  Cube id; ident(&id);
  for (int f = 0; f < 6; f++) {
    Cube c = id;
    Cube basic;
    for (int i = 0; i < 8; i++) { basic.cp[i] = BASIC_CP[f][i]; basic.co[i] = BASIC_CO[f][i]; }
    for (int i = 0; i < 12; i++) { basic.ep[i] = BASIC_EP[f][i]; basic.eo[i] = BASIC_EO[f][i]; }
    for (int p = 0; p < 3; p++) { Cube n; mul(&c, &basic, &n); c = n; MOVES[f * 3 + p] = c; }
  }
  Cube tmp, out;
  for (int t = 0; t < NT; t++) {
    ident(&tmp); int s = 0, tt = t;
    for (int i = 6; i >= 0; i--) { tmp.co[i] = tt % 3; s += tmp.co[i]; tt /= 3; }
    tmp.co[7] = (3 - (s % 3)) % 3;
    for (int m = 0; m < 18; m++) { mul(&tmp, &MOVES[m], &out); twistMove[t * 18 + m] = twistOf(&out); }
  }
  for (int t = 0; t < NF; t++) {
    ident(&tmp); int s = 0, tt = t;
    for (int i = 10; i >= 0; i--) { tmp.eo[i] = tt & 1; s += tmp.eo[i]; tt >>= 1; }
    tmp.eo[11] = s & 1;
    for (int m = 0; m < 18; m++) { mul(&tmp, &MOVES[m], &out); flipMove[t * 18 + m] = flipOf(&out); }
  }
  for (int t = 0; t < NS; t++) {
    ident(&tmp);
    for (int i = 0; i < 12; i++) tmp.ep[i] = 255;
    int s = t, q[4];
    for (int k = 4; k >= 1; k--) { int x = k - 1; while (CNK[x + 1][k] <= s) x++; q[4 - k] = x; s -= CNK[x][k]; }
    // q[0] is the C(.,4) part (11-p0), q[3] the C(.,1) part (11-p3):
    // positions 11-q[0] .. 11-q[3] are p0..p3 ascending.
    for (int i = 0; i < 4; i++) tmp.ep[11 - q[i]] = 8 + i;
    int nxt = 0;
    for (int i = 0; i < 12; i++) if (tmp.ep[i] == 255) tmp.ep[i] = nxt++;
    for (int m = 0; m < 18; m++) { mul(&tmp, &MOVES[m], &out); sliceMove[t * 18 + m] = sliceOf(&out); }
  }
  for (int t = 0; t < NC; t++) {
    ident(&tmp); permFromRank(t, 8, tmp.cp);
    for (int m = 0; m < 18; m++) { mul(&tmp, &MOVES[m], &out); cornerMove[t * 18 + m] = permRank(out.cp, 8); }
  }
  for (int t = 0; t < NC; t++) {
    ident(&tmp); permFromRank(t, 8, tmp.ep);
    for (int m = 0; m < 18; m++) {
      mul(&tmp, &MOVES[m], &out);
      uint8_t p[8]; int k = 0;
      for (int i = 0; i < 12; i++) if (out.ep[i] < 8) p[k++] = out.ep[i];
      udEdgeMove[t * 18 + m] = permRank(p, 8);
    }
  }
  for (int t = 0; t < NSP; t++) {
    ident(&tmp); uint8_t p[4]; permFromRank(t, 4, p);
    for (int i = 0; i < 4; i++) tmp.ep[8 + i] = 8 + p[i];
    for (int m = 0; m < 18; m++) {
      mul(&tmp, &MOVES[m], &out);
      uint8_t pp[4]; int k = 0;
      for (int i = 0; i < 12; i++) if (out.ep[i] >= 8) pp[k++] = out.ep[i] - 8;
      slicePermMove[t * 18 + m] = permRank(pp, 4);
    }
  }
  static const uint8_t ALL18[18] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17};
  bfsPair(NT, twistMove, NS, sliceMove, ALL18, 18, prunTS, bfsQueue);
  bfsPair(NF, flipMove, NS, sliceMove, ALL18, 18, prunFS, bfsQueue);
  bfsPair(NT, twistMove, NF, flipMove, ALL18, 18, prunTF, bfsQueue);
  bfsPair8(NC, cornerMove, NSP, slicePermMove, P2, 10, prunCS, bfsQueue);
  bfsPair8(NC, udEdgeMove, NSP, slicePermMove, P2, 10, prunES, bfsQueue);
  // meet table BFS
  static int32_t qC[1000000], qE[1000000], qS[1000000], qP[1000000];
  static uint8_t qL[1000000];
  int head = 0, tail = 0;
  mtKey[mtHash(0, 0, 0)] = 1;
  qC[tail] = 0; qE[tail] = 0; qS[tail] = 0; qP[tail] = 0; qL[tail] = 0; tail++;
  while (head < tail) {
    int c = qC[head], e = qE[head], s = qS[head], packed = qP[head], len = qL[head];
    head++;
    if (len == 7) continue;
    for (int i = 0; i < 10; i++) {
      int m = P2[i];
      int c2 = cornerMove[c * 18 + m], e2 = udEdgeMove[e * 18 + m], s2 = slicePermMove[s * 18 + m];
      uint64_t key = ((uint64_t)c2 * NC + e2) * NSP + s2 + 1;
      int h = mtHash(c2, e2, s2);
      while (mtKey[h] != 0 && mtKey[h] != key) h = (h + 1) & MT_MASK;
      if (mtKey[h] == 0) {
        mtKey[h] = key;
        int inv = (m / 3) * 3 + (2 - (m % 3));
        int p2 = inv + packed * 18;
        mtPacked[h] = p2; mtLen[h] = len + 1;
        qC[tail] = c2; qE[tail] = e2; qS[tail] = s2; qP[tail] = p2; qL[tail] = len + 1; tail++;
      }
    }
  }
}

// Search state.
static long nodes, nodeLimit, p2Deadline;
static uint8_t p1Path[24], p2Path[24];
static uint8_t bestSol[24];
static int bestLen;
static Cube startCube;

typedef struct { uint64_t packed; uint16_t corner, udEdge; uint8_t sliceP, lb2; } Goal;
static Goal goals[500000];
static int nGoals;

static int phase2Search(int c, int e, int s, int depth, int maxDepth, int prevFace) {
  if (c == 0 && e == 0 && s == 0) return depth;
  if (depth == maxDepth) return -1;
  int lbA = prunCS[c * NSP + s], lbB = prunES[e * NSP + s];
  int lb = lbA > lbB ? lbA : lbB;
  if (depth + lb > maxDepth) return -1;
  if (++nodes > nodeLimit) return -2;
  if (nodes > p2Deadline) return -3;
  if (lb <= 7) {
    int h = mtGet(c, e, s);
    if (h >= 0) {
      int len = mtLen[h];
      if (depth + len > maxDepth) return -1;
      uint32_t packed = mtPacked[h];
      for (int i = 0; i < len; i++) { p2Path[depth + i] = packed % 18; packed /= 18; }
      return depth + len;
    }
  }
  for (int i = 0; i < 10; i++) {
    int m = P2[i];
    int f = m / 3;
    if (f == prevFace) continue;
    if (prevFace >= 0 && OPP[f] == prevFace && f < prevFace) continue;
    p2Path[depth] = m;
    int r = phase2Search(cornerMove[c * 18 + m], udEdgeMove[e * 18 + m], slicePermMove[s * 18 + m], depth + 1, maxDepth, f);
    if (r >= 0) return r;
    if (r == -2 || r == -3) return r;
  }
  return -1;
}

static const uint8_t NONP2[8] = {3,5,6,8,12,14,15,17};
static int phase1Search(int t, int fl, int sl, int corner, int depth, int maxDepth, int prevFace) {
  if (t == 0 && fl == 0 && sl == 0) {
    if (depth < maxDepth) {
      // Excursion: a phase-1 prefix may pass through the subgroup, leave it
      // with a non-phase-2 move, and re-enter later with a shorter tail.
      // Continuations with phase-2 moves are already covered by the phase-2
      // search from this state, so only the leaving moves are generated.
      if (++nodes > nodeLimit) return -2;
      for (int i = 0; i < 8; i++) {
        int m = NONP2[i];
        int f = m / 3;
        if (f == prevFace) continue;
        if (prevFace >= 0 && OPP[f] == prevFace && f < prevFace) continue;
        p1Path[depth] = m;
        int r = phase1Search(twistMove[t * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m],
                             cornerMove[corner * 18 + m], depth + 1, maxDepth, f);
        if (r == -2) return -2;
      }
      return 0;
    }
    if (nGoals < 500000) {
      uint8_t ep[12], ep2[12];
      for (int i = 0; i < 12; i++) ep[i] = startCube.ep[i];
      for (int i = 0; i < depth; i++) {
        const Cube *mv = &MOVES[p1Path[i]];
        for (int j = 0; j < 12; j++) ep2[j] = ep[mv->ep[j]];
        for (int j = 0; j < 12; j++) ep[j] = ep2[j];
      }
      uint8_t udP[8], slP[4]; int ui = 0, si = 0;
      for (int i = 0; i < 12; i++) { if (ep[i] < 8) udP[ui++] = ep[i]; else slP[si++] = ep[i] - 8; }
      int udEdge = permRank(udP, 8), sliceP = permRank(slP, 4);
      int lbA = prunCS[corner * NSP + sliceP], lbB = prunES[udEdge * NSP + sliceP];
      int lb2 = lbA > lbB ? lbA : lbB;
      if (depth + lb2 < bestLen) {
        uint64_t packed = 0;
        for (int i = depth - 1; i >= 0; i--) packed = packed * 18 + p1Path[i];
        goals[nGoals].packed = packed;
        goals[nGoals].corner = corner;
        goals[nGoals].udEdge = udEdge;
        goals[nGoals].sliceP = sliceP;
        goals[nGoals].lb2 = lb2;
        nGoals++;
      }
    }
    return 0;
  }
  if (depth == maxDepth) return 0;
  int lb = prunTS[t * NS + sl];
  int lbB = prunFS[fl * NS + sl]; if (lbB > lb) lb = lbB;
  int lbC = prunTF[t * NF + fl]; if (lbC > lb) lb = lbC;
  if (depth + lb > maxDepth) return 0;
  if (++nodes > nodeLimit) return -2;
  for (int m = 0; m < 18; m++) {
    int f = m / 3;
    if (f == prevFace) continue;
    if (prevFace >= 0 && OPP[f] == prevFace && f < prevFace) continue;
    p1Path[depth] = m;
    int r = phase1Search(twistMove[t * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m],
                         cornerMove[corner * 18 + m], depth + 1, maxDepth, f);
    if (r == -2) return -2;
  }
  return 0;
}

static int mergeMoves(const uint8_t *sol, int n, uint8_t *out) {
  int k = 0;
  for (int i = 0; i < n; i++) {
    int m = sol[i], f = m / 3, p = (m % 3) + 1;
    if (k > 0 && out[k - 1] / 3 == f) {
      int q = ((out[k - 1] % 3) + 1 + p) % 4;
      k--;
      if (q) out[k++] = f * 3 + q - 1;
    } else out[k++] = m;
  }
  return k;
}

static uint64_t goalKey(const Goal *g) {
  return ((uint64_t)g->corner << 32) | ((uint64_t)g->udEdge << 8) | g->sliceP;
}
static void sortGoalsKey(int n) {
  if (n < 2) return;
  int stack[64][2]; int sp = 0;
  stack[sp][0] = 0; stack[sp][1] = n - 1; sp++;
  while (sp > 0) {
    sp--; int lo = stack[sp][0], hi = stack[sp][1];
    if (lo >= hi) continue;
    uint64_t pivot = goalKey(&goals[(lo + hi) / 2]);
    int i = lo, j = hi;
    while (i <= j) {
      while (goalKey(&goals[i]) < pivot) i++;
      while (goalKey(&goals[j]) > pivot) j--;
      if (i <= j) { Goal tmp = goals[i]; goals[i] = goals[j]; goals[j] = tmp; i++; j--; }
    }
    if (lo < j) { stack[sp][0] = lo; stack[sp][1] = j; sp++; }
    if (i < hi) { stack[sp][0] = i; stack[sp][1] = hi; sp++; }
  }
}
static int dedupGoals(int n) {
  if (n < 2) return n;
  sortGoalsKey(n);
  int k = 1;
  for (int i = 1; i < n; i++) {
    if (goalKey(&goals[i]) != goalKey(&goals[k - 1])) goals[k++] = goals[i];
  }
  return k;
}
static void sortGoals(int n) {
  // insertion-free quicksort on lb2
  if (n < 2) return;
  int stack[64][2]; int sp = 0;
  stack[sp][0] = 0; stack[sp][1] = n - 1; sp++;
  while (sp > 0) {
    sp--; int lo = stack[sp][0], hi = stack[sp][1];
    if (lo >= hi) continue;
    int pivot = goals[(lo + hi) / 2].lb2;
    int i = lo, j = hi;
    while (i <= j) {
      while (goals[i].lb2 < pivot) i++;
      while (goals[j].lb2 > pivot) j--;
      if (i <= j) { Goal tmp = goals[i]; goals[i] = goals[j]; goals[j] = tmp; i++; j--; }
    }
    if (lo < j) { stack[sp][0] = lo; stack[sp][1] = j; sp++; }
    if (i < hi) { stack[sp][0] = i; stack[sp][1] = hi; sp++; }
  }
}

static uint8_t inBuf[64], outBuf[64];
long getNodes(void) { return nodes; }
uint8_t *inPtr(void) { return inBuf; }
uint8_t *outPtr(void) { return outBuf; }

// Solve one cube. in: 40 bytes cp,co,ep,eo. out: moves (indices). Returns length or -1.
int solve(const uint8_t *in, long budget, long p2GoalBudget, uint8_t *out) {
  Cube cube;
  for (int i = 0; i < 8; i++) { cube.cp[i] = in[i]; cube.co[i] = in[8 + i]; }
  for (int i = 0; i < 12; i++) { cube.ep[i] = in[16 + i]; cube.eo[i] = in[28 + i]; }
  nodes = 0; nodeLimit = budget; bestLen = 99; startCube = cube;
  int t = twistOf(&cube), fl = flipOf(&cube), sl = sliceOf(&cube);
  int corner = permRank(cube.cp, 8);
  int lb1 = prunTS[t * NS + sl];
  int lbB = prunFS[fl * NS + sl]; if (lbB > lb1) lb1 = lbB;
  int lbC = prunTF[t * NF + fl]; if (lbC > lb1) lb1 = lbC;
  for (int d1 = lb1; d1 <= 12 && d1 + 4 < bestLen; d1++) {
    nGoals = 0;
    int r = phase1Search(t, fl, sl, corner, 0, d1, -1);
    if (r == -2) break;
    nGoals = dedupGoals(nGoals);
    sortGoals(nGoals);
    for (int gi = 0; gi < nGoals; gi++) {
      Goal *g = &goals[gi];
      if (d1 + g->lb2 >= bestLen) continue;
      int cap = bestLen - 1 - d1; if (cap > 20) cap = 20;
      p2Deadline = nodes + p2GoalBudget;
      int r2 = phase2Search(g->corner, g->udEdge, g->sliceP, 0, cap, -1);
      if (r2 >= 0) {
        uint8_t sol[24];
        uint64_t packed = g->packed;
        for (int i = 0; i < d1; i++) { sol[i] = packed % 18; packed /= 18; }
        for (int i = 0; i < r2; i++) sol[d1 + i] = p2Path[i];
        uint8_t merged[24];
        int ml = mergeMoves(sol, d1 + r2, merged);
        if (ml < bestLen) {
          bestLen = ml;
          for (int i = 0; i < ml; i++) bestSol[i] = merged[i];
        }
      }
      if (r2 == -2) goto done;
    }
  }
done:
  if (bestLen == 99) return -1;
  for (int i = 0; i < bestLen; i++) out[i] = bestSol[i];
  return bestLen;
}
