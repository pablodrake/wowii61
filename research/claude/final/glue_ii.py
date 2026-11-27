# Subcase (ii) at d=7, (q1,q2)=(1,1): glue a tight diam-4 piece Gx (u = diametral endpoint,
# f(Gx)=f(Gx-u)+1) and a tight diam-3 piece Gy (u of ecc 3, f(Gy-u)=f(Gy)) at u, add leaves.
import sys, random
from inv_path import *
random.seed(int(sys.argv[1])); trials = int(sys.argv[2])
def rc(n, p):
    while True:
        G = [0] * n
        for a in range(n):
            for b in range(a + 1, n):
                if random.random() < p: G[a] |= 1 << b; G[b] |= 1 << a
        if diam(G) >= 0: return G
PX, PY = [], []
for t in range(trials):
    n = random.randint(4, 8); G = rc(n, random.uniform(.2, .6)); dd = diam(G)
    if dd not in (3, 4): continue
    R = residue(degs(G)); f = forest_num(G)
    if f != R + (dd + 2) // 3: continue
    for u in range(n):
        if max(dists(G, u)) != dd: continue
        C = delete(G, u)
        if diam(C) < 0: continue
        fC = forest_num(C)
        if dd == 4 and fC == f - 1: PX.append((G, u))
        if dd == 3 and fC == f: PY.append((G, u))
print("pieces", len(PX), len(PY), flush=True)
def glue(A, ua, B, ub, leaves):
    na, nb = len(A), len(B)
    # vertices: A as is; B without ub shifted; leaves after
    mapB = {}; k = na
    for v in range(nb):
        if v == ub: mapB[v] = ua
        else: mapB[v] = k; k += 1
    n = k + leaves; G = [0] * n
    for a in range(na): G[a] = A[a]
    for a in range(nb):
        for b in range(nb):
            if B[a] >> b & 1: G[mapB[a]] |= 1 << mapB[b]
    for l in range(k, n): G[l] |= 1 << ua; G[ua] |= 1 << l
    return G, ua
minsl = 99; cnt = 0; strict = {}
for i in range(min(400, len(PX) * len(PY))):
    A, ua = random.choice(PX); B, ub = random.choice(PY)
    G0, u = glue(A, ua, B, ub, 0)
    D = degs(G0); need = max(D[v] for v in range(len(G0)) if v != u) - D[u]
    G, u = glue(A, ua, B, ub, max(0, need) + random.randint(0, 1))
    dd = diam(G)
    if dd != 7: continue
    R = residue(degs(G)); f = forest_num(G); sl = f - R - 3; cnt += 1
    RGu = residue(degs(delete(G, u)))
    key = (sl, RGu - R); strict[key] = strict.get(key, 0) + 1
    if sl < minsl:
        minsl = sl; print("slack", sl, "n", len(G), "R", R, "R(G-u)", RGu, "f", f, flush=True)
print("glued d=7 graphs:", cnt, "min slack", minsl, "(slack, R(G-u)-R(G)) counts:", strict)
