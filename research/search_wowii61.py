import random
from collections import deque

def residue(degs):
    d = sorted(degs, reverse=True)
    while d and d[0] > 0:
        k = d.pop(0)
        for i in range(k):
            d[i] -= 1
        d.sort(reverse=True)
    return len(d)

def is_connected_and_diam(n, nbr):
    best = 0
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        seen = 1
        while q:
            u = q.popleft()
            du = dist[u] + 1
            m = nbr[u]
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                m ^= lb
                if dist[v] == -1:
                    dist[v] = du
                    seen += 1
                    if du > best:
                        best = du
                    q.append(v)
        if seen < n:
            return -1
    return best

def is_forest_mask(nbr, mask):
    rem = mask
    while rem:
        changed = False
        m = rem
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            m ^= lb
            if (nbr[u] & rem).bit_count() <= 1:
                rem ^= lb
                changed = True
        if not changed:
            return False
    return True

def max_induced_forest_exact(n, nbr):
    # Order vertices by degree ascending for better pruning, or descending
    order = sorted(range(n), key=lambda u: nbr[u].bit_count())
    # Re-index for speed
    pos = [0] * n
    for i, u in enumerate(order):
        pos[u] = i
    rnbr = [0] * n
    for i, u in enumerate(order):
        m = nbr[u]
        nm = 0
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            nm |= (1 << pos[v])
        rnbr[i] = nm

    # Fast greedy lower bound
    best = 0
    gmask = 0
    for i in range(n):
        if is_forest_mask(rnbr, gmask | (1 << i)):
            gmask |= (1 << i)
            best += 1

    # Exact branch-and-bound
    def bt(i, mask, sz):
        nonlocal best
        if sz + (n - i) <= best:
            return
        if i == n:
            if sz > best:
                best = sz
            return
        nmask = mask | (1 << i)
        if is_forest_mask(rnbr, nmask):
            bt(i + 1, nmask, sz + 1)
        bt(i + 1, mask, sz)

    bt(0, 0, 0)
    return best

def evaluate(n, nbr):
    d = is_connected_and_diam(n, nbr)
    if d < 0:
        return None
    r = residue([m.bit_count() for m in nbr])
    f = max_induced_forest_exact(n, nbr)
    lhs = r + (d + 2) // 3
    return (lhs - f, r, d, f, lhs)

def edges_to_nbr(n, edges):
    nbr = [0] * n
    for u, v in edges:
        if u != v:
            nbr[u] |= (1 << v)
            nbr[v] |= (1 << u)
    return nbr

def nbr_to_edges(n, nbr):
    edges = []
    for u in range(n):
        for v in range(u + 1, n):
            if (nbr[u] >> v) & 1:
                edges.append((u, v))
    return edges

# 1. Simulated annealing / hill climbing for n in [10, 12, 14, 16, 18]
random.seed(42)
best_overall = (-999, None)
tight_examples = []

for n in [8, 10, 12, 14, 16]:
    for trial in range(15):
        # Start from a random connected graph (spanning path + random edges)
        nbr = [0] * n
        for i in range(n - 1):
            nbr[i] |= (1 << (i + 1))
            nbr[i + 1] |= (1 << i)
        p = random.uniform(0.05, 0.5)
        for u in range(n):
            for v in range(u + 2, n):
                if random.random() < p:
                    nbr[u] |= (1 << v)
                    nbr[v] |= (1 << u)
        cur = evaluate(n, nbr)
        if cur is None:
            continue
        for step in range(250):
            u = random.randrange(n)
            v = random.randrange(n)
            if u == v:
                continue
            nbr[u] ^= (1 << v)
            nbr[v] ^= (1 << u)
            nxt = evaluate(n, nbr)
            if nxt is not None and (nxt[0] >= cur[0] or random.random() < 0.08):
                cur = nxt
                if cur[0] > best_overall[0]:
                    best_overall = (cur[0], (n, cur, nbr_to_edges(n, nbr)))
                    print(f"NEW BEST: diff={cur[0]} n={n} res={cur[1]} diam={cur[2]} f={cur[3]} LHS={cur[4]}")
                if cur[0] > 0:
                    print("!!! COUNTEREXAMPLE FOUND !!!")
                    print("edges =", nbr_to_edges(n, nbr))
                    raise SystemExit(0)
                if cur[0] == 0 and len(tight_examples) < 15:
                    tight_examples.append((n, cur, nbr_to_edges(n, nbr)))
            else:
                nbr[u] ^= (1 << v)
                nbr[v] ^= (1 << u)

print("Done SA. Best diff:", best_overall[0])
if best_overall[1]:
    n, cur, ed = best_overall[1]
    print(f"Best graph: n={n} res={cur[1]} diam={cur[2]} f={cur[3]} LHS={cur[4]} edges={ed}")
print("Sample tight examples (LHS == f):")
seen = set()
for n, cur, ed in tight_examples:
    key = (n, cur[1], cur[2], cur[3])
    if key not in seen:
        seen.add(key)
        print(f"  n={n} res={cur[1]} diam={cur[2]} f={cur[3]} degs={sorted([sum(1 for e in ed if u in e) for u in range(n)], reverse=True)}")
