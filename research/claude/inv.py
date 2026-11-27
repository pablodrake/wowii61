# Basic invariants for WoWII Conjecture 61 (bitmask graphs)
from collections import deque
import random

def residue(degs):
    d = sorted(degs, reverse=True)
    while d and d[0] > 0:
        k = d.pop(0)
        if k > len(d): raise ValueError("not graphic")
        for i in range(k):
            d[i] -= 1
        if d and min(d[:k] if k else [0]) < 0: raise ValueError("not graphic")
        d.sort(reverse=True)
    return len(d)

def elim_seq(degs):
    d = sorted(degs, reverse=True); E=[]
    while d and d[0] > 0:
        k = d.pop(0); E.append(k)
        for i in range(k): d[i] -= 1
        d.sort(reverse=True)
    return E + d

def degs(nbr): return [bin(m).count('1') for m in nbr]

def diam(nbr):
    n=len(nbr); best=0
    for s in range(n):
        dist=[-1]*n; dist[s]=0; q=deque([s]); seen=1
        while q:
            u=q.popleft()
            m=nbr[u]
            while m:
                lb=m&-m; v=lb.bit_length()-1; m^=lb
                if dist[v]<0:
                    dist[v]=dist[u]+1; seen+=1; best=max(best,dist[v]); q.append(v)
        if seen<n: return -1
    return best

def dists(nbr,s):
    n=len(nbr); dist=[-1]*n; dist[s]=0; q=deque([s])
    while q:
        u=q.popleft()
        for v in range(n):
            if nbr[u]>>v&1 and dist[v]<0: dist[v]=dist[u]+1; q.append(v)
    return dist

def alpha(nbr):
    n=len(nbr); best=[0]
    def rec(cand, size):
        if size+bin(cand).count('1')<=best[0]: return
        if not cand:
            best[0]=size; return
        # pick vertex with max degree in cand
        v=max((i for i in range(n) if cand>>i&1), key=lambda i: bin(nbr[i]&cand).count('1'))
        if bin(nbr[v]&cand).count('1')==0:
            rec(cand&~(1<<v), size+1); return
        rec(cand&~(1<<v)&~nbr[v], size+1)
        rec(cand&~(1<<v), size)
    rec((1<<n)-1,0); return best[0]

def forest_num(nbr):
    """max induced forest via include/exclude with union-find"""
    n=len(nbr); best=[0]
    order=sorted(range(n), key=lambda i:bin(nbr[i]).count('1'))
    def rec(i, S, comp, size):
        if size+(n-i)<=best[0]: return
        if i==n:
            best[0]=size; return
        v=order[i]
        # include v if neighbors in S lie in distinct components
        m=nbr[v]&S; seen=set(); ok=True
        while m:
            lb=m&-m; u=lb.bit_length()-1; m^=lb
            c=comp[u]
            if c in seen: ok=False; break
            seen.add(c)
        if ok:
            newc=dict(comp); lab=v
            for u,c in comp.items():
                if c in seen: newc[u]=lab
            newc[v]=lab
            rec(i+1, S|(1<<v), newc, size+1)
        rec(i+1, S, comp, size)
    rec(0,0,{},0); return best[0]

def from_edges(n, edges):
    nbr=[0]*n
    for a,b in edges: nbr[a]|=1<<b; nbr[b]|=1<<a
    return nbr

def rand_conn(n,p):
    while True:
        nbr=[0]*n
        for a in range(n):
            for b in range(a+1,n):
                if random.random()<p: nbr[a]|=1<<b; nbr[b]|=1<<a
        if diam(nbr)>=0: return nbr

def delete(nbr, v):
    n=len(nbr); keep=[i for i in range(n) if i!=v]; idx={u:i for i,u in enumerate(keep)}
    out=[]
    for u in keep:
        m=0
        for w in keep:
            if nbr[u]>>w&1: m|=1<<idx[w]
        out.append(m)
    return out
