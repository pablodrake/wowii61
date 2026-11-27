# WOWII Conjecture 61, round 3: three directions outside the $R=\alpha$ chain

Target: for each finite connected simple graph $G$ with $n\ge 2$,
$$f(G)\ \ge\ R(G)+\lceil \operatorname{diam}(G)/3\rceil .$$

All scripts are in `claude/round3/`. "Slack" means $f-R-\lceil d/3\rceil$.

## 0. Verdict

- **No proof of the full conjecture.** **No counterexample.**
- Status of the diameters: `codex_final.md` proves $d=7$. It reduces $d=10$ to the split $(1,9)$ with one leaf at $u$. Thus $d=10$, $d=11$ and $d\ge 13$ stay open.
- New results in this round:
  1. **Lemma S (new, tested, not proved).** If $G$ is $G_1$ and $G_2$ glued at one vertex, then $R(G)\le R(G_1)+R(G_2)$. There were no failures in 80,000 tests. With Lemma S, the cut-vertex reduction works at **every** cut vertex of a diametral path, not only at a maximum-degree vertex (Theorem 1).
  2. **Lemma B is true in all tests.** $R(G-v)\ge R(G)-1$ held for each vertex $v$ in 21,251 graphs (about 219,000 deletions). The natural proof path through edges is **false**: deletion of an edge can decrease $R$. The bull graph is the smallest example.
  3. **Direction A, partly negative.** Some maximum induced forest $F$ always had $R(F)\ge R(G)$ (10,500 graphs). But the chain $R(G)\le R(F)\le f-\lceil d/3\rceil$ is **false** for each maximum forest of a 6-vertex graph. Thus a proof through one forest $F=G-X$ alone cannot work.
  4. **Direction C, negative search with a structural reason.** Exact searches at $d=16,19,22,28$ and chains of tight pieces up to $d=28$ found minimum slack $4,5,6,8$ at $d=16,19,22,28$. The graphs that make $f-\alpha$ small ("fat" $C_4$ structures) lose much more than that in $\alpha-R$. For hub chains I measured the exact loss: $\alpha-R=\binom{k+1}{2}$ (the "hub waste").
  5. **The multi-switch form is false.** "$t$ forced, non-isolated vertices at pairwise distance $\ge4$ give $\alpha-R\ge t-1$" fails at $t=3$. The Codex form ($t\ge2\Rightarrow R<\alpha$) had no failures.

## 1. Direction A: a direct bound without $\alpha$

### 1.1 The tree case

For a tree $T$ with diameter $d$, take a diametral path $P$ with $d+1$ vertices. An independent set contains at most $\lceil (d+1)/2\rceil$ vertices of $P$. Thus
$$R(T)\le\alpha(T)\le n-\lfloor (d+1)/2\rfloor = f(T)-\lfloor (d+1)/2\rfloor \le f(T)-\lceil d/3\rceil .$$
This is correct, and it is the reason that trees are easy. In general the problem is that $P$ does not stay inside the forest $F=G-X$.

### 1.2 The forest form $G=F+X$

I tested these statements. $X$ is a minimum feedback vertex set, and $F=G-X$ is a maximum induced forest.

| Statement | Result |
|---|---|
| A1(some): some $F$ has $R(G)\le R(F)$ | true in 6,000 + 3,000 + 1,500 graphs ($n\le 13$) |
| A1(all): each $F$ has $R(G)\le R(F)$ | **false** (for example, 208 failures out of 3,000) |
| A2: some $F$ has $\nu(F)\ge\lceil d/3\rceil$ | **false** (2 failures out of 6,000) |
| Chain: some $F$ has $R(G)\le R(F)\le f-\lceil d/3\rceil$ | **false** (7 failures out of 3,000) |

Note: for a forest, $R(F)\le\alpha(F)=|F|-\nu(F)$. Thus A1 together with A2 for the same $F$ would prove the conjecture. A1 and A2 for the same $F$ failed in 7 of the 6,000 graphs.

**Smallest failure of the chain.** Take the 4-cycle $2\!-\!4\!-\!3\!-\!5\!-\!2$, and add a pendant vertex at $2$ and a pendant vertex at $3$. Then $n=6$, $R=3$, $\alpha=4$, $f=5$, $d=4$, and $f-\lceil d/3\rceil=3$. The maximum forests have $R(F)\in\{2,4\}$. None has $R(F)=3$. But the conjecture holds, with slack 0.

**Conclusion for Direction A.** A1 looks like a true and new statement. It is a slight strengthening of $R\le\alpha$ in the direction of forests. But the residue of one forest $F$ does not carry enough information. A proof must use the edges between $X$ and $F$, or the structure of $G$ along $P$. A1 is recorded as an open statement. It does not give a proof route by itself.

### 1.3 Two simple degree bounds (both too weak)

- Each Havel–Hakimi step removes a vertex of degree at most $\Delta$, and the removed degrees add to $m$. Thus $s(G)=n-R\ge m/\Delta$. The conjecture would need $\mathrm{fvs}\le m/\Delta-\lceil d/3\rceil$. This is false already for $K_n$.
- The path bound $f\ge\alpha+\lceil d/4\rceil$ is sharp in general. For the blow-up of $P_{d+1}$ with classes of size $m\ge2$, $f-\alpha=\lceil (d+1)/4\rceil$ (Section 3.1). Thus no bound of the form $f\ge\alpha+\lceil d/3\rceil$ is true. A proof must use $R<\alpha$ in these graphs.

## 2. Direction B: vertex deletion

### 2.1 Lemma B: $R(G-v)\ge R(G)-1$

Test (`lemB.py`): all graphs with at most 7 vertices, and 20,000 random graphs with 8 to 13 vertices. These are 21,251 graphs and about 219,000 deletions.

| $R(G-v)-R(G)$ | $-1$ | $0$ | $+1$ | $+2$ |
|---|---|---|---|---|
| count | 34,143 | 162,995 | 21,490 | 222 |

There was no value below $-1$. Thus Lemma B is true in all tests.

**The edge route is false.** The natural proof is $R(G-e)\ge R(G)$, applied to the edges at $v$. This is false. In the bull graph (a triangle $0,1,2$ with pendant vertices at $0$ and $2$), $R=3$. Deletion of the edge $02$ gives $P_5$, with $R=2$. Random tests gave 1,630 decreases in 127,687 edge deletions (`edgemono.py`). Lemma B therefore needs a proof that deletes the vertex as a whole. I did not find a proof. I did not check the literature for this statement.

**Use of Lemma B.** Lemma B gives only $R(G)\le R(G-S)+|S|$. For $S=X$ (a feedback vertex set) this gives $R\le\alpha(F)+\mathrm{fvs}$, which is too weak. For an induction, the necessary direction is $R(G)\le R(G-v)$ ("$v$ is safe").

### 2.2 Safe vertices

$v$ is safe if $R(G-v)\ge R(G)$. A vertex of maximum degree is always safe, by (L2). (The only exception in the data is the edgeless graph.) The fraction of safe vertices by degree rank (0 = maximum degree) was:

| rank | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| safe | 0.996 | 0.93 | 0.82 | 0.74 | 0.68 | 0.63 |

In 20,595 of the 21,251 graphs, some vertex of **non-maximum** degree is safe. The reduction in `SYNTHESIS_D1MOD3.md`, Case 1, uses only $R(G)\le R(G-u)$. Thus Case 1 holds for **each safe vertex**: in a minimal counterexample, each safe vertex is an endpoint of each diametral path or separates its endpoints. I found no simple degree rule that identifies the safe vertices.

### 2.3 Lemma S and the reduction at every cut vertex

**Lemma S (conjecture).** Let $G_1,G_2$ be connected and let $G$ be obtained by identifying a vertex of $G_1$ with a vertex of $G_2$. Then
$$R(G)\le R(G_1)+R(G_2).$$

Tests (`onesum.py`, `lemS.py`): 20,000 one-vertex gluings of graphs with at most 6 vertices, and 60,000 gluings of random graphs and trees with at most 14 vertices. There were **no failures**. Equality occurs often, for example $P_3=K_2\cdot K_2$. The stronger form $R(G)\le R(G_1\sqcup G_2)$ is false (deficit up to 3). Thus Lemma S really needs the sum $R(G_1)+R(G_2)$.

Lemma S is the analogue of Codex Inequality (1) (L4), but **without the condition of maximum degree at the cut vertex**.

**Theorem 1 (conditional on Lemma S).** Let $G$ be a minimal counterexample with diametral path $p_0,\dots,p_d$. Let $v=p_a$ with $0<a<d$ be a cut vertex that separates $p_0$ from $p_d$, and let $b=d-a$. Let $G_y$ be induced by $v$ and the component of $G-v$ that contains $p_d$. Let $G_x$ be induced by the remaining vertices. Then:

1. $(a\bmod 3,\ b\bmod 3)\notin\{(1,1),(1,2),(2,1)\}$.
2. $f(G)=f(G_x)+f(G_y)-1$.

*Proof.* $G_x$ and $G_y$ are connected, have at least 2 vertices, and are smaller than $G$. They are isometric subgraphs, because a path that leaves one side must come back through $v$. Thus $\operatorname{diam}(G_x)\ge a$ and $\operatorname{diam}(G_y)\ge b$. By minimality, $f(G_x)-R(G_x)\ge\lceil a/3\rceil$, and the same holds for $G_y$ with $b$.

- Take maximum forests $F_x,F_y$. If both contain $v$, then $F_x\cup F_y$ is a forest of order $f(G_x)+f(G_y)-1$. A cycle through the cut vertex lies on one side. In each other case, $(F_x-v)\cup F_y$ or $F_x\cup(F_y-v)$ gives the same order. Thus $f(G)\ge f(G_x)+f(G_y)-1$.
- Lemma S gives $R(G)\le R(G_x)+R(G_y)$.
- Thus $f(G)-R(G)\ge\lceil a/3\rceil+\lceil b/3\rceil-1$. Write $a=3x+r$ and $b=3y+s$. This is at least $\lceil d/3\rceil$ exactly when $[r>0]+[s>0]-1\ge\lceil (r+s)/3\rceil$. This holds for $(r,s)\in\{(1,1),(1,2),(2,1)\}$. This proves item 1.
- Suppose $f(G)\ge f(G_x)+f(G_y)$. Then $f-R\ge\lceil a/3\rceil+\lceil b/3\rceil\ge\lceil d/3\rceil$, which is a contradiction. This proves item 2. ∎

Item 2 means that no pair of maximum forests "fits together" at $v$. For example, it is false that both sides have a maximum forest without $v$. Also, no maximum forest $F_y$ without $v$ has $F_y+v$ acyclic while some maximum forest of $G_x$ contains $v$.

**Consequences.**
- At $d\equiv 2\pmod 3$, the allowed splits are $(0,2)$ and $(2,0)$ only.
- At $d\equiv 0$, the allowed split is $(0,0)$ only.
- At $d\equiv 1$, the allowed splits are $(0,1)$, $(1,0)$ and $(2,2)$.
- Each such constraint holds at **every** cut vertex on $P$ at the same time. For a long path with many cut vertices, each one must be at an allowed position. For example, suppose that $p_1,p_2,p_4$ are all cut vertices and $d\equiv 0\pmod 3$. Then the position $a=1$ already gives a forbidden split $(1,2)$.
- The 2-connected part is not touched. A minimal counterexample can still be a graph in which the diametral path meets few cut vertices.

Lemma S together with Lemma B are the two most useful open lemmas from this round. Both are pure statements about degree sequences. Lemma S says: for graphic $D_1=D_1'\cup\{a\}$ and $D_2=D_2'\cup\{b\}$, $R(D_1'\cup D_2'\cup\{a+b\})\le R(D_1)+R(D_2)$. This form can be tested and proved by Havel–Hakimi induction, without graphs.

## 3. Direction C: a search for a counterexample at $d=16$

A counterexample at $d=16$ with $R=\alpha-1$ needs $f=\alpha+4$ exactly. Thus it needs the path bound to be sharp ($f-\alpha=\lceil 16/4\rceil$) **and** a residue that is almost $\alpha$.

### 3.1 Structured families (`families.py`, exact dynamic programming)

| family | $d$ | $R$ | $\alpha$ | $f$ | $f-\alpha$ | $\alpha-R$ | slack |
|---|---|---|---|---|---|---|---|
| $P_{17}$ | 16 | 6 | 9 | 17 | 8 | 3 | 5 |
| $P_{17}$ blow-up, $m=2$ | 16 | 8 | 18 | 22 | **4** | 10 | 8 |
| $P_{17}$ blow-up, $m=3$ | 16 | 8 | 27 | 31 | **4** | 19 | 17 |
| hub chain $k=8$, $M=2$ | 16 | 8 | 16 | 21 | 5 | 8 | 7 |
| hub chain $k=8$, $M=10$ | 16 | 44 | 80 | 85 | 5 | 36 | 35 |
| hub chain $k=8$, $M=20$ | 16 | 124 | 160 | 165 | 5 | 36 | 35 |

A hub chain has hubs $h_0,\dots,h_k$, and $M$ vertices of degree 2 between consecutive hubs. Its diameter is $2k$, and $f-\alpha=\lceil (k+1)/2\rceil$.

**Hub waste.** For large $M$ the data gives exactly $\alpha-R=\binom{k+1}{2}$ ($k=4$: 10, $k=6$: 21, $k=8$: 36, $k=10$: 55). The reason: Havel–Hakimi lowers the largest degrees first. Each hub lowers each later hub once, and each such step uses one unit of degree that does not go to an independent vertex. The structures that make the path bound sharp need many pairs of vertices with two or more common neighbors. These pairs have similar, large degrees. Thus the loss in $\alpha-R$ grows like the **square** of the number of fat blocks. The gain in $f-\alpha$ against $d/3$ is only linear.

### 3.2 Exact annealing on layered graphs (`lanneal.c`)

The C program does simulated annealing over graphs with layers $0,\dots,L$ and at most $W$ vertices in each layer. The edges are inside a layer or between consecutive layers. It computes $\alpha$ and $f$ exactly by dynamic programming over the layer order. It computes $R$ and the diameter exactly. I checked the solver against brute force on 400 random graphs, with no mismatch. There were 24 runs: $d_{\min}\in\{16,19,22,28\}$, $W\in\{2,3,4\}$, and penalty $\lambda\in\{0,0.25\}$ on $\alpha-R$.

| $d$ | minimum slack | best graph |
|---|---|---|
| 16 | 4 | $n=18$, $R=7$, $\alpha=9$, $f=17$ (a path with one extra vertex) |
| 19 | 5 | $n=21$, $R=8$, $\alpha=10$, $f=20$ |
| 22 | 6 | $n=24$, $R=9$, $\alpha=12$, $f=23$ |
| 28 | 8 | $n=30$, $R=11$, $\alpha=15$, $f=29$ |

The search always goes to graphs that are almost trees. In these graphs $\alpha-R$ is small, but $f-\alpha$ is about $d/2$.

### 3.3 Chains of tight pieces (`chain3.py`)

Tight graphs with $d\le4$ exist (from the atlas: 6, 90, 23 and 32 graphs at $d=1,2,3,4$). Chains of tight diameter-3 pieces have $f-R$ per piece equal to exactly $d/3$. Thus they are the natural candidates for a counterexample. I glued 2 to 6 tight pieces at diametral endpoints, by identification or by a bridge edge (4,000 chains).

| $d$ | 5 | 6 | 9 | 12 | 15 | 16 | 18 | 21 | 24 | 28 |
|---|---|---|---|---|---|---|---|---|---|---|
| minimum slack | 1 | 1 | 2 | 3 | 4 | 4 | 5 | 6 | 8 | 10 |

For $k$ diameter-3 pieces glued in a chain ($d=3k$), the minimum slack is $k-1$. Each joint lowers $R$ by about one more unit than the subadditivity bound. This is the same effect that Lemma S describes, in a stronger form.

### 3.4 Conclusion for Direction C

A counterexample at $d=16$ needs, at the same time, $f-\alpha=4$ (the sharp path bound) and $\alpha-R\le1$. In all data at $d=16$:
- the graphs with $f-\alpha=4$ have $\alpha-R\ge10$;
- the graphs with $\alpha-R\le3$ have $f-\alpha\ge7$.

The minimum of $(f-\alpha)+(\alpha-R)$ was 10 against the threshold of 5. I found no family in which the slack does not grow linearly with $d$. This is evidence, not proof.

## 4. The multi-switch statement (`lemAC.py`)

Let $t$ be the maximum number of non-isolated vertices that are in every maximum independent set and are at pairwise distance at least 4. Counts of $(t,\alpha-R)$ over 6,000 connected graphs:

| $t$ | $\alpha-R=0$ | 1 | 2 | 3 |
|---|---|---|---|---|
| 0 | 709 | 802 | 4 | 0 |
| 1 | 569 | 2679 | 441 | 3 |
| 2 | **0** | 487 | 259 | 5 |
| 3 | **0** | 21 | 21 | 0 |

- The Codex switch lemma ($t\ge2\Rightarrow R<\alpha$) has no failures.
- The natural extension "$\alpha-R\ge t-1$" is **false**: 21 graphs have $t=3$ and $\alpha-R=1$. An example is the graph6 string `Fk_G_` ($\alpha=4$, $R=3$).
- The form $\alpha-R\ge\lfloor t/2\rfloor$ is consistent with the data, but there are too few cases with $t\ge3$ to support it.

## 5. What to do next

1. **Prove Lemma S.** It is a statement about degree sequences. Theorem 1 then gives the cut-vertex reduction at every cut vertex of a diametral path. A suggested proof path is induction on the Havel–Hakimi steps, with the merged vertex $a+b$ handled as in the proof of (L2).
2. **Prove Lemma B.** Use a proof that deletes the vertex as a whole, because the edge route is false (bull graph).
3. **Treat 2-connected graphs separately.** Theorem 1 does not reach a minimal counterexample in which the diametral path has few cut vertices. In a 2-connected graph each pair of vertices is on a cycle. This may give a better forest bound than $\alpha+\lceil d/4\rceil$.
4. **Make the hub waste rigorous.** A possible lemma: if $s$ pairs of vertices outside a maximum independent set $I$ each have two common neighbors in $I$, are pairwise far apart, and have degrees above the degrees in $I$, then $\alpha-R$ grows quadratically in $s$. Such a lemma would directly attack the region $d\ge16$.

## 6. Files (`claude/round3/`)

| file | content |
|---|---|
| `lemB.py` | Lemma B and safe vertices |
| `edgemono.py` | edge monotonicity (false) |
| `lemAC.py`, `lemA3.py`, `helpers3.py` | Direction A statements and the multi-switch test |
| `onesum.py`, `lemS.py` | Lemma S |
| `pwdp.py`, `t_pwdp.py` | exact $\alpha$ and $f$ by frontier dynamic programming, with a check |
| `families.py` | path blow-ups and hub chains |
| `lanneal.c`, `runs2/` | exact annealing at $d=16$ to $28$ |
| `chain3.py`, `chain3_1.txt` | chains of tight pieces |
