# Written on the Wall II Conjecture 61 — Round 6

Five forced vertices on a length-16 geodesic **can coexist with \(\alpha-R=1\)**. A 40-vertex example has \((d,\alpha,R,f)=(16,9,8,17)\), and the construction gives deficit one at arbitrarily large diameter. At the tight forest value \(f=\alpha+4\), a different example shows that omitting all five forced vertices can cost only one in independence number. Its residue deficit is ten.

The tight diameter-16 case **is proved when the complement of some maximum independent set can be matched into that set**, including for bipartite graphs. In this class the same proof gives \(\alpha-R\ge\lceil t/2\rceil\) whenever a length-\(4t\) geodesic has \(f=\alpha+t\). A second, entirely analytic application covers an infinite family with no such matching. For arbitrary graphs at diameter sixteen, the \((7,9)\) and \((10,6)\) maximum-degree separator splits are excluded in the tight deficit-one regime. The unrestricted tight case remains open.

Write \(A=\alpha(G)\), \(R=R(G)\) for the Havel–Hakimi residue, \(f=f(G)\) for the maximum order of an induced forest, and \(\delta=A-R\). A vertex is *forced* if it belongs to every maximum independent set. Distances between components are taken to be infinite. The target at \(d=16\) is \(f-R\ge6\), so \(\delta=1\) leaves a counterexample only if \(f=A+4\). The distinct regime \(\delta=0,\ f=A+5\) is also possible under the existing bounds. [Round 5](codex_round5.md) · [Packing and residue lemmas](codex_report.md)

## 1. The answer for forced vertices alone

For \(t\ge1\), use \(4t+1\) layers numbered \(0,\ldots,4t\). Every even layer is a singleton and every odd layer is a clique. Use complete joins between consecutive layers and no other interlayer edges. Taking one vertex in each layer gives a geodesic of length \(4t\), which is the diameter.

An independent set uses at most one vertex from each layer and its occupied layers are independent on the layer path. The only set of \(2t+1\) independent layer positions consists of all even positions. Thus the graph has a unique maximum independent set \(I\), and all \(p_{4i}\) are forced. An independent set \(J\) using one vertex from each odd layer has size \(A-1\). Hence deleting any nonempty subset of \(I\) decreases \(\alpha\) by exactly one. The graph induced by \(I\triangle J\) is a single path of length \(4t\).

The forest number is \(4t+1\). The geodesic gives the lower bound. If a forest takes two vertices from any odd layer, it must omit both neighboring even vertices to avoid triangles. A set of \(k\) doubled odd layers has at least \(k\) distinct neighboring even layers. The omissions pay for the \(k\) extra vertices above one per layer.

For the residue, use
\[
\sum_{v\in V(G)}\frac{1}{1+\deg(v)}\le R(G)\le A.
\]
Take all odd clique sizes \(b=4t\). The odd layers alone contribute \(2t\,b/(b+2)>2t-1\), so \(R\ge2t\). The two-distant-forced-vertices lemma gives \(R\le A-1=2t\). For completeness, if \(R=A\), actual maximum-degree deletions preserve \(\alpha=R=A\), and all surviving maximum independent sets remain maximum in the original graph. Track two forced vertices initially at distance at least four until the first isolation. The tracked vertex about to be isolated is a leaf \(x\) at the vertex \(u\) about to be deleted. Its distant partner \(y\) is still nonisolated and has a neighbor \(w\). Replace \(xu,yw\) by \(xy,uw\) and then delete \(u\). Independent sets in the resulting graph map to independent sets omitting \(y\) in the graph before the switch. Replace \(y\) by the now-isolated \(x\) if needed. The degrees were unchanged by the switch, so maximum-degree deletion bounds the original residue by \(A-1\), a contradiction. This argument also applies to two forced nonisolated vertices in different components. [Favaron–Mahéo–Saclé on the residue bounds](https://doi.org/10.1002/jgt.3190150107) · [Round 5 switch proof](codex_round5.md)

At \(t=4\), the eight odd clique sizes \((1,1,4,5,5,5,5,5)\) already suffice. Python gives \(n=40,\ A=9,\ R=8,\ f=17\). The vertex \(p_{12}\) has maximum degree ten and separates the geodesic into arms of lengths four and twelve. Deleting it gives \(\alpha=R=8\). This shows that a forced maximum-degree separator can consume the entire deficit while preserving \(R\). The construction also rules out any growing lower bound on \(\delta\) from geodesic forcedness alone. It has \(f-A=2t\).

## 2. The alternating-component obstruction survives tightness

Use the same layer path \(0,\ldots,16\), now with **independent** bags of size two except for bag 1, which has size three. Keep the complete joins between consecutive layers. A maximum independent set uses all vertices in every occupied bag. The union \(I\) of the even bags has size 18. If an independent set uses \(k>0\) odd bags, at least \(k+1\) even bags are excluded. It then loses at least \(2k+2\) even vertices and gains at most \(2k+1\) odd vertices, so \(I\) is the unique maximum. The union \(J\) of the odd bags has size 17 and omits every even vertex. The graph on \(I\triangle J\) is connected and has imbalance one.

The exact values are \(R=8\) and \(f=22=A+4\). The forest value is certified by the following recurrence, independently checked by the repository's frontier dynamic program. Let \(x_i\) be the number selected in layer \(i\), with zero counts outside the path. For independent bags an induced forest is equivalent to
\[
x_{i-1}+x_{i+1}\le1\quad\text{whenever }x_i\ge2.
\]
Necessity follows from a four-cycle using two vertices in the middle bag and two in its neighboring bags. For sufficiency, each run of positive counts has singletons in its interior, and a nonsingleton end can only attach to one singleton. A run of one bag has no edges. For clique bags one additionally restricts \(x_i\le2\), and \(x_i=2\) in a clique requires both neighboring counts to be zero. This gives the same sufficiency argument, with isolated selected edges in clique bags. The recurrence keeps the last two counts, tries every next count, and tests the condition centered on the middle of the three. A terminal zero tests the final bag. This proves the optimum for the stated input without any assumption about maximum independent-set masks.

Thus even under tightness, one alternating component of imbalance one can span all five anchors and jointly account for every omission. In particular, the two-target switch from Round 5 cannot be justified by a general claim that deleting two forced anchors drops \(\alpha\) by two. The example itself has ample residue loss, so the obstruction concerns the independence-number step of the switch. The same Python recurrence and frontier check verified the family with these bag sizes for \(1\le t\le8\).

## 3. Residue over an arbitrary vertex partition

For every partition \(V(G)=V_1\sqcup\cdots\sqcup V_m\),
\[
R(G)\ \le\ \sum_i R(G[V_i]). \tag{1}
\]
Cross edges are arbitrary. This strengthens the comparisons for disjoint unions and bridge joins used in earlier rounds.
Induct on \(|V(G)|\). An edgeless graph is immediate. Choose a positive maximum-degree vertex \(v\in V_1\). In its part, perform the arbitrary-position layoff of its **internal** degree, decrementing the largest internal degrees in \(G[V_1]-v\). Outside its part, decrement exactly the original neighbors of \(v\). The internal layoff gives a graphic list on labeled surviving vertices in \(V_1\). Realize it there, keep all other parts unchanged, and keep the original cross edges except those incident to \(v\). The resulting graph \(G'\) has exactly the list from the chosen decrements on the total degrees.

Ordinary Havel–Hakimi on the total list also removes \(v\)'s degree, then decrements the largest surviving entries. Its list is majorized by \(D(G')\), because moving a decrement from a smaller to a larger entry makes the list less concentrated. Thus \(R(G)\le R(G')\). Induct on \(G'\) with the remaining labeled parts. All internal residues except the first are unchanged. The first is at most \(R(G[V_1])\) by the arbitrary-position layoff bound. These comparisons give (1). [Favaron–Mahéo–Saclé on majorization](https://doi.org/10.1002/jgt.3190150107) · [Hiller, Corollary 3.1](https://arxiv.org/pdf/2206.05820)

Equivalently, \(n-R\) is superadditive on induced vertex partitions. In terms of deficits, (1) yields
\[
\delta(G)\ \ge\ \sum_i\delta(G[V_i])-\left(\sum_i\alpha(G[V_i])-\alpha(G)\right).
\]
The independence penalty can matter. Joining two disjoint \(P_5\)'s with every cross edge gives \((\alpha,R)=(3,2)\), while each piece has \((3,2)\) on its own. The total deficit is one, and the two parts have combined deficit two. Duplicating an endpoint of \(P_5\) as an adjacent true twin raises \(R\) from two to three while leaving \(\alpha=3\).

## 4. A linear deficit theorem for tight geodesics

**Theorem.** Suppose \(P=p_0,\ldots,p_{4t}\) is a geodesic, \(t\ge1\), and \(f(G)=\alpha(G)+t\). If there is a matching from \(V(G)\setminus I\) into some maximum independent set \(I\) which saturates \(V(G)\setminus I\), then
\[
\delta(G)\ \ge\ \left\lceil \frac t2\right\rceil.
\]
In particular, at diameter \(4t\) this proves \(f-R\ge\lceil4t/3\rceil\) in the tight regime for this class. The matching hypothesis holds in any bipartite graph. By Kőnig's theorem there is a matching of size \(|V(G)\setminus I|\), and every edge of a matching must meet the cover \(V(G)\setminus I\). A matching of that size meets the cover exactly once per edge.

### Every tight four-edge segment supplies an induced cycle with two attached leaves

First, every \(p_{4i}\) is forced. If \(p_{4i}\notin I\), choose one vertex outside \(I\) from each path edge with position pair
\[
(4j,4j+1)\quad (0\le j<i),\qquad
(4j+3,4j+4)\quad (i\le j<t).
\]
The selected vertices and \(p_{4i}\) have pairwise distance at least three. Together with \(I\) they form a star forest with \(t+1\) added vertices.

Fix a block \(p_{4i},\ldots,p_{4i+4}\). Its two odd positions \(p_{4i+1},p_{4i+3}\) lie outside \(I\). Choose both, and choose just the left odd position of each earlier block and the right odd position of each later block. Except for the selected pair in the fixed block, the selected centers are at pairwise distance at least three. They have no common \(I\)-neighbors and no edges between centers. Adding all \(t+1\) centers to \(I\) therefore induces a cycle only if the selected pair has two distinct common neighbors \(c_1,c_2\in I\). Tightness forces those neighbors to exist.

Relative to the first vertex of the block, the six vertices in order
\[
p_{4i},\ p_{4i+1},\ c_1,\ c_2,\ p_{4i+3},\ p_{4i+4}
\]
have distance-layer coordinates \(0,1,2,2,3,4\) measured from \(p_0\) and shifted by \(4i\). The common neighbors' coordinate is forced by their adjacency to both centers. The induced edges are exactly \(01,12,13,24,34,45\) in this six-vertex labeling, since \(I\) is independent and a graph edge changes the distance layer by at most one.

### One fixed-size residue certificate

Let \(M\) be a matching across \(I\) and its complement, and suppose the two centers are matched. Take the six vertices and add each of their \(M\)-partners, when present. Call the resulting induced graph \(B\). Its residue satisfies
\[
R(B)\ \le\ |I\cap V(B)|-1. \tag{2}
\]
Here is a finite certificate for (2) on graphs of order at most twelve. It is the same certificate at every diameter.

- Process the six core vertices in order. A vertex in \(I\) may be unmatched. An internal pair must use one of the six displayed edges. An external mate is a new vertex on the opposite side of \(I\) and in the same or an adjacent layer. Its matching edge is required.
- All edges on the six core vertices are fixed. Among pairs involving a new vertex, allow each edge not already required if its layer difference is at most one and its two ends are not both in \(I\).
- For every subset of these optional edges, compute the ordinary Havel–Hakimi residue from the degree list. The exact check in Section 7 has **3,568** matching and layer profiles and **982,447,844** degree-list instances. Every residue is strictly smaller than the size of the indicated independent side. The Python-only bipartite check also passed, with **4,515,586** instances.

The closure under \(M\) is exact because \(M\) is a matching. The procedure permits even the layer \(-1\) at the first block as a conservative superset. In each actual \(B\), every vertex outside \(I\) is matched within \(B\). Thus \(\alpha(B)=|I\cap V(B)|\), and (2) gives a genuine unit deficit for the part.

Both attached leaves matter in the certificate. In the labeling above, keep just the first five core vertices and add vertices \(5,6\) with edges \(15,36\). The independent side is \(\{0,2,3,5\}\), and the matching \(\{15,24,36\}\) saturates the other side. The resulting graph has \(R=\alpha=4\). It refutes the one-leaf version of (2).

### Summing the losses

Choose the blocks indexed \(0,2,4,\ldots\), giving \(\lceil t/2\rceil\) groups. Each group's layers lie in \([4i-1,4i+5]\), so these groups have disjoint vertex sets. The unused vertices are closed under \(M\), and their induced graph has independence number equal to the size of its part of \(I\), by the same matching argument. Apply (1) and (2), then sum. This proves the theorem.

There is also a version for a matching \(M\) leaving a set \(U\subseteq V(G)\setminus I\) unmatched. Let \(b\) be the number of anchored blocks whose two centers are matched. One parity of block indices supplies at least \(\lceil b/2\rceil\) eligible groups. Partition off \(U\); the remaining unused vertices are closed under \(M\). The same proof gives
\[
\delta(G)\ \ge\ \left\lceil b/2\right\rceil-R(G[U]).
\]
This is a direct residue mechanism whenever the unmatched vertices have small residue. It also identifies the limitation for the unrestricted case. The complement of a maximum independent set need not have a saturating matching even when the graph is tight. For example, take all even bags of size two and all odd bags to be \(K_5\)'s in the length-16 complete layer join. This has \(n=58,\ (d,\alpha,R,f)=(16,18,7,22)\), and its cover of size 40 cannot be matched into 18 vertices.

## 5. An analytic partition bound without a saturating matching

For any \(t\ge1\), use the complete layer joins on \(0,\ldots,4t\) with independent even bags of size two and arbitrary nonempty odd clique bags. Then \(\alpha=4t+2\), since using \(k>0\) odd bags gains \(k\) vertices and excludes at least \(2(k+1)\) even vertices. I claim \(R\le3t+2\), hence \(\delta\ge t\).
Partition along the layers into four-layer blocks and the final independent bag. Each block has widths \((2,b,2,c)\), with the two odd bags cliques. The four even vertices are its unique maximum independent set. The degrees in the four layers are \(b,b+3,b+c,c+1\), respectively. If the second even bag has maximum degree, delete one of its vertices for an upper bound of three on the original residue. Otherwise, for \(b\ge2\) the left clique has maximum degree. Deleting one of its vertices preserves the block form and reduces \(b\). For \(b=1,\ c\ge3\) the second even bag has maximum degree. The two remaining cases \((b,c)=(1,1),(1,2)\) have residue three by direct Havel–Hakimi calculation. This proves the block bound. The final bag contributes two, so (1) proves the claim. Since \(f-\alpha\ge t\), these graphs satisfy the conjecture at all their diameters \(4t\).

## 6. Diameter-sixteen deletion and splitting

Assume \(d=16,\ R=A-1,\ f=A+4\), and let \(u\) have maximum degree. If \(H=G-u\) has components \(C_i\), then
\[
A-1=R(G)\ \le\ R(H)\ \le\ \sum_i R(C_i)\ \le\ \alpha(H)\ \le\ A.
\]
If \(\alpha(H)=A-1\), all inequalities up to \(\alpha(H)\) are equalities and every \(C_i\) has zero deficit. In this case \(u\) is forced. It has no leaf neighbor, since replacing \(u\) in a maximum independent set by that leaf would produce another maximum independent set. If \(\alpha(H)=A\), its maximum independent sets are maximum in \(G\). In particular, each surviving anchor is forced in its individual component.

For a separator \(u\) on the path, let \(a,b\) be the arm lengths, orienting the pair as needed. The components containing the endpoints supply at least \(\lceil(a-1)/3\rceil,\lceil(b-1)/3\rceil\) above their respective residues. This uses the theorem through fifteen for components of diameter at most fifteen and \(f-R\ge\lfloor d/4\rfloor+1\) at larger diameters. The stated arm lower bounds are at most five. Any third component with an edge contributes at least one more. The only splits with total at most five are
\[
(a,b)=(1,15),(4,12),(7,9),(10,6),(13,3).
\]
They all have \(a\equiv1\) and \(b\equiv0\pmod3\). For any such hypothetical case both component gains are exact, the other components are singleton, and \(R(G)=R(H)=\sum_iR(C_i)\).

Write \(S=C_a+u,\ L=C_b+u\) for the rooted arms. The length-\(a\) rooted arm \(S\) has gain at least \(\lceil a/3\rceil\) over its residue. If \(f(S)=f(C_a)\), put \(S\) in one part of (1) and the other components of \(H\) in the remaining parts. Combining their forests with a forest in \(S\) omitting \(u\) gives a gain of six over \(R(G)\). Consequently \(f(S)=f(C_a)+1\). If the length-\(b\) rooted arm could also increase its forest number by one when \(u\) returns, the two extending forests and the singleton components would combine with \(u\). Any cycle would have to stay in a rooted arm, since the arms meet just at \(u\). This would again give six. Thus
\[
f(L)=f(C_b)=R(C_b)+b/3. \tag{3}
\]

**The two middle splits are excluded.** If \(\alpha(H)=A\) for \((7,9)\) or \((10,6)\), both arms contain two surviving forced anchors at distance at least four, and the anchors are nonisolated because their path segments remain. The two-forced-vertices lemma in each component gives \(\sum_i R(C_i)\le A-2\). This is impossible. In the \(\alpha(H)=A-1\) case, restricting a maximum independent set of \(G\) shows that \(u\) can be added to a maximum independent set of each arm component. Thus \(\alpha(L)=\alpha(C_b)+1\). By zero deficit on \(C_b\) and (3) the rooted arm has \(f(L)-\alpha(L)=b/3-1\). For \(b=6\) this is one, but a length-six geodesic requires at least two. For \((7,9)\), \(\alpha(H)=A-1\) was already impossible because the root is at an odd index adjacent to a forced anchor.

**The \((4,12)\) split remains in the forced-root branch.** The short component would have \(R(C_a)=\alpha(C_a)\), \(f(C_a)=\alpha(C_a)+1\), and diameter three. Indeed its path has length three, while a diameter of at least four would give \(f-R\ge2\). Its rooted graph \(S\) has \(f(S)=\alpha(S)+1\) and diameter four. The rooted long arm \(L\) has \(f(L)=\alpha(L)+3\) and diameter twelve, by the path bound in each case. Both rooted arms must have deficit exactly one. Their diameters imply \(R(S)\le\alpha(C_a)\) and \(R(L)\le\alpha(C_b)\) by the earlier diameter theorems, while (1), applied with each rooted arm in turn, gives the reverse inequalities. The problem here is to gain one more unit at the join or in either local residue calculation. A focused sufficient lemma would assert that deleting a diametral endpoint from a graph of diameter four with \(f=\alpha+1\) always leaves positive deficit. I found no counterexample in the connected atlas through seven vertices or in 30,000 random five-layer graphs on 5–14 vertices. Among the diameter-four tests, 78 atlas and 19,640 random pointed occurrences had \(R(S-u)=\alpha(S-u)=\alpha(S)-1\), and none had \(f(S)=\alpha(S)+1\). This is an open local implication in the argument.

For \((1,15)\) and \((13,3)\), the odd root index forces \(\alpha(H)=A\). The four surviving anchors on the same long path side give one unit of deficit there by the distant-pair lemma. The second unit is open. In the \((1,15)\) split the short arm is a singleton, and the rooted length-15 arm has independence number \(\alpha(C_b)\). If it had one more, it would give a maximum independent set of \(G\) omitting the forced singleton endpoint. Thus this rooted arm already has \(f-\alpha=4\) and \(\delta=1\), as follows from (3), the diameter bound and (1). In a smallest tight deficit-one counterexample of diameter sixteen, its diameter must be fifteen, since sixteen would give a smaller counterexample of the same type.

**Endpoint and nonseparator deletions.** A max-degree endpoint is forced. The remaining path has length fifteen, so its component contributes at least five above its residue. No other component can have an edge, and a singleton would be a leaf at the forced root. Hence \(H\) is connected, \(R(H)=\alpha(H)=A-1,\ f(H)=f(G)=A+4\), and \(\operatorname{diam}(H)\) is between fifteen and nineteen. No maximum forest of \(H\) extends by \(u\). If its diameter is fifteen, all neighbors of \(u\) lie at distance exactly fifteen from \(p_{16}\) in \(H\). These conclusions also hold when an internal or off-path forced maximum-degree vertex leaves both endpoints connected, except that the surviving component has diameter at least sixteen. At a nonseparator where \(\alpha(H)=A\), the surviving endpoint component has diameter at least sixteen and forest gain over its independence number at most four. The path bound forces its diameter to be exactly sixteen and its gain exactly four. It has deficit at most one by the residue chain, and deficit at least one by tight forcedness. That deletion is excluded by minimality within the tight deficit-one regime alone.

The remaining branches require a residue argument beyond the matching certificate or a way to control the nonextendible forest after a forced deletion. Counting distant forced anchors or their independent-set exchange components is insufficient, even before the forest extension is considered.

## 7. Reproducible checks
The table lists exact invariants. The two \(P_5\)'s use eleven private \(K_5\) blocks between their midpoints, with bridges through one portal per block. The \(K_{2,3}\) chain shares successive endpoints of the diameter-four pieces with two pendant vertices.

| Graph | Diameter | \(\alpha\) | \(R\) | \(f\) |
|---|---:|---:|---:|---:|
| \(P_{17}\) | 16 | 9 | 6 | 17 |
| Four \(P_3\)'s sharing one endpoint | 4 | 5 | 4 | 9 |
| Four \(K_{2,3}\) pieces with pendant endpoints | 16 | 17 | 8 | 21 |
| Two \(P_5\)'s with intervening \(K_5\)'s | 16 | 17 | 15 | 32 |
| Round 5 actual switch example, before the switch | 16 | 17 | 16 | 32 |
| Round 5 joint omission example | 16 | 16 | 15 | 31 |
| Forced odd-clique layers, 40 vertices | 16 | 9 | 8 | 17 |
| Tight independent layers with one size-three bag | 16 | 18 | 8 | 22 |
| Tight layers with odd \(K_5\)'s | 16 | 18 | 7 | 22 |

I exhausted the \(5^8=390{,}625\) width vectors with odd clique sizes one through five and singleton even layers. There were **89** with deficit one, all with \(f-\alpha=8\) by Section 1. Separately, I sampled **30,000** width-one-to-four complete layer joins, with 10,000 independent-bag, 10,000 mixed, and 10,000 even-independent trials. The numbers of tight graphs in those modes were **1,030**, **13**, and **1,990**, and their minimum deficits were **9**, **13**, and **8**, respectively. The search was limited to complete joins. I also checked (1) on all 57,575 two-part vertex partitions of the connected graphs in the NetworkX atlas through seven vertices.

Save the following Python block as a script and run it from the workspace root with Python 3.10. The default run checks the examples and the searches. The flag `--python-certificate` checks the complete finite certificate for (2) using ordinary Python, and adding `--bipartite` runs the smaller bipartite check. I ran the latter in Python and the full check using the accelerated verifier below. Python generates the full profile stream with `--profiles`. The optional `--partition-check` and `--short-arm-search` flags reproduce the two atlas checks and the pointed five-layer search, using NetworkX.

```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random
from fractions import Fraction
import sys

sys.path[:0] = ['claude', 'claude/round3']
from inv import alpha, degs, delete, diam, dists, elim_seq, from_edges, residue
from pwdp import alpha_number, forest_number

CORE = {(0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5)}


def matching_profiles(todo, layer, independent, matching):
    if not todo:
        yield layer, independent, matching
        return
    v, *rest = todo
    if v in independent:
        yield from matching_profiles(rest, layer, independent, matching)
    for w in rest:
        if (v, w) in CORE:
            yield from matching_profiles(
                [x for x in rest if x != w], layer, independent,
                matching + [(v, w)])
    for position in range(layer[v] - 1, layer[v] + 2):
        w = len(layer)
        new_independent = independent | ({w} if v not in independent else set())
        yield from matching_profiles(
            rest, layer + [position], new_independent, matching + [(v, w)])


def profiles(bipartite=False):
    for layer, independent, matching in matching_profiles(
            list(range(6)), [0, 1, 2, 2, 3, 4], {0, 2, 3, 5}, []):
        n = len(layer)
        required = CORE | set(matching)
        optional = [
            (v, w) for v, w in combinations(range(n), 2)
            if w >= 6 and (v, w) not in required
            and abs(layer[v] - layer[w]) <= 1
            and not (v in independent and w in independent)
            and (not bipartite or ((v in independent) != (w in independent)))
        ]
        degrees = degs(from_edges(n, required))
        yield len(independent), degrees, optional


@lru_cache(None)
def sorted_residue(degrees):
    return residue(degrees)


def python_certificate(bipartite):
    graphs = 0
    for count, (a, degrees, optional) in enumerate(profiles(bipartite), 1):
        for mask in range(1 << len(optional)):
            if mask:
                changed = (mask & -mask).bit_length() - 1
                v, w = optional[changed]
                shift = 1 if ((mask ^ (mask >> 1)) >> changed) & 1 else -1
                degrees[v] += shift
                degrees[w] += shift
            assert sorted_residue(tuple(sorted(degrees))) < a, (count, mask, degrees)
        graphs += 1 << len(optional)
    print('certificate:', count, graphs, flush=True)


def bag_graph(widths, cliques=()):
    layers = []
    n = 0
    for width in widths:
        layers.append(range(n, n + width))
        n += width
    edges = [(v, w) for left, right in zip(layers, layers[1:])
             for v in left for w in right]
    for i in cliques:
        edges.extend(combinations(layers[i], 2))
    return from_edges(n, edges), layers


def bag_alpha(widths, cliques):
    omit = use = 0
    for i, width in enumerate(widths):
        weight = min(1, width) if i in cliques else width
        omit, use = max(omit, use), omit + weight
    return max(omit, use)


def bag_forest(widths, cliques):
    states = {(0, 0): 0}
    for i, width in enumerate([*widths, 0]):
        limit = min(2, width) if i in cliques else width
        new = {}
        for (left, center), size in states.items():
            for right in range(limit + 1):
                if center >= 2 and (
                        left + right > (0 if i - 1 in cliques else 1)):
                    continue
                key = (center, right)
                new[key] = max(new.get(key, 0), size + right)
        states = new
    return max(states.values())


def exact(graph):
    n = len(graph)
    adj = [{w for w in range(n) if mask >> w & 1} for mask in graph]
    return diam(graph), alpha_number(adj, list(range(n))), residue(degs(graph)), \
        forest_number(adj, list(range(n)))


def forced(graph, vertices):
    adj = [{w for w in range(len(graph)) if mask >> w & 1} for mask in graph]
    order = list(range(len(graph)))
    a = alpha_number(adj, order)
    return [v for v in vertices if alpha_number(
        [s - {v} for s in adj], [w for w in order if w != v]) == a - 1]


def graph_checks():
    for t in range(1, 9):
        p, _ = bag_graph([1] * (4*t + 1))
        assert exact(p)[1::2] == (2*t + 1, 4*t + 1)
        assert forced(p, list(range(0, 4*t + 1, 4))) == list(range(0, 4*t + 1, 4))
        o = set(range(1, 4*t, 2))
        g, layers = bag_graph([4*t if i in o else 1 for i in range(4*t+1)], o)
        assert residue(degs(g)) == 2*t
        assert sum(Fraction(1, d+1) for d in degs(g)) > 2*t-1
        assert dists(g, layers[0][0])[layers[-1][0]] == 4*t
        widths = [2] * (4*t+1)
        widths[1] = 3
        h, layers = bag_graph(widths)
        assert exact(h)[1::2] == (4*t+2, 5*t+2)
        assert residue(degs(h)) <= 3*t+2
        assert all(v in forced(h, layers[i]) for i in range(0, 4*t+1, 4)
                   for v in layers[i])
        assert sum(widths[1::2]) == 4*t+1
        if t == 4:
            print('alternating tight example:', exact(h))

    odd = set(range(1, 16, 2))
    widths = [1] * 17
    widths[1::2] = [1, 1, 4, 5, 5, 5, 5, 5]
    g, layers = bag_graph(widths, odd)
    assert exact(g) == (16, 9, 8, 17)
    anchors = [layers[i][0] for i in range(0, 17, 4)]
    assert forced(g, anchors) == anchors
    u = layers[12][0]
    assert degs(g)[u] == max(degs(g))
    h = delete(g, u)
    assert exact(h)[1:3] == (8, 8)
    print('forced d16 example:', len(g), exact(g), elim_seq(degs(g)))
    print('after deleting forced max-degree vertex:', exact(h)[:3])

    wheels, _ = bag_graph([3 if i % 4 == 2 else 1 for i in range(17)])
    assert exact(wheels) == (16, 17, 8, 21)
    star = from_edges(9, [(0, i) for i in range(1, 5)]
                      + [(i, i+4) for i in range(1, 5)])
    assert exact(star) == (4, 5, 4, 9)
    assert forced(star, [5, 6, 7, 8]) == [5, 6, 7, 8]
    print('K2,3 chain and star of P3s:', exact(wheels), exact(star))

    edges = [(i, i+1) for i in range(14)]
    end = 15
    for portal in range(14):
        edges.extend(combinations([portal, *range(end, end+4)], 2))
        end += 4
    first = from_edges(end+3, edges + [(0, end), (14, end+1), (14, end+2)])
    # Process each portal's private clique before its successor.
    order = [v for p in range(14) for v in [p, *range(15+4*p, 19+4*p)]]
    order += [14, end, end+1, end+2]
    adj = [{w for w in range(len(first)) if mask >> w & 1} for mask in first]
    assert (diam(first), alpha_number(adj, order), residue(degs(first)),
            forest_number(adj, order)) == (16, 17, 16, 32)

    x, y, other = end, end+1, end+2
    switched = from_edges(end+3, edges + [(x, y), (0, 14), (14, other)])
    assert degs(first) == degs(switched)
    for graph, expected in [(first, (17, 16)), (switched, (16, 16))]:
        adj = [{w for w in range(len(graph)) if (mask >> w) & 1 and w != 0}
               for mask in graph]
        assert (alpha_number(adj, order[1:]), residue(degs(delete(graph, 0)))) == expected
    edges = [(i, i+1) for i in range(4)]
    previous = 2
    for start in range(5, 70, 5):
        edges.append((previous, start))
        edges.extend(combinations(range(start, start+5), 2))
        previous = start
    second = from_edges(70, edges)
    assert exact(second) == (16, 16, 15, 31)
    assert forced(second, [0, 4]) == [0, 4]
    assert exact(delete(delete(second, 4), 0))[1] == 15
    edges = [(i, i+1) for i in range(4)] + [(i, i+1) for i in range(60, 64)]
    previous = 2
    for start in range(5, 60, 5):
        edges.append((previous, start))
        edges.extend(combinations(range(start, start+5), 2))
        previous = start
    two_paths = from_edges(65, edges + [(previous, 62)])
    assert exact(two_paths) == (16, 17, 15, 32)
    print('Round 5 examples and two P5s:', (16, 17, 16, 32),
          exact(second), exact(two_paths))

    dense, _ = bag_graph([5 if i in odd else 2 for i in range(17)], odd)
    assert exact(dense)[0:2] == (16, 18)
    assert exact(dense)[3] == 22 and len(dense)-18 > 18
    print('tight example without a saturating matching:', exact(dense))

    for b, c in product(range(1, 3), repeat=2):
        g, _ = bag_graph([2, b, 2, c], {1, 3})
        assert residue(degs(g)) == 3


    one_leaf = from_edges(7, CORE - {(4, 5)} | {(1, 5), (3, 6)})
    assert (alpha(one_leaf), residue(degs(one_leaf))) == (4, 4)
    p5 = from_edges(5, [(i, i+1) for i in range(4)])
    twins = from_edges(6, [(i, i+1) for i in range(4)] + [(3, 5), (4, 5)])
    assert (alpha(p5), residue(degs(p5)), alpha(twins), residue(degs(twins))) == (3, 2, 3, 3)
    joined = from_edges(10, [(offset+i, offset+i+1) for offset in (0, 5) for i in range(4)]
                        + list(product(range(5), range(5, 10))))
    assert (alpha(joined), residue(degs(joined))) == (3, 2)

    # Exhaust all odd-clique width changes through five while checking HH.
    hits = 0
    for widths in product(range(1, 6), repeat=8):
        d = ([widths[0], widths[-1]]
             + [a+b for a, b in zip(widths, widths[1:])]
             + [a+1 for a in widths for _ in range(a)])
        hits += residue(d) == 8
    print('odd-clique width vectors and deficit-one hits:', 5**8, hits)

    rng = Random(6106)
    counts = Counter()
    minimum = {}
    for mode in ('independent', 'mixed', 'even-independent'):
        for _ in range(10000):
            widths = [rng.randint(1, 4) for _ in range(17)]
            cliques = {i for i in range(17) if rng.randrange(2)
                       and (mode == 'mixed' or mode == 'even-independent' and i % 2)}
            a = bag_alpha(widths, cliques)
            f = bag_forest(widths, cliques)
            graph, _ = bag_graph(widths, cliques)
            delta = a - residue(degs(graph))
            if counts[mode, 'sampled'] < 30:
                assert exact(graph) == (16, a, a-delta, f)
            counts[mode, 'sampled'] += 1
            if f == a+4:
                counts[mode, 'tight'] += 1
                minimum[mode] = min(minimum.get(mode, delta), delta)
    print('layered sample:', counts, minimum)


def partition_check():
    import networkx as nx

    count = 0
    for graph in nx.graph_atlas_g():
        n = len(graph)
        if n < 2 or not nx.is_connected(graph):
            continue
        r = residue([degree for _, degree in graph.degree()])
        for mask in range(1, (1 << n)-1, 2):
            a, b = ([v for v in graph if (mask >> v) & 1 == side] for side in (0, 1))
            assert r <= sum(residue([degree for _, degree in graph.subgraph(part).degree()])
                            for part in (a, b))
            count += 1
    print('atlas two-part partitions:', count, flush=True)


def pointed_short_search():
    import networkx as nx

    counts = Counter()
    rng = Random(6104)

    def check(graph, model):
        if diam(graph) != 4:
            return
        a = alpha(graph)
        for u in range(len(graph)):
            if max(dists(graph, u)) != 4:
                continue
            h = delete(graph, u)
            if residue(degs(h)) != a - 1 or alpha(h) != a - 1:
                continue
            counts[model, 'equality-deletions'] += 1
            if forest_number([{v for v in range(len(graph)) if m >> v & 1}
                              for m in graph], list(range(len(graph)))) == a + 1:
                counts[model, 'tight'] += 1

    for graph in nx.graph_atlas_g():
        if len(graph) >= 5:
            check(from_edges(len(graph), graph.edges()), 'atlas')
    for _ in range(30000):
        layers = [[i] for i in range(5)]
        n = rng.randint(5, 14)
        for v in range(5, n):
            layers[rng.randrange(1, 4)].append(v)
        edges = {(i, i+1) for i in range(4)}
        for i, layer in enumerate(layers):
            next_layer = layers[i + 1] if i < 4 else []
            for v, w in combinations(layer + next_layer, 2):
                if rng.random() < rng.uniform(.25, .75):
                    edges.add((v, w))
        check(from_edges(n, edges), 'random')
    assert counts['atlas', 'tight'] == counts['random', 'tight'] == 0
    print('short-arm search:', counts, flush=True)


if __name__ == '__main__':
    if '--profiles' in sys.argv:
        for a, degrees, optional in profiles():
            print(len(degrees), a, len(optional), *degrees,
                  *(coordinate for edge in optional for coordinate in edge))
    elif '--partition-check' in sys.argv:
        partition_check()
    elif '--short-arm-search' in sys.argv:
        pointed_short_search()
    elif '--python-certificate' in sys.argv:
        python_certificate('--bipartite' in sys.argv)
    else:
        graph_checks()
```
For a faster full run, save the next block as `verify.cpp`. It enumerates optional edges from the Python stream and caches residues by the degree histogram. Packing the histogram into hexadecimal digits is exact because the maximum group order is twelve. Changing a degree from \(d\) to \(d+1\) moves one count between consecutive digits, adding \(15\cdot16^d\) to the code. The enumeration is deterministic.

```powershell
clang++ -D_CRT_SECURE_NO_WARNINGS -std=c++17 -O3 verify.cpp -o verify.exe
py -3.10 checks.py --profiles | .\verify.exe
```

```cpp
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <unordered_map>
#include <vector>

std::unordered_map<uint64_t, int> residues;
std::vector<std::array<int, 2>> edges;
uint64_t histogram;
uint64_t checked = 0;
int degrees[12], order, independent_size;

int residue(uint64_t histogram_code) {
    auto found = residues.find(histogram_code);
    if (found != residues.end()) return found->second;

    int sequence[12], length = 0;
    for (int degree = 11; degree >= 0; --degree) {
        int count = (histogram_code >> (4 * degree)) & 15;
        for (int i = 0; i < count; ++i) sequence[length++] = degree;
    }

    int left = 0;
    while (left < length && sequence[left] > 0) {
        int removed = sequence[left++];
        for (int i = left; i < left + removed; ++i) --sequence[i];
        std::sort(sequence + left, sequence + length, std::greater<int>());
    }
    int result = length - left;
    residues.emplace(histogram_code, result);
    return result;
}

void increment_degree(int v) {
    histogram += uint64_t(15) << (4 * degrees[v]);
    ++degrees[v];
}

void decrement_degree(int v) {
    --degrees[v];
    histogram -= uint64_t(15) << (4 * degrees[v]);
}

bool verify(size_t index) {
    if (index == edges.size()) {
        ++checked;
        return residue(histogram) < independent_size;
    }
    if (!verify(index + 1)) return false;
    auto [v, w] = edges[index];
    increment_degree(v);
    increment_degree(w);
    if (!verify(index + 1)) return false;
    decrement_degree(w);
    decrement_degree(v);
    return true;
}

int main() {
    residues.reserve(100000);
    int profiles = 0, optional_edges;
    while (std::scanf("%d%d%d", &order, &independent_size, &optional_edges) == 3) {
        histogram = 0;
        for (int v = 0; v < order; ++v) {
            std::scanf("%d", &degrees[v]);
            histogram += uint64_t(1) << (4 * degrees[v]);
        }
        edges.resize(optional_edges);
        for (auto& edge : edges) std::scanf("%d%d", &edge[0], &edge[1]);
        ++profiles;
        if (!verify(0)) return 1;
    }
    std::printf("Verified %d profiles, %llu graphs, %llu cached degree sequences\n",
                profiles, static_cast<unsigned long long>(checked),
                static_cast<unsigned long long>(residues.size()));
    return profiles == 3568 && checked == 982447844 ? 0 : 1;
}
```
