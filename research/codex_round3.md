# Written on the Wall II Conjecture 61 — round 3

The remaining diameter-ten case closes. Together with the diameter-eleven reduction below, this proves the conjecture for every diameter through twelve. At arbitrary diameter, the residue satisfies $R(G-v)\ge R(G)-1$, so Havel–Hakimi depth is monotone under taking induced subgraphs. This gives diameter-dependent residue bounds and new sufficient conditions for the conjecture. At diameter sixteen, a graph with $R=\alpha-1$ and $f=\alpha+4$ must have at least 26 vertices. The full conjecture remains open here.

Write $f$ for the maximum order of an induced forest, $\alpha$ for the independence number, $R$ for the Havel–Hakimi residue, and $\operatorname{dep}(G)=|V(G)|-R(G)$ for the number of positive Havel–Hakimi steps. The conjecture is $f(G)-R(G)\ge\lceil d/3\rceil$, where $d=\operatorname{diam}(G)$. [Formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture61/)

## 1. Diameter ten, split $(1,9)$ with one leaf

Use the reduction in [codex_final.md](codex_final.md). Suppose a diameter-ten counterexample survives that reduction. Its maximum-degree separator $u$ has a leaf neighbor $x$, and $C=G-\{u,x\}$ is the long component. Write the geodesic as $x,u=r_0,r_1,\ldots,r_9$, and set $s=r_3$, $c=r_6$, $t=r_9$. Put $A=\alpha(G)$. The reduction gives
$$
R(G)=A=\alpha(C)+1,\qquad f(C+u)=f(C)=\alpha(C)+3.
$$

The following observations refer to a maximum independent set $I$ of $C$.

1. $I$ meets $\{s,c,t\}$, since otherwise $r_0,s,c,t$ can all be added at pairwise distance at least three.
2. If $c\in I$ and $t\notin I$, then $t$ has at least two neighbors in $I$. Indeed, $r_7\notin I$. Add $r_0,r_7,t$ and a vertex outside $I$ from $r_3r_4$. The only pair at distance below three is $r_7,t$. Unless these share two neighbors in $I$, the four additions induce a forest together with $I$, contradicting $f(C+u)=\alpha(C)+3$.
3. If $s\notin I$, its neighborhood in $I$ cannot be exactly $\{r_4\}$. In that case $r_5\notin I$. Choose $z=r_9$ if $r_9\notin I$, and $z=r_8$ otherwise. The four additions $r_0,s,r_5,z$ are outside $I$ and the only pair at distance below three is $s,r_5$. That pair has at most one common neighbor in $I$. This again gives a forest with four additions.

Switch $ux,sr_4$ to $ur_4,xs$, and then delete $u$. Both new edges were absent, and $u$ still has maximum degree after the switch. Call the result $H$. Every independent set $J$ of $H$ maps to an independent set of $G-u$ of the same size omitting $s$. If $s\in J$, replace it by $x$, which is isolated in $G-u$. This proves $\alpha(H)\le A$, while $R(H)\ge R(G)=A$ by the switch and the maximum-degree deletion. Thus $R(H)=\alpha(H)=A$.

A maximum $J$ of $H$ that contains $s$ would map to a maximum independent set of $G-u$ whose restriction $I$ to $C$ omits $s$ and has at most one neighbor of $s$, namely $r_4$. Maximality says there is at least one. Observation 3 now excludes $s$ from all maximum $J$. Therefore $x$ is forced in every maximum independent set of $H$. Every such set restricts to a maximum independent set of $C$ that omits $s$ and meets $\{c,t\}$.

Starting in $H$, delete maximum-degree vertices until just before the first deletion that would isolate a surviving vertex $l$ among $x,c,t$. Such a step exists because $x$ survives by $R=\alpha=A$, and all three vertices are initially nonisolated. The residue and independence number stay equal to $A$ throughout, and every maximum independent set of a current graph is maximum in $H$. Let $K$ be the graph before this step and let $v$ be the maximum-degree vertex to be deleted. Then $l$ is a leaf at $v$.

Recall the leaf switch used in [codex_final.md](codex_final.md). If $h$ is nonisolated and at distance at least four from $l$, with infinite distance allowed, switch $lv,hw$ to $lh,vw$, using any neighbor $w$ of $h$, and delete $v$. The result has residue at least $R(K)$. Every independent set maps to one in $K-v$ of the same size omitting $h$, by replacing $h$ with $l$ when needed. If $h$ is forced in every maximum independent set of $K$, these two bounds contradict $R(K)=\alpha(K)$.

- If $l=c$ or $l=t$, take $h=x$. Vertex $x$ is forced and nonisolated. Its distance to $c$ is at least four and to $t$ at least seven, since $H$ attaches it at $s$ and only deletes an edge inside $C$.
- If $l=x$ and $t$ has already been deleted, both $x$ and $c$ are forced, nonisolated and at distance at least four in $K$. The two-forced-vertices lemma from [codex_final.md](codex_final.md) applies.
- If $l=x$ and $t$ survives, take $h=t$. Now $v=s$. The map gives maximum independent sets in $K-v$ omitting $t$, so their restrictions to $C$ contain $c$ and omit $s,t$. By observation 2, each such restriction has at least two neighbors of $t$ in the original $C$. If a maximum independent set after the switch and deletion contained $t$, its image would have at most the single original neighbor $w$ of $t$. This holds because the initial switch only deleted $sr_4$ inside $C$, the intermediate graphs came from vertex deletions, and the last switch only deleted $tw$ at $t$ inside $C$. Hence $t$ is omitted from every new maximum independent set. Both $x$ and $c$ are now forced. Vertex $c$ stays nonisolated, since it was nonisolated in $K$, had original distance three from $s$ and $t$, and is incident with neither of the deleted edges $xs,tw$. The relocated leaf $x$ is attached at $t$, so its distance to $c$ is at least four. The two-forced-vertices lemma applies again.

Every case gives a contradiction. None of the steps in this proof uses the arbitrary vertex deletion bound below.

### Diameter eleven

For diameter eleven, take a smallest counterexample of that diameter. Any proper connected induced subgraph of diameter $e$ supplies at least $\min(4,\lceil e/3\rceil)$ vertices above its residue. This uses the previous results through ten, minimality at eleven, and the general $\lfloor e/4\rfloor+1$ bound at $e\ge12$.

Choose a maximum-degree vertex $u$ and a diametral path. If $u$ is an endpoint or the two endpoints stay in one component of $G-u$, the component with the remaining path segment has diameter at least ten and supplies all four vertices. Use maximum-degree deletion and residue subadditivity to combine the components. If $u$ separates the endpoints, the arm lengths $a,b$ sum to eleven. Their remainders modulo three are either $0,2$ in some order or $1,1$. For $0,2$, the components containing the endpoints supply $\lceil(a-1)/3\rceil+\lceil(b-1)/3\rceil=4$ in total. For $1,1$, the total is three. Any other nonsingleton component supplies the fourth. Otherwise all other components are singletons. Let $C_a,C_b$ be the endpoint components and put $H_a=C_a+u$, $H_b=C_b+u$. If $f(H_a)=f(C_a)$ or $f(H_b)=f(C_b)$, use the rooted-side residue bound, Inequality (1) of [codex_report.md](codex_report.md), with that side. Its rooted diameter supplies the fourth vertex. In the remaining case, maximum forests on both sides extend by $u$. Unite them, $u$ and the singleton components. This is a forest because a cycle through $u$ must remain on one side and the singletons attach by one edge. This proves diameter eleven. The general bound already covers diameter twelve.

## 2. Arbitrary vertex deletion and monotone Havel–Hakimi depth

**Theorem.** For every finite simple graph $G$ and every vertex $v$,
$$
R(G-v)\ge R(G)-1.
$$
Equivalently, $\operatorname{dep}(H)\le\operatorname{dep}(G)$ for every induced subgraph $H$ of $G$.

Use the known monotonicity of residue under degree-sequence majorization at fixed length and sum. Here $P\preceq Q$ means $Q$ majorizes $P$, so $R(P)\le R(Q)$ for graphic sequences. [Favaron, Mahéo and Saclé](https://doi.org/10.1002/jgt.3190150107)

For a decreasing graphic sequence $B$ of length $N$, let $F_k(B)$ be obtained by incrementing its $k$ largest entries, appending $k$, and sorting, where $0\le k\le N$. This sequence is graphic by adjoining a vertex to the chosen $k$ vertices of a realization. Among all extensions of a realization of $B$ by a degree-$k$ vertex, $F_k(B)$ majorizes every resulting sequence. Indeed, transferring an increment from a smaller entry $b$ to a larger entry $a$ replaces the pair $(a,b+1)$ by $(a+1,b)$, a majorization. Repeating transfers puts the increments on the top $k$ entries.

It suffices to prove $R(F_k(B))\le R(B)+1$. Proceed by induction on $N$, with $k=0$ giving an isolated vertex and proving the base case as well. Suppose $k>0$ and $b_1=m$. If $k\ge m+1$, perform the first Havel–Hakimi step on the appended entry $k$, breaking a tie in its favor. This exactly restores $B$.

Suppose $k<m+1$. In $F_k(B)$, remove the entry $m+1$ coming from $b_1$. Denote by $C$ the sorted tail of $B$, and by $C^+$ the same list with one added to its first $k-1$ entries. This indexing keeps $C^+$ decreasing. Write $T$ for the Havel–Hakimi reduction of $B$, obtained by decrementing the first $m$ entries of $C$ and sorting. Compare the first reduction of $F_k(B)$ with $F_{k-1}(T)$.

- If the appended entry $k$ is decremented, the other decrements are on the $m$ largest entries of $C^+$. The resulting sequence is an extension of $T$ by a vertex of degree $k-1$, with the $k-1$ increments on the positions previously boosted in $C^+$. It is majorized by $F_{k-1}(T)$.
- If $k$ is skipped, the first $m+1$ entries of $C^+$ are decremented. Its $(m+1)$-st entry before decrement is some $a\ge k$. Replace the resulting pair $(k,a-1)$ by $(k-1,a)$. This majorizes the former pair. The resulting list now has exactly the form of the preceding extension of $T$, so it is also majorized by $F_{k-1}(T)$.

The ordinary first reduction preserves residue. Majorization and induction give
$$
R(F_k(B))\le R(F_{k-1}(T))\le R(T)+1=R(B)+1.
$$
Applying this to $B=D(G-v)$, with $k=\deg_G(v)$, proves the theorem.

The same argument also pins down any arbitrary-position Havel–Hakimi layoff $L$ of a graphic sequence $D$. It produces a graphic sequence and realizes its inverse as a single vertex extension, so
$$
R(D)-1\le R(L)\le R(D).
$$
The second inequality is Hiller's arbitrary layoff bound. Thus an arbitrary Havel–Hakimi layoff loses at most one zero, whereas actual deletion can also increase residue. [Hiller, Corollary 3.1](https://arxiv.org/abs/2206.05820)

### Consequences for deleting a path or its neighborhood

For any $X\subseteq V(G)$, iteration gives $R(G-X)\ge R(G)-|X|$. In particular the loss is at most two for two consecutive path vertices, three for three, and $\deg(p_0)+1$ for $N[p_0]$. If $G[X]$ is anticomplete to a retained induced subgraph $H$, one can also use
$$
\operatorname{dep}(G)\ge\operatorname{dep}(G[X])+\operatorname{dep}(H),
$$
by induced-subgraph monotonicity and residue subadditivity on disjoint unions. In an induction this gives a diameter term when the retained induced components contain sufficiently long geodesic segments. For a minimum-order counterexample of diameter $3q+1$, a leaf whose deletion retains a component of diameter at least $3q$ must satisfy $R(G-v)=R(G)-1$. Its deletion loses exactly one forest vertex, and a smaller graph with a retained component of that diameter has $f(G-v)\ge R(G-v)+q$ by minimality and subadditivity. A loss of zero or a gain in residue would give $f(G)\ge R(G)+q+1$.

## 3. Direct depth and residue bounds at arbitrary diameter

A geodesic of length $d$ induces $P_{d+1}$. Its degree sequence is $(2^{d-1},1^2)$, where exponents denote multiplicities. While at least three twos remain, each reduction removes three twos and creates two ones. With $d-1=3q+r$, the final reductions give depth $2q+1$ for $r=0,1$, and $2q+2$ for $r=2$. Consequently
$$
\operatorname{dep}(G)\ge \operatorname{dep}(P_{d+1})
=\left\lfloor\frac{2d+1}{3}\right\rfloor
=\left\lceil\frac d3\right\rceil+\left\lfloor\frac d3\right\rfloor .
$$
This is an upper bound on $R(G)$ independent of $\alpha(G)$. With $n=|V(G)|$, the conjecture follows whenever
$$
 n-f(G)\le\lfloor d/3\rfloor .
$$
In particular it holds for $n\le d+1+\lfloor d/3\rfloor$ because $f(G)\ge d+1$. Combining the depth bound with $f(G)\ge\alpha(G)+\lceil d/4\rceil$ proves the conjecture whenever the minimum vertex cover size $n-\alpha(G)$ is at most $\lfloor d/3\rfloor+\lceil d/4\rceil$. For example, this covers paths of arbitrary nonempty independent bags in the even layers and singleton odd layers, with complete joins between consecutive layers and even diameter $2m$. The $m$ singleton vertices are a vertex cover and $m\le \lfloor2m/3\rfloor+\lceil m/2\rceil$.

Two additional degree-sequence certificates are available. First, the sum of the positive degrees laid off is the edge count $M$. If the sum of the $k$ largest original degrees is below $M$, at least $k+1$ positive steps are needed, so $R\le n-k-1$. At any intermediate step with $M'$ edges and positive maximum degree $\Delta'$, at least $\lceil M'/\Delta'\rceil$ more steps are needed. Second, if $b_1$ is the count of entries equal to one in the padded Havel–Hakimi elimination sequence, Jelen's $2$-residue bound gives $f\ge R_2=R+b_1/2$, because a graph of maximum degree one is a forest. Thus $b_1\ge 2\lceil d/3\rceil-1$ is sufficient by integrality. This last condition depends on the tail of the Havel–Hakimi process and can fail even for a path. [Amos, Davila and Pepper, Theorem 1](https://doi.org/10.1016/j.disc.2013.12.013)

## 4. Paying for four-cycle obstructions with degree-preserving switches

Let $I$ be a maximum independent set and $S$ an independent subset of a geodesic outside $I$. On $S$ put an edge between two vertices when they are at path-distance two and share at least two neighbors in $I$. Call the resulting graph $B$. The edges of $B$ join consecutive members of $S$ in path order, so $B$ is a disjoint union of paths. A subset $S'\subseteq S$ extends $I$ to a forest exactly when $S'$ is independent in $B$. Indeed, in any cycle in $G[I\cup S']$, the first path vertex from $S'$ has two links through $I$ to later path vertices. Both links must go to the same next path vertex at distance two, giving a bad pair. The converse follows from the four-cycle on a bad pair and its two common neighbors.

Write $\nu(B)$ for the maximum matching size of $B$. By König's theorem for the path components, the exact best gain among subsets of $S$ is $|S|-\nu(B)$. Thus
$$
 f(G)\ge \alpha(G)+|S|-\nu(B).
$$
The residue deficit sufficient for this packing is $\max(0,\lceil d/3\rceil-|S|+\nu(B))$. The raw number of bad pairs can exceed $\nu(B)$ because consecutive bad pairs share a vertex. The run construction from [codex_report.md](codex_report.md) always gives $|S|\ge\lceil d/3\rceil$, so a deficit of $\nu(B)$ suffices.

**Switch certificate.** Suppose $G$ has a matching $M$ from $V(G)\setminus I$ into $I$ saturating $V(G)\setminus I$. Suppose $k$ vertex-disjoint bad pairs $\{x_i,y_i\}$ each have two common neighbors $a_i,b_i\in I$ that are unmatched by $M$. The vertices $a_i,b_i$ are all distinct across the pairs: if the pair has path indices $j,j+2$, both common neighbors lie in the distance layer $j+1$ from the geodesic start. Then perform
$$
 x_i a_i, y_i b_i \longmapsto x_i y_i, a_i b_i
$$
for each pair. The new edges were absent by independence of $I$ and $S$. The switches use disjoint vertex sets and preserve $M$. The resulting realization has a matching of size $|V(G)\setminus I|+k$, consisting of $M$ and the $k$ edges $a_i b_i$. Its independence number is at most $\alpha(G)-k$, so $R(G)\le\alpha(G)-k$. In particular, if the condition holds for a maximum matching of $B$, it proves the conjecture for this packing. In a bipartite graph with $I$ equal to one side and maximum, the saturation hypothesis follows from König's theorem. The existence of enough unused common neighbors is the additional requirement. The certificate works with $R<\alpha$.

There is also a general switch bound for a maximum-degree vertex $v$ with enough leaf neighbors. Given distinct leaves $l_i$ at $v$ and targets $h_i$ with chosen neighbors $w_i$, require that all the targets and chosen neighbors are distinct, are different from $v$ and all the leaves, and $vw_i$ is absent. Switch $vl_i,h_iw_i$ to $l_ih_i,vw_i$, for each $i$, and delete $v$. Maximum-degree deletion bounds the original residue by the residue of the resulting graph. Replace each $h_i$ in any independent set of that graph by $l_i$. This maps to an equal-size independent set in $G-v$ that avoids every $h_i$, since the leaves were isolated there and each removed edge within $G-v$ was incident to a target. Hence $R(G)\le \alpha(G-v-\{h_i:\text{all }i\})$. This bounds the residue by an independence number with an explicit simultaneous avoidance constraint. Unrestricted four-cycle switches would need a way to control independent sets that use newly permitted pairs, or another certificate of increased matching size.

## 5. Testing the proposed diameter-sixteen counterexample

If $d=16$, the general $\lfloor d/4\rfloor+1$ bound forces any counterexample to have $f=R+5$. Since $f\ge\alpha+4$, the only possibilities are $R=\alpha, f=\alpha+5$ or $R=\alpha-1, f=\alpha+4$. The depth bound rules out all counterexamples of order at most 22.

For the specific second possibility, let $I$ be any maximum independent set and $a$ its size on the 17-vertex geodesic. Both endpoints belong to $I$, by the forced endpoint observation in [codex_report.md](codex_report.md) for $d=4t$ and $f=\alpha+t$. The path itself implies $f\ge17$, so $\alpha\ge13$.

Select alternate vertices in every run outside $I$ on the path, giving $S$ with $|S|\ge6$. Since $f=\alpha+4$, a maximum matching of the bad-pair graph $B$ has size at least $|S|-4$. There are $a-1$ nonempty runs between successive path vertices of $I$. At most $|S|-(a-1)$ edges of $B$ can lie inside runs. Consequently the matching contains at least $a-5$ bad pairs across runs. Each such pair has a middle path vertex in $I$ and an off-path common neighbor in $I$. The latter lies in the middle vertex's distance layer. It has no edge to that middle vertex by independence, and it can have no other path neighbors beyond the two endpoints of its pair by the layer constraint. Off-path witnesses for different pairs have no edges to each other.

If $n=23$, then $a\ge13-(23-17)=7$, so take two such disjoint pairs. The geodesic together with their two off-path witnesses is an induced graph of order 19 and degree sequence $(3^4,2^{13},1^2)$. Its positive Havel–Hakimi deletion degrees are $3,2^6,1^5$, so its depth is 12. Induced-subgraph monotonicity yields $R(G)\le 23-12=11$, whereas $R=\alpha-1\ge12$. Thus even at $n=23$ the proposed counterexample cannot exist. More generally $k$ pairs of this kind give a core of degree sequence $(3^{2k},2^{15-k},1^2)$. For $k=0,1,2,3,4$, the depths are $11,11,12,13,14$.


### Extending the exclusion through order 25

Suppose $n\le25$ and $R=\alpha-1$, $f=\alpha+4$. By the path depth bound, $11\le n-\alpha+1$, so $13\le\alpha\le15$. As above, fix a maximum independent set $I$ with $a$ vertices on the path. Then $\alpha-8\le a\le9$. In the induced graph $H$ on the path together with $I$, the off-path vertices are independent and have at most three neighbors each, all internal to the path because its endpoints are in $I$. Let $z$ be their count with zero or one neighbor on the path, $s$ their count with exactly one, $p$ their count with two, and $t$ their count with three. Put $g=f-17=\alpha-13$. The full path and the $z$ vertices with at most one path neighbor induce a forest, so $z\le g$. The preceding argument with the matching of bad pairs gives $p\ge\max(0,a-5)$, since each witness across runs has exactly two path neighbors.

Deleting one path vertex from the full path permits adding all $z$ vertices and all degree-two off-path vertices incident with that path vertex, as each then attaches by at most one edge. Thus at most $c=\min(p,g+1-z)$ of the degree-two vertices can meet any path vertex. As their neighbors are outside $I$, this also gives $2p\le c(17-a)$.

For fixed counts $(s,p,t,z)$, majorize the degrees of the 15 internal path vertices by the following decreasing list. Start with 2 at each position. Put the $s$ increments from single neighbors on the first position. Put the $2p$ increments from degree-two vertices in the earliest positions with at most $c$ per position. Put the $3t$ increments from degree-three vertices as $t$ in each of the first three positions. Each of these three lists maximizes every prefix sum for its own increments. Taking the sum of their prefix bounds proves the majorization claim. Append the two endpoint degrees 1 and the off-path degrees $3^t,2^p,1^s,0^{z-s}$.

The dominating list is graphic. For the degree-two vertices, the concatenated index list of length $2p$ with the prescribed multiplicities can be paired by matching its first $p$ positions to its last $p$ positions in order. Since no index occurs more than $p$ times in consecutive positions, each pair has two distinct vertices. Join each degree-three off-path vertex to the first three path vertices of the internal list and each degree-one vertex to the first. The dominating list therefore has residue at least $R(H)$ by majorization. Its computed depth is a lower bound on $\operatorname{dep}(H)$ and hence on $\operatorname{dep}(G)$.

These bounds give the small enumeration below. The parameters run through $\alpha-8\le a\le9$, $0\le s\le z\le\alpha-13$, and $\max(0,a-5)\le p\le\alpha-a-z$, with $t=\alpha-a-z-p$ and $2p\le c(17-a)$. For each row, the degree-list column gives the minimum depth over the indicated number of parameter tuples.

| $\alpha$ | Tuples | Minimum depth of dominating list | Maximum possible depth $n-\alpha+1$ |
|---:|---:|---:|---:|
| 13 | 19 | 14 | 13 |
| 14 | 44 | 14 | 12 |
| 15 | 60 | 14 | 11 |

For reproducibility, compute each tuple's dominating list?s depth by sorting the following entries and running ordinary Havel?Hakimi. The expression for an internal index $j$ runs from 0 through 14.

~~~python
c = min(p, alpha - 12 - z)
t = alpha - a - z - p
internal = [
    2 + s * (j == 0) + max(0, min(c, 2 * p - c * j)) + t * (j < 3)
    for j in range(15)
]
degrees = internal + [1] * 2 + [3] * t + [2] * p + [1] * s + [0] * (z - s)
~~~

Thus no graph of order at most 25 has the proposed diameter-sixteen parameters.

### Constructions and search

Two exact families test the two requirements separately.

- Take 17 consecutive layers, make each even layer an independent set of size $b\ge2$, make each odd layer a singleton, and put all edges between consecutive layers. The diameter is sixteen and the even layers form a maximum independent set of size $9b$, since a matching can saturate the eight odd vertices. Adding four pairwise nonconsecutive odds to that set gives a forest. For the upper bound, split any selected odds into runs in the odd-layer order. Every consecutive selected odd pair forces all but at most one vertex of the intervening even layer out of the forest. Each run therefore contributes at most one net vertex above the full even side, and there are at most four runs. Thus $f=9b+4$. The geodesic and four additional even-layer witnesses form the order-21 core of depth 14, so $R\le 9b-6$. The same argument applies to arbitrary positive even-layer sizes in this construction if $f=\alpha+4$. For that equality, the bad-pair graph on the eight odds must have a perfect matching, giving the same four witnesses.
- Take fifteen disjoint triangles, select one portal per triangle, and join the portals in a path. This gives diameter sixteen and order 45. Here $\alpha=15$ and $f=30$, since each triangle supplies two vertices in a maximum forest and the intertriangle edges are bridges. The degree sequence $(4^{13},3^2,2^{30})$ has residue 14, with positive deletion degrees $4^3,3^3,2^{13},1^{12}$. Thus a residue deficit of one does occur at diameter sixteen, while the induced forest in this example exceeds $\alpha$ by fifteen.

I also sampled 24,000 layered graphs with random seed 610316 with 17 layers, a fixed geodesic backbone, and random additional edges within layers or between consecutive layers. The four sampling modes varied the placement and sizes of the added layers and whether within-layer edges were allowed. All-source breadth-first search verified diameter sixteen in 22,661 cases, of order up to 64. Exact layer-by-layer independent-set dynamic programming and Havel–Hakimi reduction found no cases with $R=\alpha$ or $R=\alpha-1$ in that sample. The triangle chain shows that the random model rarely produces the residue profile of interest. The search is evidence about that model, and the exclusions above are the proved bounds.

The outstanding large-diameter step is to derive enough extra Havel–Hakimi depth from the induced four-cycle obstructions when the graph has substantial structure outside a geodesic and the switch certificate's unused-neighbor condition is unavailable. In particular the argument leaves open connected graphs of order at least 26 with $d=16, R=\alpha-1, f=\alpha+4$, and it leaves the $R=\alpha, f=\alpha+5$ diameter-sixteen case open beyond the general restrictions in this report.
