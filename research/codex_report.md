# Written on the Wall II Conjecture 61

**The general conjecture remains unresolved in this investigation.** For every finite connected simple graph of order at least two, I prove

$$
f(G)\ge R(G)+\left\lfloor\frac{\operatorname{diam}(G)}4\right\rfloor+1,
$$

where \(R\) is the Havel–Hakimi residue and \(f\) is the maximum order of an induced forest. This gives the conjectured bound \(f(G)\ge R(G)+\lceil\operatorname{diam}(G)/3\rceil\) for diameters \(1,2,3,4,5,6,8,9,12\). I also prove the conjecture at every diameter for graphs without an induced four-cycle and for graphs with a degree-separated minimum vertex cover, specified below. The searches found no counterexample. Diameter seven is the smallest diameter left open by these results.

The statement agrees with the Lean benchmark. A previous investigation reported the independent-set packing bound used below and identified diameter four with \(R=\alpha\) as a remaining case. The proofs here have not been checked in Lean. [FormalConjectures statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture61/) · [Earlier WOWII-61 investigation](https://aixiv.online/trace/66/view?page=2&view=raw)

## 1. Residue lemmas

Write \(\alpha(G)\) for the maximum order of an independent set and \(D(G)\) for the nonincreasing degree sequence. Both \(\alpha\) and \(f\) are additive over components. A singleton has \(R=\alpha=f=1\).

1. **Dominance and independence.** For two graphic sequences of the same length and sum, if \(p\) majorizes \(q\) in all prefix sums, then \(R(p)\ge R(q)\). Also \(R(G)\le\alpha(G)\). [Favaron, Mahéo and Saclé, *On the residue of a graph*](https://doi.org/10.1002/jgt.3190150107)
2. **Maximum-degree deletion.** If \(v\) has maximum degree in \(G\), then \(R(G)\le R(G-v)\). The Havel–Hakimi step deletes the entry for \(v\) and decrements the largest remaining entries. Actual graph deletion decrements the entries of its neighbors. On a given list, decrementing the \(k\) largest entries gives a sequence majorized by any result of decrementing \(k\) distinct positive entries. To see this, exchange a decremented smaller entry \(b\) with an undecremented larger entry \(a\). The pair \((a,b-1)\) majorizes \((a-1,b)\) after sorting, and adjoining unchanged entries preserves majorization. Repeating the exchange reaches the \(k\) largest entries. Apply item 1 to the resulting graphic sequences. [Amos, Davila and Pepper, Lemma 8](https://doi.org/10.1016/j.disc.2013.12.013)
3. **Disjoint unions.** \(R(\bigsqcup_i C_i)\le\sum_i R(C_i)\). [Amos, Davila and Pepper, Theorem 15](https://doi.org/10.1016/j.disc.2013.12.013)
4. **Arbitrary layoff.** Delete one specified entry \(k\) of a graphic sequence \(p\) and decrement the \(k\) largest remaining entries. The sorted result \(L\) is graphic and \(R(L)\le R(p)\). Graphicality is the arbitrary-position Havel–Hakimi theorem. The residue inequality follows by taking this layoff first, continuing with ordinary Havel–Hakimi, and applying Hiller's Corollary 3.1. [Hiller, *On the Domination Order among Elimination Sequences*](https://arxiv.org/pdf/2206.05820)

### Keeping a maximum-degree vertex in one component

Let \(u\) have maximum degree in \(G\), let \(C_i\) be the components of \(G-u\), and put \(G_i=G[V(C_i)\cup\{u\}]\). For every \(i\),

$$
R(G)\le R(G_i)+\sum_{j\ne i}R(C_j). \tag{1}
$$

After deleting the entry for \(u\) from \(D(G)\), view the remaining entries as labeled by vertices. Compare the ordinary Havel–Hakimi step with the following choice of decrements. Within \(C_i\), decrement the \(\deg_{G_i}(u)\) highest entries. Within each \(C_j\) for \(j\ne i\), decrement the entries for the actual neighbors of \(u\). The total number of decrements is \(\deg_G(u)\). The resulting sequence is the multiset union of the arbitrary layoff \(L_i\) of \(u\) in \(D(G_i)\) and the sequences \(D(C_j)\) for \(j\ne i\). This uses the fact that every vertex in \(C_j\) has the same degree in \(G_j\) as in \(G\).

The ordinary Havel–Hakimi result is majorized by that multiset union by item 2. The union is graphic. Dominance, disjoint-union subadditivity and item 4 give (1).

## 2. Packing on a shortest path

Let \(I\) be any independent set, and let \(p_0,\ldots,p_d\) be a shortest path. Each edge with index pair \((0,1),(4,5),(8,9),\ldots\) that fits on the path has a vertex outside \(I\). Choose one such vertex per pair. Two chosen vertices have index difference at least three, hence graph distance at least three because subpaths of a shortest path are shortest. They are nonadjacent and share no neighbor. Consequently, the induced graph on \(I\) and the chosen vertices is a disjoint union of stars and isolated vertices. Taking a diametral path and a maximum independent set proves

$$
f(G)\ge\alpha(G)+\left\lceil d/4\right\rceil,\qquad d=\operatorname{diam}(G). \tag{2}
$$

This also holds for a singleton with \(d=0\). If \(d=4t\) with \(t\ge1\) and \(f(G)=\alpha(G)+t\), **every maximum independent set contains both endpoints of every diametral shortest path**. If \(p_0\) were outside a maximum independent set \(I\), use the same packing on \(p_3,\ldots,p_{4t}\), a path of length \(4t-3\). This picks \(t\) vertices at distance at least three from each other and from \(p_0\). Adding \(p_0\) and those vertices to \(I\) gives a forest of order \(\alpha(G)+t+1\). Reversing the path proves the claim for the other endpoint.

## 3. A degree-preserving switch

Suppose \(x,y\) have distance at least four, \(x\) is a leaf whose neighbor \(u\) has maximum degree, and \(y\) belongs to every maximum independent set of \(G\). Then

$$
R(G)\le\alpha(G)-1. \tag{3}
$$

Choose a neighbor \(w\) of \(y\). The vertices \(x,u,y,w\) are distinct, and the edges \(xy,uw\) are absent by the distance hypothesis. Replace \(xu,yw\) by \(xy,uw\), obtaining a simple graph \(G'\) with the same labeled degrees. By maximum-degree deletion in \(G'\), \(R(G)=R(G')\le R(G'-u)\le\alpha(G'-u)\).

In \(G-u\), the vertex \(x\) is isolated. An independent set \(J\) in \(G'-u\) that excludes \(y\) is independent in \(G\). If \(y\in J\), then \(x\notin J\) because \(xy\) is an edge of \(G'\). Replace \(y\) by \(x\). This preserves the size and gives an independent set of \(G-u\), because the only edge deleted there was \(yw\), and \(x\) is isolated there. In both cases we have an independent set of \(G\) of size \(|J|\) that excludes \(y\), so \(|J|\le\alpha(G)-1\). This proves (3).

## 4. Proof of the general bound

Suppose a counterexample to \(f(G)\ge R(G)+\lfloor d/4\rfloor+1\) exists, and take one of minimum order. By (2) and \(R(G)\le\alpha(G)\), its diameter must be \(d=4t\) for some \(t\ge1\), and

$$
R(G)=\alpha(G),\qquad f(G)=\alpha(G)+t.
$$

Fix a diametral shortest path from \(x\) to \(y\), and take a maximum-degree vertex \(u\). If \(u\) is an endpoint, the forced endpoint property gives \(R(G)\le R(G-u)\le\alpha(G-u)<\alpha(G)\), a contradiction. Thus both endpoints survive. For the components \(C_i\) of \(G-u\),

$$
\alpha(G)=R(G)\le R(G-u)\le \sum_i R(C_i)
\le\sum_i\alpha(C_i)=\alpha(G-u)\le\alpha(G).
$$

All inequalities are equalities. In particular \(R(C_i)=\alpha(C_i)\) for each \(i\), and \(\sum_i\alpha(C_i)=\alpha(G)\).

**Endpoints in the same component.** That component has diameter at least \(4t\), since distances cannot decrease under deletion. By minimality it has \(f(C_i)\ge R(C_i)+t+1\). Combine its forest with maximum independent sets of all other components to get \(f(G)\ge\alpha(G)+t+1\).

**Endpoints in different components.** Write \(a=\operatorname{dist}_G(x,u)\) and \(b=\operatorname{dist}_G(y,u)\). The fixed path passes through \(u\), so \(a+b=4t\). Denote the endpoint components of \(G-u\) by \(C_x,C_y\). They contain shortest subpaths of lengths \(a-1,b-1\), respectively. By (2) the two components contribute extra vertices beyond their independence numbers of at least \(\lceil(a-1)/4\rceil,\lceil(b-1)/4\rceil\). The sum is \(t+1\) when \(a\equiv b\equiv2\pmod4\) and \(t\) otherwise. The first case is settled.

- **Remainders \(1,3\) or \(3,1\).** Orient the path so \(a\equiv1\pmod4\). If \(a>1\), the diameter of \(C_x\) is at least \(a-1\), a positive multiple of four. Minimality and \(R(C_x)=\alpha(C_x)\) give \(f(C_x)\ge\alpha(C_x)+(a-1)/4+1\), supplying the extra vertex. If \(a=1\), all \(t\) extra vertices already come from \(C_y\). An edge in \(C_x\) would give at least one additional vertex by (2). Thus \(C_x=\{x\}\) and \(x\) is a leaf with neighbor \(u\). The forced endpoint property for \(y\) and (3) contradict \(R(G)=\alpha(G)\).
- **Remainders \(0,0\).** Let \(G_x=G[V(C_x)\cup\{u\}]\) and define \(G_y\) analogously. These are proper connected induced subgraphs of diameters at least \(a,b\), respectively. Minimality gives \(f(G_x)\ge R(G_x)+a/4+1\) and \(f(G_y)\ge R(G_y)+b/4+1\). If \(f(G_x)=f(C_x)\), choose a forest of that order in \(C_x\) and maximum forests in the other components. The \(C_y\) forest contributes at least \(b/4\) above \(R(C_y)\). Therefore (1) gives
  $$
  f(G)\ge R(G_x)+a/4+1+\sum_{j\ne x}R(C_j)+b/4\ge R(G)+t+1.
  $$
  The same argument works if \(f(G_y)=f(C_y)\). Otherwise, adding \(u\) raises the forest number by one on each side, since adding one vertex increases it by at most one. Thus each side has a maximum forest that remains a forest when \(u\) is added. Every other component is a singleton, since a component with an edge would contribute a further vertex beyond the \(\alpha(G)+t\) already obtained from the component bounds in (2). Unite the two chosen forests, the singleton vertices and \(u\). A cycle through \(u\) must lie entirely on one side because distinct components of \(G-u\) have no edges between them. The union is a forest of size at least \(\alpha(G)+t+1\).

All cases contradict the assumed inequality failure. Comparing \(\lfloor d/4\rfloor+1\) with \(\lceil d/3\rceil\) gives exactly the diameter values listed at the start.

### Short proof for diameter four

This case only needs the first two residue lemmas. In a smallest diameter-four counterexample, (2) gives \(f=\alpha+1\) and \(R=\alpha\). Each diametral endpoint is forced in every maximum independent set. So a maximum-degree vertex \(u\) is distinct from both endpoints and \(\alpha(G-u)=R(G-u)=\alpha(G)\). Since each component of \(G-u\) with an edge contributes at least one vertex over its independence number by (2), there can be at most one such component.

If the two endpoints remain connected, their component has diameter at least four, and it is the only component that is not a singleton. A diameter of at least five would give two vertices over its independence number by (2). At diameter four the component is a smaller counterexample, because removing isolated vertices decreases both residue and independence number by their count. Indeed, the residue algorithm never decrements a zero entry of a graphic sequence. If the endpoints separate, \(u\) lies on the fixed diametral path. Deleting its middle vertex would leave an edge on each side. Hence \(u\) is next to one endpoint, whose component must be a singleton because the opposite side contains a path of length two. The endpoint is then a leaf adjacent to \(u\), and (3) contradicts \(R=\alpha\).

## 5. Two classes covered at every diameter

### Graphs with no induced four-cycle

Let \(I\) be a maximum independent set. On a diametral path of length \(d\), partition the vertices outside \(I\) into consecutive runs of lengths \(\ell_1,\ldots,\ell_k\). Select alternate vertices from each run, giving an independent set \(S\) of size \(\sum_i\lceil\ell_i/2\rceil\). At most \(k+1\) path vertices belong to \(I\), because \(I\) has no adjacent path vertices. Hence

$$
d\le\sum_i(\ell_i+1)\le3\sum_i\lceil\ell_i/2\rceil.
$$

The induced graph on \(I\cup S\) is bipartite. In a hypothetical simple cycle choose the vertex of \(S\) with smallest path index. Its two neighbors on the cycle belong to \(I\), and each must link it to another vertex of \(S\) later on the path at index difference at most two. There is at most one such later vertex by independence of \(S\). Both links must therefore go to the same vertex, producing a four-cycle with both diagonals absent by bipartiteness. This contradicts the hypothesis. Thus \(f(G)\ge\alpha(G)+\lceil d/3\rceil\), which implies the conjecture.

### Degree separation on a minimum vertex cover

Suppose some maximum independent set \(I\) has complement \(A\) of size \(a\), and each vertex in \(A\) has degree at least \(2a-1\). Write \(t=\lceil d/4\rceil\). The general result covers \(d\le4\), so assume \(t\ge2\).

Label degrees by vertices. Each entry of \(I\) is at most \(a\). In the first \(a\) Havel–Hakimi steps every undeleted entry in \(A\) is still at least \(a\), since each step decreases a surviving entry by at most one. Break ties in favor of \(A\). Each step deletes one entry of \(A\) and decrements all its other remaining entries. The sum of degrees removed in these steps is \(\sum_{v\in A}\deg_G(v)-\binom a2\). Subtracting this from \(|E(G)|\) leaves \(m_A=\binom a2-|E(G[A])|\) edges in the remaining degree sequence. Its maximum degree is at most \(a\), so at least \(\lceil m_A/a\rceil\) more deletions are needed, and \(\alpha(G)-R(G)\ge\lceil m_A/a\rceil\).

Section 2 picks \(t\) vertices of \(A\) pairwise at distance at least three. They are nonadjacent, and each other vertex of \(A\) is adjacent to at most one of them. Consequently

$$
m_A\ge\binom t2+(a-t)(t-1)=(t-1)(a-t/2)\ge (t-1)a/2.
$$

Combining this with (2) yields \(f(G)-R(G)\ge t+\lceil(t-1)/2\rceil\ge\lceil4t/3\rceil\ge\lceil d/3\rceil\). The middle inequality holds directly for \(t=2\) and follows from \((t-1)/2\ge t/3\) for \(t\ge3\).

## 6. Exact equality example and search

Start with \(K_{2,3}\) with parts \(\{u,v\}\) and \(\{a,b,c\}\). Add a leaf \(x\) at \(u\) and a leaf \(y\) at \(v\). The graph is simple and connected. The leaves are at distance four and all other pairs are at distance at most three. Writing exponents for multiplicities, the degree sequence reduces as follows.

$$
(4^2,2^3,1^2)\ \longrightarrow\ (3,1^5)\
\longrightarrow\ (1^2,0^3)\ \longrightarrow\ (0^4).
$$

Thus \(R=4\). Deleting \(u\) gives a six-vertex forest and the full graph contains a four-cycle, so \(f=6\). Also \(\alpha=5\) because the vertices other than \(u,v\) are independent, and an independent set using either \(u\) or \(v\) excludes all three of \(a,b,c\). This is an equality example for the conjecture and disproves the stronger bound with \(\alpha\) in place of \(R\).

I ran the supplied [search_wowii61.py](search_wowii61.py) using **py .\search_wowii61.py**. Its seeded edge-mutation search on orders \(8,10,12,14,16\) completed with largest score \(R+\lceil d/3\rceil-f=0\). The equality example it reported on vertex set \(\{0,\ldots,7\}\) has edge set

    01 02 03 04 12 13 15 24 25 34 35 45 56 67

I independently checked both examples using all-source breadth-first search, degree-list reduction and exhaustive subset testing with union-find cycle detection. The eight-vertex example has diameter \(4\), residue \(3\) and forest number \(5\), attained on \(\{0,1,4,6,7\}\). I also tried non-exhaustive samples with edges restricted to consecutive distance layers, paths blown up by cliques or independent sets, and independent sets with two leaves attached to distinct nonadjacent vertices of their complement. These searches produced no violation.

## 7. Formalization and remaining cases

The proofs can be expressed with finite simple graphs and natural-number division, writing the two diameter terms as \(d/4+1\) and \((d+2)/3\). The main residue dependencies are majorization under labeled decrements, disjoint-union subadditivity and the arbitrary layoff bound. The graph arguments use induction on vertex count, subpath distances, additivity over components, and an explicit switch of two edges.

A size-minimal counterexample at diameter seven would have \(R=\alpha\) and \(f=\alpha+2\) by (2). Fix a diametral path \(p_0,\ldots,p_7\) and delete a maximum-degree vertex \(u\). As in Section 4, the resulting components satisfy \(R(C_i)=\alpha(C_i)\). If the endpoints survive in the same component, its diameter is at least seven. Diameter seven contradicts minimality, eight is covered by Section 4, and at least nine gives three extra vertices by (2). If deletion separates the endpoints, the arm lengths are, up to reversal, \((1,6),(2,5)\), or \((3,4)\). The \((2,5)\) case contributes one and two extra vertices respectively by Section 4 on the two components. In \((1,6)\) the short endpoint must be a leaf, but (3) still needs the opposite endpoint to belong to every maximum independent set. In \((3,4)\) the two components together guarantee only two extra vertices. Inequality (1) closes the case when the length-four rooted side has a maximum forest omitting the cut vertex, and also when both sides have maximum forests that can be extended by it. The case when only the length-three side has a maximum forest omitting the cut vertex needs a further argument. Finally, \(u\) could itself be an endpoint. If \(u=p_0\), each maximum independent set of \(G-u\) must contain \(p_3\) and \(p_7\). Otherwise, one can add \(p_0\) and two vertices outside that independent set among \(p_3,\ldots,p_7\), all at pairwise distance at least three. This restricts the endpoint case without ruling it out. The proofs here leave the universal bound with denominator three open.
