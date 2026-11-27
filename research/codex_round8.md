# Written on the Wall II Conjecture 61 — Round 8

The Hall closure can meet **every** four-edge core of a tight graph and have \(\delta(D)=0\). There is such a family at every diameter \(4t\). Its closure consists of disjoint triangles, and a different partition proves \(\delta(G)\ge t\). A connected closure component meeting at least three strips has positive deficit, because it inherits the ambient graph's forced anchors.

The **Restricted Diameter-4 Short-Arm Lemma is equivalent to its leaf case**. Both reduce to asking whether every diameter-three endpoint is forced when \(R=\alpha\) and \(f=\alpha+1\). I prove the triangle-free case and give an exhaustive finite-order check for the general case. These results exclude both diameter-sixteen short-arm splits under the corresponding local hypotheses. The full short-arm lemma and the unrestricted linear deficit bound remain open.

Write \(A=\alpha(G)\) and \(\delta(G)=\alpha(G)-R(G)\). For a tight graph of diameter \(4t\), fix BFS layers \(L_0,\ldots,L_{4t}\) from an endpoint of a diametral geodesic. Strip \(i\) consists of \(L_{4i+1},L_{4i+2},L_{4i+3}\). Its window includes the anchor layers \(L_{4i}\) and \(L_{4i+4}\). I use Round 7's forced-layer, pair, window and isometry results, Round 6's vertex-partition inequality, Round 5's distant forced vertices lemma, the conjectured bound through diameter fifteen, and \(f-R\ge\lfloor d/4\rfloor+1\) for connected graphs with an edge. [Round 5](codex_round5.md) · [Round 6](codex_round6.md) · [Round 7](codex_round7.md) · [Residue and path bounds](codex_report.md)

## 1. What the Hall closure forces

Let \(I\) be a maximum independent set, \(C=V(G)\setminus I\), and \(M\) a maximum matching of the bipartite graph of \(C\)-to-\(I\) edges. Search from all unmatched vertices of \(C\), traversing nonmatching edges from \(C\) and matching edges from \(I\). Write \(X\subseteq C\) and \(Y\subseteq I\) for the reached sets and \(D=G[X\cup Y]\). Round 7 gives \(N_I(X)=Y\), \(\alpha(D)=|Y|\), and closure under \(M\), with all of \(Y\) matched.

The exact strict Hall condition is on the **\(Y\) side**. Given a matching saturating \(Y\), the search from all unmatched \(X\) reaches the entire bipartite graph on \(X,Y\) if and only if

$$
 |N_X(T)|>|T|\qquad(\varnothing\ne T\subseteq Y). \tag{1}
$$

Saturation gives the weak inequality. If equality holds for \(T\), every vertex of \(N_X(T)\) is matched into \(T\). No alternating path from an unmatched vertex can enter \(N_X(T)\cup T\). The first entry into \(T\) would have to come from \(N_X(T)\), and the first entry into that set would have to come from \(T\). Conversely, if a nonempty set \(T\) of \(Y\)-vertices is unreached, all its \(X\)-neighbors are unreached, and each unreached \(X\)-vertex is matched to an unreached \(Y\)-vertex. Thus its neighbor set is exactly the unreached \(X\)-set and has size \(|T|\). In each component \(K\) of \(D\), \(M\) saturates \(Y_K=Y\cap V(K)\) and leaves an unmatched \(X\)-vertex. Every \(X\)-vertex has an \(I\)-neighbor by maximality of \(I\), so \(Y_K\ne\varnothing\). In particular each component has \(|X\cap V(K)|>|Y_K|\).

The minimum deficit is **zero**, already attained by \(K_3\) with \(|Y|=1\). There is also no positive bound in terms of diameter alone even for connected closures satisfying (1). For \(k\ge2\), take \(k\) cliques of order \(m=k+2\), each with a designated vertex, and link those vertices into a path. Choose one nondesignated vertex per clique for \(Y\). The independence number is \(k\). Each vertex of \(Y\) has its own \(m-1\) neighbors in \(X\), so (1) holds. The diameter is \(k+1\). All but the designated vertices have degree \(m-1\), and a designated vertex has at most two extra neighbors. The Caro–Wei lower bound on residue used in Round 4 gives

$$
 R\ \ge\ \sum_v\frac{1}{1+\deg(v)}
 \ \ge\ k-\frac{2k}{m(m+2)}
 \ >\ k-1.
$$

Thus \(R=\alpha=k\). Taking two nondesignated vertices per clique gives \(f=2k\), which also follows from the upper bound of two forest vertices per clique. These examples address the Hall conditions without tight BFS geometry. [Caro–Wei bound for residue as used in Round 4](codex_round4.md)

### A tight family with zero closure deficit that meets every core

Start with singleton anchors \(a_0,\ldots,a_t\) in layers \(4i\). In strip \(i\), take centers \(x_i,y_i\) at its first and last layers and an independent middle pair \(c_i,d_i\). Both centers see both middle vertices. Add \(a_ix_i\) and \(y_ia_{i+1}\). Add two more middle vertices \(z_i,w_i\), joined to each other, to \(c_i\), and to both centers. There are no further edges. The extreme anchors are distance \(4t\) apart. Every vertex can reach each bounding anchor by a path that follows the layers, so the diameter is \(4t\).

The anchors and all \(c_i,d_i\) form \(I\) of size \(3t+1\). Partition into each strip with its left anchor, plus the final anchor. A forest in a seven-vertex part using both centers can use at most one middle vertex, because any two give a four-cycle. With one center the middle selection is independent and has size at most two. With neither center there are at most three middle vertices in a forest because the middle contains a triangle. In each case the part supplies at most four vertices. The geodesic gives \(f=4t+1\), and the path bound forces \(\alpha=3t+1\).

Match \(x_i\) to \(a_i\), \(y_i\) to \(d_i\), and \(z_i\) to \(c_i\). This is maximum, since at least one of \(z_i,w_i\) per strip is unmatched. Attaining that bound requires matching all centers and exactly one of \(z_i,w_i\) per strip. The search reaches precisely the triangles \(\{c_i,z_i,w_i\}\). All maximum independent sets contain the anchors and omit both centers in every strip. They therefore take \(d_i\) and one vertex from each middle triangle. The matching and reachability argument applies to each such choice. Every core needs two common middle \(I\)-neighbors, so every core meets \(D\) for every choice of \(I\) and maximum matching. The degree list of \(D\) is all twos on \(3t\) vertices, so \(R(D)=\alpha(D)=t\). The right side of Round 7's (3) is zero.

The seven-vertex part has degree list \((5,4,4,4,4,2,1)\) and positive layoff sequence \((5,3,2,1,1)\), so its residue is two. The same partition gives \(R(G)\le2t+1\) and \(\delta(G)\ge t\). This refutes charging positive closure deficit to every strip touched by \(D\), even though the ambient family satisfies the conjectured bound.

### Connected components in a tight graph

Let \(K\) be a component of \(D\). Say a strip is occupied by \(K\) when it contains a vertex of \(K\cap X\). Each strip is occupied by at most one component. Two of its outside vertices are adjacent or have common neighbors in \(I\), by the pair property. In the latter case the common neighbors belong to \(Y\) and give a path in \(D\). The occupied strips of \(K\) form an interval, since edges change layer by at most one and anchor layers lie in \(I\). Let \(k\) be the number of occupied strips, \(a_K=|Y_K|\), \(h_K=f(K)-a_K\), and \(d_K=\operatorname{diam}(K)\).

Any maximum independent set of \(K\) extends to one of \(G\) by adjoining \(I\setminus Y_K\), since \(N_I(X\cap V(K))=Y_K\). In particular \(\alpha(K)=a_K\), and **every vertex of \(K\) in an anchor layer is forced in \(K\)**. The same argument gives forcedness in \(D\).

If the occupied interval is \([i,j]\), then \(K\) lies in layers \(4i,\ldots,4j+4\). Adjoin to a forest in \(K\) all of \(I\setminus Y_K\), the left center in each strip earlier than \(i\), and the right center in each strip later than \(j\). The added centers are at least three layers from \(K\) and from one another. Their stars have no edges into the original forest. By tightness and the path bound,

$$
 h_K\le k,\qquad d_K\le4k. \tag{2}
$$

For \(k\ge2\), crossing the first internal boundary requires an outside vertex of \(K\) in layer \(4i+3\). It shares at least two \(I\)-neighbors in \(L_{4i+2}\) with the geodesic center in layer \(4i+1\). Those neighbors are in \(K\). Symmetrically \(K\) meets \(L_{4j+2}\), so \(d_K\ge4(k-1)\).

Each internal boundary supplies a forced nonisolated vertex of \(K\). If \(k\ge3\), two are distance at least four, so \(R(K)<a_K\). Two distinct anchor layers anywhere in \(K\) also suffice. Thus a zero-deficit \(D\) can contain vertices in **at most one anchor layer**, and at most one component can occupy two strips. No component can occupy three. These conclusions also use the distant forced vertices lemma across components, where the distance is infinite. In particular all anchor vertices of a zero-deficit closure occur in the same component.

For a numerical refinement, let \(\lambda(d)=\max\{\lfloor d/4\rfloor+1,\lceil d/3\rceil\}\) for \(1\le d\le15\), and \(\lambda(d)=\lfloor d/4\rfloor+1\) for \(d\ge16\). Let \(\epsilon_K=1\) if \(K\) has two nonisolated anchors at distance at least four, and zero otherwise. Apply vertex-partition subadditivity inside \(D\), then use the same set \(J\) of nonconsecutive matching certificates as in Round 7's (3):

$$
 \delta(G)\ \ge\ |J|+\sum_{K\text{ component of }D}
 \max\{0,\epsilon_K,\lambda(d_K)-h_K\}. \tag{3}
$$

A zero-deficit component occupying two strips must have \(4\le d_K\le6\), \(h_K=2\), and its anchor vertices in the shared boundary layer. The layered searches in Section 5 reached a minimum deficit of two in their tested families. The existence of a connected two-strip example with deficit zero or one, and a linear bound for a component spanning arbitrarily many strips in a tight ambient graph, remain unresolved.

A small example attaining deficit two in these tests uses complete consecutive joins of widths \((1,1,2,3,1,3,2,1,1)\). The layer-3 bag is \(K_2\sqcup K_1\), the layer-5 bag is \(K_3\), and the other bags are independent. The even layers give \(I\). The Hall closure consists of layers 2 through 6, inclusive. The exact invariants \((d,\alpha,R,f)\) are \((8,7,4,9)\) for \(G\) and \((4,5,3,7)\) for the connected closure.

## 2. Boundary allocation

### A tight counterexample to balancing both independence quotas

Construct two symmetric sides meeting at a common independent boundary \(T\) of size seven. Each side has an outer endpoint \(e\), a center \(b\) adjacent to \(e\), and an independent pair \(c,d\) adjacent to \(b\). In the layer next to \(T\), put one independent triple \(Q_S\) for each four-subset \(S\) of \(T\). Join distinct triples on the same side completely to each other. A vertex of \(Q_S\) sees \(c,d\) and exactly \(S\) in \(T\). There are no other edges. From the left endpoint the nine BFS layers are the indicated layers. The endpoints are at distance eight, and every vertex is within distance four of every vertex of \(T\), so the diameter is eight.

The two endpoints, both middle pairs, and \(T\) give an independent set of size thirteen. Suppose a forest selects \(s\) vertices of \(T\). On either side it uses at most two near triples, since three give a triangle, and only one triple can be used twice or more. Thus there are at most four near vertices.

| \(s\) | Side bound excluding \(T\) | Reason |
|---|---:|---|
| \(0,1,2,3\) | 6 | With no middle vertex the side can use up to four near vertices and \(e,b\). With one middle vertex the near choices lie in one triple. With both middle vertices and a near vertex, \(b\) and a second near vertex would each give a cycle. |
| 4 | 5 | Each triple has a selected neighbor in \(T\). With a middle vertex, two vertices from one triple give a square through that middle vertex and the selected neighbor. With no middle vertex, four near vertices would use a \(3+1\) selection. A selected neighbor in \(T\) of the triple of three and the other near vertex give a square with two members of the triple. |
| \(5,6,7\) | 4 | Each triple has two selected neighbors in \(T\), allowing at most one vertex from it. Two near vertices from different triples exclude both middle vertices by triangles. With exactly one near vertex, both middle vertices and \(b\) would give a square. |

The sum of \(s\) and twice the side bound is at most fifteen. The thirteen independent vertices and both centers \(b\) attain fifteen. The path bound gives \(\alpha=13\), so the graph is tight.

If a side is assigned \(T'\subseteq T\), its \(I\)-quota is \(3+|T'|\). If \(T'\) misses some \(S\), the independent set \(e,Q_S,T'\) has size \(4+|T'|\). Conversely, if \(T'\) meets every \(S\), an independent set using the near layer uses only one triple, omits \(c,d\), uses at most one of \(e,b\), and loses at least one assigned anchor. Sets avoiding the near layer meet the quota as well. To hit every four-subset requires at least four vertices. Two sides cannot both retain their quotas in any split of the seven anchors.

The counterexample concerns simultaneous independence quotas. The weaker residue allocation in Round 7 remains open. In this example the exact residue of either side is three for every assigned boundary size. Giving one side a single anchor and the other six achieves a loss on the first side and preserves the second side's independence budget.

### Keeping just one anchor can lose the residue certificate

For a partition at one shared boundary, retaining one anchor in the left part always balances the **right** independence quota. Take \(q\in L_4\), give layers \(0,\ldots,3\) and \(q\) to the left part, and let \(U\) be the remainder. An independent set in \(U\) can be adjoined to \(I\cap\bigcup_{j=0}^3 L_j\), since the remaining \(L_4\) vertices belong to \(I\) and the farther layers are at least two layers away. The result omits the forced vertex \(q\), so its size is at most \(A-1\). Thus \(\alpha(G[U])=|I\cap U|\).

There need not be a residue loss on the left for **any** choice of \(q\). Use the same nine-layer arrangement as above, but take \(|T|=21\) and replace each near bag by five disjoint copies of \(K_5\). Join each near vertex to all of \(T\) and to the corresponding middle pair. The two outer endpoints, the four middle vertices, and \(T\) give an independent set of size 27. The graph has diameter eight. If a forest uses at least two vertices of \(T\), it uses at most one vertex in each near bag. On each side it can then take at most four vertices outside \(T\), since taking the endpoint, the far center, both middle vertices and one near vertex makes a square. If it uses at most one vertex of \(T\), each near bag contributes at most ten and the rest of each side at most four. Either way the order is at most 29. Taking the displayed independent set and both far centers attains 29, and the path bound gives tightness.

If just one \(q\in T\) is retained in one side, its \(I\)-quota is four. The 25 near vertices have degree seven in that part, so the Caro–Wei lower bound on its residue is already \(25/8>3\) from those vertices alone. Its exact residue is six. The required inequality \(R\le3\) fails for every choice of \(q\), in either orientation. This answers the single-vertex version of the residue allocation question. Allowing larger subsets remains a separate question.

### Singleton boundaries and a matching-free linear class

When the bounding layers of a strip are singletons, let \(U_i\) be the open strip and \(a_i=|I\cap U_i|\). Any independent set in \(U_i\) together with both anchors is a forest, since the two anchors are distance four and have no common neighbor. Window tightness gives \(\alpha(U_i)\le a_i+1\). If a set attains \(a_i+1\), it meets the neighborhood of **both** anchors. Otherwise adjoining the missed anchor gives a maximum independent set of the window omitting the other anchor, contrary to forcedness. To see forcedness in the window, extend any of its maximum independent sets by the outside part of \(I\). Edges to that outside part would have to touch an anchor layer, which lies in \(I\). Thus retaining exactly one singleton anchor always balances the strip's independence quota. With all anchors singleton, assigning each strip its left anchor and leaving the last anchor alone balances all parts.

With all anchor layers singleton, if every open strip has \(\alpha(U_i)=a_i\), take the full even-indexed windows as disjoint parts. The leftovers are open strips or strips with one anchor and have their independence budgets. Round 7's window bound and vertex-partition subadditivity give \(\delta(G)\ge\lceil t/2\rceil\).

It suffices that both anchors are leaves **within their own four-edge window** for every wholly open strip left by the chosen parity. Deleting these two leaves decreases the window's forest number by exactly two. Thus \(f(U_i)=a_i+1\). Since \(U_i\) has an edge, \(f(U_i)\ge\alpha(U_i)+1\), which proves the needed equality. This is a matching-free class even with arbitrarily many unmatched outside vertices, as the triangle-closure family illustrates. At \(t=4\) the two parity choices leave only one wholly open strip each, respectively strip 1 and strip 2, together with a one-anchor end piece. If either of those middle open strips has its independence budget, \(\delta(G)\ge2\).

## 3. The restricted short arm

The full restricted statement, its leaf-endpoint version, and this assertion are equivalent:

> If \(H\) is connected with diameter three, \(R(H)=\alpha(H)\), and \(f(H)=\alpha(H)+1\), then every vertex of eccentricity three belongs to every maximum independent set.

Suppose a general short-arm counterexample \(S,u\) exists and let \(H=S-u\). By forcedness of \(u\), \(\alpha(H)=\alpha(S)-1\). The stated forest drop gives \(f(H)=\alpha(H)+1\), and a counterexample has \(R(H)=\alpha(H)\). Round 7's endpoint deletion result gives connectivity and shows that the opposite endpoint \(q\) remains distance three from each neighbor \(x\) of \(u\). The general bound on \(f-R\) gives \(d(H)\le3\). A maximum independent set of \(S\) with \(u\) removed is maximum in \(H\) and omits \(x\).

Conversely, for such an \(H,x\) with \(x\) omitted in a maximum independent set, attach a fresh leaf \(z\) to \(x\). The new diameter is four. The independence number increases by one, using the chosen set and \(z\), and the forest number increases by one because a leaf always extends a forest. This gives a restricted counterexample with a leaf endpoint.

### Proof when the deletion graph is triangle-free

**Claim.** If \(H\) is connected and triangle-free with an edge, \(R(H)=\alpha(H)=a\), and \(f(H)=a+1\), then \(H\) is a star or a four-cycle.

For any maximum independent set \(I\), two adjacent outside vertices need a common neighbor in \(I\), or adjoining them to \(I\) gives a forest of order \(a+2\). This makes a triangle, so the outside set is independent. Two outside vertices need at least two common neighbors in \(I\) by the same forest test for a nonadjacent pair. Thus \(H\) is bipartite, and by connectedness every maximum independent set is one of the two entire color classes. If their sizes differ, the larger class is uniquely maximum. If their sizes agree, both classes are maximum.

Under \(R=\alpha=a\), every maximum-degree deletion preserves \(R=\alpha=a\). Once a class \(I\) is the only surviving original maximum independent set, each further maximum-degree deletion while edges remain lies outside \(I\). In an unbalanced graph take the larger class for \(I\) from the start. In a balanced graph with at least three vertices per side, delete one maximum-degree vertex and take \(I\) to be the opposite class. Each surviving outside vertex keeps its full \(I\)-neighborhood as outside vertices are deleted. When at least two outside vertices survive they still have two common neighbors, so there is an edge.

Ignore isolated vertices of \(I\) in the two calculations that follow, and add them back to the residue and the independence count.

1. With two outside vertices, let their private-neighbor counts be \(p,q\) and their common-neighbor count \(c\ge2\). If \(p+q>0\), exchange the centers if necessary so \(p\ge q\). The first layoff leaves an entry \(q+c-1\), \(q+c+1\) ones, and \(p-1\) zeros. The next layoff leaves an edge and the residue is \(p+q+c-1\). If \(p=q=0\), the graph is \(K_{2,c}\). The first layoff leaves \(c-1,2,1^{c-1}\), giving residue two for \(c=2\) and \(c-1\) for \(c\ge3\). Equality therefore requires that the two outside vertices have the same two neighbors.
2. If there were three outside vertices one step earlier, the third is adjacent to both common neighbors by the pair condition. Let its degree be \(m\). For \(m=2\) the nonisolated part is \(K_{3,2}\), whose independent side of size three beats the \(I\)-quota. For \(m=3\) the first layoff leaves \((2,2,2,1,1)\), of residue two. For \(m\ge4\) it leaves \((2,2,1,1,1,1)\) and \(m-4\) zeros, for residue \(m-1\). All cases contradict the surviving equality at the three-vertex stage.

In the unbalanced case, if the smaller class has two vertices, calculation 1 forces an isolated vertex in the larger class, contradicting connectivity. If it has more than two, calculation 2 gives a contradiction. Thus the smaller class is a singleton and \(H\) is a star. In the balanced case, class size at least four leads to the three-vertex stage. With class size three, after the first deletion calculation 1 would force an isolated vertex of \(I\). The original graph has minimum degree at least two, by the pair condition on both classes, making that isolation impossible. Balanced classes of size two give \(K_{2,2}\) by the pair condition and size one gives an edge. This proves the claim. Both listed graphs have diameter at most two.

Calculation 1 also proves the restricted lemma whenever the maximum independent set of \(H\) omitting \(x\) has a complement of size two, even without a triangle-free assumption. Let \(q\) be distance three from \(x\). Any maximum independent set omitting \(x\) must contain \(q\), by the distance-three forest test. A neighbor \(y\) of \(q\) lies outside that set, is nonadjacent to \(x\), and has the private neighbor \(q\). The two outside vertices \(x,y\) share at least two independent neighbors and calculation 1 applies.

## 4. Consequences at diameter sixteen with deficit one

In this regime the only forest value at issue is \(f=A+4\). A certificate of \(\delta\ge2\) for a tight graph gives \(f-R\ge6\). In addition to the previous rounds' classes, Round 8 gives this certificate under the singleton-anchor condition in Section 2 or whenever (3) reaches two. One eligible core outside \(D\) and vertices of \(D\) in two distinct anchor layers already suffice by Round 7's (3), even when the anchors are in different closure components. The triangle-closure family also satisfies the desired bound by its separate partition.

For the \((4,12)\) split, the deletion graph in the short-arm lemma is \(H=C_4\). For the \((13,3)\) split it is \(H=C_3+u\), the three-edge rooted arm before attaching the fictitious leaf. The Round 7 reductions give \(d(H)=3,\ R(H)=\alpha(H),\ f(H)=\alpha(H)+1\) and a diameter-three endpoint omitted from a maximum independent set. Both splits are now excluded whenever this \(H\) is triangle-free or is within the pointed enumeration's order bound. For \((13,3)\) the order bound counts the separator in \(H\).

The unrestricted versions of the two splits, the \((1,15)\) split, and the forced maximum-degree deletion cases preserving or nearly preserving the geodesic remain open. Round 6 excluded \((7,9)\) and \((10,6)\). The separate regime \(d=16,\ \delta=0,\ f=A+5\) is outside these conclusions.

In particular, if a single closure component occupies all four strips and there is no eligible core outside \(D\), the forced anchors certify just one unit. The diameter and forest bounds in (2) put that component in diameter 12–16. At diameter 12 its forest gain is at least three, and at diameters 13–16 it is at least four. In (3) the corresponding values of \(\lambda\) are four and five, so the metric estimate alone cannot certify the second unit.

## 5. Reproducible Python checks

Run the accompanying script from this directory with Python 3.10 or later and NetworkX for the atlas. It imports the exact bitmask invariants from the existing repository. [Round 8 checks](round8_checks.py) · [Exact bitmask routines](claude/inv.py)

```powershell
py -3.10 round8_checks.py --pointed-order 10 --random 700000 --layered-random
```

- **Connected atlas Hall closures.** Requiring a maximum independent set for which the whole graph is reached gives counts by order and deficit \((3,0):1\), \((4,0):1\), \((5,0):11\), \((6,0):34\), \((7,0):276\), \((7,1):222\). Each unlabeled graph is counted once. The code uses the actual alternating search and also verifies the triangle-free classification in the atlas.
- **Fixed examples.** For the tight triangle-closure family at \(t=1,\ldots,5\), \(R(G)=3,4,6,8,9\) and \(R(D)=1,2,3,4,5\). The code checks the exact global forest and independence numbers for \(t\le3\) and the local parts for every \(t\). It checks the portal-clique residue through 48 cliques and all \(2^7\) boundary assignments. The exact one-side forest maxima for \(s=0,\ldots,7\) are \(6,6,6,6,5,4,4,4\).
- **Connected layered closures.** An exact restricted enumeration uses two five-layer arms with two middle vertices per side and arbitrary induced near-anchor bags of order at most five. It enumerates the sets adjacent to the shared anchor up to relabeling such a set as a prefix, uses a full near-anchor join on one side, and requires at least one arm to lose a forest vertex when the shared anchor is deleted. It yields 197 arm templates and 2,271 pairs with connected closures occupying both strips, all of deficit two. The wider seeded search uses arbitrary allowed edges in both arms, with the same forest condition for gluing. It found 9,091 distinct labeled arm templates and 41,768 sampled pairs whose closure was connected and occupied both strips, counted with multiplicity. The minimum deficit was two, attained by 117 samples.
- **Short-arm atlas.** The connected diameter-three graphs with \(f=\alpha+1\) and \(R=\alpha\) have counts \(1,4,18\) at orders \(5,6,7\), with respectively \(2,9,46\) vertices of eccentricity three across these graphs. All those vertices are forced.

The pointed enumeration exploits the structure of a potential counterexample. Label \(x\) the omitted endpoint, \(q\) an opposite endpoint, and \(y\) a neighbor of \(q\). The whole distance-three layer from \(x\) must belong to \(I\), since two vertices distance three apart could be added together if both were outside. The vertices \(x,y\) are outside \(I\) and have at least two common neighbors \(c_1,c_2\) in \(I\). These five labels induce a fixed core in BFS layers \(0,3,2,1,1\) respectively. The extras can be permuted to use one multiset of layer and \(I\)-membership labels per case. The code enumerates edges to \(I\) first, then uses common-neighbor counts to determine allowed edges among outside vertices. It checks the actual BFS layers, diameter, residue, exact independence number and forest number. The counts are pointed labeled templates and can include several copies of the same underlying graph.

| Order of \(H\) | Templates satisfying the pair test | \(R=|I|=\alpha\), BFS and diameter checks, by forest gap |
|---:|---:|---|
| 5 | 1 | none |
| 6 | 14 | none |
| 7 | 205 | gap 2: 2 |
| 8 | 4,688 | gap 2: 67, gap 3: 30 |
| 9 | 198,396 | gap 2: 1,292, gap 3: 1,722 |
| 10 | 16,486,923 | gap 2: 26,461, gap 3: 88,782, gap 4: 427 |

There is no gap-one case. This verifies the endpoint assertion for \(H\) through order ten and the restricted lemma for \(S\) through order eleven. Orders below five cannot contain the required core. A further 700,000 planted random trials on orders 5–18 yielded three checked templates with the exact residue and independence requirements, all with gap two. The low acceptance count limits the evidence from the random run.
