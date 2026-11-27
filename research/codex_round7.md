# Written on the Wall II Conjecture 61 — Round 7

The Diameter-4 Short-Arm Lemma is **false**. A minimum-order counterexample has eight vertices. Deleting its specified endpoint changes $(d,\alpha,R,f)$ from $(4,4,3,5)$ to $(3,3,3,5)$. The example leaves open the stronger statement in which the forest number drops by one under the deletion. That stronger statement would exclude both the $(4,12)$ and $(13,3)$ splits.

For the global question, tightness forces **whole distance layers** into every maximum independent set. This gives a matching-free residue certificate for every full four-edge window and a partition bound with a local independence penalty. A second bound isolates a maximum matching's Hall deficiency in one induced part without charging its residue as a penalty. For complete layer joins with independent even bags and clique odd bags, an analytic argument gives **$\alpha-R\ge t$** whenever $d=4t$ and $f=\alpha+t$, with arbitrary bag sizes. The Hall bound also gives the full $\lceil t/2\rceil$ deficit for a family with arbitrarily many unmatched vertices. The unrestricted linear deficit theorem remains open.

Deleting a diametral endpoint of a tight graph preserves all distances between surviving vertices. In the diameter-16 endpoint branch this reduces the deletion diameter to **15 or 16**. The four unrestricted diameter-16 branches requested here remain open. Section 5 gives the revised reductions, including the connection between the two separator cases and the same stronger local statement. In the diameter-16 tight regime, any hypothesis giving at least two units of deficit through (2), (3), or Section 3 excludes all four branches at once.

Write $A=\alpha(G)$, $\delta=\alpha-R$, and $f$ for the largest induced forest order. A vertex is forced if it lies in every maximum independent set. This report uses Round 6's vertex-partition inequality, its six-vertex core and its matching certificate. Earlier results used below are $f\ge \alpha+\lceil d/4\rceil$, $f-R\ge \lfloor d/4\rfloor+1$, the conjecture through diameter 15, and $R(G)\le R(G-v)$ for a maximum-degree vertex $v$. [Original conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf) · [Round 6](codex_round6.md) · [Round 5](codex_round5.md) · [Residue and path bounds](codex_report.md)

## 1. Tightness across whole distance layers

Fix a diametral geodesic $P=p_0,\ldots,p_{4t}$, assume $f=A+t$, and write $L_j$ for the distance-$j$ layer from $p_0$. A strip consists of $L_{4i+1},L_{4i+2},L_{4i+3}$ for some $0\le i<t$. In this section $I$ is any maximum independent set.

**All of $L_{4i}$ is forced.** Round 6 gives $p_{4i}\in I$, so $p_{4j+1},p_{4j+3}\notin I$ in every block. Given $v\in L_{4i}\setminus I$, select $p_{4j+1}$ for $j<i$ and $p_{4j+3}$ for $j\ge i$. These $t$ vertices and $v$ are in layers with pairwise separation at least three. Their union with $I$ induces a star forest of order $A+t+1$, a contradiction.

**Pairs in one strip.** Let $x,y$ be distinct vertices outside $I$ in the same strip $i$. Choose $p_{4j+1}$ for $j<i$ and $p_{4j+3}$ for $j>i$. These $t-1$ centers are at distance at least three from each other and from $x,y$. A cycle after adding the $t+1$ vertices to $I$ must therefore occur on $I\cup\{x,y\}$. If $xy$ is an edge, this requires a common neighbor in $I$. If $xy$ is absent, it requires two distinct common neighbors in $I$. In particular, opposite outside vertices from layers $4i+1$ and $4i+3$ share at least two common neighbors in $I\cap L_{4i+2}$.

**Full windows are tight on their own.** For $0\le i<i+k\le t$ define
$$
W=G\left[\bigcup_{h=4i}^{4(i+k)}L_h\right].
$$
Take an arbitrary forest in $W$, all of $I\setminus V(W)$, the left centers $p_{4j+1}$ for $j<i$, and the right centers $p_{4j+3}$ for $j\ge i+k$. The outside centers have no edges to $W$ and induce a star forest with the outside $I$-vertices. The outside $I$-vertices have no edges to $W$ either. Any such edge would have to touch one of the boundary layers of $W$, both contained in $I$. Therefore
$$
f(W)\le |I\cap V(W)|+k.
$$
The component containing the subpath supplies at least $k$ above its independence number, and every other component supplies at least zero. Since $I\cap V(W)$ is independent, equality holds. Thus $\alpha(W)=|I\cap V(W)|$, $f(W)=\alpha(W)+k$, and all other components are isolated vertices. The nontrivial component has diameter $4k$ by the path bound and the surviving geodesic. Applying $f-R\ge \lfloor d/4\rfloor+1$ to that component proves
$$
R(W)\le |I\cap V(W)|-1. \tag{1}
$$

## 2. Partition bounds beyond a saturating matching

### Absorbing full strips and accounting for the remainder

The bare two-center group has an exact residue calculation. Take nonadjacent centers with $a$ and $b$ private $I$-neighbors, respectively, and $c$ common $I$-neighbors, with $c\ge2$ and $a+b\ge1$. Assume $a\ge b$ by exchanging the centers. The degrees are $a+c,b+c,2^c,1^{a+b}$. After laying off $a+c$, the list has one entry $b+c-1$, exactly $b+c+1$ ones, and $a-1$ zeros. The next layoff leaves two ones, giving one last positive deletion. Thus the residue is $a+b+c-1$, one less than the indicated independent side. This calculation covers the six-vertex core and its expansion by all private or common $I$-neighbors of the two centers. Any further absorption has to account for its effect on the remaining independence budget.

Take any collection $J$ of nonconsecutive block indices from $0,\ldots,t-1$. Use the full windows of length four at those indices as disjoint parts $B_j$, and let $U$ be the remaining vertices. The partition inequality and (1) give
$$
\delta(G)\ge |J|+|I\cap U|-R(G[U])
           \ge |J|-\big(\alpha(G[U])-|I\cap U|\big). \tag{2}
$$
For all even indices, the leftover pieces are the intervening open strips and, if $t$ is even, the final strip with its final anchor layer. They have no edges between them. The odd parity gives the analogous partition with its possible end pieces. Thus the penalty in (2) can be bounded piece by piece. One sufficient test is that every independent set $X$ of outside vertices in a leftover piece has at least $|X|$ neighbors in that piece's part of $I$. This test is necessary and sufficient for the local independence budget, by replacing those neighbors with $X$. It only checks independent $X$, so it can hold even when Hall's condition fails on arbitrary $X$. An $I$-represented clique partition is another sufficient test. In such a partition each clique contains exactly one member of $I$.

There is also a sufficient condition on the boundary. Let $T$ be the union of the selected windows' boundary layers that have a neighboring strip in $U$. If $\alpha(G-T)=A-|T|$, then $\alpha(G[U])=|I\cap U|$. Indeed, adjoining $I\cap ((\bigcup_j B_j)\setminus T)$ to any independent set of $U$ is safe. Any edge from those vertices to $U$ would have to touch $T$. The condition follows from forcedness when $T$ is a singleton. For several vertices it requires an additive loss assumption.

The independence penalty can be positive even with all the forced-layer structure. Use complete consecutive joins of independent bags of widths
$$
(1,1,2,1,3,3,2,1,1).
$$
This has $(d,\alpha,R,f)=(8,9,4,11)$ and the even bags give $I$. Taking the full first window leaves $\alpha(G[U])=4$ and $|I\cap U|=3$. Taking only one vertex of layer 4 with layers 0 through 3 gives $R(B)=3=|I\cap B|-1$ and $\alpha(G[U])=|I\cap U|=5$. This is an example in which leaving some of the boundary in $U$ is enough. A universal absorption theorem for all tight graphs, with the proposed expanded windows $[4i-1,4i+5]$, remains open.

### Isolating a Hall-deficient part with zero independence penalty

Put $C=V(G)\setminus I$, and let $M$ be a maximum matching of the bipartite graph consisting of the $C$-to-$I$ edges. Start an alternating search at all unmatched vertices of $C$, using edges outside $M$ from $C$ to $I$ and edges of $M$ from $I$ to $C$. Let $X\subseteq C$, $Y\subseteq I$ be the reached sets.

Then $N_I(X)=Y$, $X\cup Y$ is closed under $M$, every vertex of $Y$ has a mate in $X$, and $M$ saturates $C\setminus X$ into $I\setminus Y$. To see $N_I(X)=Y$, the only incident edges omitted by the search from $C$ are matching edges. If a reached vertex of $C$ has such an edge, the search already traversed it from its mate in $Y$. An unmatched vertex of $Y$ would furnish an augmenting path.

Write $D=G[X\cup Y]$. Since no vertex of $X$ has a neighbor in $I\setminus Y$, an independent set of $D$ larger than $Y$ would augment $I$ in $G$. Thus $\alpha(D)=|Y|$. The complementary part also has independence number equal to its number of $I$-vertices, by its saturating matching. Consequently
$$
\delta(G) \ge \delta(D)+\delta(G-(X\cup Y)).
$$
More specifically, let $J$ be any collection of nonconsecutive anchored blocks whose six core vertices avoid $X\cup Y$. Their matching closures avoid $X\cup Y$ too. Use Round 6's certificate on each closure, and use the matching for the residual part of $G-(X\cup Y)$. This gives
$$
\delta(G) \ge |J|+\delta(D). \tag{3}
$$
The bound has no term proportional to the number of unmatched vertices. If the alternating search reaches all the cores, it supplies no new core losses.

**An infinite Hall-deficient family covered by (3).** Start with $4t+1$ consecutive bags, all singletons except for independent pairs at layers $4i+2$. At the middle layer $4i+2$ of each odd-indexed strip, add a clique of arbitrary order at least three, joined to the independent pair there and to both adjacent singleton centers. The middle bag still has independence number two and forest number three. Partition along the first $4t$ layers into four-bag parts and leave the final singleton alone. In each part a forest has at most four vertices. With neither center present it takes at most the first singleton and a three-vertex forest in the middle. With at least one center it must choose independently in the middle. If it takes both centers, its middle choice has size at most one. The even-side set $I$, containing the anchors and every original middle pair, has size $3t+1$. Thus $f\le4t+1=|I|+t$, and the path lower bound forces $\alpha=|I|$ and $f=|I|+t$.

Match the centers of each even-indexed strip to its two middle vertices. Match the centers of each odd-indexed strip to its two anchors, and two members of its inserted clique to its middle pair. This is a maximum matching, since each inserted clique has only its two middle vertices as neighbors in $I$, and all the other outside vertices are already matched. Its alternating search reaches just the inserted cliques and their middle pairs. Those sets are disjoint from the cores of all even-indexed strips, so (3) gives $\delta\ge\lceil t/2\rceil$ for every $t$, with arbitrarily many unmatched vertices for any $t\ge2$.

For comparison, a matching of size $q$ entirely inside a set of $m$ unmatched vertices bounds that set's residue by $m-q$ using edges and singleton parts. A clique partition gives the number of its cliques as a bound. These are computable upper bounds on the residue term in Round 6, and either can still leave a positive penalty. A clique containing one available vertex of $I$ can be used at no extra cost as part of the remainder in (2). Likewise a cycle on $h$ vertices has residue $\lceil h/3\rceil$, since its degree list consists entirely of twos, and can be charged to its part of $I$ if that part has at least $\lceil h/3\rceil$ vertices. An unrestricted matching or fractional matching inside the unmatched set gives no guarantee of such $I$-budgets.

The Nemhauser–Trotter half-integral part can contain every vertex, including all core vertices. In the complete joins of widths $(1,3,2,3,1)$ with clique odd bags and independent even bags, $A=4$, $R=2$, $f=5$, and the cover of size six fails Hall. Give the edges incident to the extreme singleton bags weight $1/3$ and all other edges weight $1/6$. This is a fractional perfect matching with strictly positive weights on every edge. Summing the vertex-cover LP constraints with those weights shows that the all-half assignment is optimal and every optimum is tight on every edge. A triangle and connectivity then force every variable to be $1/2$. The fractional independence number here is five, while the available integral independence budget is four. This graph even has a perfect matching in the ordinary graph. Match the two extreme vertices to their respective odd cliques, match both middle vertices into the left clique, and match the two remaining right-clique vertices to each other. The ordinary perfect-matching case of the Gallai–Edmonds decomposition therefore gives no saturated matching into $I$ here.

### Maximum-degree deletion outside $I$

The proposed deletion is valid. If $v\notin I$ has maximum degree, then
$$
R(G)\le R(G-v),\qquad \alpha(G-v)=A,\qquad f(G-v)\le f(G).
$$
In particular $\delta(G)\ge \delta(G-v)$. If the surviving graph still contains a geodesic of length $4t$, the path lower bound makes its forest number exactly $A+t$. So a sequence of such outside deletions that preserves the geodesic scale and reaches Hall saturation transfers Round 6's full linear bound back to $G$. A sequence that reaches a graph satisfying (2) or (3) transfers the corresponding bound. A drop in $\delta$ can occur but provides no lower bound on the final deficit by itself.

Three exact examples distinguish different ways the strategy can stop. All widths below describe complete consecutive joins.

| Example | Tight invariants before deletion $(d,\alpha,R,f)$ | What happens |
|---|---|---|
| $(1,3,2,3,1)$, odd bags cliques | $(4,4,2,5)$ | Both maximum-degree vertices are in the even middle bag. The cover fails Hall and the strategy cannot start. |
| $(6,1,2,1,1,3,2,3,1)$, bags 5 and 7 cliques | $(8,12,6,14)$ | Hall fails before deletion. The unique maximum-degree vertex is the singleton of layer 1, outside $I$. Its deletion disconnects the graph and destroys every length-eight geodesic. |
| $(1,1,2,2,2)$, all bags independent | $(4,5,3,6)$ | Deleting a maximum-degree vertex in layer 3 gives $(4,5,4,6)$. This drops $\delta$ from two to one while preserving the diameter and tightness. |

The counting argument and examples use $I$ as the even side. In the second example, the six outside vertices of layers 5 and 7 have just four neighbors on the even side. Thus Hall failure there is local, even though $I$ contains more vertices than its complement.

## 3. An analytic matching-free linear theorem for complete joins

**Four-bag bound.** Suppose the widths of four completely joined consecutive bags are $(a,b,c,d)$, with the first and third bags independent and the second and fourth cliques. For $a,b,d\ge1$ and $c\ge2$,
$$
R(a,b,c,d)\le a+c-1. \tag{4}
$$
The degrees by bag are $b, b-1+a+c, b+d, d-1+c$. If the third bag has maximum degree, deleting one of its vertices leaves independence number at most $a+c-1$. The first bag cannot have maximum degree, since the second-bag degree exceeds it. A maximum-degree vertex of a clique of size at least two can be deleted and the bound follows by induction on $b+d$. The fourth bag of size one cannot have maximum degree, because its degree would be $c<b-1+a+c$.

The remaining case has $b=1$ and the second bag maximum, so $d\le a+1$. If $d=a+1$, the fourth bag ties it. This fourth clique has size at least two and the inductive deletion applies. For $d\le a$ compare the first Havel–Hakimi step to the removal of the lone second-bag vertex, decrementing all of the third and fourth bags and $a-d$ entries in the first bag. The comparison list is
$$
(d^c, (d+c-2)^d, 1^d, 0^{a-d}),
$$
with exponents denoting multiplicities. It is graphic. Use a star on $d+1$ vertices, disjoint from the complete join of $K_d$ and an independent set of size $c-1$, together with $a-d$ isolates. The independence number of this realization is $d+(c-1)+(a-d)=a+c-1$. The genuine first-step list is majorized by this list, so its residue is at most that independence number. This completes the induction.

**Global theorem.** Use $4t+1$ nonempty bags with independent even bags and clique odd bags, and complete joins between consecutive bags only. The even bags realize $A$. Indeed, an independent set using $k>0$ odd bags gets at most $k$ vertices there and misses at least $k+1$ neighboring even bags. The tight condition $f=A+t$ holds exactly when every bag at position $4i+2$ has size at least two. Necessity follows from the two common neighbors in Section 1.

For sufficiency, group the first $4t$ positions into disjoint four-bag intervals and leave the last bag alone. On a four-bag interval an induced forest takes at most $a+c+1$ vertices. Two singleton odd choices allow at most one third-bag vertex, due to the four-cycle on two third-bag vertices. A doubled odd choice excludes its neighboring even bags due to triangles. If both odd choices are doubled, both even bags of the interval are excluded, and $4\le a+c+1$. These cases together give the upper bound $A+t$, and the path bound gives equality. The same partition with (4) yields
$$
R(G)\le A-t,\qquad f(G)-R(G)\ge 2t.
$$
There is no matching hypothesis, and odd clique sizes are unrestricted.

The bound also gives $\alpha(G-u)-R(G-u)\ge t$ for every diametral endpoint $u$ in this family. Such a vertex belongs to an extreme bag. If the bag survives, the same four-bag partition in the original orientation gives the bound for the new widths. If the bag vanishes, start from the opposite extreme and partition the remaining $4t$ bags into four-bag intervals with no leftover. Each interval still has the required third-bag size. The original even side minus the deleted vertex has size $A-1$ and realizes $\alpha(G-u)$, since $u$ was forced in $G$. The example in Section 4 explains why the restriction to clique odd bags matters for this endpoint statement.

## 4. A minimum-order counterexample to the short-arm lemma

Use complete consecutive joins of five bags
$$
K_1,\quad K_2\sqcup K_1,\quad \overline{K_2},\quad K_1,\quad K_1.
$$
Denote the first vertex by $u$, the middle pair by $c_1,c_2$, the fourth-bag vertex by $y$, and the last by $q$. The diameter is four, attained by $u,q$. The set $\{u,c_1,c_2,q\}$ is the unique maximum independent set. An independent set meeting the second bag excludes $u,c_1,c_2$ and gets at most two from that bag and one of $y,q$. An independent set avoiding the second bag cannot improve on the displayed size four.

For $f=5$, a forest of size five takes the full second bag and the edge $yq$. To bound any forest, condition on the number selected from the second bag.

- With zero selected, only five vertices are available elsewhere.
- With one selected, taking both $c_1,c_2$ and $y$ would close a four-cycle. At most four of the five other vertices can be taken.
- With two selected, at most one of $u,c_1,c_2$ can be taken, since each of these three is adjacent to both selected vertices. The possible additions $y,q$ give at most five in total.
- With three selected, the second bag contains an edge, so none of $u,c_1,c_2$ can be taken without a triangle. Again the bound is five.

Now $\alpha(S-u)=3$ by forcedness of $u$. Its degrees are $(4,4,3,3,3,2,1)$ in decreasing order. The positive Havel–Hakimi deletions are $4,3,2,1$, leaving three zeros. Also $f(S-u)=5$ by the same forest witness. Hence $R(S-u)=\alpha(S-u)=3$. Deleting the other endpoint $q$ instead gives $(d,\alpha,R,f)=(3,3,2,4)$.

The exhaustive check below proves minimality. Any tight diameter-four graph contains the labelled six-vertex core, with $u$ at layer 0. The core edges are fixed and its four indicated independent vertices belong to some maximum $I$. Every other vertex can be labelled by its distance layer and its membership in $I$; layer 1 vertices are outside $I$, and layer 4 vertices are in $I$ by Section 1. The enumeration uses all allowed edges incident to the extra vertices, checking the actual layers, diameter, independence and forest number. It covers 1, 48 and 4,160 labelled instances at orders six, seven and eight respectively. There are no examples below eight and three labelled hits at eight. Order five or below cannot contain the core.

The strict endpoint-deletion statement for all $4t$ is therefore false as written. For $t=2,3,4$, a separate search of 10,000 complete joins per $t$, allowing independent, clique, paw, and edge-plus-singleton odd bags, found no equality $R(S-u)=\alpha(S-u)$. Among the 5,874, 4,789 and 3,905 tight samples in those three groups, the minimum deletion deficits were respectively 2, 5 and 9. These samples use a singleton first bag and do not resolve the unrestricted statements for fixed $t\ge2$.

## 5. Diameter sixteen with $\delta=1$

Consider the hypothetical case $d=16, f=A+4, R=A-1$, and let $u$ have maximum degree. Use a diametral geodesic through the separator in the separator branches. Retain Round 6's arm-length convention, and use $C_a,C_b$ for the two endpoint components after deletion. In a surviving separator branch, all additional components are singleton, the component gains over their residues are exact, and $R(G)=R(G-u)=\sum_C R(C)$. If $a\equiv1\pmod{3}, b\equiv0\pmod{3}$, then the rooted $a$-arm extends its forest by one at $u$ and the rooted $b$-arm has unchanged forest order. These are the Round 6 saturation conclusions.

### The $(4,12)$ and $(13,3)$ branches share one local obstruction

The counterexample in Section 4 refutes the proposed local lemma, but the following restricted version would suffice for both splits.

> If $S$ has diameter four, $f(S)=\alpha(S)+1$, $u$ is a diametral endpoint, and $f(S-u)=f(S)-1$, then $R(S-u)<\alpha(S-u)$.

For $(4,12)$ the root must be forced. If $\alpha(G-u)=A$, the long component $C_{12}$ has at least two distant forced anchors and hence deficit at least one. By saturation and the length-eleven path in $C_{12}$, its deficit is exactly one and $f(C_{12})=\alpha(C_{12})+3$. The rooted long arm $L=C_{12}+u$ has the same forest number and contains the length-twelve geodesic. This forces $\alpha(L)=\alpha(C_{12})$ by the path bound. Now $L$ is tight on that geodesic, so its endpoint $u$ is forced in $L$, contradicting the equality of independence numbers.

In the forced-root branch, the rooted short arm $S=C_4+u$ has diameter four, $f(S)=\alpha(S)+1$, and $\alpha(S)=\alpha(C_4)+1$. Saturation gives $R(C_4)=\alpha(C_4)$ and $f(S)=f(C_4)+1$. This would violate the restricted statement.

For $(13,3)$, $u=p_{13}$ is outside every maximum independent set because it is adjacent to a forced anchor. Thus $\alpha(G-u)=A$. The component $C_{13}$ has deficit at least one by its distant forced vertices, so $C_3$ must have zero deficit. Write $a_3=\alpha(C_3)$. The rooted graph $L=C_3+u$ has
$$
f(L)=f(C_3)=a_3+1,\qquad \alpha(L)=a_3.
$$
The equality for $\alpha(L)$ follows since $L$ has an edge and $f(L)\ge \alpha(L)+1$. Keep $L$ as one part of the residue partition and use the components outside it as the other parts. The exact sum at $G-u$ gives $R(L)\ge R(C_3)=a_3$, hence $R(L)=a_3$. The geodesic from $u$ to $p_{16}$ has length three. The general diameter bound excludes $d(L)\ge4$. Attach a new leaf $z$ to $u$ in $L$ to form $S'$. Then $d(S')=4$, $\alpha(S')=a_3+1$, and $f(S')=a_3+2$, with $f(S'-z)=f(S')-1$. Since $R(S'-z)=\alpha(S'-z)=a_3$, this is a counterexample to the restricted statement with a leaf endpoint.

The pointed search below sampled 700,000 graphs with the core built in. Of 157,758 graphs passing the necessary pair condition and the actual layer and diameter checks, 332 were tight with $R(S-u)=\alpha(S-u)$. None were in the restricted case, and none had $u$ of maximum degree or a leaf. This supplies evidence on the restricted statement. It leaves both splits open in general. Section 3 excludes the obstruction whenever the corresponding diameter-four graph belongs to the complete join family covered there.

### The $(1,15)$ branch

The short component $C_1$ is a singleton $p_0$, a leaf at $u=p_1$. The other component $C=C_{15}$ has $R(C)=\alpha(C)-1$ and $f(C)=\alpha(C)+4$. The rooted graph $L=C+u=G-p_0$ has
$$
\alpha(L)=\alpha(C),\qquad f(L)=\alpha(C)+4,\qquad R(L)=\alpha(C)-1.
$$
The leaf always extends a forest, and its forcedness gives the equality of independence numbers. For the residue, partition off the leaf to get $R(L)\ge R(G)-1=\alpha(C)-1$. Since $L$ has diameter at least 15 and forest order $\alpha(C)+4$, the known gain of at least five gives the reverse bound. In a smallest tight deficit-one counterexample of diameter sixteen, $L$ must have diameter fifteen. The exact one-unit residue rise from adjoining the leaf is the remaining obstruction. The maximum-degree deletion argument preserves the residue upon deleting $u$ from $G$, but this case still requires a strict improvement of one unit.

### The maximum-degree endpoint branch

**Isometric endpoint deletion.** For any tight $4t$-diameter graph, let $u=p_0$. All neighbors of $u$ are outside $I$ in the first strip. Any distinct pair of such neighbors either has an edge or, by Section 1, has two common $I$-neighbors, at least one other than $u$. Any shortest path between surviving vertices that uses $u$ can therefore bypass $u$ using a walk of length at most the original length. Deletion cannot shorten distances, so $G-u$ is connected and isometric. Furthermore, every neighbor $x$ of $u$ shares two $I$-neighbors with $p_3$, because $x,p_3$ are in layers 1 and 3. Thus $\operatorname{dist}_{G-u}(x,p_{4t})=4t-1$, by the route through $p_3$ and the distance-layer lower bound.

In the diameter-16 branch put $H=G-u$. Forcedness and maximal degree give $R(H)=\alpha(H)=A-1$. The surviving path has length 15, and the gain bounds force $f(H)=f(G)=A+4=\alpha(H)+5$. Isometry now gives $15\le d(H)\le16$, and every neighbor of $u$ is at distance exactly 15 from the opposite path endpoint in $H$, in either case. The positive-deficit conclusion in the original endpoint conjecture would contradict the equality here, but Section 4 refutes that conjecture already at $t=1$. The restricted extending-forest statement would not apply here because $f(H)=f(G)$. The branch remains open in both possible diameters.

The isometry argument also applies to deletion of a vertex in a $0\bmod 4$ layer whose neighbors all lie in one strip. Every such neighbor is outside $I$. For a vertex with neighbors in two different strips, the pair argument only guarantees bypasses for pairs in the same strip.

## 6. Reproducible checks

Save the Python block as `round7_checks.py` in the workspace root. It imports the existing exact bitmask invariants from [`claude/inv.py`](claude/inv.py). The default run checks the fixed examples, 3,584 four-bag degree lists and the exhaustive small pointed cases. Passing two integers also runs the pointed and long complete-join samples. The larger pointed search takes longer than the fixed checks.

```powershell
py -3.10 round7_checks.py
py -3.10 round7_checks.py 700000 10000
```

For the long join search the dynamic program keeps the last two selected bag counts. If a bag has a selected neighbor, its own selection must be independent to avoid triangles. A bag with at least two selected vertices can have at most one selected vertex in the union of its adjacent bags, to avoid a four-cycle. These conditions suffice. Each positive run with at least two bags has singleton interior bags, with possible additional leaves only at its ends. A one-bag run can use any induced forest of that bag. The sentinel zero checks the last bag.

```python
import sys
from collections import Counter
from itertools import combinations, product
from random import Random

sys.path.insert(0, 'claude')
from inv import alpha, degs, delete, diam, dists, elim_seq, forest_num, from_edges, residue

CORE = {(0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5)}
CORE_LAYERS = [0, 1, 2, 2, 3, 4]
CORE_I = {0, 2, 3, 5}


def induced(g, vertices):
    vertices = list(vertices)
    return from_edges(len(vertices), ((i, j) for i, j in combinations(range(len(vertices)), 2)
                                     if g[vertices[i]] >> vertices[j] & 1))


def stats(g):
    return diam(g), alpha(g), residue(degs(g)), forest_num(g)


def bag_graph(widths, cliques=()):
    layers = []
    next_label = 0
    for width in widths:
        layers.append(list(range(next_label, next_label + width)))
        next_label += width
    edges = [(v, w) for first, second in zip(layers, layers[1:])
             for v in first for w in second]
    for layer in cliques:
        edges.extend(combinations(layers[layer], 2))
    return from_edges(next_label, edges), layers


def matching_size(g, independent):
    owner = {}

    def augment(v, visited):
        for w in sorted(independent):
            if not (g[v] >> w & 1) or w in visited:
                continue
            visited.add(w)
            if w not in owner or augment(owner[w], visited):
                owner[w] = v
                return True
        return False

    return sum(augment(v, set()) for v in range(len(g)) if v not in independent)


def examples():
    g = [194, 77, 210, 210, 44, 16, 15, 13]
    assert stats(g) == (4, 4, 3, 5)
    assert stats(delete(g, 0)) == (3, 3, 3, 5)
    assert stats(delete(g, 5)) == (3, 3, 2, 4)
    assert elim_seq(degs(delete(g, 0))) == [4, 3, 2, 1, 0, 0, 0]

    g, layers = bag_graph((1, 3, 2, 3, 1), {1, 3})
    independent = {v for layer in layers[::2] for v in layer}
    assert stats(g) == (4, 4, 2, 5)
    assert matching_size(g, independent) == 4 < len(g) - len(independent)
    assert {v for v, d in enumerate(degs(g)) if d == max(degs(g))} == set(layers[2])
    # Fractional matching weights multiplied by six.
    six_weights = {v: 0 for v in range(len(g))}
    for v, w in combinations(range(len(g)), 2):
        if g[v] >> w & 1:
            weight = 2 if v in layers[0] or w in layers[-1] else 1
            six_weights[v] += weight
            six_weights[w] += weight
    assert set(six_weights.values()) == {6}

    g, layers = bag_graph((1, 1, 2, 2, 2))
    v = layers[3][0]
    assert degs(g)[v] == max(degs(g))
    assert stats(g) == (4, 5, 3, 6)
    assert stats(delete(g, v)) == (4, 5, 4, 6)

    g, layers = bag_graph((6, 1, 2, 1, 1, 3, 2, 3, 1), {5, 7})
    v = layers[1][0]
    independent = {x for layer in layers[::2] for x in layer}
    assert stats(g) == (8, 12, 6, 14)
    assert matching_size(g, independent) < len(g) - len(independent)
    assert [x for x, d in enumerate(degs(g)) if d == max(degs(g))] == [v]
    h = delete(g, v)
    assert diam(h) == -1
    assert max(max(dists(h, x)) for x in range(len(h))) == 6

    g, layers = bag_graph((1, 1, 2, 1, 3, 3, 2, 1, 1))
    assert stats(g) == (8, 9, 4, 11)
    whole = {v for layer in layers[:5] for v in layer}
    assert alpha(induced(g, sorted(set(range(len(g))) - whole))) == 4
    assert sum(len(layers[i]) for i in (6, 8)) == 3
    grown = {v for layer in layers[:4] for v in layer} | set(layers[4][:1])
    assert residue(degs(induced(g, sorted(grown)))) == 3
    assert alpha(induced(g, sorted(set(range(len(g))) - grown))) == 5

    # At t=3 the only odd-indexed strip is strip 1.
    g, layers = bag_graph((1, 1, 2, 1, 1, 1, 7, 1, 1, 1, 2, 1, 1))
    clique = layers[6][2:]
    extra_edges = list(combinations(clique, 2))
    extra_edges += [(v, w) for v in clique for w in layers[6][:2]]
    for v, w in extra_edges:
        g[v] |= 1 << w
        g[w] |= 1 << v
    independent = {v for layer in layers[::2] for v in layer} - set(clique)
    assert diam(g) == 12
    assert alpha(g) == 10 and forest_num(g) == 13
    assert matching_size(g, independent) == 8
    assert residue(degs(g)) <= 8

    tests = 0
    for a, b, c, d in product(range(1, 9), range(1, 9), range(2, 9), range(1, 9)):
        g, _ = bag_graph((a, b, c, d), {1, 3})
        assert residue(degs(g)) <= a + c - 1
        tests += 1
    print('Fixed examples and four-bag widths checked:', tests)


def pair_condition(g, independent):
    mask = sum(1 << v for v in independent)
    for v, w in combinations(sorted(set(range(len(g))) - independent), 2):
        needed = 1 if g[v] >> w & 1 else 2
        if (g[v] & g[w] & mask).bit_count() < needed:
            return False
    return True


def check_pointed(g, layers, independent, counts):
    if not pair_condition(g, independent) or dists(g, 0) != layers or diam(g) != 4:
        return
    counts['eligible'] += 1
    h = delete(g, 0)
    a = len(independent)
    if residue(degs(h)) != a - 1:
        return
    counts['residue'] += 1
    if alpha(g) != a:
        return
    counts['alpha'] += 1
    f = forest_num(g)
    counts[f'forest gap {f - a}'] += 1
    if f == a + 1:
        assert alpha(h) == a - 1
        for v in range(1, len(g)):
            assert dists(h, v - 1) == dists(g, v)[1:]
        counts['tight'] += 1
        counts['extending'] += forest_num(h) == a
        counts['max root'] += degs(g)[0] == max(degs(g))
        counts['leaf root'] += degs(g)[0] == 1


def exhaustive_short():
    # A graph satisfying the hypotheses contains the labelled core.
    for extras in range(3):
        counts = Counter()
        labels = [(1, False), (2, False), (2, True),
                  (3, False), (3, True), (4, True)]
        for extra in product(labels, repeat=extras):
            layers = CORE_LAYERS + [layer for layer, _ in extra]
            independent = CORE_I | {v for v, (_, inside) in enumerate(extra, 6) if inside}
            required = CORE | {(0, v) for v in range(6, len(layers)) if layers[v] == 1}
            optional = [(v, w) for v, w in combinations(range(len(layers)), 2)
                        if w >= 6 and (v, w) not in required
                        and abs(layers[v] - layers[w]) <= 1
                        and not (v in independent and w in independent)]
            for mask in range(1 << len(optional)):
                g = from_edges(len(layers), required |
                               {e for i, e in enumerate(optional) if mask >> i & 1})
                counts['instances'] += 1
                check_pointed(g, layers, independent, counts)
        assert counts['tight'] == (3 if extras == 2 else 0)
        print('Order', 6 + extras, dict(counts))


def pointed_search(trials):
    rng = Random(61707)
    counts = Counter()
    for _ in range(trials):
        layers = CORE_LAYERS.copy()
        independent = set(CORE_I)
        for v in range(6, rng.randint(6, 19)):
            layer = rng.choices([1, 2, 3, 4], [3, 3, 3, 1])[0]
            layers.append(layer)
            if layer == 4 or layer in (2, 3) and rng.random() < .53:
                independent.add(v)
        q = rng.uniform(.35, .92)
        edges = set(CORE)
        for v, w in combinations(range(len(layers)), 2):
            if v in independent and w in independent or abs(layers[v] - layers[w]) > 1:
                continue
            if v == 0 or rng.random() < q:
                edges.add((v, w))
        g = from_edges(len(layers), edges)
        check_pointed(g, layers, independent, counts)
    print('Pointed search:', dict(counts))


def join_optimum(bags, forest=False):
    states = {(0, 0): 0}
    for i, (a, f, _) in enumerate([*bags, (0, 0, [])]):
        next_states = {}
        for (left, center), size in states.items():
            for right in range((f if forest else a) + 1):
                if forest:
                    if i and left + right:
                        if center > bags[i - 1][0] or (center >= 2 and left + right > 1):
                            continue
                elif center and right:
                    continue
                key = center, right
                next_states[key] = max(next_states.get(key, 0), size + right)
        states = next_states
    return max(states.values())


def join_residue(bags):
    widths = [0, *(len(degrees) for _, _, degrees in bags), 0]
    return residue([d + widths[i] + widths[i + 2]
                    for i, (_, _, degrees) in enumerate(bags) for d in degrees])


def long_search(trials):
    rng = Random(61708)
    odd_types = [(k, k, [0] * k) for k in range(1, 7)]
    odd_types += [(1, 2, [k - 1] * k) for k in range(2, 7)]
    odd_types += [(2, 3, [1, 1, 0]), (2, 3, [2, 2, 3, 1])]
    for t in (2, 3, 4):
        tight = equality = 0
        minimum = None
        for _ in range(trials):
            bags = [(1, 1, [0])]
            for i in range(1, 4 * t + 1):
                k = rng.randint(2 if i % 4 == 2 else 1, 5)
                bags.append(rng.choice(odd_types) if i % 2 else (k, k, [0] * k))
            a = join_optimum(bags)
            if join_optimum(bags, forest=True) != a + t:
                continue
            tight += 1
            assert join_optimum(bags[1:]) == a - 1
            r = join_residue(bags[1:])
            equality += r == a - 1
            deficit = a - 1 - r
            minimum = deficit if minimum is None else min(minimum, deficit)
        print('Long joins (t, tight, equality, minimum):', t, tight, equality, minimum)

if __name__ == '__main__':
    examples()
    exhaustive_short()
    if len(sys.argv) > 1:
        pointed_search(int(sys.argv[1]))
    if len(sys.argv) > 2:
        long_search(int(sys.argv[2]))


```
