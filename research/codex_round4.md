# Written on the Wall II Conjecture 61 — Round 4

**Lemma S is proved.** The same comparison gives residue subadditivity across a bridge. The conjectured diameter bound holds at arbitrary diameter for regular graphs and for 2-connected graphs of maximum degree at most four. It also holds for 2-connected graphs whose degrees are all four or five. A family of induced four-cycles on a geodesic gives a quantitative depth bound, but even in 2-connected graphs such a family can be arbitrarily large while $R=\alpha$. Diameter thirteen remains open here. The reduction and switch arguments below give additional necessary conditions for a counterexample.

Write $f=f(G)$ for the maximum order of an induced forest, $R=R(G)$ for the Havel–Hakimi residue, $\alpha=\alpha(G)$ for the independence number, $\tau=n-\alpha$ for the minimum vertex cover size, and $d=\operatorname{diam}(G)$. Write $\operatorname{dep}(G)=n-R(G)$. The target is $f-R\ge\lceil d/3\rceil$. I use the proof through diameter twelve and induced-subgraph monotonicity of depth from [Codex Round 3](codex_round3.md), and the one-vertex gluing conjecture and four-cycle observations from [Claude Round 3](claude_round3.md).

## 1. Lemma S and the bridge inequality

The first-step comparison is the same majorization argument used for maximum-degree deletion. Once a specified maximum entry $m$ is removed, decrementing the $m$ largest surviving entries gives a sequence majorized by the result of decrementing any $m$ distinct positive entries. Indeed, replacing a decrement at $b$ by one at $a\ge b$ replaces $(a,b-1)$ by the less concentrated pair $(a-1,b)$. Repetition places the decrements on the largest entries. If the comparison sequence is graphic, its residue is an upper bound on the original residue. I also use residue subadditivity over disjoint unions and the fact that an arbitrary-position layoff (remove an entry $k$ and decrement the $k$ largest survivors) gives a graphic sequence with residue at most the input residue. These are the ingredients in [Codex's original residue lemmas](codex_report.md). [Favaron–Mahéo–Saclé](https://doi.org/10.1002/jgt.3190150107) · [Amos–Davila–Pepper](https://doi.org/10.1016/j.disc.2013.12.013) · [Hiller, Corollary 3.1](https://arxiv.org/abs/2206.05820)

**Lemma S.** Let $G$ be obtained by identifying a marked vertex of $G_1$ with a marked vertex of $G_2$, forming the common vertex $v$. Then $R(G)\le R(G_1)+R(G_2)$. The factors can be disconnected, and the marked vertices can be isolated.

**Proof.** Induct on the sum of the orders of the factors. The edgeless case follows by counting vertices. Choose a maximum-degree vertex $x$ in $G$.

- If $x=v$, let $a_i=\deg_{G_i}(v)$. After removing the merged entry $a_1+a_2$, make $a_i$ decrements on the largest surviving entries within factor $i$. This is the disjoint union of the two arbitrary-position layoffs $L_i$ at the roots. It is graphic. The first-step comparison and the two residue inequalities give
  $$
  R(G)\le R(L_1\sqcup L_2)\le R(L_1)+R(L_2)\le R(G_1)+R(G_2).
  $$
- If $x\ne v$, take $x$ in $G_1$ by symmetry. Its degree is unchanged by gluing, and it is a maximum-degree vertex in $G_1$. Perform an ordinary Havel–Hakimi step within $D(G_1)$ at $x$, keeping track of the root entry, including when it is tied with other entries. Let $T_1$ be a realization of the resulting sequence with that entry marked. The comparison step in $D(G)$ makes the same decrements on the corresponding positions. If the marked entry decreases, decrease the merged entry by one. These are distinct positive positions, and the result is exactly the degree sequence of $T_1$ glued to $G_2$. Its residue is at most $R(T_1)+R(G_2)$ by induction, which equals $R(G_1)+R(G_2)$. The first-step comparison finishes the proof. $\square$

**Bridge inequality.** Let $G$ be obtained by taking disjoint graphs $G_1,G_2$ and adding one edge between their marked vertices. Then $R(G)\le R(G_1)+R(G_2)$. Use the same induction. At a maximum entry away from the bridge endpoints, compare with the ordinary step confined to its factor and apply induction to the resulting bridge join. At a maximum entry at one endpoint, remove that entry, decrement the other endpoint once to undo its bridge increment, and make the remaining decrements by the arbitrary layoff at the removed root in its own factor. The graphic comparison sequence is the disjoint union of that layoff and the other factor. The first-step comparison bounds the residue by the sum of the factor residues. $\square$

**Effect on cut vertices.** In a minimum-order counterexample, consider any cut vertex separating the endpoints of a diametral path into arms of lengths $a,b$. Split the graph at the cut vertex, assigning any other components to either side. Both factors are isometric. Their forest numbers combine with a loss of at most one vertex, and Lemma S bounds the residue by their sum. Hence $f(G)-R(G)\ge\lceil a/3\rceil+\lceil b/3\rceil-1$. This excludes remainders $(1,1),(1,2),(2,1)$ modulo three. In each surviving split the forest number must equal the sum of the two factor forest numbers minus one. This proves the conditional reduction in Claude's report. A bridge gives the sharper bound $\lceil a/3\rceil+\lceil b/3\rceil$, where $a+b=d-1$, because both maximum forests can be joined without losing a vertex. These reductions leave some cut-vertex configurations.

## 2. Induced four-cycles and a global depth bound

Fix a diametral path $P=p_0\ldots p_d$, a maximum independent set $I$, and an independent set $S\subseteq V(P)\setminus I$. Put $s=|S|$ and $t=f-\alpha$. Form the graph on $S$ in which two vertices are adjacent if they lie two apart on $P$ and have at least two common neighbors in $I$. As proved in Round 3, this graph is a disjoint union of paths. If its maximum matching size is $k$, then $t\ge s-k$. Choosing alternate vertices within each run of $P\setminus I$ gives $s\ge\lceil d/3\rceil$. In fact, if there are $r$ runs and $s$ such chosen vertices, $|V(P)\setminus I|\le 2s$ and $|I\cap V(P)|\le r+1\le s+1$.

**Core construction.** For each of the $k$ matched bad pairs $p_i,p_{i+2}$, choose one off-path common neighbor from $I$. There is such a neighbor because $p_{i+1}$ is their only possible common neighbor on $P$. The chosen vertex has distance exactly $i+1$ from $p_0$. Consequently its only possible path neighbors are $p_i,p_{i+1},p_{i+2}$. The triples of path positions for different matched pairs are disjoint, since all their endpoints are distinct members of the independent set $S$. Their off-path witnesses are also distinct and independent.

Let $H$ be induced by the path and the $k$ witnesses. Put $N=d+1+k$, let $e$ count the path endpoints used in the matched pairs, and let $j$ count witnesses adjacent to their middle path vertex. The entire degree sequence of $H$ is
$$
(3^{\,2k+2j-e},\ 2^{\,d-1-k-2j+2e},\ 1^{\,2-e}).
$$
This includes pairs within a run of $P\setminus I$, where the middle vertex can be adjacent to the witness. Lemma B gives
$$
\alpha-R\ge \max\{0,\operatorname{dep}(H)-\tau\},
\qquad
f-R\ge t+\max\{0,\operatorname{dep}(H)-\tau\}. \tag{1}
$$
One can also take the induced graph on $I\cup V(P)$ and use its depth in (1). The smaller core has an explicit sequence and works without an off-path degree bound in $G$. If $J$ is an induced subgraph anticomplete to $H$ and disjoint from it, one may replace $\operatorname{dep}(H)$ in (1) by $\operatorname{dep}(H)+\operatorname{dep}(J)$, by Lemma B and disjoint-union subadditivity.

**Quantitative form.** For $d\ge13$, set $q=\lfloor(2k+2j-e)/4\rfloor$, $r=(2k+2j-e)\bmod4$, and $b=2-e$. First run $q$ ordinary reductions, each removing a three and decrementing three threes. At that point the number of entries is $N-q$. If $r=0$, all entries are twos and ones. If $r>0$, one more reduction removes a three, decrements $r-1$ threes and $4-r$ twos, and leaves $b+4-r$ ones. There are enough twos for this step since their count before the step is $N-q-r-b\ge 3N/4-5>3$. A graphic list of $u$ twos and $v$ ones has residue $\lceil u/3+v/2\rceil$. This follows by reducing the twos in groups of three, or from the formula for degrees differing by at most one cited in Section 4. Therefore
$$
R(H)=
\begin{cases}
\left\lceil (N-q)/3+b/6\right\rceil,&r=0,\\
\left\lceil (N-q-1)/3+(b+4-r)/6\right\rceil,&r>0 .
\end{cases} \tag{2}
$$
In particular $R(H)\le (N-q)/3+3/2$. Since $q\ge k/2-5/4$, this gives the convenient uniform estimate
$$
\operatorname{dep}(H)\ge \frac{2d}{3}+\frac{5k}{6}-\frac54 .
$$
Together with $k\ge\max(0,s-t)$, this proves a depth gain linear in the number of matched obstructions, up to an additive constant. It gives a linear bound on $\alpha-R$ when the cover size $\tau$ stays below that depth by a linear amount. For example, for $\tau\le 2d/3$ and $t\le\lceil d/3\rceil-\varepsilon d$, it gives $\alpha-R\ge 5\varepsilon d/6-5/4$. The exact formula (2) in (1) proves the conjecture whenever $\operatorname{dep}(H)-\tau\ge \lceil d/3\rceil-t$ in the regime $t<\lceil d/3\rceil$. The outstanding comparison is with $\tau$ when many cover vertices lie outside the core. The unconditional $\Omega(d)$ bound on $f-R$ is already $\lfloor d/4\rfloor+1$ from the previous rounds. The new estimate reaches toward the coefficient $1/3$ under the stated cover condition.

### Why the number of bad pairs alone gives no residue deficit

For any $k\ge1$, take a chain of $k$ diamonds with hubs $u_0,\ldots,u_k$ and two middle vertices $a_i,b_i$ between $u_i,u_{i+1}$ for $0\le i<k$. Each middle vertex is adjacent to the two hubs and there are no other edges. Replace each of the $B=3k+1$ vertices by a clique of order $m\ge4$ with two distinguished vertices. Replace each old edge by two edges matching the distinguished vertices of its two cliques in the same order. The new graph is 2-connected. After deleting any vertex, the cliques remain connected and at least one edge remains across each old adjacency.

The diameter is $2k+2$. Between distinct cliques a path in the diamond chain lifts using a fixed distinguished vertex in each clique, with at most one extra edge at either end. Between private vertices of the two end cliques, all paths need at least $2k$ interclique edges and two intraclique edges. Use a geodesic of this length through the first distinguished vertices of the hubs and of the $a_i$ cliques. A maximum independent set takes the first distinguished vertex from each $a_i,b_i$ clique and a private vertex from each hub clique. Hence the hub positions on the geodesic form a path of bad pairs, with matching size $\lfloor(k+1)/2\rfloor$. Each selected pair has two common neighbors in the displayed independent set. They induce four-cycles on disjoint vertex sets.

Here $\alpha=B$ because one can take one private vertex per clique. Also $f=2B$ because taking two private vertices per clique gives a forest and three vertices in a clique give a triangle. The Caro–Wei sum $C(G)=\sum_v1/(\deg(v)+1)$ is at least $B(1-8/[m(m+4)])$, since only two vertices in each clique can have extra degree and each has at most four extra neighbors. Choose $m(m+4)>8B$. By $C(G)\le R(G)\le\alpha(G)$, this gives $R=\alpha=B$. Thus even a geodesic matching of bad pairs of unbounded size can coexist with zero residue deficit. These examples have $f-\alpha=B$, so a theorem using small $f-\alpha$ can still distinguish them. [Favaron–Mahéo–Saclé](https://doi.org/10.1002/jgt.3190150107)

## 3. Diameter thirteen, and its implication for fourteen and fifteen

Suppose there is a counterexample of diameter thirteen, fourteen or fifteen. Choose one of minimum order in this range. Every proper connected induced subgraph $C$ supplies at least $\min(5,\lceil\operatorname{diam}(C)/3\rceil)$ above its residue. This uses the proof through twelve, minimality for thirteen through fifteen, and the general $\lfloor\operatorname{diam}(C)/4\rfloor+1$ bound from sixteen onward. A singleton supplies zero.

Maximum-degree deletion and the reductions in [Synthesis](SYNTHESIS_D1MOD3.md) exclude fourteen and fifteen in this joint minimum-order argument. If the maximum-degree vertex is not an endpoint and does not separate the endpoints, their component still has diameter at least $d$. If the vertex is an endpoint, the surviving path has length $d-1$, enough at both fourteen and fifteen. For a separating vertex at diameter fifteen the residue gaps on the components after deletion already sum to at least five. At diameter fourteen the only arm remainders that can fail to give five from the components are $(1,1)$, and Lemma S gives five on the two rooted sides. Hence a proof at thirteen suffices for all three diameters.

At $d=13$ the path bound and $R\le\alpha$ give
$$
f=\alpha+4,\qquad R=\alpha.
$$
For any maximum-degree vertex $u$, we have
$$
R(G)=R(G-u)=\sum_i R(C_i)=\sum_i\alpha(C_i)=\alpha(G-u)=\alpha(G),
$$
where the $C_i$ are the components of $G-u$. All intermediate inequalities are in the same direction by maximum-degree deletion, disjoint-union subadditivity and the independence bound.

### Separators

The separator reduction leaves maximum-degree arm lengths $(1,12),(4,9),(7,6),(10,3)$, written with the length congruent to one first. To see the additional saturation, write the arms as $a=3x+1$ and $b=3y$ with $x+y=4$. The endpoint components have forest gains at least $x$ and $y$ over their residues, so the gains must be exactly $x$ and $y$, and all other components are singletons. If $f(C_a+u)=f(C_a)$, the bound keeping the maximum-degree root in this one side (Inequality (1) in [Codex's original report](codex_report.md)) yields five. Thus a maximum forest of $C_a$ extends by $u$. If one also extends on the length-$b$ side, joining those forests with $u$ and the singleton leaves gives five. Consequently $f(C_b+u)=f(C_b)$. In the $(1,12)$ split the short arm is a leaf because $x=0$. Lemma S also excludes any separating cut vertex at positions $2,5,8,11$ on the geodesic, independent of maximum degree. The bridge inequality excludes bridges $p_i p_{i+1}$ for $i\not\equiv0\pmod3$. These follow by applying the bounds in Section 1 with proper sides and the truncated diameter guarantee above. The four maximum-degree separator splits remain open here.

### A maximum-degree endpoint

Let $u=p_0$. Then $G-u$ is connected. The path component contributes at least four, so all other components would be singletons. Each such singleton would have distance fourteen from $p_{13}$ via $u$. Write $C=G-u$. The minimum-order argument gives $\operatorname{diam}(C)=12$, since a larger diameter would supply five. Also $f(C)=f(G)=\alpha(G)+4$.

Every maximum independent set of $C$ contains at least one of the following pairs of path positions:
$$
\{3,7\},\quad\{3,10\},\quad\{3,13\},\quad
\{6,10\},\quad\{6,13\},\quad\{9,13\}. \tag{3}
$$
Indeed, every five-set of path vertices at mutual distances at least three must meet the independent set, since otherwise adding all five gives a forest. In particular the set must meet each of $\{3,6,9,12\}$, $\{4,7,10,13\}$, $\{3,7,10,13\}$, $\{3,6,10,13\}$ and $\{3,6,9,13\}$, by adjoining position zero to each four-set. If it includes $3$, its intersection with the second four-set gives a listed pair because $4$ is excluded. If it includes $13$, its intersection with the first gives a listed pair because $12$ is excluded. If both $3$ and $13$ are absent, the last three four-sets require $6$ and $10$. Specifically, using $7$ would exclude $6$, force $10$ in the middle four-set and then exclude $9$, leaving the last four-set unhit.

**The opposite endpoint must be unsafe in $C$.** If $R(C-p_{13})\ge R(C)$, then $C-p_{13}$ also has $R=\alpha=\alpha(G)$. All its maximum independent sets contain $p_6,p_{10}$ by (3). Both are nonisolated and their distance is at least four, contradicting the two-forced-vertices switch lemma. Thus by Lemma B, $R(C-p_{13})=R(C)-1$. In particular $p_{13}$ cannot have maximum degree in $G$. It is nonadjacent to $p_0$, so if it had maximum degree in $G$ it would retain maximum degree in $C$. This shows that any 2-connected minimum-order counterexample in this diameter range has a unique maximum-degree vertex at an endpoint of every diametral path.

**Further switch restrictions.** Start maximum-degree deletions in $C$. Every intermediate graph has $R=\alpha=\alpha(G)$, so all of its maximum independent sets satisfy (3) as sets in $C$. Let $U=\{p_3,p_6,p_7,p_9,p_{10},p_{13}\}$. Stop just before the first deletion that would isolate a surviving vertex $l\in U$, with $v$ the vertex to be deleted. Such a step exists since the final independent graph still satisfies (3), whereas no vertex of $U$ is isolated at the start. Thus $l$ is a leaf at $v$, and every surviving member of $U$ is still nonisolated before the step.

For a target $h\in U$ at original path-distance at least four from $l$, switch $lv,hw$ to $lh,vw$ using any current neighbor $w$ of $h$, and delete $v$. Both new edges are absent by the distance requirement. As in [Codex's previous switch](codex_final.md), the resulting graph has $R=\alpha=\alpha(G)$. Every maximum independent set maps to one in $C$ containing $l$ and omitting $h$, by replacing $h$ with $l$ if needed. The image contains $l$ because $l$ is isolated in the unswitched graph after deletion of $v$. If any preimage uses $h$, the image has exactly one original neighbor of $h$, namely $w$. It has at most that neighbor by the switch and at least one by maximality in $C$. Thus it suffices to rule out this single-neighbor possibility. Then the image is unchanged, $l$ is forced, and any other vertex forced by (3) that survives nonisolated at distance at least four from the relocated leaf gives the two-forced-vertices contradiction.

- If $l=p_6$, target $h=p_{13}$. Every image contains $p_{10}$ by (3) and the exclusion of $p_7$ by $p_6$. Positions $0,7,11,13$ and a position outside the image from $3,4$ give five additions with all distances at least three except $11,13$. The latter need two common neighbors in the image, since otherwise these five additions still induce a forest together with the image. In particular $p_{13}$ has at least two neighbors in the image. Hence $l,p_{10}$ are forced after the switch. The latter survives nonisolated since it is at distance at least four from $l$ and three from the target. Its distance from the relocated leaf is at least four via $p_{13}$. If $p_{13}$ has already been deleted, target $p_{10}$ instead. The image then contradicts (3) directly.
- If $l=p_{10}$, target $h=p_3$. Omission of $p_3$ forces $p_6$ in the image, since $p_9$ is excluded by $p_{10}$. The five additions are $0,3,5,9$ and a position outside the image from $12,13$, with only $3,5$ closer than three. This gives the same contradiction using the forced pair $l,p_6$. If $p_3$ has already been deleted, target $p_6$ to contradict (3).
- If $l$ is $p_7$ or $p_9$, omission of $p_3$ forces $p_{13}$ in the image, and omission of $p_{13}$ forces $p_3$. These implications follow from (3) by excluding $p_6$ when $l=p_7$ and excluding $p_{10}$ when $l=p_9$. If either of $p_3,p_{13}$ is already absent, target the other to contradict (3). If $p_{12}$ survives, target $p_{13}$ using $w=p_{12}$. A preimage using $p_{13}$ would give an image containing $p_{12}$ and $p_3$. Positions $0,4,8,11,13$ could be added, with only $11,13$ closer than three. This requires two neighbors of $p_{13}$ in the image, contradicting the single-neighbor condition. In the resulting graph $l,p_3$ are forced. If $p_4$ survives, one can instead target $p_3$ using $w=p_4$. A preimage using $p_3$ would give an image containing $p_4,p_{13}$. For either leaf the five additions are $0,3,5,8,12$. Position $8$ is excluded by the leaf itself, while $5$ and $12$ are excluded by $p_4,p_{13}$. Only $3,5$ are closer than three, which again requires two neighbors of the target. The resulting forced pair is $l,p_{13}$. In each switch the other forced vertex is at distance at least four from $l$ before relocation and at least three from the target, so it remains nonisolated and is far enough from the relocated leaf.

Thus the first isolation from $U$ must be at $p_3$ or $p_{13}$, or at $p_7$ or $p_9$ after both $p_4$ and $p_{12}$ have been deleted. The key limitation is that the pair list (3) allows three different partners for $p_3$ and three for $p_{13}$. A single omission need not force a second vertex in either case. This leaves the endpoint configuration unresolved in general.

### Order bound at diameter thirteen

There is no counterexample of order at most twenty. Suppose $d=13$, $R=\alpha$ and $f=\alpha+4$. The full path gives $\alpha\ge10$ and its depth is nine, so $\alpha\le n-9$. This leaves $(n,\alpha)=(19,10),(20,10),(20,11)$ for $n\le20$.

Use $H=G[V(P)\cup I]$ with $I$ a maximum independent set and let $a=|I\cap V(P)|$. Each off-path vertex of $I$ has at most three neighbors on $P$. Let $z$ count those with at most one neighbor, let $s$ of these have exactly one, and let $p,t$ count those with exactly two and three. Put $g=\alpha-10=f-14$. Adding the $z$ vertices to the path gives a forest, so $z\le g$. Deleting one path vertex permits adding all $z$ vertices and all degree-two witnesses incident with the deleted vertex, because these vertices are independent and each then has at most one path neighbor. Thus at most $c=\min(p,g+1-z)$ degree-two witnesses can meet any path vertex. Their neighbors lie outside $I$, so $2p\le c(14-a)$.

Majorize the path degrees in $H$ by putting all increments from the degree-one witnesses on the first internal path position, the degree-two increments in the earliest internal positions with at most $c$ each, and the degree-three increments on the first three internal positions. The internal degrees start at two, and the endpoints have baseline one. Each increment list maximizes every prefix sum independently, which proves majorization even if the actual graph has increments at its endpoints. Retain the same off-path degrees. This dominating list is graphic. There are at most six off-path vertices, so at most twelve positions are needed for the degree-two increments. Pair the first $p$ indices in their sorted list with the last $p$ in order. No index occurs more than $p$ times, so each pair has two distinct indices. The other increments are realized by joining each degree-one or degree-three vertex to the indicated internal vertices. By majorization and Lemma B the depth of this dominating list is a lower bound on $\operatorname{dep}(G)$.

| $n$ | $\alpha$ | Feasible parameter tuples | Minimum depth of dominating list | Required depth $n-\alpha$ |
|---:|---:|---:|---:|---:|
| 19 | 10 | 14 | 11 | 9 |
| 20 | 10 | 20 | 11 | 10 |
| 20 | 11 | 46 | 11 | 9 |

To reproduce the table, enumerate $\alpha-(n-14)\le a\le7$, $0\le z\le\min(g,\alpha-a)$, $0\le s\le z$, and $0\le p\le\alpha-a-z$. Set $t=\alpha-a-z-p$ and skip cases with $2p>c(14-a)$. The sequence for each tuple consists of
$$
2+s[j=0]+\max(0,\min(c,2p-cj))+t[j<3],\qquad j=0,\ldots,11,
$$
together with two endpoint ones and the off-path entries $(3^t,2^p,1^s,0^{z-s})$. Run ordinary Havel–Hakimi and count the positive steps.

## 4. Direct bounds for regular and 2-connected bounded-degree graphs

Let $C=\sum_v1/(\deg(v)+1)$ for a graph of positive minimum degree. In a random vertex ordering, retain a vertex if it has at most one earlier neighbor. The retained graph is a forest, since the latest vertex of any cycle would have two earlier neighbors on the cycle. Taking expectations gives $f\ge\lceil2C\rceil$. Favaron–Mahéo–Saclé's formula for a graph whose degrees differ by at most one is $R=\lceil C\rceil$. For a regular graph of degree $r$, the closed neighborhoods of $p_0,p_3,\ldots,p_{3\lfloor d/3\rfloor}$ are disjoint and each has $r+1$ vertices. Hence $C=n/(r+1)\ge\lfloor d/3\rfloor+1$. Since $\lceil2C\rceil-\lceil C\rceil\ge\lfloor C\rfloor$, the conjecture follows for every connected regular graph. [Favaron–Mahéo–Saclé](https://doi.org/10.1002/jgt.3190150107)

**2-connected graphs of maximum degree at most four.** We can assume $d\ge13$ by the previous results. Every internal distance layer from a diametral endpoint has at least two vertices, since a singleton layer would separate the endpoints. In particular $n\ge2d$, and $C\ge n/5\ge2d/5$ in this class.

For a positive Havel–Hakimi step deleting $r$ and decrementing entries $a_1,\ldots,a_r$, the increase in $C$ is
$$
\sum_{i=1}^r \frac{1}{a_i(a_i+1)}-\frac{1}{r+1}.
$$
If the decremented entries all equal $r$, the increase is zero. Let $n_4,n_3$ count the original fours and threes. Minimum degree is at least two. First use all degree-four steps that decrement four other fours. After these steps, at most four fours remain. If no fours remain, the sequence already has degrees two and three, and $R=\lceil C\rceil$. If a final four remains to be removed along with decrements, that step decrements all other fours and uses threes next. If $n_4\ge5$ or $n_3\ge4$, there are enough threes to avoid decrementing twos. The increase is at most $4(1/12-1/20)=2/15$, and the resulting sequence again consists of twos and threes. Thus $R\le\lceil C+2/15\rceil$ in those cases. With $m=\lceil d/3\rceil$, one has $2d/5\ge m+2/15$ for $d\ge13$, by checking $13,14,15$ and increasing $d$ by three. Hence $\lceil 2C\rceil-\lceil C+2/15\rceil> C-1-2/15\ge m-1$, proving the bound by integrality.

In the remaining case $n_4\le4$ and $n_3\le3$, the four step, if needed, increases $C$ by at most $4(1/6-1/20)=7/15$ and leaves at most four ones. Next use all degree-three steps that decrement three other threes. A final step at degree three, if needed, can avoid decrementing ones. Indeed the list starts this phase with at least $n-1$ entries and retains at least $3(n-1)/4$ after the steps entirely within the threes. At most three of those entries are threes and at most four are ones. There are therefore at least three twos, since $n\ge26$. The final step increases $C$ by at most $3(1/6-1/12)=1/4$. The remaining list has degrees one and two, and its residue is the ceiling of its Caro–Wei sum. Hence $R\le\lceil C+43/60\rceil$. The original sum satisfies $C\ge n/3-47/60\ge 2d/3-47/60\ge m+43/60$, where the first inequality uses at most four fours and three threes. This again proves $f-R\ge m$.

**2-connected graphs with all degrees four or five.** For $d\ge2$, the first distance layer has at least four vertices, so the layer count improves to $n\ge 2d+2$. Thus $C\ge (d+1)/3>\lceil d/3\rceil-1/2$. The elementary inequality $\lceil2C\rceil-\lceil C\rceil\ge m$ holds whenever $C>m-1/2$ for integer $m$. Applying the formula $R=\lceil C\rceil$ proves the bound, with $d=1$ already covered.

Finally, the Caro–Wei sum controls $R$ from below in general, so the random-ordering bound alone cannot upper-bound $R$. Jelen's $2$-residue gives $f\ge R+b_1/2$, where $b_1$ counts the ones in the elimination sequence. This supplies the conjecture when $b_1\ge2\lceil d/3\rceil-1$, as in Round 3. The graph's induced four-cycles need not survive the degree-sequence reductions as separate cycles. Section 2 gives a way to use their locations in the original graph through induced-subgraph depth. Obtaining the required cover comparison in full generality, and closing the remaining diameter-thirteen switch configurations, are the two gaps in this round. [Amos–Davila–Pepper, Theorem 1](https://doi.org/10.1016/j.disc.2013.12.013)
