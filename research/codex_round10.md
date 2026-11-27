# Written on the Wall II Conjecture 61 — Round 10

The Diameter-3 Forced-Endpoint Theorem holds for **all subcubic graphs**, with unrestricted independence number. In the maximum-degree cut case, every edge of $K$ incident with $X$ must lie on a triangle. Comparing two switches with the same witness gives a further obstruction and rules out any omitted endpoint of degree at most three or with only two neighbors in $S$. In Case 2, the two-vertex exchange works at general independence number when precisely the far layer is shared. The unrestricted theorem, including the remaining $\alpha=4$ cases, is open.

A partition into intervals of four layers gives $\alpha-R\ge t$ for a wider class of tight diameter-$4t$ graphs. For forest gap five, a minimum-order counterexample to the long endpoint assertion has diameter 15, 16, or 17. In the specific diameter-sixteen endpoint branch, a bound on the independence numbers of the first few open strips excludes a further class.

Write $R$ for Havel–Hakimi residue, $f$ for maximum induced forest order, and $\alpha$ for independence number. A vertex is *forced* if every maximum independent set contains it. I use $R\le\alpha$, residue monotonicity under degree-list majorization and maximum-degree deletion, and the vertex-partition inequality $R(G)\le\sum_i R(G[V_i])$. The path bound is $f\ge\alpha+\lceil d/4\rceil$, the general residue bound is $f-R\ge\lfloor d/4\rfloor+1$ for connected graphs with an edge, and the conjectured bound is known through diameter fifteen. Round 5 proves that an equality graph $R=\alpha$ cannot have two forced nonisolated vertices at distance at least four, including infinite distance. [Round 5](codex_round5.md) · [Round 6](codex_round6.md) · [Round 7](codex_round7.md) · [Round 9](codex_round9.md)

## 1. Diameter three

Let $H$ be a minimum-order counterexample. Write $R(H)=\alpha(H)=a$, $f(H)=a+1$, and take a maximum independent set $I$ omitting an endpoint $x$ of eccentricity three. Let $L_i$ be the distance layers from $x$. For every maximum independent set $J$, an adjacent pair outside $J$ has a common neighbor in $J$, and a nonadjacent pair outside $J$ has at least two common neighbors in $J$. Otherwise the pair extends $J$ to an induced forest of order $a+2$. Hence $L_3\subseteq I$, and every $y\in N_H(L_3)$ sees at least two members of $I\cap N_H(x)$. The three cases use the minimum-order reductions of Round 9. [Round 9, Sections 1–2](codex_round9.md)

### Case 3. The maximum-degree cut vertex $u$ supports the sole leaf $q$

Here $L_3=\{q\}$, $K=H-\{u,q\}$ is connected, $R(K)=\alpha(K)=b=a-1$, and $f(K)=b+1$. Put $S=N_H(u)\setminus\{q\}$ and $X=V(K)\setminus S$. A maximum independent set $J$ of $K$ lifts to $J\cup\{q\}$ in $H$. For $w\in X\setminus J$, the nonadjacent pair $u,w$ gives
$$
 |J\cap N_K(w)\cap S|\ge2. \tag{1}
$$

For $w\in X$ and $v\in N_K(w)$, switch $uq,vw$ to $vq,uw$ and delete $u$. Call the result $T_v$, which is $K-vw$ with $q$ attached at $v$. The switch preserves all degrees before deleting the maximum-degree vertex $u$, so $R(T_v)\ge a$. An independent set of $T_v$ maps to one of $K-v$ plus the isolate $q$ by exchanging $v$ for $q$ when it contains $v$. Therefore $R(T_v)=\alpha(T_v)=a$.

Every maximum set of $T_v$ contains $q$. A set of order $a$ avoiding $q$ would contain $v$. Its image under the exchange has order $a$ in $H$, omits $u,v$, and has at most $w$ as a neighbor of $v$. Since $w$ misses $u$, this violates the pair condition for $u,v$. The maximum sets of $T_v$ are consequently exactly the sets $J\cup\{q\}$ with $J$ maximum in $K$ and $v\notin J$. A forced $v$ in $K$ already gives a contradiction.

**A triangle-free edge at $X$ is impossible.** If $vw$ lies on no triangle, a maximum set of $K$ cannot avoid both $v$ and $w$, by the adjacent-pair condition for its lift to $H$. Thus $w$ is forced in $T_v$. It remains nonisolated because $w\in X$ and $q$ was the sole leaf of $H$. The edge $vw$ is gone, and $v,w$ have no common neighbor. The forced vertices $q,w$ now have distance at least four, contradicting $R(T_v)=\alpha(T_v)$. This strengthens the bridge obstruction, including when $w$ was nonforced in $K$.

**Two switches with the same witness.** Suppose $c,d\in N_K(w)$ are nonadjacent and every maximum set of $K$ avoiding $w$ contains both $c,d$. Then $w,q$ are forced in $T_c$ and $T_d$. These two graphs have identical degrees at each labeled vertex, and all differing edges have both ends in $\{c,d,w,q\}$. Perform the same actual maximum-degree deletions outside this set in both graphs until a vertex of the set attains maximum degree. There is still an edge because $wd$ survives in $T_c$ and $wc$ in $T_d$. Each deletion preserves residue and independence at $a$, so $w,q$ remain forced and cannot be chosen at a positive step. If $c$ has maximum degree, work in $T_c$. Switch the leaf $q$ from $c$ to the forced $w$ using witness $d$. The edge $wd$ is present and $cd$ is absent, so the Round 5 leaf-switch inequality gives residue at most $a-1$. If $d$ has maximum degree, work in $T_d$ with witness $c$. Both give a contradiction.

These obstructions apply for every $b$.

- If $|N_K(x)\cap S|=2$, the two neighbors are nonadjacent because both occur in $I$. Equation (1) supplies the two-switch obstruction.
- This handles $\deg_K(x)=2$. If $\deg_K(x)=3$, choose nonadjacent $c,d\in I\cap N_K(x)\cap S$, and call the third neighbor $e$. If $e$ misses $c$ or $d$, the corresponding edge from $x$ lies on no triangle. If $e$ sees both, then $\{c,d\}$ is the only independent pair in $N_K(x)$. Equation (1) and the two-switch obstruction apply.
- The intersection of $J\cap N_K(x)$ over all maximum sets $J$ of $K$ avoiding $x$ must be a clique. At least two such $J$ have different intersections with $N_K(x)\cap S$, since any common intersection there of size two would supply the obstruction. At $b=3$ the remaining case allows different pairs of $S$-neighbors across maximum triples. In that case $x$ has eccentricity at most two in $K$ itself, by the Round 9 theorem applied to $K$ if its diameter is three. The remaining case is unresolved.

**Subcubic theorem.** Choose a minimum-order subcubic counterexample if one exists. Take $q\in L_3$ and $y\in N_H(q)$. The pair condition gives $y$ two neighbors of $x$ in $I$, in addition to $q$. Thus $y$ has maximum degree three and lies outside $I\cup\{x\}$. The Round 9 maximum-degree deletion reduction puts $y$ in Case 3. The smaller induced graphs in that reduction stay subcubic. Now $\deg_K(x)\le3$, a contradiction. The short-arm equivalence excludes $(4,12)$ and $(13,3)$ whenever the relevant diameter-three graph is subcubic, with no bound on its independence number. [Round 8, short-arm equivalence](codex_round8.md) · [Round 9, split implications](codex_round9.md)

### Case 1. The omitted endpoint $x$ has maximum degree

Round 9's switch $xw,yq\longmapsto xq,yw$, followed by deleting $x$, gives $R(T)=\alpha(T)=a$ and $f(T)\le a+2$. The bridge alternative has an exact description in the minimum-order setting. The graph $K=H-x$ is connected of diameter at most three. Suppose $yq$ is a bridge in $K$, and let $Q$ be its side containing $q$. A common neighbor $c\in I$ of $x,y$ is on the $y$-side and at distance two from $q$ in $K$. Every vertex of $Q\setminus\{q\}$ is a neighbor of $q$, since any other vertex of $Q$ has distance at least four from $c$. None of $Q$ sees $x$, by $d_H(x,q)=3$. So $yq$ is a bridge in $H$ as well, and a vertex of $Q\setminus\{q\}$ would have distance at least four from $x$ in $H$. Hence $Q=\{q\}$. Conversely a leaf $q$ makes $yq$ a bridge in $K$.

For a leaf $q$, moving it from $y$ to $x$ gives Case 3 with omitted endpoint $y$, as in Round 9. The new obstructions apply, for example whenever $\deg_H(y)\le4$, since $y$ has degree $\deg_H(y)-1$ in $H-\{x,q\}$.

The non-leaf switch can genuinely raise the forest gap to two. Use bitmask adjacency, where vertex $i$ is represented by bit $2^i$, and the graph $[156,96,225,161,65,14,150,77]$. With $(x,q,y,w)=(0,1,5,7)$, $x$ is maximum-degree, $q$ is at distance three, and $I=\{1,2,3,4\}$ is maximum and omits $x$. The graph has $(d,\alpha,R,f)=(3,4,2,5)$, its actual deletion at $x$ has residue three, and the switched deletion graph has $(d,\alpha,R,f)=(3,4,3,6)$. This is a counterexample to the forest gap staying one under the switch using just the geometry and the original forest gap. The exact-equality non-leaf case remains open.

### Case 2. The maximum-degree vertex $u$ belongs to $I$

If $u\in L_3$, exchanging the endpoints gives Case 1. Otherwise deletion is isometric and $x$ and every vertex of $L_3$ are forced in $H-u$ by minimality. Every maximum set $J$ of $H-u$ exchanges at least two vertices with $I$, and at least three when $u\in L_2$.

Suppose $|I\setminus J|=2$ and $I\cap J=Q=L_3$. Write $I=Q\cup\{u,v\}$, $J=Q\cup\{x,w\}$, and $F=V(H)\setminus I$. The pair condition gives all four edges between $\{u,v\}$ and $\{x,w\}$. Every $y\in N_H(Q)$ sees $u,v$ by applying the pair condition to $x,y$ relative to $I$. Relative to $J$, the adjacent pair $u,y$ must share $w$, since $u$ misses $Q$ and $y$ misses $x$.

In fact $v$ sees every vertex of $F$. If $z\in F\setminus\{x\}$ misses $Q$ and $v$, then $Q\cup\{v,z\}$ is a maximum set of $H-u$ omitting the forced $x$. Also $w$ sees every vertex of $F\setminus\{x,w\}$, by the same argument with $Q\cup\{w,z\}$ for $z$ outside $N_H(Q)$. Switch $ux,vw$ to $uv,xw$ and delete $u$, obtaining $T$. An independent set using $v,w$ uses no other vertex of $F$, so it has order at most $a$. Every independent set avoiding the pair was independent in $H-u$. The set $Q\cup\{v,w\}$ is maximum and omits $x$, and $R(H)\le R(T)\le\alpha(T)=a$.

Any forest of $T$ on $a+2$ vertices must contain $v,w$, since $vw$ is the only surviving edge removed. With at most $|Q|=a-2$ other vertices in $Q$, it contains at least two more vertices $r,s\in F$. Both see $v,w$, giving a four-cycle. Thus $f(T)=a+1$. Every $q\in Q$ remains at distance three from $x$, using $x,v,y,q$ for any $y\in N_H(q)$. The new edge $xw$ cannot give a common neighbor of $x,q$. The graph is connected because $v,w$ link the outside vertices and every vertex of $Q$ has a neighbor. The residue bound gives diameter three, so $T$ is a smaller counterexample.

This handles Case 2 if $|I\setminus L_3|=2$. With extra shared vertices outside $L_3$, the argument for the universal adjacencies of $v,w$ leaves out vertices that see just the extra shared vertices.

**An obstruction for a three-vertex exchange in $L_2$.** If $|I\setminus J|=3$ and $u\in L_2$, write the exchanged triples as $\{u,c,d\}$ and $\{x,w,z\}$. The pairs $x,w$ and $x,z$ relative to $I$ force all six edges from $\{c,d\}$ to $\{x,w,z\}$, since the shared set has no neighbors in the exchanged triples and $ux$ is absent. The nonadjacent pair $u,c$ relative to $J$ then forces both $uw,uz$. The exchange graph after deleting $u$ is $K_{2,3}$. A single switch at $u$ involving only exchange vertices removes at most one surviving edge. Any three-vertex set mixing the two sides contains at least two original cross edges, and the sole triple on one side contains $x$. Such a switch cannot yield a maximum set contained in $I\cup J$ that omits $x$. The fixed example $[432,440,184,262,391,391,128,119,59]$ has $(d,\alpha,R,f)=(3,4,3,5)$ and exactly this exchange with $u=0,x=3$. Its vertex $u$ is below maximum degree. The obstruction leaves open switches that use other vertices or change more than one surviving edge.

## 2. A four-layer partition with general middle bags

Consider four successive nonempty bags $A,B,F,D$ with complete joins between consecutive bags only. Let $A$ be independent of order $a\ge1$, $B,D$ cliques of orders $b,d\ge1$, and $F$ arbitrary of order $m$ and $\alpha(F)=c\ge2$. If $R(F)<c$ or $F$ has a forced vertex, then
$$
 R(A\cup B\cup F\cup D)\le a+c-1. \tag{2}
$$

If $R(F)<c$, take the partition $A\cup B,\ F\cup D$. Universal vertices lay off first, so its cost is $a+R(F)$. For forced-vertex $F$, use induction on the total order. The four types of degrees are
$$
 b,\qquad b-1+a+m,\qquad b+d+\deg_F(z)\ (z\in F),\qquad d-1+m .
$$
Delete a maximum-degree vertex of $B$ or $D$ if its bag has size at least two. If a maximum lies in $F$, delete it. A drop of $\alpha(F)$ supplies the required saving via the two-part partition. If $\alpha(F)$ stays the same, all previously forced vertices of $F$ survive and stay forced, so induction applies. The first bag cannot have maximum degree, and a singleton fourth bag has smaller degree than the second. The remaining case has $b=1$ with its vertex maximum and $d\le a+1$. When $d=a+1$ the fourth bag ties and has size at least two, so use its deletion.

For $b=1,d\le a$, compare the first Havel–Hakimi step with removing the second bag and decrementing all $m$ middle vertices, all $d$ fourth-bag vertices and $a-d$ first-bag vertices. The genuine first-step list is majorized by this comparison list. Realize the comparison list by choosing a forced vertex $z\in F$, joining the $d$-clique to all of $F$ except $z$, attaching $d$ leaves at $z$, and adding $a-d$ isolates. Each middle degree is $d+\deg_F(v)$, and the fourth-bag degrees are $d+m-2$. Excluding the isolates, an independent set using $z$ has size at most $c$ (at most two if it uses the clique). One omitting $z$ has size at most $d+\max(1,\alpha(F-z))=d+c-1$. Applying $R\le\alpha$ to this realization proves (2).

**Chain theorem.** Take $4t+1$ bags with complete joins only between consecutive bags. The bags at positions $4i$ are nonempty independent anchors, and odd bags are nonempty cliques. Each middle bag $F_i$ at position $4i+2$ has $\alpha(F_i)=c_i\ge2$, $f(F_i)\le c_i+1$, and either positive residue deficit or a forced vertex. The chain has diameter $4t$ and satisfies
$$
 f(G)=\alpha(G)+t,\qquad \alpha(G)-R(G)\ge t.
$$
With a singleton first anchor these are its BFS bags. For larger first anchors the certificate uses the same disjoint four-bag blocks and final anchor.

For the forest upper bound on a block, choosing neither odd bag gives at most $a+f(F)\le a+c+1$ vertices. With exactly one vertex from the union of the odd bags, the middle selection must be independent and the bound is again $a+c+1$. One vertex from each odd bag permits at most one middle vertex by the four-cycle test, so the bound is $a+3$. Choosing two from the second bag excludes both adjacent bags and leaves at most four vertices in total. Choosing two from the fourth with at most one from the second excludes the middle and leaves at most $a+3$. These cases exhaust the odd-clique choices. The even bags give an independent set by taking maximum sets in each one. The path bound forces its size to be $\alpha(G)$ and makes the forest upper bound exact. The extreme bags have distance $4t$; within a bag distances are at most two. The residue saving follows by (2) on each block.

The allowed middle graphs include an edge and arbitrarily many isolates, or a triangle and a nonempty set of isolates. The graph $[2,25,24,6,6]$, with $(\alpha,R,f)=(3,2,4)$, gives a connected middle bag with positive deficit.

A chain from this theorem with singleton outer anchors and a singleton last odd bag can also serve as a module in any order with the three Round 9 modules. Its right anchor is a leaf within the module. Every vertex lies on a path advancing one bag at a time between its extremes. Assign each module its left anchor and omit its right anchor, appending the last anchor as a singleton part. Right-leaf deletion decreases each module's forest number by one, so the earlier tightness proof applies. The new module's four-bag parts survive truncation, and each earlier module has its truncated certificate from Round 9. The savings add to at least the total number of strips. The interval bound for arbitrary tight BFS layer structures remains open. [Round 9, Section 3](codex_round9.md)

## 3. Forest gap five and the diameter-sixteen endpoint branch

### Minimum-order reduction for the long endpoint assertion

For $2\le q\le5$, consider connected graphs with $R=\alpha$, $f=\alpha+q$, and a pair at distance at least $3q$ with an omitted endpoint. In a minimum-order counterexample, every component after any actual maximum-degree deletion has diameter less than $3q$.

For a maximum-degree vertex $z$, all inequalities in
$$
 R(H)\le R(H-z)\le\sum_C R(C)\le\sum_C\alpha(C)\le\alpha(H)
$$
are equalities. Forest orders add over components, so $\sum_C(f(C)-R(C))\le q$. If a component has diameter at least $3q$, its gap is at least $q$. Use the known bound through diameter fifteen when applicable and $f-R\ge\lfloor d/4\rfloor+1\ge5$ otherwise. The component has exact gap $q$. By minimality both ends of any pair at distance at least $3q$ are forced in it. They are nonisolated and at distance at least four, contradicting residue equality.

For $q=5$, the general bound first restricts a candidate to diameters 15 through 19. If $d\ge16$, every maximum-degree vertex of a minimum counterexample separates the ends of a fixed diametral path. Deleting a path endpoint leaves a subpath whose endpoints are still at distance at least $d-1\ge15$; a deletion keeping the original endpoints connected leaves distance at least $d$. For a separator with arm lengths $a,b$, the surviving arm diameters are at least $a-1,b-1$ and are at most fourteen by the deletion result. Their gaps sum to at least
$$
 \left\lceil\frac{a-1}{3}\right\rceil+\left\lceil\frac{b-1}{3}\right\rceil.
$$
With $a+b=d$, this sum is at least six for $d=18,19$. At $d=17$ it fits only for $a,b\equiv1\pmod3$; at $d=16$ only residues $0,1$ in some order fit. The sum is exactly five in the surviving splits, and additional components are singletons. At $d=15$, a maximum-degree endpoint deletion remains possible if every resulting component has diameter at most fourteen. Every separator split at $d=15$ has lower-bound sum five. This descent uses minimality across all diameters, since a deletion can increase diameter.

### Anchor constraints in the specific endpoint branch

Let $G$ be tight of diameter sixteen with $f(G)=A+4$, $\alpha(G)=A$, $R(G)=A-1$, and maximum-degree endpoint $u=p_0$. In $H=G-u$, Round 9 gives $R(H)=\alpha(H)=A-1$, $f(H)=\alpha(H)+5$, and $d(H)\in\{15,16\}$. Every $z\in N_G(u)$ has distance fifteen from $p_{16}$ in $H$. Fix an original maximum set $I$ of $G$. The set $I\setminus\{u\}$ is maximum in $H$ and avoids all of $N_G(u)$.

For any maximum set $J$ of $H$, if $J$ avoids $N_G(u)$ then $J\cup\{u\}$ is maximum in $G$ and contains every anchor. In addition
$$
 L_{4i}\subseteq J\quad\Longrightarrow\quad
 L_{4j}\subseteq J\ \text{for all }j>i,\qquad 1\le i\le3. \tag{3}
$$
Cut at the full anchor layer $L_{4i}$. With this entire boundary in both sets, the suffix of $J$ is compatible with the prefix of $I$, and vice versa. Optimality in $G$ and $H$ gives equality of their suffix sizes. Splicing the suffix of $J$ to the prefix of $I$ gives a maximum independent set of $G$, which contains every later anchor vertex.

Therefore no layer $L_4,L_8,L_{12}$ can consist entirely of forced vertices of $H$. Equation (3) would provide forced nonisolated vertices in two layers at distance at least four. Some maximum $J$ omits a vertex of $L_{12}$, hence misses a vertex in each earlier internal anchor layer and meets $N_G(u)$. If $L_{16}$ contains a nonforced vertex, the same conclusion extends through $L_{16}$. For each such $J$, the component through $u$ in the induced graph on $I\triangle J$ reaches every omitted anchor. Indeed, switching a single component gives an independent set in $G$. Each component has at least as many vertices of $I$ as of $J$, and the component containing $u$ has strictly more by forcedness of $u$. The total difference is one. All other components balance, so none can contain an omitted forced anchor of $G$.

**A prefix criterion using open strips.** Write $U_i=L_{4i+1}\cup L_{4i+2}\cup L_{4i+3}$, $a_i=|I\cap U_i|$, and $p_i=\alpha(G[U_i])-a_i$. For any $1\le r\le3$, the condition
$$
 \sum_{i=0}^{r-1}p_i\le r-1 \tag{4}
$$
excludes the endpoint branch for arbitrary anchor-layer sizes. In particular the first open strip must exceed its independence budget in a counterexample.

Suppose a maximum $J$ of $H$ omits some vertex of $L_{4r}$. Put $m_i=|L_{4i}\setminus J|$, positive for $1\le i\le r$ by (3). Splice the suffix of $J$ strictly after $L_{4r}$ to the prefix of $I$ through $L_{4r}$, deleting just the $m_r$ vertices of the boundary absent from $J$. This gives an independent set of $G$ missing a forced vertex. Thus the suffix of $J$ exceeds that of $I$ by at most $m_r-1$. The prefix of $J$ loses $1+\sum_{i=1}^r m_i$ anchors including $u$. Since $|J|=A-1$, we obtain
$$
 \sum_{i=0}^{r-1}\bigl(|J\cap U_i|-a_i\bigr)\ge 1+\sum_{i=1}^{r-1}m_i\ge r .
$$
Under (4) this is impossible. The full internal anchor is then forced, which contradicts residue equality by (3). With singleton anchors through $L_{4r}$, each of the first $r$ open penalties is at most one, because taking two above the open quota and replacing that strip and both of its singleton anchors would give a maximum independent set of $G$ omitting forced vertices. In that situation any one strip in the prefix meeting its quota suffices.

The same prefix argument works in any tight diameter-$4t$ graph with $t\ge2$: if (4) holds for some $1\le r<t$, then $R(G-u)<\alpha(G-u)$ for the diametral endpoint $u$ used to form the layers. Forcedness gives $\alpha(G-u)=A-1$, and the tight endpoint deletion is isometric by Round 7, so the two forced anchor layers still supply nonisolated vertices. When $u$ has maximum degree, monotonicity gives $\alpha(G)-R(G)\ge2$.

The unrestricted branch still allows an exchange component reaching $L_{12}$ or $L_{16}$ with enough open-strip gains. The six-vertex path packing condition alone allows masks that use the near marked vertex and omit the far one. It therefore does not enforce the omissions needed for a direct repeat of the previous leaf-switch proof.

## 4. Reproducible checks

Run from the workspace root with Python 3.10 and NetworkX. The script uses the workspace's exact bitmask routines for $\alpha,f,R$, and distances. [Round 10 checks](round10_checks.py) · [Round 8 checks](round8_checks.py) · [Round 9 checks](round9_checks.py)

```powershell
py -3.10 round10_checks.py --short 60000 --long 12000
```

- The short search uses the NetworkX graph atlas, exhaustively attaches a candidate support and leaf to connected atlas candidates with $(\alpha,R,f)=(3,3,4)$, and tests single-vertex maximum-degree extensions of connected atlas graphs with $(\alpha,R,f)=(4,4,5)$. The seeded part plants a distance-three core and puts a fourth independent vertex in a variable layer. The 60,000 planted trials plus the atlas and extension checks produced 9,944 distinct inputs passed to the exact tests, and 7,884 pointed choices with $\alpha=4,f=5$ and an omitted distance-three endpoint. None had $R=4$.
- The short checker verifies the pair condition for each maximum set, the isometric deletion in Case 2, and 646 legal Case 1 switches. In 37 pointed Case 1 choices the first actual deletion had residue four. It verifies forcedness and the switch residue bounds in 576 pointed Case 3 choices with exact $K$. The synchronized root criterion applies in 485 of these. In the other 91, the switch at $x$ also gave residue below four. Forced endpoints in Case 2 appeared only at deletion residue three in this search. A separate fixed example, $[1008,1008,832,960,3,963,175,107,559,303]$, exercises the two-vertex switch in both orientations of $u,v$. With $(x,u,v,w)=(4,0,1,5)$, the original and switched deletion graphs both have $(d,\alpha,R,f)=(3,4,2,5)$. The size-three obstruction and the Case 1 forest-gap increase are also fixed tests.
- For four-bag blocks, the checker enumerates atlas middle graphs with $c\ge2$ and $f(F)\le c+1$, and ranges the three other widths independently from one to four. The saving holds on 23,808 instances of (2), and also on all 1,024 tested cases where the middle graph has neither of the two sufficient properties. The chain fixtures include disconnected middle graphs and a connected middle graph with residue deficit. A new module and a Round 9 triangle-closure module pass the tightness and interval checks in both concatenation orders.
- In the long join test each position independently samples an atlas graph of order at most four, including graphs neither clique nor edgeless. The maximum independent set uses the bag independence numbers as weights on the path. To check omission from a bag, replace its weight by the largest independence number after removing one of its vertices. The forest dynamic program allows up to $f(F)$ vertices if both neighbors of a bag are empty, and otherwise an independent selection. A bag with at least two selected vertices permits at most one selected vertex across both neighboring bags. These conditions avoid triangles and four-cycles. They suffice because each consecutive positive run of length at least two has singleton interior bags and extra vertices only as leaves at the ends. Mixed-bag exact fixtures cross-check the dynamic programs at every tested diameter. The 12,000 trials per diameter yielded 1,275, 1,041, 707, 539 and 263 graphs with exact gap and an omitted vertex at the requisite distance, in diameter order $6,9,12,15,16$. None had $R=\alpha$.
- The packing-mask check enumerates independent path masks hitting every six-position set spaced at least three apart. It finds 1,354 masks on a length-fifteen path omitting position 0, 1,288 on a length-sixteen path omitting 0, and 760 on a length-sixteen path omitting 0 and 1. In all three enumerations no position is common to every mask. With only position 0 omitted, some masks use 1 and omit 16. These counts test the necessary packing condition.
- The endpoint geometry occurs for both deletion diameters. Appending three ordinary strips to a new 12-vertex seed, given in the script, gives $(d,\alpha,R,f)=(16,14,7,18)$ before and $(15,13,7,18)$ after deletion. The Round 9 seed gives $(16,15,8,19)$ before and $(16,14,8,19)$ after. Both endpoints are maximum-degree in their original graphs. All their neighbors are at distance fifteen from the far endpoint after deletion and a maximum independent set after deletion avoids all of them. Both deletion graphs have deficit six. The penalties are $(1,0,0,0)$, and exact vertex deletions verify forcedness of the anchors at 8 and 12 as predicted by (4).
