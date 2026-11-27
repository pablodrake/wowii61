# Written on the Wall II Conjecture 61 — Round 9

The Diameter-3 Forced-Endpoint Theorem holds for independence number at most three, with no order bound. The general theorem remains open. A smallest counterexample has at most one leaf. If that leaf exists, it is the only vertex at distance three from the omitted endpoint. The maximum-degree cut case is excluded when its surviving component has independence number two, a unique maximum independent set, or is complete multipartite. The other maximum-degree cases now have additional restrictions.

A partition into intervals of at most five BFS layers handles the triangle-closure family and both large-boundary examples. It gives a linear deficit bound even when the three constructions are concatenated in any order. At diameter sixteen and deficit one, the $(1,15)$ branch is excluded for maximum degree at most three and in a further class with complete adjacency from $p_3$ to $L_2$. The maximum-degree endpoint branch requires degree at least four. Neither $(4,12)$ nor $(13,3)$ is closed in general.

Write $R$ for the Havel–Hakimi residue, $f$ for the largest order of an induced forest, and $\delta=\alpha-R$. A vertex is *forced* when every maximum independent set contains it. I use $R\le\alpha$, monotonicity under maximum-degree deletion, monotonicity under degree-list majorization, and $R(G)\le\sum_i R(G[V_i])$ for an induced vertex partition. I also use the known diameter bounds and the short-arm equivalence from Round 8. [Favaron–Mahéo–Saclé](https://doi.org/10.1002/jgt.3190150107) · [Round 5](codex_round5.md) · [Round 6](codex_round6.md) · [Round 7](codex_round7.md) · [Round 8](codex_round8.md)

## 1. The pair condition and minimum-order reduction

Suppose $H$ is a minimum-order counterexample. Write $a=\alpha(H)=R(H)$, $f(H)=a+1$, and fix a maximum independent set $I$ omitting an endpoint $x$ of eccentricity three. Use BFS layers $L_0,\ldots,L_3$ from $x$.

For **every** maximum independent set $J$ of $H$, and every distinct pair $v,w\notin J$, the set $J\cup\{v,w\}$ must contain a cycle. When $vw$ is an edge this requires a common neighbor of $v,w$ in $J$. When $vw$ is absent it requires at least two common neighbors in $J$. In particular any pair at distance three meets every maximum independent set, so $L_3\subset I$. For $q\in L_3$, each $y\in N(q)$ is outside $I$, lies in $L_2$, and has at least two common neighbors with $x$ in $I\cap L_1$. Thus $\deg(x)\ge2$. In fact the same degree bound holds for any diameter-three endpoint omitted by a maximum independent set, irrespective of residue.

For any maximum-degree $u$, $R(H-u)=\alpha(H-u)=a$ and $f(H-u)\le a+1$. Each component with an edge contributes at least one to $f-\alpha$, so there is at most one. If $u\ne x$, $x$ is in that component $K$, since $\deg_H(x)\ge2$. If $u=x$, take $q\in L_3$ and any $y\in N(q)$. The edge $yq$ survives. In either case $R(K)=\alpha(K)$, $f(K)=\alpha(K)+1$, and $\operatorname{diam}(K)\le3$ by $f(K)-R(K)\ge\lfloor\operatorname{diam}(K)/4\rfloor+1$.

If $u\notin I\cup\{x\}$, any surviving $q\in L_3$ in $K$ would give a smaller counterexample with $I\cap V(K)$ omitting $x$. Hence every $q\in L_3$ is isolated in $H-u$. Each is a leaf at $u\in L_2$. This verifies the three-case reduction.

**Leaf deletion.** A leaf $z$ always extends a forest of $H-z$, so $f(H-z)=a$. The graph $H-z$ has an edge, which gives $\alpha(H-z)\le a-1$, and vertex deletion gives the reverse inequality. Partitioning off $z$ now gives $R(H-z)\ge a-1$, so $H-z$ also has residue equal to independence and forest gap one. If some $q\in L_3$ other than $z$ survives, distances between surviving vertices are unchanged, and $I\setminus\{z\}$ still omits $x$. This contradicts minimality. Consequently $H$ has no leaves, or it has exactly one leaf $q$ and $L_3=\{q\}$. This also rules out any other isolated vertex in $H-u$ for $u\ne x$ in Case 3.

## 2. Maximum-degree cases

### Case 1 — the omitted endpoint $x$ has maximum degree

The graph $K=H-x$ is connected. It has a nontrivial component, and an isolated vertex would have been a leaf at $x$, which would be at distance four from $q$. If $K$ is complete multipartite, all neighbors of $x$ belong to the part of $K$ containing $q$. Otherwise some neighbor of $x$ would be adjacent to $q$ in $K$. If that part has size $b$, then $d_H(x)\le b-1$, whereas a vertex in a different part has degree at least $b$. Thus this case requires a surviving graph that is neither a star nor a four-cycle nor any other complete multipartite graph.

There is an additional degree-preserving reduction. For $q\in L_3$, $y\in N(q)$, there is a vertex $w\in N(x)\setminus N(y)$, since $x,y$ are nonadjacent, $q\in N(y)\setminus N(x)$ and $d(x)\ge d(y)$. Switch $xw,yq$ to $xq,yw$, then delete $x$, obtaining $T$. Every such choice satisfies

$$
R(T)=\alpha(T)=a,\qquad f(T)\le a+2.
$$

Indeed $I$ is still independent. Any independent set $S$ of order $a+1$ in $T$ would have to contain $y,q$. In $H$, $S$ induces the single edge $yq$. Adding $x$ cannot create a cycle since $xq$ is absent. The resulting induced forest has order $a+2$, a contradiction. The maximum-degree deletion bound gives $R(T)\ge R(H)=a$, and restoring one edge in a forest costs at most one vertex, giving the forest bound. When $yq$ is a bridge in $H-x$, restoring it cannot make a cycle, so $f(T)\le a+1$. For an edge on a cycle, the available bound still permits forest gap two.

If $q$ is a leaf at $y$, this case reduces to Case 3 at the same order. Move the leaf from $y$ to $x$, leaving its degree one. Because $d_H(x)\ge d_H(y)$, the new degree list majorizes the original. On the common base $H-q$, $\alpha=a-1$ and $f=a$ by leaf deletion. The new graph has $\alpha=a$ as $I\setminus\{q\}$ omits both $x,y$, and $f=a+1$. By minimality $x$ has eccentricity two in $H-q$. Since $x,y$ are at distance two, the relocated leaf is at distance three from $y$ and the new graph has diameter three. Its omitted endpoint is $y$, opposite the leaf $q$ now at the maximum-degree vertex $x$.

Equality on the first actual deletion is insufficient even in this case. The seven-vertex example in the check script has $x=3$, $q=6$, $I=\{2,4,5,6\}$, and $(d,\alpha,R,f)=(3,4,3,5)$. Its maximum-degree deletion at $x$ yields $(3,4,4,5)$.

### Case 2 — the maximum-degree vertex $u$ is in $I$

**Deletion is isometric.** The two neighbors on a shortest path using $u$ internally are outside $I$. They are either adjacent or have two distinct common $I$-neighbors, at least one of which survives. Bypass $u$ by a walk of length at most two. Thus every pair of surviving vertices has its original distance in $H-u$.

If $u\in L_3$, equality under maximum-degree deletion gives a maximum independent set of $H$ omitting $u$. Interchange the role of the endpoints and use this set. The omitted diameter-three endpoint $u$ is itself maximum-degree, which is Case 1. This reduction applies whether or not $L_3$ contains a second vertex.

If $u\in L_1\cup L_2$, every $q\in L_3$ survives along with $x$ at distance three in the connected graph $H-u$. By minimality **both $x$ and every $q\in L_3$ are forced in $H-u$**. These vertices remain forced under all subsequent actual maximum-degree deletions, because independence and residue stay at $a$. In particular neither can be deleted. At their first isolation the vertex about to be isolated is a leaf at the current maximum-degree vertex $h$. Every surviving neighbor of the other forced vertex must be adjacent to $h$. Otherwise the Round 5 leaf switch with that neighbor as witness drops the residue below $a$. Distance at least three guarantees that the two forced vertices are not isolated together. The distance-three obstruction to a legal switch remains. For example, in the triangle with one pendant leaf at each of two distinct triangle vertices, the leaf endpoints are forced at distance three, $R=\alpha=3$, and each leaf support is adjacent to the other support.

An exchange restriction further distinguishes the two layers. For a maximum independent set $J$ of $H-u$, put $k=|I\setminus J|=|J\setminus I|$. We have $x\in J\setminus I$ and $u\in I\setminus J$. If $k=1$, then $N_I(x)=\{u\}$, contradicting the common pair with a neighbor of $q$. If $k=2$, applying the pair condition to the two vertices of $J\setminus I$ shows that both are adjacent to both vertices of $I\setminus J$. In particular $xu$ is an edge. Hence $k\ge2$ in $L_1$ and $k\ge3$ in $L_2$. Complete multipartite deletion graphs cannot occur in either layer, by isometry and the surviving distance-three pair.

### Case 3 — the maximum-degree cut vertex $u$ supports the sole leaf $q$

Now $K=H-\{u,q\}$ is connected and nontrivial. Put $b=a-1$, $S=N_H(u)\cap V(K)$ and $X=V(K)\setminus S$. The graph $K$ has $\alpha=R=b$ and $f=b+1$. Also $x\in X$ and there are at least two vertices of $I\cap S$ adjacent to $x$. In particular $b\ge2$. The intermediate base $H-q$ also has $\alpha=R=b$, $f=b+1$, and by minimality $x$ has eccentricity two in it.

A switch targeting $v\in V(K)$ is possible if $v$ has a neighbor $w\in X$. Replace $uq,vw$ by $qv,uw$ and delete $u$. Call the result $T$. An independent set of $T$ maps to one of $H-u-v$ by substituting $q$ for $v$ when it uses $v$. Hence

$$
a\le R(T)\le\alpha(T)\le\alpha(H-u-v).
$$

This excludes every **forced nonisolated target with a neighbor in $X$**, including a forced target at distance at least three from $q$ that has a suitable witness. Distance exactly three alone need not supply such a witness. In particular, if $K$ has a unique maximum independent set, a common neighbor $c\in I\cap S$ of $u,x$ is a forced target with witness $x$.

In every legal switch, the relocated leaf $q$ is forced in $T$. Otherwise some maximum independent set of $T$ would omit $q$ and contain $v$, by maximality. Its image $J$ in $H-u-v$ has order $a$, contains $q$, and the only neighbor of $v$ in $J$ can be $w$. As $u,v\notin J$, the pair condition requires a common neighbor in $J$, whereas $w\notin N_H(u)$. This gives the contradiction. It follows that a forced vertex $z$ of $K$ remains forced in $T$ whenever $z\ne v$. In particular if $z\in X$ is forced, it has no neighbor in $X$, and each edge from $z$ to $v\in S$ lies on a triangle in $K$. To see the last assertion switch at $v$ with witness $z$. If $vz$ lies on no triangle, $z$ and the relocated $q$ have distance at least four. The vertex $z$ remains nonisolated as it is not an original leaf and has no edges to $u,q$. The distant forced-vertices lemma gives a drop.

No edge of $K$ incident with $X$ can be a bridge. For a bridge $vw$ with $w\in X$, make the same switch. Removing $vw$ from $K$ preserves its forest number, and the attached $q$ adds one, so $f(T)=a+1$. The side containing $w$ has an edge because $w$ has degree at least two in $K$. The side containing $v$ also has an edge, counting $vq$. This contradicts $R(T)=\alpha(T)=a$ and the gap-one bound on nontrivial components.

**The cut case is impossible for $b=2$.** A graph $K$ with $\alpha=2,f=3$ has no induced $P_4$ or $2K_2$. Its complement is triangle-free, $P_4$-free and $C_4$-free. In a triangle-free and $P_4$-free graph each nontrivial component is complete bipartite. For a vertex $r$ in such a component, distances from $r$ are at most two and its neighbors are independent. The distance-two vertices are independent, since an edge between two of them would either make a triangle through a common neighbor in the first layer or complete an induced $P_4$ from $r$. Every distance-two vertex sees every first-layer vertex, since a missed edge to the first layer also yields an induced $P_4$ through $r$. Excluding $C_4$ gives a disjoint union of stars and isolated vertices.

Write $I\cap V(K)=\{c,c'\}$, choosing $c$ as the center of their complementary star. The vertex $x$ lies in a different complementary component, since $x$ sees both $c,c'$ in $K$. Switch to attach $q$ at $c$ while removing $cx$. In the switched deletion graph, on $m$ remaining original vertices of $K$ the degrees are $m-1-d_{\overline K}(v)$ using the restricted complement, except $x$ has one fewer and $c$ has the displayed degree because its lost edge is replaced by $cq$. The vertex $q$ has degree one. Preserve $x$ and the entire complementary star of $c$. Delete every other original vertex in maximum-degree order. Any complementary isolates outside the preserved set can be deleted first, with degree $m-1$. In components still to be reduced, a complementary leaf other than $x$ has degree $m-2$ and can be deleted when no such isolates remain. If $x$ is a leaf in its complementary star, delete the other leaves first and then its center, which is then of complementary degree one. If $x$ is the center, delete its leaves. At each step $c$ and all its preserved leaves have degree at most $m-2$, and $x$ has degree at most $m-2$, including when it becomes a complementary isolate. These deletions are therefore all of maximum degree. What remains is the edge $cq$ and a disjoint clique consisting of $x$ and the complementary leaves of $c$. The partition bound gives $R(T)\le2<a$.

**The cut case is impossible when $K$ is complete multipartite.** A unique largest part gives a unique maximum independent set. If two or more largest parts have size $b\ge3$, delete whole other parts by repeatedly starting with a smallest part. Each chosen vertex is of maximum degree because the part being deleted only gets smaller. Leave two parts of size $b$, then delete down to $K_{2,b}$ in one part, again by maximum-degree deletions. Its residue is $b-1$ by the two-center calculation of Round 8. This contradicts $R(K)=b$. The $b=2$ case was proved above.

The remaining cut case has $b\ge3$, multiple maximum independent sets, and no forced target with a witness in $X$. The switch can increase $f$ after deleting an edge on a cycle, so the gap-one minimum-order argument alone does not give a contradiction.

### The forced-endpoint theorem when $\alpha\le3$

The five-vertex core already gives $a\ge3$. Choose a minimum-order counterexample **among graphs with $\alpha\le3$**, so $a=3$. Every minimum-order step used above stays in this class. Case 3 is excluded by $b=2$. The part of Case 2 in $L_3$ reduces to Case 1.

**Case 1.** Write $I=\{q,c_1,c_2\}$, with $c_1,c_2\in N(x)$. More generally, the following first argument works whenever $I\setminus L_3=\{c_1,c_2\}$. Every neighbor of any vertex in $L_3$ sees both $c_1,c_2$ by the pair condition with $x$. The pair condition with $x$ also implies that every other vertex outside $I$ sees at least one of $c_1,c_2$. Two outside vertices seeing just $c_1$ and just $c_2$, respectively, cannot coexist. Neither would have a neighbor in $L_3$, so they would have no common $I$-neighbor. Therefore one of $c_1,c_2$ sees all $n-a$ outside vertices, where $n=|V(H)|$. If $s=|N_H(L_3)\setminus L_3|$, the degree of $x$ is at most $n-1-|L_3|-s=n-a+1-s$. Its maximum degree then gives $s\le1$. Thus $L_3$ consists of leaves at one support. The leaf restriction in Section 1 makes $L_3$ a singleton, and moving that leaf to $x$ reduces to the already excluded Case 3.

**Case 2 with $u\in L_1\cup L_2$.** By isometry and minimality, $x$ and every opposite endpoint $q$ are forced in $H-u$. A maximum independent set $J$ of $H-u$ has $x$ and $q$, and its exchange with $I$ must have size at least two. Since $a=3$, the exchange has size exactly two and $L_3=\{q\}$. In the notation $I=\{u,v,q\}$ and $J=\{x,w,q\}$, the pair condition gives all four edges from $\{u,v\}$ to $\{x,w\}$. In particular $u\in L_1$. Each neighbor $y$ of $q$ sees both $u,v$ by the pair condition with $x$ relative to $I$. Relative to $J$, the adjacent pair $u,y$ must share a neighbor in $J$, which can only be $w$. So every neighbor of $q$ sees $w$ as well.

Put $F=V(H)\setminus I$. Any vertex $z\in F\setminus\{x\}$ that misses $q$ must see $v$, since otherwise $\{v,q,z\}$ would be a maximum independent set of $H-u$ omitting $x$. The neighbors of $q$ also see $v$, and $xv$ is an edge. Thus $v$ sees all of $F$. Its degree is $n-3$, so the maximum-degree vertex $u\in I$ also sees all of $F$. The connected diameter-three graph $H-u$ has no universal vertex. Consequently $v$, of degree $n-3$, has maximum degree in $H-u$. Deleting it preserves independence and residue at three. In the graph $H-\{u,v\}$ both $x,q$ are still forced. In particular $\alpha(H[F])=2$, as $x,w$ are independent and an independent triple in $F$ would omit $q$.

Now **switch $ux,vw$ to $uv,xw$** and delete $u$, obtaining $T$. This preserves the original degree list before deletion. In $T$, $v$ sees every vertex of $F$ except $w$, and $v,w,q$ is an independent triple omitting $x$. An independent set of size four would have to contain $v,w$ because $vw$ is the only removed edge among surviving vertices. Every other vertex except $q$ sees $v$, so no such set exists. Thus $\alpha(T)=R(T)=3$.

An induced forest on five vertices of $T$ must likewise contain $v,w$. If the other three belong to $F$, they must be independent because $v$ sees all three, contradicting $\alpha(H[F])=2$. Otherwise the other three are $q,r,s$, with $r,s\in F\setminus\{w\}$. Each of $r,s$ is adjacent to $w$ in $T$. For a neighbor of $q$ this was proved above. For $x$ it is the new edge. Every other nonneighbor $z$ of $q$ sees $w$, since otherwise $\{q,w,z\}$ would be a maximum independent set of $H-\{u,v\}$ omitting $x$. Hence $v,r,w,s$ contains a cycle. This proves $f(T)\le4$.

The graph $T$ is connected, since $v$ links all of $F\setminus\{w\}$, $w$ sees $x$, and $q$ has a neighbor in $F$. The distance from $x$ to $q$ is still three, using $x,v,y,q$ for any neighbor $y$ of $q$. The new edge $xw$ introduces no common neighbor of $x,q$. The lower bound on $f-R$ now gives diameter three and forest gap one. This is a smaller counterexample in the same class, completing the proof.

By the Round 8 equivalence, this closes the $(4,12)$ split whenever $\alpha(C_4)\le3$, and the $(13,3)$ split whenever the three-edge rooted arm has independence number at most three. It leaves the two unrestricted splits open.

## 3. A common partition bound for the three tight families

For BFS layers $L_0,\ldots,L_{4t}$, let $W(i,j)$ denote the graph on consecutive layers $L_i,\ldots,L_j$. For any chosen upper limit $s$ on the number of layers per part, define

$$
P(0)=0,\qquad
P(j)=\min_{\max(0,j-s)\le i<j}\bigl[P(i)+R(W(i,j-1))\bigr].
$$

Then $R(G)\le P(4t+1)$. This uses the actual local residue and allows a part to span a shared anchor layer with both near bags. The total cost is charged to $I$ globally. A local part may cost more than its independence quota, provided that the other parts compensate.

Use $s=5$ in all three constructions:

| Construction | Parts | Residue bound | Independence |
|---|---|---:|---:|
| Triangle-closure chain | Each strip with its left anchor, then the last singleton anchor | $2t+1$ | $3t+1$ |
| Two strips with $\lvert T\rvert=7$ | The two outer edges and the central layers $L_2,\ldots,L_6$ | $1+3+1=5$ | $13$ |
| Two strips with $\lvert T\rvert=21$ | The two outer edges and the central layers $L_2,\ldots,L_6$ | $1+4+1=6$ | $27$ |

For the last two rows the central parts have degree lists $120^7,108^{210},105^4$ and $50^{21},27^{50},25^4$, respectively, where exponents are multiplicities. Havel–Hakimi takes 218 and 71 positive steps respectively, yielding the displayed central residues. The first row uses Round 8's degree computation for the seven-vertex part. In all three cases the parts use intact layers.

**Concatenation.** Regard one triangle strip and each two-strip boundary construction as a module with singleton outer anchors. Identify the right anchor of each module with the left anchor of the next, with no other cross edges. The distance from any vertex of a module to either extreme is its BFS layer separation, as each such vertex lies on some path between the module's extremes that advances one layer at a time. The extreme vertices of the entire chain are distance $4t$, where $t$ counts strips, and the diameter is $4t$. The indicated independent sets combine, counting a shared anchor once. For a disjoint partition assign the left anchor to each module and leave the very last anchor as a singleton. Removing the right anchor of a module drops its forest number by one because it is a leaf within that module. The forest upper bounds from Round 8 therefore add to $|I|+t$. The path lower bound forces $\alpha=|I|$ and $f=\alpha+t$.

For the residue, the very last part again contributes one. For each truncated two-strip module use its left outer edge, its unchanged center, and the singleton remaining from its right outer edge. The residue bound stays five or six. Its independence quota decreases by one, giving per-module deficit at least seven or twenty respectively. A truncated triangle module contributes at least one. Thus, if there are $m$ triangle modules and $k_7,k_{21}$ boundary modules of the indicated sizes,

$$
t=m+2k_7+2k_{21},\qquad
\delta(G)\ge m+7k_7+20k_{21}\ge t.
$$

The partition proof gives a finite-layer sufficient condition for general tight graphs as well, namely $P(4t+1)\le\alpha-\lceil t/2\rceil$. A guarantee of that inequality for arbitrary layer structure remains open.

## 4. The other diameter-sixteen branches

Throughout this section assume a minimum-order tight counterexample with $d=16$, $f=\alpha+4$, and $\delta=1$. The separate regime $\delta=0,f=\alpha+5$ is outside this reduction.

### The $(1,15)$ split

Let $p_0$ be the leaf at the maximum-degree separator $u=p_1$. Then $L_1=\{u\}$ and $N_G(u)=\{p_0\}\cup L_2$. Put $y=p_3$ on the diametral path. The pair $u,y$ has at least two common independent neighbors in $L_2$, so $|L_2|\ge2$.

**The branch requires maximum degree at least four.** If $\Delta=3$, $L_2$ is exactly the independent pair $c_1,c_2$ and $y$ is also a maximum-degree vertex, with neighbors $c_1,c_2,p_4$. It is nonforced as it is adjacent to a forced anchor. If deleting $y$ leaves $p_0,p_{16}$ connected, Round 6's nonseparator reduction contradicts minimum order. Otherwise reverse the geodesic and apply the $(13,3)$ reduction. Its rooted short arm $B$ consists of $y$ together with the component of $p_0$ in $G-y$. This arm must have diameter three, $R(B)=\alpha(B)$ and $f(B)=\alpha(B)+1$. In particular the component contains no vertex in layers four or higher. Any vertex of $L_3$ other than $y$ sees $L_2$, is outside $I$, and by the pair condition with $u$ sees both $c_1,c_2$. Degree three of the $c_i$ permits at most one such extra vertex $z$. If there is none, $B$ is $C_4$ with the leaf $p_0$ at $u$, of residue two and independence three. If there is one, $B$ is $K_{2,3}$ with that same leaf on the side of size three. Its independence number is three. One $c_i$ together with $u,y,z,p_0$ induces a five-vertex tree. Both cases contradict the saturation equalities.

There is a more general full-adjacency reduction when $L_3=\{y\}$ and $y$ sees all of $L_2$. Since $\deg(u)=|L_2|+1$ and $y$ sees $p_4$, $y$ is maximum-degree. It separates the endpoints. Now the rooted short arm $B$ is $F=G[L_2]$ joined completely to two nonadjacent vertices $u,y$, with the extra leaf $p_0$ at $u$. Write $b=\alpha(F)\ge2$. We have $\alpha(B)=b+1$; the required gap-one condition implies $f(F)\le b+1$ by adjoining $p_0$ to a forest of $F$.

Suppose $F$ has $m$ vertices. Havel–Hakimi can first remove $u$, whose degree is $m+1$, decrementing the $m$ degrees in $F$ and the degree of $y$. The leaf's degree is one and is left untouched. If $F$ has no universal vertex, the resulting maximum degree is $m-1$ and this degree can be removed at $y$. The $m-1$ largest remaining degrees can be taken in $F$ (ties with the leaf can be broken in favor of $F$). The degree sequence left is exactly that of $F$ with a leaf attached to any minimum-degree vertex $z$. If $F$ has a universal vertex instead, those vertices can first be removed in $B$ by **actual maximum-degree deletions**, giving the same residue upper bound with $F$ replaced by the graph left after their removal. Each removed vertex has the same degree as $u$, and $b\ge2$ ensures that $\alpha(F)$ stays $b$. The reduced $F$ still has $f(F)\le b+1$.

This proves $R(B)\le b$ if the resulting $F$ has a forced minimum-degree vertex, since attaching a leaf there leaves $\alpha=b$. It also proves $R(B)\le b$ if $b=2$, as follows. The complement of the reduced $F$ is a union of stars and singletons by the argument in Case 3 (or $F$ is edgeless). Choose a center $z$ in a largest complementary star. If that star has at least two leaves, the leaf at $z$ increases its degree to at most $m-2$. Delete all other complementary components by taking isolates first, then leaves, which have degree $m-1$ and $m-2$ respectively, recomputing $m$ after each deletion. The surviving parts are the appended edge and a clique. If the largest complementary star has one leaf, delete the complementary isolates first, which tie with $z$. What remains is the complete multipartite graph on $2k$ vertices with all parts of size two, plus the leaf at $z$. Its degree list is $(2k-1),(2k-2)^{2k-1},1$. For $k\ge2$, the first two layoffs leave $(2k-3),(2k-4)^{2k-3},1$, reducing $k$ by one. At $k=1$ the list is $1,1,0$ and the residue is two. This resolves the stated full-adjacency subclasses. For general $F$ the pendant-residue inequality $R(F+\text{leaf at }z)\le\alpha(F)$ when $f(F)=\alpha(F)+1, \alpha(F)\ge2$ remains a sufficient local target.

### A maximum-degree diametral endpoint

Let $u=p_0$ be maximum-degree. Its deletion graph $H$ is connected and isometric, with $R(H)=\alpha(H)=A-1$, $f(H)=A+4$, and $\operatorname{diam}(H)\in\{15,16\}$. For any $z\in N_G(u)=L_1$, $\operatorname{dist}_H(z,p_{16})=15$, and a maximum independent set of $G$ with $u$ removed gives a maximum independent set of $H$ omitting **every** such $z$. Thus a longer-distance analogue sufficient for this branch would force a vertex in every maximum independent set of a graph with $f=\alpha+5$, $R=\alpha$, diameter fifteen or sixteen, if the vertex is at distance at least fifteen from another vertex. The two-vertex proof in Section 1 only forces a cycle with two additions at forest gap one. Here packing six vertices with pairwise distance at least three gives a hitting set for the maximum independent sets, such as $\{p_1,p_4,p_7,p_{10},p_{13},p_{16}\}$. This alone gives no individual forcedness at distance fifteen.

There is a degree obstruction independent of residue. In the first strip of any tight $4t$-diameter graph, each $z\in L_1$ is adjacent to $u$ and has at least two common independent neighbors with $p_3$ in $L_2$. Thus if $u$ is maximum-degree then $|L_1|\ge3$. If $|L_1|=3$, $p_3$ has at most two $L_2$-neighbors because it also has $p_4$. The same two neighbors must then see all three members of $L_1$ and $p_3$, giving degree at least four. Hence $\deg_G(u)\ge4$. The bound is sharp as a local statement. The script gives an eleven-vertex tight diameter-four graph with a diameter endpoint of maximum degree four and $(d,\alpha,R,f)=(4,6,3,7)$. Its endpoint deletion gives $(4,5,3,7)$. Appending three ordinary anchored four-edge strips at the other end gives a 26-vertex example with $(d,\alpha,R,f)=(16,15,8,19)$. The same endpoint still has maximum degree four and its deletion gives $(16,14,8,19)$. Thus the endpoint geometry and the unchanged forest number also occur at diameter sixteen, with a positive residue deficit in the deletion graph.

## 5. Reproducible checks

Run from this directory with Python 3.10 or later and NetworkX. [Round 9 checks](round9_checks.py) · [Round 8 checks and constructors](round8_checks.py)

```powershell
py -3.10 round9_checks.py
py -3.10 round9_checks.py --widths 2 3 5 9 17 40
py -3.10 round9_checks.py --long-trials 50000
```

- The default run checks the degree-four examples at diameters four and sixteen, 8,880 switches on complements consisting of stars, the example showing equality after the first Case 1 deletion, the two central residue lists, and the matching-complement pendant residue calculation. The connected diameter-three equality atlas counts are again $1,4,18$ at orders five through seven. Among gap-one pointed choices with an omitted endpoint and equality after a maximum-degree deletion, there are 48 cut choices and one choice deleting the omitted endpoint, counted with multiplicity over maximum independent sets and endpoints. None of the original graphs is an equality graph. The code checks pair conditions and isometry for all the diameter-three gap-one graphs in the atlas.
- The larger-order search starts with all 63 atlas graphs with diameter three, gap one and an omitted diameter-three endpoint. For each, it tests clique replacements. Such replacements preserve $\alpha$, all distances between distinct original bags, and the existence of a maximum independent set omitting the endpoint bag. To test the forest condition exactly, enumerate all independent sets of bag positions used twice. Those bags prohibit any selected neighboring bag, and the other bags contribute the forest number of the surviving base graph. This leaves 1,458 admissible nonempty supports. Widths $2,3,5$ yield 33,726 degree lists, through order 27. Every list has $R<\alpha$. The wider run used widths $2,3,5,9,17,40$ and tested 443,328 assignments through order 202 with the same outcome. This is a structured search and does not extend the exhaustive all-graph order bound of ten.
- The minimum-degree leaf check also covers all 382 gap-one atlas graphs with $\alpha\ge2$, including those with isolated vertices, with no failure of the pendant-residue inequality. The general claim is still open here.

- The seeded longer-distance test uses complete joins of consecutive independent or clique bags. The independence number is the optimum weighted independent set on the bag path. The exact forest calculation tracks the two most recent bag counts. Two selected vertices in an independent bag allow at most one selected vertex across its two neighboring bags, and two in a clique bag require both neighboring bags to be empty. These conditions are sufficient because each positive run with at least two bags is a path with possible extra leaves at its ends. For diameters $6,9,12,15,16$ and forest gaps $2,3,4,5,5$, respectively, 50,000 trials per diameter gave 7,725, 8,057, 6,085, 5,277 and 3,253 graphs satisfying the exact gap and admitting an omitted vertex at distance at least three times the gap from another vertex. None had $R=\alpha$. At diameter sixteen the test includes the bags one step in from either end, as well as the two extreme bags.
