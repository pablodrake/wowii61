# Written on the Wall II Conjecture 61 — Round 5

The conjecture holds for **every diameter through fifteen**. The new proof settles the maximum-degree endpoint and all four separator splits at diameter thirteen. It uses an independence-number bound after a degree-preserving switch and maximum-degree deletion. A second switch resolves the cases where a maximum independent set can still use the first target.

The general endpoint lemma remains open for a tight graph of diameter $3q$ with $q\ge5$. The switch inequality itself works when $R<\alpha$. At diameter sixteen with deficit one, a switched graph must lose **two** from its original independence number to certify a residue drop. Two exact diameter-sixteen examples below show where the one-drop argument stops.

Write $R$ for Havel–Hakimi residue, $f$ for maximum induced forest order, $\alpha$ for independence number, and $\delta=\alpha-R$. I use $R\le\alpha$, residue monotonicity under maximum-degree deletion, subadditivity on disjoint unions, and the bound for keeping the deleted root on one side. I also use the one-vertex gluing bound (Lemma S), the path bound $f\ge\alpha+\lceil d/4\rceil$, and the theorem through diameter twelve. [Residue and path bounds](codex_report.md) · [Diameters ten through twelve](codex_round3.md) · [Lemma S and the diameter-thirteen reduction](codex_round4.md)

## 1. Switch inequalities and the second switch

**Leaf switch.** Suppose $v$ has maximum degree in $K$, $x$ is a leaf at $v$, and $h$ has a neighbor $w$. If $x,v,h,w$ are distinct and $xh,vw$ are absent, switch $xv,hw$ to $xh,vw$ and then delete $v$. Call the result $T$. The switch preserves degrees. Every independent set of $T$ maps to an independent set of $K-v-h$ of the same size. For a set using $h$, replace $h$ with $x$, which is isolated in $K-v$. For a set omitting $h$, no change is needed. Thus
$$
R(K)\le R(T)\le\alpha(T)\le\alpha(K-v-h). \tag{1}
$$
Distance at least four between $x$ and $h$ guarantees legality for any $w$. The same map and inequality apply to several simultaneous switches at distinct leaves of $v$ and distinct targets, with all switch vertices other than $v$ distinct and all new edges absent. In that version, delete the entire target set on the right of (1).

Suppose $R(K)=\alpha(K)=A$. Then (1) either gives a contradiction, or $R(T)=\alpha(T)=A$. If a maximum independent set of $T$ uses $h$, its image contains exactly one original neighbor of $h$ in $K$, namely $w$. Indeed, $hw$ is the only old edge at $h$ missing among the surviving vertices, and the image must contain a neighbor by maximality. This is the criterion used below to show that a relocated leaf is forced. Here **forced** means present in every maximum independent set.

For an equality graph $R=\alpha=A$, maximum-degree deletion while edges remain preserves $R=\alpha=A$, and every maximum independent set of any resulting graph is maximum in the graph before the deletions. A set of vertices that meets every maximum independent set will be called a **hitting set**. For any tracked hitting set whose vertices start nonisolated, there is a first maximum-degree deletion that would isolate a surviving tracked vertex. Run the process to an independent graph to see this. At that step all surviving tracked vertices are nonisolated just before deletion, and each vertex about to be isolated is a leaf at the maximum-degree vertex. We may also track additional nonisolated vertices and stop at the first isolation among the enlarged set.

**Two distant forced vertices.** If two forced nonisolated vertices have distance at least four, allowing infinite distance, then $R<\alpha$. Under equality, track the two vertices until first isolation. Target the other forced vertex in (1). This bounds $R$ by $A-1$. This recovers the two-forced-vertices lemma from [the diameter-seven proof](codex_final.md).

**A forced leaf and a distant hitting set.** Suppose $x$ is a forced leaf at $h$, and a nonempty set $B$ of nonisolated vertices meets every maximum independent set. Assume all vertices of $B$ have distance at least four from $x$. At first isolation among $\{x\}\cup B$, if a member of $B$ is isolated, target the forced $x$ for an immediate drop. If $x$ is isolated, its neighbor $h$ is the maximum-degree vertex being deleted. A single surviving member of $B$ is forced and can be targeted for a drop. When there are several surviving members, the following rule gives a way to switch again.

**Conditional rule for a second switch.** Let $x$ be a leaf at $h$, and let $b$ be forced and nonisolated. Suppose $d(h,b)\ge3$. Suppose also that every maximum independent set using $h$ contains a vertex $c$. If $c$ is absent, then $x$ is forced and the distant pair $x,b$ gives the drop. Otherwise assume $c$ is nonisolated, $d(b,c)\ge4$, $d(h,c)\ge2$, and every maximum independent set omitting both $h,c$ contains at least two neighbors of $c$. Then $R<\alpha$.

For the proof, assume equality and track $x,b,c$ until their first isolation, or until $c$ is deleted. If $c$ is deleted earlier, $x$ becomes forced, and $b$ stays nonisolated because it is far from $c$. If the first isolation is of $x$ or $c$, target $b$ in (1). If it is of $b$, target $c$. The images omit $c$, so they omit $h$ and contain $x$. The two-neighbor hypothesis rules out a maximum preimage using $c$, so the new maximum independent sets contain both $b$ and $x$. Both are leaves, at $c$ and $h$ respectively. Their distance is at least four, since $h,c$ were nonadjacent and the switch adds only the new leaf edge in the graph after deletion. The two-forced-vertices lemma applies. The required properties persist through the deletions: independent sets of size $A$ stay maximum in the initial graph, distances cannot decrease, and the neighbors of $c$ in a surviving independent set are still present.

**Path certificate.** Work in a graph with a geodesic $0,\ldots,m$ and with $f\le |I|+k$ for the independent sets $I$ under consideration. In applications $I$ is maximum in a specified original graph or arm. Every path mask $I\cap\{0,\ldots,m\}$ is independent on the path and hits every $(k+1)$-set of indices spaced at least three apart. Otherwise the corresponding path vertices can all be added to $I$, yielding a star forest. To rule out a target $h\notin I$ with at most one neighbor in $I$, it suffices to find $k$ path vertices outside $I$ spaced at least three apart and at distance at least two from $h$. These induce a star forest with $I$, to which $h$ attaches with at most one edge. If the sole possible neighbor is a specified path vertex $w$ adjacent to $h$, we can allow a selected path vertex $s$ adjacent to $h$. There is at most one such $s$. It lies on the other side of $h$ from $w$, so $s,w$ are nonadjacent and lie in different components of the star forest. Adding $h$ is still safe. The code in Section 6 exhausts the path masks for each use of this certificate.

## 2. The joint induction and the endpoint at diameter thirteen

Take a minimum-order counterexample among diameters thirteen, fourteen, and fifteen. A proper connected induced subgraph of diameter $e$ supplies at least $\min(5,\lceil e/3\rceil)$ above its residue. This uses the theorem through twelve, minimality in the three diameters under consideration, and the general residue bound $f-R\ge\lfloor e/4\rfloor+1$ for $e\ge16$. A singleton supplies zero. Fix the diametral path $P=p_0\ldots p_d$ and a maximum-degree vertex $u$.

If $u$ is off the endpoints and they stay connected after deletion, their component supplies all five. If $u$ is an endpoint, the surviving path supplies five at $d=14,15$. For a separator with arm lengths $a,b$, the component contributions are at least $\lceil(a-1)/3\rceil+\lceil(b-1)/3\rceil$. At fifteen this is at least five. At fourteen it is at least five except for remainders $(1,1)$. There, the two rooted arms contribute $\lceil a/3\rceil+\lceil b/3\rceil$ by induction. Their forests combine losing at most the one shared root, and Lemma S bounds the residue by the sum. This gives five. At thirteen, the path bound gives $R(G)=\alpha(G)=A$ and $f(G)=A+4$. For $C_i$ the components of $G-u$, all inequalities in
$$
A=R(G)\le R(G-u)\le\sum_i R(C_i)\le\sum_i\alpha(C_i)=\alpha(G-u)\le A
$$
are equalities.

For the endpoint, take $u=p_0$. The surviving path component contributes four. Any other component must be a singleton, which would be a leaf at $u$ at distance fourteen from $p_{13}$. Therefore $H=G-u$ is connected, of diameter twelve, and $f(H)=f(G)$. Maximum independent sets of $H$ omit $p_0$ and satisfy the path mask restriction on $0,\ldots,13$ with $k=4$. In particular every such set contains one of these pairs:
$$
(3,7),\ (3,10),\ (3,13),\ (6,10),\ (6,13),\ (9,13). \tag{2}
$$
This follows from the five-pack argument in [Round 4](codex_round4.md) and is checked independently below. In the rest of this section indices denote path vertices. Track $U=\{3,6,7,9,10,13\}$ until the first isolation. Let $l$ be a leaf about to be isolated. Every switch image considered here is maximum in $H$, contains $l$, and omits the target. Distances used to make switches legal and to separate vertices after switching follow from the original geodesic. Vertices at original distance at least three from $l$ cannot be isolated or deleted by deleting its neighbor, and vertices at distance at least two from a target cannot be affected by the loss of its switched edge.

- **$l=3$, with $10$ surviving.** Target $10$. Given $3\in I$ and $10\notin I$, take the four added vertices $0,4,a,b$ with $a\in\{7,8\}\setminus I$ and $b\in\{12,13\}\setminus I$. They are spaced at least three and are each at distance at least two from $10$. This is the $(3,10)$ certificate, with 76 masks and zero exceptions. After the switch $l$ is forced and the surviving members of $\{7,13\}$ form a hitting set at distance at least four from $l$ via its attachment $10$.

- **$l=13$, with $6$ surviving.** Target $6$. The four additional vertices can be $0,a,b,12$ with $a\in\{3,4\}\setminus I$ and $b\in\{8,9\}\setminus I$. The $(13,6)$ certificate has 88 masks and zero exceptions. The remaining hitting set is $\{3,9\}$, at distance at least four from $l$ via $6$.

Here is the common continuation for the preceding two bullets and for cases where $10$ or $6$ is already absent. In the relocated graph, if a hitting-set vertex is isolated first, target the forced $l$. Otherwise the maximum-degree vertex being deleted is the attachment of $l$, and every image omits that attachment. For $l=3$, use $(h,b,c)=(7,13,9)$ as the default triple. For $l=13$, use $(h,b,c)=(9,3,7)$. In both cases the images must meet $\{h,b\}$ by (2). A sole survivor can be targeted for an immediate drop, since every maximum independent set after deleting the current maximum-degree vertex must contain it. If both survive, target $h$. The images omit $h$, hence contain $b$. Among those images, any failure of the path certificate for $h$ requires $c$ in the image. The backup certificate for target $c$ has zero exceptions among images containing $l,b$ and omitting $h,c$ and the old attachment. These are the E3 and E13 fallback and backup rows of the check. If $c$ is absent, the relocated leaf is forced, and otherwise the conditional rule applies provided $c$ is nonisolated after deletion. When $10$ or $6$ was already absent at the initial first-isolation step, $c\in U$, and $c$ is far enough from $l,h$ to stay nonisolated.

When the old attachment was the result of the first switch, track $c$ as well if it is nonisolated, or use the following guard choice. For $l=3$ the two possible triples are $(7,13,9)$ and $(13,7,11)$, and for $l=13$ they are $(9,3,7)$ and $(3,9,5)$. The respective guards are the two original path neighbors of the old attachment ($9,11$ at $10$, and $5,7$ at $6$). At most one of the two path edges to these guards was removed by the first switch. Choose the triple whose guard keeps that edge, so if the guard survives up to deletion of the old attachment, it is nonisolated before deletion. If the guard would be isolated simultaneously with $l$, use two leaf switches: send $l$ to $h$ and the guard to $b$. Here $d(c,b)\ge4$, both targets are distance at least three from the old attachment, and the targets are distance six apart, so the switches are legal with distinct witnesses. Images omit both members of the hitting set, giving an immediate drop. In the remaining cases a surviving guard remains nonisolated after the single switch; if absent, its absence rules out a maximum preimage using $h$. The backup rows cover both guard choices.

- **$l=6$.** If $13$ survives, target it. Every image contains $10$ by (2), and the path certificate for target $13$ has no exceptions. The new leaf $6$ and $10$ are forced, nonisolated, and at distance at least four. If $13$ is absent, target $10$, which has to occur in any image containing $6$ by (2); this gives a drop directly.
- **$l=10$.** If $3$ survives, target it. Every image contains $6$ and the path certificate for target $3$ has no exceptions. The new leaf $10$ and $6$ give the distant forced pair. If $3$ is absent, target $6$ for a direct drop from (2).
- **$l=7$ or $9$.** If just one of $3,13$ survives, target it, because an image containing $l$ needs one of them. If both survive, target $3$ for $l=7$ and target $13$ for $l=9$. Equation (2) then forces both $9,13$ in the first case and both $3,7$ in the second, in every image. These pairs are also forced in the preimages, since the map only exchanges the leaf and target. Each pair has distance at least four after the switch, because the new edge attaches a leaf. If the other member of $\{7,9\}$ was deleted already, there is no image. If it would be isolated simultaneously with $l$, switch the two leaves to the two targets $3,13$. All edges are legal by the distances, the two witnesses are distinct, and no image can omit both targets. In every other case the forced pair is nonisolated.

This eliminates the maximum-degree endpoint. In particular, the four-vertex leaf attachments of the breakthrough handle the first relocation even when a partner is not uniquely determined. The hitting-set and backup arguments handle the next isolation.

## 3. All diameter-thirteen separators

The component bounds after maximum-degree deletion leave arm lengths $a=3j+1$ and $b=3k$, where $j+k=4$. Write the short-congruence arm as $s_0,\ldots,s_{3j},u$ and the other arm as $u=r_0,r_1,\ldots,r_{3k}$. Denote the components by $C_s,C_r$, and let $A_s=\alpha(C_s)$ and $A_r=\alpha(C_r)$. The contributions after deletion are exactly $j,k$, all other components are singletons, and
$$
 f(C_s)=A_s+j,\qquad f(C_r+u)=f(C_r)=A_r+k. \tag{3}
$$
For the second equality, the rooted short-congruence arm supplies $j+1$ over its residue by induction. If its forest number equals $f(C_s)$, the keep-root residue inequality and the other component forests give five over $R(G)$. Thus a maximum forest of $C_s$ extends by $u$. If a maximum forest of $C_r$ also extends, their union with $u$ and the singleton components gives five. This proves (3). In the $(1,12)$ case $C_s$ itself is a singleton because its forest gain is zero.

Maximum independent sets of $G-u$ restrict to maximum independent sets of both arms. The path certificate on the short-congruence arm uses the path $s_0,\ldots,s_{3j}$ with budget $j$. On the other arm it uses $r_0,\ldots,r_{3k}$ with budget $k$ and $r_0$ omitted. In particular the hitting sets are the short-side positions spaced by three starting at $s_0$, and the long-side positions spaced by three starting at $r_3$. The isolated singleton components do not take part in the switches.

### Arms $(4,9)$ and $(7,6)$

Track the two hitting sets and the additional guard specified below, before the first isolation. A leaf on either side can target any nonisolated tracked vertex on the opposite side. At a given target side, if only one hitting-set vertex survives, it is forced and can be targeted for an immediate drop. If a target with a zero-exception certificate is used, the leaf is forced after relocation. In the applications here there are then two candidate partners at most. The following details specify the continuation also when there are two.

- **$(4,9)$.** Track $\{s_0,s_3\}$ and $\{r_3,r_6,r_9\}$, with guards $r_5$ and $r_7$. If the first leaf is on the long side, target a surviving member of $\{s_0,s_3\}$. Both have zero-exception certificates. The other member is forced and nonisolated and its distance from the relocated leaf is at least four. If the first leaf is on the short side, target $r_6$ whenever it survives. The zero-exception certificate forces the relocated leaf $x$ and the surviving members of $\{r_3,r_9\}$ hit all maximum independent sets. They are distance at least four from $x$. If the next first isolation is of one of those members, target $x$. If it is of $x$ and both survive, use the triples $(h,b,c)=(r_3,r_9,r_5)$ or $(r_9,r_3,r_7)$. These are the two choices of guard adjacent to the current attachment $r_6$. Choose a guard whose path edge to $r_6$ was not removed when $x$ was attached. If it would isolate with $x$, use both leaves to target $h,b$, in that order. The new edges are legal since $d(c,b)\ge4$, the attachment $r_6$ is distance three from both targets, and the targets are distance six apart. Both omissions are impossible for an image. Otherwise the fallback and backup rows give the conditional rule. If $r_6$ was already absent at the original first isolation, use $(r_3,r_9,r_5)$ directly when both targets survive. The guard was tracked and cannot be isolated by a deletion on the opposite side or by removal of the edge at $r_3$.
- **$(7,6)$.** Track $\{s_0,s_3,s_6\}$ and $\{r_3,r_6\}$, with guards $s_2,s_4$. A leaf on the short side targets either long-side survivor, whose zero-exception certificate forces the relocated leaf. The other long-side member is forced at distance at least four. A leaf on the long side targets $s_3$ if present. Its certificate is zero-exception. The remaining hitting set is $\{s_0,s_6\}$. Run the first-isolation rule again with the forced leaf and the surviving members of that set. If the forced leaf is isolated first and both members survive, the two possible triples are $(s_0,s_6,s_2)$ and $(s_6,s_0,s_4)$. Choose the guard with an intact path edge to $s_3$. If it isolates simultaneously use both leaves, exactly as in the previous split. Otherwise apply the fallback and backup certificates. If $s_3$ was already gone at the original first isolation, use $(s_0,s_6,s_2)$ directly when both targets survive. The guard retains nonisolation if present.

The tables use the following facts in the fallback branches in all these splits. Omission of both the middle position and $h$ forces $b$. Failure of the path certificate at $h$ forces $c$. The next certificate, at $c$, has zero exceptions when the middle position, $h$ and $c$ are omitted and $b$ is included. For a surviving guard in the conditional rule, the old switched edge at $h$ is not incident with $c$, since the guards are distance two from their targets. Earlier switches can have deleted only path edges from a now absent attachment, so they do not affect the counted neighbors of $c$ in an image.

### Arms $(10,3)$

Here $y=r_3$ is forced in $C_r$, since otherwise $u,y$ could be added to a maximum independent set of $C_r$ as two separate stars. Let $z=s_9$. Before deleting the maximum-degree vertex $u$, first switch $uz,yr_2$ to $ur_2,zy$. The new edges were absent by geodesic distance and separation. Removing $yr_2$ on the long side leaves its independence number unchanged and $y$ forced. Indeed a set omitting $y$ still has size at most $A_r-1$, and if it uses $y$ its other vertices form a set omitting $y$. Thus the switched graph after deleting $u$ has independence number at most $A$. The residue bounds force equality. The single connecting edge $zy$ in that graph excludes $z$ from every maximum independent set, and all these sets still restrict to maximum sets on the original short side. The side is therefore hit in $\{s_0,s_3,s_6\}$.

Track $y,s_0,s_3,s_6,s_2,s_4$. Every tracked short-side vertex is at distance at least four from $y$ via $z$. A first short-side leaf can target the forced $y$. If $y$ is first, it targets a sole surviving short-side hitting vertex for a direct drop. If $s_3$ survives and there are others, target $s_3$, which has a zero-exception certificate with $s_9$ omitted. After this switch the remaining hitting set is $\{s_0,s_6\}$ and the relocated leaf is forced. The old connecting edge $zy$ was either previously deleted or was the sole edge at $y$ just switched away, so distances between the short-side vertices are still bounded below by the original path distances. When the relocated leaf isolates first with both targets present, use the same triples and intact-edge choice as in $(7,6)$, with the extra omission of $s_9$ in the mask checks. If $s_3$ was already absent at the original first isolation, use $(s_0,s_6,s_2)$ directly when both targets survive. The distance of $s_2$ from $y$ and $s_0$ preserves the guard's nonisolation if it survives.

### Arms $(1,12)$

Let $x=s_0$, a leaf at $u=r_0$. Switch $ux,r_3r_2$ to $xr_3,ur_2$ and delete $u$. This is legal, and the specified-neighbor check at $r_3$ with witness $r_2$ forces $x$. The resulting maximum independent sets still restrict to maximum sets in $C_r$, omit $r_3$, and meet $\{r_6,r_9,r_{12}\}$. Track $x$ and that hitting set, together with $r_8,r_{10}$. Every tracked vertex other than $x$ is at distance at least four from $x$, so a first leaf other than $x$ can target the forced $x$.

If $x$ isolates first at $r_3$, and $r_9$ is present, target $r_9$. The omitted $r_3$ makes its certificate zero-exception. If there is just one survivor in the hitting set, target it for a direct drop instead. In the relocated graph $x$ is forced at $r_9$, and $\{r_6,r_{12}\}$ is a hitting set at distance at least four from $x$. At first isolation, a member of the hitting set can target $x$. If $x$ isolates first, its attachment $r_9$ is being deleted. With both targets still present, use $(r_6,r_{12},r_8)$ or $(r_{12},r_6,r_{10})$, choosing the guard whose path edge to $r_9$ was not removed. If it would isolate simultaneously, switch the two leaves to $h,b$. The targets are at distance three from $r_9$, at distance six from each other, and $c$ is at distance four from $b$. Both target omissions contradict hitting. Otherwise the fallback and backup certificates for a mask omitting $r_3,r_9$ give the conditional rule, with a surviving guard nonisolated. A sole remaining target always gives the direct drop. If $r_9$ was already absent at the first isolation of $x$ at $r_3$, use $(r_6,r_{12},r_8)$ directly when both targets survive. The guard was tracked, and is far enough from $r_3$ and $r_6$ to remain nonisolated when present.

All four splits contradict equality. This completes the joint proof for diameters thirteen through fifteen.

## 4. Scope of the endpoint lemma and the forest exchange obstruction

Suppose $H=G-u$ is connected of diameter $3q$, $f(H)=R(H)+q$, and all neighbors of $u$ lie in the last distance layer from a vertex $p$ of $H$. Then $d_G(u,p)=3q+1$ and $\operatorname{diam}(G)=3q+1$. If $u$ is maximum degree, either $R(G)<R(H)$ or $f(G)=f(H)+1$ for $1\le q\le4$, by the theorem through fifteen. This uses the last-layer hypothesis in $H$, a tightness hypothesis, and the extra step of diameter. The general proof for $q\ge5$ is open.

For any induced forest $F$ in $H$, let $\kappa(F)$ be the least number of vertices that meet every tree path in $H[F]$ between distinct members of $N(u)\cap F$. The root $u$ can be added to $F-S$ exactly when $S$ meets each such path. In particular
$$
 f(G)=\max\left(f(H),\ \max_{F\text{ an induced forest of }H} (|F|+1-\kappa(F))\right).
$$
Every maximum $F$ has a tree containing two of the root neighbors when $f(G)=f(H)$. A pair consecutive along a path with no internal root neighbor gives an induced cycle through $u$. A one-vertex exchange $F-v+u$ works exactly when $v$ lies on every conflicting path. Two separate conflicting tree components, or two vertex-disjoint conflicting paths in one component, already prevent a one-vertex exchange. The exact residue test is separate: any degree-preserving realization of $G$, followed by maximum-degree deletions, whose resulting independence number is less than $R(H)$ certifies $R(G)<R(H)$. Forest nonextendibility alone does not guarantee such a certificate.

For instance, the bitmask adjacency list `[32, 84, 26, 84, 14, 65, 42]` with $u=2$ has a maximum-degree diametral endpoint, $\operatorname{diam}(G)=\operatorname{diam}(H)=4$, and $R(G)=R(H)=\alpha(H)=3$, $f(G)=f(H)=5$. Thus $H$ can even be tight if the diameter does not fall. This is a counterexample to extending the reported sampling pattern to all maximum-degree diametral endpoints at $d\ge4$. The last-layer, diameter-increasing endpoint lemma does not include it. The list `[36, 180, 147, 64, 294, 83, 296, 262, 208]`, again with $u=2$, has diameters $4,3$, equal residues $3$, equal forest orders $6$, and $\alpha(H)=4$. Here the diameter drops and $\delta(H)=1$, while $H$ has slack two. The maximum-forest obstruction therefore coexists with equality even in the layer geometry when tightness is dropped.

**Claude's diameter-three pieces.** I reran the piece-collection loop of `claude/final/glue_ii.py` with seed 61 for 30,000 trials. It produced 1,588 short-side samples and six diameter-three nonextendible endpoint samples, counting pointed occurrences. The six all have root degree two, maximum degree five or six, and $\operatorname{diam}(H)=2$. In every sample $R(G)=R(H)+1$, $\alpha(G)=\alpha(H)+1$, and $R(H)=\alpha(H)$. Thus the required residue inequality at a maximum-degree vertex already fails in the opposite direction before making the root maximum. Two representatives are `[36, 4, 107, 116, 40, 29, 12]` at $u=4$ and `[188, 40, 33, 163, 33, 95, 32, 9]` at $u=7$. Adding respectively three or four private leaves makes the root maximum and keeps forest nonextendibility, as the new leaves contribute equally before and after root deletion. The diameter becomes four and the residue becomes strictly smaller than the deletion residue, by one in both examples. Adding only edges from $u$ to old nonneighbors can make both equalities hold in these representatives, but the diameter is then two and $u$ is universal. The script checks all supersets of the original root neighborhood in the two representatives that make it maximum. [Claude's gluing script](claude/final/glue_ii.py)

## 5. Diameter sixteen with $\delta=1$

For a sequence of legal leaf switches with target set $D$ at a maximum-degree vertex $u$, write $H=G-u$. Equation (1) gives the bound $R(G)\le\alpha(H-D)$. Thus the exact drop sufficient to contradict $R(G)=R(H)$ is
$$
\alpha(H)-\alpha(H-D)\ \ge\ \delta(H)+1. \tag{4}
$$
The switched graph may have even smaller independence number than $H-D$, or its residue may be strictly below its independence number. Either can be used directly. A single forbidden vertex gives a drop of at most one in $\alpha(H-D)$. With deficit one in $H$, the two-target version requires a genuine joint drop. Individual forcedness of both targets is insufficient.

- **Actual switch with a one-unit drop.** Take a path of fifteen portals numbered $0,\ldots,14$. Enlarge each portal $0$ through $13$ to a private $K_5$, and add one leaf $x$ at $0$ and two leaves $y,y'$ at $14$. The order is 74, the diameter is sixteen, and $u=0$ has maximum degree six. Here $\alpha(G)=\alpha(H)=17$, $R(G)=R(H)=16$, and $f(G)=f(H)=32$. The independent-set and forest counts follow by taking one or two vertices per clique, respectively, and using the leaves and the bare portal as allowed. Switch $ux,14y$ to $xy,u14$ and delete $u$. The new independence number is exactly 16, and its residue is 16. Thus the switch really drops $\alpha$ by one but does not drop $R$ below $R(H)$.
- **Two distant forced targets with only one joint loss.** Join one end of a chain of thirteen private $K_5$ blocks by a bridge to the middle of a $P_5$. Use a single portal per clique for the bridges. This graph has order 70, diameter sixteen, $\alpha=16$, $R=15$, and $f=31$. The two endpoints of the $P_5$ are distance four and forced in every maximum independent set, because $P_5$ supplies three vertices only by taking both ends and its middle. After deleting both ends, $\alpha=15$ since the surviving $P_3$ supplies two. Joint omission therefore gives equality with $R$. The forest gaps of the two examples are both fifteen.

In the actual diameter-sixteen counterexample regime with $\delta(G)=1$, the path bound forces $f(G)=\alpha(G)+4$. All maximum independent sets then contain $p_0,p_4,p_8,p_{12},p_{16}$. For any one of these positions, if it is missing, select a vertex outside the independent set from each of the four path edges at distance at least three from that position and mutually separated by at least three. Equivalently, split at the omitted position and pack the two subpaths starting three steps away. This supplies four vertices besides the omitted one. The code verifies the stronger mask statement that the only 16 admissible masks contain these five positions and can optionally contain $p_2,p_6,p_{10},p_{14}$.

Consequently in the maximum-degree endpoint branch, $\alpha(G-u)=\alpha(G)-1=R(G-u)=R(G)$. The deletion graph $H$ has deficit zero even though $G$ has deficit one. The five forced vertices in $G$ need not be forced in the size-$\alpha(G)-1$ sets that a split or deletion exposes. Under the path packing test alone, 265 admissible masks of such near-maximum sets omit all five vertices. For example the mask $\{3,7\}$ hits every six-pack. Thus carrying the five forced vertices through a residue-preserving step that spends the first unit of independence number requires another argument.

An exact independent-set exchange restriction may help here. For a maximum independent set $I$ and an independent set $J$ of size $|I|-1$, each connected component of the graph on $I\triangle J$ has at least as many vertices on the $I$ side as on the $J$ side. Otherwise exchanging its two sides improves $I$. There is exactly one component where the inequality is strict, with difference one. Every forced vertex omitted by $J$ lies in that one component, since exchanging a balanced component gives another maximum independent set. This identifies what a proof of two losses has to control beyond the path masks. It does not yet rule out a single alternating component spanning several distant forced vertices. Diameter sixteen remains open in this argument.

## 6. Reproducible Python checks

I ran the following block from the workspace root with Python 3.10.5. The two breakthrough rows checked 76 and 88 masks with zero failures. Every backup row had zero failures, and every fallback failure contained its specified guard. Both exact diameter-sixteen examples passed. These checks verify the finite mask implications and graph computations, with the switch proof given in Sections 1–3.

For each path check the two printed counts are the number of candidate image masks and the number for which the indicated packing fails. Greedily choosing the leftmost available index is exact: the first index of any packing can be moved left to the greedy choice, then repeat on the allowed suffix. All degrees, residues, diameters and small forest numbers use the existing `claude/inv.py` routines. Large independence numbers are checked by exact branching with component decomposition. All vertex labels in adjacency lists are zero-based.

```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path('claude/final').resolve()))
from inv_path import alpha, degs, delete, diam, dists, forest_num, residue
from inv import from_edges


def pack(positions):
    last = -3
    count = 0
    for position in sorted(positions):
        if position >= last + 3:
            last = position
            count += 1
    return count


@lru_cache(None)
def path_masks(end, budget):
    path = set(range(end + 1))
    masks = []
    for bits in range(1 << (end + 1)):
        if bits & (bits << 1):
            continue
        selected = frozenset(i for i in path if bits >> i & 1)
        if pack(path - selected) <= budget:
            masks.append(selected)
    return masks


def check(label, end, budget, h, *, include=(), omit=(), guard=None, witness=None):
    path = set(range(end + 1))
    near = {h - 1, h + 1}
    candidates = []
    failures = []
    for selected in path_masks(end, budget):
        if not set(include) <= selected or selected & (set(omit) | {h}):
            continue
        if witness is not None and (
            witness not in selected or selected & (near - {witness})
        ):
            continue
        candidates.append(selected)
        outside = path - selected - {h}
        if witness is None:
            outside -= near
        if pack(outside) < budget:
            failures.append(selected)
    if guard is None:
        assert not failures, (label, failures)
    else:
        assert all(guard in selected for selected in failures), (label, failures)
    counts = len(candidates), len(failures)
    print(label, *counts)
    return counts


endpoint = [s for s in path_masks(13, 4) if 0 not in s]
pairs = [(3, 7), (3, 10), (3, 13), (6, 10), (6, 13), (9, 13)]
assert all(any(set(pair) <= s for pair in pairs) for s in endpoint)
assert check('E3 -> 10', 13, 4, 10, include=(3,), omit=(0,)) == (76, 0)
assert check('E13 -> 6', 13, 4, 6, include=(13,), omit=(0,)) == (88, 0)
check('E6 -> 13', 13, 4, 13, include=(6,), omit=(0,))
check('E10 -> 3', 13, 4, 3, include=(10,), omit=(0,))
for leaf, middle, h, b, c in [(3, 10, 7, 13, 9), (3, 10, 13, 7, 11),
                               (13, 6, 9, 3, 7), (13, 6, 3, 9, 5)]:
    check(f'E{leaf} fallback {h}', 13, 4, h, include=(leaf,),
          omit=(0, middle), guard=c)
    check(f'E{leaf} backup {c}', 13, 4, c, include=(leaf, b),
          omit=(0, middle, h))
for leaf, h, b, c in [(7, 3, 13, 9), (9, 13, 3, 7)]:
    assert all({b, c} <= s for s in endpoint if leaf in s and h not in s)

for h in (0, 3):
    check(f'(4,9) short {h}', 3, 1, h)
check('(4,9) long middle', 9, 3, 6, omit=(0,))
for h, b, c in [(3, 9, 5), (9, 3, 7)]:
    check(f'(4,9) fallback {h}', 9, 3, h, omit=(0, 6), guard=c)
    check(f'(4,9) backup {c}', 9, 3, c, include=(b,), omit=(0, 6, h))

for h in (3, 6):
    check(f'(7,6) long {h}', 6, 2, h, omit=(0,))
for name, end, budget, fixed in [('(7,6)', 6, 2, ()), ('(10,3)', 9, 3, (9,))]:
    check(f'{name} short middle', end, budget, 3, omit=fixed)
    for h, b, c in [(0, 6, 2), (6, 0, 4)]:
        check(f'{name} fallback {h}', end, budget, h, omit=(*fixed, 3), guard=c)
        check(f'{name} backup {c}', end, budget, c, include=(b,),
              omit=(*fixed, 3, h))

check('(1,12) initial target', 12, 4, 3, omit=(0,), witness=2)
check('(1,12) middle target', 12, 4, 9, omit=(0, 3))
for h, b, c in [(6, 12, 8), (12, 6, 10)]:
    check(f'(1,12) fallback {h}', 12, 4, h, omit=(0, 3, 9), guard=c)
    check(f'(1,12) backup {c}', 12, 4, c, include=(b,), omit=(0, 3, 9, h))

forced = {0, 4, 8, 12, 16}
assert len(path_masks(16, 4)) == 16
assert all(forced <= s <= forced | {2, 6, 10, 14} for s in path_masks(16, 4))
assert sum(not s & forced for s in path_masks(16, 5)) == 265
print('d16 masks', len(path_masks(16, 4)), 265)


def stats(graph):
    return diam(graph), alpha(graph), residue(degs(graph)), forest_num(graph)


for graph, u, expected_g, expected_h in [
    ([32, 84, 26, 84, 14, 65, 42], 2, (4, 3, 3, 5), (4, 3, 3, 5)),
    ([36, 180, 147, 64, 294, 83, 296, 262, 208], 2, (4, 4, 3, 6), (3, 4, 3, 6)),
]:
    assert degs(graph)[u] == max(degs(graph))
    assert max(dists(graph, u)) == expected_g[0]
    assert stats(graph) == expected_g and stats(delete(graph, u)) == expected_h

# Reproduce only the collection stage of Claude's script.
glue_script = Path('claude/final/glue_ii.py')
args = sys.argv[:]
sys.argv = [str(glue_script), '61', '30000']
scope = {}
exec(glue_script.read_text(encoding='utf-8').split('def glue(')[0], scope)
sys.argv = args
assert len(scope['PX']) == 1588 and len(scope['PY']) == 6
counts = Counter()
for g, u in scope['PY']:
    h = delete(g, u)
    d = degs(g)
    counts[(d[u], max(d))] += 1
    assert diam(h) == 2 and alpha(h) == residue(degs(h))
    assert alpha(g) == alpha(h) + 1 and residue(d) == residue(degs(h)) + 1
assert counts == {(2, 5): 4, (2, 6): 2}
for graph, u, leaves in [([36, 4, 107, 116, 40, 29, 12], 4, 3),
                         ([188, 40, 33, 163, 33, 95, 32, 9], 7, 4)]:
    n = len(graph)
    leaf_graph = graph[:] + [1 << u] * leaves
    leaf_graph[u] |= ((1 << leaves) - 1) << n
    h = delete(leaf_graph, u)
    assert degs(leaf_graph)[u] == max(degs(leaf_graph)) and diam(leaf_graph) == 4
    assert forest_num(leaf_graph) == forest_num(h)
    assert residue(degs(leaf_graph)) == residue(degs(h)) - 1
    available = [v for v in range(n) if v != u and not graph[u] >> v & 1]
    for size in range(len(available) + 1):
        for extra in combinations(available, size):
            candidate = graph[:]
            for v in extra:
                candidate[u] |= 1 << v
                candidate[v] |= 1 << u
            d = degs(candidate)
            if d[u] == max(d) and residue(d) == residue(degs(delete(candidate, u))):
                assert diam(candidate) == 2 and d[u] == n - 1
                assert forest_num(candidate) == forest_num(delete(candidate, u))


def alpha_exact(graph, omitted=()):
    @lru_cache(None)
    def solve(alive):
        if not alive:
            return 0
        component = alive & -alive
        frontier = component
        while frontier:
            bit = frontier & -frontier
            frontier ^= bit
            extra = graph[bit.bit_length() - 1] & alive & ~component
            frontier |= extra
            component |= extra
        if component != alive:
            return solve(component) + solve(alive ^ component)
        vertices = [v for v in range(len(graph)) if alive >> v & 1]
        vertex = max(vertices, key=lambda v: (graph[v] & alive).bit_count())
        rest = alive ^ (1 << vertex)
        return max(solve(rest), 1 + solve(rest & ~graph[vertex]))

    return solve(((1 << len(graph)) - 1) ^ sum(1 << v for v in omitted))


def switch(graph, old, new):
    result = graph[:]
    for a, b in old:
        assert result[a] >> b & 1
        result[a] ^= 1 << b
        result[b] ^= 1 << a
    for a, b in new:
        assert not result[a] >> b & 1
        result[a] |= 1 << b
        result[b] |= 1 << a
    assert degs(result) == degs(graph)
    return result


edges = [(i, i + 1) for i in range(14)]
end = 15
for portal in range(14):
    edges.extend(combinations([portal, *range(end, end + 4)], 2))
    end += 4
x, y, other = range(end, end + 3)
graph = from_edges(end + 3, edges + [(0, x), (14, y), (14, other)])
h = delete(graph, 0)
changed = delete(switch(graph, [(0, x), (14, y)], [(x, y), (0, 14)]), 0)
assert len(graph) == 74 and diam(graph) == 16 and max(degs(graph)) == degs(graph)[0] == 6
assert [(alpha_exact(g), residue(degs(g))) for g in (graph, h, changed)] == [
    (17, 16), (17, 16), (16, 16)
]
print('d16 switch: (alpha,R)', [(alpha_exact(g), residue(degs(g)))
                                for g in (graph, h, changed)])

edges = [(i, i + 1) for i in range(4)]
portal = 2
for start in range(5, 70, 5):
    edges.append((portal, start))
    edges.extend(combinations(range(start, start + 5), 2))
    portal = start
graph = from_edges(70, edges)
assert diam(graph) == 16 and dists(graph, 0)[4] == 4 and residue(degs(graph)) == 15
assert [alpha_exact(graph, s) for s in ((), (0,), (4,), (0, 4))] == [16, 15, 15, 15]
print('d16 joint omission: alpha values', [16, 15, 15, 15])
```
