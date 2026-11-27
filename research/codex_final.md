# Written on the Wall II Conjecture 61 at diameter seven

For every finite connected simple graph of diameter seven,
\[
f(G)\ge R(G)+3.
\]
In particular, neither of the two subcases in `SYNTHESIS_D1MOD3.md` can yield a counterexample at diameter seven. The proof below settles both of them at that diameter. It also reduces diameter ten to the separator split \((1,9)\) in which the short endpoint is the only singleton component. The full conjecture remains open in this argument.

Here \(f\) is the maximum order of an induced forest, \(R\) is the Havel–Hakimi residue, and \(\alpha\) is the independence number. The conjecture asks for \(f(G)\ge R(G)+\lceil\operatorname{diam}(G)/3\rceil\). [Written on the Wall II, Conjecture 61](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf)

The proof uses \(R\le\alpha\), residue monotonicity under maximum-degree deletion, subadditivity of residue over disjoint unions, and Inequality (1) from `codex_report.md`. That report also supplies the bounds at diameters four and eight. [Favaron–Mahéo–Saclée, *On the residue of a graph*](https://doi.org/10.1002/jgt.3190150107) · [Amos–Davila–Pepper, *On the k-residue of disjoint unions of graphs with applications to k-independence*](https://doi.org/10.1016/j.disc.2013.12.013)

## Two facts about independent sets and switches

**Adding path vertices.** If \(I\) is independent and \(S\) consists of vertices outside \(I\) at pairwise distance at least three, then \(I\cup S\) induces a forest. The elements of \(S\) are nonadjacent and no vertex of \(I\) has two neighbors in \(S\). Thus all components are stars or singletons. In particular, on a geodesic of length \(d\), take a vertex outside \(I\) from each edge at indices \((0,1),(4,5),\ldots\) that fits on the path. This gives
\[
f(G)\ge \alpha(G)+\left\lceil d/4\right\rceil
\]
for connected \(G\), including singletons. A second fact used below is that for two nonadjacent vertices outside \(I\), their union with \(I\) contains a cycle exactly when they have at least two common neighbors in \(I\). Every such cycle must alternate between the two vertices and two vertices of \(I\).

**Two distant vertices in every maximum independent set.** Suppose \(s,t\) belong to every maximum independent set of a graph \(H\), each has a neighbor, and their distance is at least four, allowing infinite distance. Then \(R(H)<\alpha(H)\).

Suppose instead that \(R(H)=\alpha(H)=A\). Successively delete maximum-degree vertices while edges remain. At every deletion of a maximum-degree vertex \(v\) from a current graph \(K\),
\[
A=R(K)\le R(K-v)\le\alpha(K-v)\le\alpha(K)=A.
\]
Hence all maximum independent sets of each graph in the process are maximum in \(H\). Both \(s\) and \(t\) survive throughout. Consider the first deletion that isolates either of them, say \(s\). In the graph \(K\) just before this deletion, \(s\) is a leaf at the maximum-degree vertex \(v\), and \(t\) still has a neighbor \(w\). Vertex deletion cannot shorten their distance, so \(sv,tw\) can be switched to \(st,vw\), preserving all degrees. Call the resulting graph \(K'\).

For every independent set \(J\) in \(K'-v\), if \(t\notin J\), the set is independent in \(K\) and avoids \(t\). If \(t\in J\), then \(s\notin J\) because of the new edge \(st\). Replace \(t\) by \(s\) to obtain an independent set of \(K-v\) avoiding \(t\). This works because \(s\) is isolated in \(K-v\) and the only edge of \(K-v\) removed by the switch was \(tw\). Therefore \(\alpha(K'-v)\le A-1\), contradicting \(A=R(K)=R(K')\le R(K'-v)\le\alpha(K'-v)\).

## Reduction at diameter seven

Let \(G\) have minimum order among counterexamples of diameter seven, fix a diametral path \(p_0,\ldots,p_7\), and choose a maximum-degree vertex \(u\). The path bound and \(R\le\alpha\) give \(R(G)=\alpha(G)\) and \(f(G)=\alpha(G)+2\). Write \(C_i\) for the components of \(G-u\). Maximum-degree deletion and residue subadditivity give
\[
R(G)\le R(G-u)\le\sum_i R(C_i)\le\sum_i\alpha(C_i)=\alpha(G-u)\le\alpha(G).
\]
Thus all inequalities are equalities, including \(R(C_i)=\alpha(C_i)\) for every component.

If both endpoints survive in the same component, that component has diameter at least seven. At diameter seven, minimality gives a forest with at least three vertices beyond the component residue. At diameter eight, Section 4 of `codex_report.md` gives the same bound. At diameter at least nine, the path bound suffices. Joining this forest to maximum independent sets in the other components contradicts \(f(G)=\alpha(G)+2\).

If \(u\) separates the endpoints, write \(a=\operatorname{dist}_G(p_0,u)\) and \(b=\operatorname{dist}_G(u,p_7)\), and call the endpoint components \(C_x,C_y\). Orient the path so that \((a,b)\) is \((2,5)\), \((4,3)\), or \((1,6)\). The two components have diameters at least \(a-1,b-1\). In the \((2,5)\) split, the first component gives one extra vertex over its residue. The second gives two, by the diameter-four result in `codex_report.md` at diameter four and the path bound at larger diameters. Thus this split is impossible.

In the \((4,3)\) and \((1,6)\) splits the path bound already gives two extra vertices in total, so every other component is a singleton. In the \((1,6)\) split \(C_x=\{p_0\}\) as well, since an edge in \(C_x\) would give a third extra vertex. Let \(G_x=G[V(C_x)\cup\{u\}]\) and similarly define \(G_y\). In the \((4,3)\) split, \(G_x\) has diameter at least four and strictly fewer vertices than \(G\), so \(f(G_x)\ge R(G_x)+2\). This uses the known diameter-four bound, minimality at diameter seven, and the path bound at every other diameter at least five. If \(f(G_x)=f(C_x)\), Inequality (1) from `codex_report.md` and the extra vertex in \(C_y\) give \(f(G)\ge R(G)+3\). Thus \(f(G_x)=f(C_x)+1\). This equality also holds in the \((1,6)\) split because \(G_x\) is an edge. If \(f(G_y)=f(C_y)+1\), maximum forests on both sides can be chosen so that each extends by \(u\). Their union with \(u\) and the singleton components is an induced forest, because a cycle through \(u\) lies entirely on a single side and the singletons attach as leaves. This gives the third extra vertex. Consequently \(f(G_y)=f(C_y)\).

## Subcase (i). A maximum-degree endpoint

Take \(u=p_0\). The component \(C\) containing \(p_1,\ldots,p_7\) has diameter at least six and contributes at least two vertices beyond its independence number. Every other component must be a singleton, since a component with an edge would give a third extra vertex. Such a singleton would be a leaf at \(u\) at distance eight from \(p_7\), so \(C=G-u\) is connected.

Let \(I\) be any maximum independent set of \(C\), hence of \(G\). If \(p_3\notin I\), add \(u,p_3\) and a vertex outside \(I\) from the edge \(p_6p_7\). These three vertices are at pairwise distance at least three. If \(p_7\notin I\), add \(u,p_7\) and a vertex outside \(I\) from the edge \(p_3p_4\), again at pairwise distance at least three. Both constructions contradict \(f(G)=\alpha(G)+2\). Thus every maximum independent set of \(C\) contains \(p_3,p_7\). They are nonisolated and at distance at least four in \(C\), so the switch lemma gives \(R(C)<\alpha(C)\), a contradiction.

## Subcase (ii). A maximum-degree separator

### Arms of lengths four and three

Here \(u=p_4\), \(z=p_3\in C_x\) and \(y=p_7\in C_y\). Write \(A_x=\alpha(C_x)\), \(A_y=\alpha(C_y)\), and let \(m\) count the singleton components. The forest numbers of \(C_x,C_y\) are \(A_x+1,A_y+1\), respectively. Every maximum independent set of \(C_x\) contains \(p_0\) or \(z\), since they have distance three and adding both otherwise gives two extra vertices. Every maximum independent set of \(C_y\) contains \(y\). Indeed, if one omits \(y\), it can add both \(u\) and \(y\) at distance three in \(G_y\), contradicting \(f(G_y)=f(C_y)=A_y+1\).

Choose \(w=p_6\), a neighbor of \(y\), and switch \(uz,yw\) to \(uw,zy\). The edge \(uw\) was absent because its endpoints have distance two on the diametral path. The edge \(zy\) was absent because its endpoints are in distinct components of \(G-u\). The switch preserves all degrees. Delete \(u\) from the resulting graph to obtain \(H\). Then
\[
\alpha(G)=R(G)\le R(H)\le\alpha(H).
\]
On the \(C_y\) vertices, deleting \(yw\) leaves independence number \(A_y\). In fact, an independent set there that avoids \(y\) has size at most \(A_y-1\), and deleting \(y\) from one that contains it gives the same bound on the remaining vertices. The \(C_x\) vertices still induce \(C_x\), and the only edge between the two sides is \(zy\). Hence \(\alpha(H)\le A_x+A_y+m=\alpha(G)\), so equality holds throughout. Every maximum independent set of \(H\) contains \(y\), omits \(z\) and therefore contains \(p_0\). The vertices \(p_0\) and \(y\) have distance at least four in \(H\), since any path between them must cross \(zy\). Both have neighbors, since \(p_0p_1\) and \(zy\) are edges. The switch lemma contradicts \(R(H)=\alpha(H)\).

### Arms of lengths one and six

Use notation \(x=p_0\) and \(r_i=p_{i+1}\) for \(0\le i\le6\), so \(r_0=u\), \(r_6=y=p_7\) and \(x\) is a leaf at \(u\). Write \(A_y=\alpha(C_y)\) and \(m\) for the number of singleton components besides \(\{x\}\). Then \(\alpha(G)=A_y+m+1\) and \(f(G_y)=f(C_y)=A_y+2\).

Two properties hold for maximum independent sets \(I\) of \(C_y\).

1. If \(r_3\notin I\), then \(y\in I\). Otherwise \(u,r_3,y\) have pairwise distances at least three and can all be added to \(I\) in \(G_y\).
2. If \(r_3\notin I\), then \(r_3\) has at least two neighbors in \(I\). By the first property, \(y\in I\), so \(r_5\notin I\). If \(r_3,r_5\) had at most one common neighbor in \(I\), then \(I\cup\{r_3,r_5\}\) would be a forest. Vertex \(u\) has distance at least three from both of them, so its neighbors in \(I\) are isolated in this forest. Adding \(u\) would give a forest of order \(A_y+3\), a contradiction.

Switch \(ux,r_3r_4\) to \(ur_4,xr_3\). These new edges were absent by the geodesic and the leaf property. Delete \(u\), which still has maximum degree after the switch, and call the graph \(H\). Any independent set \(J\) of \(H\) omitting \(r_3\) is independent in \(G-u\). If \(r_3\in J\), then \(x\notin J\), and replacing \(r_3\) by \(x\) gives an independent set in \(G-u\) of the same size. Thus \(\alpha(H)\le\alpha(G)\). Also \(R(H)\ge R(G)=\alpha(G)\), so \(R(H)=\alpha(H)=\alpha(G)\).

Suppose a maximum independent set \(J\) of \(H\) contains \(r_3\). After replacing \(r_3\) by \(x\), its restriction to \(C_y\) is a maximum independent set omitting \(r_3\). In the original \(C_y\), at most one of its vertices can be adjacent to \(r_3\), since \(r_3r_4\) was the only edge removed within \(C_y\). This contradicts property 2. Therefore every maximum independent set of \(H\) omits \(r_3\), contains the now available leaf \(x\), and contains \(y\) by property 1. The distance from \(x\) to \(y\) in \(H\) is at least four, allowing infinite distance, since \(x\) is attached at \(r_3\) and the switch only deleted an edge within \(C_y\). The edge \(r_5y\) survived, so \(y\) is nonisolated. The switch lemma again contradicts \(R(H)=\alpha(H)\).

This exhausts the diameter-seven cases.

## Further exclusions at diameter ten

Suppose a diameter-ten counterexample satisfies the reduction in `SYNTHESIS_D1MOD3.md`. The path bound gives \(f(G)=\alpha(G)+3\) and \(R(G)=\alpha(G)\). The equality chain used at diameter seven again gives \(R(G-u)=\alpha(G-u)=\alpha(G)\) and \(R(C_i)=\alpha(C_i)\) for every component.

The following observation makes the switches in this section easier to track. In a current graph \(K\) with \(R(K)=\alpha(K)=A\), suppose \(l\) is a leaf at a maximum-degree vertex \(v\) and \(h\) is a nonisolated vertex at distance at least four from \(l\), allowing infinite distance. Switch \(lv,hw\) to \(lh,vw\), using any neighbor \(w\) of \(h\), and delete \(v\). Write \(H\) for the result. The map in the proof of the switch lemma sends each independent set of \(H\) to one of the same size in \(K-v\) avoiding \(h\), by replacing \(h\) with \(l\) when needed. Thus \(R(H)=\alpha(H)=A\) and the images of maximum independent sets of \(H\) are maximum in \(K\). If every maximum independent set of \(K\) omitting \(h\) has at least two neighbors of \(h\), then no maximum independent set of \(H\) can contain \(h\). Its image would have at most one neighbor of \(h\) in \(K\), namely \(w\). In that situation the map leaves each maximum independent set unchanged and \(l\) belongs to all of them, since it is a leaf at \(h\). These conclusions also apply when the condition about neighbors holds in an earlier graph in a sequence of maximum-degree deletions, since maximum independent sets preserve size and the intermediate graphs are induced subgraphs.

### A maximum-degree endpoint

Let \(u=p_0\) and \(C=G-u\), which is connected by the same leaf argument as at diameter seven and the endpoint reduction. Set
\[
s=p_3,\qquad j=p_6,\qquad k=p_7,\qquad t=p_{10}.
\]
Every maximum independent set \(I\) of \(C\) contains a pair from \(\{\{s,k\},\{s,t\},\{j,t\}\}\). To see this, if \(s,t\) are both omitted then one can add \(u,s,t\) and a vertex outside \(I\) from the edge \(p_6p_7\). If \(s\) is omitted and \(t\) included then \(p_9\) is omitted. Unless \(j\) is included, one can add \(u,s,j,p_9\). If \(s\) is included and \(t\) omitted then \(p_4\) is omitted. Unless \(k\) is included, one can add \(u,p_4,k,t\). The four additions in each case are at pairwise distance at least three and would violate \(f(G)=\alpha(G)+3\).

Every maximum independent set of \(C\) omitting \(t\) has at least two neighbors of \(t\). Such a set contains \(s,k\), so \(p_4,p_8\) are absent. Add \(u,p_4,p_8,t\). The only pair closer than three is \(p_8,t\), which must have at least two common neighbors in the independent set to prevent a forest. Likewise every maximum independent set omitting \(s\) has at least two neighbors of \(s\). Such a set contains \(j,t\), so \(p_5\) is absent. Add \(u,s,p_5\) and a vertex outside the set from \(p_8p_9\). The only pair closer than three is \(s,p_5\), again requiring two common neighbors.

Starting in \(C\), delete maximum-degree vertices until the first deletion that would isolate any surviving vertex among \(s,j,k,t\). Such a step must occur because each maximum independent set during the process contains a listed pair, whose vertices start nonisolated. Let \(l\) be the vertex about to become isolated and \(v\) its last neighbor, the vertex about to be deleted. Use the following choices of target \(h\).

| Leaf \(l\) | Target \(h\) | Pair required by omission of \(h\) |
|---|---|---|
| \(s\) | \(t\) | \(s,k\) |
| \(j\) | \(t\) | \(s,k\) |
| \(k\) | \(s\) | \(j,t\) |
| \(t\) | \(s\) | \(j,t\) |

If the target was deleted earlier, the required pair is already in every maximum independent set of the current graph. Both vertices are nonisolated by choice of the step, and their distance is at least four, contradicting the switch lemma. Otherwise the target is nonisolated, and its distance from \(l\) is at least four. Apply the leaf switch and delete \(v\). If \(l=j\), the image of any maximum independent set must contain \(k\). But \(k\) either was deleted earlier or is \(v\), since \(jk\) is an original edge and \(j\) is now a leaf. The map cannot restore \(k\). The case \(l=k\) has the same contradiction with \(j\).

If \(l=s\) or \(l=t\), the condition of two neighbors for the omitted target ensures the map leaves every maximum independent set unchanged. The corresponding pair in the table is therefore present in every maximum independent set of \(H\). The vertex other than \(l\) in that pair is at original distance four from \(l\) and three from the target. It stays nonisolated because deleting \(v\) and removing the edge at the target do not touch it. Its distance to the relocated leaf is at least four because it is reached from the target by at least three edges. The switch lemma applied to \(H\) again contradicts equality of residue and independence number.

### Separator with arms of lengths four and six

The reduction gives \(f(C_x)=\alpha(C_x)+1\), \(f(C_y)=\alpha(C_y)+2\) and \(f(G_y)=f(C_y)\). In \(C_x\) take the pair of endpoints \(p_0,p_3\) of the length-three subpath. Every maximum independent set of \(C_x\) meets the pair. Moreover, if it omits either endpoint then the other belongs to the set and the path vertex at distance two from the omitted endpoint lies outside the set. Adding that vertex and the omitted endpoint would give two extra vertices unless they have at least two common neighbors in the set.

In \(G_y\) label the length-six arm \(r_0=u,r_1,\ldots,r_6\). In \(C_y\) take the pair \(r_3,r_6\). Every maximum independent set of \(C_y\) meets this pair, since otherwise it could add \(u,r_3,r_6\). If \(r_3\) is absent, then \(r_6\) is present and \(r_5\) absent. Adding \(u,r_3,r_5\) gives a forest unless the last two have at least two common neighbors in the set. If \(r_6\) is absent, then \(r_3\) is present and \(r_4\) absent. Use \(u,r_4,r_6\) for the same conclusion about \(r_6\).

Start maximum-degree deletions in \(G-u\), and stop just before the first deletion that would isolate a surviving vertex \(l\) from either pair. Such a step exists because every maximum independent set throughout the process meets both pairs, and their vertices are initially nonisolated. Choose a surviving vertex \(h\) from the other pair as the target, which exists because maximum independent sets still meet both pairs. The graph still has the sides disconnected, so the leaf switch is legal. By the two-neighbor conditions, every maximum independent set after the switch and deletion contains \(l\) and omits \(h\), without any change under the map. The other vertex \(b\) in the target pair must then occur in every maximum independent set of the new graph. It is nonisolated, having survived the deletion on the opposite side and the removal of an edge at \(h\), at distance three from \(b\). The relocated leaf \(l\) has distance at least four from \(b\), measured via \(h\). The switch lemma gives the contradiction.

### Separator with arms of lengths seven and three

Here \(u=p_7\), \(z=p_6\) and \(y=p_{10}\). As in the diameter-seven split with arms four and three, \(y\) belongs to every maximum independent set of \(C_y\), since adding \(u,y\) would give two extras over \(\alpha(C_y)\) and \(f(G_y)=f(C_y)=\alpha(C_y)+1\). Switch \(uz,yp_9\) to \(up_9,zy\) and delete \(u\) to obtain \(H\). The same independence-number calculation applies as for arms four and three. Deleting \(yp_9\) does not increase \(\alpha(C_y)\), and every maximum independent set of \(H\) contains \(y\) and omits \(z\). The switch and maximum-degree deletion give \(R(H)=\alpha(H)=\alpha(G)\).

Set \(s=p_0\), \(c=p_3\). Since \(f(C_x)=\alpha(C_x)+2\), every maximum independent set of \(H\) contains \(s\) or \(c\). Otherwise its restriction to \(C_x\) could add \(s,c,z\) at pairwise distance at least three. If such a set omits \(s\), it contains \(c\), so \(p_2\) is outside. In \(C_x\), adding \(s,p_2,z\) to the restricted set would give three extra vertices unless \(s,p_2\) have at least two common neighbors in that set. Thus every maximum independent set of \(H\) omitting \(s\) has at least two neighbors of \(s\).

Run maximum-degree deletions in \(H\) until the first one that would isolate a surviving vertex among \(y,s,c\). Such a step exists because every maximum independent set continues to contain \(y\) and one of \(s,c\). If the new leaf is \(s\) or \(c\), use \(y\) as the target. The switch map gives a maximum independent set omitting the forced vertex \(y\), a contradiction. These switches are legal because \(s,c\) are at distance at least four from \(y\), via the bridge \(zy\). If the new leaf is \(y\) and \(s\) has already been deleted, \(y,c\) are both forced and nonisolated before this deletion, contrary to the switch lemma. Otherwise switch the leaf \(y\) to target \(s\). The two-neighbor condition for omission of \(s\) ensures all maximum independent sets after the switch and deletion contain \(y,c\). The vertex \(c\) remains nonisolated, since its original distance from \(y\) is at least four and its distance from \(s\) is three. The relocated leaf \(y\) is now at distance at least four from \(c\) via \(s\), so the switch lemma rules out this last possibility.

### Separator with arms of lengths one and nine and at least two leaves at \(u\)

Label the long arm \(r_0=u,r_1,\ldots,r_9\), and put \(s=r_3\), \(c=r_6\), \(t=r_9\). The reduction gives \(f(G_y)=f(C_y)=\alpha(C_y)+3\). Every maximum independent set of \(C_y\) meets \(\{s,c,t\}\), since otherwise it could add \(u,s,c,t\). A maximum independent set containing \(c\) and omitting \(s\) has at least two neighbors of \(s\). Indeed, \(r_5\) is absent, and adding \(u,s,r_5\) and a vertex outside the set from the edge \(r_8r_9\) gives four extra vertices unless \(s,r_5\) have at least two common neighbors in the set. Likewise, if the set contains \(c\) and omits \(t\), then \(r_7\) is absent. Adding \(u,r_7,t\) and a vertex outside the set from the edge \(r_3r_4\) shows that \(t\) has at least two neighbors in the set.

Let \(x_1,x_2\) be distinct leaves at \(u\), including the short endpoint. Perform the two switches
\[
ux_1,sr_4\longmapsto ur_4,x_1s,
\qquad
ux_2,tr_8\longmapsto ur_8,x_2t,
\]
and delete \(u\) to obtain \(H\). The switches preserve all degrees, so \(R(H)\ge R(G)=\alpha(G)\). Map every independent set of \(H\) to one of the same size in \(G-u\) by replacing \(s,t\), if present, by \(x_1,x_2\), respectively. The two leaves are isolated in \(G-u\), and every edge of \(G-u\) removed by a switch had an endpoint at \(s\) or \(t\), so the map is valid. Therefore \(R(H)=\alpha(H)=\alpha(G)\). The image of each maximum independent set restricts to a maximum independent set of \(C_y\) omitting \(s,t\), hence containing \(c\). The two-neighbor conditions show that a maximum independent set of \(H\) cannot contain either \(s\) or \(t\). If it contained one, its image would have at most one neighbor of that vertex, since the only original edge removed at that vertex was the one used in its switch. Consequently \(x_1,x_2\) belong to every maximum independent set of \(H\). They are nonisolated and at distance at least eight, allowing infinite distance, since their attachment vertices \(s,t\) are at least six apart and the switches only delete edges within \(C_y\). The switch lemma yields the contradiction.

These diameter-ten extensions leave only the separator split \((1,9)\) with one leaf at \(u\), under the reduction. At larger diameters the path bound can also leave \(R<\alpha\) in a hypothetical counterexample. The equality-based switch argument here does not resolve those remaining cases.
