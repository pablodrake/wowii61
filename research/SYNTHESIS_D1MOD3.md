# Synthesis: Reduction of WOWII Conjecture 61 to Two Subcases of d ≡ 1 (mod 3)

## Already Proved (Combining Codex + Claude Opus)
Let $G$ be a minimum-order counterexample to $f(G) \ge R(G) + \lceil \mathrm{diam}(G)/3 \rceil$ (with $n \ge 2$, connected).
We use the following proved residue lemmas (all standard / proved in `codex_report.md`):
- **(L1)** $R(G) \le \alpha(G)$ (Favaron–Mahéo–Saclé).
- **(L2)** Max-degree deletion: if $\deg_G(u) = \Delta(G)$, then $R(G) \le R(G - u)$.
- **(L3)** Disjoint union subadditivity: $R(\bigsqcup_i C_i) \le \sum_i R(C_i)$ (Amos–Davila–Pepper, Thm 15).
- **(L4)** Keeping $u$ in one component (Codex Inequality (1)): if $\deg_G(u) = \Delta(G)$ and $C_i$ are the components of $G - u$ with $G_i = G[V(C_i) \cup \{u\}]$, then
  $$R(G) \le R(G_i) + \sum_{j \ne i} R(C_j).$$
- **(L5)** Note: for any singleton component $C_j$, $f(C_j) = R(C_j) = 1$, and for any nontrivial component $C_j$, by minimality of $G$, $f(C_j) \ge R(C_j) + \lceil \mathrm{diam}(C_j)/3 \rceil$.

### Reduction Theorem (ALREADY PROVED!)
Take any diametral path $P = (p_0, p_1, \dots, p_d)$ and any maximum-degree vertex $u$ of $G$.
1. If $u$ does not separate $p_0$ and $p_d$ and $u \notin \{p_0, p_d\}$: the component $C_0$ of $G - u$ containing $p_0, p_d$ has $\mathrm{diam}(C_0) \ge d$, so $f(G) \ge f(C_0) + \sum_{j \ne 0} f(C_j) \ge R(C_0) + \lceil d/3 \rceil + \sum_{j \ne 0} R(C_j) \ge R(G) + \lceil d/3 \rceil$, contradiction!
2. If $u \in \{p_0, p_d\}$: $G - u$ has a component $C_0$ of diameter $\ge d - 1$. If $d \not\equiv 1 \pmod 3$, then $\lceil (d-1)/3 \rceil = \lceil d/3 \rceil$, contradiction!
3. If $u$ separates $p_0, p_d$ into components $C_x, C_y$ with arm lengths $a = \mathrm{dist}(p_0, u) \ge 1$ and $b = \mathrm{dist}(p_d, u) \ge 1$, $a + b = d$:
   - $\mathrm{diam}(C_x) \ge a - 1$ and $\mathrm{diam}(C_y) \ge b - 1$.
   - For $(a \bmod 3, b \bmod 3) \in \{(0,0), (0,2), (2,0), (1,2), (2,1), (2,2)\}$, we ALREADY have $\lceil (a-1)/3 \rceil + \lceil (b-1)/3 \rceil \ge \lceil d/3 \rceil$, contradiction!
   - For $(a \bmod 3, b \bmod 3) = (1, 1)$ (so $d \equiv 2 \pmod 3$):
     $G_x$ has $\mathrm{diam}(G_x) \ge a = 3q_1 + 1$ and $G_y$ has $\mathrm{diam}(G_y) \ge b = 3q_2 + 1$.
     By minimality, $f(G_x) \ge R(G_x) + q_1 + 1$ and $f(G_y) \ge R(G_y) + q_2 + 1$.
     - If $f(G_x) = f(C_x)$, then by (L4): $f(G) \ge f(C_x) + f(C_y) + \sum_{j \ne x,y} f(C_j) \ge R(G_x) + q_1 + 1 + R(C_y) + q_2 + \sum_{j \ne x,y} R(C_j) \ge R(G) + q_1 + q_2 + 1 = R(G) + \lceil d/3 \rceil$.
     - Symmetrically if $f(G_y) = f(C_y)$, done!
     - Otherwise $f(G_x) = f(C_x) + 1$ AND $f(G_y) = f(C_y) + 1$, so $C_x$ has a max forest $F_x$ with $F_x \cup \{u\}$ acyclic and $C_y$ has a max forest $F_y$ with $F_y \cup \{u\}$ acyclic. Uniting $F_x \cup F_y \cup \{u\}$ with max forests of all other components gives a forest of $G$ of size $\ge f(C_x) + f(C_y) + 1 + \sum_{j \ne x,y} f(C_j) \ge R(G) + q_1 + q_2 + 1 = R(G) + \lceil d/3 \rceil$!
   - **Wait: check edge case!** In the $(1,1)$ case, could $C_j$ ($j \ne x, y$) interfere with $u$? NO — we only add $u$ to $F_x \cup F_y$, wait: $u$ might have edges to $F_j$ ($j \ne x, y$)!
     - IMPORTANT CHECK: If $C_j$ is a **singleton**, $u$ has only ONE edge to $C_j$, so adding $C_j$ to $F_x \cup F_y \cup \{u\}$ just attaches a leaf to $u$ (STILL ACYCLIC!).
     - If $C_j$ is **nontrivial** ($\mathrm{diam}(C_j) \ge 1$), then by minimality $f(C_j) \ge R(C_j) + 1$ ALREADY! So we DON'T even need $u$ — just take $F_x \cup F_y \cup F_j \cup \dots$ (omitting $u$!) and $C_j$ ALREADY supplies the extra $+1$!!
     - **THAT CLOSES $(1,1)$ COMPLETELY WITH ZERO GAPS!!**

## THE ONLY TWO REMAINING SUBCASES IN THE ENTIRE CONJECTURE!
We must have **$d = 3q + 1 \ge 7$** (since $d = 1, 4$ are already proved in `codex_report.md`!), AND for EVERY diametral path $P = (p_0, \dots, p_d)$ and EVERY max-degree vertex $u$:
- Every component $C_j$ of $G - u$ not containing an endpoint of $P$ MUST be a **singleton** (otherwise $f(C_j) \ge R(C_j) + 1$ supplies the missing $+1$ immediately!).
- Furthermore, EITHER:
  - **Subcase (i) — Endpoint max-degree:** $u \in \{p_0, p_d\}$ (say $u = p_0$), AND $G - u$ has a unique nontrivial component $C_0$ of diameter $\ge d - 1 = 3q$ (plus possibly isolated leaves adjacent only to $u$), with $f(C_0) = R(C_0) + q$ and $f(G) = f(C_0) + \text{(#leaves)} = R(G) + q$ (meaning NO maximum forest of $C_0$ can add $u$!).
  - **Subcase (ii) — $(1, 0) \pmod 3$ cut vertex:** $u$ separates $p_0, p_d$ into $C_x, C_y$ with arm lengths $a = 3q_1 + 1$ and $b = 3q_2$ ($q_1 + q_2 = q$, $q_2 \ge 1$), ALL other components of $G - u$ are singletons, $f(G_x) = f(C_x) + 1$, AND **$f(G_y) = f(C_y)$** (no max forest of $C_y$ can add $u$)!
    - Note: $C_x$ has $f(C_x) = R(C_x) + q_1$, $C_y$ has $f(C_y) = R(C_y) + q_2$ (with $\mathrm{diam}(C_y) \ge 3q_2 - 1$), and $R(G) = R(G - u) = R(C_x) + R(C_y) + \text{(#singletons)}$.
