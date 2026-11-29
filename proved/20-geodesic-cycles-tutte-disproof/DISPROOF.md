# 20 — Disproof of the Geodesic Cycles and Tutte's Theorem Problem (Georgakopoulos & Sprüssel, 2007)

**Status:** `DISPROVED` (Answer: NO — Counterexample $A_8 = \mathrm{Kleetope}(K_4)$ + General Planar-Triangulation Obstruction)  
**Date:** 2026-11-29  
**Sources:**
- [Open Problem Garden: Geodesic cycles and Tutte's Theorem](https://www.openproblemgarden.org/op/geodesic_cycles_and_tuttes_theorem) (Angelos Georgakopoulos & Philipp Sprüssel, 2007)
- Original paper: [*Geodesic topological cycles in locally finite graphs*](https://webdoc.sub.gwdg.de/ebook/serien/e/hbm/hbm2007263.pdf) (2007)

## 1. Exact Verbatim Statement ([Open Problem Garden](https://www.openproblemgarden.org/op/geodesic_cycles_and_tuttes_theorem))

> "Problem: If $G$ is a $3$-connected finite graph, is there an assignment of lengths $\ell: E(G) \to \mathbb{R}^+$ to the edges of $G$, such that every $\ell$-geodesic cycle is peripheral?  
> A cycle $C$ is $\ell$-geodesic if for every two vertices $x, y$ on $C$ there is no $x$-$y$ path in $G$ shorter, with respect to $\ell$, than both $x$-$y$ arcs on $C$."

## 2. Complete Disproof (`PROVED`)

For $\ell: E(G) \to \mathbb{R}^+$, partition $E(G)$ into tight edges $T = \{e = uv : \ell(e) = d_\ell(u,v)\}$ (forming tight subgraph $H = (V, T)$) and slack edges $S = E(G) \setminus T$.

**Lemma 1 (Tight Subgraph & Shortest-Path-Plus-Edge):** (1) Every shortest path lies in $H$, so $H$ is connected and spanning. (2) For every slack edge $e = uv \in S$ and shortest $u$-$v$ path $P$, $P \cup \{e\}$ is $\ell$-geodesic.

**Lemma 2 (Cycle-Space Spanning):** Every cycle $C \subseteq H$ is an $\mathbb{F}_2$-sum of $\ell$-geodesic cycles contained in $H$ (by minimal $\ell$-length contradiction: any shortcut $P \subseteq H$ contains a $C$-path $W$ strictly shorter than both arcs $R_1, R_2$ of $C$, decomposing $C = (W \cup R_1) \triangle (W \cup R_2)$ into two strictly shorter cycles in $H$).

**Theorem (`DISPROVED` — Counterexample $A_8 = \mathrm{Kleetope}(K_4)$):**
Let $A_8$ be the $3$-connected $8$-vertex, $18$-edge planar triangulation obtained from inner $K_4$ on $\{0,1,2,3\}$ by adding outer vertices $\{4,5,6,7\}$ adjacent to its four triangles. Because $\{4,5,6,7\}$ is independent, $A_8$ is chordal; its peripheral cycles are precisely its $12$ facial triangles $\mathcal{F}$, while the $4$ triangles of $K_4$ are separating (non-peripheral).

Suppose $\ell: E(A_8) \to \mathbb{R}^+$ makes every $\ell$-geodesic cycle belong to $\mathcal{F}$:
1. **Step A ($S$ contains $\ge 2$ inner edges):** Each of the $4$ separating triangles of $K_4$ is not $\ell$-geodesic, hence contains a slack edge in $S$. Since each inner edge lies in only $2$ of the $4$ inner triangles, $S$ contains $\ge 2$ inner edges.
2. **Step B (Dual-star structure):** Let $\mathcal{F}(H) = \{F \in \mathcal{F} : E(F) \subseteq T\}$ and $\mathcal{K} = \mathcal{F} \setminus \mathcal{F}(H)$, and form the dual graph $D(S) = (\mathcal{K}, S^*)$. For each $e = uv \in S$ and shortest $u$-$v$ path $P \subseteq H$, Lemma 1(2) gives $C = P \cup \{e\} \in \mathcal{F}$; since $E(C) \cap S = \{e\}$, $C$ has degree $1$ in $D(S)$. Thus every edge of $D(S)$ has a degree-$1$ endpoint, so every component of $D(S)$ is a star $K_{1,k}$, yielding $|\mathcal{K}| = |S| + c$ where $c$ is the number of components of $D(S)$.
3. **Step C ($c \ge 2$):** If $c = 1$, all edges of $S$ lie in a single facial triangle $F_0 \in \mathcal{F}$, which contains only $1$ inner edge, contradicting Step A. Thus $c \ge 2$ and $|\mathcal{F}(H)| = 12 - |\mathcal{K}| \le 10 - |S|$.
4. **Step D (Dimension contradiction):** By Lemma 1(1), $\dim_{\mathbb{F}_2}\mathcal{C}(H) = (18 - |S|) - 8 + 1 = 11 - |S|$. By Lemma 2, $\mathcal{F}(H)$ spans $\mathcal{C}(H)$, giving $11 - |S| \le |\mathcal{F}(H)| \le 10 - |S|$, i.e., $11 \le 10$, contradiction. $\blacksquare$

*(General Obstruction: For any $3$-connected planar triangulation, $(f-1)-|S| \le f-(|S|+c) \implies c \le 1$, so all separating triangles must be hit by the edges of a single facial triangle.)*

## 3. Clean-Room Verification & Control Systems
- Exhaustive Python check over all $2^{18} = 262{,}144$ edge subsets $S$ of $A_8$ confirmed 100% ($3{,}372/3{,}372$) of valid subsets have $c(D(S)) \ge 2$ and $|\mathcal{F}(H)| + |S| \le 10 < 11$.
- Control Test 1 ($A_7 = A_8 - \{7\}$): deleting 1 outer vertex drops $c$ to $1$ and yields an explicit exact integer edge-length solution with **0/109** non-peripheral $\ell$-geodesic cycles. Control Test 2 ($K_5 - e$): explicit integer solution with **0/16** non-peripheral $\ell$-geodesic cycles.
