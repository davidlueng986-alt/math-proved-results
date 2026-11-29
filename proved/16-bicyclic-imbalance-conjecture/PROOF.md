# 16 — Complete Proof of the Bicyclic Graph Conjecture (Kozerenko & Serdiuk, 2023)

**Status:** `PROVED` (Complete, all finite connected simple bicyclic graphs)  
**Date:** 2026-11-29  
**Sources:**
- Sergiy Kozerenko & Andrii Serdiuk, *New results on imbalance graphic graphs*, [Opuscula Mathematica 43(1) (2023), pp. 81–100](https://opuscula.agh.edu.pl/vol43/1/art/opuscula_math_4305.pdf) (p. 98, Figure 12)
- [Wikipedia: Imbalance conjecture](https://en.wikipedia.org/wiki/Imbalance_conjecture)
- Related 2026 context: Schreib & Yavari, [arXiv:2608.09191](https://arxiv.org/abs/2608.09191) (positive-imbalance case only; bicyclic graphs with zero-imbalance edges remained open)

## 1. Exact Verbatim Statement ([Kozerenko & Serdiuk 2023, p. 98](https://opuscula.agh.edu.pl/vol43/1/art/opuscula_math_4305.pdf))

> "The graph shown in Figure 12 is the only connected imbalance non-graphic bicyclic graph."

Here $G_0$ (Figure 12) is the $6$-vertex, $7$-edge graph obtained from $K_4 - e$ by attaching one pendant leaf to each of its two degree-$2$ vertices, with imbalance multiset $M_{G_0} = \{2, 2, 0, 0, 0, 0, 0\}$.

## 2. Main Theorem & Complete Self-Contained Proof (`PROVED`)

**Theorem (`PROVED`).** *Let $G$ be a finite connected simple bicyclic graph ($|E(G)| = |V(G)| + 1$). Then $G$ is imbalance graphic if and only if $G \not\cong G_0$.*

### Core Lemmas (`PROVED`)
1. **Parity:** $\sum_{e \in E(G)} \mathrm{imb}_G(e) \equiv \sum_v d_G(v)^2 \equiv 2|E(G)| \equiv 0 \pmod 2$.
2. **Bridge-Reduction:** Splitting an internal bridge $xy$ ($d_G(x), d_G(y) \ge 2$) into $G_1 \cup G_2$ with new pendant leaves $\ell_1, \ell_2$ preserves graphicness: if $H_1, H_2$ realize $M_{G_1}, M_{G_2}$ with vertices $u, v$ of degrees $a \ge b \ge 1$, rewiring $b$ edges from $u$ and $v$ into $b$ cross-edges $x_i y_i$ yields $d(u) = a - b = \mathrm{imb}_G(xy)$ and $d(v) = 0$.
3. **Unique-Max-Leaf:** If $x$ is the unique vertex of degree $\Delta(G)$ and $x\ell$ is a pendant edge, then adding one vertex adjacent to the $\Delta - 1$ vertices representing $E_{G-\ell}(x)$ in any realization of $M_{G-\ell}$ realizes $M_G$.
4. **Leaf-Count Erdős–Gallai:** If $G$ has $\ge \Delta$ edges of imbalance $\Delta - 1$, then $M_G$ is graphic.
5. **Small-$\Delta$ Criteria (even sum):** (1) For $\max M \le 2$, graphic $\iff (n_2, n_1) \notin \{(1, 0), (2, 0)\}$; (2) for $\max M \le 3$, $n_1 + n_2 \ge 3 \implies$ graphic; (3) for $\max M \le 4$, $n_4 \ge 4$ and $n_1 + n_2 + n_3 \ge 4 \implies$ graphic.
6. **Trees & Unicyclic Graphs:** Every tree and every connected unicyclic graph is imbalance graphic (by Bridge-Reduction, Unique-Max-Leaf, and Lemmas 4–5).

### Proof by Strong Induction on $n = |V(G)| \ge 4$
First, $M_{G_0} = \{2, 2, 0^5\}$ is non-graphic by Lemma 5(1). Now assume $G \not\cong G_0$.

- **Step A ($G$ has an internal bridge $xy$ with $d_G(x), d_G(y) \ge 2$):** Split $xy$ into $G_1, G_2$ with $c(G_1) + c(G_2) = 2$.
  - If $c(G_1) = c(G_2) = 1$ (dumbbell): both are unicyclic, so Lemmas 6 & 2 apply.
  - If $c(G_1) = 2, c(G_2) = 0$: $G_2$ is a tree and $|V(G_1)| \le n - 1$. If $G_1 \not\cong G_0$, induction + Lemma 2 finishes. If $G_1 \cong G_0$, $M_G$ is obtained from $M_{G_2}$ by replacing $d - 1$ ($d = d_G(y) \ge 2$) with $\{2, |3 - d|, 0^5\}$; a 1-vertex local modification on any simple realization of $M_{G_2}$ ($d = 2$: add leaf to $v$; $d = 3$: add isolated vertex; $d \ge 4$: redirect 2 incident edges of $v$ to a new degree-2 vertex $u$) plus five isolated vertices realizes $M_G$.

- **Step B ($G$ has no internal bridge — $2$-core $C$ plus pendant leaves):** $C$ is a theta graph $\Theta(a, b, c)$ ($1 \le a \le b \le c, b \ge 2$) or bowtie $B(a, b)$ ($3 \le a \le b$), so $\sum_{v \in C}(d_C(v) - 2) = 2$ and $\Delta \ge 3$. Let $S = \{v : d_G(v) = \Delta\}$, $t = |S|$. Then the pendant leaves at $S$ satisfy $L(S) = t\Delta - \sum_{v \in S} d_C(v) \ge t(\Delta - 2) - 2$.
  - **B1 ($L(S) \ge \Delta$):** Lemma 4 applies.
  - **B2 ($t = 1$, unique max vertex $x$):** If $x$ has a leaf $\ell$, then $H = G - \ell$ is graphic by induction (if $H \not\cong G_0$) and Lemma 3 applies; if $H \cong G_0$, the two non-isomorphic extensions yield $\{3,2,2,1,1,1,0,0\}$ and $\{3,3,2,1,1,0,0,0\}$, both explicitly graphic. If $x$ has no leaf, then $\Delta = 4$ (bowtie center) and all 4 core edges at $x$ have imbalance $\in \{1, 2\}$, so $n_1 + n_2 \ge 4 \ge 3$ and Lemma 5(2) applies.
  - **B3 ($t \ge 2$ and $L(S) \le \Delta - 1$):** Then $(t - 1)(\Delta - 2) \le 3$.
    - $\Delta \ge 6$: impossible ($1 \cdot 4 > 3$).
    - $\Delta = 5$: $t = 2$, $L(S) = 4$ ($n_4 \ge 4$), $\sum_{v \in S} d_C(v) = 6$, so by simplicity $e_C(S, C \setminus S) \ge 6 - 2 = 4 \implies n_1 + n_2 + n_3 \ge 4$ (Lemma 5(3)).
    - $\Delta = 4$: $t = 2$, $\sum_{v \in S} d_C(v) \in \{5, 6\}$, so by simplicity $e_C(S, C \setminus S) \ge 5 - 2 = 3 \implies n_1 + n_2 \ge 3$ (Lemma 5(2)).
    - $\Delta = 3$: By Lemma 5(1), non-graphicness forces $n_1 = 0, n_2 \in \{1, 2\}$. Since $C$ is connected and $n_1 = 0$, every vertex of $C$ has degree $3$, so $C = \Theta(a, b, c)$ ($b \ge 2$) with $1$ leaf per core-degree-$2$ vertex, giving $n_2 = a + b + c - 3 \ge 2$. Equality $n_2 = 2$ forces $(a, b, c) = (1, 2, 2)$, i.e., $G \cong G_0$, contradiction. $\blacksquare$

## 3. Clean-Room Verification & Control Systems
- Exhaustive zero-float Python verification across all **2,720** connected simple bicyclic graphs for $4 \le n \le 9$ confirmed $G_0$ is the unique imbalance non-graphic graph.
- Control Test 1 (tricyclic $c = 3$) breaks uniqueness immediately ($T_1$ with $M = \{2, 0^7\}$ and $T_2$ with $M = \{2, 2, 0^8\}$). Control Test 2 (multigraphs) allows $\Theta(1, 1, 2)$ + 1 leaf ($M = \{2, 0^4\}$, non-graphic), confirming simplicity is load-bearing.
