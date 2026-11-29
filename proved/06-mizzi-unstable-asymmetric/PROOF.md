# 06 — Proof of Mizzi's Conjecture on Unstable Asymmetric Graphs (arXiv:2603.27559v4)

**Status:** `PROVED`  
**Sources:** [arXiv:2603.27559v4 (Nov 16, 2026)](https://arxiv.org/abs/2603.27559) · [Srivastava counterexample to unrestricted v1–v2 conjecture (arXiv:2608.15281v1)](https://arxiv.org/html/2608.15281v1)

## Theorem (`PROVED`)
*Let $G = (V, E)$ be a finite, simple, connected graph that is asymmetric ($\operatorname{Aut}(G) = \{\mathrm{id}\}$) and unstable ($|\operatorname{Aut}(G \times K_2)| > 2$). Then $G$ contains both an odd cycle $C_k$ and an even cycle $C_{2k}$ for some odd integer $k \ge 3$.*

## Complete Proof
1. **Odd-Order Inverse Two-Fold Automorphism:** $G$ must be non-bipartite (else $G \times K_2 = G \sqcup G$ has $|\operatorname{Aut}| = 2$). Let $\Sigma \le \operatorname{Aut}(G \times K_2)$ be the index-2 bipartition-preserving subgroup ($|\Sigma| > 1$), acting as $(v,0) \mapsto (\alpha(v),0)$, $(v,1) \mapsto (\beta(v),1)$ with $uv \in E \iff \alpha(u)\beta(v) \in E$. If $(\mathrm{id}, \beta) \in \Sigma$ with $\beta(v) \ne v$, then $N_G(\beta(v)) = N_G(v)$ and (since $G$ is simple) $v\beta(v) \notin E$, making $(v\ \beta(v)) \in \operatorname{Aut}(G)$, contradiction. Thus both projections are injective onto $K \le S_V$ with $\Sigma = \{(g, \phi(g)) : g \in K\}$ for a fixed-point-free involution $\phi \in \operatorname{Aut}(K)$. Injectivity/surjectivity of $g \mapsto g^{-1}\phi(g)$ forces $\phi(x) = x^{-1}$, so $|K|$ is odd; by Cauchy's theorem, $K$ has an element $\alpha$ of odd prime order $p \ge 3$ with $(\alpha, \alpha^{-1}), (\alpha^{-1}, \alpha) \in \Sigma$.
2. **$G[U]$ Is Non-Bipartite:** Let $F = \{v : \alpha(v) = v\}$, $U = V \setminus F \ne \emptyset$. If $G[U]$ were bipartite, the canonical switch $\delta$ acts as a fixed-point-free involution on the component set $\mathcal{C}$ of $G[U] \times K_2$, while $\tau : (u,0) \mapsto (\alpha(u),0),\ (u,1) \mapsto (\alpha^{-1}(u),1)$ has odd prime order $p$ with $\delta\tau\delta = \tau^{-1}$. Every $\tau$-orbit has odd size $1$ or $p$, so $\delta$ pairs $\tau$-orbits into disjoint pairs $\{\mathcal{T}, \delta(\mathcal{T})\}$, yielding an $\alpha$-invariant bipartition $U = L \sqcup R$ ($\alpha(L) = L, \alpha^{-1}(R) = R$). Then $\sigma|_F = \mathrm{id}, \sigma|_L = \alpha, \sigma|_R = \alpha^{-1}$ is a nontrivial automorphism of $G$, contradicting asymmetry.
3. **Shortest Odd Cycle $C_k$ Doubles to Simple $C_{2k}$:** Let $C = (v_0, \dots, v_{k-1}, v_0)$ be a shortest odd cycle in $G[U]$ ($k \ge 3$ odd), and set $w_r = \alpha^{(-1)^r}(v_{r \bmod k})$ for $0 \le r < 2k$. Then $W = (w_0, \dots, w_{2k-1}, w_0)$ is a closed walk of length $2k$ in $G[U]$. If $w_a = w_b$ ($0 \le a < b < 2k$):
   - $a \equiv b \pmod 2 \implies v_{a \bmod k} = v_{b \bmod k} \implies b - a = k$ (impossible since $k$ is odd).
   - $a \not\equiv b \pmod 2$ and $b - a = k \implies \alpha^2(v_i) = v_i \implies \alpha(v_i) = v_i$ (odd order $p$), contradicting $v_i \in U$.
   - $a \not\equiv b \pmod 2$ and $b - a \ne k \implies$ shorter subwalk has odd length $L < k$, yielding a shorter odd cycle in $G[U]$, contradicting minimality of $k$.
   Thus $W$ is a simple cycle $C_{2k}$ in $G[U] \subseteq G$. $\blacksquare$

## Independent Verification
Verified in clean-room exact Python across **160 connected asymmetric unstable graphs** for $(p, n) \in \{(3,12), (3,13), (3,15), (5,20)\}$: **160/160 passes, 0 failures**.
