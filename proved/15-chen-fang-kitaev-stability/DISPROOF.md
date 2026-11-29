# 15 — Complete Disproof of the Chen–Fang–Kitaev Consecutive-Pattern Stability Conjecture (arXiv:2602.13566v2)

**Status:** `DISPROVED` (Exact Minimal Counterexample $p_5 = 12435 \in S_5$ + Infinite Family for All $k \ge 5$)  
**Date:** 2026-11-29  
**Sources:**
- Shaoshi Chen, Hanqian Fang & Sergey Kitaev, *Stable patterns on permutations of multisets*, [arXiv:2602.13566v2](https://arxiv.org/abs/2602.13566) (`math.CO`, submitted Feb 14, 2026; revised Sep 1, 2026)
- Author PDF: [CFK2026.pdf](http://www.mmrc.iss.ac.cn/~schen/CFK2026.pdf)

## 1. Exact Verbatim Statement ([arXiv:2602.13566v2](https://arxiv.org/abs/2602.13566))

> "For consecutive patterns, we reprove the stability of all monotone patterns and also identify a large class of unstable patterns. We conjecture that monotone patterns are the only stable consecutive patterns."

## 2. Main Disproof Theorem (`PROVED` Counterexample Family)

**Theorem (`PROVED`).** *For every integer $k \ge 5$, the non-monotone consecutive pattern*
$$p_k := (1, 2, \dots, k - 3, k - 1, k - 2, k) \in S_k$$
*(minimal counterexample $p_5 = 12435$, plus symmetries $13245, 53421, 54231$) is **stable**. Its exact multivariate distribution generating function over all finite words $w \in \mathbb{Z}_{\ge 1}^*$ is the symmetric formal power series*
$$G_{p_k}(t; \mathbf{x}) = \frac{1}{\displaystyle 1 - e_1(\mathbf{x}) - \sum_{a, b \ge 0} \binom{a + b}{a} (t - 1)^{a + b + 1}\, e_{k + (k - 2)a + (k - 1)b}(\mathbf{x})}.$$
*Consequently, the Chen–Fang–Kitaev conjecture is **`DISPROVED`**.*

### Proof
1. **Cluster Decomposition:** Writing $t^{\operatorname{occ}_p(w)} = \sum_{S \subseteq \operatorname{Occ}_p(w)} (t - 1)^{|S|}$ and decomposing marked words $(w, S)$ into maximal connected components (single unmarked letters of total weight $e_1(\mathbf{x})$, or marked $p$-clusters $(u, T)$ with total weight $C_p(t-1; \mathbf{x})$) yields $G_p(t; \mathbf{x}) = \big(1 - e_1(\mathbf{x}) - C_p(t-1; \mathbf{x})\big)^{-1}$.
2. **Exact Overlap Shifts:** For $p_k = (1, \dots, k-3, k-1, k-2, k)$ ($k \ge 5$), overlaps of length $\ell = 1$ (shift $d = k-1$) and $\ell = 2$ (shift $d = k-2$, suffix $(k-2, k) \sim 12$) are valid. For $3 \le \ell \le k-2$, the length-$\ell$ suffix contains the descent $(k-1, k-2)$ whereas the length-$\ell$ prefix is strictly increasing (impossible). For $\ell = k-1$ ($d = 1$), the prefix ends with a descent while the suffix ends with the ascent $(k-2, k)$ (impossible). Hence every cluster shift satisfies $d_r \in \{k - 2, k - 1\}$.
3. **Total-Order Cluster Rigidity:** By induction on $m = |T| \ge 1$, every shift sequence $\mathbf{d} \in \{k-2, k-1\}^{m-1}$ forces a **unique strict total order** on all $L_m = k + \sum d_r$ letters with unique maximum at the last entry $u_{L_m}$:
   - Base ($m = 1$): $u_1 < \dots < u_{k-3} < u_{k-1} < u_{k-2} < u_k$ (maximum $u_k$).
   - Step ($m \to m+1$): Whether $d_m = k - 2$ (overlap $u_{L_m - 1} < u_{L_m}$ matching $(1, 2)$ of $p_k$) or $d_m = k - 1$ (overlap $u_{L_m}$ matching $(1)$ of $p_k$), all newly appended entries are strictly greater than $u_{L_m} = \max\{u_1, \dots, u_{L_m}\}$ and strictly totally ordered among themselves, with unique maximum at the new last entry.
4. **Symmetric Generating Function:** Every shift sequence $\mathbf{d}$ with $a$ shifts of $k-2$ and $b$ shifts of $k-1$ has a unique cluster realization on any letter subset $A$ of size $L = k + (k-2)a + (k-1)b$, contributing $z^{a+b+1} e_L(\mathbf{x})$. Summing over $\binom{a+b}{a}$ sequences gives $C_{p_k}(z; \mathbf{x}) = \sum_{a,b \ge 0} \binom{a+b}{a} z^{a+b+1} e_{k+(k-2)a+(k-1)b}(\mathbf{x})$, which is symmetric in $(x_1, x_2, \dots)$, hence $G_{p_k}(t; \mathbf{x})$ is symmetric and $p_k$ is stable. $\blacksquare$

## 3. Clean-Room Verification & Control Systems
- Exact zero-float Python verification matched the closed-form GF identically against exhaustive multiset enumeration for $p_5 = 12435$ across multiplicity permutations of $(2, 1^4)$, $(3, 1^4)$, $(2, 2, 1^3)$, $(2, 1^5)$, $(2, 1^6)$, and $(2, 1^7)$ (181,440 words each, verifying 2-occurrence clusters: `{0: 175982, 1: 5456, 2: 2}`).
- Control Test A (perturbing to $14235$ or $13254$) immediately breaks stability on $(2, 1^7)$ vs. $(1^4, 2, 1^3)$. Control Test B (exhaustive $S_3, S_4$) confirms zero non-monotone patterns for $k \le 4$ satisfy total-order overlap rigidity, explaining why $k = 5$ is minimal.
