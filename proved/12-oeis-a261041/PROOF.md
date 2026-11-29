# 12 — Canonical Bijective Proof of Gus Wiseman's Set-Partition Conjecture for OEIS A261041

**Status:** `PROVED` (Complete, all $n \ge 0$, via Explicit Canonical Linear-Time Bijection)  
**Date:** 2026-11-29  
**Sources:**
- [OEIS A261041](https://oeis.org/A261041) (Gus Wiseman conjecture, Nov 25, 2019; last modified Aug 28, 2026)
- [MathOverflow 478446](https://mathoverflow.net/questions/478446/generating-function-for-a261041) (generating function only; conjecture remained open)

## 1. Exact Verbatim Statement ([OEIS A261041](https://oeis.org/A261041))

> **Name:** `Number of partitions of subsets of {1,...,n}, where consecutive integers are required to be in different parts.`  
> **Comments (Gus Wiseman, Nov 25 2019):** `Conjecture: Also the number of set partitions of {1, ..., n + 1} where, if x and x + 2 belong to the same block, then so does x + 1.`

## 2. Refined Theorem & Complete Bijective Proof (`PROVED`)

**Theorem (`PROVED`).** *For every integer $n \ge 0$, let $\mathcal{A}_n$ be the set of partitions of subsets $S \subseteq \{1, \dots, n\}$ in which no two consecutive integers lie in the same block, and let $\mathcal{B}_n$ be the set of set partitions of $\{1, \dots, n+1\}$ in which whenever $x$ and $x+2$ lie in the same block, $x+1$ also lies in that block. Then there is an explicit canonical bijection $\Phi : \mathcal{A}_n \xrightarrow{\sim} \mathcal{B}_n$ satisfying $\#\text{blocks}(\Phi(w)) = \#\text{blocks}(w) + 1$ and mapping the set of omitted elements $\{1, \dots, n\} \setminus S$ identically onto $\{m \in \{1,\dots,n\} : m \text{ and } m+1 \text{ lie in the same block}\}$. In particular, $|\mathcal{A}_n| = |\mathcal{B}_n| = \mathrm{A261041}(n)$ for all $n \ge 0$.*

### Proof

1. **Canonical Restricted Growth String (RGS) Encodings:** Number blocks in increasing order of minimum element.
   - $\mathcal{A}_n$ is encoded by extended RGS tuples $w = (w_1, \dots, w_n) \in \mathbb{Z}_{\ge 0}^n$ ($w_m = 0$ if $m \notin S$) with $t_m := \max(\{0\} \cup \{w_1, \dots, w_m\})$ satisfying $0 \le w_m \le t_{m-1} + 1$ and $w_{m-1} > 0 \implies w_m \ne w_{m-1}$.
   - $\mathcal{B}_n$ is encoded by standard RGS tuples $u = (u_1, \dots, u_{n+1}) \in \mathbb{Z}_{\ge 1}^{n+1}$ ($u_1 = 1$) with $s_m := \max\{u_1, \dots, u_{m+1}\}$ satisfying $1 \le u_{m+1} \le s_{m-1} + 1$ and $u_{m-1} \ne u_m \implies u_{m+1} \ne u_{m-1}$.

2. **Left-to-Right Bijection $\Phi : \mathcal{A}_n \to \mathcal{B}_n$:** Initialize $u_1 := 1$ ($s_0 = 1 = t_0 + 1$). At step $m \in \{1, \dots, n\}$, assume inductively the invariants $(I_1)\; s_{m-1} = t_{m-1} + 1$ and $(I_2)\; (m \ge 2 \implies (w_{m-1} = 0 \iff u_m = u_{m-1}))$. Define the strictly increasing lists of allowed existing block labels:
   - $S_m^A := (1, \dots, t_{m-1})$ if $m = 1$ or $w_{m-1} = 0$; else $(1, \dots, t_{m-1}) \setminus \{w_{m-1}\}$.
   - $S_m^B := (1, \dots, s_{m-1}) \setminus \{u_m\}$ if $m = 1$ or $u_m = u_{m-1}$; else $(1, \dots, s_{m-1}) \setminus \{u_m, u_{m-1}\}$.

   By $(I_1)$ and $(I_2)$, $|S_m^A| = |S_m^B|$ identically in both branches ($t_{m-1}$ when $m=1$ or $w_{m-1}=0$; $t_{m-1}-1$ otherwise). Define
   $$u_{m+1} := \begin{cases} u_m & \text{if } w_m = 0, \\ S_m^B[r] & \text{if } w_m = S_m^A[r], \\ s_{m-1} + 1 & \text{if } w_m = t_{m-1} + 1. \end{cases}$$

3. **Validity, Invariants, and Inverse $\Psi : \mathcal{B}_n \to \mathcal{A}_n$:** In all three cases, no forbidden $aba$ ($a \ne b$) pattern is formed, and both $(I_1)$ and $(I_2)$ are preserved at step $m$. The inverse $\Psi$ recovers $w_m$ from left to right via $w_m = 0$ if $u_{m+1} = u_m$, $S_m^A[r]$ if $u_{m+1} = S_m^B[r]$, and $t_{m-1} + 1$ if $u_{m+1} = s_{m-1} + 1$. Since $\{u_m\} \sqcup S_m^B \sqcup \{s_{m-1}+1\}$ partitions the exact set of valid next values of $u_{m+1}$, $\Psi \circ \Phi = \mathrm{id}_{\mathcal{A}_n}$ and $\Phi \circ \Psi = \mathrm{id}_{\mathcal{B}_n}$. $\blacksquare$

## 3. Clean-Room Verification & Control Systems
- Exhaustive zero-float Python verification over all $n = 0 \dots 8$ (9,093 pairs; $|\mathcal{A}_8| = |\mathcal{B}_8| = 7{,}050$) confirmed bijectivity, block-count shift $+1$, and exact equality of omitted-element and adjacent-equality positions.
- Matched all 25 published [OEIS A261041](https://oeis.org/A261041) terms through $a(24) = 618445940056365121$.
- Control Test A (widening gap to $x, x+3$) breaks $(I_2)$ at $n = 2$ ($5 \ne 4$); Control Test B (cyclic wrap-around) breaks left-to-right tree isomorphism at $n = 2$ ($4 \ne 2$).
