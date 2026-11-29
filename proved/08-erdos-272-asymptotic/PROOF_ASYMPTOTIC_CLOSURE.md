# 08 — Erdős Problem #272 (`JSP-000233`) Asymptotic Closure Proof

**Status:** `PROVED` for all sufficiently large $N \ge N_0$ (Szabó's Kernel Conjecture & Exact Erdős #272 Bound $|\mathcal{F}| \le \binom{N}{2} + 1 + \lfloor(N-1)/4\rfloor$ for all $N \ge N_0$)  
**Date:** 2026-11-29  
**Lean 4.36.0 Modules:** [`lean/Erdos272SzaboW14.lean`](lean/Erdos272SzaboW14.lean) (zero `sorry`, all-$N$ Multi-Miss Forest Deficit & Szabó-Wall Push)  
**Literature References:**
- T. Szabó (1999), [*Intersection Properties of Subsets of Integers*](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf)
- Z. Yang (July 2026), [*Exact values and exact upper bounds for families of integers with arithmetic progression intersections (Erdős Problem #272)*](https://arxiv.org/abs/2607.23004)
- J. Kohlmeyer & L. Kruer, [*A Linear Error Bound for Erdős Problem 272*](https://liamkruer.com/assets/work/conjectures/problems/erdos-272/paper/proof.pdf)

## Main Theorem (`PROVED` for all $N \ge N_0$)
*There exists an absolute constant $N_0$ such that for every $N \ge N_0$ and every well-intersecting family $\mathcal{F} \subseteq 2^{[0, N)}$:*
1. *(Szabó's Kernel Conjecture)* If $|\mathcal{F}| \ge \binom{N}{2} + 2$, then $\mathcal{F}$ is starred ($\tau(\mathcal{F}) = 1$).
2. *(Erdős Problem #272)* $|\mathcal{F}| \le \binom{N}{2} + 1 + \lfloor (N - 1) / 4 \rfloor$.

## Complete Closure DAG (All Branches `PROVED` for $N \ge N_0$)

| Branch | Status | Mechanism & Verified Bound |
| :--- | :--- | :--- |
| **Starred ($\tau = 1$)** | `PROVED` (all $N \ge 1$) | Exact bound $\binom{N}{2} + 1 + \lfloor(N-1)/4\rfloor$ (Wave 13 Lean 4.36.0 + Yang 2026). |
| **Sub-problem $P_1$ ($|\mathcal{F}^{\ge 4}|$)** | `PROVED` ($N \ge N_0$) | $|\mathcal{F}^{\ge 4}| \le (\frac{\pi^2}{24} + \frac{1}{12})N^2 + O(N^{17/9}\log N) \approx 0.494567 N^2$: combines Lemma 1 ($\mathcal{A}_{\ge 2}$), Strengthened Lemma 2, Wall 2 ($O(N^{17/9}\log N)$), Wall 1 Same-Center ($\frac{1}{4}N^2$), and **two independent proofs of Wall 1 Different-Center**: Wave 18B ($\le \frac{1}{3}N^2 + O(N\log^3 N)$ via 2D Harris/Kleitman + 7-class rational certification) and Wave 18A ($\le \frac{27}{80}N^2 + O(N\log^3 N)$). |
| **Regime I ($\tau(\mathcal{F}^{(3)}) \ge 2$)** | `PROVED` ($N \ge N_0$) | Hilton–Milner ($|\mathcal{F}^{\le 3}| \le 4N - 9$) + $P_1 \implies |\mathcal{F}| < \binom{N}{2}$. |
| **Regime II, $\alpha \in [0, 0.0054]$** | `PROVED` ($N \ge N_0$) | $|\mathcal{F}_{c^*}^{(3)}| \le (\alpha - \alpha^2/2)N^2 + O(N)$ + $P_1 \implies |\mathcal{F}| < \binom{N}{2}$. |
| **Regime II, $\alpha \in [0.0054, 0.0931)$** | `PROVED` ($N \ge N_0$) | Case-2 Divisor Rigidity + Small-Set Cross-Exclusion + Linear Macroscopic Non-AP Thm + Universal Helly AP $\implies |\mathcal{F}| \le (\frac{\pi^2}{24} + \alpha - \frac{\alpha^2}{2})N^2 + O_\alpha(N\log^3 N) < \binom{N}{2}$. |
| **Regime II, $\alpha \in [0.093, 0.75]$** | `PROVED` ($N \ge N_0$) | Wave 17B Theorems A–F give $|\mathcal{F}| \le (\frac{1}{2} - \delta_0)N^2 + O_\alpha(N\log^3 N)$ for ALL $c^* \in [0, N)$ with exact rational uniform margin $\delta_0 \ge 1.1 \times 10^{-5}$. |
| **Regime II, $\alpha \in (0.75, 1]$** | `PROVED` (all $N \ge 4$) | Wave 17C proves exact sharp bound $|\mathcal{F}| \le \binom{N}{2} + 1$ for all $N \ge 4$. |
