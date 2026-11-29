# ABC / IUT Wave 14 — Lean 4 Formalization of IUT III Cor. 3.12, Scholze–Stix Collapse & Post-IUT Bridge Obstructions

**Date:** 2026-11-29  
**Primary Sources:**
- S. Mochizuki, *Inter-universal Teichmüller Theory III* ([PRIMS 2021](https://ems.press/journals/prims/articles/201527))
- P. Scholze & J. Stix, *Why abc is still a conjecture* (2018, [PDF](https://www.math.uni-bonn.de/people/scholze/WhyABCisStillaConjecture.pdf))
- K. Joshi, *Arithmetic Teichmüller Spaces* ([arXiv:2403.10430](https://arxiv.org/pdf/2403.10430), [Final Report arXiv:2505.10568](https://arxiv.org/html/2505.10568v1))
- P. Scholze & W. Sawin, [MathOverflow #467696](https://mathoverflow.net/questions/467696/global-character-of-abc-szpiro-inequalities) & [MO #468079](https://mathoverflow.net/questions/468079/is-there-a-mistake-in-mochizukis-proof-of-theorem-1-10-in-iutt-iv)
- A. Buium, *Arithmetic Differential Equations* ([Intro PDF](https://www.math.unm.edu/~buium/equationsintro.pdf))

## 1. Pure Lean 4 Formalization of IUT III Cor. 3.12 & Scholze–Stix (14 Zero-`sorry` Pure `Init` Theorems)
- `six_mul_thetaSum`, `theta_pilot_strictly_exceeds_q_pilot` (`PROVED`): exact quadratic weight sum $6\sum_{j=1}^{\ell^*} j^2 = \ell^*(\ell^*+1)(2\ell^*+1)$ and strict distortion $\mu(\ell^*) > 1$ for $\ell^* \ge 2$.
- `scholze_stix_collapse_ring_gluing`, `scholze_stix_collapse_no_height_bound` (`PROVED`): Branch A — respecting ring/valuation-module isomorphism forces $\kappa\mu = 1$ and $h_R = h_L$, collapsing `LogVolumeComparison` to $0 \le R$.
- `scholze_stix_uncoupled_indeterminacy`, `scholze_stix_uncoupled_no_height_bound` (`PROVED`): Branch B — breaking ring identification without extra rigidity allows $h_R = \kappa\mu h_L$ for arbitrarily large $h_L$.
- `iut_bridge_implies_szpiro_abc`, `iut_bridge_margin_sharpness` (`CONDITIONAL` / `PROVED`): minimal missing bridge (`LogVolumeComparison` + $h_R \le \lambda h_L$ + $\kappa\mu > \lambda$) implies $h_L \le \frac{1}{\kappa\mu - \lambda} R$ sharply.
- `frobenius_control_refutes_iut_bridge` (`PROVED`): inseparable $\mathbb{F}_p[t]$ family $(1+t^2)^{p^k} = 1+t^{2p^k}$ achieves $q_k = 2p^k/3 \to \infty$ (reaching $686/3$ at $p=7, k=3$).

## 2. Post-IUT Repair Audit & Obstruction Formalization (13 Zero-`sorry` Lean 4.36.0 + Mathlib Theorems)
- **Joshi Arithmetic Teichmüller Spaces (`REFUTED` as local-sum bridge):** Formalized `sawin_balanced_local_abc_no_go` ($(p^n, p^n+1, 2p^n+1)$ has $v_p(abc) = n \to \infty$ while $c/a \to 2$) and `product_formula_twisted_local_collapse`.
- **Buium $p$-Derivations (`PROVED` locally / `REFUTED` globally via $p$-Wronskian):** Formalized `buiumDeriv_val_exact` ($v_p(\delta_p(n)) = v_p(n) - 1$ for all $p \mid n$), `buiumWronskian_formula_and_nonzero`, `buiumWronskian_archimedean_collapse` ($abc \mid p W_p(a,b)$ identically for odd $p$ with archimedean cofactor $\ge b - a$ growing as $c^{p-2}$), and `buiumDeriv_noncommutative`.
- **Conditional Global Frey–Szpiro Bridge (`CONDITIONAL`):** Formalized `modified_szpiro_bridge_implies_effective_abc` ($((c_4(E_{a,b,c}))^3)^q \le K \cdot \operatorname{rad}(abc)^{6q+r} \implies 1728^q c^{6q} \le K \cdot \operatorname{rad}(abc)^{6q+r}$).
