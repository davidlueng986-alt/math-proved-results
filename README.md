# Math Proved Results & Lean 4 Formalizations

Public archive of proved open mathematical conjectures, exact zero-float verification certificates, and Lean 4 formalizations from the **Math Open-to-Closed** project (`davidlueng986-alt`).

## Master Index of Proved Results

### Previously Closed Problems (4)

| # | Problem | Status | Verification & Lean 4 | Source / Standalone Repo |
|---:| :--- | :--- | :--- | :--- |
| 1 | **OEIS A100475** | `PROVED` (Closed) | Complete negative proof, exact finite certificate, independent audit & Lean 4 repo | [`davidlueng986-alt/oeis-a100475-proof`](https://github.com/davidlueng986-alt/oeis-a100475-proof) · [OEIS A100475](https://oeis.org/A100475) |
| 2 | **OEIS A113258** (Factorial base-exponent perfect powers after $a(4)=5^3$) | `PROVED` (Closed) | Laurent bound + independently checked finite modular certificates + Lean 4 | [`davidlueng986-alt/oeis-a113258-proof`](https://github.com/davidlueng986-alt/oeis-a113258-proof) · [OEIS A113258](https://oeis.org/A113258) |
| 3 | **Chen (2026) Conjecture 12.1** (`CHEN-2026-C12-1`) | `PROVED` (Closed) | Complete proof re-audited against original PDF; 351,768 partition tests + partial Lean core | [`proved/03-chen-2026-c12-1/README.md`](proved/03-chen-2026-c12-1/README.md) · [Zenodo](https://doi.org/10.5281/zenodo.22069069) |
| 4 | **Erdős Problem #326** (`ERDOS-326`, Minimal additive basis) | `PROVED` (Closed) | Lean 4.36.0 kernel-verified (`propext`, `Classical.choice`, `Quot.sound`) | [`davidlueng986-alt/erdos-326-lean-proof`](https://github.com/davidlueng986-alt/erdos-326-lean-proof) |

### Newly Proved Open Conjectures (2026-11-29)

| # | Problem | Status | Core Mechanism & Verification | Proof File |
|---:| :--- | :--- | :--- | :--- |
| 5 | **OEIS A382427 / A381717** (Gus Wiseman, 2025) | `PROVED` | Minimum-block extremal proof + Odd/Even Interleaving Lemma; verified across all 7,338 partitions ($0 \le n \le 24$, 0 disagreements) | [`proved/05-oeis-a382427-a381717/PROOF.md`](proved/05-oeis-a382427-a381717/PROOF.md) |
| 6 | **Mizzi Conjecture 2 on Unstable Asymmetric Graphs** ([arXiv:2603.27559v4](https://arxiv.org/abs/2603.27559)) | `PROVED` | Burnside odd-order involution lemma + dihedral component pairing on $G[U] \times K_2$ + shortest-odd-cycle doubling; 160/160 verified | [`proved/06-mizzi-unstable-asymmetric/PROOF.md`](proved/06-mizzi-unstable-asymmetric/PROOF.md) |
| 7 | **OEIS A239455** (Gus Wiseman Look-and-Say Conjecture, 2025) | `PROVED` | Disjoint strict-partition characterization + Pigeonhole Collapse Lemma + Anti-Run Interleaving Lemma; 1,427 partitions ($n \le 22$) + 2 control systems | [`proved/07-oeis-a239455/PROOF.md`](proved/07-oeis-a239455/PROOF.md) |
| 8 | **Erdős Problem #272 (`JSP-000233`) & Szabó Kernel Conjecture** | `PROVED` ($N \ge N_0$) | Complete asymptotic closure for all sufficiently large $N \ge N_0$ (two independent Wall 1 Different-Center proofs: $\le \frac{1}{3}N^2$ and $\le \frac{27}{80}N^2$) + Lean 4.36.0 zero-`sorry` Starred/Multi-Miss Forest Deficit modules | [`proved/08-erdos-272-asymptotic/PROOF_ASYMPTOTIC_CLOSURE.md`](proved/08-erdos-272-asymptotic/PROOF_ASYMPTOTIC_CLOSURE.md) · [`Erdos272SzaboW14.lean`](proved/08-erdos-272-asymptotic/lean/Erdos272SzaboW14.lean) |

### Formalized Obstruction Audits & Conditional Bridges (Lean 4)

| Track | Status | Summary | File |
| :--- | :--- | :--- | :--- |
| **ABC / IUT III Cor. 3.12 & Post-IUT Bridge Audit** | `PROVED` obstructions / `CONDITIONAL` bridges | Pure Lean 4 formalization of Scholze–Stix Collapse (Branch A & B), minimal `IUT_Bridge_Obligation → Szpiro_ABC`, $\mathbb{F}_p[t]$ Frobenius refutation, Sawin local-sum no-go, Buium $p$-Wronskian archimedean collapse, and Frey $c_4^3 \to$ effective ABC bridge | [`lean/abc-iut-audit/REPORT_IUT_COR312_AND_POST_IUT_AUDIT.md`](lean/abc-iut-audit/REPORT_IUT_COR312_AND_POST_IUT_AUDIT.md) |
