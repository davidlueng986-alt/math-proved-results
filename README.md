# Math Proved Results & Lean 4 Formalizations

Public archive strictly limited to **completely proved whole-question resolutions** (zero remaining finite gaps or open tails), exact zero-float verification certificates, and Lean 4 formalizations (`davidlueng986-alt`). Partial results, asymptotic-only closures, and obstruction audits (including ABC/IUT and Erdős #272) remain in the private research repository `math-open-to-closed`.

## Master Index of Completely Proved Whole Questions (10)

### Previously Closed Problems (4)

| # | Problem | Status | Verification & Lean 4 | Source / Standalone Repo |
|---:| :--- | :--- | :--- | :--- |
| 1 | **OEIS A100475** | `PROVED` (Complete) | Complete negative proof, exact finite certificate, independent audit & Lean 4 repo | [`davidlueng986-alt/oeis-a100475-proof`](https://github.com/davidlueng986-alt/oeis-a100475-proof) · [OEIS A100475](https://oeis.org/A100475) |
| 2 | **OEIS A113258** (Factorial base-exponent perfect powers after $a(4)=5^3$) | `PROVED` (Complete) | Laurent bound + independently checked finite modular certificates + Lean 4 | [`davidlueng986-alt/oeis-a113258-proof`](https://github.com/davidlueng986-alt/oeis-a113258-proof) · [OEIS A113258](https://oeis.org/A113258) |
| 3 | **Chen (2026) Conjecture 12.1** (`CHEN-2026-C12-1`) | `PROVED` (Complete) | Complete proof re-audited against original PDF; 351,768 partition tests + partial Lean core | [`proved/03-chen-2026-c12-1/README.md`](proved/03-chen-2026-c12-1/README.md) · [Zenodo](https://doi.org/10.5281/zenodo.22069069) |
| 4 | **Erdős Problem #326** (`ERDOS-326`, Minimal additive basis) | `PROVED` (Complete) | Lean 4.36.0 kernel-verified (`propext`, `Classical.choice`, `Quot.sound`) | [`davidlueng986-alt/erdos-326-lean-proof`](https://github.com/davidlueng986-alt/erdos-326-lean-proof) |

### Newly Proved Whole-Question Conjectures (6, 2026-11-29)

| # | Problem | Status | Core Mechanism & Verification | Proof File |
|---:| :--- | :--- | :--- | :--- |
| 5 | **OEIS A382427 / A381717** (Gus Wiseman, 2025) | `PROVED` (Complete, all $n \ge 0$) | Minimum-block extremal proof + Odd/Even Interleaving Lemma; verified across all 7,338 partitions ($0 \le n \le 24$, 0 disagreements) | [`proved/05-oeis-a382427-a381717/PROOF.md`](proved/05-oeis-a382427-a381717/PROOF.md) |
| 6 | **Mizzi Conjecture 2 on Unstable Asymmetric Graphs** ([arXiv:2603.27559v4](https://arxiv.org/abs/2603.27559)) | `PROVED` (Complete, all finite connected simple graphs) | Burnside odd-order involution lemma + dihedral component pairing on $G[U] \times K_2$ + shortest-odd-cycle doubling; 160/160 verified | [`proved/06-mizzi-unstable-asymmetric/PROOF.md`](proved/06-mizzi-unstable-asymmetric/PROOF.md) |
| 7 | **OEIS A239455** (Gus Wiseman Look-and-Say Conjecture, 2025) | `PROVED` (Complete, all $n \ge 1$) | Disjoint strict-partition characterization + Pigeonhole Collapse Lemma + Anti-Run Interleaving Lemma; 1,427 partitions ($n \le 22$) + 2 control systems | [`proved/07-oeis-a239455/PROOF.md`](proved/07-oeis-a239455/PROOF.md) |
| 8 | **OEIS A048625** (Harvey P. Dale Pisot $P(4,6)$ Linear Recurrence, 2021) | `PROVED` (Complete, all $n \ge 0$) | Exact quadratic-defect recurrence $D_n = D_{n-3} - D_{n-2}$ + strict root-free contraction $2|D_n| < u_{n-2}$; verified $0 \le n \le 2000$ + 3 control tests | [`proved/08-oeis-a048625/PROOF.md`](proved/08-oeis-a048625/PROOF.md) |
| 9 | **OEIS A018917** (Generalized Pisot $T(3,5)$ — Barker, Zumkeller & Berselli) | `PROVED` (Complete, all $n \ge 0$) | Padovan Casorati recurrence $C_n = -C_{n-1} + C_{n-3}$ + exact integer SOS Lyapunov form $Q(x,y,z)$; verified $0 \le n \le 2000$ + 2 control tests | [`proved/09-oeis-a018917/PROOF.md`](proved/09-oeis-a018917/PROOF.md) |
| 10 | **OEIS A381265** (Wouter Meeussen 3D Solid Partition Conjecture, 2025) | `PROVED` (Complete, all $n \ge 0$) | 3D Ferrers $S_3$ orbit decomposition + inclusion–exclusion + self-contained LGV determinant proof; verified $n = 0 \dots 14$, OEIS $n = 3 \dots 20$, + 2 control tests | [`proved/10-oeis-a381265/PROOF.md`](proved/10-oeis-a381265/PROOF.md) |
