# 05 — Proof of Gus Wiseman's OEIS A382427 / A381717 Conjecture (2025)

**Status:** `PROVED`  
**Sources:** [User:Gus Wiseman, OEIS Wiki](https://oeis.org/wiki/User:Gus_Wiseman) · [OEIS A381994](https://oeis.org/A381994) · [OEIS A383097](https://oeis.org/A383097/internal)

## Theorem (`PROVED`)
*Let $\lambda$ be any finite multiset of positive integers (in particular, any integer partition of $n \ge 0$). Then $\lambda$ can be partitioned into nonempty constant blocks with pairwise distinct block-sums **(P)** if and only if $\lambda$ admits a permutation whose maximal constant runs have pairwise distinct run-sums **(Q)**.*

## Proof
- **Base case ($\lambda = \emptyset$):** Both (P) and (Q) hold vacuously.
- **(Q) $\implies$ (P):** The maximal constant runs of a valid permutation form a constant-block partition with pairwise distinct block-sums.
- **Odd/Even Interleaving Lemma:** A collection of $k \ge 1$ blocks with multiplicities $b_x$ ($r_x = k - b_x$) admits a linear ordering with no adjacent equal values iff $b_x \le \lceil k/2 \rceil$ (equivalently $b_x \le r_x + 1$) for all $x$. Placing grouped blocks (largest multiplicity first) into odd positions $1, 3, \dots$ then even positions $2, 4, \dots$ achieves this cleanly.
- **(P) $\implies$ (Q):** Choose a valid constant-block partition $\mathcal{B}$ minimizing the total number of blocks $k = |\mathcal{B}|$. Suppose $b_x \ge r_x + 2$ for some part value $x$ (multiplicity $m_x$, other block-sum set $S_{\neq x}$ of size $r_x$).
  - If $r_x = 0$, merging all $b_x \ge 2$ blocks into one block of size $m_x$ strictly reduces $k$, contradiction.
  - If $r_x \ge 1$, then $b_x \ge 3$. Consider $T_0 = \{m_x x\}$ and $T_a = \{ax, (m_x - a)x\}$ for $1 \le a \le \lfloor(m_x - 1)/2\rfloor$. Every $T_a$ must intersect $S_{\neq x}$ (else replacing the $b_x \ge 3$ blocks of value $x$ by those $1$ or $2$ blocks gives $\le r_x + 2 \le k - 1 < k$ blocks, contradicting minimality). Because $x > 0$, the $\lfloor(m_x + 1)/2\rfloor$ sets $T_a$ are pairwise disjoint, so $r_x \ge \lfloor(m_x + 1)/2\rfloor$. Meanwhile, distinct block-sums force distinct positive block sizes $c_1 < \dots < c_{b_x}$, so $m_x \ge b_x(b_x + 1)/2 \ge 2b_x$ (for $b_x \ge 3$), giving $r_x \ge b_x$, contradicting $b_x \ge r_x + 2$.
- Hence $b_x \le r_x + 1$ for all $x$; applying the Odd/Even Interleaving Lemma yields a permutation with pairwise distinct run-sums. $\blacksquare$

## Exact Zero-Float Verification
- Verified exhaustively across all **7,338** integer partitions for $0 \le n \le 24$ (**6,404** pass both, **934** fail both, **0** disagreements).
- Control-System Sanity Test (equal block-sums): fails at $n = 8$, $\lambda = (2,1,1,1,1,1,1)$, confirming $m_x \ge b_x(b_x+1)/2$ is strictly load-bearing.
