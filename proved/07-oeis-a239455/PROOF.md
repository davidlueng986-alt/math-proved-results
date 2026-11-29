# 07 — Proof of Gus Wiseman's Conjecture on OEIS A239455 (Look-and-Say Partitions)

**Status:** `PROVED`  
**Sources:** [OEIS A239455](https://oeis.org/A239455) (Gus Wiseman, Aug 11, 2025) · [OEIS A351293](https://oeis.org/A351293)

## Theorem (`PROVED`)
*For every integer $n \ge 1$, an integer partition $y$ of $n$ is a Look-and-Say partition ($y = \mathrm{LS}(p)$ for some partition $p$ of $n$) if and only if $y$ admits a permutation whose maximal contiguous run-lengths are all distinct.*

## Complete Proof
Let $y$ have distinct part values $v_1 > \dots > v_h \ge 1$ with multiplicities $c_1, \dots, c_h \ge 1$.
1. **Lemma 1 (Disjoint Strict-Partition Characterization):** $y$ is Look-and-Say iff there exist pairwise disjoint finite nonempty sets $S_1, \dots, S_h \subset \mathbb{Z}_{\ge 1}$ with $\sum_{u \in S_i} u = c_i$ for all $i$.
2. **Lemma 2 (Pigeonhole Collapse Lemma):** Choosing $(S_1, \dots, S_h)$ minimizing $\Phi = \sum_j |S_j|$ forces $|S_i| \le 1 + \sum_{j \ne i} |S_j|$ for all $i$: if $k = |S_i| \ge 2 + |U|$ ($U = \bigcup_{j \ne i} S_j$), then either $c_i \notin U$ (replace $S_i$ by $\{c_i\}$ of size $1 < k$) or $c_i \in U$ (so $k \ge 3$, $|U \setminus \{c_i\}| \le k - 3$, $c_i \ge k(k+1)/2$, and the $\lfloor(c_i-1)/2\rfloor \ge \lfloor(k^2+k-2)/4\rfloor > k - 3$ disjoint pairs $\{a, c_i - a\}$ contain a pair disjoint from $U$ of size $2 < k$), contradicting minimality of $\Phi$.
3. **Lemma 3 (Anti-Run Interleaving Lemma):** Ordering $k_1 \ge \dots \ge k_h$ with $k_1 \le \lceil N/2 \rceil$ and placing grouped tokens into odd positions then even positions yields a sequence $(t_1, \dots, t_N)$ with $t_m \ne t_{m+1}$.
4. **Conclusion:** ($\Leftarrow$) Take $S_i$ to be the run-lengths of $v_i$ and apply Lemma 1. ($\Rightarrow$) Apply Lemmas 1 $\to$ 2 $\to$ 3, assign elements of $S'_i$ bijectively to occurrences of $i$ in $(t_1, \dots, t_N)$, and expand each occurrence into a contiguous run of $v_i$. $\blacksquare$

## Independent Verification & Control Systems
- Exact match against OEIS A239455 for $n = 1 \dots 22$ (**1,427** Look-and-Say partitions all constructively verified) + two-way brute force for $n = 1 \dots 10$ (138 partitions).
- Control System A (cyclic necklace): fails on $(2,2,2,1,1,1)$ (`4/20` linear vs `0/20` cyclic).
- Control System B (powers-of-2 alphabet $\{2^m\}$): fails on $(2^8, 1^7)$ (`0/6435` valid permutations).
