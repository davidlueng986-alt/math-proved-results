# 14 — Complete Proof of Conjecture 1.19 (Mandal & Mohan, arXiv:2611.32519v1)

**Status:** `PROVED` (Complete, all $k \ge 3$ and all $n \ge 1$, zero remaining finite gaps)  
**Date:** 2026-11-29  
**Source:** Sagar Mandal & Mohan, *Integral Means of Fibonacci Numbers: Divisibility, Density, and Arithmetic Structure*, [arXiv:2611.32519v1](https://arxiv.org/html/2611.32519v1) (`math.NT`, submitted Nov 24, 2026)

## 1. Exact Verbatim Statement ([arXiv:2611.32519v1](https://arxiv.org/html/2611.32519v1))

> **Conjecture 1.19.** Let $k \ge 3$. Then $\dfrac{n^k}{\frac{1}{F_1^k} + \frac{1}{F_2^k} + \cdots + \frac{1}{F_n^k}} \in \mathbb{N}$ if and only if $n = 1, 2$.

## 2. Complete Proof (`PROVED`)

Write $S_{n,k} := \sum_{i=1}^n F_i^{-k} = U_{n,k} / V_{n,k}$ in lowest terms ($U_{n,k}, V_{n,k} \in \mathbb{N}$, $\gcd(U_{n,k}, V_{n,k}) = 1$). Then $n^k / S_{n,k} \in \mathbb{N} \iff U_{n,k} \mid n^k$. For all $n \ge 3$, $S_{n,k} \ge 1 + 1 + 2^{-k} > 2$, so $U_{n,k} > 2 V_{n,k}$; hence $V_{n,k} \ge n^k$ immediately forces $U_{n,k} > 2 n^k > n^k$ and $U_{n,k} \nmid n^k$.

**Unique-Maximum Valuation Principle:** If a prime $p$ attains its strict maximum valuation $M = \max_{1 \le i \le n} \nu_p(F_i) \ge 1$ at a unique index $j \in \{1, \dots, n\}$, then $\nu_p(S_{n,k}) = -kM$, so $p^{kM} \mid V_{n,k}$.

1. **$n \in \{1, 2\}$:** $1^k / 1 = 1 \in \mathbb{N}$ and $2^k / 2 = 2^{k-1} \in \mathbb{N}$.
2. **$n = 3$:** $S_{3,k} = (2^{k+1} + 1)/2^k$ in lowest terms, so $U_{3,k} \mid 3^k \iff 2^{k+1} + 1 = 3^a$. For $k \ge 3$, $8 \mid 2^{k+1}$, so $3^a \equiv 1 \pmod 8$, forcing $a = 2b$ even. Then $2^{k+1} = (3^b - 1)(3^b + 1)$, so $3^b - 1 = 2^r$ and $3^b + 1 = 2^s$ ($1 \le r < s$). Subtracting gives $2^r(2^{s-r} - 1) = 2 \implies r = 1, s = 2 \implies 2^{k+1} = 8 \implies k = 2$, contradicting $k \ge 3$.
3. **$4 \le n \le 13$ (holds for all $k \ge 1$):** Applying the Unique-Maximum Valuation Principle to explicit prime powers gives $B_n^k \mid V_{n,k}$ with $B_n > n$:
   - $n = 4$: $2 \mid F_3, 3 \mid F_4 \implies B_4 = 6 > 4$;
   - $n = 5$: $3 \mid F_4, 5 \mid F_5 \implies B_5 = 15 > 5$;
   - $n = 6$: $2^3 \mid F_6, 5 \mid F_5 \implies B_6 = 40 > 6$;
   - $n = 7, 8$: $13 \mid F_7 \implies B_n = 13 > 8$;
   - $n = 9, 10$: $17 \mid F_9 \implies B_n = 17 > 10$;
   - $n = 11, 12$: $89 \mid F_{11} \implies B_n = 89 > 12$;
   - $n = 13$: $233 \mid F_{13} \implies B_{13} = 233 > 13$.
4. **$n \ge 14$ (holds for all $k \ge 1$):** Both $n$ and $n-1 \ge 13$ lie outside $\{1, 2, 6, 12\}$, so by Carmichael's theorem, $F_n$ has a primitive prime divisor $p$ (rank of apparition $\alpha(p) = n$) and $F_{n-1}$ has a primitive prime divisor $q$ ($\alpha(q) = n-1$). Then $p \ne q$, and since $2n > n$ and $2(n-1) > n$, $p$ divides $F_j$ ($1 \le j \le n$) uniquely at $j = n$ and $q$ uniquely at $j = n-1$. By the Unique-Maximum Valuation Principle, $(pq)^k \mid V_{n,k}$. Since $p, q \ne 5$, [Lemma 2.3 of arXiv:2611.32519v1](https://arxiv.org/html/2611.32519v1) gives $r \mid F_{r - (r/5)}$, so $\alpha(r) \le r + 1$, whence $p \ge n - 1$ and $q \ge n - 2$. Therefore $pq \ge (n - 1)(n - 2) = n + (n - 2)^2 - 2 > n$, so $V_{n,k} \ge (pq)^k > n^k$ and $U_{n,k} \nmid n^k$. $\blacksquare$

## 3. Clean-Room Verification & Control Systems
- Exact zero-float Python verification (`int`, `fractions.Fraction`, `sympy.factorint`) confirmed all reduced fractions ($4 \le n \le 13$, $3 \le k \le 7$), Case $n=3$ ($3 \le k \le 200$), Carmichael bounds ($13 \le m \le 80$), and $(pq)^3 \mid V_{n,3}$ ($14 \le n \le 35$).
- Control Test 1 ($k = 2, n = 3$): $3^2/S_{3,2} = 4 \in \mathbb{N}$ ($k \ge 3$ is load-bearing). Control Test 2 ($n = 3$): $V_{3,k} = 2^k < 3^k$ (mod-8 argument is load-bearing). Control Test 3 ($F_{12} = 144$): 0 primitive prime divisors (split at $n = 14$ is load-bearing).
