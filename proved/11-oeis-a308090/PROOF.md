# 11 — Complete Resolution of the Primality Conjecture for OEIS A308090

**Status:** `PROVED` (Complete, all $n \ge 1$) + `DISPROVED` (Flawed single-base intermediate OEIS remarks)  
**Date:** 2026-11-29  
**Source:** [OEIS A308090](https://oeis.org/A308090) (Pedro Caceres, May 11, 2019; last modified Nov 12, 2026)

## 1. Exact Verbatim Statement ([OEIS A308090](https://oeis.org/A308090))

> `a(n) = gcd(2^n + n!, 3^n + n!, n+1).`  
> `From observation: For n > 3, if n+1 is prime, then a(n) = n+1.`  
> `This implies that (2^n + n!)= 0 mod (n+1) iff (n+1) is prime, and (3^n + n!)= 0 mod (n+1) iff (n+1) is prime.`  
> `Conjecture: Conversely, if gcd(2^n + n!, 3^n + n!, n+1) = n+1, then n+1 is prime.`

## 2. Theorem 1 — Exact Closed Form & Proof of the Conjecture (`PROVED`)

**Theorem 1 (`PROVED`).** *For every integer $n \ge 1$, let $a(n) := \gcd(2^n + n!,\, 3^n + n!,\, n + 1)$. Then*
$$a(n) = \begin{cases} n + 1 & \text{if } n + 1 \text{ is a prime } \ge 5, \\ 1 & \text{otherwise.} \end{cases}$$
*In particular, $a(n) = n + 1$ if and only if $n + 1$ is a prime $\ge 5$.*

### Proof
Set $m := n + 1 \ge 2$ and consider three exhaustive cases:
1. **$m \in \{2, 3, 4\}$ ($n \in \{1, 2, 3\}$):** Direct evaluation gives $a(1) = \gcd(3, 4, 2) = 1$, $a(2) = \gcd(6, 11, 3) = 1$, and $a(3) = \gcd(14, 33, 4) = 1$.
2. **$m = p \ge 5$ is prime:** Since $\gcd(2, p) = \gcd(3, p) = 1$, Fermat's Little Theorem gives $2^{p-1} \equiv 3^{p-1} \equiv 1 \pmod p$, and Wilson's Theorem gives $(p-1)! \equiv -1 \pmod p$. Adding gives $2^{p-1} + (p-1)! \equiv 3^{p-1} + (p-1)! \equiv 0 \pmod p$, so $p$ divides all three arguments and $a(n) = p = n + 1$.
3. **$m \ge 5$ is composite:** We first verify $m \mid (m-1)! = n!$. If $m$ is not the square of a prime, write $m = uv$ with $1 < u < v < m$; both $u$ and $v$ are distinct factors in $(m-1)!$, so $m \mid (m-1)!$. If $m = q^2$ for a prime $q$, then $m \ge 5$ forces $q \ge 3$, so $1 < q < 2q < q^2 = m$, whence $m = q^2 \mid 2q^2 \mid (m-1)!$. Now let $d := a(n)$. Since $d \mid m$ and $m \mid n!$, we have $d \mid n!$. Combined with $d \mid (2^n + n!)$ and $d \mid (3^n + n!)$, this forces $d \mid 2^n$ and $d \mid 3^n$, hence $d \mid \gcd(2^n, 3^n) = 1$. Since $d \ge 1$, $a(n) = 1$. $\blacksquare$

## 3. Theorem 2 — Refutation of the Flawed Single-Base OEIS Remarks (`DISPROVED`)

**Theorem 2 (`DISPROVED`).** *Both single-base biconditionals in the OEIS comments fail in both directions:*
1. **$2^n + n! \equiv 0 \pmod{n+1}$:** Fails for prime $m = 2$ ($n = 1$: $2^1 + 1! = 3 \not\equiv 0 \pmod 2$), and holds for every composite $m = 2^k$ ($k \ge 3$) since $2^k \mid (2^k - 1)!$ and $2^k - 1 \ge k$. Smallest composite counterexample: **$n = 7$ ($m = 8$)**, $2^7 + 7! = 5168 = 8 \times 646$.
2. **$3^n + n! \equiv 0 \pmod{n+1}$:** Fails for prime $m = 3$ ($n = 2$: $3^2 + 2! = 11 \not\equiv 0 \pmod 3$), and holds for every composite $m = 3^k$ ($k \ge 2$) since $3^k \mid (3^k - 1)!$ and $3^k - 1 \ge k$. Smallest composite counterexample: **$n = 8$ ($m = 9$)**, $3^8 + 8! = 46881 = 9 \times 5209$. $\blacksquare$

## 4. Clean-Room Verification & Control Systems
- Exact arbitrary-precision Python check confirmed literal $\gcd(2^n + n!, 3^n + n!, n + 1)$ matches Theorem 1 for all $1 \le n \le 2000$ (0 exceptions).
- Control Tests 1–2 verified the composite counterexamples $m = 2^k \in \{8, 16, 32, 64, 128\}$ and $m = 3^k \in \{9, 27, 81, 243\}$; Control Test 3 replaced $(2, 3)$ with non-coprime $(2, 4)$ and broke the converse immediately at $n = 7$ ($m = 8$, $\gcd = 8$).
