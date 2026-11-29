# 09 — Proof of the Generalized Pisot $T(3, 5)$ Recurrence Conjectures for OEIS A018917

**Status:** `PROVED` (Complete, all $n \ge 0$ — closes Barker 2012, Zumkeller 2012, and Berselli 2016)  
**Date:** 2026-11-29  
**Sources:**
- [OEIS A018917](https://oeis.org/A018917) (generalized Pisot $T(3, 5)$)
- [OEIS A000931](https://oeis.org/A000931) (Padovan sequence)
- [OEIS A167385](https://oeis.org/A167385)

## 1. Theorem Statement

**Theorem (`PROVED`).** *Let $(a(n))_{n \ge 0}$ be the generalized Pisot sequence $T(3, 5)$ defined by $a(0) = 3, a(1) = 5$, and $a(n) = \lceil a(n-1)^2/a(n-2) \rceil - 1$ for $n \ge 2$, and let $(P(k))_{k \ge 0}$ be the Padovan sequence ($P(0)=1, P(1)=P(2)=0, P(k)=P(k-2)+P(k-3)$). Then:*
1. $a(n) = P(n + 13) - 4$ for all $n \ge 0$.
2. *(Colin Barker, 2012)* $a(n) = a(n-1) + a(n-2) - a(n-4)$ for all $n \ge 4$, with g.f. $\dfrac{3 + 2x - x^3}{(1-x)(1-x^2-x^3)}$.
3. *(Reinhard Zumkeller, 2012)* $a(n) = a(n-1) + P(n + 8)$ for all $n \ge 1$.
4. *(Bruno Berselli, 2016)* Prepending $1$ to $(a(n))_{n \ge 0}$ equals [OEIS A167385](https://oeis.org/A167385).

## 2. Complete Sum-of-Squares Lyapunov Proof (`PROVED`)

Set $u_n := P(n+13)$ ($u_0=7, u_1=9, u_2=12, u_n = u_{n-2}+u_{n-3}$), $b_n := u_n - 4$, $D_n := b_{n-1}^2 - b_n b_{n-2}$, $C_n := u_{n-1}^2 - u_n u_{n-2}$, and $w_n := u_n - 2u_{n-1} + u_{n-2}$. We need $0 < D_n \le b_{n-2}$ for all $n \ge 2$.
1. **Exact identities:** $D_n = C_n + 4w_n$, $w_n = w_{n-2} + w_{n-3}$ ($n \ge 5$), and $C_n = -C_{n-1} + C_{n-3}$ ($n \ge 5$).
2. **Sum-of-squares Lyapunov form:** Define $Q(x,y,z) := 5x^2 + 3y^2 + 4z^2 + 2xy - 6xz - 4yz$. Exact polynomial identities give
   $$8\,Q(x,y,z) = 2(4z - 3x - 2y)^2 + (4y - x)^2 + 21x^2,$$
   $$6\bigl(3\,Q(x,y,z) - 2\,Q(-x+z, x, y)\bigr) = 2(3x + y - z)^2 + (2y + z)^2 + 9z^2.$$
   Hence $x^2 \le \frac{8}{21}Q(x,y,z)$ and $q_n := Q(C_n, C_{n-1}, C_{n-2}) \le \frac{3}{2}q_{n-1}$. Since $q_{10} = Q(-14, 11, -4) = 939$, we have $C_n^2 \le \frac{2504}{7}(\frac{3}{2})^{n-10}$ for all $n \ge 10$.
3. **Exponential lower bound & margin:** Since $(13/10)^3 < 13/10 + 1$ and $w_{10..12} = 7, 9, 12$, induction gives $w_n \ge 6(13/10)^{n-10}$, so $(4w_n)^2 \ge 576(169/100)^{n-10} > C_n^2$, whence $|C_n| < 4w_n$ for all $n \ge 10$. Meanwhile $g_n := u_{n-2} - 8w_n$ satisfies $g_n = g_{n-2}+g_{n-3}$ with $g_{7..9} = 4, 5, 9$, so $8w_n \le u_{n-2} - 4 = b_{n-2}$. Thus $0 < 4w_n - |C_n| \le D_n \le 4w_n + |C_n| < 8w_n \le b_{n-2}$ for all $n \ge 10$.
4. **Finite base cases $2 \le n \le 9$:** $D_2 \dots D_9 = 1, 4, 8, 1, 15, 9, 12, 31$ all satisfy $0 < D_n \le b_{n-2} = 3, 5, 8, 12, 17, 24, 33, 45$. Parts 2–4 follow immediately from $a(n) = P(n+13) - 4$. $\blacksquare$

## 3. Clean-Room Verification & Control Systems
- Exact zero-float Python verification of both SOS identities, all recurrences, base cases, and sequence agreement through $n = 2000$.
- Control Test 1 (shift $s = 10$ instead of $4$) fails at $k = 2$; Control Test 2 (floor operator A020745) fails at $n = 4$ where $12^2/8 = 18 \in \mathbb{Z}$.
