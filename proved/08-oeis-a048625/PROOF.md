# 08 — Proof of Harvey P. Dale's Linear-Recurrence Conjecture for OEIS A048625 ($P(4, 6)$)

**Status:** `PROVED` (Complete, all $n \ge 0$)  
**Date:** 2026-11-29  
**Sources:**
- [OEIS A048625](https://oeis.org/A048625) (Harvey P. Dale conjecture, Jun 05, 2021)
- [Ekhad, Sloane & Zeilberger, *Automated Proof of Pisot Recurrences* (arXiv:1609.05570)](https://arxiv.org/html/1609.05570v3)

## 1. Theorem Statement

**Theorem (`PROVED`).** *Let $\{a(n)\}_{n \ge 0}$ be the Pisot sequence $P(4, 6)$ ([OEIS A048625](https://oeis.org/A048625)), defined by $a(0) = 4$, $a(1) = 6$, and $a(n) = \lceil a(n-1)^2 / a(n-2) - 1/2 \rceil$ for all $n \ge 2$. Then for all $n \ge 3$,*
$$a(n) = a(n-1) + a(n-3).$$

**Corollary (`PROVED`).** *The ordinary generating function is $\sum_{n=0}^{\infty} a(n)\,x^n = \frac{4 + 2x + 3x^2}{1 - x - x^3}$.*

## 2. Complete Root-Free, Zero-Float Proof (`PROVED`)

Define $\{u_n\}_{n \ge 0}$ by $u_0 = 4, u_1 = 6, u_2 = 9$, and $u_n = u_{n-1} + u_{n-3}$ for $n \ge 3$ (clearly $u_n \ge 4 > 0$). For $n \ge 2$, define the integer quadratic defect $D_n := u_n u_{n-2} - u_{n-1}^2 \in \mathbb{Z}$. For every $n \ge 2$,
$$u_n = \left\lceil \frac{u_{n-1}^2}{u_{n-2}} - \frac{1}{2} \right\rceil \iff -u_{n-2} \le 2D_n < u_{n-2}. \tag{$\star$}$$

### Lemma 1 (Exact Defect Recurrence)
*For every $n \ge 5$, $D_n = D_{n-3} - D_{n-2}$.*

*Proof.* Set $x = u_{n-5}, y = u_{n-4}, z = u_{n-3}$. Then $u_{n-2} = x + z$, $u_{n-1} = x + y + z$, and $u_n = x + y + 2z$, so
$$D_n = (x + y + 2z)(x + z) - (x + y + z)^2 = (xz - y^2) - (xy + yz - z^2) = D_{n-3} - D_{n-2}. \quad \square$$

### Lemma 2 (Strict Inductive Contraction Bound)
*For every $n \ge 4$, $2|D_n| < u_{n-2}$.*

*Proof.* Strong induction on $n \ge 4$ (initial terms $u_0 \dots u_6 = 4, 6, 9, 13, 19, 28, 41$):
- **Base cases:** $n = 4$: $D_4 = 19\cdot 9 - 13^2 = 2$, $2|D_4| = 4 < 9 = u_2$. $n = 5$: $D_5 = 28\cdot 13 - 19^2 = 3$, $2|D_5| = 6 < 13 = u_3$. $n = 6$: $D_6 = 41\cdot 19 - 28^2 = -5$, $2|D_6| = 10 < 19 = u_4$.
- **Inductive step ($n \ge 7$):** By Lemma 1 and the induction hypothesis on $n - 3 \ge 4$ and $n - 2 \ge 5$,
  $$2|D_n| = 2|D_{n-3} - D_{n-2}| \le 2|D_{n-3}| + 2|D_{n-2}| < u_{n-5} + u_{n-4} < u_{n-4} + u_{n-5} + u_{n-6} = u_{n-2}. \quad \square$$

### Proof of Theorem
By strong induction on $n$: $a(0) = 4 = u_0$, $a(1) = 6 = u_1$; at $n = 2$, $2D_2 = 0 \in [-4, 4)$; at $n = 3$, $2D_3 = 2(13\cdot 6 - 81) = -6 \in [-6, 6)$; and for all $n \ge 4$, Lemma 2 gives $2|D_n| < u_{n-2}$, so $(\star)$ yields $a(n) = u_n$. $\blacksquare$

## 3. Clean-Room Zero-Float Verification & Control-System Sanity Tests
- **Symbolic identity (Lemma 1):** $D_n - (D_{n-3} - D_{n-2}) \equiv 0$ in $\mathbb{Z}[x, y, z]$.
- **Exact sequence check ($0 \le n \le 2000$):** $a(n) = u_n$, $(\star)$, and $2|D_n| < u_{n-2}$ ($n \ge 4$) verified in exact integer arithmetic ($u_{2000}$ has 333 digits).
- **Control Tests (all break as predicted):** $E(4, 6)$ rounding flip fails at $n = 3$ ($E_3 = 14 \ne 13$); Boyd doppelgänger $E(10, 219)$ diverges at $n = 1402$; perturbed $P(4, 5)$ fails at $n = 3$.
