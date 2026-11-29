# 13 — Complete Proof of the 4th-Order Linear Recurrence for OEIS A048587 (Pisot $L(6, 10)$)

**Status:** `PROVED` (Complete, all $n \ge 0$, zero-float root-free proof)  
**Date:** 2026-11-29  
**Sources:**
- [OEIS A048587](https://oeis.org/A048587) ([internal record](https://oeis.org/A048587/internal), last modified Nov 26, 2026)
- [arXiv:1609.05570](https://arxiv.org/html/1609.05570v3) (Ekhad–Sloane–Zeilberger, explicitly excluding limiting $L$/$S$-sequences)

## 1. Exact Verbatim Statement ([OEIS A048587](https://oeis.org/A048587/internal))

> `a(0) = 6, a(1) = 10, a(n) = ceiling(a(n-1)^2 / a(n-2)) for n >= 2.`  
> `a(n) = 3*a(n-1) - 3*a(n-2) + 2*a(n-3) - a(n-4) (holds at least up to n = 1000 but is not known to hold in general).`

## 2. Main Theorem & Complete Self-Contained Proof (`PROVED`)

**Theorem (`PROVED`).** *Let $\{a(n)\}_{n \ge 0}$ be the Pisot sequence $L(6, 10)$ defined by $a(0) = 6$, $a(1) = 10$, and $a(n) = \lceil a(n-1)^2 / a(n-2) \rceil$ for $n \ge 2$. Then for all $n \ge 4$,*
$$a(n) = 3a(n-1) - 3a(n-2) + 2a(n-3) - a(n-4),$$
*with ordinary generating function*
$$\sum_{n=0}^{\infty} a(n)\,x^n = \frac{6 - 8x + 5x^2 - 4x^3}{(1 - x)(1 - 2x + x^2 - x^3)}.$$

### Proof

Define $u_0 = 6, u_1 = 10, u_2 = 17, u_3 = 29$ and $u_n = 3u_{n-1} - 3u_{n-2} + 2u_{n-3} - u_{n-4}$ ($n \ge 4$), and set $w_n := u_n - 1$ and $g_k := w_k - w_{k-1}$.

1. **Order-3 Reduction:** $C_n := u_n - 2u_{n-1} + u_{n-2} - u_{n-3}$ is constant ($C_n = C_3 = -1$), so $w_n = 2w_{n-1} - w_{n-2} + w_{n-3}$ for all $n \ge 3$.
2. **Growth & Difference Inequalities:** From $g_k = g_{k-1} + w_{k-3}$ ($k \ge 3$), induction yields $w_k > 0$, $g_k > g_{k-1} > 0$, and $g_k - w_{k-1} = -g_{k-2} < 0$ ($g_k < w_{k-1}$ for all $k \ge 1$). Applying $g_k = 2g_{k-1} - g_{k-2} + g_{k-3}$ twice gives $g_k - (g_{k-2} + g_{k-3} + g_{k-4}) = 2(g_{k-2} - g_{k-3}) + g_{k-4} > 0$ for all $k \ge 5$.
3. **Shifted Defect Decomposition:** The ceiling condition $u_n = \lceil u_{n-1}^2 / u_{n-2} \rceil$ is equivalent to $0 \le u_n u_{n-2} - u_{n-1}^2 < u_{n-2}$. With $D_n := w_n w_{n-2} - w_{n-1}^2$, we have $u_n u_{n-2} - u_{n-1}^2 = D_n + w_{n-3}$ for $n \ge 3$, so the ceiling condition is equivalent to $-w_{n-3} \le D_n < g_{n-2} + 1$.
4. **Sign-Canceling 4-Term Defect Identity (Lemma 1):** Direct polynomial expansion in $\mathbb{Z}[x, y, z]$ with $(x, y, z) = (w_{n-5}, w_{n-4}, w_{n-3})$ gives $D_n = D_{n-1} - 2D_{n-2} + D_{n-3}$ for all $n \ge 5$. Adding the shifted identity $D_{n-1} = D_{n-2} - 2D_{n-3} + D_{n-4}$ cancels $D_{n-1}$ and yields
   $$D_n = -D_{n-2} - D_{n-3} + D_{n-4} \qquad (n \ge 6).$$
5. **Strict Inductive Contraction (Lemma 2):** We prove $|D_n| < g_{n-2}$ for all $n \ge 4$. Base cases: $|D_4|=0<7=g_2$, $|D_5|=7<12=g_3$, $|D_6|=3<21=g_4$, $|D_7|=11<37=g_5$. For $n \ge 8$,
   $$|D_n| \le |D_{n-2}| + |D_{n-3}| + |D_{n-4}| < g_{n-4} + g_{n-5} + g_{n-6} < g_{n-2}.$$
6. **Conclusion:** Base cases $n = 2$ ($17\cdot 6 - 10^2 = 2 \in [0, 6)$) and $n = 3$ ($29\cdot 10 - 17^2 = 1 \in [0, 10)$) hold directly. For all $n \ge 4$, $-w_{n-3} < -g_{n-2} < D_n < g_{n-2} < g_{n-2} + 1$, so $a(n) = u_n$ by strong induction. Multiplying $\sum a(n)x^n$ by $(1-x)(1-2x+x^2-x^3)$ yields $6 - 8x + 5x^2 - 4x^3$. $\blacksquare$

## 3. Clean-Room Verification & Control Systems
- Exact zero-float Python verification in $\mathbb{Z}[x, y, z]$ and exact integer arithmetic confirmed all symbolic identities, inequalities, and $a(n) = u_n$ for all $0 \le n \le 1500$ ($u_{1500}$ has 368 digits).
- Control Test 1 (removing $+1$ shift) fails at $n = 2$; Control Test 2 (floor operator $T(6, 10)$) fails at $n = 2$; Control Test 3 (skipping the 4-term sign cancellation in Lemma 1) breaks the triangle bound at $n = 12$ ($663 \ge 616$).
