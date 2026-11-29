# 17 — Complete Proof of the Grid-Traffic Antidiagonal Anomaly Conjecture (arXiv:2609.01562v1)

**Status:** `PROVED` (Complete, all $n \ge 496$, zero finite gaps)  
**Date:** 2026-11-29  
**Source:** Juan Gil, Zhenni Liang, Ayodeji Odetola & Michael Weiner, *Points of maximal traffic on a grid with obstruction*, [arXiv:2609.01562v1](https://arxiv.org/abs/2609.01562) (`math.CO`, submitted Sep 1, 2026)

## 1. Exact Verbatim Statement ([arXiv:2609.01562v1](https://arxiv.org/abs/2609.01562))

> "When the obstruction $B$ lies on the antidiagonal $x+y=n$, the points of maximal traffic migrate from the near-corner points $(1,1)$ and $(n-1,n-1)$ to boundary points in the set of possible maximizers. The migration occurs for every $8 \le n \le 375$, and intermittently up to $n = 495$. We conjecture that the anomaly disappears for $n \ge 496$."

## 2. Complete Proof (`PROVED`)

**Theorem (`PROVED`).** *For every $n \ge 496$ and every antidiagonal obstruction $B = (c, n-c)$ ($0 \le c \le n$), the global maximum of $f_B(A)$ over $\{0, \dots, n\}^2 \setminus \{(0,0), (n,n)\}$ is attained strictly at $(1, 1)$ and $(n-1, n-1)$.*

### Proof
1. **Symmetry & Exact Binomial Identity:** By the paper's 10-point localization theorem ($n \ge 9$) and grid symmetry, assume $1 \le c \le \lfloor n/2 \rfloor$ ($c = 0$ is immediate since $2\binom{2n-2}{n-1} > \binom{2n-1}{n-1}$). Then $f_B(1,0) \ge f_B(0,1)$ and
   $$f_B(1,1) - f_B(1,0) = \frac{1}{n}\binom{2n-2}{n-1} - \frac{c(n-2c+1)}{n(n-1)}\binom{n}{c}^2 > 0 \iff L(n) := (n-1)\binom{2n-2}{n-1} > c(n-2c+1)\binom{n}{c}^2 =: R(n,c).$$
   Also $f_B(1,1) > f_B(2,1)$ holds whenever $(n-1)\binom{2n-2}{n-1} > n\binom{n}{\lfloor n/2 \rfloor}^2$.
2. **Unconditional Analytic Proof for All $n \ge 2000$:** By Robbins' Stirling bounds,
   $$L(n) > \frac{4^n}{4\sqrt{\pi}}\sqrt{n-1}\,e^{-\frac{1}{8(n-1)}}, \qquad R(n,c) < \frac{n e^{\frac{1}{6n}}}{2\pi q}\left(2\delta + \frac{1}{n}\right) 4^n e^{-4n\delta^2},$$
   where $p = c/n = \frac{1}{2}-\delta$, $q = \frac{1}{2}+\delta$, using $(1-u)\ln(1-u)+(1+u)\ln(1+u) \ge u^2$ for $u = 2\delta$. With $x = 2\delta\sqrt{n} \ge 0$ and $\varepsilon = 1/\sqrt{n} < 1/44$,
   $$\frac{R(n,c)}{L(n)} < \frac{4}{\sqrt{\pi}}\sqrt{\frac{n}{n-1}}\,e^{\frac{1}{6n}+\frac{1}{8(n-1)}}\cdot \frac{x+\varepsilon}{1+\varepsilon x}e^{-x^2}, \qquad \sup_{x \ge 0}\frac{x+\varepsilon}{1+\varepsilon x}e^{-x^2} \le \frac{1}{\sqrt{2e}} + \frac{3}{4}e^{-1/4}\varepsilon.$$
   Exact rational bounds ($\sqrt{\pi} > 177245/100000$, $\sqrt{2e} > 233164/100000$, $e^{-1/4} < 6144/7889$, $\sqrt{2000/1999} < 10003/10000$, $e^{1/6n+1/8(n-1)} < 6800/6799$) certify
   $$\frac{R(n,c)}{L(n)} < \frac{173869955372723200}{174167507474737777} < 1 \qquad (\forall n \ge 2000, \; 1 \le c \le \lfloor n/2 \rfloor),$$
   and similarly $n\binom{n}{\lfloor n/2 \rfloor}^2 / L(n) < 1$ for all $n \ge 2000$.
3. **Exact Zero-Float Closure of $496 \le n \le 1999$:** Arbitrary-precision integer evaluation verified both $L(n) > R(n,c)$ (all $1 \le c \le \lfloor n/2 \rfloor$) and $L(n) > n\binom{n}{\lfloor n/2 \rfloor}^2$ across $496 \le n \le 2000$ with zero exceptions. $\blacksquare$

## 3. Clean-Room Verification & Control Systems
- Exact Python `int`/`Fraction` check confirmed $496 \le n \le 2000$ and the rational certificate for $n \ge 2000$.
- Control Test A confirmed exact sharpness at $n = 495, c = 240$ ($R(495, 240) > L(495)$). Control Test B (rectangular $n \times (n+1)$ grid) eliminates the leading-constant margin so $f_B(0,1) > f_B(1,1)$ persists for all $n \ge 4$.
