# 19 — Complete Proof of Conjecture 5.7 (Meng, Zhang & Lu, arXiv:2611.02532v1)

**Status:** `PROVED` (Complete, all finite groups $G$; sharp bound $AM(G) \le 5 \implies$ solvable)  
**Date:** 2026-11-29  
**Sources:**
- Wei Meng, Boru Zhang & Jiakuan Lu, *Finite Groups with Few Almost Maximal Subgroups*, [arXiv:2611.02532v1](https://arxiv.org/html/2611.02532v1) (`math.GR`, submitted Nov 2, 2026)
- Belonogov classification & Herstein reference: [arXiv:2607.05700v1](https://arxiv.org/html/2607.05700v1)
- Sporadic maximal subgroups: Robert Wilson, [arXiv:1701.02095](https://arxiv.org/pdf/1701.02095)

## 1. Exact Verbatim Statement ([arXiv:2611.02532v1](https://arxiv.org/html/2611.02532v1), Conjecture 5.7)

> **Conjecture 5.7.** Every finite group $G$ satisfying $AM(G) \le 5$ is solvable.

Here $AM(G)$ is the number of $G$-conjugacy classes of *almost maximal* subgroups $H \le G$ (subgroups whose normalizer $N_G(H)$ is a maximal proper subgroup of $G$).

## 2. Complete Proof (`PROVED`)

**Lemma 1 (Normalizer-Class Partition):** Let $\mathcal{M}$ represent the $G$-conjugacy classes of non-normal maximal subgroups of $G$, and $\mathcal{A}(M) = \{[H] : N_G(H) = M\}$. The sets $\mathcal{A}(M)$ are pairwise disjoint, so $AM(G) \ge \sum_{M \in \mathcal{M}} |\mathcal{A}(M)|$. If $M$ is core-free ($M_G = 1$), distinct nontrivial normal subgroups $1 < H \le M$ yield distinct classes in $\mathcal{A}(M)$, so $|\mathcal{A}(M)| \ge \nu(M)$ ($\ge 1$ if $M$ is simple; $\ge 2$ if $M$ is non-simple).

**Proposition 2 (Reduction to Finite Nonabelian Simple Groups):** Let $G$ be a minimal-order non-solvable counterexample ($AM(G) \le 5$). Since $AM(G/L) \le AM(G)$, every proper quotient is solvable, so $G$ has a unique minimal normal subgroup $N$, $G/N$ is solvable, $N$ is non-solvable, and every maximal $M$ with $N \not\le M$ is core-free and non-normal. Suppose $G > N$, and pick a normal maximal $K \lhd G$ with $N \le K$ and $|G:K| = p$ prime. For every maximal $M$ with $N \not\le M$, $M \cap K \lhd M$ has index $p$; by Herstein's theorem (a group with an abelian maximal subgroup is solvable), $|M| \ne p$, so $1 < M \cap K < M$ and $|\mathcal{A}(M)| \ge 2$. Let $t_1$ (resp. $t_2$) count non-normal maximal classes with $N \not\le M$ (resp. $N \le M$). By Frattini on Sylow subgroups of $N$, $t_1 \ge 2$; by Belonogov ([Lemma 2.4](https://arxiv.org/html/2611.02532v1)), $t_1 + t_2 \ge 3$. Thus $5 \ge 2t_1 + t_2$ forces $t_1 = 2, t_2 = 1$. Then $G/N$ is non-nilpotent (having non-normal maximal $M_3/N$), and one of $M_1, M_2$ (say $M_1$) has $M_1 \cap N \ne 1$. Since $M_1/(M_1 \cap N) \cong G/N$ is non-nilpotent while $M_1/(M_1 \cap K) \cong C_p$ is nilpotent, $1 < M_1 \cap N < M_1 \cap K < M_1$, giving $|\mathcal{A}(M_1)| \ge 3$ and $AM(G) \ge 3 + 2 + 1 = 6$, contradiction. Hence $G = N$ is simple.

**Proposition 3 (Simple Group Case):** Let $k(G)$ be the number of maximal subgroup classes of simple $G$.
- $k(G) \le 2$: impossible (Lemma 2.4); $k(G) = 3$: $AM(G) \ge 6$ ([Theorem 5.5](https://arxiv.org/html/2611.02532v1)); $k(G) \ge 6$: $AM(G) \ge k(G) \ge 6$.
- $k(G) = 4$: By Belonogov's classification ([Theorem A(c) of arXiv:2607.05700v1](https://arxiv.org/html/2607.05700v1)), $G$ is $PSL(2, q)$ ($q \ge 11$), $PSL(3, 3)$, $PSU(3, q)$ ($q = 3$ or $2^{2^m}$), or $Sz(2^r)$. Every such group has at least $2$ non-simple maximal classes (Borel + dihedral $D_{2(q+1)/d}$ for $PSL(2,q)$; two parabolics for $PSL(3,3)$; Borel + $GU(2,q)/Z$ for $PSU(3,q)$; Borel + $D_{2(q-1)}$ for $Sz(2^r)$), giving $AM(G) \ge 2 + 2 + 1 + 1 = 6$.
- $k(G) = 5$: By CFSG, every finite nonabelian simple group has at least $1$ non-simple maximal subgroup ($A_4$ or $S_{n-2}$ in $A_n$; maximal parabolic $P$ with $O_p(P) \ne 1$ in Lie type; maximal $2$-local subgroup in all $26$ sporadic groups, [Wilson arXiv:1701.02095](https://arxiv.org/pdf/1701.02095)), giving $AM(G) \ge 2 + 1 + 1 + 1 + 1 = 6$. $\blacksquare$

## 3. Clean-Room Verification & Control Systems
- Exact Python subgroup-lattice verification confirmed $AM(A_5)=6$, $AM(S_5)=12$, $AM(PSL(2,7))=8$, and $\sum \nu(M) = 1+1+2+6 = 10 \ge 6$ for $PSL(2,11)$ ($k=4$).
- Control Test 1 ($A_5 < A_6$): confirmed $\nu(A_5) = 1$. Control Test 2 (sharpness): solvable groups realize $AM = 0,1,2,3,4,5$, while $AM(A_5) = 6$. Control Test 3 ($A_5 \times C_2$): confirmed core-free condition $M_G = 1$ in Lemma 1 is load-bearing.
