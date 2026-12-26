# Proof Sheet PS-I-01 — Bilateral Operational Null Tests, Sharp Four-Switch Threshold, and Midpoint Volterra Limit

**Author:** LG · **Date:** 2026-12-26 · **Coverage:** *Naturalistic Mathematics I: Before the Field*, Propositions 1–4 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. Bilateral Null-Test Characterization (`Prop. I.1`)

**Statement.** Let $D\in\mathbb{R}^{m\times n}$, $a\in\mathbb{R}^m$, and $b\in\mathbb{R}^n$. The bilateral operational null condition
$$(\forall u\in\mathbb{R}^m:\;u^{\mathsf T}a=0\implies u^{\mathsf T}D=0)\quad\land\quad(\forall v\in\mathbb{R}^n:\;b^{\mathsf T}v=0\implies Dv=0)$$
holds if and only if there exists $c\in\mathbb{R}$ such that $D=c\,a\,b^{\mathsf T}$ (unique whenever $a\neq 0$ and $b\neq 0$).

**Proof.** If $D=c\,a\,b^{\mathsf T}$, both implications are immediate. Conversely, if $a=0$, choosing $u=e_i$ forces every row of $D$ to vanish ($D=0=0\cdot a b^{\mathsf T}$); similarly $b=0\implies D=0$. If $a\neq 0$ and $b\neq 0$, pick $v_0$ with $b^{\mathsf T}v_0=1$. For every $x\in\mathbb{R}^n$, $b^{\mathsf T}(x-(b^{\mathsf T}x)v_0)=0$, so the right null test gives $Dx=(Dv_0)(b^{\mathsf T}x)$. For every $u\perp a$, the left null test gives $0=(u^{\mathsf T}D)v_0=u^{\mathsf T}(Dv_0)$, so $Dv_0\in(\operatorname{span}\{a\}^\perp)^\perp=\operatorname{span}\{a\}$, i.e., $Dv_0=c\,a$ for a unique $c=(a^{\mathsf T}Dv_0)/\|a\|_2^2$, whence $D=c\,a\,b^{\mathsf T}$. $\square$

**Counterwitnesses.**
1. *One-sided insufficiency:* The right null test alone permits $D=\tilde u b^{\mathsf T}$ for arbitrary $\tilde u\notin\operatorname{span}\{a\}$.
2. *Parallel profile degeneracy:* If two acyclic internal sites share colinear baseline outer profiles $A_2=\gamma A_1\neq 0$, any joint set function $f(\{1,2\})\neq f(\{1\})+f(\{2\})$ preserves bilateral null tests along every insertion edge while breaking additivity.
3. *Sharp $(k+2)$-cycle threshold:* On a directed $(k+2)$-cycle with unit edge weights and active switch gain $\tfrac{1}{2}$, $(I-BL_S)^{-1}B$ satisfies bilateral null tests on all subsets and has zero diagonal feedback at every unswitched site whenever $|S|\le k$, yet closes a nonzero feedback loop $(\tfrac{1}{2})^{k+1}$ at the remaining free site as soon as $|S|=k+1$.

---

## 2. Ordered B1 Product Law and Sharp Four-Switch Threshold (`Props. I.2–I.3`)

**Statement.** Under fixed scalar switch gains, acyclic internal transfer, and visible single-site responses ($D_{\{i\}}\neq 0$), every nonempty active subset $T=\{i_1\prec\dots\prec i_r\}$ admits the ordered product increment
$$D_T = P_{i_1}\prod_{s=1}^r d_{i_s}\prod_{s=1}^{r-1} c_{i_s i_{s+1}},\qquad c_{ij}=c_{ji}\in\mathbb{R}.$$
1. *Pair insufficiency (`3-vs-2` witness):* On $3$ switches with $P_i=1$ and baseline $0$, $(d_i,c_{ij})=(1,0)$ and $(2,-\tfrac{1}{2})$ yield identical empty, singleton-summed pair responses ($2$ on every pair), yet diverge on the full triple ($3$ vs. $6-6+2=2$).
2. *Sharp 4-switch separation:* Two B1 networks agreeing on all subsets of cardinality $|S|\le 4$ agree on all subsets $S\subseteq Z$. Cardinality $3$ is insufficient: on $Z=\{1,2,3,4\}$ with $y(\varnothing)=1$, $P_i=1$, $d_i=1$, $c_{12}=c_{34}=c_{14}=1$ ($A=1$), and $c_{23}=c_{13}=c_{24}=2$ ($B=2$), the orders $\pi=1234$ and $\pi'=2413$ agree on all $15$ subsets of size $|S|\le 3$ (each of the four triples has induced chain product $AB=2$ in both orders), yet diverge at $|S|=4$:
   $$y_\pi(\{1,2,3,4\}) = 1 + 4 + 9 + 8 + A^2 B = 24,\qquad y_{\pi'}(\{1,2,3,4\}) = 1 + 4 + 9 + 8 + A B^2 = 26.$$
3. *Division-free local rewriting:* Any two equivalent B1 orders on $k$ sites are connected by at most $2(k-1)^2$ local pair, triple, and quadruple factor replacements without division by small couplings.

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperI.vdf_I_bilateral_rank_one_factorization` and `vdf_I_four_switch_b1_sharp_separation` (`leanchecker` exit `0`).

---

## 3. Lattice-Aligned Volterra Limit and Cell-Blind Sub-Grid Ripples (`Prop. I.4`)

**Statement.**
1. On $Q=[u_0,u_1]\times[v_0,v_1]$ partitioned into an $n\times n$ grid with positive Lipschitz density $p$, weighting strict chains $(i_1<i_2,j_1<j_2)$ by $1$ and same-strip steps by $\alpha\in[0,1]$ gives quadratic $O(n^{-2})$ convergence to the Volterra response $r(u_1,v_1)=1-x\int_Q r\,\mathrm{d}\mu$ uniquely at $\alpha=\tfrac{1}{2}$ (since $([x^2]r_N^{(\alpha)})/M^2=\tfrac{1}{4}+\tfrac{2\alpha-1}{2n}+O(n^{-2})$).
2. For positive $2\times 2$ cell totals $\begin{psmallmatrix}c&d\\a&b\end{psmallmatrix}$ and $S_K(z):=(1-e^{-Kz/2})/(K/2)$ ($S_0(z)=z$), $S_K(a)S_K(d)=S_{-K}(b)S_{-K}(c)$ has a unique root $K\in\mathbb{R}$, preserved between min and max under contiguous block aggregation, and attained at an interior point $R(\xi,\eta)=K$ for every $p\in C^2(Q,(0,\infty))$ ($\mathrm{d}s^2=-4p\,\mathrm{d}u\,\mathrm{d}v$).
3. *Cell-blind counterworld:* On $[0,1]^2$, $F_{\delta,m}(u,v)=1+\delta\sin(2\pi m n u)\sin(2\pi m n v)$ ($|\delta|<1$, $m\in\mathbb{N}_{\ge 1}$) has identical uniform cell integrals $\tfrac{1}{4n^2}$ ($K=0$ on all $2\times 2$ blocks), while its grid-cross scalar curvature $R_{\delta,m}(0,0)=4\delta(2\pi m n)^2$ spans all of $\mathbb{R}$ as $(\delta,m)$ vary. $\square$
