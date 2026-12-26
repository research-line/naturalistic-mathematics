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
2. *Parallel profile degeneracy:* On an acyclic internal switch graph ($R_S=(I-B L_S)^{-1}B$), if two internal sites share proportional baseline outer profiles $A_2=\gamma A_1\neq 0$ ($A_i:=B e_i e_i^{\mathsf T}B$), any joint set function $f(\{1,2\})\neq f(\{1\})+f(\{2\})$ preserves bilateral null tests along every insertion edge while breaking additivity.
3. *Sharp $(k+2)$-cycle threshold:* On a directed $(k+2)$-cycle with unit edge weights and active switch gains $\tfrac{1}{2}$, $R_S=(I-B L_S)^{-1}B$ satisfies bilateral null tests on all subsets and has zero return $(R_S)_{ii}=0$ at every unswitched site $i\notin S$ whenever $|S|\le k$, yet closes a nonzero return path $(R_S)_{qq}=(\tfrac{1}{2})^{k+1}\neq 0$ at the remaining unswitched site $q$ as soon as $|S|=k+1$.

---

## 2. Ordered B1 Product Law, Sharp Four-Switch Threshold, and Perturbation Stability (`Props. I.2–I.3`)

**Statement.** Under fixed scalar switch gains, acyclic internal transfer, and visible single-site responses ($D_{\{i\}}\neq 0$), every nonempty active subset $T=\{i_1\prec\dots\prec i_r\}$ admits the ordered product increment
$$D_T = P_{i_1}\prod_{s=1}^r d_{i_s}\prod_{s=1}^{r-1} c_{i_s i_{s+1}},\qquad c_{ij}=c_{ji}\in\mathbb{R}.$$
1. *Pair insufficiency (`3-vs-2` witness):* On $3$ switches with $P_i=1$ and baseline $0$, $(d_i,c_{ij})=(1,0)$ and $(2,-\tfrac{1}{2})$ yield identical empty and pair responses ($y(T)=2$ on every pair $|T|=2$), yet diverge on the full triple ($3$ vs. $6-6+2=2$); pair sufficiency requires baseline $y(\varnothing)$ plus single-switch readouts $|T|=1$.
2. *Sharp 4-switch separation:* Two B1 networks agreeing on all subsets of cardinality $|S|\le 4$ (including $\varnothing$) agree on all subsets $S\subseteq Z$. Cardinality $3$ is insufficient: on $Z=\{1,2,3,4\}$ with $y(\varnothing)=1$, $P_i=1$, $d_i=1$, $c_{12}=c_{34}=c_{14}=1$ ($A=1$), and $c_{23}=c_{13}=c_{24}=2$ ($B=2$), the orders $\pi=1234$ and $\pi'=2413$ agree on all $15$ subsets of size $|S|\le 3$ (each of the four triples has induced chain product $AB=2$ in both orders), yet diverge at $|S|=4$:
   $$y_\pi(\{1,2,3,4\}) = 1 + 4 + 9 + 8 + A^2 B = 24,\qquad y_{\pi'}(\{1,2,3,4\}) = 1 + 4 + 9 + 8 + A B^2 = 26.$$
3. *Division-free local rewriting & noisy perturbation bound:* Any two equivalent B1 orders on $k$ sites are connected by at most $2(k-1)^2$ local pair, triple, and quadruple factor replacements without division by small couplings. Under single-site visibility floor $\|D_{\{i\}}\|_\infty,\|D'_{\{i\}}\|_\infty\ge\gamma>0$, joint order-four upper bound $\|D_T\|_\infty,\|D'_T\|_\infty\le M$ ($M\ge 1$, $1\le |T|\le 4$), and subset noise $\|y(T)-y'(T)\|_\infty\le\delta$ ($|T|\le 4$, including $\varnothing$), normalized singletons $\|P_i-P'_i\|_\infty\le E$ and pair weights $|w_{ij}-w'_{ij}|\le mE$ satisfy every local pair/triple/quadruple replacement rule up to $e=4mE$, bounding higher-order deviations linearly in $\delta$ with explicit constants depending on $(n,m,M,\gamma)$; finite-precision pair-interval certification propagates correlated error symbols outward into fresh noise symbols and requires every denominator enclosure $|d_i(\xi)|\ge a_*>0$ to exclude $0$ (returning `OPEN/UNCERTIFIED` fail-closed whenever $0$ lies in any denominator enclosure).

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperI.vdf_I_bilateral_rank_one_factorization` and `vdf_I_four_switch_b1_sharp_separation` (`leanchecker` exit `0`).

---

## 3. Lattice-Aligned Volterra Limit and Cell-Blind Sub-Grid Ripples (`Prop. I.4`)

**Statement.**
1. *Variable-density midpoint convergence vs. uniform-density second-order expansion:* On $Q=[u_0,u_1]\times[v_0,v_1]$ partitioned into an $n\times n$ grid with arbitrary positive Lipschitz density $p$, weighting strict chains $(i_1<i_2,j_1<j_2)$ by $1$ and same-strip steps by $\alpha\in[0,1]$ converges to the continuum Volterra response $r(u_1,v_1)=1-x\int_Q r\,\mathrm{d}\mu$ ($\mathrm{d}\mu=p\,\mathrm{d}u\,\mathrm{d}v$) at quadratic rate $O(n^{-2})$ uniquely at $\alpha=\tfrac{1}{2}$, whereas $\alpha\neq\tfrac{1}{2}$ incurs an $O(|\alpha-\tfrac{1}{2}|n^{-1})$ bias; in the special case of uniform density $p\equiv p_0$ (total mass $M=p_0|Q|$), the exact second-order Taylor coefficient equals $([x^2]r_N^{(\alpha)})/M^2=\tfrac{1}{4}(1-\tfrac{1}{n})^2+\alpha(\tfrac{1}{n}-\tfrac{1}{n^2})=\tfrac{1}{4}+\tfrac{2\alpha-1}{2n}+\tfrac{1-4\alpha}{4n^2}$.
2. *Unique $2\times 2$ curvature root:* For positive $2\times 2$ cell density totals $\begin{psmallmatrix}c&d\\a&b\end{psmallmatrix}$ and $S_K(z):=(1-e^{-Kz/2})/(K/2)$ ($S_0(z)=z$), $S_K(a)S_K(d)=S_{-K}(b)S_{-K}(c)$ has a unique root $K\in\mathbb{R}$, preserved between blockwise min and max under contiguous aggregation, and attained at an interior point $R(\xi,\eta)=K$ for every $p\in C^2(Q,(0,\infty))$ under $\mathrm{d}s^2=-F\,\mathrm{d}u\,\mathrm{d}v=-4p\,\mathrm{d}u\,\mathrm{d}v$ ($R=\tfrac{4}{F}\partial_u\partial_v\ln F=\tfrac{1}{p}\partial_u\partial_v\ln p$).
3. *Cell-blind counterworld:* On $[0,1]^2$, the metric factor $F_{\delta,m}(u,v)=1+\delta\sin(2\pi m n u)\sin(2\pi m n v)$ ($|\delta|<1$, $m\in\mathbb{N}_{\ge 1}$) has cell integral $\iint_{Q_{ij}}F_{\delta,m}\,\mathrm{d}u\,\mathrm{d}v=\tfrac{1}{n^2}$ and corresponding density cell integral $\iint_{Q_{ij}}p_{\delta,m}\,\mathrm{d}u\,\mathrm{d}v=\tfrac{1}{4n^2}$ on every cell ($K=0$ on all $2\times 2$ blocks), while its grid-cross scalar curvature $R_{\delta,m}(0,0)=4\delta(2\pi m n)^2$ spans all of $\mathbb{R}$ as $(\delta,m)$ vary. $\square$
