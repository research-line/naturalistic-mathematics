# Proof Sheet PS-VI-01 — Kirchhoff–Kron Min-Cut Relaxation, Four-Region Cut Uncrossing, Discrete AME(4,3), and Gaussian $I_3$ Fork

**Author:** LG · **Date:** 2026-12-27 · **Coverage:** *Naturalistic Mathematics VI: Resistance, Information, and Holographic Geometry*, Propositions 1–3 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. Graph-Bound Kron–Min-Cut Relaxation and Sharp Unit-Star Ratio (`Prop. VI.1`)

**Statement.** On a finite undirected network $G=(V,E,c)$ ($c_e\ge 0$, $V=\partial V\sqcup I$) with invertible interior Laplacian block $L_{II}$, the Schur complement $L_{\mathrm{Kron}}=L_{BB}-L_{BI}L_{II}^{-1}L_{IB}$ satisfies for every $A\subseteq\partial V$ ($b_A=\mathbf{1}_A$):
$$S_{\mathrm{cut}}^{\mathrm{Kron}}(A):=b_A^\top L_{\mathrm{Kron}}b_A = \min_{u|_{\partial V}=b_A}\sum_{\{x,y\}\in E}c_{xy}(u_x-u_y)^2 \le S_{\mathrm{cut}}^G(A).$$
On unit stars $K_{1,m}$ ($m\ge 3$, $1\le k<m$), $S_{\mathrm{cut}}^{\mathrm{Kron}}(A)=k(m-k)/m < \min(k,m-k)=S_{\mathrm{cut}}^{K_{1,m}}(A)$ with sharp ratio floor $1/2$ attained at even $m=2k$ (and strict inequality on every unit-conductance $L$-edge path of length $L\ge 2$ where $S_{\mathrm{cut}}^{\mathrm{Kron}}/S_{\mathrm{cut}}^G=1/L$).

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperVI.vdf_VI_kron_dirichlet_relaxation_and_strict_star_deficit` (`leanchecker` exit `0`).

---

## 2. Combinatorial Four-Region Cut Uncrossing and MMI Non-Positivity (`Prop. VI.2`)

**Statement.** For pairwise disjoint boundary regions $A,B,C\subseteq\partial V$ (with purifying complement $D:=\partial V\setminus(A\cup B\cup C)$) and pairwise bulk cuts $X,Y,Z\subseteq V$ satisfying $(X\cap\partial V,Y\cap\partial V,Z\cap\partial V)=(A\cup B,B\cup C,C\cup A)$, defining $U_A=(X\setminus Y)\cap Z$, $U_B=(X\cap Y)\setminus Z$, $U_C=(Y\cap Z)\setminus X$, and $U_{ABC}=X\cup Y\cup Z$ preserves all four boundary traces $(U_A\cap\partial V,U_B\cap\partial V,U_C\cap\partial V,U_{ABC}\cap\partial V)=(A,B,C,A\cup B\cup C)$ and satisfies edgewise $|\mathbf{1}_{U_A}(x)-\mathbf{1}_{U_A}(y)|+|\mathbf{1}_{U_B}(x)-\mathbf{1}_{U_B}(y)|+|\mathbf{1}_{U_C}(x)-\mathbf{1}_{U_C}(y)|+|\mathbf{1}_{U_{ABC}}(x)-\mathbf{1}_{U_{ABC}}(y)|\le|\mathbf{1}_X(x)-\mathbf{1}_X(y)|+|\mathbf{1}_Y(x)-\mathbf{1}_Y(y)|+|\mathbf{1}_Z(x)-\mathbf{1}_Z(y)|$ (with exact Boolean defect $0$ on $44$ and $2$ on $20$ of the $64$ bit-pairs in $\{0,1\}^3\times\{0,1\}^3$), proving monogamy of mutual information $I_3^{\mathrm{cut}}(A:B:C)\le 0$ universally (with $I_3^{\mathrm{cut}}=0$ for minimizing $(X,Y,Z)$ iff the uncrossed four-tuple consists of individually minimizing cuts and every positive-conductance edge avoids the $20$ strict-contraction bit pairs).

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperVI.vdf_VI_four_region_cut_uncrossing_and_mmi_nonpositivity` (`leanchecker` exit `0`).

---

## 3. Isometric Quantum Error-Correcting AME(4,3) Versus Harmonic Gaussian $I_3>0$ (`Prop. VI.3`)

**Statement.**
1. *Exact RT saturation on $K_{1,4}$ (`AME(4,3)`):* All $12$ ordered two-coordinate projections of $(i,j)\mapsto(i,j,(i+j)\bmod 3,(i+2j)\bmod 3)$ on $\mathbb{Z}_3^2$ are bijective, so $|\Psi_{\mathrm{AME}}\rangle=\frac13\sum_{i,j\in\mathbb{Z}_3}|i,j,i+j,i+2j\rangle$ satisfies $S(\rho_R)=\min(|R|,4-|R|)\ln 3=S_{\mathrm{cut}}^{K_{1,4}}(R)\ln 3$ on all $16$ boundary subsets $R\subseteq\{1,2,3,4\}$ (single-qutrit marginals $I_3/3$) and $I_3^{\mathrm{AME}}(A:B:C)=-2\ln 3<0$.
2. *Harmonic Gaussian sign reversal (`NG-VI-02`):* The $S_4$-symmetric 5-mode harmonic oscillator ground state of $K(\omega_0)=\omega_0^2 I_5+L_{K_{1,4}}$ satisfies $\nu_3(\omega_0)>\nu_1(\omega_0)$ ($S(ABC)>S(D)$) and yields $I_3^{\mathrm{Gauss}}(A:B:C)>0$ across all tested masses $\omega_0\in\{0.005,0.02,0.10,0.50,1.0,2.5,5.0\}$ (IR divergence $\frac12\ln(1/\omega_0)+O(1)$, UV decay $+\frac{3\ln(4/3)}{16\omega_0^4}+O(\omega_0^{-6}\ln\omega_0)>0$, and $+0.05669232$ in the separate Dirichlet-pinned $\omega_0=0$ four-mode model); even on the pure 4-mode Kron-reduced boundary Gaussian control $K_{\mathrm{Kron}}(\omega_0)=\omega_0^2 I_4+(I_4-\frac14 J_4)$ ($S(ABC)=S(D)$), $I_3^{\mathrm{Kron}}(\omega_0)>0$ holds across all seven grid points with UV expansion $+\frac{3\ln(4/3)}{64\omega_0^4}+O(\omega_0^{-6})>0$ as $\omega_0\to\infty$, demonstrating that non-monogamous $I_3>0$ persists on pure Gaussian boundary states and is not merely an artifact of tracing out the bulk hub (`NG-VI-02`). $\square$
