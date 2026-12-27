# Proof Sheet PS-V-01 — Cartan–Wilson Frame Gauge Invariance, Conformal Weight Fork, and Sheared Four-Sector Cone Universality

**Author:** LG · **Date:** 2026-12-27 · **Coverage:** *Naturalistic Mathematics V: One Common Geometry for Different Fields*, Propositions 1–2 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. Local $\mathrm{O}(3)$ Triad Gauge Invariance and $3+1$ Conformal Weight Fork (`Prop. V.1`)

**Statement.** Let $E\in\mathrm{GL}_3(\mathbb{R})$ with $G=E^\top E$ and $G^{-1}=E^{-1}E^{-\top}$.
1. *Frame invariance (`Z0`):* For every $R\in\mathrm{O}(3)$, $(RE)^\top(RE)=E^\top E$, $(E^\top E)(E^{-1}E^{-\top})=I_3$, and pure-gauge plaquette transporters $U_{k\to m}=R_m R_k^\top$ around a 4-corner loop satisfy $U_{3\to 0}U_{2\to 3}U_{1\to 2}U_{0\to 1}=I_3$.
2. *Conformal Lagrangian weight fork (`Z1`):* Under $g_{\mu\nu}=\Omega^2\eta_{\mu\nu}$ ($\Omega>0,\Omega\neq 1$), $\sqrt{|\det g|}=\Omega^4$ and $g^{\mu\nu}=\Omega^{-2}\eta^{\mu\nu}$, so the coordinate Maxwell Lagrangian density weight is $\sqrt{|\det g|}g^{00}(-g^{11})=1$, whereas the massless scalar kinetic density weight scales as $\sqrt{|\det g|}g^{00}=\Omega^2\neq 1$.

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperV.vdf_V_cartan_wilson_so3_metric_invariance_and_conformal_fork` (`leanchecker` exit `0`).

---

## 2. Principal-Symbol Universality Across Four Spin Sectors on Sheared Triads (`Prop. V.2`)

**Statement.** Under canonical unit temporal kinetic normalization in common internal clock units and minimal coupling through the positive-definite cell-reconstructed metric Hodge dual $\star_e$ ($q=(E^{-1})^\top k$, $\mathcal{Q}_G(k)=k^\top G^{-1}k=\|q\|_2^2$):
1. *Maxwell (`1` gauge + `2` transverse):* $M_i^m(k)=\mathcal{Q}_G(k)\delta_i^m-k_i(G^{-1}k)^m$ obeys $M(k)k=0$ and $M(k)A=\mathcal{Q}_G(k)A$ on the 2D metric-transverse plane $k^\top G^{-1}A=0$ ($k\neq 0$).
2. *Exterior Dirac–Kähler (`8` components) and linearized Einstein Spin-2 (`3+1+2` on $S^2(\mathbb{R}^3)$):* $W(q)=(q\wedge\cdot)$ satisfies $W(q)^2=0$ and $D_{\mathrm{DK}}(q)^2=(W(q)+W(q)^\top)^2=\mathcal{Q}_G(k)I_8$. For $k\neq 0$, twice the linearized 3D Einstein symbol $L_G[h](k)$ decomposes $S^2(\mathbb{R}^3)$ $\langle\cdot,\cdot\rangle_G$-orthogonally into the 3D gauge kernel $\mathcal{V}_{\mathrm{gauge}}(k)$ ($0$, removed by $\delta G_{0i}=0$ and residual synchronous gauge), the 1D transverse trace $\mathbb{R}h^{\mathrm{tr}}(k)$ ($-\mathcal{Q}_G(k)$, removed by $\delta G_{00}=0$), and the 2D physical $G$-transverse-traceless plane $\mathcal{V}_{\mathrm{TT}}(k)$ ($+\mathcal{Q}_G(k)$).
3. *Sheared witness (`Z2`):* At $G_{\mathrm{Z2}}^{-1}=\begin{psmallmatrix}1&1/2&0\\1/2&1&0\\0&0&1\end{psmallmatrix}$ and $k=(\kappa,\kappa,0)^\top$ ($\kappa\neq 0$), all four physical cones give $\omega^2=3\kappa^2$, whereas naive Euclidean diagonal Hodge weights give $2\kappa^2$ ($1/3$ defect in $\omega^2$, $18.35\%$ in $c$; partial $\star_1$-only diagonalization splits transverse Maxwell modes into $\frac32\kappa^2$ and $3\kappa^2$).

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperV.vdf_V_sheared_principal_symbol_universality` (`leanchecker` exit `0`). $\square$
