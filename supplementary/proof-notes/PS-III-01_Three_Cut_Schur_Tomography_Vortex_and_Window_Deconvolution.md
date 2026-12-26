# Proof Sheet PS-III-01 — Macroscopic Three-Cut Schur Tomography, 3:1 Clamping Pincer, Vortex Purification, and Window Deconvolution

**Author:** LG · **Date:** 2026-12-26 · **Coverage:** *Naturalistic Mathematics III: From Exchange Networks to Tidal Geometry*, Propositions 1–5 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. Equal-Area Shear Blindness, Acute Triangle Barrier, and Four-Channel Bridge (`Props. III.1–III.2`)

1. *Area-clock blindness:* Any observable depending solely on $\det G(u)$ is identical on flat astigmatic propagation and a curved trace-free gravitational plane wave sharing the same cross-sectional area profile $\det G(u)$.
2. *Acute-cone barrier vs. 4-channel push-pull bridge:* On a passive 3-terminal resistance triangle ($t_1,t_2,t_3>0$), the effective resistance Gram matrix satisfies $0<G_{12}<\min(G_{11},G_{22})$ (strictly acute angles only), whereas an unweighted 4-channel push-pull bridge spans the full two-sided cone $|G_{12}|<\min(G_{11},G_{22})$.

---

## 2. Exact Flat Zero-Remainder Three-Cut Schur Residual (`Prop. III.3`)

**Statement.** For Gram matrices $(G_-,G_0,G_+)$ at $u_0-\Delta,u_0,u_0+\Delta$ ($\Delta>0$, $G_0\succ 0$), define $C_1:=(G_+-G_-)/(2\Delta)$, $C_2:=(G_++G_--2G_0)/(2\Delta^2)$, and
$$\mathcal{R}_\Delta(G) := C_2 - \frac{1}{4}\,C_1\,G_0^{-1}\,C_1.$$
On every vortex-free flat linear Jacobi bundle $J(u)=J_0+(u-u_0)B$ with $J_0\in\mathrm{GL}(n,\mathbb{R})$ and symmetric $S:=J_0^{\mathsf T}B=B^{\mathsf T}J_0$, $\mathcal{R}_\Delta(G)\equiv 0$ holds **identically for all $\Delta>0$ without truncation remainder**, while on smooth curved vortex-free bundles $\mathcal{R}_\Delta(G)=J_0^{\mathsf T}F(u_0)J_0+O(\Delta^2)$ with leading noise scale $5\eta/\Delta^2$.

**Proof.** Expanding $G(u_0\pm\Delta)=(J_0\pm\Delta B)^{\mathsf T}(J_0\pm\Delta B)=J_0^{\mathsf T}J_0\pm 2\Delta S+\Delta^2 B^{\mathsf T}B$ gives $G_0=J_0^{\mathsf T}J_0$, $C_1=2S$, and $C_2=B^{\mathsf T}B$. Since $S=B^{\mathsf T}J_0=J_0^{\mathsf T}B$, $\tfrac{1}{4}C_1 G_0^{-1}C_1 = S(J_0^{\mathsf T}J_0)^{-1}S = B^{\mathsf T}J_0 J_0^{-1}(J_0^{\mathsf T})^{-1}J_0^{\mathsf T}B = B^{\mathsf T}B = C_2$, so $\mathcal{R}_\Delta(G)=0$ for every $\Delta>0$. $\square$

---

## 3. Coupled-Channel $3{:}1$ Clamping Pincer, $-5/12$ Kron Warning, Vortex & Window Deconvolution (`Props. III.4–III.5`)

1. *$3{:}1$ free/clamped pincer:* For a monitored block $A$ coupled to an unobserved block $B$ with $G_{0,AB}=0$ ($G_0=\operatorname{diag}(G_{0,AA},G_{0,BB})\succ 0$) and cross-slope $C_{1,AB}=K$, the free sub-bridge residual shifts upward by $\mathcal{R}_\Delta(G_{AA})-[\mathcal{R}_\Delta(G)]_{AA}=+\tfrac{1}{4}K G_{0,BB}^{-1}K^{\mathsf T}\succeq 0$ at every $\Delta>0$, whereas the differential Schur-clamped channel $H(u)=G_{AA}(u)-G_{AB}(u)G_{BB}(u)^{-1}G_{BA}(u)$ shifts downward by $\lim_{\delta\downarrow 0}\mathcal{R}_\delta(H)-[\mathcal{R}_\Delta(G)]_{AA}=-\tfrac{3}{4}K G_{0,BB}^{-1}K^{\mathsf T}\preceq 0$, so $\tfrac{3}{4}\mathcal{R}_{\mathrm{free}}+\tfrac{1}{4}\mathcal{R}_{0,\mathrm{clamp}}=[\mathcal{R}_\Delta(G)]_{AA}$ (with explicit finite-$\Delta$ remainder $\tfrac{\Delta^2}{4(1+\Delta^2)}=\tfrac{1}{8}$ at $\Delta=1$ on $G(u)=\begin{psmallmatrix}1&u\\u&1+u^2\end{psmallmatrix}$).
2. *Spurious Markov–Kron hinge curvature:* Forcing $L_{13}(u)\equiv 0$ ($G_{13}^{\mathrm{Kron}}=G_{12}G_{23}/G_{22}$) on the flat 3-channel hinge $J(u)=I_3+u B$ ($B_{12}=B_{21}=B_{23}=B_{32}=\tfrac{1}{2}$) yields the spurious negative eigenvalue $-\tfrac{5}{12}$ on $(1,0,-1)^{\mathsf T}$ despite $\mathcal{R}_1(G)=0$.
3. *Bilocal vortex purification & uniform 3-cut window deconvolution:* Subtracting the skew bilocal overlap $\Omega_\Delta=(H_{-+}-H_{-+}^{\mathsf T})/(2\Delta)$ via $D_\Delta=\tfrac{1}{2}C_1-\Omega_\Delta$ makes $\mathcal{R}_\Delta^{\mathrm{corr}}=C_2-D_\Delta^{\mathsf T}G_0^{-1}D_\Delta\equiv 0$ on all flat twisted bundles. Under a symmetric detector window $K_w$ of variance $\sigma_w^2$, $G_{w,k}=G_k+\sigma_w^2 C_2$ leaves $W_{\mathrm{obs}}=(G_{w,+}+G_{w,-}-2G_{w,0})/(2\Delta^2)=C_2$ invariant; uniform subtraction $G_k^{\mathrm{deconv}}=G_{w,k}-\sigma_w^2 W_{\mathrm{obs}}$ at all three cuts restores $\mathcal{R}_\Delta^{\mathrm{corr}}\equiv 0$ (whereas center-only subtraction leaves $+\tfrac{\sigma_w^2}{\Delta^2}C_2$) and unmasks window-blurred point caustics via $\lambda_{\min}(G_0^{\mathrm{deconv,meas}})>\varepsilon_{G,w}$. $\square$

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperIII.vdf_III_three_cut_schur_pincer_and_window_deconvolution` (`leanchecker` exit `0`).
