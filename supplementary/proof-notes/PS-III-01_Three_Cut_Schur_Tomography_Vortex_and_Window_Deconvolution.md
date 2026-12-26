# Proof Sheet PS-III-01 — Macroscopic Three-Cut Schur Tomography, 3:1 Clamping Pincer, Vortex Purification, and Window Deconvolution

**Author:** Lukas Geiger · **Date:** 2026-12-26 · **Coverage:** *Naturalistic Mathematics III: From Exchange Networks to Tidal Geometry*, Propositions 1–5 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. Equal-Area Shear Blindness, Acute Triangle Barrier, and Four-Channel Bridge (`Props. III.1–III.2`)

1. *Area-clock blindness:* Any observable depending solely on $\det G(u)$ is identical on flat astigmatic propagation and a curved trace-free gravitational plane wave sharing the same cross-sectional area profile $\det G(u)$.
2. *Acute-cone barrier vs. 4-channel push-pull bridge:* On a passive 3-terminal resistance triangle ($t_1,t_2,t_3>0$), the effective resistance Gram matrix satisfies $0<G_{12}<\min(G_{11},G_{22})$ (strictly acute angles only), whereas a 4-channel push-pull bridge spans the full two-sided cone $|G_{12}|<\min(G_{11},G_{22})$ (with shared symmetric crosstalk $K_\varepsilon$ detected by the $(0^\circ,22.5^\circ,45^\circ)$ null functional $(1-\sqrt{2})\tfrac{\varepsilon}{1-\varepsilon^2}\operatorname{tr}\widehat G(u)$).

---

## 2. Exact Flat Zero-Remainder Three-Cut Schur Residual (`Prop. III.3`)

**Statement.** For Gram matrices $(G_-,G_0,G_+)$ at $u_0-\Delta,u_0,u_0+\Delta$ ($\Delta>0$, $G_0\succ 0$), define $C_1:=(G_+-G_-)/(2\Delta)$, $C_2:=(G_++G_--2G_0)/(2\Delta^2)$, and
$$\mathcal{R}_\Delta(G) := C_2 - \frac{1}{4}\,C_1\,G_0^{-1}\,C_1.$$
On every vortex-free flat linear Jacobi bundle $J(u)=J_0+(u-u_0)B$ with $J_0\in\mathrm{GL}(n,\mathbb{R})$ and symmetric $S:=J_0^{\mathsf T}B=B^{\mathsf T}J_0$, $\mathcal{R}_\Delta(G)\equiv 0$ holds **identically for all $\Delta>0$ without truncation remainder**, while on smooth curved vortex-free bundles $\mathcal{R}_\Delta(G)=J_0^{\mathsf T}F(u_0)J_0+O(\Delta^2)$ with leading noise scale $5\eta/\Delta^2$.

**Proof.** Expanding $G(u_0\pm\Delta)=(J_0\pm\Delta B)^{\mathsf T}(J_0\pm\Delta B)=J_0^{\mathsf T}J_0\pm 2\Delta S+\Delta^2 B^{\mathsf T}B$ gives $G_0=J_0^{\mathsf T}J_0$, $C_1=2S$, and $C_2=B^{\mathsf T}B$. Since $S=B^{\mathsf T}J_0=J_0^{\mathsf T}B$, $\tfrac{1}{4}C_1 G_0^{-1}C_1 = S(J_0^{\mathsf T}J_0)^{-1}S = B^{\mathsf T}J_0 J_0^{-1}(J_0^{\mathsf T})^{-1}J_0^{\mathsf T}B = B^{\mathsf T}B = C_2$, so $\mathcal{R}_\Delta(G)=0$ for every $\Delta>0$. $\square$

---

## 3. Coupled-Channel $3{:}1$ Clamping Pincer, $-5/12$ Kron Warning, Vortex & Window Deconvolution (`Props. III.4–III.5`)

1. *$3{:}1$ free/clamped pincer:* For a monitored block $A$ coupled to an unobserved block $B$ with $G_{0,AB}=0$ ($G_0=\operatorname{diag}(G_{0,AA},G_{0,BB})\succ 0$) and cross-slope $C_{1,AB}=K$, the free sub-bridge residual shifts upward by $\mathcal{R}_\Delta(G_{AA})-[\mathcal{R}_\Delta(G)]_{AA}=+\tfrac{1}{4}K G_{0,BB}^{-1}K^{\mathsf T}\succeq 0$ at every $\Delta>0$, whereas the differential Schur-clamped channel $H(u)=G_{AA}(u)-G_{AB}(u)G_{BB}(u)^{-1}G_{BA}(u)$ shifts downward by $\lim_{\delta\downarrow 0}\mathcal{R}_\delta(H)-[\mathcal{R}_{0^+}(G)]_{AA}=-\tfrac{3}{4}K G_{0,BB}^{-1}K^{\mathsf T}\preceq 0$, so $\tfrac{3}{4}\mathcal{R}_\Delta(G_{AA})+\tfrac{1}{4}\mathcal{R}_\Delta(G/G_{BB})=[\mathcal{R}_\Delta(G)]_{AA}+O(\Delta^2)$ (with explicit finite-$\Delta$ remainder $\tfrac{\Delta^2}{4(1+\Delta^2)}=\tfrac{1}{8}$ at $\Delta=1$ on $J(u)=\begin{psmallmatrix}1&u\\0&1\end{psmallmatrix}$).
2. *Spurious Markov–Kron hinge curvature:* Forcing $L_{13}(u)\equiv 0$ ($G_{13}^{\mathrm{Kron}}=G_{12}G_{23}/G_{22}$) on the flat 3-channel hinge witness $J(u)=I_3+u B$ ($B_{12}=B_{21}=B_{23}=B_{32}=\tfrac{1}{2}$) at $\Delta=1$ yields the spurious negative eigenvalue $-\tfrac{5}{12}$ on $(1,0,-1)^{\mathsf T}$ despite $\mathcal{R}_1(G)=0$.
3. *Bilocal vortex purification & uniform 3-cut window deconvolution:* From $H_{-+}:=J(u_0-\Delta)^{\mathsf T}J(u_0+\Delta)$, defining the skew-symmetric bilocal vorticity $\Omega_\Delta:=(H_{-+}-H_{-+}^{\mathsf T})/(4\Delta)\in\mathfrak{so}(n)$ and $D_\Delta:=\tfrac{1}{2}C_1+\Omega_\Delta$ yields $D_\Delta=J_0^{\mathsf T}J_0'$ on every flat twisted bundle $J(u)=J_0+(u-u_0)J_0'$, making $\mathcal{R}_\Delta^{\mathrm{corr}}:=C_2-D_\Delta^{\mathsf T}G_0^{-1}D_\Delta\equiv 0$ identically for all $\Delta>0$ (for example, on the pure flat vortex witness $J(u)=I_2+u B$ with $B=\begin{psmallmatrix}0&-1\\1&0\end{psmallmatrix}$, $G_0=I_2$, $C_1=0$, $C_2=B^{\mathsf T}B=I_2$, $H_{-+}-H_{-+}^{\mathsf T}=4\Delta B$, $\Omega_\Delta=B$, $D_\Delta=B$, and $\mathcal{R}_\Delta^{\mathrm{corr}}=I_2-B^{\mathsf T}I_2 B=0$, whereas unpurified $\mathcal{R}_\Delta=I_2\neq 0$). Under a symmetric detector window $K_w$ of variance $\sigma_w^2$, $G_{w,k}=G_k+\sigma_w^2 C_2$ leaves $C_2(G_w)=C_2$ and $\Omega_{\Delta,w}=\Omega_\Delta$ invariant; uniform subtraction $G_k^{\mathrm{deconv}}:=G_{w,k}-\sigma_w^2 C_2(G_w)$ at all three cuts restores $\mathcal{R}_\Delta^{\mathrm{corr}}(G^{\mathrm{deconv}};H_{-+,w})\equiv 0$ (whereas center-only subtraction leaves $+\tfrac{\sigma_w^2}{\Delta^2}C_2$), and passing the one-sided reserve gate $\mu_{\mathrm{m}}^{\mathrm{deconv}}:=\lambda_{\min}(G_0^{\mathrm{deconv,meas}})>\varepsilon_{G,w}:=(1+\tfrac{2\sigma_w^2}{\Delta^2})\varepsilon_G$ certifies positive definiteness $G_0^{\mathrm{deconv}}\succ 0$ (whereas window-hidden point caustics $J(u)=(u-u_0)J_0'$, $\det G_0=0$, where raw $G_{w,0}=\sigma_w^2 C_2\succ 0$ appears nonsingular, have $G_0^{\mathrm{deconv}}=0$ and necessarily fail the gate with $\mu_{\mathrm{m}}^{\mathrm{deconv}}\le\varepsilon_{G,w}$, a one-sided warning of insufficient certified invertibility reserve). $\square$

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperIII.vdf_III_three_cut_schur_pincer_and_window_deconvolution` (`leanchecker` exit `0`).
