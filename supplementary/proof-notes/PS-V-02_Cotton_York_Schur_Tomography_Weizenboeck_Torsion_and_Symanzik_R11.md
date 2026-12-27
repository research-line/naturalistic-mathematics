# Proof Sheet PS-V-02 — Cotton–York Three-Cut Tomography, Weizenböck Torsion Fork, Symanzik Quartic Bounds, and Affine R11 Gate

**Author:** LG · **Date:** 2026-12-27 · **Coverage:** *Naturalistic Mathematics V: One Common Geometry for Different Fields*, Propositions 3–6 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. Non-Conformally-Flat 3D Cotton–York Profile and Three-Cut Schur Convergence (`Prop. V.3`)

**Statement.** On $g_{ij}(z)=\delta_{ij}+h_{ij}(z)$ ($z\in[0,1]$) with $h_{11}=-h_{22}=-\alpha_t z^2$ and $h_{12}=\frac16\varepsilon_c z^3$, the linearized 3D Riemann tidal matrix along $e_3$ and transverse linearized Ricci tensor coincide as $K_{ab}(z)=R_{ab}^{\mathrm{lin}}(z)=-\frac12\partial_z^2 h_{ab}(z)=\begin{psmallmatrix}\alpha_t&-\frac12\varepsilon_c z\\-\frac12\varepsilon_c z&-\alpha_t\end{psmallmatrix}$ with nonzero linearized Cotton–York eigenvalues $(+\frac12\varepsilon_c,-\frac12\varepsilon_c,0)$. For vortex-free paraxial Jacobi bundles $J_s''(z)+\lambda_s(ka)K(z)J_s(z)=0$ ($\lambda_s(ka)=1+\beta_s(ka)^2+O((ka)^4)$) across $z\in\{0,\Delta z,2\Delta z\}$ with non-caustic midpoint eikonal Gram matrix $G_0^{\mathrm{eik}}\succ 0$, Volume III's three-cut Schur residual $\mathcal{R}_{\Delta z}(G_s)$ vanishes identically when $K\equiv 0$ and converges to $\mathcal{R}_{\Delta z}(G_{\mathrm{eik}})$ at rate $O(|\beta_s|(ka)^2+(ka)^4)$ ($O((ka)^4)$ under Symanzik improvement $\beta_s=0$). $\square$

---

## 2. Weizenböck Helical Torsion Fork and Symanzik Quartic Birefringence Bounds (`Props. V.4–V.5`)

**Statement.**
1. *Torsion fork (`Z4`):* Under the coordinate-to-internal frame pullback $\psi_{\mathrm{int}}=E_{\mathrm{hel}}(q,z)\psi_{\mathrm{coord}}$, the teleparallel helical triad $E_{\mathrm{hel}}(q,z)$ ($\omega^{\mathrm{W}}\equiv 0$) satisfies $E_{\mathrm{hel}}^\top E_{\mathrm{hel}}=I_3$, $E_{\mathrm{hel}}^\top\partial_z E_{\mathrm{hel}}=q J_z$, $\|T_{(z)}\|_F^2=2q^2$, and $E_{\mathrm{hel}}^\top(-i\partial_z)(E_{\mathrm{hel}}\psi_{\mathrm{coord}})=(-i\partial_z-i q J_z)\psi_{\mathrm{coord}}$, splitting Spin-1 circular polarizations $v_\pm=(1,\mp i,0)^\top$ relative to the fixed coordinate (Levi-Civita-parallel) axes via $H_{\mathrm{frame}}v_\pm=(k_z\pm q)v_\pm$ (gap $2|q|$) while keeping the torsion-free exterior metric reference $H_{\mathrm{ext}}v_\pm=k_z v_\pm$ unsplit.
2. *Symanzik quartic bounds (`Z5`):* Staggered $(9/8,-1/8)$ and full-step $(4/3,-1/3)$ stencils cancel cubic $a^2 k^3$ dispersion identically, satisfy $|\hat k_{\mathrm{half}}^{\mathrm{Sym}}(k)-k|\le\frac{3}{512}a^4|k|^5$ and $|\hat k_{\mathrm{full}}^{\mathrm{Sym}}(k)-k|\le\frac{1}{18}a^4|k|^5$, and reduce small-$ka$ axial species birefringence to $\frac{11}{384}(ka)^4+O((ka)^6)$ and separable $S^2$ anisotropy to $\frac{1}{240}(ka)^4+O((ka)^6)$.

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperV.vdf_V_weizenboeck_torsion_fork_and_symanzik_quartic_cancellation` (`leanchecker` exit `0`).

---

## 3. Crosstalk-Immune Affine Two-Channel DC/AC Equivalence Gate (`Prop. V.6`, `R11`)

**Statement.** For dual-channel affine readout $y(\theta)=Ms(\theta)+b$ ($M\in\mathrm{GL}_2(\mathbb{R})$, $b\in\mathbb{R}^2$, $s(\theta)=(\alpha_{\mathrm{DC}}\theta,\alpha_{\mathrm{AC}}\theta)^\top$), three reference shots $y^{(0)}=b$, $y^{(1)}=Me_1+b$, $y^{(2)}=Me_2+b$ form $\widehat{M}=[y^{(1)}-y^{(0)}\ \ y^{(2)}-y^{(0)}]=M$, yielding exact noiseless recovery $\hat s=\widehat{M}^{-1}(y-y^{(0)})=s$ ($\Delta_{\mathrm{eq}}:=\hat s_1-\hat s_2=0\iff\alpha_{\mathrm{DC}}=\alpha_{\mathrm{AC}}$ for $\theta\neq 0$). Under Euclidean readout perturbations $\|\eta^{(r)}\|_2,\|\eta\|_2\le\varepsilon_y$ satisfying $2\sqrt{2}\,\|M^{-1}\|_2\,\varepsilon_y<1$ ($\sigma_{\min}(M)>2\sqrt{2}\,\varepsilon_y$), $\widetilde{M}$ remains invertible and $|\widetilde{\Delta}_{\mathrm{eq}}(\theta)-(\alpha_{\mathrm{DC}}-\alpha_{\mathrm{AC}})\theta|\le\frac{2\sqrt{2}\,\|M^{-1}\|_2\,\varepsilon_y}{1-2\sqrt{2}\,\|M^{-1}\|_2\,\varepsilon_y}(1+\sqrt{2}\,\|s(\theta)\|_2)=\frac{2\sqrt{2}\,\varepsilon_y(1+\sqrt{2}\,\|s(\theta)\|_2)}{\sigma_{\min}(M)-2\sqrt{2}\,\varepsilon_y}$. $\square$
