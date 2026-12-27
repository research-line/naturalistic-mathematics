# Proof Sheet PS-IV-02 — Biased Min-Entropy Fibers, Three-Regime Single-Contact Horizons, and Drift-Calibrated Cyclotomic Readout

**Author:** LG · **Date:** 2026-12-27 · **Coverage:** *Naturalistic Mathematics IV: Arithmetic Clocks and Hidden Information*, Propositions 4–6 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. Min-Entropy Prior Robustness and Noisy Fiber-Probe Complexity (`Prop. IV.4`)

**Statement.** Let $n\ge 2$, $Y=X\bmod R(n)$, and $m=n/R(n)$.
1. For every prior $P$ on $\mathbb{Z}_n$ with $H_\infty(P)\ge\ln n-\delta$ ($\delta\ge 0$), $H(X\mid Y)\ge H_\infty(X\mid Y)\ge\max(0,\Lambda(n)-\delta)$, with $H(X\mid Y)=H_\infty(X\mid Y)$ iff every active conditional fiber is uniform on its support and all active fibers have the same support size (so non-integer $me^{-\delta}$ forces $H(X\mid Y)>\Lambda(n)-\delta$ strictly).
2. On an $m$-ary symmetric fiber channel ($m\ge 2$, $0<\varepsilon<(m-1)/m$, capacity $C_m(\varepsilon)=\ln m-h_2(\varepsilon)-\varepsilon\ln(m-1)>0$), achieving $P_e\le\alpha\in(0,1-1/m)$ requires $T\ge(\ln m-h_2(\alpha)-\alpha\ln(m-1))/C_m(\varepsilon)$, while ML plurality decoding obeys $P_e^{\mathrm{ML}}(T)\le(m-1)e^{-T E_B(m,\varepsilon)}$ with $E_B(m,\varepsilon)=-\ln\bigl(1-(\sqrt{1-\varepsilon}-\sqrt{\varepsilon/(m-1)})^2\bigr)>0$. $\square$

---

## 2. Sharp Three-Regime Single-Contact Horizon and Observer Memory (`Prop. IV.5`)

**Statement.** Under non-resetting binary probes $c_t=\mathbf{1}_{x_t=a_t}$ on $\mathbb{Z}_n$ ($n\ge 2$, $R=R(n)$, $m=n/R$):
1. Without proper coarse clocks, every deterministic adaptive strategy requires $n-1$ probes in the worst case, and $n-1$ suffice.
2. Given $y_0=x_0\bmod R$ and passive fixed contact $a_t\equiv 0$, worst-case identification requires and achieves $n-R(n)$ probes (witnessed at $T=n-R-1$ for $R<n$ by $\{1\bmod n,(1+R)\bmod n\}$).
3. Given $y_0=x_0\bmod R$ and adaptive contact choice $a_t$, worst-case identification requires and achieves $m-1=n/R(n)-1$ probes (attained by the $y_0$-conditioned non-feedback schedule $a_t=(y_0+tR+t)\bmod n$), and any deterministic Moore terminal-state observer requires at least $n$ reachable terminal states ($m$ on a fixed coset). $\square$

---

## 3. Two-Parameter Cyclotomic Chord Drift Cancellation (`Prop. IV.6`)

**Statement.** Under the lossy two-port subharmonic chord model $P_d=\gamma_0\eta^{d-1}\prod_{k=1}^{d-1}|1-e^{2\pi i k/d}|^2=\gamma_0\eta^{d-1}d^2$ ($d\ge 1$, unknown $\gamma_0,\eta>0$), the logarithmic Möbius readout $\mathcal{M}_n=\frac12\sum_{d\mid n}\mu(n/d)\ln P_d$ ($n\ge 2$) is independent of $\gamma_0$, satisfies $\mathcal{M}_n=\Lambda(n)+\frac12\varphi(n)\ln\eta$, and for any mixed-composite reference $m_{\mathrm{ref}}$ ($\omega(m_{\mathrm{ref}})\ge 2$, e.g. $m_{\mathrm{ref}}=6$) recovers $\widehat{\Lambda}(n):=\mathcal{M}_n-\frac{\varphi(n)}{\varphi(m_{\mathrm{ref}})}\mathcal{M}_{m_{\mathrm{ref}}}\equiv\Lambda(n)$ identically (whereas power-law detector nonlinearity $P_d\mapsto P_d^{1+a}$ lies in the mixed-composite nullspace, and fixed-precision reference errors scale by $\varphi(n)/\varphi(m_{\mathrm{ref}})$, `NG-IV-03`).

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperIV.vdf_IV_moebius_gain_cancellation_and_composite_loss_calibration` (`leanchecker` exit `0`). $\square$
