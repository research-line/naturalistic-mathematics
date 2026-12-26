# Proof Sheet PS-II-02 — Conditional Four-Rung Quantization Bridge, UV Entropy Chain, and Thermal Horizon

**Author:** LG · **Date:** 2026-12-26 · **Coverage:** *Naturalistic Mathematics II: Fields, Light, and the Quantum Threshold*, Propositions 6–8 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. Spectral Gap, Subtractive Ladder Equivalence, and Beam-Splitter Bifurcation (`Prop. II.6`)

1. *Finite cutoff entropy forces spectral gap:* For an additive energy submonoid $\mathcal{S}\subset[0,\infty)$ ($0\in\mathcal{S}$, $\mathcal{S}\neq\{0\}$), $D_0=\dim\mathcal{H}_{\le E_0}<\infty$ forbids any $0<e\le E_0/(D_0+1)$ in $\mathcal{S}$ (otherwise $0,e,\dots,(D_0+1)e$ yield $D_0+2$ orthogonal levels below $E_0$); if $S_{\mathrm{cut}}(E)<\infty$ for all $E>0$, $\Delta E:=\min(\mathcal{S}\setminus\{0\})>0$ is attained.
2. *Incommensurable counterwitness & subtractive characterization:* $\mathcal{S}_{1,\sqrt{2}}=\mathbb{N}_0+\sqrt{2}\mathbb{N}_0$ has $S_{\mathrm{cut}}(E)<\infty$ for all $E>0$ ($45$ levels $\le 10$) and gap $\Delta E=1$, yet $\sqrt{2}-1\notin\mathcal{S}_{1,\sqrt{2}}$. An additive submonoid $\mathcal{S}\subset[0,\infty)$ with gap $\Delta E=\min(\mathcal{S}\setminus\{0\})>0$ equals $\mathbb{N}_0\Delta E$ if and only if $\forall E\in\mathcal{S}\setminus\{0\}:\;E-\Delta E\in\mathcal{S}$ (proved by repeated subtraction leaving $E-\lfloor E/\Delta E\rfloor\Delta E\in\mathcal{S}\cap[0,\Delta E)=\{0\}$).
3. *Linear $U(2)$ beam-splitter algebra vs. Pauli truncation:* Commutation $[\hat H_A+\hat H_B,\hat J_y]=0$ forces $E_n=n\Delta E$. Two-level truncation ($c_2=0$) gives $P_{1,1}^{\mathrm{Pauli}}(\tfrac{\pi}{4})=1$, whereas linear mode covariance $\hat U_{\mathrm{BS}}(\theta)^\dagger\hat a_A\hat U_{\mathrm{BS}}(\theta)=\hat a_A\cos\theta-\hat a_B\sin\theta$ on the finite Fock core $\mathcal{D}_{\mathrm{fin}}$ differentiates at $\theta=0$ to $(c_{n+1}-c_n)=1$, forcing $c_n=n$ ($N_{\max}=\infty$) and Hong–Ou–Mandel cancellation $P_{1,1}^{\mathrm{HOM}}(\tfrac{\pi}{4})=0$. Both $g_{AB}^{(2)}(0)<1$ and $P_{AB}^{\mathrm{Pauli}}-P_{AB}^{\mathrm{HOM}}>0$ persist for all $\eta_A,\eta_B\in(0,1]$ and dark-count rates $d_A,d_B\in[0,1)$. $\square$

---

## 2. Continuity-Free Darboux–Cauchy Planck Universality (`Prop. II.7`)

**Statement.** If $\Delta:(0,\infty)\to(0,\infty)$ satisfies sum-frequency conservation $\Delta(\omega_1+\omega_2)=\Delta(\omega_1)+\Delta(\omega_2)$ and strict vacuum positivity $\Delta(\omega)>0$ for all $\omega_1,\omega_2>0$, then without any continuity or measurability hypothesis, $\Delta(\omega)=\hbar\omega$ ($\hbar:=\Delta(1)>0$) for all $\omega>0$.

**Proof.** For $0<x<z$, positivity $\Delta(z-x)>0$ yields strict monotonicity $\Delta(z)=\Delta(x)+\Delta(z-x)>\Delta(x)$. Induction gives $\Delta(m\omega)=m\Delta(\omega)$ and $\Delta(\tfrac{m}{n})=\tfrac{m}{n}\Delta(1)=\tfrac{m}{n}\hbar$ for all $\tfrac{m}{n}\in\mathbb{Q}_{>0}$. Approximating arbitrary $\omega\in(0,\infty)$ by rationals $q_k\uparrow\omega$ and $r_k\downarrow\omega$ traps $\hbar q_k=\Delta(q_k)<\Delta(\omega)<\Delta(r_k)=\hbar r_k$, squeezing $\Delta(\omega)=\hbar\omega$. $\square$

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperII.vdf_II_subtractive_ladder_and_darboux_planck_universality` (`leanchecker` exit `0`).

---

## 3. Three-Ensemble UV Entropy Hierarchy and Displaced-Thermal Horizon (`Prop. II.8`)

1. *Remainder-free UV entropy inequality:* On $\hat H=\hbar\omega_0\sum_{k=1}^\infty k\hat n_k$, for every integer $N\ge 1$,
   $$S_{\mathrm{micro}}(N)=\log_2 p(N) < S_{\mathrm{cut}}(N)=\log_2\sum_{m=0}^N p(m) < S_{\mathrm{can}}(N) < \frac{\pi}{\ln 2}\sqrt{\frac{2N}{3}},$$
   (at $N=10$: $5.3923 < 7.1189 < 9.6806 < 11.7025$ bits), with diverging subdominant terms $-\log_2 N$, $-\tfrac{1}{2}\log_2 N$, and $-\tfrac{1}{4}\log_2 N$.
2. *Quasifree displaced-thermal hopping horizon:* On the 1D chain $\hat H=\hbar\omega_0\sum_m\hat n_m-\hbar g\sum_m(\hat a_m^\dagger\hat a_{m+1}+\mathrm{h.c.})$ ($\omega_0\ge 2g$), $u_n(t)=e^{-i\omega_0 t}i^n J_n(2gt)$ satisfies $0<|J_n(2gt)|\le(gt)^n/n!$ ($0<2gt\le n$). In the stationary homogeneous thermal state of mean site occupation $\bar n_{\mathrm{th}}\ge 0$, equal-prior discrimination of a displaced origin pulse ($|\alpha|^2=M$) at site $n$ obeys
   $$\frac{1}{2}\left(1-\sqrt{1-\exp\!\left(-\frac{M J_n(2gt)^2}{2\bar n_{\mathrm{th}}+1}\right)}\right) \le P_{\mathrm{err}}^{\min,\mathrm{th}}(n,t,M;\bar n_{\mathrm{th}}) \le \frac{1}{2}\exp\!\left(-\frac{M J_n(2gt)^2}{(\sqrt{\bar n_{\mathrm{th}}+1}+\sqrt{\bar n_{\mathrm{th}}})^2}\right). \quad\square$$
