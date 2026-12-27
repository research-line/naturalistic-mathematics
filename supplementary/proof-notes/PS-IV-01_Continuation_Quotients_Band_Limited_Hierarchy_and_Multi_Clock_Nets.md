# Proof Sheet PS-IV-01 — Continuation-Stable Quotients, Band-Limited von Mangoldt Hierarchy, and Multi-Clock Exchange Networks

**Author:** LG · **Date:** 2026-12-27 · **Coverage:** *Naturalistic Mathematics IV: Arithmetic Clocks and Hidden Information*, Propositions 1–3 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. Divisor Quotient Lattice Versus Non-Congruent Threshold Sensors (`Prop. IV.1`)

**Statement.** On $\mathbb{Z}_n=\{0,\dots,n-1\}$ ($n\ge 2$) under $S(x)=(x+1)\bmod n$:
1. A surjective readout $\pi:\mathbb{Z}_n\to Y$ is continuation-stable ($\pi(x)=\pi(x')\implies\pi(S(x))=\pi(S(x'))$) iff $d:=|Y|$ divides $n$ and there exists a unique normalized bijection $\iota:Y\to\mathbb{Z}_d$ with $\iota(\pi(0))=0$ such that $\iota(\pi(x))=x\bmod d$ (or up to cyclic shift in $\mathbb{Z}_d$ without basepoint normalization).
2. For any family $\mathcal{D}\subseteq\{d\mid n:d<n\}$ with $R_{\mathcal{D}}(n)=\operatorname{lcm}(\mathcal{D})$, observing $(\pi_d(S^t(X_0)))_{t\ge 0,d\in\mathcal{D}}$ under $X_0\sim\mathrm{Unif}(\mathbb{Z}_n)$ partitions $\mathbb{Z}_n$ into $R_{\mathcal{D}}(n)$ cosets of size $n/R_{\mathcal{D}}(n)$ and leaves conditional Shannon entropy $\ln(n/R_{\mathcal{D}}(n))$.
3. *Counterwitness:* The non-continuation-stable half-arc indicator $h(x)=\mathbf{1}_{\{3,4,5\}}(x)$ on $\mathbb{Z}_6$ ($|Y|=2<6$) separates all $6$ initial states in $3$ readings (`000, 001, 011, 111, 110, 100`). $\square$

---

## 2. Band-Limited Hierarchy and Sharp Half-Period Stabilization (`Prop. IV.2`)

**Statement.** Let $\mathcal{D}_B(n)=\{d\mid n:d<n,d\le B\}$, $R_B(n)=\operatorname{lcm}(\mathcal{D}_B(n))$, and $\Lambda_B(n)=\ln(n/R_B(n))$.
1. For each prime $p\mid n$, with $e_p^*(n)=\nu_p(n)-1$ if $\omega(n)=1$ and $\nu_p(n)$ if $\omega(n)\ge 2$, $\nu_p(R_B(n))=\min(e_p^*(n),\max\{j\ge 0:p^j\le B\})$.
2. A mixed-composite cycle ($\omega(n)\ge 2$) exhibits $\Lambda_B(n)>0$ iff $B<\max_{p\mid n}p^{\nu_p(n)}$.
3. $R_B(n)=R(n)$ and $\Lambda_B(n)=\Lambda(n)$ hold for all $B\ge\lfloor n/2\rfloor$, sharply witnessed at $B=\lfloor n/2\rfloor-1$ by $n=2p^k$ ($p\ge 3$) and $n=2^k$ ($k\ge 2$). By contrast (`NG-IV-02`), finite partial pairing tables up to capacity $N$ leave primes $p\in(N/2,N]$ permutation-symmetric and additive log-weights $\ell(p)$ continuously non-unique.

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperIV.vdf_IV_band_limited_clock_hierarchy_and_half_period_convergence` (`leanchecker` exit `0`).

---

## 3. Coupled Multi-Clock Exchange Networks and Composite Leakage (`Prop. IV.3`)

**Statement.** For synchronous clocks $(n_v)_{v\in V}$ coupled by $x_v-x_u\equiv\delta_{uv}\pmod{g_{uv}}$ ($g_{uv}\mid\gcd(n_u,n_v)$):
1. Along any closed cycle $C$, $\mathcal{X}(G)\neq\varnothing\implies\sum_{e\in C}\sigma_e\delta_e\equiv 0\pmod{\gcd_{e\in C}g_e}$; when $g_{uv}=g$ is uniform on a weakly connected graph, vanishing fundamental-cycle holonomy modulo $g$ is necessary and sufficient, giving $|\mathcal{X}(G)|=g\prod_v(n_v/g)$.
2. Every fixed orbit has period $N_{\mathrm{lcm}}=\operatorname{lcm}_v n_v$ and intra-orbit factor $N_{\mathrm{lcm}}/R_{\mathrm{loc}}$ ($R_{\mathrm{loc}}=\operatorname{lcm}_v R(n_v)$). Across all orbits of a two-clock edge $(n_1,n_2)$ coupled modulo $g\mid\gcd(n_1,n_2)$, every non-empty fiber of $\Pi|_{\mathcal{X}_g}$ has cardinality $F_{\mathrm{glob}}(n_1,n_2;g)=\frac{n_1}{R(n_1)}\frac{n_2}{R(n_2)}\frac{\gcd(g,R(n_1),R(n_2))}{g}$: on $(4,12)$, $F_{\mathrm{glob}}=2$ for $g\in\{1,2\}$ and collapses to $1$ at $g=4$.

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperIV.vdf_IV_multiclock_composite_leakage_and_holonomy_frustration` (`leanchecker` exit `0`). $\square$
