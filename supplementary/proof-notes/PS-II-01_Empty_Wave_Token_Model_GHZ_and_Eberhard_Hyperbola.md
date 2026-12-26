# Proof Sheet PS-II-01 — Arithmetic Clock Quotients, Empty-Wave Token Counterwitness, Wigner Barrier, and Eberhard Hyperbola

**Author:** LG · **Date:** 2026-12-26 · **Coverage:** *Naturalistic Mathematics II: Fields, Light, and the Quantum Threshold*, Propositions 1–5 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. Arithmetic Clock Remainder and Rook-Graph Counterwitness (`Props. II.1–II.2`)

1. *von Mangoldt cyclic remainder:* On an $n$-state cyclic clock ($n\ge 2$), the joint proper coarse readout has period $R(n)=\operatorname{lcm}\{d<n:d\mid n\}$. If $n=p^k$ is a prime power ($p$ prime, $k\ge 1$), every proper divisor divides $p^{k-1}$, so $R(p^k)=p^{k-1}$ and each coarse fiber has size $n/R(n)=p$; if $n$ is divisible by at least two distinct primes, prime-power factors $p_i^{a_i}<n$ belong to proper divisors, so $R(n)=n$ and $n/R(n)=1$. Hence the residual uniform Shannon entropy equals $\ln(n/R(n))=\Lambda(n)$ nats.
2. *Two independent counterwitnesses ($K_4\square K_4$ and $K_{3,4}\subset K_7\sqcup K_7$) for $6$-star assembly (`Prop. II.2(c)`):* Uniqueness of two vertex-disjoint $6$-edge stars among $12$-edge configurations maximizing $P-\lambda D=30-\tfrac{1}{2}U-(\lambda-\tfrac{1}{2})D$ for $\lambda>\tfrac{1}{2}$ on simple $6$-regular graphs requires *both* (i) existence of at least two disjoint closed $1$-balls $N[u]\cap N[v]=\varnothing$ and (ii) at most $2$ common neighbors per distinct vertex pair:
   - *Dropping (i) fails on the $16$-vertex rook graph $K_4\square K_4$:* every vertex on $\{0,1,2,3\}^2$ has degree $6$ and every distinct pair has exactly $2$ common neighbors, yet $|N[u]|=7$ and $|N[u]\cup N[v]|\le 12<14$, so no two disjoint closed $1$-balls (and hence no two vertex-disjoint $6$-stars) exist.
   - *Dropping (ii) fails on $K_7\sqcup K_7$:* two vertices in opposite $K_7$ components have disjoint closed $1$-balls, yet any complete bipartite subgraph $K_{3,4}\subset K_7$ inside a single component supplies $3\times 4=12$ active edges each having $s(e)=(3-1)+(4-1)=5$ active neighbors ($U=D=0$, $P-\lambda D=30$), achieving the global maximum $30$ for every $\lambda>\tfrac{1}{2}$ without forming two $6$-edge stars (because the hubs share $4>2$ common neighbors). $\square$

---

## 2. Empty-Wave + Token Model vs. Spacelike Bell/GHZ and Gapless Energy Fibers (`Props. II.3–II.4`)

1. *Empty-wave + binary token counterwitness:* Carrying continuous arm phases $(\varphi_A,\varphi_B)$ together with one uniformly random binary energy token $s\in\{0,1\}$ gives single-shot exclusivity $N_A+N_B=1$, $N_A N_B=0$ at open arms, zero phase signaling, and full Mach–Zehnder visibility $V_{\mathrm{rec}}=1$ upon local recombination $P_+(\varphi_A,\varphi_B)=\tfrac{1}{2}(1+\cos(\varphi_A-\varphi_B))$.
2. *Spacelike exclusion:* Without arm recombination, local phase-memory readout bounds every local hidden-variable model by $|S_{\mathrm{CHSH}}|\le 2$; and in 3-mode GHZ, for any deterministic assignment $a_i,b_j,c_k\in\{\pm 1\}$, multiplying the three $(+1)$-products gives
   $$(a_1 b_0 c_0)(a_0 b_1 c_0)(a_0 b_0 c_1) = a_0^2 b_0^2 c_0^2 a_1 b_1 c_1 = a_1 b_1 c_1,$$
   forbidding $+1\cdot+1\cdot+1=+1$ alongside $a_1 b_1 c_1=-1$.
3. *Continuous-energy fiber counterwitness & Wigner quadrature barrier:* On $\int_{(0,E_{\max}]}^{\oplus}(\mathbb{C}_A^2\otimes\mathbb{C}_B^2)_E\,\mathrm{d}E$, $|\Psi_\varrho\rangle=\int\sqrt{\varrho(E)}\,\tfrac{|1,0\rangle_E+|0,1\rangle_E}{\sqrt{2}}\,\mathrm{d}E$ achieves $S_{\mathrm{CHSH}}=2\sqrt{2}$, $P_{AB}=0$, fiberwise energy balance, and no-signaling with arbitrary continuous density $\varrho(E)$ and zero spectral gap, at the cost $S_{\mathrm{cut}}(E_0)=+\infty$. On Wigner-positive states ($W_{\hat\rho}\ge 0$), measurable $[-1,1]$-valued single-quadrature functions of $\hat Q_{\alpha,\vartheta}:=\tfrac{1}{\sqrt{2}}(e^{-i\vartheta}\hat a_\alpha+e^{i\vartheta}\hat a_\alpha^\dagger)$ obey $|S_{\mathrm{CHSH}}^{\mathrm{quad}}|\le 2$; on $|\mathrm{TMSV}(r)\rangle$, normalized correlation $c(\vartheta,\varphi)=\tanh(2r)\cos(\vartheta+\varphi)$ and Sheppard's arcsine law yield $\sup|S_{\mathrm{CHSH}}^{\mathrm{sgn}}|=\tfrac{8}{\pi}\arcsin(\tfrac{\tanh 2r}{\sqrt{2}})<2$, attained at $(\vartheta_0,\vartheta_1,\varphi_0,\varphi_1)=(\tfrac{\pi}{4},-\tfrac{\pi}{4},0,-\tfrac{\pi}{2})$ (sum angles $(\tfrac{\pi}{4},-\tfrac{\pi}{4},-\tfrac{\pi}{4},-\tfrac{3\pi}{4})$), whereas displaced Fock parity $(-1)^{\hat n}$ violates $2$ for all $r>0$. $\square$

---

## 3. State-Independent 50%-Loss Wall and Eberhard Hyperbola (`Prop. II.5`)

**Statement.** Under loss channels $\mathcal{E}_{\eta_A}\otimes\mathcal{E}_{\eta_B}$ without postselection, $\hat M_\eta(\alpha)=\hat D(\alpha)(1-2\eta)^{\hat n}\hat D(-\alpha)$.
1. If $\min(\eta_A,\eta_B)\le\tfrac{1}{2}$ (say $\eta_B\le\tfrac{1}{2}$), $0\preceq\hat B_y\preceq I_B$ and $-I_A\preceq\hat A_x\preceq I_A$ yield the operator PSD decomposition $2I\mp\hat{\mathcal{B}}_{\mathrm{CHSH}}=(I_A\mp\hat A_0)\otimes(\hat B_0+\hat B_1)+(I_A\mp\hat A_1)\otimes(I_B-\hat B_1)+(I_A\pm\hat A_1)\otimes(I_B-\hat B_0)\succeq 0$, forcing $|S_{\mathrm{CHSH}}^{\mathrm{Par}}|\le 2$ on every quantum state $\hat\rho_{AB}$.
2. If $\eta_A,\eta_B>\tfrac{1}{2}$, $\hat X_x:=(I_A-\hat A_x)/(2\eta_A)$ and $\hat Y_y:=(I_B-\hat B_y)/(2\eta_B)$ satisfy $0\preceq\hat X_x,\hat Y_y\preceq I$, so $p_{00}+p_{01}+p_{10}-p_{11}\le x+y+\min(x,y)$ ($x=\langle\hat X_0\rangle,y=\langle\hat Y_0\rangle$) yields
   $$S_{\mathrm{CHSH}}^{\mathrm{Par},\eta_A,\eta_B}(\hat\rho_{AB}) - 2 \le 4\bigl(3\eta_A\eta_B-\eta_A-\eta_B\bigr)\min(x,y)\le 0\qquad\text{whenever }\frac{1}{\eta_A}+\frac{1}{\eta_B}\ge 3.$$
   (Embedding via effective parameters $\tilde\eta=\max(\eta,\tfrac{1}{2})$ keeps all Fock eigenvalues $(1-(1-2\eta)^m)/(2\tilde\eta)\in[0,1]$ across all $0<\eta\le 1$.)
3. For every $(\eta_A,\eta_B)\in[0,1]^2\setminus\{(0,0),(1,1)\}$, strong squeezing collapses $S_{\mathrm{CHSH}}^{\mathrm{Par},\max}(r;\eta_A,\eta_B)\le 4/d_{\eta_A,\eta_B}(r)\to 0$ as $r\to\infty$ (whereas $d_{0,0}(r)=d_{1,1}(r)\equiv 1$); conversely, on $|\mathrm{TMSV}(r)\rangle$ with $\alpha_0=\beta_0=0,\alpha_1=\sqrt{r},\beta_1=-\sqrt{r}$, $S_{\mathrm{CHSH}}^{\mathrm{Par}}(r)=2+4(3\eta_A\eta_B-\eta_A-\eta_B)r^2+O(r^3)>2$ for small $r>0$ whenever $\eta_A^{-1}+\eta_B^{-1}<3$ (symmetric threshold $\eta_c=\tfrac{2}{3}$). $\square$

**Lean 4 Certification.** `vdf_II_von_mangoldt_clock_quotient_and_rook_counterwitness`, `vdf_II_token_counterwitness_and_ghz_parity_contradiction`, and `vdf_II_eberhard_loss_hyperbola_and_half_efficiency_wall` (`leanchecker` exit `0`).
