# Proof Sheet PS-I-02 — State-Covering Set-Keys, Adaptive Seven-Reference Barrier, and Crossed-Probe Drift Gate

**Author:** LG · **Date:** 2026-12-26 · **Coverage:** *Naturalistic Mathematics I: Before the Field*, Propositions 5–8 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. State-Covering Set-Key Factorization vs. Five-State Counterwitness (`Prop. I.5(a)`)

**Statement.** A finite nonempty state space $X$ equipped with deterministic operations $\mathcal{F}=\bigsqcup_{\alpha=1}^d\mathcal{F}_\alpha$ ($|\mathcal{F}_\alpha|\ge 2$) admits a Cartesian product bijection $\Phi:X\xrightarrow{\sim}\prod_{\alpha=1}^d\mathcal{F}_\alpha$ intertwining each $g_\alpha\in\mathcal{F}_\alpha$ with coordinate-$\alpha$ overwrite if and only if: (i) every $f\in\mathcal{F}$ is idempotent and non-identity; (ii) $fg=f\land gf=g$ within each $\mathcal{F}_\alpha$; (iii) maps from distinct groups commute; (iv) every tuple $(f_1,\dots,f_d)\in\prod_\alpha\mathcal{F}_\alpha$ has a unique joint fixed point and fixed-point lists separate points; and (v) *state-covering* holds: $\forall x\in X,\forall\alpha,\exists f\in\mathcal{F}_\alpha:f(x)=x$.

**Necessity of State-Covering (5-State Counterwitness).** On $X=\{0,1\}^2\cup\{*\}$ ($|X|=5$) with $d=2$ binary groups $\{f_{1,0},f_{1,1}\}$ and $\{f_{2,0},f_{2,1}\}$ defined by $f_{1,a}(u,v)=(a,v)$, $f_{1,a}(*)=(a,0)$ and $f_{2,b}(u,v)=(u,b)$, $f_{2,b}(*)=(0,b)$, all four maps are non-identity idempotents, commute across axes ($f_{1,a}(f_{2,b}(*))=(a,b)=f_{2,b}(f_{1,a}(*))$), have unique joint fixed points $(a,b)$, and separate $*$ (empty fixed-point list) from every $(a,b)$, yet $|X|=5\neq 2\times 2=4$ because $*$ violates state-covering. $\square$

---

## 2. Bipartite Rank-Six Cross-Calibration and Adaptive Six-Query Impossibility (`Prop. I.6`)

**Statement.** Let $K_{ij}=s_{ij}/(g_i g_j)=z_i H z_j^{\mathsf T}$ on disjoint anchor sets $|L|=24,|R|=9$ in $\mathbb{R}^{1,3}$ with unknown gains $g_i>0$, $\operatorname{rank}(K_{LR})=6$, and left null-quadric rank $20$ in $\operatorname{Sym}_6(\mathbb{R})$.
1. Six linearly independent calibrated left anchors $T\subset L$ ($\det G_{TT}\neq 0$) plus one calibrated right anchor $k\in R$ uniquely reconstruct all squared intervals via $q=G_{:,T}G_{TT}^{-1}(1/g_t)_{t\in T}$ and $s_{ij}=(q_k g_k G_{ij})/(q_i q_j)$.
2. *Adaptive 6-query impossibility:* On a fixed $33$-point configuration near the upper unit hyperboloid $\mathcal{H}_+\subset\mathbb{R}^{1,3}$ where all $972\,888$ mixed $6\times 6$ matrices $A_M=[(1,p_i^{\mathsf T},r_i)_{i\in M}]$ ($1\le |M\cap L|\le 5$) are nonsingular, every $6$-element query set $M\subset L\cup R$ admits an explicit conformal shift-inversion world $(p'_i,g'_i)$ with $W'_{LR}=W_{LR}$ and $g'_i=1$ on $M$, yet $s'_{ij}\neq s_{ij}$. By Yao's minimax decomposition over deterministic $6$-query trees, every randomized $6$-query algorithm fails with positive probability on at least one world pair. $\square$

---

## 3. Coaxial Drift Blindness, $45^\circ$-Probe Reconstruction, and $22.5^\circ$ Crosstalk Gate (`Props. I.7–I.8`)

**Statement.** Let $G(u)=\sigma(u)\begin{psmallmatrix}q(u)&\rho(u)\\\rho(u)&q(u)^{-1}\end{psmallmatrix}\in\mathrm{SPD}(2)$ ($q(u)>0$, $|\rho(u)|<1$).
1. *Coaxial blindness:* Under arbitrary position-dependent positive diagonal gain drifts $D_a(u)=\operatorname{diag}(d_{a,1}(u),d_{a,2}(u))\succ 0$, coaxial readouts $D_a(u)G(u)D_a(u)$ are invariant under $G\mapsto S G S$, $D_a\mapsto S^{-1}D_a$ ($S=\operatorname{diag}(s_1,s_2)\succ 0$), leaving $q(u)$ completely unidentifiable.
2. *Closed $45^\circ$ reconstruction & $\tfrac{1}{2}$-Lipschitz bound:* Adding one probe rotated by $45^\circ$ ahead of its own positive diagonal drift $D_{\mathrm{rot}}(u)\succ 0$ cancels $D_{\mathrm{rot}}(u)$ in $\rho_{\mathrm{rot}}(u)$ and uniquely recovers
   $$x(u) = \frac{2\sqrt{1-\rho(u)^2}\,\rho_{\mathrm{rot}}(u)}{\sqrt{1-\rho_{\mathrm{rot}}(u)^2}} = \frac{2 z_{\pi/4}(u)}{\sqrt{1+z_0(u)^2}},\qquad q(u)=\frac{x(u)+\sqrt{x(u)^2+4}}{2}=e^{\operatorname{arsinh}(x(u)/2)},$$
   with global Lipschitz derivative $\tfrac{\mathrm{d}}{\mathrm{d}x}\ln q(x)=(x^2+4)^{-1/2}\le\tfrac{1}{2}$ for all $x\in\mathbb{R}$.
3. *$2\theta$ law & $(0^\circ,22.5^\circ,45^\circ)$ crosstalk null test:* Across all angles $\theta\in\mathbb{R}$, $z_\theta=\rho_\theta/\sqrt{1-\rho_\theta^2}=z_0\cos(2\theta)+z_{\pi/4}\sin(2\theta)$ ($z_{\pi/2}=-z_0$). Preceding $D_\theta(u)$ by symmetric receiver crosstalk $K_\varepsilon=\begin{psmallmatrix}1&\varepsilon\\\varepsilon&1\end{psmallmatrix}$ ($|\varepsilon|<1$) yields
   $$\mathcal{C}_{\mathrm{drift}}^{(\varepsilon)}(u):=z_{\pi/8}^{(\varepsilon)}(u)-\frac{z_0^{(\varepsilon)}(u)+z_{\pi/4}^{(\varepsilon)}(u)}{\sqrt{2}} = (1-\sqrt{2})\,\frac{\varepsilon}{1-\varepsilon^2}\,\operatorname{tr}\widehat{G}(u),$$
   which vanishes if and only if $\varepsilon=0$ (since $\operatorname{tr}\widehat{G}(u)\ge 2>0$). $\square$

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperI.vdf_I_setkey_product_bijection_and_covering_counterwitness` and `vdf_I_crossed_probe_inversion_and_crosstalk_null` (`leanchecker` exit `0`).
