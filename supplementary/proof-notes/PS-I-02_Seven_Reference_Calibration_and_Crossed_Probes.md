# Proof Sheet PS-I-02 — State-Covering Set-Keys, Adaptive Seven-Reference Barrier, and Crossed-Probe Drift Gate

**Author:** LG · **Date:** 2026-12-26 · **Coverage:** *Naturalistic Mathematics I: Before the Field*, Propositions 5–8 · **Status:** Terminal (proved with explicit counterwitnesses)

---

## 1. State-Covering Set-Key Factorization vs. Five-State Counterwitness (`Prop. I.5(a)`)

**Statement.** A finite nonempty state space $X$ equipped with deterministic operations $\mathcal{F}=\bigsqcup_{\alpha=1}^d\mathcal{F}_\alpha$ ($|\mathcal{F}_\alpha|\ge 2$) admits a Cartesian product bijection $\Phi:X\xrightarrow{\sim}\prod_{\alpha=1}^d\mathcal{F}_\alpha$ intertwining each $g_\alpha\in\mathcal{F}_\alpha$ with coordinate-$\alpha$ overwrite if and only if: (i) every $f\in\mathcal{F}$ is idempotent and non-identity; (ii) $fg=f\land gf=g$ within each $\mathcal{F}_\alpha$; (iii) maps from distinct groups commute; (iv) every tuple $(f_1,\dots,f_d)\in\prod_\alpha\mathcal{F}_\alpha$ has a unique joint fixed point and fixed-point lists separate points; and (v) *state-covering* holds: $\forall x\in X,\forall\alpha,\exists f\in\mathcal{F}_\alpha:f(x)=x$.

**Necessity of State-Covering (5-State Counterwitness).** On $X=\{0,1\}^2\cup\{*\}$ ($|X|=5$) with $d=2$ binary groups $\{f_{1,0},f_{1,1}\}$ and $\{f_{2,0},f_{2,1}\}$ defined by $f_{1,a}(u,v)=(a,v)$, $f_{1,a}(*)=(a,0)$ and $f_{2,b}(u,v)=(u,b)$, $f_{2,b}(*)=(0,b)$, all four maps are non-identity idempotents, commute across axes ($f_{1,a}(f_{2,b}(*))=(a,b)=f_{2,b}(f_{1,a}(*))$), have unique joint fixed points $(a,b)$, and separate $*$ (empty fixed-point list) from every $(a,b)$, yet $|X|=5\neq 2\times 2=4$ because $*$ violates state-covering. $\square$

---

## 2. Bipartite Rank-Six Cross-Calibration and Adaptive Six-Query Impossibility (`Prop. I.6`)

**Statement.** Let $W_{ij}=-\tfrac{g_i g_j}{4\pi^2 s_{ij}}$ and $K_{ij}:=-\tfrac{1}{4\pi^2 W_{ij}}=\tfrac{s_{ij}}{g_i g_j}=z_i H z_j^{\mathsf T}$ ($s_{ij}=\eta_{\mu\nu}(p_i-p_j)^\mu(p_i-p_j)^\nu\neq 0$, $z_i=(1,p_i^{\mathsf T},p_i^{\mathsf T}\eta p_i)/g_i$) on disjoint anchor sets $|L|=24,|R|=9$ in $\mathbb{R}^{1,3}$ with unknown gains $g_i>0$, $\operatorname{rank}(K_{LR})=6$, and left null-quadric rank $20$ in $\operatorname{Sym}_6(\mathbb{R})$.
1. *Seven-reference sufficiency under the Lorentzian null-quadric constraint:* Whereas an unconstrained rank-$6$ bilinear form requires $6$ left and $6$ right gain references, here left null-quadric rank $20$ plus signature $(4,2)$ fixes the symmetric kernel $G$ ($G_{LR}=K_{LR}$, $G_{LL}=\rho K_{LL}$, $G_{RR}=\rho^{-1}K_{RR}$) up to a single reciprocal scale $\rho>0$, so that $6$ linearly independent calibrated left anchors $T\subset L$ ($\det G_{TT}\neq 0$) plus $1$ calibrated right anchor $k\in R$ ($7$ references total) uniquely reconstruct all squared intervals via $s_{ij}=q_k g_k G_{ij}/(q_i q_j)$ with $q=G_{:,T}G_{TT}^{-1}(1/g_t)_{t\in T}$.
2. *Adaptive 6-query impossibility (mixed conformal inversion + one-sided global scaling):* On the certified rational $33$-point configuration (`SEED=212262, D=10^9`) near the two-sheeted unit hyperboloid $\{p\in\mathbb{R}^{1,3}:Q(p)=1\}$ ($22$ anchors near the upper sheet $p^0>0$ and $11$ anchors near the lower sheet $p^0<0$, with $g_i\equiv 1$, $\operatorname{rank}(K_{LR})=6$, left quadric rank $20$), every $6$-element query set $M\subset L\cup R$ admits an explicit alternative valid world $(p'_i,g'_i)$ with identical cross-correlations $W'_{LR}=W_{LR}$ and identical queried unit gains $g'_i=1$ on $M$, yet $s'_{ij}\neq s_{ij}$:
   - *Mixed $6$-sets ($1\le |M\cap L|\le 5$, all $972\,888$ subsets):* solving the nonsingular $6\times 6$ system $A_M(a,b^{\mathsf T},C)^{\mathsf T}=b_M:=(Q(p_i)-1)_{i\in M}$ ($A_M=[(1,p_i^{\mathsf T},r_i)_{i\in M}]$, $r_i=0$ on $L$, $r_i=1$ on $R$) yields $|a|,\|b\|_\infty,|C|<\tfrac{1}{100}$, so $\tau=(1+a+Q(\eta b/2))^{-1}>0$, $q_i=\tau Q(p_i-\eta b/2)>0$ on all $33$ anchors, and $f_M=1+\tau C>0$, defining a real Lorentzian shift-inversion world $p'_i=\sqrt{f_M}(p_i-\eta b/2)/q_i$ with $g'_i=1/q_i$ on $L$, $g'_j=f_M/q_j$ on $R$, unit gains on $M$, $W'_{LR}=W_{LR}$, and altered intervals $s'_{ij}\neq s_{ij}$.
   - *One-sided $6$-sets ($M\subset L$ or $M\subset R$, all $134\,680$ subsets):* global dilation $p'_i=2p_i$ ($s'_{ij}=4s_{ij}$) paired with asymmetric side gains $(g'_L,g'_R)=(1,4)$ when $M\subset L$ (or $(g'_L,g'_R)=(4,1)$ when $M\subset R$) keeps $g'_m=1$ for all $m\in M$ and $s'_{ij}/(g'_i g'_j)=s_{ij}$ on the entire observed cross-block $L\times R$ ($W'_{LR}=W_{LR}$) while multiplying true intervals by $4$.
   Padding any deterministic query tree of depth $\le 6$ to $6$ distinct queried anchors shows that every randomized $6$-query strategy reaches some $6$-element leaf set $M_*$ with probability $p(M_*)>0$ in the baseline world and incurs error probability at least $p(M_*)/2>0$ across the indistinguishable pair of worlds for $M_*$. $\square$

---

## 3. Coaxial Drift Blindness, $45^\circ$-Probe Reconstruction, and $22.5^\circ$ Crosstalk Gate (`Props. I.7–I.8`)

**Statement.** Let $G(u)=\sigma(u)\begin{psmallmatrix}q(u)&\rho(u)\\\rho(u)&q(u)^{-1}\end{psmallmatrix}\in\mathrm{SPD}(2)$ ($q(u)>0$, $|\rho(u)|<1$).
1. *Coaxial blindness:* Under arbitrary position-dependent positive diagonal gain drifts $D_a(u)=\operatorname{diag}(d_{a,1}(u),d_{a,2}(u))\succ 0$, coaxial readouts $D_a(u)G(u)D_a(u)$ are invariant under $G\mapsto S G S$, $D_a\mapsto S^{-1}D_a$ ($S=\operatorname{diag}(s_1,s_2)\succ 0$), leaving $q(u)$ completely unidentifiable.
2. *Closed $45^\circ$ reconstruction & $\tfrac{1}{2}$-Lipschitz log-aspect bound:* Adding one probe rotated by $45^\circ$ ahead of its own positive diagonal drift $D_{\mathrm{rot}}(u)\succ 0$ cancels $D_{\mathrm{rot}}(u)$ in $\rho_{\mathrm{rot}}(u)$ and uniquely recovers
   $$x(u) = \frac{2\sqrt{1-\rho(u)^2}\,\rho_{\mathrm{rot}}(u)}{\sqrt{1-\rho_{\mathrm{rot}}(u)^2}} = \frac{2 z_{\pi/4}(u)}{\sqrt{1+z_0(u)^2}},\qquad q(u)=\frac{x(u)+\sqrt{x(u)^2+4}}{2}=e^{\operatorname{arsinh}(x(u)/2)},$$
   with global Lipschitz continuity in $\ln q$: $|\ln q(x_1)-\ln q(x_2)|\le\tfrac{1}{2}|x_1-x_2|$ for all $x_1,x_2\in\mathbb{R}$ since $\tfrac{\mathrm{d}}{\mathrm{d}x}\ln q(x)=(x^2+4)^{-1/2}\le\tfrac{1}{2}$.
3. *$2\theta$ law & $(0^\circ,22.5^\circ,45^\circ)$ crosstalk null test:* Across all angles $\theta\in\mathbb{R}$, $z_\theta=\rho_\theta/\sqrt{1-\rho_\theta^2}=z_0\cos(2\theta)+z_{\pi/4}\sin(2\theta)$ ($z_{\pi/2}=-z_0$). Preceding $D_\theta(u)$ at all three probe angles by the same shared symmetric receiver crosstalk $K_\varepsilon=\begin{psmallmatrix}1&\varepsilon\\\varepsilon&1\end{psmallmatrix}$ ($|\varepsilon|<1$) yields
   $$\mathcal{C}_{\mathrm{drift}}^{(\varepsilon)}(u):=z_{\pi/8}^{(\varepsilon)}(u)-\frac{z_0^{(\varepsilon)}(u)+z_{\pi/4}^{(\varepsilon)}(u)}{\sqrt{2}} = (1-\sqrt{2})\,\frac{\varepsilon}{1-\varepsilon^2}\,\operatorname{tr}\widehat{G}(u),$$
   which vanishes if and only if $\varepsilon=0$ (since $\operatorname{tr}\widehat{G}(u)\ge 2>0$). $\square$

**Lean 4 Certification.** `ResearchProofs.Projects.VdfPaperI.vdf_I_setkey_product_bijection_and_covering_counterwitness` and `vdf_I_crossed_probe_inversion_and_crosstalk_null` (`leanchecker` exit `0`).
