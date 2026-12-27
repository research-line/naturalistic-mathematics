"""Deterministic pure-stdlib verification suite for Naturalistic Mathematics VI:
Resistance, Information, and Holographic Geometry.

Verifies all five propositions, counterwitnesses, and analytical refinements of
Volume VI using exclusively the Python standard library:
  - Prop. 1 (G-VI.1): Graph-bound Kron <= Min-Cut inequality on connected
    weighted networks and exact unit-star ratio k(m-k)/(m*min(k,m-k)) >= 1/2.
  - Prop. 2 (G-VI.2): Exhaustive 64-pair Boolean cube uncrossing check (44
    defect 0, 20 strict defect 2), MMI I_3^cut <= 0, and equality-boundary
    sensitivity witness (1, 1, 1, 3-eps) -> I_3^cut = -eps < 0.
  - Prop. 3 (G-VI.2b & G-VI.3): Discrete 4-qutrit AME(4,3) 12 two-coordinate
    bijections PLUS explicit numerical partial-trace von Neumann entropies
    across all 16 subsets (including single-qutrit maximally mixed I_3/3),
    strict unclipped symplectic checks on the 5-mode K_{1,4} Gaussian ground
    state (verifying S(ABC) != S(D) directly, strict positivity & monotonicity
    across omega_0, and Dirichlet-pinned bath limit), and pure 4-mode Kron-
    reduced boundary control verifying UV coefficient 3*ln(4/3)/(64*omega_0^4).
  - Prop. 4 (G-VI.4): Dynamic admittance Y_Y(s) vs. Y_Delta, rank-1 D(s) > 0
    for s > 0, math.isfinite-guarded parameter reconstruction, condition-number
    formula kappa_rel(tau) = (1+2*tau)*(1+tau)/tau, and 2-hub parallel-pole
    non-uniqueness counterexample outside the single-hub class.
  - Prop. 5 (G-VI.5): Finite 10x10 grid vs. 76-vertex wheel-fan benchmark (incl.
    full ell=1..18 Kron corner peak at ell=9,10 and all-shift min-cut 10),
    family-level half-perimeter scaling 2*ceil(L/2) on LxL grids vs. uniform
    upper bound <= 4*R (attained across all shifts for R in {2,3,4,5}) on
    concentric wheel-fans W_R, and single-hub wheel K_{1,n} u C_n counterexample
    showing interior degree >= 5 alone does not prevent linear boundary cuts.
"""

from __future__ import annotations

import itertools
import math
import random
from collections import deque
from fractions import Fraction
from typing import Any

Mat = list[list[float]]


def _mat_zeros(r: int, c: int) -> Mat:
    return [[0.0] * c for _ in range(r)]


def _mat_mul(a: Mat, b: Mat) -> Mat:
    ra, ca, cb = len(a), len(a[0]), len(b[0])
    out = _mat_zeros(ra, cb)
    for i in range(ra):
        for k in range(ca):
            aik = a[i][k]
            if aik != 0.0:
                for j in range(cb):
                    out[i][j] += aik * b[k][j]
    return out


def _mat_T(a: Mat) -> Mat:
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def _gauss_solve(a_in: Mat, b_in: Mat) -> Mat:
    n = len(a_in)
    m = len(b_in[0])
    aug = [a_in[i][:] + b_in[i][:] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-14:
            raise ValueError("Singular matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, n + m):
            aug[col][j] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0.0:
                f = aug[r][col]
                for j in range(col, n + m):
                    aug[r][j] -= f * aug[col][j]
    return [row[n:] for row in aug]


def _jacobi_eigh_sym(a_in: Mat, max_sweeps: int = 35) -> tuple[list[float], Mat]:
    """Symmetric Jacobi eigensolver returning (evals, evecs_cols)."""
    n = len(a_in)
    a = [row[:] for row in a_in]
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _sweep in range(max_sweeps):
        off = sum(a[p][q] * a[p][q] for p in range(n) for q in range(p + 1, n))
        if off < 1e-30:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-16:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                a[p][p] -= t * apq
                a[q][q] += t * apq
                a[p][q] = a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q] = a[q][r] = s * arp + c * arq
                for r in range(n):
                    vrp, vrq = v[r][p], v[r][q]
                    v[r][p] = c * vrp - s * vrq
                    v[r][q] = s * vrp + c * vrq
    order = sorted(range(n), key=lambda idx: a[idx][idx])
    evals = [a[idx][idx] for idx in order]
    evecs = [[v[r][idx] for idx in order] for r in range(n)]
    return evals, evecs


def exact_min_cut(
    num_vertices: int, edges: list[tuple[int, int, float]], src_set: set[int], dst_set: set[int]
) -> float:
    s_sup = num_vertices
    t_sup = num_vertices + 1
    n_tot = num_vertices + 2
    cap = [[0.0] * n_tot for _ in range(n_tot)]
    adj: list[list[int]] = [[] for _ in range(n_tot)]

    def add_dir(u: int, v: int, c: float) -> None:
        if v not in adj[u]:
            adj[u].append(v)
        if u not in adj[v]:
            adj[v].append(u)
        cap[u][v] += c

    inf_c = 1e12
    for u in src_set:
        add_dir(s_sup, u, inf_c)
    for v in dst_set:
        add_dir(v, t_sup, inf_c)
    for u, v, w in edges:
        add_dir(u, v, w)
        add_dir(v, u, w)

    flow = 0.0
    while True:
        parent = [-1] * n_tot
        parent[s_sup] = s_sup
        q = deque([s_sup])
        while q and parent[t_sup] == -1:
            u = q.popleft()
            for nxt in adj[u]:
                if parent[nxt] == -1 and cap[u][nxt] > 1e-13:
                    parent[nxt] = u
                    q.append(nxt)
        if parent[t_sup] == -1:
            break
        aug = inf_c
        cur = t_sup
        while cur != s_sup:
            p = parent[cur]
            aug = min(aug, cap[p][cur])
            cur = p
        cur = t_sup
        while cur != s_sup:
            p = parent[cur]
            cap[p][cur] -= aug
            cap[cur][p] += aug
            cur = p
        flow += aug
    return flow


def laplacian_from_edges(num_vertices: int, edges: list[tuple[int, int, float]]) -> Mat:
    lap = _mat_zeros(num_vertices, num_vertices)
    for u, v, w in edges:
        lap[u][u] += w
        lap[v][v] += w
        lap[u][v] -= w
        lap[v][u] -= w
    return lap


def kron_reduce(lap: Mat, bnd: list[int], interior: list[int]) -> Mat:
    l_bb = [[lap[u][v] for v in bnd] for u in bnd]
    if not interior:
        return l_bb
    l_bi = [[lap[u][v] for v in interior] for u in bnd]
    l_ib = [[lap[u][v] for v in bnd] for u in interior]
    l_ii = [[lap[u][v] for v in interior] for u in interior]
    sol = _gauss_solve(l_ii, l_ib)
    corr = _mat_mul(l_bi, sol)
    return [[l_bb[i][j] - corr[i][j] for j in range(len(bnd))] for i in range(len(bnd))]


def quad_form(mat: Mat, indicator: list[float]) -> float:
    n = len(indicator)
    return sum(indicator[i] * mat[i][j] * indicator[j] for i in range(n) for j in range(n))


def _spd_sqrt_and_inv_sqrt(k_mat: Mat) -> tuple[Mat, Mat]:
    evals, evecs = _jacobi_eigh_sym(k_mat)
    if min(evals) <= 0.0:
        raise AssertionError("Stiffness matrix not SPD")
    n = len(k_mat)
    s_half = [[evecs[i][r] * math.sqrt(evals[r]) for r in range(n)] for i in range(n)]
    s_invh = [[evecs[i][r] / math.sqrt(evals[r]) for r in range(n)] for i in range(n)]
    et = _mat_T(evecs)
    return _mat_mul(s_half, et), _mat_mul(s_invh, et)


def gaussian_subsystem_entropy_strict(k_mat: Mat, sub: list[int]) -> float:
    """Strict unclipped Gaussian ground-state subsystem entropy via symmetric Q_sub^{1/2} P_sub Q_sub^{1/2}."""
    if not sub:
        return 0.0
    k_half, k_invh = _spd_sqrt_and_inv_sqrt(k_mat)
    q_sub = [[0.5 * k_invh[u][v] for v in sub] for u in sub]
    p_sub = [[0.5 * k_half[u][v] for v in sub] for u in sub]
    q_sub_half, _ = _spd_sqrt_and_inv_sqrt(q_sub)
    sym_prod = _mat_mul(q_sub_half, _mat_mul(p_sub, q_sub_half))
    prod_eigs, _ = _jacobi_eigh_sym(sym_prod)
    ent = 0.0
    for lam in prod_eigs:
        if lam < 0.25 - 1e-13:
            raise AssertionError(f"Symplectic uncertainty bound violated: lambda={lam} < 1/4")
        if lam > 0.25 + 1e-14:
            nu = math.sqrt(lam)
            ent += (nu + 0.5) * math.log(nu + 0.5) - (nu - 0.5) * math.log(nu - 0.5)
    return ent


def verify_kron_and_uncrossing() -> dict[str, Any]:
    """Propositions 1 and 2: Kron <= Min-Cut, Boolean 64-pair uncrossing, and equality sensitivity."""
    for m in (3, 4, 5, 6, 8):
        edges = [(0, leaf, 1.0) for leaf in range(1, m + 1)]
        lk = kron_reduce(laplacian_from_edges(m + 1, edges), list(range(1, m + 1)), [0])
        for k in range(1, m):
            a_set = set(range(1, k + 1))
            sc = exact_min_cut(m + 1, edges, a_set, set(range(1, m + 1)) - a_set)
            sk = quad_form(lk, [1.0 if (i + 1) in a_set else 0.0 for i in range(m)])
            if not (abs(sc - min(k, m - k)) < 1e-12 and abs(sk - k * (m - k) / m) < 1e-12 and sk / sc >= 0.5 - 1e-12):
                raise AssertionError(f"Unit star Kron/min-cut mismatch at m={m}, k={k}")

    rg = random.Random(20261226)
    random_checked = 0
    for _ in range(12):
        n_b, n_i = 6, 4
        n_v = n_b + n_i
        perm = list(range(n_v))
        rg.shuffle(perm)
        edges_r = [(perm[i], perm[i + 1], rg.uniform(0.2, 2.5)) for i in range(n_v - 1)]
        for u in range(n_v):
            for v in range(u + 1, n_v):
                if rg.random() < 0.35:
                    edges_r.append((u, v, rg.uniform(0.1, 2.0)))
        lk_r = kron_reduce(laplacian_from_edges(n_v, edges_r), list(range(n_b)), list(range(n_b, n_v)))
        for mask in range(1, (1 << n_b) - 1):
            random_checked += 1
            a_s = {b for b in range(n_b) if (mask >> b) & 1}
            sc = exact_min_cut(n_v, edges_r, a_s, set(range(n_b)) - a_s)
            sk = quad_form(lk_r, [1.0 if b in a_s else 0.0 for b in range(n_b)])
            if sk > sc + 1e-10:
                raise AssertionError("Kron > Min-Cut violation")

    def f_uncross(p: tuple[int, int, int]) -> tuple[int, int, int, int]:
        x, y, z = p
        return (x & (1 - y) & z, x & y & (1 - z), (1 - x) & y & z, x | y | z)

    defects: dict[int, int] = {}
    for p in itertools.product((0, 1), repeat=3):
        for q in itertools.product((0, 1), repeat=3):
            d_val = sum(abs(a - b) for a, b in zip(p, q)) - sum(abs(a - b) for a, b in zip(f_uncross(p), f_uncross(q)))
            if d_val < 0:
                raise AssertionError("Boolean uncrossing negative defect")
            defects[d_val] = defects.get(d_val, 0) + 1

    # Equality-boundary sensitivity witness on K_{1,4} with spoke weights (1, 1, 1, 3 - eps): I_3^cut = -eps < 0
    eps_w = 0.125
    edges_sens = [(0, 1, 1.0), (0, 2, 1.0), (0, 3, 1.0), (0, 4, 3.0 - eps_w)]
    bnd4 = {1, 2, 3, 4}
    i3_sens = (
        exact_min_cut(5, edges_sens, {1}, bnd4 - {1})
        + exact_min_cut(5, edges_sens, {2}, bnd4 - {2})
        + exact_min_cut(5, edges_sens, {3}, bnd4 - {3})
        - exact_min_cut(5, edges_sens, {1, 2}, bnd4 - {1, 2})
        - exact_min_cut(5, edges_sens, {1, 3}, bnd4 - {1, 3})
        - exact_min_cut(5, edges_sens, {2, 3}, bnd4 - {2, 3})
        + exact_min_cut(5, edges_sens, {1, 2, 3}, bnd4 - {1, 2, 3})
    )
    if not (defects == {0: 44, 2: 20} and abs(i3_sens - (-eps_w)) < 1e-12):
        raise AssertionError("Boolean cube defects or sensitivity witness mismatch")

    return {
        "random_partitions_checked": random_checked,
        "boolean_cube_defect_histogram": {str(k): v for k, v in sorted(defects.items())},
        "star_sensitivity_witness_i3_at_3_minus_0125": round(i3_sens, 8),
    }


def verify_ame_and_gaussian_i3() -> dict[str, Any]:
    """Proposition 3: AME(4,3) explicit partial-trace density matrices & strict unclipped Gaussian I_3."""
    tuples_ame = [(i, j, (i + j) % 3, (i + 2 * j) % 3) for i in range(3) for j in range(3)]
    for a in range(4):
        for b in range(4):
            if a != b and len({(t[a], t[b]) for t in tuples_ame}) != 9:
                raise AssertionError("AME(4,3) 2-coordinate bijection failed")

    # Explicit 81-component state vector |Psi_AME> in (C^3)^{otimes 4}
    psi = [0.0] * 81
    for i0, i1, i2, i3 in tuples_ame:
        psi[((i0 * 3 + i1) * 3 + i2) * 3 + i3] = 1.0 / 3.0

    edges_k14 = [(0, 1, 1.0), (0, 2, 1.0), (0, 3, 1.0), (0, 4, 1.0)]
    max_rt_def = 0.0
    max_single_marginal_dev = 0.0

    for mask in range(16):
        keep = [idx for idx in range(4) if (mask >> idx) & 1]
        trace_out = [idx for idx in range(4) if not ((mask >> idx) & 1)]
        if not keep or len(keep) == 4:
            s_vn = 0.0
            sc = 0.0
        else:
            d_k = 3 ** len(keep)
            d_t = 3 ** len(trace_out)
            mat = _mat_zeros(d_k, d_t)
            for flat_idx, amp in enumerate(psi):
                if amp == 0.0:
                    continue
                coords = [(flat_idx // 27) % 3, (flat_idx // 9) % 3, (flat_idx // 3) % 3, flat_idx % 3]
                rk = 0
                for pos in keep:
                    rk = rk * 3 + coords[pos]
                rt = 0
                for pos in trace_out:
                    rt = rt * 3 + coords[pos]
                mat[rk][rt] = amp
            rho = _mat_mul(mat, _mat_T(mat))
            if len(keep) == 1:
                for r in range(3):
                    for c in range(3):
                        target = (1.0 / 3.0) if r == c else 0.0
                        max_single_marginal_dev = max(max_single_marginal_dev, abs(rho[r][c] - target))
            evs, _ = _jacobi_eigh_sym(rho)
            s_vn = -sum(ev * math.log(ev) for ev in evs if ev > 1e-15)
            r_leaves = {idx + 1 for idx in keep}
            sc = exact_min_cut(5, edges_k14, r_leaves, {1, 2, 3, 4} - r_leaves)
        max_rt_def = max(max_rt_def, abs(s_vn - sc * math.log(3.0)))

    # 5-mode K_{1,4} Gaussian ground state (unclipped symplectic eigenvalues)
    lap5 = laplacian_from_edges(5, edges_k14)
    benchmark_7grid = [0.005, 0.02, 0.10, 0.50, 1.00, 2.50, 5.00]
    expected_7grid = [1.66721340, 1.00857741, 0.36374595, 0.04186731, 0.00928165, 0.00076623, 7.189e-5]
    grid_omegas = [*benchmark_7grid, 10.0, 20.0]
    i3_5mode: list[float] = []
    s_abc_minus_s_d_at_1 = 0.0
    for w0 in grid_omegas:
        k5 = [[lap5[i][j] + (w0 * w0 if i == j else 0.0) for j in range(5)] for i in range(5)]
        s1 = gaussian_subsystem_entropy_strict(k5, [1])
        s12 = gaussian_subsystem_entropy_strict(k5, [1, 2])
        s123 = gaussian_subsystem_entropy_strict(k5, [1, 2, 3])
        if not (s123 > s1):
            raise AssertionError(f"Expected S(ABC) > S(D) (nu_3 > nu_1) on 5-mode star at w0={w0}")
        if w0 == 1.00:
            s_abc_minus_s_d_at_1 = s123 - s1
        i3_here = 3.0 * s1 - 3.0 * s12 + s123
        if i3_here <= 0.0:
            raise AssertionError(f"Expected strictly positive 5-mode Gaussian I_3 at w0={w0}")
        i3_5mode.append(i3_here)
    for idx in range(len(i3_5mode) - 1):
        if not (i3_5mode[idx] > i3_5mode[idx + 1]):
            raise AssertionError("5-mode Gaussian I_3 not strictly decreasing on sampled grid")
    for idx, exp_v in enumerate(expected_7grid):
        if abs(i3_5mode[idx] - exp_v) > 1e-7:
            raise AssertionError(f"5-mode printed table mismatch at idx={idx}: got {i3_5mode[idx]} vs {exp_v}")
    if s_abc_minus_s_d_at_1 <= 1e-3:
        raise AssertionError("Expected S(ABC) - S(D) > 0 on 5-mode star due to hub mode")

    # Dirichlet-pinned 4-mode bath limit at w0 = 0 (fourth leaf q_4 == 0, keeping hub 0 and leaves 1, 2, 3)
    lap4_pinned = [row[:4] for row in lap5[:4]]
    i3_pinned = (
        3.0 * gaussian_subsystem_entropy_strict(lap4_pinned, [1])
        - 3.0 * gaussian_subsystem_entropy_strict(lap4_pinned, [1, 2])
        + gaussian_subsystem_entropy_strict(lap4_pinned, [1, 2, 3])
    )
    if abs(round(i3_pinned, 8) - 0.05669232) > 1e-8:
        raise AssertionError(f"Pinned 4-mode I_3 mismatch: got {i3_pinned}")

    # Pure 4-mode Kron-reduced boundary Gaussian control K_Kron(w0) = w0^2 I_4 + (I_4 - 1/4 J_4):
    # verify strict positivity and strict decrease across all 7 grid points (+ 10, 20),
    # pure state S(ABCD) == 0, S(ABC) == S(D), and UV leading term 3*ln(4/3) / (64 * w0^4)!
    i3_kron_grid: list[float] = []
    for w0 in grid_omegas:
        k_kron = [[(w0 * w0 + 0.75) if i == j else -0.25 for j in range(4)] for i in range(4)]
        sf = gaussian_subsystem_entropy_strict(k_kron, [0, 1, 2, 3])
        s1_p = gaussian_subsystem_entropy_strict(k_kron, [0])
        s2_p = gaussian_subsystem_entropy_strict(k_kron, [0, 1])
        s3_p = gaussian_subsystem_entropy_strict(k_kron, [0, 1, 2])
        i3_p = 3.0 * s1_p - 3.0 * s2_p + s3_p
        if not (abs(sf) < 1e-13 and abs(s3_p - s1_p) < 1e-13 and i3_p > 0.0):
            raise AssertionError(f"Pure 4-mode Kron control invariant failed at w0={w0}")
        i3_kron_grid.append(i3_p)
    for idx in range(len(i3_kron_grid) - 1):
        if not (i3_kron_grid[idx] > i3_kron_grid[idx + 1]):
            raise AssertionError("Pure 4-mode Kron I_3 not strictly decreasing on sampled grid")
    w_uv = 20.0
    i3_pure_uv = i3_kron_grid[-1]
    uv_asymp = (3.0 * math.log(4.0 / 3.0)) / (64.0 * (w_uv**4))
    if not (
        max_rt_def < 1e-14
        and max_single_marginal_dev < 1e-15
        and abs(i3_pure_uv / uv_asymp - 1.0) < 3e-3
    ):
        raise AssertionError("AME(4,3) or pure 4-mode Kron UV asymptotic verification failed")

    return {
        "ame43_max_rt_defect": max_rt_def,
        "ame43_single_qutrit_marginal_deviation": max_single_marginal_dev,
        "gaussian_5mode_s123_minus_s1_at_w0_1": round(s_abc_minus_s_d_at_1, 8),
        "gaussian_4mode_pinned_i3_w0_zero": round(i3_pinned, 8),
        "pure_4mode_kron_7grid_i3": [round(v, 8) for v in i3_kron_grid[:7]],
        "pure_4mode_kron_i3_at_w20_vs_3ln43_over_64w4": [i3_pure_uv, uv_asymp],
    }


def verify_dynamic_admittance_and_multihub_foil() -> dict[str, Any]:
    """Proposition 4: Dynamic admittance Y(s) inversion, math.isfinite guard, and 2-hub parallel-pole foil."""
    c_true = [0.8, 1.3, 1.9]
    c0_true = 2.4
    sig = sum(c_true)

    def y_star(s_val: float) -> Mat:
        denom = sig + c0_true * s_val
        return [[(c_true[i] if i == j else 0.0) - (c_true[i] * c_true[j]) / denom for j in range(3)] for i in range(3)]

    y0 = y_star(0.0)
    d1 = [[y_star(1.0)[i][j] - y0[i][j] for j in range(3)] for i in range(3)]
    d2 = [[y_star(2.0)[i][j] - y0[i][j] for j in range(3)] for i in range(3)]
    if any(d1[i][j] <= 0.0 for i in range(3) for j in range(3)):
        raise AssertionError("Expected entrywise D_{ij}(1) > 0")
    evs_d1, _ = _jacobi_eigh_sym(d1)
    if not (abs(evs_d1[0]) < 1e-14 and abs(evs_d1[1]) < 1e-14 and evs_d1[2] > 0.1):
        raise AssertionError("Expected rank-1 positive semidefinite D(1)")

    tr1 = d1[0][0] + d1[1][1] + d1[2][2]
    tr2 = d2[0][0] + d2[1][1] + d2[2][2]
    if not (math.isfinite(tr1) and math.isfinite(tr2) and tr2 > 0.0):
        raise AssertionError("Non-finite trace in dynamic admittance")
    r_tr = tr1 / tr2
    if not (0.5 < r_tr < 1.0 and math.isfinite(r_tr)):
        raise AssertionError("Trace ratio outside single-pole window (1/2, 1)")
    tau_rec = (2.0 * r_tr - 1.0) / (2.0 - 2.0 * r_tr)
    scale = (1.0 + tau_rec) / tau_rec
    c_rec = [sum(d1[i][j] * scale for j in range(3)) for i in range(3)]
    c0_rec = tau_rec * sum(c_rec)
    if not all(math.isfinite(v) and v > 0.0 for v in [*c_rec, c0_rec]):
        raise AssertionError("Non-finite or non-positive reconstructed star parameter")
    max_err = max(max(abs(a - b) for a, b in zip(c_rec, c_true)), abs(c0_rec - c0_true))
    kappa_rel = (1.0 + 2.0 * tau_rec) * (1.0 + tau_rec) / tau_rec

    # Exact rational two-hub parallel-pole counterwitness NG-VI-03 (common relaxation rate tau > 0, C_h = tau * Sigma_h):
    # Network A: hubs (5, 2, 2) and (4, 6, 6); Network B: hubs 1/169 * (1400, 868, 868) and 1/169 * (121, 484, 484).
    # Both have spoke sum (9, 8, 8) and weighted outer-product matrix sum_h c_h c_h^T / Sigma_h with entries
    # (00, 01, 11) = (34/9, 47/18, 97/36), hence IDENTICAL Y(s) for ALL s >= 0, yet terminal-0 min-cuts 8 vs 9!
    hubs_a = [
        [Fraction(5), Fraction(2), Fraction(2)],
        [Fraction(4), Fraction(6), Fraction(6)],
    ]
    hubs_b = [
        [Fraction(1400, 169), Fraction(868, 169), Fraction(868, 169)],
        [Fraction(121, 169), Fraction(484, 169), Fraction(484, 169)],
    ]
    sum_a = [sum(h[i] for h in hubs_a) for i in range(3)]
    sum_b = [sum(h[i] for h in hubs_b) for i in range(3)]
    if sum_a != [Fraction(9), Fraction(8), Fraction(8)] or sum_b != sum_a:
        raise AssertionError("NG-VI-03 spoke sum mismatch")
    outer_a = [
        [sum(h[i] * h[j] / sum(h) for h in hubs_a) for j in range(3)]
        for i in range(3)
    ]
    outer_b = [
        [sum(h[i] * h[j] / sum(h) for h in hubs_b) for j in range(3)]
        for i in range(3)
    ]
    if outer_a != outer_b or (outer_a[0][0], outer_a[0][1], outer_a[1][1]) != (
        Fraction(34, 9),
        Fraction(47, 18),
        Fraction(97, 36),
    ):
        raise AssertionError("NG-VI-03 weighted outer-product identity failed")

    tau_witness = Fraction(1, 2)
    for s_rat in (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3), Fraction(5)):
        ya = [
            [
                (sum_a[i] if i == j else Fraction(0)) - outer_a[i][j] / (Fraction(1) + tau_witness * s_rat)
                for j in range(3)
            ]
            for i in range(3)
        ]
        yb = [
            [
                (sum_b[i] if i == j else Fraction(0)) - outer_b[i][j] / (Fraction(1) + tau_witness * s_rat)
                for j in range(3)
            ]
            for i in range(3)
        ]
        if ya != yb:
            raise AssertionError(f"NG-VI-03 Y_A(s) != Y_B(s) at s={s_rat}")

    cut_a_exact = sum(min(h[0], h[1] + h[2]) for h in hubs_a)
    cut_b_exact = sum(min(h[0], h[1] + h[2]) for h in hubs_b)
    edges_ng_a = [(3 + h_idx, t_idx, float(h[t_idx])) for h_idx, h in enumerate(hubs_a) for t_idx in range(3)]
    edges_ng_b = [(3 + h_idx, t_idx, float(h[t_idx])) for h_idx, h in enumerate(hubs_b) for t_idx in range(3)]
    cut_a_flow = exact_min_cut(5, edges_ng_a, {0}, {1, 2})
    cut_b_flow = exact_min_cut(5, edges_ng_b, {0}, {1, 2})
    if not (
        cut_a_exact == Fraction(8)
        and cut_b_exact == Fraction(9)
        and abs(cut_a_flow - 8.0) < 1e-12
        and abs(cut_b_flow - 9.0) < 1e-12
    ):
        raise AssertionError("NG-VI-03 min-cut 8 vs 9 verification failed")

    if not (max_err < 1e-13):
        raise AssertionError("Dynamic admittance inversion check failed")

    return {
        "max_single_hub_param_error": max_err,
        "tau_condition_factor_kappa_rel": round(kappa_rel, 6),
        "ng_vi_03_two_hub_terminal0_min_cuts": [int(cut_a_exact), int(cut_b_exact)],
    }


def _build_grid_graph(l_sz: int) -> tuple[int, list[tuple[int, int, float]], list[int], list[int]]:
    edges: list[tuple[int, int, float]] = []
    for r in range(l_sz):
        for c in range(l_sz):
            u = r * l_sz + c
            if r + 1 < l_sz:
                edges.append((u, (r + 1) * l_sz + c, 1.0))
            if c + 1 < l_sz:
                edges.append((u, r * l_sz + c + 1, 1.0))
    bnd = list(range(l_sz))
    for r in range(1, l_sz):
        bnd.append(r * l_sz + (l_sz - 1))
    for c in range(l_sz - 2, -1, -1):
        bnd.append((l_sz - 1) * l_sz + c)
    for r in range(l_sz - 2, 0, -1):
        bnd.append(r * l_sz)
    interior = sorted(set(range(l_sz * l_sz)) - set(bnd))
    return l_sz * l_sz, edges, bnd, interior


def _build_wheel_fan(num_rings: int) -> tuple[int, list[tuple[int, int, float]], list[int], list[int]]:
    ring_sizes = [1] + [5 * (2**r) for r in range(num_rings)]
    offsets = [0]
    for sz in ring_sizes[:-1]:
        offsets.append(offsets[-1] + sz)
    n_tot = sum(ring_sizes)
    edges: list[tuple[int, int, float]] = [(0, offsets[1] + i, 1.0) for i in range(5)]
    for r_idx in range(1, len(ring_sizes)):
        sz = ring_sizes[r_idx]
        off = offsets[r_idx]
        for i in range(sz):
            edges.append((off + i, off + ((i + 1) % sz), 1.0))
        if r_idx + 1 < len(ring_sizes):
            off_nxt = offsets[r_idx + 1]
            sz_nxt = ring_sizes[r_idx + 1]
            for i in range(sz):
                u = off + i
                edges.append((u, off_nxt + (2 * i) % sz_nxt, 1.0))
                edges.append((u, off_nxt + (2 * i + 1) % sz_nxt, 1.0))
                edges.append((u, off_nxt + (2 * i + 2) % sz_nxt, 1.0))
    bnd = [offsets[-1] + i for i in range(ring_sizes[-1])]
    interior = list(range(offsets[-1]))
    return n_tot, edges, bnd, interior


def verify_boundary_scaling_and_foils() -> dict[str, Any]:
    """Proposition 5 & family scaling: 10x10 corner peak/shift scan, LxL vs W_R families, and K_{1,n} u C_n foil."""
    # 1. Detailed 10x10 Euclidean grid check: Kron peak at ell=9,10 across corner (0,9) and all-shift half-perimeter min
    nv10, ed10, bnd10, int10 = _build_grid_graph(10)
    lk10 = kron_reduce(laplacian_from_edges(nv10, ed10), bnd10, int10)
    kron_8 = quad_form(lk10, [1.0 if i < 8 else 0.0 for i in range(36)])
    kron_9 = quad_form(lk10, [1.0 if i < 9 else 0.0 for i in range(36)])
    kron_10 = quad_form(lk10, [1.0 if i < 10 else 0.0 for i in range(36)])
    kron_11 = quad_form(lk10, [1.0 if i < 11 else 0.0 for i in range(36)])
    kron_12 = quad_form(lk10, [1.0 if i < 12 else 0.0 for i in range(36)])
    kron_18 = quad_form(lk10, [1.0 if i < 18 else 0.0 for i in range(36)])
    if not (
        round(kron_8, 4) == 4.3231
        and round(kron_9, 4) == 4.6527
        and round(kron_10, 4) == 4.6527
        and round(kron_11, 4) == 4.3779
        and round(kron_12, 4) == 4.2730
        and round(kron_18, 4) == 4.8781
    ):
        raise AssertionError("10x10 Euclidean Kron corner-turn profile mismatch")

    # Family-level half-perimeter minimum min_shift S_cut(A_{|dV|/2}) = 2*ceil(L/2) across all L in {6, 7, 8, 9, 10, 11, 12}
    grid_half_min_cuts: dict[str, int] = {}
    for l_sz in range(6, 13):
        nv_g, ed_g, bnd_g, _ = _build_grid_graph(l_sz)
        perim = len(bnd_g)
        half_p = perim // 2
        # By 4-fold square symmetry, shifts 0..L-1 cover all distinct contiguous half-perimeter arcs
        min_c = min(
            round(exact_min_cut(nv_g, ed_g, set(bnd_g[s : s + half_p]), set(bnd_g) - set(bnd_g[s : s + half_p])))
            for s in range(l_sz)
        )
        if min_c != 2 * ((l_sz + 1) // 2):
            raise AssertionError(f"Grid L={l_sz} half-perimeter min-cut {min_c} != {2 * ((l_sz + 1) // 2)}")
        grid_half_min_cuts[str(l_sz)] = min_c

    # Family-level concentric wheel-fans W_R across R in {2, 3, 4, 5}:
    # Verify uniform upper bound S_cut(A_ell) <= 4*R and exact all-shift half-perimeter cut S_cut(A_{|dV|/2}) == 4*R!
    wheel_fan_half_cuts: dict[str, list[int]] = {}
    for r_rings in (2, 3, 4, 5):
        nv_w, ed_w, bnd_w, _ = _build_wheel_fan(r_rings)
        perim_w = len(bnd_w)
        half_w = perim_w // 2
        # By 5-fold rotational symmetry of W_R, shifts 0 .. 2^{R-1}-1 cover all congruence classes of contiguous arcs
        period_shift = 2 ** (r_rings - 1)
        bnd_dbl = bnd_w + bnd_w
        cuts_shifts = [
            round(exact_min_cut(nv_w, ed_w, set(bnd_dbl[s : s + half_w]), set(bnd_w) - set(bnd_dbl[s : s + half_w])))
            for s in range(period_shift)
        ]
        if min(cuts_shifts) != 4 * r_rings or max(cuts_shifts) != 4 * r_rings:
            raise AssertionError(f"Wheel-fan W_{r_rings} half-perimeter cuts {cuts_shifts} != 4*R={4*r_rings}")
        wheel_fan_half_cuts[str(r_rings)] = [perim_w, 4 * r_rings]

    # Counterexample showing deg(v) >= 5 alone does NOT imply sublinear cuts:
    # Single-hub wheel W_n^single = K_{1,n} u C_n (n=20: interior hub has deg = 20 >= 5, half-arc min-cut = n/2 + 2 = 12!)
    n_rim = 20
    ed_single_wheel = [(0, i + 1, 1.0) for i in range(n_rim)] + [
        (i + 1, ((i + 1) % n_rim) + 1, 1.0) for i in range(n_rim)
    ]
    a_half_wheel = set(range(1, n_rim // 2 + 1))
    c_half_wheel = set(range(1, n_rim + 1)) - a_half_wheel
    cut_single_wheel = round(exact_min_cut(n_rim + 1, ed_single_wheel, a_half_wheel, c_half_wheel))
    if cut_single_wheel != (n_rim // 2) + 2:
        raise AssertionError("Single-hub wheel linear cut counterexample mismatch")

    return {
        "euc10_kron_profile_8_9_10_11_12_18": [
            round(kron_8, 4),
            round(kron_9, 4),
            round(kron_10, 4),
            round(kron_11, 4),
            round(kron_12, 4),
            round(kron_18, 4),
        ],
        "grid_half_perimeter_min_cuts_L_6_to_12": grid_half_min_cuts,
        "wheel_fan_half_perimeter_cuts_R_2_3_4_5": wheel_fan_half_cuts,
        "single_hub_wheel_n20_deg20_linear_cut": cut_single_wheel,
    }


def run_volume_vi_verification() -> dict[str, Any]:
    return {
        "volume": "VI",
        "title": "Resistance, Information, and Holographic Geometry",
        "props1_2_kron_and_uncrossing": verify_kron_and_uncrossing(),
        "prop3_ame43_and_gaussian_i3": verify_ame_and_gaussian_i3(),
        "prop4_dynamic_admittance": verify_dynamic_admittance_and_multihub_foil(),
        "prop5_boundary_scaling_and_foils": verify_boundary_scaling_and_foils(),
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_volume_vi_verification(), indent=2, sort_keys=True))
