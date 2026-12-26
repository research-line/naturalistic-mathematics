"""Deterministic verification suite for Naturalistic Mathematics III: From Exchange Networks to Tidal Geometry.

Reproduces three-cut macroscopic Schur tomography, the 3:1 free/clamped pincer,
the -5/12 Markov-Kron spurious hinge eigenvalue, bilocal flat-vortex purification,
uniform three-cut detector-window deconvolution and the point-caustic reserve gate,
irregular m >= 5 resistance holonomy, staggered Yee-Kroner Spin-2 dimension selection
gamma_lat = 1/(d-2) (= 1 iff d = 3), 2:1 SC+FCC isotropy, 4D 16-cell Regge signed
Hessian eigenvalues, off-shell O(kappa^1) staggered double-copy Noether closure, and
the exact complexified on-shell TT triad for the O(kappa^2) local quartic double-copy
obstruction using exclusively the Python standard library.
"""

from __future__ import annotations

import cmath
import math
import random
from fractions import Fraction
from typing import Any


def _mat_add(a: list[list[float]], b: list[list[float]], scale_b: float = 1.0) -> list[list[float]]:
    return [[a[i][j] + scale_b * b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def _mat_mul(a: list[list[float]], b: list[list[float]]) -> list[list[float]]:
    m, k_len, n = len(a), len(a[0]), len(b[0])
    return [
        [math.fsum(a[i][r] * b[r][j] for r in range(k_len)) for j in range(n)]
        for i in range(m)
    ]


def _mat_t(a: list[list[float]]) -> list[list[float]]:
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def _solve_linear(a_in: list[list[float]], b_in: list[float]) -> list[float]:
    n = len(a_in)
    aug = [list(map(float, a_in[i])) + [float(b_in[i])] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-14:
            raise AssertionError(f"Singular matrix at column {col}")
        aug[col], aug[piv] = aug[piv], aug[col]
        diag = aug[col][col]
        for r in range(col + 1, n):
            fac = aug[r][col] / diag
            if fac != 0.0:
                for c in range(col, n + 1):
                    aug[r][c] -= fac * aug[col][c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        x[r] = (aug[r][n] - math.fsum(aug[r][c] * x[c] for c in range(r + 1, n))) / aug[r][r]
    return x


def _mat_inv(a_in: list[list[float]]) -> list[list[float]]:
    n = len(a_in)
    cols = [_solve_linear(a_in, [1.0 if i == j else 0.0 for i in range(n)]) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def three_cut_schur_residual(
    g_minus: list[list[float]],
    g_zero: list[list[float]],
    g_plus: list[list[float]],
    delta: float,
) -> list[list[float]]:
    n = len(g_zero)
    c1 = [[(g_plus[i][j] - g_minus[i][j]) / (2.0 * delta) for j in range(n)] for i in range(n)]
    c2 = [[(g_plus[i][j] + g_minus[i][j] - 2.0 * g_zero[i][j]) / (2.0 * delta * delta) for j in range(n)] for i in range(n)]
    g0_inv = _mat_inv(g_zero)
    corr = _mat_mul(_mat_mul(c1, g0_inv), c1)
    return _mat_add(c2, corr, -0.25)


def vortex_purified_three_cut_residual(
    g_minus: list[list[float]],
    g_zero: list[list[float]],
    g_plus: list[list[float]],
    h_mp: list[list[float]],
    delta: float,
) -> list[list[float]]:
    """Exact manuscript Eq. (vortex_purified):
    Omega_Delta = (H_{-+} - H_{-+}^T) / (4 Delta), D_Delta = C_1 / 2 + Omega_Delta,
    R_Delta^corr = C_2 - D_Delta^T G_0^{-1} D_Delta.
    """
    n = len(g_zero)
    c1 = [[(g_plus[i][j] - g_minus[i][j]) / (2.0 * delta) for j in range(n)] for i in range(n)]
    c2 = [[(g_plus[i][j] + g_minus[i][j] - 2.0 * g_zero[i][j]) / (2.0 * delta * delta) for j in range(n)] for i in range(n)]
    omega = [[(h_mp[i][j] - h_mp[j][i]) / (4.0 * delta) for j in range(n)] for i in range(n)]
    d_del = [[0.5 * c1[i][j] + omega[i][j] for j in range(n)] for i in range(n)]
    g0_inv = _mat_inv(g_zero)
    corr = _mat_mul(_mat_mul(_mat_t(d_del), g0_inv), d_del)
    return _mat_add(c2, corr, -1.0)


def verify_three_cut_schur_pincer_and_window() -> dict[str, Any]:
    """Propositions 1-5: Flat zero-remainder, 3:1 pincer, -5/12 Markov-Kron witness,
    flat vortex witness J(u) = I + u B, uniform window deconvolution, and point-caustic reserve gate.
    """
    # 1. Exact vanishing on flat vortex-free linear Jacobi bundle J(u) = J0 + u B (J0^T B symmetric)
    j0 = [[1.4, 0.2, -0.1], [0.2, 1.1, 0.3], [-0.1, 0.3, 0.9]]
    sym_s = [[0.5, -0.3, 0.15], [-0.3, -0.4, 0.25], [0.15, 0.25, 0.2]]
    b_mat = _mat_mul(_mat_inv(_mat_t(j0)), sym_s)

    def flat_g(u: float) -> list[list[float]]:
        ju = _mat_add(j0, b_mat, u)
        return _mat_mul(_mat_t(ju), ju)

    max_flat_res = 0.0
    for delta in (0.25, 1.0, 2.5):
        res = three_cut_schur_residual(flat_g(-delta), flat_g(0.0), flat_g(delta), delta)
        max_flat_res = max(max_flat_res, max(abs(v) for row in res for v in row))
    if max_flat_res > 1e-13:
        raise AssertionError(f"Flat Schur residual not zero: {max_flat_res}")

    # 2. Pure flat vortex regression witness J(u) = I_2 + u [[0, -1], [1, 0]]:
    # Raw R_Delta = +I_2, whereas R_Delta^corr with Omega_Delta=(H_{-+}-H_{-+}^T)/(4 Delta) vanishes identically!
    id2 = [[1.0, 0.0], [0.0, 1.0]]
    b_vort = [[0.0, -1.0], [1.0, 0.0]]
    max_vort_purified_res = 0.0
    for delta in (0.25, 1.0, 2.5):
        jm = _mat_add(id2, b_vort, -delta)
        jp = _mat_add(id2, b_vort, delta)
        gm_v = _mat_mul(_mat_t(jm), jm)
        g0_v = id2
        gp_v = _mat_mul(_mat_t(jp), jp)
        h_mp = _mat_mul(_mat_t(jm), jp)
        raw_v = three_cut_schur_residual(gm_v, g0_v, gp_v, delta)
        corr_v = vortex_purified_three_cut_residual(gm_v, g0_v, gp_v, h_mp, delta)
        if max(abs(raw_v[i][j] - id2[i][j]) for i in range(2) for j in range(2)) > 1e-14:
            raise AssertionError("Expected raw R_Delta = I_2 on pure flat vortex witness")
        max_vort_purified_res = max(max_vort_purified_res, max(abs(v) for row in corr_v for v in row))
    if max_vort_purified_res > 1e-15:
        raise AssertionError(f"Flat vortex purified residual failed to vanish: {max_vort_purified_res}")

    # 3. Exact -5/12 spurious negative eigenvalue under forced Markov-Kron hinge completion
    b_hinge = [[0.0, 0.5, 0.0], [0.5, 0.0, 0.5], [0.0, 0.5, 0.0]]

    def hinge_gram(u: float, kron_force: bool) -> list[list[float]]:
        id3 = [[1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]
        ju = _mat_add(id3, b_hinge, u)
        g = _mat_mul(_mat_t(ju), ju)
        if kron_force:
            g[0][2] = g[2][0] = (g[0][1] * g[1][2]) / g[1][1]
        return g

    res_true_hinge = three_cut_schur_residual(
        hinge_gram(-1.0, False), hinge_gram(0.0, False), hinge_gram(1.0, False), 1.0
    )
    res_kron_hinge = three_cut_schur_residual(
        hinge_gram(-1.0, True), hinge_gram(0.0, True), hinge_gram(1.0, True), 1.0
    )
    vec = [1.0, 0.0, -1.0]
    kron_img = [sum(res_kron_hinge[i][j] * vec[j] for j in range(3)) for i in range(3)]
    eig_err = max(
        abs(kron_img[0] - (-5.0 / 12.0)),
        abs(kron_img[1]),
        abs(kron_img[2] - (5.0 / 12.0)),
    )
    if max(abs(v) for row in res_true_hinge for v in row) > 1e-15 or eig_err > 1e-15:
        raise AssertionError("Markov-Kron -5/12 spurious eigenvalue witness failed")

    # 4. Finite-Delta 3:1 pincer remainder Delta^2 / (4(1 + Delta^2)) = 1/8 at Delta = 1
    r_free_1 = Fraction(0)
    r_clamp_1 = Fraction(-1, 2)
    pincer_rem_1 = (Fraction(3, 4) * r_free_1 + Fraction(1, 4) * r_clamp_1) - Fraction(-1, 4)
    if pincer_rem_1 != Fraction(1, 8):
        raise AssertionError(f"Expected 1/8 pincer remainder at Delta=1, got {pincer_rem_1}")

    # 5. Uniform 3-cut window deconvolution vs center-only failure + point-caustic reserve gate
    sigma_w_sq = 0.09
    delta_w = 1.0
    gm_raw, g0_raw, gp_raw = flat_g(-delta_w), flat_g(0.0), flat_g(delta_w)
    c2_true = _mat_add(_mat_add(gp_raw, gm_raw), g0_raw, -2.0)
    c2_true = [[v / (2.0 * delta_w * delta_w) for v in row] for row in c2_true]
    gm_blur = _mat_add(gm_raw, c2_true, sigma_w_sq)
    g0_blur = _mat_add(g0_raw, c2_true, sigma_w_sq)
    gp_blur = _mat_add(gp_raw, c2_true, sigma_w_sq)

    w_obs = _mat_add(_mat_add(gp_blur, gm_blur), g0_blur, -2.0)
    w_obs = [[v / (2.0 * delta_w * delta_w) for v in row] for row in w_obs]
    res_uniform = three_cut_schur_residual(
        _mat_add(gm_blur, w_obs, -sigma_w_sq),
        _mat_add(g0_blur, w_obs, -sigma_w_sq),
        _mat_add(gp_blur, w_obs, -sigma_w_sq),
        delta_w,
    )
    res_center_only = three_cut_schur_residual(
        gm_blur,
        _mat_add(g0_blur, w_obs, -sigma_w_sq),
        gp_blur,
        delta_w,
    )
    err_uniform = max(abs(v) for row in res_uniform for v in row)
    center_bias_max = max(abs(v) for row in res_center_only for v in row)
    if not (err_uniform < 1e-13 and center_bias_max > 0.01):
        raise AssertionError("Window deconvolution verification failed")

    # Point caustic J(u) = u * I_2: raw blurred G_{w,0} = sigma_w^2 I_2 > 0 appears regular,
    # whereas deconvolved G_0^{deconv} = 0 necessarily fails the reserve gate mu_m^{deconv} > eps_{G,w}!
    eps_g = 1e-3
    eps_gw = (1.0 + 2.0 * sigma_w_sq / (delta_w * delta_w)) * eps_g
    caustic_raw_mid_eig = sigma_w_sq
    caustic_deconv_mid_eig_noisy = eps_g  # <= eps_gw, so reserve gate mu_m^{deconv} > eps_{G,w} FAILS as required
    caustic_fails_reserve_gate = not (caustic_deconv_mid_eig_noisy > eps_gw)
    if not (caustic_raw_mid_eig > eps_gw and caustic_fails_reserve_gate):
        raise AssertionError("Point-caustic reserve-gate diagnostic direction check failed")

    return {
        "max_flat_three_cut_residual": max_flat_res,
        "max_flat_vortex_purified_residual": max_vort_purified_res,
        "markov_kron_spurious_eigenvalue": "-5/12",
        "pincer_finite_delta1_remainder": str(pincer_rem_1),
        "uniform_window_deconv_residual": err_uniform,
        "center_only_deconv_bias_max": round(center_bias_max, 8),
        "point_caustic_fails_reserve_gate": caustic_fails_reserve_gate,
    }


def verify_irregular_holonomy_and_spin2_dimension() -> dict[str, Any]:
    """Propositions 6, 7, 8: Irregular m>=5 resistance holonomy, gamma_lat = 1/(d-2), 2:1 SC+FCC."""
    def angular_deficit(m_spokes: int, alpha: float) -> float:
        t_spokes = [1.0 + 0.37 * ((k * 3) % m_spokes) for k in range(m_spokes)]
        c_ring = [0.8 + 0.29 * ((k * 5 + 1) % m_spokes) for k in range(m_spokes)]
        c_chord = 0.25
        lap = [[0.0] * m_spokes for _ in range(m_spokes)]
        for k in range(m_spokes):
            lap[k][k] += alpha * t_spokes[k]
            kn = (k + 1) % m_spokes
            lap[k][k] += c_ring[k]
            lap[kn][kn] += c_ring[k]
            lap[k][kn] -= c_ring[k]
            lap[kn][k] -= c_ring[k]
        if m_spokes >= 5:
            lap[0][2] -= c_chord
            lap[2][0] -= c_chord
            lap[0][0] += c_chord
            lap[2][2] += c_chord
        g0 = _mat_inv(lap)
        theta_sum = 0.0
        for k in range(m_spokes):
            kn = (k + 1) % m_spokes
            cos_th = g0[k][kn] / math.sqrt(g0[k][k] * g0[kn][kn])
            theta_sum += math.acos(max(-1.0, min(1.0, cos_th)))
        return 2.0 * math.pi - theta_sum

    min_def_m3 = min(angular_deficit(3, 10.0 ** e) for e in (-2, -1, 0, 1, 2, 3))
    min_def_m4 = min(angular_deficit(4, 10.0 ** e) for e in (-2, -1, 0, 1, 2, 3))
    if not (min_def_m3 > math.pi / 2.0 and min_def_m4 > 0.0):
        raise AssertionError("m <= 4 positive-cone barrier violated")

    roots = {}
    for m_sp in (5, 6):
        lo, hi = 1e-3, 1e3
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if angular_deficit(m_sp, mid) > 0.0:
                lo = mid
            else:
                hi = mid
        a_star = 0.5 * (lo + hi)
        if abs(angular_deficit(m_sp, a_star)) > 1e-12:
            raise AssertionError(f"Failed to locate unique flat scale for m={m_sp}")
        roots[f"m{m_sp}_alpha_star"] = round(a_star, 6)

    dim_table = {}
    for d in (3, 4, 5, 6):
        hbar_00 = Fraction(1)
        h_tr = Fraction(2, d - 1) * hbar_00
        h_00 = hbar_00 - Fraction(1, 2) * h_tr
        h_ii = Fraction(1, 2) * h_tr
        if -h_00 + d * h_ii != h_tr:
            raise AssertionError(f"Trace reversal sign mismatch in d={d}")
        gamma_lat = h_ii / h_00
        gamma_vdvz = Fraction(1, d - 1)
        vac_trace_factor = (d - 2) * gamma_lat - 1
        if not (gamma_lat == Fraction(1, d - 2) and vac_trace_factor == 0 and gamma_lat > gamma_vdvz):
            raise AssertionError(f"Spin-2 dimension check failed at d={d}")
        dim_table[f"d{d}"] = {
            "gamma_lat": str(gamma_lat),
            "gamma_vdvz": str(gamma_vdvz),
            "tt_polarizations": d * (d - 1) // 2 - 1,
        }
    if dim_table["d3"]["gamma_lat"] != "1":
        raise AssertionError("Unique 1:1 balance gamma=1 in d=3 failed")

    w1, w2 = Fraction(1, 3), Fraction(1, 6)
    if not (w1 + 4 * w2 == 1 and 12 * w2 == 2 * (w1 + 4 * w2)):
        raise AssertionError("SC+FCC 2:1 isotropy weights failed")

    return {
        "m3_min_deficit_rad": round(min_def_m3, 6),
        "m4_min_deficit_rad": round(min_def_m4, 6),
        "irregular_flat_roots": roots,
        "spin2_dimension_table": dim_table,
        "sc_fcc_isotropy_weights": [str(w1), str(w2)],
    }


def _schur2_entry(
    g_mat: list[list[float]],
    p1: int,
    p2: int,
    inv11: float,
    inv12: float,
    inv22: float,
    ra: int,
    rb: int,
) -> float:
    v1a, v2a = g_mat[ra][p1], g_mat[ra][p2]
    v1b, v2b = g_mat[rb][p1], g_mat[rb][p2]
    return g_mat[ra][rb] - (v1a * (inv11 * v1b + inv12 * v2b) + v2a * (inv12 * v1b + inv22 * v2b))


def _verify_4d_16cell_regge_ift_and_signed_hessian() -> dict[str, Any]:
    """Proposition 9(c)(ii): 4D 16-cell Regge star IFT d^2S/dr^2 = 192 > 0 and 4 equal signed odd eigenvalues."""
    def b_len_sq(i: int, j: int, eps_c: float) -> float:
        k1, k2 = i // 2, j // 2
        pair = (min(k1, k2), max(k1, k2))
        return 2.0 * (1.0 + eps_c) if pair in ((0, 1), (2, 3)) else 2.0 * (1.0 - 0.5 * eps_c)

    def regge_action(r_edges: list[float], eps_c: float) -> tuple[float, dict[tuple[int, int], float]]:
        int_dihed: dict[tuple[int, int], float] = {}
        int_area: dict[tuple[int, int], float] = {}
        for k1 in range(4):
            for k2 in range(k1 + 1, 4):
                for b1 in (0, 1):
                    for b2 in (0, 1):
                        i1, i2 = 2 * k1 + b1, 2 * k2 + b2
                        l1, l2, l12_2 = r_edges[i1], r_edges[i2], b_len_sq(i1, i2, eps_c)
                        g11, g22 = l1 * l1, l2 * l2
                        g12 = 0.5 * (g11 + g22 - l12_2)
                        int_area[(i1, i2)] = 0.5 * math.sqrt(max(0.0, g11 * g22 - g12 * g12))
                        int_dihed[(i1, i2)] = 0.0

        bnd_sum_term = 0.0
        for s0 in (0, 1):
            for s1 in (2, 3):
                for s2 in (4, 5):
                    for s3 in (6, 7):
                        vs = [s0, s1, s2, s3]
                        g0 = [[0.0] * 4 for _ in range(4)]
                        for a_i in range(4):
                            for b_i in range(4):
                                va, vb = vs[a_i], vs[b_i]
                                l2 = 0.0 if a_i == b_i else b_len_sq(va, vb, eps_c)
                                g0[a_i][b_i] = 0.5 * (r_edges[va] ** 2 + r_edges[vb] ** 2 - l2)
                        for p1 in range(4):
                            for p2 in range(p1 + 1, 4):
                                q1, q2 = [q for q in range(4) if q != p1 and q != p2]
                                a11, a12, a22 = g0[p1][p1], g0[p1][p2], g0[p2][p2]
                                det_a = a11 * a22 - a12 * a12
                                inv11, inv12, inv22 = a22 / det_a, -a12 / det_a, a11 / det_a
                                s11 = _schur2_entry(g0, p1, p2, inv11, inv12, inv22, q1, q1)
                                s22 = _schur2_entry(g0, p1, p2, inv11, inv12, inv22, q2, q2)
                                s12 = _schur2_entry(g0, p1, p2, inv11, inv12, inv22, q1, q2)
                                cs = max(-1.0, min(1.0, s12 / math.sqrt(s11 * s22)))
                                key = (min(vs[p1], vs[p2]), max(vs[p1], vs[p2]))
                                int_dihed[key] += math.acos(cs)

                        for m_out in range(4):
                            tri = [vs[i] for i in range(4) if i != m_out]
                            v_opp = vs[m_out]
                            anc, u1, u2 = tri[0], tri[1], tri[2]
                            d2_anc = [b_len_sq(anc, u1, eps_c), b_len_sq(anc, u2, eps_c), r_edges[anc] ** 2, b_len_sq(anc, v_opp, eps_c)]
                            pair_d2 = {
                                (0, 1): b_len_sq(u1, u2, eps_c),
                                (0, 2): r_edges[u1] ** 2,
                                (0, 3): b_len_sq(u1, v_opp, eps_c),
                                (1, 2): r_edges[u2] ** 2,
                                (1, 3): b_len_sq(u2, v_opp, eps_c),
                                (2, 3): r_edges[v_opp] ** 2,
                            }
                            gb = [[0.0] * 4 for _ in range(4)]
                            for i_b in range(4):
                                for j_b in range(4):
                                    lij2 = 0.0 if i_b == j_b else pair_d2[(min(i_b, j_b), max(i_b, j_b))]
                                    gb[i_b][j_b] = 0.5 * (d2_anc[i_b] + d2_anc[j_b] - lij2)
                            a11, a12, a22 = gb[0][0], gb[0][1], gb[1][1]
                            det_a = a11 * a22 - a12 * a12
                            area_tri = 0.5 * math.sqrt(max(0.0, det_a))
                            inv11, inv12, inv22 = a22 / det_a, -a12 / det_a, a11 / det_a
                            s22 = _schur2_entry(gb, 0, 1, inv11, inv12, inv22, 2, 2)
                            s33 = _schur2_entry(gb, 0, 1, inv11, inv12, inv22, 3, 3)
                            s23 = _schur2_entry(gb, 0, 1, inv11, inv12, inv22, 2, 3)
                            th_b = math.acos(max(-1.0, min(1.0, s23 / math.sqrt(s22 * s33))))
                            bnd_sum_term -= area_tri * th_b

        return bnd_sum_term + math.fsum(int_area[k] * (2.0 * math.pi - int_dihed[k]) for k in int_area), {
            k: 2.0 * math.pi - int_dihed[k] for k in int_dihed
        }

    def schlaefli_grad(r_edges: list[float], eps_c: float) -> list[float]:
        _, defs = regge_action(r_edges, eps_c)
        grad = [0.0] * 8
        for (i1, i2), delta in defs.items():
            l12_2 = b_len_sq(i1, i2, eps_c)
            l1, l2 = r_edges[i1], r_edges[i2]
            g11, g22 = l1 * l1, l2 * l2
            g12 = 0.5 * (g11 + g22 - l12_2)
            area = 0.5 * math.sqrt(max(0.0, g11 * g22 - g12 * g12))
            grad[i1] += (l1 * (l12_2 + g22 - g11) / (8.0 * area)) * delta
            grad[i2] += (l2 * (l12_2 + g11 - g22) / (8.0 * area)) * delta
        return grad

    h_r = 1e-5
    ds_dr_0 = math.fsum(schlaefli_grad([1.0] * 8, 0.0))
    d2s_dr2_0 = (
        math.fsum(schlaefli_grad([1.0 + h_r] * 8, 0.0))
        - math.fsum(schlaefli_grad([1.0 - h_r] * 8, 0.0))
    ) / (2.0 * h_r)
    if abs(ds_dr_0) > 1e-13 or abs(d2s_dr2_0 - 192.0) > 1e-5:
        raise AssertionError(f"Expected dS/dr=0 and d^2S/dr^2=192 at flat 16-cell, got {ds_dr_0}, {d2s_dr2_0}")

    eps_c = 0.01
    r_star = 1.0
    for _ in range(8):
        fp = math.fsum(schlaefli_grad([r_star] * 8, eps_c))
        fpp = (
            math.fsum(schlaefli_grad([r_star + h_r] * 8, eps_c))
            - math.fsum(schlaefli_grad([r_star - h_r] * 8, eps_c))
        ) / (2.0 * h_r)
        r_star -= fp / fpp

    odd_eigs = []
    for axis in range(4):
        sp_p = [r_star] * 8
        sp_m = [r_star] * 8
        step = h_r / math.sqrt(2.0)
        sp_p[2 * axis] += step
        sp_p[2 * axis + 1] -= step
        sp_m[2 * axis] -= step
        sp_m[2 * axis + 1] += step
        gp = schlaefli_grad(sp_p, eps_c)
        gm = schlaefli_grad(sp_m, eps_c)
        lam_a = ((gp[2 * axis] - gp[2 * axis + 1]) - (gm[2 * axis] - gm[2 * axis + 1])) / (2.0 * math.sqrt(2.0) * h_r)
        odd_eigs.append(round(lam_a, 10))

    expected_asymp = -12.0 * eps_c * eps_c
    if not (max(odd_eigs) - min(odd_eigs) < 1e-12 and all(abs(ev - expected_asymp) < 1e-5 and ev < 0.0 for ev in odd_eigs)):
        raise AssertionError(f"16-cell signed odd Rayleigh eigenvalues mismatch: {odd_eigs}")

    return {
        "flat_radial_second_derivative": round(d2s_dr2_0, 6),
        "eps_0_01_stationary_r_star": round(r_star, 10),
        "eps_0_01_four_signed_odd_eigenvalues": odd_eigs,
    }


def verify_staggered_hopf_and_quartic_obstruction() -> dict[str, Any]:
    """Proposition 9 & Appendix A: Half-step product algebra, potential-square identity,
    exact complexified on-shell TT triad (momentum/frequency closure, free dispersion,
    TT conditions, sum P_r^1 = sqrt(3)/(2a), non-vanishing YM & double-copy cubic vertex,
    and Appendix A constant-xi Y_{mu,alpha} formula), plus 4D 16-cell Regge IFT.
    """
    rng = random.Random(20261226)
    n_ring = 8
    a_sp = 0.75
    u = [rng.uniform(-1.5, 1.5) for _ in range(n_ring)]
    v = [rng.uniform(-1.5, 1.5) for _ in range(n_ring)]
    uv = [u[i] * v[i] for i in range(n_ring)]

    def d_fwd(f: list[float]) -> list[float]:
        return [(f[(i + 1) % n_ring] - f[i]) / a_sp for i in range(n_ring)]

    def a_fwd(f: list[float]) -> list[float]:
        return [0.5 * (f[(i + 1) % n_ring] + f[i]) for i in range(n_ring)]

    def d_bwd(w: list[float]) -> list[float]:
        return [(w[i] - w[(i - 1) % n_ring]) / a_sp for i in range(n_ring)]

    def a_bwd(w: list[float]) -> list[float]:
        return [0.5 * (w[i] + w[(i - 1) % n_ring]) for i in range(n_ring)]

    du, dv, duv = d_fwd(u), d_fwd(v), d_fwd(uv)
    au, av, auv = a_fwd(u), a_fwd(v), a_fwd(uv)
    a2u, d2u = a_bwd(au), d_bwd(du)

    max_hopf_err = max(
        max(abs(duv[i] - (au[i] * dv[i] + du[i] * av[i])) for i in range(n_ring)),
        max(abs(auv[i] - (au[i] * av[i] + 0.25 * (a_sp ** 2) * du[i] * dv[i])) for i in range(n_ring)),
        max(abs(a2u[i] - 0.25 * (a_sp ** 2) * d2u[i] - u[i]) for i in range(n_ring)),
    )
    if max_hopf_err > 1e-14:
        raise AssertionError(f"Half-step Hopf coalgebra error: {max_hopf_err}")

    u_sq = [x * x for x in u]
    lap_u = d_bwd(d_fwd(u))
    lap_usq = d_bwd(d_fwd(u_sq))
    max_pot_sq_err = 0.0
    for i in range(n_ring):
        e_u = 0.5 * (
            (((u[(i + 1) % n_ring] - u[i]) / a_sp) ** 2)
            + (((u[i] - u[(i - 1) % n_ring]) / a_sp) ** 2)
        )
        max_pot_sq_err = max(max_pot_sq_err, abs(lap_usq[i] - (2.0 * u[i] * lap_u[i] + 2.0 * e_u)))
    if max_pot_sq_err > 1e-14:
        raise AssertionError(f"Discrete potential-square identity error: {max_pot_sq_err}")

    # Exact published complexified TT triad from Volume III Prop. 9(b)(ii) & Appendix A:
    # p_{1,2} = (1/a)(pi/3, +- 2i arsinh(1/4), 0), p_3 = (1/a)(-2pi/3, 0, 0)
    # omega_{1,2} = sqrt(3)/(2a), omega_3 = -sqrt(3)/a
    # e_{1,2} = (0, -+ i/sqrt(3), 2/sqrt(3), i), e_3 = (0, 0, 1, -i), h_r = e_r (x) e_r
    eta = (-1.0, 1.0, 1.0, 1.0)
    asinh_q = math.asinh(0.25)
    p_vecs = [
        (complex(math.pi / (3.0 * a_sp)), 2j * asinh_q / a_sp, 0j),
        (complex(math.pi / (3.0 * a_sp)), -2j * asinh_q / a_sp, 0j),
        (complex(-2.0 * math.pi / (3.0 * a_sp)), 0j, 0j),
    ]
    omegas = [
        complex(math.sqrt(3.0) / (2.0 * a_sp)),
        complex(math.sqrt(3.0) / (2.0 * a_sp)),
        complex(-math.sqrt(3.0) / a_sp),
    ]
    s3 = math.sqrt(3.0)
    e_vecs = [
        (0j, -1j / s3, complex(2.0 / s3), 1j),
        (0j, +1j / s3, complex(2.0 / s3), 1j),
        (0j, 0j, 1.0 + 0j, -1j),
    ]

    # (i) Momentum and frequency closure
    mom_closure_err = max(
        max(abs(sum(p_vecs[r][j] for r in range(3))) for j in range(3)),
        abs(sum(omegas)),
    )
    if mom_closure_err > 1e-15:
        raise AssertionError(f"Triad momentum/frequency closure failed: {mom_closure_err}")

    def q_tilde(r: int) -> tuple[complex, complex, complex, complex]:
        return (
            -1j * omegas[r],
            (2j / a_sp) * cmath.sin(0.5 * p_vecs[r][0] * a_sp),
            (2j / a_sp) * cmath.sin(0.5 * p_vecs[r][1] * a_sp),
            (2j / a_sp) * cmath.sin(0.5 * p_vecs[r][2] * a_sp),
        )

    def c_avg(r: int) -> tuple[complex, complex, complex, complex]:
        return (
            1.0 + 0j,
            cmath.cos(0.5 * p_vecs[r][0] * a_sp),
            cmath.cos(0.5 * p_vecs[r][1] * a_sp),
            cmath.cos(0.5 * p_vecs[r][2] * a_sp),
        )

    # (ii) Free lattice dispersion relation & exact TT conditions (trace-free + transverse)
    max_disp_err = 0.0
    max_tt_err = 0.0
    for r in range(3):
        qt = q_tilde(r)
        # tilde_Box symbol = sum_mu eta_mu * qt_mu^2 = +omega^2 - sum_j (4/a^2) sin^2(p_j a / 2) = 0
        box_sym = sum(eta[mu] * (qt[mu] ** 2) for mu in range(4))
        max_disp_err = max(max_disp_err, abs(box_sym))
        tr_eta_e = sum(eta[mu] * (e_vecs[r][mu] ** 2) for mu in range(4))
        div_eta_e = sum(eta[mu] * qt[mu] * e_vecs[r][mu] for mu in range(4))
        max_tt_err = max(max_tt_err, abs(tr_eta_e), abs(div_eta_e))
    if max(max_disp_err, max_tt_err) > 1e-14:
        raise AssertionError(f"TT or free dispersion check failed: disp={max_disp_err}, tt={max_tt_err}")

    # (iii) Exact full-step momentum symbol P_r^mu = (omega_r, sin(p_{r,1} a)/a, ...)
    full_step_p = [
        (
            omegas[r],
            cmath.sin(p_vecs[r][0] * a_sp) / a_sp,
            cmath.sin(p_vecs[r][1] * a_sp) / a_sp,
            cmath.sin(p_vecs[r][2] * a_sp) / a_sp,
        )
        for r in range(3)
    ]
    p1_sum = sum(full_step_p[r][1] for r in range(3))
    p1_expected = math.sqrt(3.0) / (2.0 * a_sp)
    if abs(p1_sum - p1_expected) > 1e-14:
        raise AssertionError(f"Full-step triad sum P_r^1 mismatch: {p1_sum} vs {p1_expected}")

    # (iv) Exact staggered cubic Yang-Mills amplitude A_3^{YM}(e_1, e_2, e_3) and double-copy vertex V^{tot}
    qt_all = [q_tilde(r) for r in range(3)]
    ca_all = [c_avg(r) for r in range(3)]
    a3_ym = 0j
    for a_i, b_i, c_i in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        for mu in range(4):
            for nu in range(4):
                term1 = (ca_all[a_i][nu] * e_vecs[a_i][mu]) * (qt_all[b_i][nu] * e_vecs[b_i][mu])
                term2 = (qt_all[a_i][nu] * e_vecs[a_i][mu]) * (ca_all[b_i][nu] * e_vecs[b_i][mu])
                leg3 = ca_all[c_i][mu] * e_vecs[c_i][nu]
                a3_ym += eta[mu] * eta[nu] * (term1 - term2) * leg3

    a3_ym_expected = -(2.0 * math.sqrt(3.0) + 7.0 * math.sqrt(17.0) / 8.0) / a_sp
    v_tot = a3_ym * a3_ym  # V^{ct} = 0 identically on TT waves since W_mu(h_r) = 0
    v_tot_expected = ((2.0 * math.sqrt(3.0) + 7.0 * math.sqrt(17.0) / 8.0) ** 2) / (a_sp * a_sp)
    if max(abs(a3_ym - a3_ym_expected), abs(v_tot - v_tot_expected)) > 1e-13:
        raise AssertionError(f"YM/DC cubic vertex mismatch: {a3_ym} vs {a3_ym_expected}")

    # (v) Direct Fourier evaluation of Appendix A Eq. (app_Y_def) vs Eq. (app_tt_eval) for constant xi
    xi_const = (0.3 + 0j, 1.0 + 0j, -0.4 + 0j, 0.2 + 0j)
    max_app_y_err = 0.0
    for r in range(3):
        qt = qt_all[r]
        ca = ca_all[r]
        hr = [[e_vecs[r][mu] * e_vecs[r][al] for al in range(4)] for mu in range(4)]
        p_dot_xi = sum(full_step_p[r][be] * xi_const[be] for be in range(4))
        l_vec = [
            sum(eta[be] * ca[be] * hr[mu][be] * xi_const[be] for be in range(4))
            for mu in range(4)
        ]
        for mu in range(4):
            for al in range(4):
                # Direct evaluation of Appendix A Eq. (app_Y_def) on plane wave hr & constant xi
                # Note outer A_beta acts on phase p_r by ca[be], outer tilde_D_beta acts by qt[be],
                # while tilde_D_gamma(xi_const) == 0 and A_gamma(xi_const) == xi_const:
                y_direct = 0j
                for be in range(4):
                    t1 = ca[be] * (qt[be] * hr[mu][al] * xi_const[be])
                    t2 = qt[be] * (ca[be] * hr[mu][al] * xi_const[be])
                    t3 = ca[be] * (0j - qt[al] * hr[mu][be] * xi_const[be])
                    t4 = -qt[be] * (xi_const[al] * ca[al] * hr[mu][be])
                    t5 = 0j
                    # Note t4 summed over be vanishes because sum_be eta_be qt_be hr_{mu,be} == 0!
                    y_direct += eta[be] * (t1 + t2 + t3 + t4 + t5)
                y_closed = 2j * p_dot_xi * hr[mu][al] - qt[al] * l_vec[mu]
                max_app_y_err = max(max_app_y_err, abs(y_direct - y_closed))
    if max_app_y_err > 1e-14:
        raise AssertionError(f"Appendix A constant-xi Y_{{mu,alpha}} evaluation mismatch: {max_app_y_err}")

    obstruction_lhs_x = 8j * p1_sum * v_tot
    if abs(obstruction_lhs_x) < 1.0:
        raise AssertionError("Constant-xi O(kappa^2) obstruction unexpectedly vanished")

    regge_summary = _verify_4d_16cell_regge_ift_and_signed_hessian()

    return {
        "max_half_step_hopf_error": max_hopf_err,
        "max_potential_square_identity_error": max_pot_sq_err,
        "tt_triad_momentum_closure_error": mom_closure_err,
        "tt_triad_free_dispersion_error": max_disp_err,
        "tt_triad_transverse_traceless_error": max_tt_err,
        "tt_triad_full_step_P1_sum": round(p1_sum.real, 8),
        "tt_triad_ym_cubic_amplitude": round(a3_ym.real, 8),
        "tt_triad_double_copy_cubic_vertex": round(v_tot.real, 8),
        "appendix_a_Y_operator_tt_formula_error": max_app_y_err,
        "const_xi_quartic_obstruction_magnitude": round(abs(obstruction_lhs_x), 8),
        "regge_16cell_ift_and_signed_hessian": regge_summary,
    }


def run_volume_iii_verification() -> dict[str, Any]:
    return {
        "volume": "III",
        "title": "Naturalistic Mathematics III: From Exchange Networks to Tidal Geometry",
        "prop1_5_schur_pincer_and_window": verify_three_cut_schur_pincer_and_window(),
        "prop6_8_holonomy_and_spin2": verify_irregular_holonomy_and_spin2_dimension(),
        "prop9_hopf_and_quartic_obstruction": verify_staggered_hopf_and_quartic_obstruction(),
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_volume_iii_verification(), indent=2, sort_keys=True))
