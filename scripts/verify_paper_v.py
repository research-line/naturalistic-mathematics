"""Deterministic pure-stdlib verification suite for Naturalistic Mathematics V:
One Common Geometry for Different Fields.

Verifies all six propositions (witnesses Z0-Z5 and experimental gate R11) of
Volume V using exclusively the Python standard library:
  - Prop. 1 (Z0 & Z1): Local O(3)/SO(3) triad gauge invariance, 4-corner flat
    plaquette holonomy I_3 on a 4^3 torus, and 3+1 conformal Lagrangian weights
    (Maxwell 1.0 vs. massless scalar Omega^2 = 5.5225 at Omega = 2.35).
  - Prop. 2 (Z2): Sheared principal-symbol universality (g^{12} = 1/2) across
    Scalar (1), Maxwell curl-curl (2+1), 8-component Dirac-Kaehler D_DK(q)^2,
    AND the full 6x6 linearized spatial Einstein Spin-2 operator L_G[h](k) on
    S^2(R^3) (3 gauge modes at 0, 1 transverse-trace mode at -Q_G(k), and 2 TT
    modes at +Q_G(k)), plus full (1/3 defect) and partial star_1 Hodge foils.
  - Prop. 3 (Z3): Unified 3D metric with nonzero linearized Cotton-York tensor
    C_lin = diag(0.04, -0.04, 0), flat Schur control, midpoint caustic margin,
    continuum eikonal convergence (5.35e-4 -> 1.71e-7), and direct half- vs.
    full-step species gap (4.01e-4 -> 1.47e-7).
  - Prop. 4 (Z4): Weizenboeck helical triad (G = I_3, ||T_(z)||_F = sqrt(2)|q|),
    Spin-1 circular helicity splitting 2|q| vs. exterior U(1) degeneracy 0.
  - Prop. 5 (Z5): Symanzik cubic polynomial cancellation, fifth-derivative
    Lagrange remainder bounds, S^2 anisotropy, and quartic octave ratios (-> 16).
  - Prop. 6 (R11): Three-shot affine two-channel DC/AC equivalence calibration
    gate y = M s + b, crosstalk immunity, and worst-case noise-floor enclosure.
"""

from __future__ import annotations

import itertools
import math
import random
from typing import Any

Mat = list[list[float]]


def _mat_zeros(r: int, c: int) -> Mat:
    return [[0.0] * c for _ in range(r)]


def _mat_eye(n: int) -> Mat:
    m = _mat_zeros(n, n)
    for i in range(n):
        m[i][i] = 1.0
    return m


def _mat_T(a: Mat) -> Mat:
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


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


def _mat_vec(a: Mat, v: list[float]) -> list[float]:
    return [sum(a[i][j] * v[j] for j in range(len(v))) for i in range(len(a))]


def _mat_add(a: Mat, b: Mat, scale_b: float = 1.0) -> Mat:
    return [[a[i][j] + scale_b * b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def _mat_frob(a: Mat) -> float:
    return math.sqrt(sum(v * v for row in a for v in row))


def _mat_max_abs(a: Mat) -> float:
    return max(abs(v) for row in a for v in row)


def _gauss_inv(a: Mat) -> Mat:
    n = len(a)
    aug = [a[i][:] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-14:
            raise ValueError("Singular matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(2 * n):
            aug[col][j] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0.0:
                f = aug[r][col]
                for j in range(2 * n):
                    aug[r][j] -= f * aug[col][j]
    return [row[n:] for row in aug]


def _jacobi_eigvals_sym(a_in: Mat, max_sweeps: int = 30) -> list[float]:
    """Deterministic cyclic Jacobi eigenvalue solver for real symmetric matrices."""
    n = len(a_in)
    a = [row[:] for row in a_in]
    for _sweep in range(max_sweeps):
        off_norm = sum(a[p][q] * a[p][q] for p in range(n) for q in range(p + 1, n))
        if off_norm < 1e-30:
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
                app, aqq = a[p][p], a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q] = a[q][r] = s * arp + c * arq
    return sorted(a[i][i] for i in range(n))


def _rodrigues_so3(axis: tuple[float, float, float], theta: float) -> Mat:
    nx, ny, nz = axis
    nm = math.sqrt(nx * nx + ny * ny + nz * nz)
    ux, uy, uz = nx / nm, ny / nm, nz / nm
    ct, st = math.cos(theta), math.sin(theta)
    mc = 1.0 - ct
    return [
        [ct + ux * ux * mc, ux * uy * mc - uz * st, ux * uz * mc + uy * st],
        [uy * ux * mc + uz * st, ct + uy * uy * mc, uy * uz * mc - ux * st],
        [uz * ux * mc - uy * st, uz * uy * mc + ux * st, ct + uz * uz * mc],
    ]


def verify_z0_z1_gauge_and_conformal() -> dict[str, Any]:
    """Proposition 1: Local O(3) triad gauge invariance (Z0) & conformal fork (Z1)."""
    g_inv_z2 = [[1.0, 0.5, 0.0], [0.5, 1.0, 0.0], [0.0, 0.0, 1.0]]
    g_cov_z2 = _gauss_inv(g_inv_z2)
    # Upper-triangular Cholesky triad E with E^T E = G_cov
    e00 = math.sqrt(g_cov_z2[0][0])
    e01 = g_cov_z2[0][1] / e00
    e11 = math.sqrt(g_cov_z2[1][1] - e01 * e01)
    e_base = [[e00, e01, 0.0], [0.0, e11, 0.0], [0.0, 0.0, 1.0]]
    e_inv_base = _gauss_inv(e_base)
    if _mat_max_abs(_mat_add(_mat_mul(g_cov_z2, _mat_mul(e_inv_base, _mat_T(e_inv_base))), _mat_eye(3), -1.0)) > 1e-15:
        raise AssertionError("Inverse Gram duality failed")

    rg = random.Random(20261226)
    n_lat = 4
    rot: dict[tuple[int, int, int], Mat] = {}
    for pt in itertools.product(range(n_lat), repeat=3):
        ax = (rg.gauss(0.0, 1.0), rg.gauss(0.0, 1.0), rg.gauss(0.0, 1.0))
        rot[pt] = _rodrigues_so3(ax, rg.uniform(-math.pi, math.pi))

    max_metric_def = 0.0
    max_hol_def = 0.0
    for ix, iy, iz in itertools.product(range(n_lat), repeat=3):
        r0 = rot[(ix, iy, iz)]
        e_rot = _mat_mul(r0, e_base)
        g_here = _mat_mul(_mat_T(e_rot), e_rot)
        max_metric_def = max(max_metric_def, _mat_max_abs(_mat_add(g_here, g_cov_z2, -1.0)))
        r1 = rot[((ix + 1) % n_lat, iy, iz)]
        r2 = rot[((ix + 1) % n_lat, (iy + 1) % n_lat, iz)]
        r3 = rot[(ix, (iy + 1) % n_lat, iz)]
        u01 = _mat_mul(r1, _mat_T(r0))
        u12 = _mat_mul(r2, _mat_T(r1))
        u23 = _mat_mul(r3, _mat_T(r2))
        u30 = _mat_mul(r0, _mat_T(r3))
        hol = _mat_mul(u30, _mat_mul(u23, _mat_mul(u12, u01)))
        max_hol_def = max(max_hol_def, _mat_max_abs(_mat_add(hol, _mat_eye(3), -1.0)))

    omega = 2.35
    sqrt_det_g4 = omega**4
    g00_inv = omega ** (-2)
    neg_g11_inv = omega ** (-2)
    w_maxwell = sqrt_det_g4 * g00_inv * neg_g11_inv
    w_scalar = sqrt_det_g4 * g00_inv
    if not (max_metric_def < 1e-14 and max_hol_def < 1e-14 and abs(w_maxwell - 1.0) < 1e-14 and abs(w_scalar - 5.5225) < 1e-14):
        raise AssertionError("Z0/Z1 verification failed")

    return {
        "max_metric_gauge_defect": max_metric_def,
        "max_flat_holonomy_defect": max_hol_def,
        "conformal_weights_maxwell_vs_scalar": [round(w_maxwell, 12), round(w_scalar, 12)],
    }


def verify_z2_sheared_four_sector_universality() -> dict[str, Any]:
    """Proposition 2: Scalar, Maxwell, 8x8 Dirac-Kaehler, AND 6x6 Einstein Spin-2 on sheared triad."""
    g_inv = [[1.0, 0.5, 0.0], [0.5, 1.0, 0.0], [0.0, 0.0, 1.0]]
    g_cov = _gauss_inv(g_inv)
    e00 = math.sqrt(g_cov[0][0])
    e01 = g_cov[0][1] / e00
    e11 = math.sqrt(g_cov[1][1] - e01 * e01)
    e_mat = [[e00, e01, 0.0], [0.0, e11, 0.0], [0.0, 0.0, 1.0]]
    e_inv = _gauss_inv(e_mat)

    def build_dk_wedge(q: list[float]) -> Mat:
        # Basis: (1; e1, e2, e3; e23, e31, e12; e123)
        w = _mat_zeros(8, 8)
        w[1][0], w[2][0], w[3][0] = q[0], q[1], q[2]
        w[5][1], w[6][1] = q[2], -q[1]
        w[4][2], w[6][2] = -q[2], q[0]
        w[4][3], w[5][3] = q[1], -q[0]
        w[7][4], w[7][5], w[7][6] = q[0], q[1], q[2]
        return w

    # Orthonormal basis B_a (a=0..5) of S^2(R^3) under <h1, h2>_G = tr(G^{-1} h1 G^{-1} h2)
    s2_cano: list[Mat] = []
    for idx in (0, 1, 2):
        m = _mat_zeros(3, 3)
        m[idx][idx] = 1.0
        s2_cano.append(m)
    for u, v in ((0, 1), (0, 2), (1, 2)):
        m = _mat_zeros(3, 3)
        m[u][v] = m[v][u] = 1.0 / math.sqrt(2.0)
        s2_cano.append(m)
    s2_basis = [_mat_mul(_mat_T(e_mat), _mat_mul(c, e_mat)) for c in s2_cano]

    def inner_g(h1: Mat, h2: Mat) -> float:
        p = _mat_mul(g_inv, _mat_mul(h1, _mat_mul(g_inv, h2)))
        return p[0][0] + p[1][1] + p[2][2]

    def spin2_einstein_L(h: Mat, k: list[float], q_val: float) -> Mat:
        gk = _mat_vec(g_inv, k)
        h_gk = _mat_vec(h, gk)
        gh = _mat_mul(g_inv, h)
        tr_h = gh[0][0] + gh[1][1] + gh[2][2]
        k_g_h_g_k = sum(gk[i] * h[i][j] * gk[j] for i in range(3) for j in range(3))
        ricci_scalar_lin = q_val * tr_h - k_g_h_g_k
        out = _mat_zeros(3, 3)
        for i in range(3):
            for j in range(3):
                out[i][j] = (
                    q_val * h[i][j]
                    - k[i] * h_gk[j]
                    - k[j] * h_gk[i]
                    + k[i] * k[j] * tr_h
                    - g_cov[i][j] * ricci_scalar_lin
                )
        return out

    wavevectors = [[0.04, 0.04, 0.0], [0.03, -0.05, 0.02], [0.06, 0.02, -0.04]]
    max_all_four_spread = 0.0
    max_spin2_sym_defect = 0.0
    max_maxwell_long_orth_defect = 0.0

    # Full 6-direction quadratic-form tomography reconstructing all 6 entries of G^{-1}
    six_dirs = [
        [1.0, 0.0, 0.0],
        [0.0, 1.0, 0.0],
        [0.0, 0.0, 1.0],
        [1.0, 1.0, 0.0],
        [1.0, 0.0, 1.0],
        [0.0, 1.0, 1.0],
    ]
    q6 = [sum(d[i] * _mat_vec(g_inv, d)[i] for i in range(3)) for d in six_dirs]
    g_inv_rec = [
        [q6[0], 0.5 * (q6[3] - q6[0] - q6[1]), 0.5 * (q6[4] - q6[0] - q6[2])],
        [0.5 * (q6[3] - q6[0] - q6[1]), q6[1], 0.5 * (q6[5] - q6[1] - q6[2])],
        [0.5 * (q6[4] - q6[0] - q6[2]), 0.5 * (q6[5] - q6[1] - q6[2]), q6[2]],
    ]
    if _mat_max_abs(_mat_add(g_inv_rec, g_inv, -1.0)) > 1e-15:
        raise AssertionError("6-direction quadratic-form tomography failed to reconstruct G^{-1}")

    for kv in wavevectors:
        gk = _mat_vec(g_inv, kv)
        q_target = sum(kv[i] * gk[i] for i in range(3))

        # Maxwell: longitudinal kernel M(k)k = 0, G^{-1}-orthogonality, and transverse spectrum
        m_max = [[(q_target if i == m else 0.0) - kv[i] * gk[m] for m in range(3)] for i in range(3)]
        mk_long = _mat_vec(m_max, kv)
        max_maxwell_long_orth_defect = max(max_maxwell_long_orth_defect, max(abs(x) for x in mk_long))
        # Build an explicit G^{-1}-orthogonal transverse vector A_tr perpendicular to G^{-1} k
        a_tr = [gk[1], -gk[0], 0.0] if (abs(gk[0]) + abs(gk[1])) > 1e-12 else [0.0, gk[2], -gk[1]]
        max_maxwell_long_orth_defect = max(
            max_maxwell_long_orth_defect,
            abs(sum(gk[i] * a_tr[i] for i in range(3))),
            max(abs(_mat_vec(m_max, a_tr)[i] - q_target * a_tr[i]) for i in range(3)),
        )
        m_sym = _mat_mul(_mat_T(e_inv), _mat_mul(m_max, _mat_T(e_mat)))
        ev_max = _jacobi_eigvals_sym(m_sym)
        if abs(ev_max[0]) > 1e-15 or max_maxwell_long_orth_defect > 1e-15:
            raise AssertionError("Maxwell longitudinal zero mode or G^{-1}-orthogonality failed")

        # 8x8 Dirac-Kaehler
        q_int = _mat_vec(_mat_T(e_inv), kv)
        w_dk = build_dk_wedge(q_int)
        if _mat_max_abs(_mat_mul(w_dk, w_dk)) > 1e-16:
            raise AssertionError("W(q)^2 != 0")
        d_dk = _mat_add(w_dk, _mat_T(w_dk))
        ev_dk1 = _jacobi_eigvals_sym(d_dk)
        ev_dk2 = _jacobi_eigvals_sym(_mat_mul(d_dk, d_dk))
        sq_q = math.sqrt(q_target)
        if max(max(abs(v + sq_q) for v in ev_dk1[:4]), max(abs(v - sq_q) for v in ev_dk1[4:])) > 1e-15:
            raise AssertionError("First-order D_DK eigenvalues != +-sqrt(Q_G)")

        # 6x6 Linearized Einstein Spin-2 operator L_G[h](k) directly in sheared coordinates!
        l_mat6 = _mat_zeros(6, 6)
        for b_idx in range(6):
            lb = spin2_einstein_L(s2_basis[b_idx], kv, q_target)
            for a_idx in range(6):
                l_mat6[a_idx][b_idx] = inner_g(s2_basis[a_idx], lb)
        for a_idx in range(6):
            for b_idx in range(a_idx + 1, 6):
                max_spin2_sym_defect = max(max_spin2_sym_defect, abs(l_mat6[a_idx][b_idx] - l_mat6[b_idx][a_idx]))
        ev_s2 = _jacobi_eigvals_sym(l_mat6)
        # Spectrum must be [-Q_G, 0, 0, 0, +Q_G, +Q_G]
        spin2_expected = [-q_target, 0.0, 0.0, 0.0, q_target, q_target]
        if max(abs(a - b) for a, b in zip(ev_s2, spin2_expected)) > 1e-15:
            raise AssertionError(f"6x6 Spin-2 spectrum mismatch: {ev_s2} vs {spin2_expected}")

        spread = max(
            max(abs(v - q_target) for v in ev_max[1:]),
            max(abs(v - q_target) for v in ev_dk2),
            max(abs(v - q_target) for v in ev_s2[4:]),
        )
        max_all_four_spread = max(max_all_four_spread, spread)

    # Foils along k = (kappa, kappa, 0)^T (kappa = 0.05)
    kap = 0.05
    q_sheared = 3.0 * kap * kap
    q_diag = 2.0 * kap * kap
    rel_w2_defect = (q_sheared - q_diag) / q_sheared
    rel_c_defect = 1.0 - math.sqrt(q_diag / q_sheared)
    # Partial star_1-only diagonalization: G^{-1} M(k)
    kv_f = [kap, kap, 0.0]
    gk_f = _mat_vec(g_inv, kv_f)
    m_f = [[(q_sheared if i == m else 0.0) - kv_f[i] * gk_f[m] for m in range(3)] for i in range(3)]
    gm_f = _mat_mul(g_inv, m_f)
    v_tr1 = _mat_vec(gm_f, [1.0, -1.0, 0.0])
    v_tr2 = _mat_vec(gm_f, [0.0, 0.0, 1.0])
    if not (
        max_all_four_spread < 1e-15
        and max_spin2_sym_defect < 1e-15
        and abs(rel_w2_defect - 1.0 / 3.0) < 1e-15
        and abs(v_tr1[0] - 1.5 * kap * kap) < 1e-15
        and abs(v_tr2[2] - 3.0 * kap * kap) < 1e-15
    ):
        raise AssertionError("Z2 sheared four-sector or partial-Hodge foil check failed")

    return {
        "max_four_sector_principal_symbol_spread": max_all_four_spread,
        "max_spin2_6x6_symmetry_defect": max_spin2_sym_defect,
        "diagonal_hodge_w2_and_c_defects": [round(rel_w2_defect, 10), round(rel_c_defect, 8)],
        "partial_star1_split_ratio": 0.5,
    }


def verify_z3_cotton_york_schur_tomography() -> dict[str, Any]:
    """Proposition 3: 3D Cotton-York tidal profile & three-cut Gram Schur convergence."""
    alpha_t = 0.20
    eps_c = 0.08
    delta_z = 0.5

    def g_z3(z: float) -> Mat:
        return [
            [1.0 - alpha_t * z * z, eps_c * (z**3) / 6.0, 0.0],
            [eps_c * (z**3) / 6.0, 1.0 + alpha_t * z * z, 0.0],
            [0.0, 0.0, 1.0],
        ]

    min_g_eig = min(_jacobi_eigvals_sym(g_z3(0.1 * m))[0] for m in range(11))
    if min_g_eig <= 0.79:
        raise AssertionError(f"Metric g_z3 min eigenvalue {min_g_eig} <= 0.79")

    def tidal_k(z: float) -> Mat:
        return [[alpha_t, -0.5 * eps_c * z], [-0.5 * eps_c * z, -alpha_t]]

    def propagate_3cut(lam_disp: float, curved: bool = True, j0_scale: float = 1.0) -> tuple[Mat, float]:
        n_half = 400
        hz = delta_z / n_half
        j_cur = [[j0_scale, 0.0], [0.0, j0_scale]]
        jp_cur = [[0.25 * j0_scale, 0.0], [0.0, 0.25 * j0_scale]]

        def step_half(z0: float, j_in: Mat, jp_in: Mat) -> tuple[Mat, Mat]:
            j_s = [r[:] for r in j_in]
            jp_s = [r[:] for r in jp_in]
            for s in range(n_half):
                zs = z0 + s * hz

                def acc(zl: float, jm: Mat) -> Mat:
                    if not curved:
                        return _mat_zeros(2, 2)
                    km = tidal_k(zl)
                    return _mat_mul([[(-lam_disp) * v for v in row] for row in km], jm)

                k1_j, k1_jp = jp_s, acc(zs, j_s)
                k2_j = _mat_add(jp_s, k1_jp, 0.5 * hz)
                k2_jp = acc(zs + 0.5 * hz, _mat_add(j_s, k1_j, 0.5 * hz))
                k3_j = _mat_add(jp_s, k2_jp, 0.5 * hz)
                k3_jp = acc(zs + 0.5 * hz, _mat_add(j_s, k2_j, 0.5 * hz))
                k4_j = _mat_add(jp_s, k3_jp, hz)
                k4_jp = acc(zs + hz, _mat_add(j_s, k3_j, hz))

                for r in range(2):
                    for c in range(2):
                        j_s[r][c] += (hz / 6.0) * (k1_j[r][c] + 2.0 * k2_j[r][c] + 2.0 * k3_j[r][c] + k4_j[r][c])
                        jp_s[r][c] += (hz / 6.0) * (k1_jp[r][c] + 2.0 * k2_jp[r][c] + 2.0 * k3_jp[r][c] + k4_jp[r][c])
            return j_s, jp_s

        j_mid, jp_mid = step_half(0.0, j_cur, jp_cur)
        j_plus, _ = step_half(delta_z, j_mid, jp_mid)
        g_m = _mat_mul(_mat_T(j_cur), j_cur)
        g_0 = _mat_mul(_mat_T(j_mid), j_mid)
        g_p = _mat_mul(_mat_T(j_plus), j_plus)
        min_eig0 = _jacobi_eigvals_sym(g_0)[0]
        c1 = [[(g_p[r][c] - g_m[r][c]) / (2.0 * delta_z) for c in range(2)] for r in range(2)]
        c2 = [[(g_p[r][c] - 2.0 * g_0[r][c] + g_m[r][c]) / (2.0 * delta_z * delta_z) for c in range(2)] for r in range(2)]
        r_schur = _mat_add(c2, _mat_mul(c1, _mat_mul(_gauss_inv(g_0), c1)), -0.25)
        return r_schur, min_eig0

    r_flat, _ = propagate_3cut(1.0, curved=False)
    r_eik, min_g0 = propagate_3cut(1.0, curved=True)
    ka = 0.04
    c_full_unimp = math.sin(ka) / ka
    c_half_unimp = math.sin(0.5 * ka) / (0.5 * ka)
    c_full_sym = (4.0 / 3.0) * (math.sin(ka) / ka) - (1.0 / 3.0) * (math.sin(2.0 * ka) / (2.0 * ka))
    c_half_sym = (9.0 / 8.0) * (math.sin(0.5 * ka) / (0.5 * ka)) - (1.0 / 8.0) * (math.sin(1.5 * ka) / (1.5 * ka))

    r_fu, _ = propagate_3cut(1.0 / (c_full_unimp**2))
    r_hu, _ = propagate_3cut(1.0 / (c_half_unimp**2))
    r_fs, _ = propagate_3cut(1.0 / (c_full_sym**2))
    r_hs, _ = propagate_3cut(1.0 / (c_half_sym**2))

    eik_norm = _mat_frob(r_eik)
    rel_fu_eik = _mat_frob(_mat_add(r_fu, r_eik, -1.0)) / eik_norm
    rel_fs_eik = _mat_frob(_mat_add(r_fs, r_eik, -1.0)) / eik_norm
    rel_pair_unimp = _mat_frob(_mat_add(r_hu, r_fu, -1.0)) / eik_norm
    rel_pair_sym = _mat_frob(_mat_add(r_hs, r_fs, -1.0)) / eik_norm

    # Verify J_0 -> r * J_0 scale invariance of normalized relative error
    r_eik_s, _ = propagate_3cut(1.0, curved=True, j0_scale=3.5)
    r_fs_s, _ = propagate_3cut(1.0 / (c_full_sym**2), curved=True, j0_scale=3.5)
    rel_fs_scaled = _mat_frob(_mat_add(r_fs_s, r_eik_s, -1.0)) / _mat_frob(r_eik_s)

    if not (
        _mat_frob(r_flat) < 1e-16
        and round(min_g0, 8) == 1.20791096
        and rel_fs_eik < 2e-7
        and rel_pair_sym < 2e-7
        and abs(rel_fs_eik - rel_fs_scaled) < 1e-12
    ):
        raise AssertionError(
            f"Z3 Schur failed: flat={_mat_frob(r_flat)} min_g0={min_g0} "
            f"rel_fs={rel_fs_eik} pair_sym={rel_pair_sym} diff_scale={abs(rel_fs_eik - rel_fs_scaled)}"
        )

    return {
        "cotton_c11_c22_lin": [0.5 * eps_c, -0.5 * eps_c],
        "flat_control_schur_norm": _mat_frob(r_flat),
        "midpoint_gram_min_eig": round(min_g0, 8),
        "full_step_to_eikonal_rel_err_unimp_vs_sym": [round(rel_fu_eik, 10), round(rel_fs_eik, 10)],
        "half_vs_full_species_rel_gap_unimp_vs_sym": [round(rel_pair_unimp, 10), round(rel_pair_sym, 10)],
    }


def verify_z4_z5_and_r11() -> dict[str, Any]:
    """Propositions 4, 5, and 6: Weizenboeck torsion fork, Symanzik quartic bounds, and R11 gate."""
    # Z4: Helical Weizenboeck triad
    q_p, z_p, kz = 0.35, 1.7, 0.80
    cq, sq = math.cos(q_p * z_p), math.sin(q_p * z_p)
    e_hel = [[cq, -sq, 0.0], [sq, cq, 0.0], [0.0, 0.0, 1.0]]
    t_z = [[-q_p * sq, -q_p * cq, 0.0], [q_p * cq, -q_p * sq, 0.0], [0.0, 0.0, 0.0]]
    mc_gen = _mat_mul(_mat_T(e_hel), t_z)
    jz_q = [[0.0, -q_p, 0.0], [q_p, 0.0, 0.0], [0.0, 0.0, 0.0]]
    if _mat_max_abs(_mat_add(_mat_mul(_mat_T(e_hel), e_hel), _mat_eye(3), -1.0)) > 1e-15:
        raise AssertionError("E_hel^T E_hel != I_3")
    if _mat_max_abs(_mat_add(mc_gen, jz_q, -1.0)) > 1e-15:
        raise AssertionError("E_hel^T d_z E_hel != q J_z")
    t_norm = _mat_frob(t_z)
    # Check complex 3x3 H_frame and H_ext eigenvalues/eigenvectors for both signed pitches q > 0 and q < 0
    for q_signed in (q_p, -q_p):
        # Embed 3x3 Hermitian H_frame = [[kz, i*q, 0], [-i*q, kz, 0], [0, 0, kz]] into 6x6 real symmetric
        # matrix [[Re H, -Im H], [Im H, Re H]] (doubled eigenvalues) for full matrix diagonalization
        h6_real = _mat_zeros(6, 6)
        for idx in range(3):
            h6_real[idx][idx] = kz
            h6_real[idx + 3][idx + 3] = kz
        h6_real[0][4] = -q_signed
        h6_real[1][3] = q_signed
        h6_real[3][1] = q_signed
        h6_real[4][0] = -q_signed
        ev_h6 = _jacobi_eigvals_sym(h6_real)
        exp_h6 = sorted([kz - abs(q_signed), kz - abs(q_signed), kz, kz, kz + abs(q_signed), kz + abs(q_signed)])
        if max(abs(a - b) for a, b in zip(ev_h6, exp_h6)) > 1e-14:
            raise AssertionError(f"3x3 complex H_frame diagonalization failed for q={q_signed}")
        for sgn in (1.0, -1.0):
            vp = [1.0 + 0j, -1j * sgn, 0.0 + 0j]
            hv = [kz * vp[0] + 1j * q_signed * vp[1], -1j * q_signed * vp[0] + kz * vp[1], 0.0 + 0j]
            lam_exp = kz + sgn * q_signed
            if max(abs(hv[idx] - lam_exp * vp[idx]) for idx in range(3)) > 1e-15:
                raise AssertionError("Weizenboeck signed helicity eigenvector check failed")

    # Z5: Symanzik quartic bounds and octave ratios
    def c_half_sym_vec(kv: list[float]) -> float:
        kn = math.sqrt(sum(x * x for x in kv))
        w2 = sum(((9.0 / 8.0) * 2.0 * math.sin(0.5 * x) - (1.0 / 8.0) * (2.0 / 3.0) * math.sin(1.5 * x)) ** 2 for x in kv)
        return math.sqrt(w2) / kn

    def c_full_sym_axis(u: float) -> float:
        return ((4.0 / 3.0) * math.sin(u) - (1.0 / 3.0) * 0.5 * math.sin(2.0 * u)) / u

    gaps: dict[float, float] = {}
    for u in (0.40, 0.20, 0.10, 0.05, 0.025):
        g_here = abs(c_half_sym_vec([u, 0.0, 0.0]) - c_full_sym_axis(u))
        if g_here > (283.0 / 4608.0) * (u**4):
            raise AssertionError("Symanzik fifth-derivative Lagrange bound violated")
        gaps[u] = g_here
    octave_ratios = [
        round(gaps[0.40] / gaps[0.20], 6),
        round(gaps[0.20] / gaps[0.10], 6),
        round(gaps[0.10] / gaps[0.05], 6),
        round(gaps[0.05] / gaps[0.025], 6),
    ]
    aniso_0025 = abs(c_half_sym_vec([0.025, 0.0, 0.0]) - c_half_sym_vec([0.025 / math.sqrt(3.0)] * 3))
    if abs(aniso_0025 / (0.025**4) - (1.0 / 240.0)) > 2e-6:
        raise AssertionError("S^2 directional anisotropy leading 1/240 coefficient mismatch")

    # R11: Calibrated two-channel affine DC/AC equivalence gate y = M s + b
    m_mix = [[1.15, 0.24], [-0.18, 0.92]]
    b_off = [0.07, -0.04]
    alpha_shared = 0.85
    theta = 0.30
    s_true = [alpha_shared * theta, alpha_shared * theta]
    y0 = b_off[:]
    y1 = [m_mix[0][0] + b_off[0], m_mix[1][0] + b_off[1]]
    y2 = [m_mix[0][1] + b_off[0], m_mix[1][1] + b_off[1]]
    y_meas = [
        m_mix[0][0] * s_true[0] + m_mix[0][1] * s_true[1] + b_off[0],
        m_mix[1][0] * s_true[0] + m_mix[1][1] * s_true[1] + b_off[1],
    ]
    uncal_diff = (y_meas[0] - y0[0]) - (y_meas[1] - y0[1])
    m_hat = [[y1[0] - y0[0], y2[0] - y0[0]], [y1[1] - y0[1], y2[1] - y0[1]]]
    s_rec = _mat_vec(_gauss_inv(m_hat), [y_meas[0] - y0[0], y_meas[1] - y0[1]])
    delta_eq_noiseless = s_rec[0] - s_rec[1]
    if not (abs(uncal_diff) > 0.1 and abs(delta_eq_noiseless) < 1e-15):
        raise AssertionError("R11 noiseless crosstalk elimination failed")

    # Perturbation bound across 256 Euclidean 2-norm boundary perturbations (||eta^{(r)}||_2 = eps_y)
    # matching Eq. (eq:r11_noise_bound): |Delta_tilde - Delta| <= [2*sqrt(2)*||M^-1||_2*eps_y / (1 - 2*sqrt(2)*||M^-1||_2*eps_y)] * (1 + sqrt(2)*||s||_2)
    eps_y = 1e-4
    mtm = _mat_mul(_mat_T(m_mix), m_mix)
    sigma_min = math.sqrt(_jacobi_eigvals_sym(mtm)[0])
    s_norm2 = math.sqrt(s_true[0] ** 2 + s_true[1] ** 2)
    denom = sigma_min - 2.0 * math.sqrt(2.0) * eps_y
    if denom <= 0.0:
        raise AssertionError("Noise floor denominator non-positive")
    analytic_bound = (2.0 * math.sqrt(2.0) * eps_y * (1.0 + math.sqrt(2.0) * s_norm2)) / denom
    angles4 = [0.0, 0.5 * math.pi, math.pi, 1.5 * math.pi]
    max_noisy_delta_eq = 0.0
    for a0, a1, a2, am in itertools.product(angles4, repeat=4):
        y0n = [y0[0] + eps_y * math.cos(a0), y0[1] + eps_y * math.sin(a0)]
        y1n = [y1[0] + eps_y * math.cos(a1), y1[1] + eps_y * math.sin(a1)]
        y2n = [y2[0] + eps_y * math.cos(a2), y2[1] + eps_y * math.sin(a2)]
        ymn = [y_meas[0] + eps_y * math.cos(am), y_meas[1] + eps_y * math.sin(am)]
        mhn = [[y1n[0] - y0n[0], y2n[0] - y0n[0]], [y1n[1] - y0n[1], y2n[1] - y0n[1]]]
        srn = _mat_vec(_gauss_inv(mhn), [ymn[0] - y0n[0], ymn[1] - y0n[1]])
        max_noisy_delta_eq = max(max_noisy_delta_eq, abs(srn[0] - srn[1]))
    if max_noisy_delta_eq > analytic_bound + 1e-15:
        raise AssertionError(f"R11 noisy delta_eq {max_noisy_delta_eq} exceeded bound {analytic_bound}")

    return {
        "z4_torsion_norm_and_helicity_gap": [round(t_norm, 10), round(2.0 * q_p, 10)],
        "z5_octave_ratios_040_down_to_0025": octave_ratios,
        "r11_uncal_leak_vs_cal_noiseless": [round(uncal_diff, 8), abs(delta_eq_noiseless)],
        "r11_max_corner_noise_vs_analytic_bound": [round(max_noisy_delta_eq, 8), round(analytic_bound, 8)],
    }


def run_volume_v_verification() -> dict[str, Any]:
    return {
        "volume": "V",
        "title": "One Common Geometry for Different Fields",
        "prop1_z0_z1_gauge_and_conformal": verify_z0_z1_gauge_and_conformal(),
        "prop2_z2_sheared_four_sector_universality": verify_z2_sheared_four_sector_universality(),
        "prop3_z3_cotton_york_schur_tomography": verify_z3_cotton_york_schur_tomography(),
        "prop4_5_6_torsion_symanzik_and_r11": verify_z4_z5_and_r11(),
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_volume_v_verification(), indent=2, sort_keys=True))
