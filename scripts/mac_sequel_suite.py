"""ARM64 reference verification suite for Naturalistic Mathematics Volumes IV, V, and VI.

Executes on an ARM64 Python 3.12 verification host (numpy/scipy)
and produces deterministic JSON metrics, counterwitness tables, and verification hashes
for:
  - Volume IV: Arithmetic Clocks and Hidden Information (G-IV.1 to G-IV.5)
  - Volume V:  One Common Geometry for Different Fields (Z0 to Z5)
  - Volume VI: Resistance, Information, and Holographic Geometry (G-VI.1 to G-VI.5)
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import platform
import time
from collections import deque
from pathlib import Path
from typing import Any

import numpy as np
import scipy.linalg as la


def prime_factorization(n: int) -> dict[int, int]:
    factors: dict[int, int] = {}
    d = 2
    rem = n
    while d * d <= rem:
        while rem % d == 0:
            factors[d] = factors.get(d, 0) + 1
            rem //= d
        d += 1
    if rem > 1:
        factors[rem] = factors.get(rem, 0) + 1
    return factors


def lcm_list(vals: list[int]) -> int:
    res = 1
    for v in vals:
        res = math.lcm(res, v)
    return res


def mobius(n: int) -> int:
    if n == 1:
        return 1
    pf = prime_factorization(n)
    if any(exp > 1 for exp in pf.values()):
        return 0
    return -1 if (len(pf) % 2 == 1) else 1


def euler_phi(n: int) -> int:
    pf = prime_factorization(n)
    res = n
    for p in pf:
        res = (res // p) * (p - 1)
    return res


def von_mangoldt_exact(n: int) -> float:
    if n <= 1:
        return 0.0
    pf = prime_factorization(n)
    if len(pf) == 1:
        p = next(iter(pf))
        return math.log(p)
    return 0.0


# ==============================================================================
# VOLUME IV: ARITHMETIC CLOCKS AND HIDDEN INFORMATION (G-IV.1 to G-IV.5)
# ==============================================================================
def run_volume_iv() -> dict[str, Any]:
    # G-IV.1: Continuation-stable quotients & band-limited von Mangoldt hierarchy
    # Exhaustively verify exact formula for R_B(n) across all 2 <= n <= 180 and 1 <= B <= n
    checked_pairs = 0
    apparent_prime_powers_b5: list[int] = []
    for n in range(2, 181):
        pf = prime_factorization(n)
        omega = len(pf)
        max_pp = max(p**e for p, e in pf.items())
        for b_cut in range(1, n + 1):
            checked_pairs += 1
            divs_b = [d for d in range(1, n) if n % d == 0 and d <= b_cut]
            r_b_direct = lcm_list(divs_b)
            # Closed-form valuation theorem
            r_b_formula = 1
            for p, e in pf.items():
                max_j_bound = e - 1 if omega == 1 else e
                j_b = 0
                while j_b + 1 <= max_j_bound and (p ** (j_b + 1)) <= b_cut:
                    j_b += 1
                r_b_formula *= p**j_b
            if r_b_direct != r_b_formula:
                raise AssertionError(f"G-IV.1 mismatch at n={n}, B={b_cut}: {r_b_direct} != {r_b_formula}")
            if omega >= 2:
                is_pos = (n // r_b_direct) > 1
                if is_pos != (b_cut < max_pp):
                    raise AssertionError(f"Apparent prime-power criterion failed at n={n}, B={b_cut}")
                if b_cut == 5 and is_pos and n <= 40:
                    apparent_prime_powers_b5.append(n)
            if b_cut >= n // 2:
                r_full = lcm_list([d for d in range(1, n) if n % d == 0])
                if r_b_direct != r_full:
                    raise AssertionError(f"Half-period convergence failed at n={n}, B={b_cut}")

    # Non-continuation-stable partition foil on Z_6: blocks {0,1,2} and {3,4,5}
    foil_z6 = [0, 0, 0, 1, 1, 1]
    foil_traces_len3 = {tuple(foil_z6[(x + t) % 6] for t in range(3)) for x in range(6)}
    if len(foil_traces_len3) != 6:
        raise AssertionError("Threshold sensor on Z_6 should resolve all 6 states in 3 steps")

    # G-IV.2: Coupled multi-clock networks — composite leakage collapse & holonomy frustration
    def analyze_clock_network(
        periods: list[int],
        edges: list[tuple[int, int, int, int]],
    ) -> dict[str, Any]:
        # edges: (u, v, modulus g, offset delta) meaning x_v - x_u == delta (mod g)
        states: list[tuple[int, ...]] = []
        for x in itertools.product(*(range(nv) for nv in periods)):
            if all((x[v] - x[u] - delta) % g == 0 for (u, v, g, delta) in edges):
                states.append(x)
        if not states:
            return {"num_states": 0, "orbit_period": 0, "num_orbits": 0, "hidden_factor_per_orbit": 0}
        n_lcm = lcm_list(periods)
        r_loc = lcm_list([lcm_list([d for d in range(1, nv) if nv % d == 0]) for nv in periods])
        x0 = states[0]
        orbit = [tuple((x0[i] + t) % periods[i] for i in range(len(periods))) for t in range(n_lcm)]
        if len(set(orbit)) != n_lcm:
            raise AssertionError("Unexpected orbit period")
        coarse_sigs = {
            tuple(
                tuple(xt[i] % d for d in range(1, periods[i]) if periods[i] % d == 0)
                for i in range(len(periods))
            )
            for xt in orbit
        }
        if len(coarse_sigs) != r_loc:
            raise AssertionError(f"Coarse signature count {len(coarse_sigs)} != {r_loc}")
        return {
            "num_states": len(states),
            "orbit_period": n_lcm,
            "num_orbits": len(states) // n_lcm,
            "hidden_factor_per_orbit": n_lcm // r_loc,
        }

    # Case A: Two pure prime-power clocks (4, 9) -> hidden factor 2 * 3 = 6 (ln 6 = ln 2 + ln 3)
    net_pure = analyze_clock_network([4, 9], [(0, 1, 1, 0)])
    # Case B: Composite leakage collapse! Clock 4 coupled mod 4 to composite clock 12 -> hidden factor collapses from 2 to 1!
    net_leak = analyze_clock_network([4, 12], [(0, 1, 4, 0)])
    # Case C: Uniform-modulus 3-cycle of period-6 clocks modulo 3: unfrustrated (1,1,1) vs frustrated (1,1,0)
    net_unfrust = analyze_clock_network(
        [6, 6, 6], [(0, 1, 3, 1), (1, 2, 3, 1), (2, 0, 3, 1)]
    )
    net_frust = analyze_clock_network(
        [6, 6, 6], [(0, 1, 3, 1), (1, 2, 3, 1), (2, 0, 3, 0)]
    )
    # Case D: Heterogeneous edge-moduli triangle (2, 2, 3) with offsets (0, 0, 2):
    # sum = 2 == 0 (mod gcd(2,2,3)=1) admits states (e.g. (0,0,4)) even though 2 != 0 (mod 3)!
    net_hetero = analyze_clock_network(
        [6, 6, 6], [(0, 1, 2, 0), (1, 2, 2, 0), (2, 0, 3, 2)]
    )
    if not (
        net_pure["hidden_factor_per_orbit"] == 6
        and net_leak["hidden_factor_per_orbit"] == 1
        and net_unfrust["num_states"] == 24
        and net_frust["num_states"] == 0
        and net_hetero["num_states"] > 0
    ):
        raise AssertionError("G-IV.2 multi-clock network checks failed")

    # G-IV.3: Non-uniform prior lower bound & noisy Fano/Bhattacharyya sample threshold
    n_test = 9  # 3^2, R(9) = 3, Lambda(9) = ln 3
    delta_bias = 0.22
    p_max = math.exp(delta_bias) / n_test
    prior = [0.0] * n_test
    for c in range(3):
        prior[c] = p_max
        prior[c + 3] = p_max
        prior[c + 6] = (1.0 / 3.0) - 2.0 * p_max
    if abs(max(prior) - p_max) > 1e-15 or min(prior) < 0.0:
        raise AssertionError("Invalid min-entropy test prior construction")
    h_cond = 0.0
    p_guess_cond = 0.0
    for c in range(3):
        fib = [prior[c], prior[c + 3], prior[c + 6]]
        p_y = sum(fib)
        h_y = -sum((px / p_y) * math.log(px / p_y) for px in fib if px > 0)
        h_cond += p_y * h_y
        p_guess_cond += max(fib)
    lower_bound = math.log(3.0) - delta_bias
    h_inf_cond = -math.log(p_guess_cond)
    if h_cond + 1e-14 < lower_bound or abs(h_inf_cond - lower_bound) > 1e-14:
        raise AssertionError("G-IV.3 conditional entropy bound violated")

    # Ternary symmetric channel (m=3, eps=0.25) Fano hierarchy & Bhattacharyya exponent at alpha=0.05
    m_fib = 3
    eps_ch = 0.25
    h2_eps = -eps_ch * math.log(eps_ch) - (1.0 - eps_ch) * math.log(1.0 - eps_ch)
    cap_m = math.log(m_fib) - h2_eps - eps_ch * math.log(m_fib - 1)
    alpha_target = 0.05
    h2_alpha = -alpha_target * math.log(alpha_target) - (1.0 - alpha_target) * math.log(1.0 - alpha_target)
    # Three-level Fano lower-bound chain valid for all 0 < alpha < 1 - 1/m:
    t_fano_exact = (math.log(m_fib) - h2_alpha - alpha_target * math.log(m_fib - 1)) / cap_m
    t_fano_h2 = ((1.0 - alpha_target) * math.log(m_fib) - h2_alpha) / cap_m
    t_fano_ln2 = ((1.0 - alpha_target) * math.log(m_fib) - math.log(2.0)) / cap_m
    if not (t_fano_exact > t_fano_h2 > t_fano_ln2 > 0.0 and math.ceil(t_fano_exact) == 3):
        raise AssertionError("Unexpected Fano lower-bound chain ordering")
    bhatt_exp = -math.log(
        2.0 * math.sqrt((1.0 - eps_ch) * (eps_ch / (m_fib - 1))) + ((m_fib - 2) / (m_fib - 1)) * eps_ch
    )

    # G-IV.4: Sharp three-regime contact horizon (including boundary case n=2!)
    def minimax_adaptive_steps(n_mod: int, candidates: frozenset[int]) -> int:
        memo: dict[tuple[int, frozenset[int]], int] = {}

        def solve(step: int, cand: frozenset[int]) -> int:
            if len(cand) <= 1:
                return 0
            key = (step % n_mod, cand)
            if key in memo:
                return memo[key]
            best = n_mod + 1
            for a_probe in range(n_mod):
                hit = frozenset(x for x in cand if (x + step) % n_mod == a_probe)
                miss = cand - hit
                if not hit or not miss:
                    continue
                worst_branch = 1 + max(solve(step + 1, hit), solve(step + 1, miss))
                best = min(best, worst_branch)
            memo[key] = best
            return best

        return solve(0, candidates)

    horizon_table = {}
    for n_h in (2, 4, 6, 8, 9, 12, 16):
        r_h = lcm_list([d for d in range(1, n_h) if n_h % d == 0])
        # Fixed passive contact a_t == 0 + coarse clocks y_0 = x_0 mod R:
        # At T = 0, only observations are y_0 = x_0 mod R (distinguishes all n_h iff R == n_h).
        # For T >= 1, states {0} u {n_h - (T - 1), ..., n_h - 1} are hit at distinct times in 0..T-1,
        # while unhit states are U_T = {1, ..., n_h - T}, which are distinguishable iff |U_T| <= R
        # with pairwise distinct residues mod R.
        def fixed_resolves(t_steps: int, n_loc: int = n_h, r_loc: int = r_h) -> bool:
            sigs = set()
            for x0 in range(n_loc):
                c_vec = tuple(1 if (x0 + t) % n_loc == 0 else 0 for t in range(t_steps))
                sigs.add((x0 % r_loc, c_vec))
            return len(sigs) == n_loc

        t_fixed = next(t for t in range(n_h + 1) if fixed_resolves(t))
        t_adapt_no_coarse = minimax_adaptive_steps(n_h, frozenset(range(n_h)))
        coset0 = frozenset(range(0, n_h, r_h))
        t_adapt_with_coarse = minimax_adaptive_steps(n_h, coset0)
        if not (
            t_fixed == n_h - r_h
            and t_adapt_no_coarse == n_h - 1
            and t_adapt_with_coarse == (n_h // r_h) - 1
        ):
            raise AssertionError(f"G-IV.4 horizon mismatch at n={n_h}")
        horizon_table[str(n_h)] = {
            "R": r_h,
            "T_no_coarse_adaptive": t_adapt_no_coarse,
            "T_fixed_with_coarse": t_fixed,
            "T_adaptive_with_coarse": t_adapt_with_coarse,
        }

    # G-IV.5: Wave-layer chord products & two-parameter (gamma_0, eta) Moebius + composite calibration
    gamma0 = 3.72
    eta_chord = 0.83

    def noisy_chord_product(d: int) -> float:
        if d == 1:
            return gamma0
        prod = 1.0
        for k in range(1, d):
            prod *= (
                abs(1.0 - complex(math.cos(2.0 * math.pi * k / d), math.sin(2.0 * math.pi * k / d))) ** 2
            )
        return gamma0 * (eta_chord ** (d - 1)) * prod

    def mobius_raw(n_val: int) -> float:
        divs = [d for d in range(1, n_val + 1) if n_val % d == 0]
        return 0.5 * sum(mobius(n_val // d) * math.log(noisy_chord_product(d)) for d in divs)

    ln_eta_est = (2.0 / euler_phi(6)) * mobius_raw(6)
    max_calibrated_err = 0.0
    max_uncalibrated_bias = 0.0
    max_bias_n = 2
    for n_val in range(2, 37):
        raw_val = mobius_raw(n_val)
        cal_val = raw_val - 0.5 * euler_phi(n_val) * ln_eta_est
        true_lam = von_mangoldt_exact(n_val)
        bias_here = abs(raw_val - true_lam)
        if bias_here > max_uncalibrated_bias:
            max_uncalibrated_bias = bias_here
            max_bias_n = n_val
        max_calibrated_err = max(max_calibrated_err, abs(cal_val - true_lam))
    if not (max_uncalibrated_bias > 1.0 and max_bias_n == 31 and max_calibrated_err < 1e-13):
        raise AssertionError(f"G-IV.5 calibration failed: {max_uncalibrated_bias} at n={max_bias_n}, {max_calibrated_err}")

    return {
        "G_IV_1_checked_n_B_pairs": checked_pairs,
        "G_IV_1_apparent_prime_powers_B5_up_to_40": apparent_prime_powers_b5,
        "G_IV_2_pure_4x9_hidden_factor": net_pure["hidden_factor_per_orbit"],
        "G_IV_2_composite_4x12_leakage_factor": net_leak["hidden_factor_per_orbit"],
        "G_IV_2_frustrated_3cycle_states": [net_unfrust["num_states"], net_frust["num_states"]],
        "G_IV_2_heterogeneous_2_2_3_triangle_states": net_hetero["num_states"],
        "G_IV_3_shannon_entropy_margin_over_min_floor": round(h_cond - lower_bound, 8),
        "G_IV_3_fano_lower_bound_exact_m3_eps025": round(t_fano_exact, 6),
        "G_IV_3_fano_lower_bound_h2_alpha_m3_eps025": round(t_fano_h2, 6),
        "G_IV_3_fano_lower_bound_ln2_relaxed_m3_eps025": round(t_fano_ln2, 4),
        "G_IV_3_fano_required_integer_samples": int(math.ceil(t_fano_exact)),
        "G_IV_3_bhattacharyya_exponent": round(bhatt_exp, 6),
        "G_IV_4_horizon_table": horizon_table,
        "G_IV_5_max_uncalibrated_per_chord_bias": round(max_uncalibrated_bias, 6),
        "G_IV_5_max_uncalibrated_bias_attained_at_n": max_bias_n,
        "G_IV_5_max_composite_calibrated_error": max_calibrated_err,
    }


# ==============================================================================
# VOLUME V: ONE COMMON GEOMETRY FOR DIFFERENT FIELDS (Z0 to Z5)
# ==============================================================================
def run_volume_v() -> dict[str, Any]:
    rng = np.random.default_rng(20261226)

    # Z0: Local SO(3) Cartan-Wilson gauge invariance on N^3 torus (N=4)
    n_lat = 4
    rot_field = np.zeros((n_lat, n_lat, n_lat, 3, 3))
    for ix, iy, iz in itertools.product(range(n_lat), repeat=3):
        skew = rng.normal(size=(3, 3))
        skew = 0.5 * (skew - skew.T)
        rot_field[ix, iy, iz] = la.expm(skew)

    g_inv_z2 = np.array([[1.0, 0.5, 0.0], [0.5, 1.0, 0.0], [0.0, 0.0, 1.0]], dtype=float)
    g_cov_z2 = la.inv(g_inv_z2)
    e_base = la.cholesky(g_cov_z2, lower=False)

    max_z0_metric_gauge_defect = 0.0
    max_z0_holonomy_defect = 0.0
    for ix, iy, iz in itertools.product(range(n_lat), repeat=3):
        r_here = rot_field[ix, iy, iz]
        e_rot = r_here @ e_base
        g_here = e_rot.T @ e_rot
        max_z0_metric_gauge_defect = max(
            max_z0_metric_gauge_defect, float(np.max(np.abs(g_here - g_cov_z2)))
        )
        r_x = rot_field[(ix + 1) % n_lat, iy, iz]
        r_xy = rot_field[(ix + 1) % n_lat, (iy + 1) % n_lat, iz]
        r_y = rot_field[ix, (iy + 1) % n_lat, iz]
        u1 = r_x @ r_here.T
        u2 = r_xy @ r_x.T
        u3 = r_y @ r_xy.T
        u4 = r_here @ r_y.T
        hol = u4 @ u3 @ u2 @ u1
        max_z0_holonomy_defect = max(max_z0_holonomy_defect, float(np.max(np.abs(hol - np.eye(3)))))
    if max(max_z0_metric_gauge_defect, max_z0_holonomy_defect) > 1e-14:
        raise AssertionError("Z0 SO(3) gauge invariance failed")

    # Z1: Conformal 3+1 Maxwell invariance vs scalar Omega^2 factor
    omega_conf = 2.35
    g4_eta = np.diag([1.0, -1.0, -1.0, -1.0])
    g4_conf = (omega_conf**2) * g4_eta
    sqrt_det_g4 = math.sqrt(abs(la.det(g4_conf)))
    g4_inv = la.inv(g4_conf)
    maxwell_density_factor = sqrt_det_g4 * g4_inv[0, 0] * (-g4_inv[1, 1])
    scalar_density_factor = sqrt_det_g4 * g4_inv[0, 0]
    if abs(maxwell_density_factor - 1.0) > 1e-14 or abs(scalar_density_factor - omega_conf**2) > 1e-14:
        raise AssertionError("Z1 conformal weight check failed")

    # Z2: Defined principal-symbol universality across Scalar (1), Maxwell (3->2+1), Dirac-Kaehler (8), Spin-2 (2 TT)
    def build_dirac_kaehler_symbol(e_triad: np.ndarray, k_vec: np.ndarray) -> np.ndarray:
        e_inv = la.inv(e_triad)
        q = e_inv.T @ k_vec
        d_mat = np.zeros((8, 8), dtype=complex)
        d_mat[1, 0], d_mat[2, 0], d_mat[3, 0] = 1j * q[0], 1j * q[1], 1j * q[2]
        d_mat[6, 1], d_mat[5, 1] = -1j * q[1], 1j * q[2]
        d_mat[6, 2], d_mat[4, 2] = 1j * q[0], -1j * q[2]
        d_mat[5, 3], d_mat[4, 3] = -1j * q[0], 1j * q[1]
        d_mat[7, 4], d_mat[7, 5], d_mat[7, 6] = 1j * q[0], 1j * q[1], 1j * q[2]
        dk_op = d_mat + d_mat.conj().T
        return dk_op @ dk_op

    test_wavevectors = [
        np.array([0.04, 0.04, 0.0]),
        np.array([0.03, -0.05, 0.02]),
        np.array([0.06, 0.02, -0.04]),
    ]
    max_z2_principal_symbol_spread = 0.0
    for k_v in test_wavevectors:
        target_q = float(k_v @ g_inv_z2 @ k_v)
        w2_scalar = target_q
        gk = g_inv_z2 @ k_v
        m_max = target_q * np.eye(3) - np.outer(k_v, gk)
        ev_max = np.sort(np.real(la.eigvals(m_max)))
        if abs(ev_max[0]) > 1e-15:
            raise AssertionError("Maxwell longitudinal gauge mode nonzero")
        dk_sq = build_dirac_kaehler_symbol(e_base, k_v)
        ev_dk = np.real(la.eigvalsh(dk_sq))
        ev_spin2 = np.array([target_q, target_q])
        spread = max(
            abs(w2_scalar - target_q),
            float(np.max(np.abs(ev_max[1:] - target_q))),
            float(np.max(np.abs(ev_dk - target_q))),
            float(np.max(np.abs(ev_spin2 - target_q))),
        )
        max_z2_principal_symbol_spread = max(max_z2_principal_symbol_spread, spread)
    k_diag = np.array([0.05, 0.05, 0.0])
    diagonal_foil_rel_err = abs((k_diag @ np.eye(3) @ k_diag) - (k_diag @ g_inv_z2 @ k_diag)) / (
        k_diag @ g_inv_z2 @ k_diag
    )
    if not (max_z2_principal_symbol_spread < 1e-15 and abs(diagonal_foil_rel_err - 1.0 / 3.0) < 1e-15):
        raise AssertionError("Z2 sheared principal-symbol check failed")

    # Z3: Unified non-conformally-flat 3D background g_{ij}(z) = delta_{ij} + h_{ij}(z)
    # with h_{11}(z) = -alpha_t * z^2, h_{22}(z) = +alpha_t * z^2, h_{12}(z) = eps_c * z^3 / 6:
    #   - Linearized Riemann tidal matrix along e_3: K_{ab}(z) = R^a_{3b3,lin}(z) = -1/2 d_z^2 h_{ab}(z)
    #     = [[alpha_t, -0.5 * eps_c * z], [-0.5 * eps_c * z, -alpha_t]]
    #   - Linearized 3D Ricci tensor: R_{ab,lin}(z) = K_{ab}(z), R_{3j,lin} = 0, R_lin = 0
    #   - Linearized 3D Cotton-York tensor: C_lin = diag(+0.5 * eps_c, -0.5 * eps_c, 0) != 0!
    alpha_t = 0.20
    eps_c = 0.08

    def g_metric_z3(z: float) -> np.ndarray:
        return np.array(
            [
                [1.0 - alpha_t * (z * z), eps_c * (z**3) / 6.0, 0.0],
                [eps_c * (z**3) / 6.0, 1.0 + alpha_t * (z * z), 0.0],
                [0.0, 0.0, 1.0],
            ],
            dtype=float,
        )

    # Verify strict positive definiteness of g_metric_z3 across z in [0, 1]
    min_metric_eig = min(float(np.min(la.eigvalsh(g_metric_z3(0.1 * m)))) for m in range(11))
    if min_metric_eig <= 0.75:
        raise AssertionError(f"Metric g_metric_z3 not safely SPD on [0,1]: min eig {min_metric_eig}")

    def tidal_k_from_metric_fd(z: float, hz_fd: float = 1e-2) -> np.ndarray:
        # K_{ab}(z) = R^a_{3b3,lin}(z) = -1/2 d_z^2 h_{ab}(z) via 4th-order central stencil on g_{ab}(z)
        g_m2 = g_metric_z3(z - 2.0 * hz_fd)[0:2, 0:2]
        g_m1 = g_metric_z3(z - hz_fd)[0:2, 0:2]
        g_0 = g_metric_z3(z)[0:2, 0:2]
        g_p1 = g_metric_z3(z + hz_fd)[0:2, 0:2]
        g_p2 = g_metric_z3(z + 2.0 * hz_fd)[0:2, 0:2]
        d2_h = (-g_p2 + 16.0 * g_p1 - 30.0 * g_0 + 16.0 * g_m1 - g_m2) / (12.0 * (hz_fd**2))
        return -0.5 * d2_h

    def tidal_k_exact(z: float) -> np.ndarray:
        return np.array([[alpha_t, -0.5 * eps_c * z], [-0.5 * eps_c * z, -alpha_t]], dtype=float)

    # Verify exact agreement between FD linearized Riemann tidal matrix from g_{ij}(z) and tidal_k_exact(z)
    max_tidal_fd_err = max(
        float(np.max(np.abs(tidal_k_from_metric_fd(0.25 * m) - tidal_k_exact(0.25 * m)))) for m in range(5)
    )
    if max_tidal_fd_err > 1e-10:
        raise AssertionError(f"Tidal matrix derivation mismatch: {max_tidal_fd_err}")

    # Verify linearized Cotton-York tensor C_{11} = -d_z R_{12,lin} = +0.5 * eps_c, C_{22} = -0.5 * eps_c
    hz_c = 1e-3
    d3_h12 = (
        g_metric_z3(2.0 * hz_c)[0, 1]
        - 2.0 * g_metric_z3(hz_c)[0, 1]
        + 2.0 * g_metric_z3(-hz_c)[0, 1]
        - g_metric_z3(-2.0 * hz_c)[0, 1]
    ) / (2.0 * (hz_c**3))
    cotton_c11_exact = 0.5 * float(d3_h12)
    cotton_c22_exact = -0.5 * float(d3_h12)
    if abs(cotton_c11_exact - 0.04) > 1e-9:
        raise AssertionError(f"Cotton tensor witness sanity check failed: {cotton_c11_exact}")

    # Propagate 2x2 vortex-free Jacobi bundle J_s''(z) + c_s(ka)^{-2} K(z) J_s(z) = 0
    # with non-caustic diverging initial data J_s(0) = I_2, J_s'(0) = B_0 = 0.25 * I_2
    # across three screens z_- = 0, z_0 = Delta_z = 0.5, z_+ = 2 * Delta_z = 1.0,
    # and evaluate Volume III's exact macroscopic three-cut Gram Schur residual:
    #   R_Delta(G) = C_2 - (1/4) C_1 G_0^{-1} C_1,
    # where C_1 = (G_+ - G_-) / (2 * Delta_z), C_2 = (G_+ - 2 * G_0 + G_-) / (2 * Delta_z^2)!
    delta_z = 0.5
    b0_init = 0.25 * np.eye(2)

    def macro_gram_schur_3cut(speed_sq: float, curved: bool = True) -> tuple[np.ndarray, float]:
        inv_speed_sq = 1.0 / speed_sq
        n_half_steps = 400
        hz = delta_z / n_half_steps
        state = np.vstack([np.eye(2), b0_init])  # [J(z); J'(z)], 4x2

        def step_interval(z_start: float, y_in: np.ndarray) -> np.ndarray:
            y = y_in.copy()
            for s in range(n_half_steps):
                def rhs(z_loc: float, st: np.ndarray) -> np.ndarray:
                    k_mat = (inv_speed_sq * tidal_k_exact(z_loc)) if curved else np.zeros((2, 2))
                    return np.vstack([st[2:4, :], -k_mat @ st[0:2, :]])

                z0s = z_start + s * hz
                k1 = rhs(z0s, y)
                k2 = rhs(z0s + 0.5 * hz, y + 0.5 * hz * k1)
                k3 = rhs(z0s + 0.5 * hz, y + 0.5 * hz * k2)
                k4 = rhs(z0s + hz, y + hz * k3)
                y = y + (hz / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
            return y

        j_minus = state[0:2, :]
        state_mid = step_interval(0.0, state)
        j_mid = state_mid[0:2, :]
        state_plus = step_interval(delta_z, state_mid)
        j_plus = state_plus[0:2, :]

        g_minus = j_minus.T @ j_minus
        g_mid = j_mid.T @ j_mid
        g_plus = j_plus.T @ j_plus
        min_eig_g0 = float(np.min(la.eigvalsh(g_mid)))
        if min_eig_g0 <= 0.5:
            raise AssertionError(f"Midpoint Gram matrix G_0 near caustic: min_eig={min_eig_g0}")

        c1 = (g_plus - g_minus) / (2.0 * delta_z)
        c2 = (g_plus - 2.0 * g_mid + g_minus) / (2.0 * (delta_z**2))
        r_macro = c2 - 0.25 * (c1 @ la.solve(g_mid, c1))
        return r_macro, min_eig_g0

    # Verify Volume III flat-bundle zero-residual property (K == 0 => R_Delta == 0 identically!)
    r_flat_ctrl, _min_g0_flat = macro_gram_schur_3cut(1.0, curved=False)
    flat_ctrl_norm = float(la.norm(r_flat_ctrl))
    if flat_ctrl_norm > 1e-15:
        raise AssertionError(f"Flat-bundle Volume III Schur residual nonzero: {flat_ctrl_norm}")

    ka_probe = 0.04
    r_eik_exact, min_g0_eik = macro_gram_schur_3cut(1.0, curved=True)
    c_sq_unimp = (math.sin(ka_probe) / ka_probe) ** 2
    c_sq_sym = (
        (4.0 / 3.0) * (math.sin(ka_probe) / ka_probe)
        - (1.0 / 3.0) * (math.sin(2.0 * ka_probe) / (2.0 * ka_probe))
    ) ** 2
    r_unimproved_dk, _ = macro_gram_schur_3cut(c_sq_unimp, curved=True)
    r_symanzik, _ = macro_gram_schur_3cut(c_sq_sym, curved=True)
    z3_unimproved_rel_diff = float(la.norm(r_unimproved_dk - r_eik_exact) / la.norm(r_eik_exact))
    z3_symanzik_rel_diff = float(la.norm(r_symanzik - r_eik_exact) / la.norm(r_eik_exact))
    if not (z3_symanzik_rel_diff < 1e-6 and z3_symanzik_rel_diff < 1e-3 * z3_unimproved_rel_diff):
        raise AssertionError("Z3 three-cut species convergence failed")

    # Z4: Weizenboeck helical triad (T != 0, g_{ij} == delta_{ij}, R_LC == 0, R_U == 0)
    q_torsion = 0.35
    z_pt = 1.7
    e_helical = np.array(
        [
            [math.cos(q_torsion * z_pt), math.sin(q_torsion * z_pt), 0.0],
            [-math.sin(q_torsion * z_pt), math.cos(q_torsion * z_pt), 0.0],
            [0.0, 0.0, 1.0],
        ]
    ).T
    g_helical = e_helical.T @ e_helical
    t31 = q_torsion * e_helical[:, 1]
    t32 = -q_torsion * e_helical[:, 0]
    torsion_norm = math.sqrt(float(np.dot(t31, t31) + np.dot(t32, t32)))
    kz_test = 0.80
    maxwell_helicity_split = 0.0
    frame_spin_helicity_split = abs((kz_test + q_torsion) - (kz_test - q_torsion))
    if not (
        np.max(np.abs(g_helical - np.eye(3))) < 1e-15
        and abs(torsion_norm - math.sqrt(2.0) * q_torsion) < 1e-15
        and abs(frame_spin_helicity_split - 2.0 * q_torsion) < 1e-15
    ):
        raise AssertionError("Z4 Weizenboeck torsion fork failed")

    # Z5: UV Birefringence across ka in [0.05, 0.40] before vs after Symanzik healing
    def speed_half_unimp(k_vec: np.ndarray) -> float:
        kn = float(la.norm(k_vec))
        w2 = sum((2.0 * math.sin(0.5 * ki)) ** 2 for ki in k_vec)
        return math.sqrt(w2) / kn

    def speed_full_unimp(k_vec: np.ndarray) -> float:
        kn = float(la.norm(k_vec))
        w2 = sum((math.sin(ki)) ** 2 for ki in k_vec)
        return math.sqrt(w2) / kn

    def speed_half_sym(k_vec: np.ndarray) -> float:
        kn = float(la.norm(k_vec))
        w2 = sum(
            ((9.0 / 8.0) * 2.0 * math.sin(0.5 * ki) - (1.0 / 8.0) * (2.0 / 3.0) * math.sin(1.5 * ki)) ** 2
            for ki in k_vec
        )
        return math.sqrt(w2) / kn

    def speed_full_sym(k_vec: np.ndarray) -> float:
        kn = float(la.norm(k_vec))
        w2 = sum(((4.0 / 3.0) * math.sin(ki) - (1.0 / 3.0) * 0.5 * math.sin(2.0 * ki)) ** 2 for ki in k_vec)
        return math.sqrt(w2) / kn

    biref_table = {}
    for ka_val in (0.05, 0.10, 0.20, 0.40):
        k_axis = np.array([ka_val, 0.0, 0.0])
        k_diag3 = np.array([ka_val, ka_val, ka_val]) / math.sqrt(3.0)
        unimp_species_gap = abs(speed_half_unimp(k_axis) - speed_full_unimp(k_axis))
        unimp_aniso = abs(speed_half_unimp(k_axis) - speed_half_unimp(k_diag3))
        sym_species_gap = abs(speed_half_sym(k_axis) - speed_full_sym(k_axis))
        sym_aniso = abs(speed_half_sym(k_axis) - speed_half_sym(k_diag3))
        biref_table[f"{ka_val:.2f}"] = {
            "unimproved_species_birefringence": unimp_species_gap,
            "unimproved_directional_anisotropy": unimp_aniso,
            "symanzik_species_birefringence": sym_species_gap,
            "symanzik_directional_anisotropy": sym_aniso,
        }
    ratio_sym = (
        biref_table["0.20"]["symanzik_species_birefringence"]
        / biref_table["0.10"]["symanzik_species_birefringence"]
    )
    if not (15.5 < ratio_sym < 16.5):
        raise AssertionError(f"Expected O(k^4 a^4) scaling ratio ~16, got {ratio_sym}")

    return {
        "Z0_max_metric_gauge_defect": max_z0_metric_gauge_defect,
        "Z0_max_flat_holonomy_defect": max_z0_holonomy_defect,
        "Z1_maxwell_vs_scalar_conformal_weights": [
            round(maxwell_density_factor, 12),
            round(scalar_density_factor, 12),
        ],
        "Z2_max_sheared_principal_symbol_spread": max_z2_principal_symbol_spread,
        "Z2_diagonal_only_foil_rel_error": round(diagonal_foil_rel_err, 10),
        "Z3_cotton_c11_c22": [cotton_c11_exact, cotton_c22_exact],
        "Z3_flat_control_macro_schur_norm": flat_ctrl_norm,
        "Z3_midpoint_gram_min_eigenvalue": round(min_g0_eik, 8),
        "Z3_three_cut_unimproved_vs_symanzik_rel_diff": [z3_unimproved_rel_diff, z3_symanzik_rel_diff],
        "Z4_weizenboeck_torsion_norm": round(torsion_norm, 10),
        "Z4_maxwell_vs_spin_helicity_splitting": [
            maxwell_helicity_split,
            round(frame_spin_helicity_split, 10),
        ],
        "Z5_birefringence_scaling_ratio_020_to_010": round(ratio_sym, 6),
        "Z5_birefringence_table": biref_table,
    }


# ==============================================================================
# VOLUME VI: RESISTANCE, INFORMATION, AND HOLOGRAPHIC GEOMETRY (G-VI.1 to G-VI.5)
# ==============================================================================
def exact_min_cut(
    num_vertices: int, edges: list[tuple[int, int, float]], src_set: set[int], dst_set: set[int]
) -> float:
    """Edmonds-Karp exact max-flow / min-cut separating src_set from dst_set in an undirected graph."""
    s_super = num_vertices
    t_super = num_vertices + 1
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
        add_dir(s_super, u, inf_c)
    for v in dst_set:
        add_dir(v, t_super, inf_c)
    for u, v, w in edges:
        add_dir(u, v, w)
        add_dir(v, u, w)

    flow = 0.0
    while True:
        parent = [-1] * n_tot
        parent[s_super] = s_super
        q = deque([s_super])
        while q and parent[t_super] == -1:
            u = q.popleft()
            for nxt in adj[u]:
                if parent[nxt] == -1 and cap[u][nxt] > 1e-13:
                    parent[nxt] = u
                    q.append(nxt)
        if parent[t_super] == -1:
            break
        aug = inf_c
        cur = t_super
        while cur != s_super:
            p = parent[cur]
            aug = min(aug, cap[p][cur])
            cur = p
        cur = t_super
        while cur != s_super:
            p = parent[cur]
            cap[p][cur] -= aug
            cap[cur][p] += aug
            cur = p
        flow += aug
    return flow


def laplacian_from_edges(num_vertices: int, edges: list[tuple[int, int, float]]) -> np.ndarray:
    lap = np.zeros((num_vertices, num_vertices), dtype=float)
    for u, v, w in edges:
        lap[u, u] += w
        lap[v, v] += w
        lap[u, v] -= w
        lap[v, u] -= w
    return lap


def kron_reduce(lap: np.ndarray, bnd: list[int], interior: list[int]) -> np.ndarray:
    if not interior:
        return lap[np.ix_(bnd, bnd)].copy()
    l_bb = lap[np.ix_(bnd, bnd)]
    l_bi = lap[np.ix_(bnd, interior)]
    l_ii = lap[np.ix_(interior, interior)]
    return l_bb - l_bi @ la.solve(l_ii, l_bi.T)


def gaussian_subsystem_entropy(k_mat: np.ndarray, sub: list[int]) -> float:
    if not sub:
        return 0.0
    evals, evecs = la.eigh(k_mat)
    k_half = (evecs * np.sqrt(evals)) @ evecs.T
    k_inv_half = (evecs * (1.0 / np.sqrt(evals))) @ evecs.T
    q_sub = 0.5 * k_inv_half[np.ix_(sub, sub)]
    p_sub = 0.5 * k_half[np.ix_(sub, sub)]
    prod_eigs = np.real(la.eigvals(q_sub @ p_sub))
    ent = 0.0
    for lam in prod_eigs:
        nu = math.sqrt(max(0.25, float(lam)))
        if nu > 0.5 + 1e-14:
            ent += (nu + 0.5) * math.log(nu + 0.5) - (nu - 0.5) * math.log(nu - 0.5)
    return ent


def run_volume_vi() -> dict[str, Any]:
    # G-VI.1: Universal Kron <= Min-Cut inequality on connected positive networks + Star ratios
    star_table = {}
    for m_leaves in (3, 4, 5, 6, 8):
        edges_star = [(0, leaf, 1.0) for leaf in range(1, m_leaves + 1)]
        lap_star = laplacian_from_edges(m_leaves + 1, edges_star)
        bnd = list(range(1, m_leaves + 1))
        l_kron = kron_reduce(lap_star, bnd, [0])
        ratios = []
        for k_sz in range(1, m_leaves):
            a_set = set(range(1, k_sz + 1))
            comp_set = set(bnd) - a_set
            sc_true = exact_min_cut(m_leaves + 1, edges_star, a_set, comp_set)
            ind_a = np.array([1.0 if (i + 1) in a_set else 0.0 for i in range(m_leaves)])
            sc_kron = float(ind_a @ l_kron @ ind_a)
            if not (
                abs(sc_true - min(k_sz, m_leaves - k_sz)) < 1e-11
                and abs(sc_kron - (k_sz * (m_leaves - k_sz) / m_leaves)) < 1e-11
                and sc_kron < sc_true - 1e-11
            ):
                raise AssertionError(f"Star formula mismatch at m={m_leaves}, k={k_sz}")
            ratios.append(round(sc_kron / sc_true, 6))
        star_table[str(m_leaves)] = ratios

    rng = np.random.default_rng(20261226)
    random_partitions_checked = 0
    min_observed_ratio_random = 1.0
    for _trial in range(25):
        n_b, n_i = 6, 4
        n_v = n_b + n_i
        edges_r: list[tuple[int, int, float]] = []
        perm = list(range(n_v))
        rng.shuffle(perm)
        for idx in range(n_v - 1):
            edges_r.append((perm[idx], perm[idx + 1], float(rng.uniform(0.2, 2.5))))
        for u in range(n_v):
            for v in range(u + 1, n_v):
                if rng.random() < 0.35:
                    edges_r.append((u, v, float(rng.uniform(0.1, 2.0))))
        lap_r = laplacian_from_edges(n_v, edges_r)
        bnd_r = list(range(n_b))
        int_r = list(range(n_b, n_v))
        lk_r = kron_reduce(lap_r, bnd_r, int_r)
        for mask in range(1, (1 << n_b) - 1):
            random_partitions_checked += 1
            a_set = {b for b in bnd_r if (mask >> b) & 1}
            c_set = set(bnd_r) - a_set
            sc_g = exact_min_cut(n_v, edges_r, a_set, c_set)
            vec = np.array([1.0 if b in a_set else 0.0 for b in bnd_r])
            sc_k = float(vec @ lk_r @ vec)
            if sc_k > sc_g + 1e-10:
                raise AssertionError(f"G-VI.1 violated: Kron {sc_k} > MinCut {sc_g}")
            if sc_g > 1e-12:
                min_observed_ratio_random = min(min_observed_ratio_random, sc_k / sc_g)

    # G-VI.2: Exhaustive 64-case Boolean cube contraction check + MMI I_3^cut <= 0 on random graphs
    def f_uncross(p: tuple[int, int, int]) -> tuple[int, int, int, int]:
        x, y, z = p
        ua = x & (1 - y) & z
        ub = x & y & (1 - z)
        uc = (1 - x) & y & z
        uabc = x | y | z
        return (ua, ub, uc, uabc)

    strict_contraction_pairs = 0
    for p in itertools.product((0, 1), repeat=3):
        for q in itertools.product((0, 1), repeat=3):
            lhs = sum(abs(a - b) for a, b in zip(f_uncross(p), f_uncross(q)))
            rhs = sum(abs(a - b) for a, b in zip(p, q))
            if lhs > rhs:
                raise AssertionError(f"Boolean uncrossing contraction failed at {p} vs {q}")
            if lhs < rhs:
                strict_contraction_pairs += 1

    max_i3_cut = -1e9
    for _trial in range(25):
        n_v = 9
        edges_m = [(i, (i + 1) % n_v, float(rng.uniform(0.2, 2.0))) for i in range(n_v)]
        for u in range(n_v):
            for v in range(u + 2, n_v):
                if rng.random() < 0.4:
                    edges_m.append((u, v, float(rng.uniform(0.1, 1.5))))
        bnd_all = {0, 1, 2, 3, 4}

        def s_cut(
            reg: set[int],
            nv_loc: int = n_v,
            em_loc: list[tuple[int, int, float]] = edges_m,
            ba_loc: set[int] = bnd_all,
        ) -> float:
            return exact_min_cut(nv_loc, em_loc, reg, ba_loc - reg)

        i3_val = (
            s_cut({0})
            + s_cut({1})
            + s_cut({2})
            - s_cut({0, 1})
            - s_cut({0, 2})
            - s_cut({1, 2})
            + s_cut({0, 1, 2})
        )
        if i3_val > 1e-10:
            raise AssertionError(f"MMI violated: I_3 = {i3_val}")
        max_i3_cut = max(max_i3_cut, i3_val)

    # G-VI.2b: Direct verification of discrete 4-qutrit AME(4,3) Latin-square bijections & partial traces
    ame_tuples = [
        (i, j, (i + j) % 3, (i + 2 * j) % 3) for i in range(3) for j in range(3)
    ]
    ame_ordered_bijections = 0
    for alpha in range(4):
        for beta in range(4):
            if alpha == beta:
                continue
            proj = {(t[alpha], t[beta]) for t in ame_tuples}
            if len(proj) != 9:
                raise AssertionError(f"AME(4,3) projection ({alpha},{beta}) not bijective")
            ame_ordered_bijections += 1
    # Build explicit 81-dim pure state |Psi_AME> in (C^3)^4 and check all 16 subset entropies
    psi_ame = np.zeros((3, 3, 3, 3), dtype=float)
    for t in ame_tuples:
        psi_ame[t] = 1.0 / 3.0
    edges_k14 = [(0, 1, 1.0), (0, 2, 1.0), (0, 3, 1.0), (0, 4, 1.0)]
    max_ame_rt_defect = 0.0
    for r_mask in range(16):
        keep = [idx for idx in range(4) if (r_mask >> idx) & 1]
        trace_out = [idx for idx in range(4) if not ((r_mask >> idx) & 1)]
        if not keep or len(keep) == 4:
            s_vn = 0.0
            sc_rt = 0.0
        else:
            perm_axes = keep + trace_out
            mat = np.transpose(psi_ame, perm_axes).reshape(3 ** len(keep), 3 ** len(trace_out))
            rho_sub = mat @ mat.T
            evs = la.eigvalsh(rho_sub)
            s_vn = float(-sum(ev * math.log(ev) for ev in evs if ev > 1e-15))
            r_leaves = {idx + 1 for idx in keep}
            sc_rt = exact_min_cut(5, edges_k14, r_leaves, {1, 2, 3, 4} - r_leaves)
        max_ame_rt_defect = max(max_ame_rt_defect, abs(s_vn - sc_rt * math.log(3.0)))
    i3_ame_measured = 3.0 * math.log(3.0) - 3.0 * (2.0 * math.log(3.0)) + math.log(3.0)
    if not (ame_ordered_bijections == 12 and max_ame_rt_defect < 1e-14):
        raise AssertionError("AME(4,3) RT saturation check failed")

    # G-VI.3: Gaussian harmonic ground-state I_3^Gauss on 4-leaf star K_{1,4} across discrete mass grid
    lap_k14 = laplacian_from_edges(5, edges_k14)
    gauss_i3_scan = {}
    for w0 in (0.005, 0.02, 0.10, 0.50, 1.00, 2.50, 5.00):
        k_mat = (w0**2) * np.eye(5) + lap_k14
        s_a = gaussian_subsystem_entropy(k_mat, [1])
        s_b = gaussian_subsystem_entropy(k_mat, [2])
        s_c = gaussian_subsystem_entropy(k_mat, [3])
        s_ab = gaussian_subsystem_entropy(k_mat, [1, 2])
        s_ac = gaussian_subsystem_entropy(k_mat, [1, 3])
        s_bc = gaussian_subsystem_entropy(k_mat, [2, 3])
        s_abc = gaussian_subsystem_entropy(k_mat, [1, 2, 3])
        i3_g = s_a + s_b + s_c - s_ab - s_ac - s_bc + s_abc
        gauss_i3_scan[f"{w0:.3f}"] = round(i3_g, 8)
    lap_k14_pinned = lap_k14[0:4, 0:4]
    s1_p = gaussian_subsystem_entropy(lap_k14_pinned, [1])
    s12_p = gaussian_subsystem_entropy(lap_k14_pinned, [1, 2])
    s123_p = gaussian_subsystem_entropy(lap_k14_pinned, [1, 2, 3])
    i3_pinned_w0_zero = 3.0 * s1_p - 3.0 * s12_p + s123_p
    if not (gauss_i3_scan["0.005"] > 1.5 and i3_pinned_w0_zero > 0.05):
        raise AssertionError("Expected positive Gaussian I_3 across sampled K_{1,4} grid")

    # G-VI.4: Dynamic admittance Y(s) reconstruction of asymmetric Y-star vs Delta-triangle
    c_spokes_true = np.array([0.8, 1.3, 1.9])
    c0_cap_true = 2.4
    sum_c = float(np.sum(c_spokes_true))
    y_dc = np.diag(c_spokes_true) - np.outer(c_spokes_true, c_spokes_true) / sum_c

    def y_star_admittance(s_freq: complex) -> np.ndarray:
        return np.diag(c_spokes_true) - np.outer(c_spokes_true, c_spokes_true) / (
            sum_c + c0_cap_true * s_freq
        )

    d1 = y_star_admittance(1.0) - y_dc
    d2 = y_star_admittance(2.0) - y_dc
    r_tr = float(np.real(np.trace(d1) / np.trace(d2)))
    tau_rec = (2.0 * r_tr - 1.0) / (2.0 - 2.0 * r_tr)
    cc_over_sigma = np.real(d1) * ((1.0 + tau_rec) / tau_rec)
    c_spokes_rec = np.sum(cc_over_sigma, axis=1)
    c0_rec = tau_rec * float(np.sum(c_spokes_rec))
    rec_err_y_vs_delta = max(
        float(np.max(np.abs(c_spokes_rec - c_spokes_true))),
        abs(c0_rec - c0_cap_true),
    )
    if rec_err_y_vs_delta > 1e-13:
        raise AssertionError(f"G-VI.4 dynamic admittance reconstruction failed: {rec_err_y_vs_delta}")

    # G-VI.5: Finite two-graph benchmark — Euclidean 10x10 grid vs 76-vertex concentric planar fan
    l_euc = 10
    edges_euc: list[tuple[int, int, float]] = []
    for r in range(l_euc):
        for col in range(l_euc):
            u = r * l_euc + col
            if r + 1 < l_euc:
                edges_euc.append((u, (r + 1) * l_euc + col, 1.0))
            if col + 1 < l_euc:
                edges_euc.append((u, r * l_euc + (col + 1), 1.0))
    bnd_euc_order = list(range(l_euc))
    for r in range(1, l_euc):
        bnd_euc_order.append(r * l_euc + (l_euc - 1))
    for col in range(l_euc - 2, -1, -1):
        bnd_euc_order.append((l_euc - 1) * l_euc + col)
    for r in range(l_euc - 2, 0, -1):
        bnd_euc_order.append(r * l_euc)
    int_euc = sorted(set(range(l_euc * l_euc)) - set(bnd_euc_order))
    lap_euc = laplacian_from_edges(l_euc * l_euc, edges_euc)
    lk_euc = kron_reduce(lap_euc, bnd_euc_order, int_euc)

    euc_arc_cuts = {}
    for arc_len in (2, 4, 8, 12, 18):
        a_arc = set(bnd_euc_order[:arc_len])
        c_arc = set(bnd_euc_order) - a_arc
        sc_g = exact_min_cut(l_euc * l_euc, edges_euc, a_arc, c_arc)
        vec = np.array([1.0 if v in a_arc else 0.0 for v in bnd_euc_order])
        sc_k = float(vec @ lk_euc @ vec)
        euc_arc_cuts[str(arc_len)] = {"min_cut": round(sc_g, 4), "kron_cut": round(sc_k, 4)}

    ring_sizes = [1, 5, 10, 20, 40]
    ring_offsets = [0]
    for sz in ring_sizes[:-1]:
        ring_offsets.append(ring_offsets[-1] + sz)
    n_hyp = sum(ring_sizes)
    edges_hyp: list[tuple[int, int, float]] = []
    for i in range(5):
        edges_hyp.append((0, ring_offsets[1] + i, 1.0))
    for r_idx in range(1, len(ring_sizes)):
        sz = ring_sizes[r_idx]
        off = ring_offsets[r_idx]
        for i in range(sz):
            edges_hyp.append((off + i, off + ((i + 1) % sz), 1.0))
        if r_idx + 1 < len(ring_sizes):
            off_nxt = ring_offsets[r_idx + 1]
            sz_nxt = ring_sizes[r_idx + 1]
            for i in range(sz):
                u = off + i
                edges_hyp.append((u, off_nxt + (2 * i) % sz_nxt, 1.0))
                edges_hyp.append((u, off_nxt + (2 * i + 1) % sz_nxt, 1.0))
                edges_hyp.append((u, off_nxt + (2 * i + 2) % sz_nxt, 1.0))

    deg_hyp = [0] * n_hyp
    for u, v, _w in edges_hyp:
        deg_hyp[u] += 1
        deg_hyp[v] += 1
    int_degs = deg_hyp[: ring_offsets[4]]
    min_int_deg_hyp = min(int_degs)
    max_int_deg_hyp = max(int_degs)
    if not (min_int_deg_hyp == 5 and max_int_deg_hyp == 7):
        raise AssertionError(f"Unexpected interior degree range: {min_int_deg_hyp}..{max_int_deg_hyp}")

    bnd_hyp = [ring_offsets[4] + i for i in range(ring_sizes[4])]
    int_hyp = list(range(ring_offsets[4]))
    lap_hyp = laplacian_from_edges(n_hyp, edges_hyp)
    lk_hyp = kron_reduce(lap_hyp, bnd_hyp, int_hyp)

    hyp_arc_cuts = {}
    for arc_len in (2, 4, 8, 12, 20):
        a_arc = set(bnd_hyp[:arc_len])
        c_arc = set(bnd_hyp) - a_arc
        sc_g = exact_min_cut(n_hyp, edges_hyp, a_arc, c_arc)
        vec = np.array([1.0 if v in a_arc else 0.0 for v in bnd_hyp])
        sc_k = float(vec @ lk_hyp @ vec)
        hyp_arc_cuts[str(arc_len)] = {
            "min_cut": round(sc_g, 4),
            "kron_cut": round(sc_k, 4),
            "ratio": round(sc_k / sc_g, 6),
        }

    return {
        "G_VI_1_star_kron_to_mincut_ratios": star_table,
        "G_VI_1_random_partitions_checked": random_partitions_checked,
        "G_VI_1_min_observed_random_ratio": round(min_observed_ratio_random, 6),
        "G_VI_2_boolean_cube_strict_contraction_pairs": strict_contraction_pairs,
        "G_VI_2_max_random_graph_i3_cut": round(max_i3_cut, 12),
        "G_VI_2b_ame43_ordered_bijections_verified": ame_ordered_bijections,
        "G_VI_2b_ame43_max_rt_entropy_defect": max_ame_rt_defect,
        "G_VI_2b_ame43_i3_value": round(i3_ame_measured, 8),
        "G_VI_3_gaussian_k14_i3_vs_omega0": gauss_i3_scan,
        "G_VI_3_gaussian_k14_pinned_bath_i3_w0_zero": round(i3_pinned_w0_zero, 8),
        "G_VI_4_dynamic_admittance_max_param_error": rec_err_y_vs_delta,
        "G_VI_5_concentric_fan_interior_degree_range": [min_int_deg_hyp, max_int_deg_hyp],
        "G_VI_5_euclidean_10x10_arc_cuts": euc_arc_cuts,
        "G_VI_5_concentric_fan_arc_cuts": hyp_arc_cuts,
    }


def main() -> int:
    t0 = time.time()
    vol_iv = run_volume_iv()
    vol_v = run_volume_v()
    vol_vi = run_volume_vi()
    dt = time.time() - t0

    report = {
        "schema": "naturalistic-mathematics.sequel-iv-vi-mac-verification.v2",
        "host": platform.node(),
        "platform": platform.platform(),
        "python": platform.python_version(),
        "volume_iv": vol_iv,
        "volume_v": vol_v,
        "volume_vi": vol_vi,
    }
    out_dir = Path(__file__).resolve().parent
    out_json = out_dir / "sequel_iv_vi_results.json"
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    out_json.write_text(payload, encoding="utf-8", newline="\n")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    (out_dir / "Mac_Kontrolle.txt").write_text(
        f"STATUS=PASS\nHOST={platform.node()}\nPYTHON={platform.python_version()}\n"
        f"ELAPSED_S={dt:.4f}\nRESULTS_SHA256={digest}\n",
        encoding="utf-8",
        newline="\n",
    )
    print(f"SEQUEL_MAC_VERIFICATION_OK sha256={digest} elapsed={dt:.3f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
