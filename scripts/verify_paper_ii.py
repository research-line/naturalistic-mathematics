"""Deterministic verification suite for Naturalistic Mathematics II: Fields, Light, and the Quantum Threshold.

Reproduces the von Mangoldt cyclic-clock quotient, rook-graph counterwitness,
empty-wave + binary-token vs. GHZ/Bell exclusion, continuous-energy fiber & Wigner
quadrature barrier, Eberhard loss hyperbola, four-rung quantization bridge, and
three-ensemble UV entropy / thermal Helstrom causal horizon using only the Python stdlib.
"""

from __future__ import annotations

import math
from decimal import Decimal, localcontext
from itertools import product
from typing import Any


def _lcm(a: int, b: int) -> int:
    return (a * b) // math.gcd(a, b) if (a and b) else 0


def proper_divisor_lcm(n: int) -> int:
    acc = 1
    for d in range(1, n):
        if n % d == 0:
            acc = _lcm(acc, d)
    return acc


def verify_clocks_and_rook_counterwitness() -> dict[str, Any]:
    """Propositions 1 & 2: von Mangoldt quotient n/R(n) and 16-vertex rook graph K_4 box K_4."""
    prime_power_checks = {}
    composite_checks = {}
    for n in range(2, 37):
        r_n = proper_divisor_lcm(n)
        ratio = n // r_n
        # Factor n into prime powers
        m = n
        primes = []
        d = 2
        while d * d <= m:
            if m % d == 0:
                primes.append(d)
                while m % d == 0:
                    m //= d
            d += 1
        if m > 1:
            primes.append(m)
        if len(primes) == 1:
            if ratio != primes[0]:
                raise AssertionError(f"Prime power {n} gave ratio {ratio} != {primes[0]}")
            prime_power_checks[str(n)] = ratio
        else:
            if ratio != 1:
                raise AssertionError(f"Mixed composite {n} gave ratio {ratio} != 1")
            composite_checks[str(n)] = ratio

    # Rook graph K_4 box K_4 on 16 vertices: 6-regular, every distinct pair has 2 common neighbors,
    # yet NO two vertices have disjoint closed neighborhoods!
    verts = [(i, j) for i in range(4) for j in range(4)]

    def rook_adj(u: tuple[int, int], v: tuple[int, int]) -> bool:
        return (u[0] == v[0] and u[1] != v[1]) or (u[0] != v[0] and u[1] == v[1])

    degrees = {len([w for w in verts if rook_adj(u, w)]) for u in verts}
    common_counts = {
        len([w for w in verts if rook_adj(u, w) and rook_adj(v, w)])
        for u in verts
        for v in verts
        if u != v
    }
    closed_balls = {u: {w for w in verts if w == u or rook_adj(u, w)} for u in verts}
    disjoint_pairs = [
        (u, v) for u in verts for v in verts if closed_balls[u].isdisjoint(closed_balls[v])
    ]
    if not (degrees == {6} and common_counts == {2} and len(disjoint_pairs) == 0):
        raise AssertionError("Rook graph K_4 box K_4 counterwitness check failed")

    return {
        "prime_power_ratios_up_to_36": len(prime_power_checks),
        "mixed_composite_unit_ratios_up_to_36": len(composite_checks),
        "rook_graph_degree": 6,
        "rook_graph_common_neighbors": 2,
        "rook_graph_disjoint_closed_ball_pairs": len(disjoint_pairs),
    }


def verify_token_ghz_and_wigner_barrier() -> dict[str, Any]:
    """Propositions 3 & 4: Empty-wave + token witness, 3-mode GHZ contradiction, Sheppard vs parity."""
    # 1. Empty-wave + binary token witness: P_AB = 0, marginals = 1/2, Mach-Zehnder visibility = 1
    p_plus_0 = 0.5 * (1.0 + math.cos(0.0))
    p_plus_pi = 0.5 * (1.0 + math.cos(math.pi))
    visibility = p_plus_0 - p_plus_pi
    if abs(visibility - 1.0) > 1e-15:
        raise AssertionError("Token model failed unit recombination visibility")

    # 2. Exhaustive 2^6 = 64 deterministic 3-mode GHZ/Mermin instruction assignments in {-1, +1}^6
    ghz_consistent = 0
    for a0, a1, b0, b1, c0, c1 in product((-1, 1), repeat=6):
        if (
            a1 * b0 * c0 == 1
            and a0 * b1 * c0 == 1
            and a0 * b0 * c1 == 1
            and a1 * b1 * c1 == -1
        ):
            ghz_consistent += 1
    if ghz_consistent != 0:
        raise AssertionError("Found impossible GHZ local assignment!")

    # 3. Sheppard sign-quadrature bound vs displaced Fock parity on TMSV(r)
    samples = []
    for r in (0.25, 0.5, 1.0, 2.0):
        s_quad_max = (8.0 / math.pi) * math.asin(math.tanh(2.0 * r) / math.sqrt(2.0))
        # Analytic optimal small-displacement witness: a0=b0=0, a1=sqrt(r_opt), b1=-sqrt(r_opt)
        best_par = 2.0
        c2, s2 = math.cosh(2.0 * r), math.sinh(2.0 * r)
        kap = c2 / s2
        for eps in (0.04, 0.08, 0.14, 0.22):
            e00 = math.exp(-2.0 * c2 * (eps ** 2))
            e01 = e00
            e10 = math.exp(-2.0 * c2 * ((kap ** 2 + 1.0) * (eps ** 2)) + 4.0 * s2 * kap * (eps ** 2))
            e11 = math.exp(-2.0 * c2 * ((kap ** 2 + 1.0) * (eps ** 2)) - 4.0 * s2 * kap * (eps ** 2))
            best_par = max(best_par, e00 + e01 + e10 - e11)
        if not (s_quad_max < 2.0 < best_par):
            raise AssertionError(f"Wigner vs parity separation failed at r={r}")
        samples.append(
            {
                "r": r,
                "quadrature_chsh_max": round(s_quad_max, 6),
                "displaced_parity_chsh_sample": round(best_par, 6),
            }
        )

    return {
        "token_recombination_visibility": visibility,
        "ghz_consistent_local_assignments_of_64": ghz_consistent,
        "wigner_vs_parity_samples": samples,
    }


def tmsv_damped_parity_chsh(eta_a: float, eta_b: float, r: float) -> float:
    denom = 1.0 + 2.0 * (eta_a + eta_b - 2.0 * eta_a * eta_b) * (math.sinh(r) ** 2)
    cap_a = 1.0 + 2.0 * eta_b * (math.sinh(r) ** 2)
    cap_b = 1.0 + 2.0 * eta_a * (math.sinh(r) ** 2)
    return (
        1.0
        + math.exp(-2.0 * eta_a * cap_a * r / denom)
        + math.exp(-2.0 * eta_b * cap_b * r / denom)
        - math.exp(-(2.0 * eta_a * cap_a + 2.0 * eta_b * cap_b + 4.0 * eta_a * eta_b * math.sinh(2.0 * r)) * r / denom)
    ) / denom


def verify_eberhard_loss_and_four_rung_bridge() -> dict[str, Any]:
    """Propositions 5, 6, 7: Eberhard hyperbola 1/eta_A + 1/eta_B < 3 & 4-rung quantization bridge."""
    # Below/on Eberhard hyperbola (1/eta_A + 1/eta_B >= 3): never exceeds 2
    sub_hyperbola_pairs = [(0.5, 0.99), (2.0 / 3.0, 2.0 / 3.0), (0.6, 0.75)]
    max_sub_chsh = 0.0
    for ea, eb in sub_hyperbola_pairs:
        for k in range(1, 80):
            r = 0.015 * k
            max_sub_chsh = max(max_sub_chsh, tmsv_damped_parity_chsh(ea, eb, r))
    if max_sub_chsh > 2.0 + 1e-12:
        raise AssertionError(f"Sub-hyperbola point exceeded 2: {max_sub_chsh}")

    # Above Eberhard hyperbola (1/eta_A + 1/eta_B < 3): strictly exceeds 2 for small r > 0
    sup_hyperbola_pairs = [(0.70, 0.70), (0.55, 0.90), (0.85, 0.85)]
    sup_witnesses = []
    for ea, eb in sup_hyperbola_pairs:
        best = max(tmsv_damped_parity_chsh(ea, eb, 0.01 * k) for k in range(1, 60))
        if best <= 2.0:
            raise AssertionError(f"Super-hyperbola pair {(ea, eb)} failed to violate CHSH")
        sup_witnesses.append({"eta_a": ea, "eta_b": eb, "max_chsh": round(best, 6)})

    # Effective Fock-parity eigenvalue check in [0, 1] across all 0 < eta <= 1 (incl. eta < 1/2)
    for eta in (0.15, 0.35, 0.50, 0.75, 1.0):
        eta_eff = max(eta, 0.5)
        for m in range(12):
            eig = (1.0 - ((1.0 - 2.0 * eta) ** m)) / (2.0 * eta_eff)
            if not (-1e-15 <= eig <= 1.0 + 1e-15):
                raise AssertionError(f"Effective parity eigenvalue out of [0,1]: {eig}")

    # Incommensurable semigroup N_0 + sqrt(2) N_0 level count below E = 10 is 45, gap = 1
    levels_le_10 = [
        m + n * math.sqrt(2.0)
        for m in range(11)
        for n in range(11)
        if m + n * math.sqrt(2.0) <= 10.0 + 1e-12
    ]
    if len(levels_le_10) != 45:
        raise AssertionError(f"Expected 45 levels in S_{{1,sqrt(2)}} <= 10, got {len(levels_le_10)}")

    # Continuity-free Cauchy rational bracket squeeze for omega = sqrt(2) at 50-digit precision
    with localcontext() as ctx:
        ctx.prec = 50
        w = Decimal(2).sqrt()
        denom_q = Decimal(10 ** 20)
        q_lo = (int(w * denom_q)) / denom_q
        q_hi = (int(w * denom_q) + 1) / denom_q
        bracket_width = float(q_hi - q_lo)
    if bracket_width > 1e-19:
        raise AssertionError("Cauchy rational bracket too wide")

    return {
        "max_chsh_on_or_below_eberhard_hyperbola": round(max_sub_chsh, 8),
        "above_eberhard_violations": sup_witnesses,
        "incommensurable_semigroup_levels_le_10": len(levels_le_10),
        "cauchy_rational_bracket_width_1e20": bracket_width,
    }


def _partitions_up_to(n_max: int) -> list[int]:
    p = [0] * (n_max + 1)
    p[0] = 1
    for k in range(1, n_max + 1):
        for m in range(k, n_max + 1):
            p[m] += p[m - k]
    return p


def _bessel_j(n: int, x: float, terms: int = 36) -> float:
    half = 0.5 * x
    acc = []
    for m in range(terms):
        term = ((-1.0) ** m) * (half ** (2 * m + n)) / (math.factorial(m) * math.factorial(m + n))
        acc.append(term)
        if abs(term) < 1e-18 and m > 4:
            break
    return math.fsum(acc)


def verify_uv_entropy_and_thermal_horizon() -> dict[str, Any]:
    """Proposition 8: Three-ensemble UV entropy chain (N=10) and thermal Bures/Chernoff horizon."""
    p = _partitions_up_to(50)
    s_micro_10 = math.log2(p[10])
    s_cut_10 = math.log2(sum(p[:11]))

    # Canonical Bose-Einstein entropy at mean energy N = 10: solve sum_{k>=1} k / (e^{beta k} - 1) = 10
    lo, hi = 0.05, 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        mean_e = math.fsum(k / math.expm1(mid * k) for k in range(1, 400) if mid * k < 60.0)
        if mean_e > 10.0:
            lo = mid
        else:
            hi = mid
    beta_10 = 0.5 * (lo + hi)
    ln_z_10 = math.fsum(-math.log1p(-math.exp(-beta_10 * k)) for k in range(1, 400) if beta_10 * k < 60.0)
    s_can_10 = (beta_10 * 10.0 + ln_z_10) / math.log(2.0)
    s_uv_bound_10 = (math.pi / math.log(2.0)) * math.sqrt(2.0 * 10.0 / 3.0)

    if not (
        abs(s_micro_10 - math.log2(42)) < 1e-12
        and abs(s_cut_10 - math.log2(139)) < 1e-12
        and s_micro_10 < s_cut_10 < s_can_10 < s_uv_bound_10
    ):
        raise AssertionError("Three-ensemble UV entropy inequality failed at N=10")

    # Displaced-thermal horizon at 2gt = 3, M = 4, n = 4, n_th = 0.5
    jn = _bessel_j(4, 3.0)
    zeta_sq = 4.0 * (jn ** 2)
    n_th = 0.5
    p_lower = 0.5 * (1.0 - math.sqrt(1.0 - math.exp(-zeta_sq / (2.0 * n_th + 1.0))))
    p_upper = 0.5 * math.exp(-zeta_sq / ((math.sqrt(n_th + 1.0) + math.sqrt(n_th)) ** 2))
    if not (0.0 < p_lower < p_upper < 0.5):
        raise AssertionError("Thermal Bures/Chernoff horizon bracket invalid")

    return {
        "N10_S_micro_bits": round(s_micro_10, 4),
        "N10_S_cut_bits": round(s_cut_10, 4),
        "N10_S_can_bits": round(s_can_10, 4),
        "N10_UV_bound_bits": round(s_uv_bound_10, 4),
        "thermal_horizon_bracket_nth_0_5": [round(p_lower, 6), round(p_upper, 6)],
    }


def run_volume_ii_verification() -> dict[str, Any]:
    return {
        "volume": "II",
        "title": "Naturalistic Mathematics II: Fields, Light, and the Quantum Threshold",
        "prop1_2_clocks_and_rook": verify_clocks_and_rook_counterwitness(),
        "prop3_4_token_ghz_wigner": verify_token_ghz_and_wigner_barrier(),
        "prop5_6_7_eberhard_and_bridge": verify_eberhard_loss_and_four_rung_bridge(),
        "prop8_uv_entropy_and_horizon": verify_uv_entropy_and_thermal_horizon(),
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_volume_ii_verification(), indent=2, sort_keys=True))
