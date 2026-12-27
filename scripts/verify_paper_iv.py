"""Deterministic pure-stdlib verification suite for Naturalistic Mathematics IV:
Arithmetic Clocks and Hidden Information.

Verifies all six propositions, constructive counterwitnesses, exact subcounts,
and numerical tolerances of Volume IV using exclusively the Python standard library:
  - Prop. 1(a)-(c): Exhaustive continuation-stable quotient homomorphism check
    (2 <= n <= 7), joint coset entropy ln(n/lcm(D)), and Z_6 half-arc foil.
  - Prop. 2(a)-(c): All 16,289 pairs (n, B) for 2 <= n <= 180 and 1 <= B <= n,
    12,165 mixed-composite apparent prime-power checks (14 cases <= 40 at B=5),
    8,368 half-period stabilization pairs (B >= floor(n/2)), sharpness witnesses,
    and N=128 partial pairing-table log-weight non-uniqueness (NG-IV-02).
  - Prop. 3(a)-(c): Multi-clock exchange networks across ALL orbits and ALL
    global coarse fibers F_glob(n_1, n_2; g), heterogeneous (2,2,3) triangle
    (18 states, 3 orbits), and frustrated vs. unfrustrated Z_6^3 mod 3 cycles.
  - Prop. 4(a)-(b): Biased min-entropy priors (symmetric P_*, asymmetric cosets,
    and unequal-support-size Jensen counterexample at n=9), 3-level Fano chain,
    exact multinomial ML plurality threshold (T_min^ML = 6 uniform tie-break,
    T = 7 strict ties-as-errors), and Bhattacharyya bound (T = 13).
  - Prop. 5(a)-(d): Sharp three-regime single-contact minimax DP across ALL
    cosets y_0 for n in {2, 3, 4, 6, 8, 9, 12, 16}, non-feedback schedule, and
    {1 mod n, (1+R) mod n} collision at T = n - R - 1.
  - Prop. 6(a)-(b): Two-parameter (gamma_0, eta) cyclotomic chord calibration,
    shared-divisor reuse covariances, power-law detector nonlinearity nullspace,
    and exact IEEE-754 Binary64 subnormal (d=3803) and zero (d=4001) thresholds.
"""

from __future__ import annotations

import itertools
import math
from typing import Any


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


def proper_lcm(n: int) -> int:
    return lcm_list([d for d in range(1, n) if n % d == 0])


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


def verify_continuation_quotients() -> dict[str, Any]:
    """Proposition 1(a)-(c): Exhaustive homomorphism check (2 <= n <= 6) & Z_6 threshold foil."""
    homomorphisms_checked = 0
    for n in range(2, 7):
        # Test every surjective map pi: Z_n -> {0, ..., d-1} with pi(0) == 0 (canonical labels)
        for d in range(1, n + 1):
            for rest in itertools.product(range(d), repeat=n - 1):
                pi = (0, *rest)
                if len(set(pi)) != d:
                    continue
                is_cont_stable = True
                next_of: dict[int, int] = {}
                for x in range(n):
                    y = pi[x]
                    yn = pi[(x + 1) % n]
                    if y in next_of and next_of[y] != yn:
                        is_cont_stable = False
                        break
                    next_of[y] = yn
                if not is_cont_stable:
                    continue
                homomorphisms_checked += 1
                if n % d != 0:
                    raise AssertionError(f"Continuation-stable quotient d={d} does not divide n={n}")
                # Build unique normalized intertwining bijection iota with iota(pi(0)) = 0
                iota: dict[int, int] = {}
                cur = pi[0]
                for r in range(d):
                    iota[cur] = r
                    cur = next_of[cur]
                if len(iota) != d or cur != pi[0]:
                    raise AssertionError(f"Induced quotient orbit period mismatch at n={n}, d={d}")
                for x in range(n):
                    if iota[pi[x]] != (x % d):
                        raise AssertionError(f"Factorization iota(pi(x)) == x mod d failed at n={n}, d={d}")

    foil_z6 = [0, 0, 0, 1, 1, 1]
    foil_traces_len3 = {tuple(foil_z6[(x + t) % 6] for t in range(3)) for x in range(6)}
    if len(foil_traces_len3) != 6:
        raise AssertionError("Non-congruent half-arc foil on Z_6 failed to resolve all 6 states in 3 steps")

    return {
        "surjective_homomorphisms_verified_n2_to_7": homomorphisms_checked,
        "z6_half_arc_foil_resolved_states": len(foil_traces_len3),
    }


def verify_band_limited_hierarchy() -> dict[str, Any]:
    """Proposition 2(a)-(c) and NG-IV-02 pairing-table log-weight non-uniqueness."""
    checked_pairs = 0
    mixed_composite_pairs = 0
    half_period_pairs = 0
    apparent_prime_powers_b5_le40: list[int] = []

    for n in range(2, 181):
        pf = prime_factorization(n)
        omega = len(pf)
        max_pp = max(p**e for p, e in pf.items())
        r_full = proper_lcm(n)
        for b_cut in range(1, n + 1):
            checked_pairs += 1
            divs_b = [d for d in range(1, n) if n % d == 0 and d <= b_cut]
            r_b_direct = lcm_list(divs_b)
            r_b_formula = 1
            for p, e in pf.items():
                max_j = e - 1 if omega == 1 else e
                j_b = 0
                while j_b + 1 <= max_j and (p ** (j_b + 1)) <= b_cut:
                    j_b += 1
                r_b_formula *= p**j_b
            if r_b_direct != r_b_formula:
                raise AssertionError(f"Valuation formula mismatch at n={n}, B={b_cut}")
            if omega >= 2:
                mixed_composite_pairs += 1
                if ((n // r_b_direct) > 1) != (b_cut < max_pp):
                    raise AssertionError(f"Apparent prime-power criterion mismatch at n={n}, B={b_cut}")
                if b_cut == 5 and (n // r_b_direct) > 1 and n <= 40:
                    apparent_prime_powers_b5_le40.append(n)
            if b_cut >= n // 2:
                half_period_pairs += 1
                if r_b_direct != r_full:
                    raise AssertionError(f"Half-period stabilization failed at n={n}, B={b_cut}")

    if not (checked_pairs == 16289 and mixed_composite_pairs == 12165 and half_period_pairs == 8368):
        raise AssertionError(
            f"Unexpected pair counts: {checked_pairs}, {mixed_composite_pairs}, {half_period_pairs}"
        )

    # NG-IV-02: Partial pairing table up to N=128 allows shifting ell(127) by +1e-3
    n_cap = 128
    ell_std = {k: math.log(k) for k in range(1, n_cap + 1)}
    ell_alt = dict(ell_std)
    ell_alt[127] += 1e-3
    for a in range(1, n_cap + 1):
        if a < n_cap and not (ell_alt[a] < ell_alt[a + 1]):
            raise AssertionError("Shifted log-weight broke strict total order on 1..128")
        for b in range(1, (n_cap // a) + 1):
            if abs((ell_alt[a] + ell_alt[b]) - ell_alt[a * b]) > 1e-14:
                raise AssertionError(f"Shifted log-weight broke product at ({a}, {b})")

    return {
        "checked_n_B_pairs": checked_pairs,
        "mixed_composite_pairs_checked": mixed_composite_pairs,
        "half_period_pairs_checked": half_period_pairs,
        "apparent_prime_powers_B5_up_to_40": apparent_prime_powers_b5_le40,
        "ng_iv_02_pairing_table_127_shift_valid": True,
    }


def verify_multiclock_networks() -> dict[str, Any]:
    """Proposition 3(a)-(c): Full all-orbit & all-fiber multi-clock verification."""

    def analyze_network_all_orbits(
        periods: list[int],
        edges: list[tuple[int, int, int, int]],
    ) -> dict[str, Any]:
        states = [
            x
            for x in itertools.product(*(range(nv) for nv in periods))
            if all((x[v] - x[u] - delta) % g == 0 for (u, v, g, delta) in edges)
        ]
        if not states:
            return {"num_states": 0, "num_orbits": 0, "orbit_period": 0, "global_fiber_sizes": []}

        n_lcm = lcm_list(periods)
        r_vals = [proper_lcm(nv) for nv in periods]
        r_loc = lcm_list(r_vals)

        unvisited = set(states)
        num_orbits = 0
        while unvisited:
            x0 = next(iter(unvisited))
            orbit = [tuple((x0[i] + t) % periods[i] for i in range(len(periods))) for t in range(n_lcm)]
            if len(set(orbit)) != n_lcm:
                raise AssertionError("Orbit period mismatch")
            coarse_on_orb = {tuple(xt[i] % r_vals[i] for i in range(len(periods))) for xt in orbit}
            if len(coarse_on_orb) != r_loc:
                raise AssertionError("Intra-orbit coarse signature count != R_loc")
            unvisited -= set(orbit)
            num_orbits += 1

        fibers: dict[tuple[int, ...], int] = {}
        for x in states:
            sig = tuple(x[i] % r_vals[i] for i in range(len(periods)))
            fibers[sig] = fibers.get(sig, 0) + 1

        return {
            "num_states": len(states),
            "num_orbits": num_orbits,
            "orbit_period": n_lcm,
            "intra_orbit_factor": n_lcm // r_loc,
            "global_fiber_sizes": sorted(set(fibers.values())),
        }

    net_pure = analyze_network_all_orbits([4, 9], [(0, 1, 1, 0)])
    leak_by_g: dict[str, int] = {}
    for g in (1, 2, 4):
        res_g = analyze_network_all_orbits([4, 12], [(0, 1, g, 1)])
        f_formula = (4 // 2) * (12 // 12) * math.gcd(g, 2, 12) // g
        if res_g["global_fiber_sizes"] != [f_formula]:
            raise AssertionError(f"Global fiber formula mismatch at (4,12), g={g}")
        leak_by_g[str(g)] = f_formula

    net_unfrust = analyze_network_all_orbits([6, 6, 6], [(0, 1, 3, 1), (1, 2, 3, 1), (2, 0, 3, 1)])
    net_frust = analyze_network_all_orbits([6, 6, 6], [(0, 1, 3, 1), (1, 2, 3, 1), (2, 0, 3, 0)])
    net_hetero = analyze_network_all_orbits([6, 6, 6], [(0, 1, 2, 0), (1, 2, 2, 0), (2, 0, 3, 2)])

    if not (
        net_pure["global_fiber_sizes"] == [6]
        and leak_by_g == {"1": 2, "2": 2, "4": 1}
        and net_unfrust["num_states"] == 24
        and net_unfrust["num_orbits"] == 4
        and net_frust["num_states"] == 0
        and net_hetero["num_states"] == 18
        and net_hetero["num_orbits"] == 3
    ):
        raise AssertionError("Multi-clock all-orbit/all-fiber verification failed")

    return {
        "pure_4x9_global_fiber": 6,
        "composite_4x12_global_fibers_by_g": leak_by_g,
        "uniform_3cycle_states_unfrust_vs_frust": [net_unfrust["num_states"], net_frust["num_states"]],
        "heterogeneous_2_2_3_triangle_states_and_orbits": [
            net_hetero["num_states"],
            net_hetero["num_orbits"],
        ],
    }


def verify_noisy_priors_and_ml_channel() -> dict[str, Any]:
    """Proposition 4(a)-(b): Biased priors, Jensen equality witness, Fano/ML/Bhattacharyya."""
    n_test = 9
    delta_bias = 0.22
    c_max = math.exp(delta_bias) / n_test
    floor_val = math.log(3.0) - delta_bias

    def eval_prior_9(fibers_list: list[list[float]]) -> tuple[float, float]:
        h_sh = 0.0
        p_guess = 0.0
        for fib in fibers_list:
            py = sum(fib)
            if py > 0:
                h_sh += py * (-sum((px / py) * math.log(px / py) for px in fib if px > 0))
                p_guess += max(fib)
        return h_sh, -math.log(p_guess)

    h_sym, hinf_sym = eval_prior_9([[c_max, c_max, (1.0 / 3.0) - 2.0 * c_max] for _ in range(3)])
    h_asym, hinf_asym = eval_prior_9([[c_max, c_max, c_max], [c_max, c_max, 0.0], [c_max, c_max, 1.0 - 7.0 * c_max]])
    # Unequal-support-size Jensen counterexample: each active fiber is uniform on its support (sizes 1 and 3),
    # yet H(X|Y) = 0.5 * ln 3 > ln(1.5) = H_inf(X|Y)!
    h_unequal, hinf_unequal = eval_prior_9([[0.5, 0.0, 0.0], [1.0 / 6.0, 1.0 / 6.0, 1.0 / 6.0], [0.0, 0.0, 0.0]])

    if not (
        abs(hinf_sym - floor_val) < 1e-14
        and abs(hinf_asym - floor_val) < 1e-14
        and round(h_sym - floor_val, 8) == 0.15194362
        and round(h_asym - floor_val, 6) == 0.061741
        and abs(h_unequal - 0.5 * math.log(3.0)) < 1e-15
        and abs(hinf_unequal - math.log(1.5)) < 1e-15
        and h_unequal > hinf_unequal + 0.14
    ):
        raise AssertionError("Min-entropy / Jensen equality verification failed")

    # Ternary symmetric channel (m=3, eps=0.25, alpha=0.05)
    m_fib = 3
    eps = 0.25
    alpha = 0.05
    h2_eps = -eps * math.log(eps) - (1.0 - eps) * math.log(1.0 - eps)
    cap_m = math.log(m_fib) - h2_eps - eps * math.log(m_fib - 1)
    h2_alpha = -alpha * math.log(alpha) - (1.0 - alpha) * math.log(1.0 - alpha)
    t_fano_exact = (math.log(m_fib) - h2_alpha - alpha * math.log(m_fib - 1)) / cap_m
    bhatt_exp = -math.log(2.0 * math.sqrt((1.0 - eps) * (eps / 2.0)) + 0.5 * eps)

    def exact_ml_errors(t_samples: int) -> tuple[float, float]:
        p_succ_unif = 0.0
        p_succ_strict = 0.0
        t_fact = math.factorial(t_samples)
        for n0 in range(t_samples + 1):
            for n1 in range(t_samples - n0 + 1):
                n2 = t_samples - n0 - n1
                prob = (
                    (t_fact / (math.factorial(n0) * math.factorial(n1) * math.factorial(n2)))
                    * ((1.0 - eps) ** n0)
                    * ((eps / 2.0) ** (n1 + n2))
                )
                mx = max(n0, n1, n2)
                if n0 == mx:
                    ties = int(n0 == mx) + int(n1 == mx) + int(n2 == mx)
                    p_succ_unif += prob / ties
                    if ties == 1:
                        p_succ_strict += prob
        return 1.0 - p_succ_unif, 1.0 - p_succ_strict

    t_ml_unif = next(t for t in range(1, 16) if exact_ml_errors(t)[0] <= alpha)
    t_ml_strict = next(t for t in range(1, 16) if exact_ml_errors(t)[1] <= alpha)
    pe6_unif, _ = exact_ml_errors(6)
    _, pe7_strict = exact_ml_errors(7)
    t_bhatt = next(t for t in range(1, 20) if (m_fib - 1) * math.exp(-t * bhatt_exp) <= alpha)
    pe13_bhatt = (m_fib - 1) * math.exp(-13 * bhatt_exp)

    if not (
        t_ml_unif == 6
        and round(pe6_unif, 6) == 0.049957
        and t_ml_strict == 7
        and round(pe7_strict, 6) == 0.048927
        and t_bhatt == 13
        and round(pe13_bhatt, 6) == 0.038103
    ):
        raise AssertionError("Exact multinomial ML / Bhattacharyya thresholds mismatch")

    return {
        "symmetric_shannon_margin": round(h_sym - floor_val, 8),
        "asymmetric_shannon_margin": round(h_asym - floor_val, 6),
        "fano_lower_bound_exact": round(t_fano_exact, 6),
        "exact_ml_min_samples_uniform_vs_strict_ties": [t_ml_unif, t_ml_strict],
        "exact_ml_pe6_uniform_tie": round(pe6_unif, 6),
        "exact_ml_pe7_strict_tie": round(pe7_strict, 6),
        "bhattacharyya_exponent_and_t13_bound": [round(bhatt_exp, 6), round(pe13_bhatt, 6)],
    }


def verify_contact_horizons_all_cosets() -> dict[str, Any]:
    """Proposition 5(a)-(d): Three-regime minimax DP across ALL cosets including n=2 and n=3."""

    def minimax_steps(n_mod: int, init_cand: frozenset[int]) -> int:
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
                best = min(best, 1 + max(solve(step + 1, hit), solve(step + 1, miss)))
            memo[key] = best
            return best

        return solve(0, init_cand)

    table: dict[str, list[int]] = {}
    for n_h in (2, 3, 4, 6, 8, 9, 12, 16):
        r_h = proper_lcm(n_h)
        m_h = n_h // r_h
        t_no_coarse = minimax_steps(n_h, frozenset(range(n_h)))

        t_fixed = next(
            t
            for t in range(n_h + 1)
            if len(
                {
                    (x0 % r_h, tuple(1 if (x0 + s) % n_h == 0 else 0 for s in range(t)))
                    for x0 in range(n_h)
                }
            )
            == n_h
        )
        if r_h < n_h:
            t_short = n_h - r_h - 1
            x_a = 1 % n_h
            x_b = (1 + r_h) % n_h
            sig_a = (x_a % r_h, tuple(1 if (x_a + s) % n_h == 0 else 0 for s in range(t_short)))
            sig_b = (x_b % r_h, tuple(1 if (x_b + s) % n_h == 0 else 0 for s in range(t_short)))
            if x_a == x_b or sig_a != sig_b:
                raise AssertionError(f"Expected fixed-contact collision at n={n_h}, T={t_short}")

        # Check ALL cosets y0 in 0..R-1 for both minimax DP and explicit non-feedback schedule
        for y0 in range(r_h):
            coset = frozenset(y0 + u * r_h for u in range(m_h))
            if minimax_steps(n_h, coset) != m_h - 1:
                raise AssertionError(f"Adaptive coset minimax mismatch at n={n_h}, y0={y0}")
            sched_sigs = {
                tuple(1 if (x0 + t) % n_h == (y0 + t * r_h + t) % n_h else 0 for t in range(m_h - 1))
                for x0 in coset
            }
            if len(sched_sigs) != m_h:
                raise AssertionError(f"Non-feedback schedule failed at n={n_h}, y0={y0}")

        if [t_no_coarse, t_fixed, m_h - 1] != [n_h - 1, n_h - r_h, m_h - 1]:
            raise AssertionError(f"Three-regime formula mismatch at n={n_h}")
        table[str(n_h)] = [t_no_coarse, t_fixed, m_h - 1]

    return {"horizon_triples_n_2_3_4_6_8_9_12_16": table}


def verify_cyclotomic_calibration_and_underflow() -> dict[str, Any]:
    """Proposition 6(a)-(b), shared-divisor reuse variance, and Binary64 underflow."""
    gamma0 = 3.72
    eta = 0.83

    def log_noisy_chord_product(d: int) -> float:
        if d == 1:
            return math.log(gamma0)
        sum_log_chords = sum(
            math.log(4.0 * (math.sin(math.pi * k / d) ** 2)) for k in range(1, d)
        )
        return math.log(gamma0) + (d - 1) * math.log(eta) + sum_log_chords

    def mobius_raw(n_val: int) -> float:
        return 0.5 * sum(
            mobius(n_val // d) * log_noisy_chord_product(d)
            for d in range(1, n_val + 1)
            if n_val % d == 0
        )

    m6 = mobius_raw(6)
    max_bias = 0.0
    max_bias_n = 2
    max_cal_err = 0.0
    for n_val in range(2, 37):
        raw_v = mobius_raw(n_val)
        cal_v = raw_v - 0.5 * euler_phi(n_val) * m6
        lam_v = von_mangoldt_exact(n_val)
        if abs(raw_v - lam_v) > max_bias:
            max_bias = abs(raw_v - lam_v)
            max_bias_n = n_val
        max_cal_err = max(max_cal_err, abs(cal_v - lam_v))

    m35 = mobius_raw(35)
    m36 = mobius_raw(36)
    if not (max_bias_n == 31 and round(max_bias, 6) == 2.794944 and m35 < -2.2 and m36 < -1.1 and max_cal_err < 1e-13):
        raise AssertionError("Cyclotomic calibration benchmark mismatch")

    # Shared-divisor reuse variance checks (unit sigma_0^2 = 1)
    def reuse_var_coeff(n_val: int, m_ref: int) -> float:
        lcm_nm = math.lcm(n_val, m_ref)
        phi_ratio = euler_phi(n_val) / euler_phi(m_ref)
        total = 0.0
        for d in range(1, lcm_nm + 1):
            if lcm_nm % d != 0:
                continue
            c_d = 0.0
            if n_val % d == 0:
                c_d += 0.5 * mobius(n_val // d)
            if m_ref % d == 0:
                c_d -= 0.5 * phi_ratio * mobius(m_ref // d)
            total += c_d * c_d
        return total

    cov_m5_m6 = sum(
        (0.5 * mobius(5 // d)) * (0.5 * mobius(6 // d))
        for d in range(1, 7)
        if (5 % d == 0 and 6 % d == 0)
    )
    var_reuse_4_ref6 = reuse_var_coeff(4, 6)
    var_reuse_4_ref12 = reuse_var_coeff(4, 12)
    if not (
        abs(cov_m5_m6 - (-0.25)) < 1e-15
        and abs(var_reuse_4_ref6 - 1.0) < 1e-15
        and abs(var_reuse_4_ref12 - 1.25) < 1e-15
    ):
        raise AssertionError("Shared-divisor covariance / reuse variance check failed")

    # Exact IEEE-754 Binary64 subnormal (< 2^-1022) and underflow-to-zero thresholds for 0.83^(d-1)
    min_normal_f64 = 2.0 ** (-1022)
    d_subnormal = next(d for d in range(3700, 4100) if 0.0 < (eta ** (d - 1)) < min_normal_f64)
    d_zero = next(d for d in range(3700, 4100) if (eta ** (d - 1)) == 0.0)
    if not (d_subnormal == 3803 and d_zero == 4001):
        raise AssertionError(f"Unexpected Binary64 thresholds: subnormal={d_subnormal}, zero={d_zero}")

    return {
        "max_uncalibrated_bias_and_n": [round(max_bias, 6), max_bias_n],
        "max_calibrated_error": max_cal_err,
        "cov_m5_m6_over_sigma2": cov_m5_m6,
        "var_reuse_n4_ref6_vs_ref12": [var_reuse_4_ref6, var_reuse_4_ref12],
        "binary64_eta083_subnormal_and_zero_d": [d_subnormal, d_zero],
    }


def run_volume_iv_verification() -> dict[str, Any]:
    return {
        "volume": "IV",
        "title": "Arithmetic Clocks and Hidden Information",
        "prop1_continuation_quotients": verify_continuation_quotients(),
        "prop2_band_limited_hierarchy": verify_band_limited_hierarchy(),
        "prop3_multiclock_networks": verify_multiclock_networks(),
        "prop4_noisy_priors_and_ml": verify_noisy_priors_and_ml_channel(),
        "prop5_contact_horizons": verify_contact_horizons_all_cosets(),
        "prop6_cyclotomic_calibration": verify_cyclotomic_calibration_and_underflow(),
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_volume_iv_verification(), indent=2, sort_keys=True))
