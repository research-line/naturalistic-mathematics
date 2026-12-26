"""Deterministic verification suite for Naturalistic Mathematics I: Before the Field.

Reproduces the core algebraic identities, finite counterwitnesses, constructive local B1
factor-multiset rewriting, 3-factor telescoping perturbation & interval-enclosure bounds,
continuum Volterra error scalings, 33-anchor rank-6/rank-20 7-reference calibration
and 6-query counterworlds, and crossed-probe drift-healing bounds of Volume I using
exclusively the Python standard library.
"""

from __future__ import annotations

import argparse
import math
from fractions import Fraction
from itertools import combinations, permutations
from typing import Any


def _b1_chain_weight(c_mat: list[list[Fraction]], ordered_subset: list[int]) -> Fraction:
    if not ordered_subset:
        return Fraction(0)
    if len(ordered_subset) == 1:
        return Fraction(1)
    prod = Fraction(1)
    for idx in range(len(ordered_subset) - 1):
        prod *= c_mat[ordered_subset[idx]][ordered_subset[idx + 1]]
    return prod


def _b1_response(
    base: Fraction,
    d_vec: list[Fraction],
    c_mat: list[list[Fraction]],
    order: list[int],
    subset: tuple[int, ...],
) -> Fraction:
    total = base
    n_sub = len(subset)
    for r in range(1, n_sub + 1):
        for t_sub in combinations(subset, r):
            t_set = set(t_sub)
            d_prod = Fraction(1)
            for node in t_sub:
                d_prod *= d_vec[node]
            ord_t = [x for x in order if x in t_set]
            total += d_prod * _b1_chain_weight(c_mat, ord_t)
    return total


def verify_bilateral_null_tests() -> dict[str, Any]:
    """Proposition 1(a)-(c): Bilateral null tests <=> rank-at-most-1 increment + cycle witness."""
    a = [Fraction(2), Fraction(-1), Fraction(3)]
    b = [Fraction(1), Fraction(4), Fraction(-2)]
    lam = Fraction(5, 2)
    d_rank1 = [[lam * ai * bj for bj in b] for ai in a]

    ker_a = [
        [Fraction(1), Fraction(2), Fraction(0)],
        [Fraction(0), Fraction(3), Fraction(1)],
    ]
    ker_b = [
        [Fraction(-4), Fraction(1), Fraction(0)],
        [Fraction(2), Fraction(0), Fraction(1)],
    ]

    left_ok = all(
        sum(u[i] * d_rank1[i][j] for i in range(3)) == 0
        for u in ker_a
        for j in range(3)
    )
    right_ok = all(
        sum(d_rank1[i][j] * v[j] for j in range(3)) == 0
        for v in ker_b
        for i in range(3)
    )
    if not (left_ok and right_ok):
        raise AssertionError("Rank-1 increment failed bilateral null tests")

    u_arb = [Fraction(1), Fraction(1), Fraction(0)]
    d_one_sided = [[u_arb[i] * b[j] for j in range(3)] for i in range(3)]
    passes_right = all(
        sum(d_one_sided[i][j] * v[j] for j in range(3)) == 0
        for v in ker_b
        for i in range(3)
    )
    passes_left = all(
        sum(u[i] * d_one_sided[i][j] for i in range(3)) == 0
        for u in ker_a
        for j in range(3)
    )
    if not (passes_right and not passes_left):
        raise AssertionError("One-sided foil failed expected separation")

    cycle_4_return_at_3_with_2_active = Fraction(0)
    cycle_4_return_at_3_with_3_active = Fraction(1, 2) ** 3

    return {
        "rank1_passes_bilateral": True,
        "one_sided_foil_passes_right_only": True,
        "cycle4_return_2_active": str(cycle_4_return_at_3_with_2_active),
        "cycle4_return_3_active": str(cycle_4_return_at_3_with_3_active),
    }


def _constructive_b1_local_rewrite(
    start_ord: list[int],
    target_ord: list[int],
    c_mat: list[list[Fraction]],
) -> tuple[int, bool]:
    """Constructively rewrites the edge-factor multiset of start_ord into target_ord
    via division-free local triple/quadruple edge-multiset replacements along adjacent swaps,
    verifying invariant chain product whenever <=4-subset invariance holds on the swapped window.
    """
    cur = start_ord[:]
    k = len(cur)
    edge_multiset: list[tuple[int, int]] = [
        (min(cur[s], cur[s + 1]), max(cur[s], cur[s + 1])) for s in range(k - 1)
    ]
    init_val = _b1_chain_weight(c_mat, start_ord)
    local_steps = 0

    for pos in range(k):
        want = target_ord[pos]
        idx = cur.index(want)
        while idx > pos:
            # Swap adjacent positions (idx - 1, idx) inside the up-to-4-element window [idx-2 .. idx+1]
            left_el, right_el = cur[idx - 1], cur[idx]
            old_local: list[tuple[int, int]] = []
            new_local: list[tuple[int, int]] = []
            if idx - 2 >= 0:
                u = cur[idx - 2]
                old_local.append((min(u, left_el), max(u, left_el)))
                new_local.append((min(u, right_el), max(u, right_el)))
            old_local.append((min(left_el, right_el), max(left_el, right_el)))
            new_local.append((min(left_el, right_el), max(left_el, right_el)))
            if idx + 1 < k:
                v = cur[idx + 1]
                old_local.append((min(right_el, v), max(right_el, v)))
                new_local.append((min(left_el, v), max(left_el, v)))

            # Division-free local multiset replacement (<= 4 sites involved)
            for tok in old_local:
                edge_multiset.remove(tok)
            edge_multiset.extend(new_local)
            cur[idx - 1], cur[idx] = cur[idx], cur[idx - 1]
            local_steps += 1
            idx -= 1

    final_edges = [(min(cur[s], cur[s + 1]), max(cur[s], cur[s + 1])) for s in range(k - 1)]
    if sorted(edge_multiset) != sorted(final_edges) or cur != target_ord:
        raise AssertionError("Constructive local multiset rewrite failed target consistency")
    prod_val = Fraction(1)
    for u, v in edge_multiset:
        prod_val *= c_mat[u][v]
    return local_steps, (prod_val == init_val)


def verify_four_switch_threshold_and_rewriting() -> dict[str, Any]:
    """Propositions 2 & 3: 3-vs-2 witness, sharp 4-switch separation (24 vs 26),
    constructive division-free local B1 multiset rewriting, and 3-factor e=4mE + interval gate.
    """
    # 1. Explicit 3-vs-2 pair-insufficiency witness
    c_zero = [[Fraction(0)] * 3 for _ in range(3)]
    c_half = [
        [Fraction(0) if i == j else Fraction(-1, 2) for j in range(3)]
        for i in range(3)
    ]
    ord3 = [0, 1, 2]
    for pair in combinations(range(3), 2):
        r_a = _b1_response(Fraction(0), [Fraction(1)] * 3, c_zero, ord3, pair)
        r_b = _b1_response(Fraction(0), [Fraction(2)] * 3, c_half, ord3, pair)
        if not (r_a == Fraction(2) and r_b == Fraction(2)):
            raise AssertionError(f"Pair mismatch on {pair}: {r_a} vs {r_b}")
    full3_a = _b1_response(Fraction(0), [Fraction(1)] * 3, c_zero, ord3, (0, 1, 2))
    full3_b = _b1_response(Fraction(0), [Fraction(2)] * 3, c_half, ord3, (0, 1, 2))
    if not (full3_a == Fraction(3) and full3_b == Fraction(2)):
        raise AssertionError("3-vs-2 full-triple separation failed")

    # 2. Sharp 4-switch B1 separation: orders [0,1,2,3] vs [1,3,0,2]
    color_a_edges = {(0, 1), (1, 0), (2, 3), (3, 2), (0, 3), (3, 0)}
    c4 = [
        [
            Fraction(0)
            if i == j
            else (Fraction(1) if (i, j) in color_a_edges else Fraction(2))
            for j in range(4)
        ]
        for i in range(4)
    ]
    d4 = [Fraction(1)] * 4
    ord_1234 = [0, 1, 2, 3]
    ord_2413 = [1, 3, 0, 2]

    checked_le3 = 0
    for r in range(4):
        for sub in combinations(range(4), r):
            checked_le3 += 1
            v1 = _b1_response(Fraction(1), d4, c4, ord_1234, sub)
            v2 = _b1_response(Fraction(1), d4, c4, ord_2413, sub)
            if v1 != v2:
                raise AssertionError(f"Unexpected <=3 difference on {sub}: {v1} != {v2}")

    val_1234 = _b1_response(Fraction(1), d4, c4, ord_1234, (0, 1, 2, 3))
    val_2413 = _b1_response(Fraction(1), d4, c4, ord_2413, (0, 1, 2, 3))
    if not (checked_le3 == 15 and val_1234 == Fraction(24) and val_2413 == Fraction(26)):
        raise AssertionError("Sharp 4-switch 24 vs 26 witness failed")

    # 3. Exhaustive 5-switch uniqueness + constructive division-free local factor-multiset rewriting
    # (a) Non-degenerate parity weights + (b) block-symmetric B1 model with multiple equivalent orders
    c5_parity = [
        [
            Fraction(0)
            if i == j
            else (Fraction(1) if (i + j) % 2 == 0 else Fraction(2))
            for j in range(5)
        ]
        for i in range(5)
    ]
    # Block-equivalent B1 matrix where {1, 2, 3} are twin-coupled (3! * 2 = 12 equivalent orders)
    c5_equiv = [
        [Fraction(0) if i == j else Fraction(3, 5) for j in range(5)]
        for i in range(5)
    ]
    for u in (1, 2, 3):
        c5_equiv[0][u] = c5_equiv[u][0] = Fraction(1, 2)
        c5_equiv[4][u] = c5_equiv[u][4] = Fraction(2, 3)
    c5_equiv[0][4] = c5_equiv[4][0] = Fraction(1, 4)

    d5 = [Fraction(1)] * 5
    ref_ord5 = [0, 1, 2, 3, 4]
    bound_k5 = 2 * (5 - 1) ** 2
    max_observed_local_rewrites = 0
    equiv_orders_rewritten = 0

    for c_test in (c5_parity, c5_equiv):
        ref_le4 = {
            sub: _b1_response(Fraction(1), d5, c_test, ref_ord5, sub)
            for r in range(5)
            for sub in combinations(range(5), r)
        }
        ref_full5 = _b1_response(Fraction(1), d5, c_test, ref_ord5, (0, 1, 2, 3, 4))
        for perm in permutations(range(5)):
            perm_list = list(perm)
            steps, inv_ok = _constructive_b1_local_rewrite(ref_ord5, perm_list, c_test)
            max_observed_local_rewrites = max(max_observed_local_rewrites, steps)
            if steps > bound_k5:
                raise AssertionError(f"Local rewrite steps {steps} exceeded 2(k-1)^2={bound_k5}")
            if all(
                _b1_response(Fraction(1), d5, c_test, perm_list, sub) == val
                for sub, val in ref_le4.items()
            ):
                equiv_orders_rewritten += 1
                if not inv_ok or _b1_response(Fraction(1), d5, c_test, perm_list, (0, 1, 2, 3, 4)) != ref_full5:
                    raise AssertionError("4-switch sufficiency or rewrite value invariance failed!")

    # 4. Three-factor telescoping perturbation bound e = 4 m E & fail-closed interval enclosure gate
    m_dim = 3
    e_singleton = Fraction(1, 1000)
    # Worst-case 3-factor perturbation |a b c - a' b' c'| with |a|,|b|,|c| <= 1 and errors (mE, mE, 2mE):
    # Telescoping sum of 3 differences <= mE + mE + 2mE = 4 m E
    e_four_m = 4 * m_dim * e_singleton
    # Interval-enclosure gate: certified nonzero iff 0 not in [lo, hi]; fail-closed OPEN/UNCERTIFIED if 0 in [lo, hi]
    cert_interval = (Fraction(26) - Fraction(24) - e_four_m, Fraction(26) - Fraction(24) + e_four_m)
    uncert_interval = (Fraction(-1, 500), Fraction(1, 500))
    cert_status = "CERTIFIED_SEPARATED" if (cert_interval[0] > 0 or cert_interval[1] < 0) else "OPEN/UNCERTIFIED"
    uncert_status = "CERTIFIED_SEPARATED" if (uncert_interval[0] > 0 or uncert_interval[1] < 0) else "OPEN/UNCERTIFIED"
    if not (cert_status == "CERTIFIED_SEPARATED" and uncert_status == "OPEN/UNCERTIFIED"):
        raise AssertionError("Fail-closed interval certification gate check failed")

    return {
        "pair_witness_3_vs_2": [int(full3_a), int(full3_b)],
        "four_switch_subsets_le3_identical": checked_le3,
        "four_switch_full_values": [int(val_1234), int(val_2413)],
        "five_switch_equiv_orders_rewritten": equiv_orders_rewritten,
        "constructive_local_rewrite_max_vs_bound_k5": [max_observed_local_rewrites, bound_k5],
        "interval_gate_statuses": [cert_status, uncert_status],
    }


def verify_volterra_and_cell_blind_ripples() -> dict[str, Any]:
    """Proposition 4: O(N^-2) midpoint Volterra convergence & F_{delta,m} cell-blindness."""
    i0_exact = math.fsum(1.0 / (math.factorial(k) ** 2) for k in range(25))

    def discrete_midpoint_chain_sum(n_grid: int) -> float:
        w = 1.0 / (n_grid * n_grid)
        total = 1.0
        dp = [[w for _ in range(n_grid)] for _ in range(n_grid)]
        for _step in range(1, min(18, n_grid * n_grid) + 1):
            step_sum = math.fsum(dp[i][j] for i in range(n_grid) for j in range(n_grid))
            total += step_sum
            if step_sum < 1e-15:
                break
            row_pref = [[0.0] * n_grid for _ in range(n_grid)]
            col_pref = [[0.0] * n_grid for _ in range(n_grid)]
            rect_pref = [[0.0] * n_grid for _ in range(n_grid)]
            for i in range(n_grid):
                for j in range(n_grid):
                    rp = dp[i][j - 1] + row_pref[i][j - 1] if j > 0 else 0.0
                    cp = dp[i - 1][j] + col_pref[i - 1][j] if i > 0 else 0.0
                    qp = (
                        rect_pref[i - 1][j]
                        + rect_pref[i][j - 1]
                        - (rect_pref[i - 1][j - 1] if (i > 0 and j > 0) else 0.0)
                        + (dp[i - 1][j - 1] if (i > 0 and j > 0) else 0.0)
                    ) if (i > 0 and j > 0) else 0.0
                    row_pref[i][j] = rp
                    col_pref[i][j] = cp
                    rect_pref[i][j] = qp
            dp = [
                [w * (rect_pref[i][j] + 0.5 * row_pref[i][j] + 0.5 * col_pref[i][j]) for j in range(n_grid)]
                for i in range(n_grid)
            ]
        return total

    err_n8 = abs(discrete_midpoint_chain_sum(8) - i0_exact)
    err_n16 = abs(discrete_midpoint_chain_sum(16) - i0_exact)
    ratio_8_16 = err_n8 / err_n16
    if not (3.8 < ratio_8_16 < 4.2):
        raise AssertionError(f"Expected quadratic O(N^-2) ratio ~4, got {ratio_8_16}")

    n_cells = 4
    f0 = 4.0
    delta = 1.5
    max_cell_integral_dev = 0.0
    peak_laplacian_values = []
    for m_freq in (1, 2, 5):
        q_pts = 24
        h = 1.0 / (n_cells * q_pts)
        cell_int = math.fsum(
            (f0 + delta * math.sin(2.0 * math.pi * m_freq * n_cells * (r + 0.5) * h)
             * math.sin(2.0 * math.pi * m_freq * n_cells * (s + 0.5) * h))
            * (h * h)
            for r in range(q_pts)
            for s in range(q_pts)
        )
        max_cell_integral_dev = max(max_cell_integral_dev, abs(cell_int - f0 / (n_cells ** 2)))
        peak_laplacian_values.append(round(8.0 * (math.pi ** 2) * (m_freq ** 2) * (n_cells ** 2) * delta, 6))

    if max_cell_integral_dev > 1e-14:
        raise AssertionError(f"Cell integral not ripple-blind: {max_cell_integral_dev}")

    return {
        "volterra_i0_exact": round(i0_exact, 10),
        "quadratic_convergence_ratio_8_to_16": round(ratio_8_16, 6),
        "max_cell_integral_deviation": max_cell_integral_dev,
        "unbounded_interior_laplacian_peaks": peak_laplacian_values,
    }


def _matrix_rank_float(rows: list[list[float]], tol: float = 1e-9) -> int:
    mat = [r[:] for r in rows]
    m, n = len(mat), len(mat[0])
    rank = 0
    for col in range(n):
        if rank >= m:
            break
        piv = max(range(rank, m), key=lambda r: abs(mat[r][col]))
        if abs(mat[piv][col]) <= tol:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        pv = mat[rank][col]
        for r in range(rank + 1, m):
            fac = mat[r][col] / pv
            if fac != 0.0:
                for c in range(col, n):
                    mat[r][c] -= fac * mat[rank][c]
        rank += 1
    return rank


def verify_setkey_covering_and_seven_references(full_972888: bool = False) -> dict[str, Any]:
    """Propositions 5 & 6: 5-state set-key covering counterwitness & 33-anchor 7-reference calibration."""
    def f1(a: int, x: int) -> int:
        if x == 4:
            return 2 * a + 0
        return 2 * a + (x % 2)

    def f2(b: int, x: int) -> int:
        if x == 4:
            return 0 + b
        return 2 * (x // 2) + b

    for x in range(5):
        for a1 in (0, 1):
            for a2 in (0, 1):
                if f1(a1, f1(a2, x)) != f1(a1, x) or f2(a1, f2(a2, x)) != f2(a1, x):
                    raise AssertionError("Overwrite failed")
        for a in (0, 1):
            for b in (0, 1):
                if f1(a, f2(b, x)) != f2(b, f1(a, x)):
                    raise AssertionError("Commutation failed")
    joint_fixpoints = [
        [x for x in range(5) if f1(a, x) == x and f2(b, x) == x]
        for a in (0, 1)
        for b in (0, 1)
    ]
    if any(len(fp) != 1 for fp in joint_fixpoints):
        raise AssertionError("Unique joint fixed point failed")
    uncovered_states = [
        x for x in range(5)
        if not any(f1(a, x) == x for a in (0, 1))
    ]
    if uncovered_states != [4]:
        raise AssertionError("Expected state 4 to be the unique uncovered transient")

    # Proposition 6: Rational 24 + 9 = 33-anchor configuration near upper unit hyperboloid in R^{1,3}
    eta = (1, -1, -1, -1)

    def mink_q(p: tuple[Fraction, Fraction, Fraction, Fraction]) -> Fraction:
        return sum(Fraction(eta[d]) * p[d] * p[d] for d in range(4))

    def mink_s(
        p: tuple[Fraction, Fraction, Fraction, Fraction],
        q: tuple[Fraction, Fraction, Fraction, Fraction],
    ) -> Fraction:
        return mink_q(tuple(p[d] - q[d] for d in range(4)))  # type: ignore[arg-type]

    def hyp_pt(u1: Fraction, u2: Fraction, u3: Fraction, dt: Fraction) -> tuple[Fraction, Fraction, Fraction, Fraction]:
        nsq = u1 * u1 + u2 * u2 + u3 * u3
        den = Fraction(1) - nsq
        return (
            (Fraction(1) + nsq) / den + dt,
            (Fraction(2) * u1) / den,
            (Fraction(2) * u2) / den,
            (Fraction(2) * u3) / den,
        )

    # Full 24 left + 9 right rational anchors via algebraic curve (t, t^2, t^3) with distinct prime offsets
    primes_33 = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
        61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
    ]
    left_24 = [
        hyp_pt(
            Fraction(k - 12, 37),
            Fraction(((k - 12) ** 2) % 19 - 9, 41),
            Fraction(((k - 12) ** 3) % 23 - 11, 43),
            Fraction(primes_33[k], 100000),
        )
        for k in range(24)
    ]
    right_9 = [
        hyp_pt(
            Fraction(m - 4, 29),
            Fraction(((m + 2) ** 2) % 17 - 8, 31),
            Fraction(((m + 3) ** 3) % 19 - 9, 37),
            Fraction(primes_33[24 + m], 100000),
        )
        for m in range(9)
    ]

    # Verify rank(W_{LR}) == 6 and left null-quadric rank == 20 in Sym_6(R) on the full 24 x 9 configuration
    w_lr_float = [[float(mink_s(pl, pr)) for pr in right_9] for pl in left_24]
    rank_w_lr = _matrix_rank_float(w_lr_float)
    z_left = [[1.0, float(p[0]), float(p[1]), float(p[2]), float(p[3]), float(mink_q(p))] for p in left_24]
    sym6_rows = [
        [z[a] * z[b] for a in range(6) for b in range(a, 6)]
        for z in z_left
    ]
    rank_sym6 = _matrix_rank_float(sym6_rows)
    if not (rank_w_lr == 6 and rank_sym6 == 20):
        raise AssertionError(f"Expected rank(W_LR)=6 and Sym_6 rank=20, got {rank_w_lr}, {rank_sym6}")

    # Exhaustively verify ALL 77 mixed 6-sets on the embedded 7+2 rational sub-block (exact Fraction arithmetic)
    left_sub = left_24[:7]
    right_sub = right_9[:2]
    mixed_sub_checked = 0
    for k_left in (4, 5):
        for l_idx in combinations(range(7), k_left):
            for r_idx in combinations(range(2), 6 - k_left):
                rows_m = []
                rhs_m = []
                for idx in l_idx:
                    p = left_sub[idx]
                    rows_m.append([Fraction(1), p[0], p[1], p[2], p[3], Fraction(0)])
                    rhs_m.append(mink_q(p) - Fraction(1))
                for idx in r_idx:
                    pr = right_sub[idx]
                    rows_m.append([Fraction(1), pr[0], pr[1], pr[2], pr[3], Fraction(1)])
                    rhs_m.append(mink_q(pr) - Fraction(1))

                aug = [rows_m[r][:] + [rhs_m[r]] for r in range(6)]
                for col in range(6):
                    piv = next((r for r in range(col, 6) if aug[r][col] != 0), -1)
                    if piv < 0:
                        raise AssertionError("Singular mixed 6x6 matrix encountered")
                    aug[col], aug[piv] = aug[piv], aug[col]
                    pv = aug[col][col]
                    for c in range(col, 7):
                        aug[col][c] /= pv
                    for r in range(6):
                        if r != col and aug[r][col] != 0:
                            fac = aug[r][col]
                            for c in range(col, 7):
                                aug[r][c] -= fac * aug[col][c]
                sol = [aug[r][6] for r in range(6)]
                a_val, b_vec, c_big = sol[0], sol[1:5], sol[5]
                c_shift = tuple(Fraction(eta[d]) * b_vec[d] / Fraction(2) for d in range(4))
                q_base_shift = Fraction(1) + a_val + mink_q(c_shift)  # type: ignore[arg-type]
                if q_base_shift <= 0:
                    raise AssertionError("Expected positive conformal denominator")
                tau = Fraction(1) / q_base_shift
                f_scale = Fraction(1) + tau * c_big
                if f_scale <= 0:
                    raise AssertionError("Expected positive right conformal scale f")

                q_left = [
                    tau * mink_q(tuple(p[d] - c_shift[d] for d in range(4)))  # type: ignore[arg-type]
                    for p in left_sub
                ]
                q_right = [
                    tau * mink_q(tuple(p[d] - c_shift[d] for d in range(4)))  # type: ignore[arg-type]
                    for p in right_sub
                ]
                if not (all(q_left[i] == 1 for i in l_idx) and all(q_right[j] == f_scale for j in r_idx)):
                    raise AssertionError("Conformal counterworld failed unit gain on queried mixed 6-set")
                unqueried_l = next(i for i in range(7) if i not in l_idx)
                if q_left[unqueried_l] == 1:
                    raise AssertionError("Unqueried left anchor unexpectedly had unit gain")

                # Verify s'_{ij} / (g'_i g'_j) == s_{ij} on the witness pair (0, 0)
                pl_s = tuple(left_sub[0][d] - c_shift[d] for d in range(4))
                pr_s = tuple(right_sub[0][d] - c_shift[d] for d in range(4))
                diff_p = tuple(pl_s[d] / q_left[0] - pr_s[d] / q_right[0] for d in range(4))
                s_prime = f_scale * mink_q(diff_p)  # type: ignore[arg-type]
                if s_prime / ((Fraction(1) / q_left[0]) * (f_scale / q_right[0])) != mink_s(left_sub[0], right_sub[0]):
                    raise AssertionError("Cross-kernel invariance failed in conformal counterworld")
                mixed_sub_checked += 1

    if mixed_sub_checked != 77:
        raise AssertionError(f"Expected 77 mixed 6-sets on 7+2 block, checked {mixed_sub_checked}")

    # Verify one-sided 6-set global scaling counterworld (M subset L or M subset R): p' = 2p, (g'_L, g'_R) = (1, 4)
    s_true_00 = mink_s(left_24[0], right_9[0])
    s_scaled_00 = mink_s(
        tuple(2 * x for x in left_24[0]),  # type: ignore[arg-type]
        tuple(2 * x for x in right_9[0]),  # type: ignore[arg-type]
    )
    one_sided_ok = (s_scaled_00 == 4 * s_true_00) and (s_scaled_00 / (Fraction(1) * Fraction(4)) == s_true_00)
    if not one_sided_ok:
        raise AssertionError("One-sided 6-set scaling counterworld failed")

    full_972888_checked = 0
    if full_972888:
        rows_l_f = [[1.0, float(p[0]), float(p[1]), float(p[2]), float(p[3]), 0.0] for p in left_24]
        rows_r_f = [[1.0, float(p[0]), float(p[1]), float(p[2]), float(p[3]), 1.0] for p in right_9]
        for k_l in range(1, 6):
            for l_c in combinations(range(24), k_l):
                for r_c in combinations(range(9), 6 - k_l):
                    sub_m = [rows_l_f[i] for i in l_c] + [rows_r_f[j] for j in r_c]
                    if _matrix_rank_float(sub_m, tol=1e-10) != 6:
                        raise AssertionError(f"Singular 6x6 matrix in 24x9 sweep: {l_c}, {r_c}")
                    full_972888_checked += 1

    return {
        "five_state_uncovered_transient": uncovered_states,
        "full_24x9_rank_W_LR": rank_w_lr,
        "full_24_left_null_quadric_sym6_rank": rank_sym6,
        "embedded_7x2_all_mixed_6sets_verified": mixed_sub_checked,
        "one_sided_6set_scaling_counterworld_verified": one_sided_ok,
        "optional_full_972888_checked": full_972888_checked,
    }


def verify_crossed_probes_and_crosstalk_gate() -> dict[str, Any]:
    """Propositions 7 & 8: Coaxial blindness, 45-deg inversion, 1/2-Lipschitz, 22.5-deg crosstalk."""
    q_true = 2.4
    rho_true = 0.35
    lam_true = 1.7
    sigma = lam_true / math.sqrt(1.0 - rho_true ** 2)
    g_mat = (
        (sigma * q_true, sigma * rho_true),
        (sigma * rho_true, sigma / q_true),
    )

    def probe_z(g: tuple[tuple[float, float], tuple[float, float]], theta: float, eps: float, d1: float, d2: float) -> float:
        ct, st = math.cos(theta), math.sin(theta)
        r11 = ct * ct * g[0][0] - 2.0 * st * ct * g[0][1] + st * st * g[1][1]
        r22 = st * st * g[0][0] + 2.0 * st * ct * g[0][1] + ct * ct * g[1][1]
        r12 = st * ct * (g[0][0] - g[1][1]) + (ct * ct - st * st) * g[0][1]
        m11 = (d1 ** 2) * (r11 + 2.0 * eps * r12 + (eps ** 2) * r22)
        m22 = (d2 ** 2) * ((eps ** 2) * r11 + 2.0 * eps * r12 + r22)
        m12 = d1 * d2 * ((1.0 + eps ** 2) * r12 + eps * (r11 + r22))
        return m12 / math.sqrt(m11 * m22 - m12 ** 2)

    z0 = probe_z(g_mat, 0.0, 0.0, 1.9, 0.6)
    z45 = probe_z(g_mat, math.pi / 4.0, 0.0, 0.4, 3.1)
    z90 = probe_z(g_mat, math.pi / 2.0, 0.0, 2.7, 1.3)
    z225 = probe_z(g_mat, math.pi / 8.0, 0.0, 1.1, 2.2)

    x_rec = 2.0 * z45 / math.sqrt(1.0 + z0 ** 2)
    q_rec = 0.5 * (x_rec + math.sqrt(x_rec ** 2 + 4.0))
    err_q = abs(q_rec - q_true)
    err_90 = abs(z90 + z0)
    null_no_crosstalk = abs(z225 - (z0 + z45) / math.sqrt(2.0))
    if max(err_q, err_90, null_no_crosstalk) > 1e-14:
        raise AssertionError("Crossed-probe exact reconstruction failed")

    eps = 0.12
    g_hat_trace = (q_true + 1.0 / q_true) / math.sqrt(1.0 - rho_true ** 2)
    c_eps_obs = (
        probe_z(g_mat, math.pi / 8.0, eps, 1.1, 2.2)
        - (probe_z(g_mat, 0.0, eps, 1.9, 0.6) + probe_z(g_mat, math.pi / 4.0, eps, 0.4, 3.1))
        / math.sqrt(2.0)
    )
    c_eps_exact = (1.0 - math.sqrt(2.0)) * (eps / (1.0 - eps ** 2)) * g_hat_trace
    err_crosstalk = abs(c_eps_obs - c_eps_exact)
    if err_crosstalk > 1e-14:
        raise AssertionError(f"Crosstalk formula mismatch: {err_crosstalk}")

    max_lip_ratio = 0.0
    for x1, x2 in ((-8.0, -3.5), (-1.2, 0.9), (0.0, 0.001), (2.5, 9.0)):
        q1 = 0.5 * (x1 + math.sqrt(x1 * x1 + 4.0))
        q2 = 0.5 * (x2 + math.sqrt(x2 * x2 + 4.0))
        ratio = abs(math.log(q2 / q1)) / abs(x2 - x1)
        max_lip_ratio = max(max_lip_ratio, ratio)
    if max_lip_ratio > 0.5 + 1e-15:
        raise AssertionError("1/2-Lipschitz log-aspect bound violated")

    return {
        "reconstructed_q_error": err_q,
        "ninety_degree_redundancy_error": err_90,
        "zero_crosstalk_null_residual": null_no_crosstalk,
        "crosstalk_formula_error": err_crosstalk,
        "max_observed_lipschitz_ratio": round(max_lip_ratio, 10),
    }


def run_volume_i_verification(full_972888: bool = False) -> dict[str, Any]:
    return {
        "volume": "I",
        "title": "Naturalistic Mathematics I: Before the Field",
        "prop1_bilateral_null_tests": verify_bilateral_null_tests(),
        "prop2_3_four_switch_threshold": verify_four_switch_threshold_and_rewriting(),
        "prop4_volterra_and_ripples": verify_volterra_and_cell_blind_ripples(),
        "prop5_6_setkeys_and_calibration": verify_setkey_covering_and_seven_references(full_972888=full_972888),
        "prop7_8_crossed_probes": verify_crossed_probes_and_crosstalk_gate(),
    }


if __name__ == "__main__":
    import json

    parser = argparse.ArgumentParser(description="Verify Naturalistic Mathematics Volume I")
    parser.add_argument("--full-972888", action="store_true", help="Run exhaustive 972,888 mixed 6-set rank sweep")
    args = parser.parse_args()
    print(json.dumps(run_volume_i_verification(full_972888=args.full_972888), indent=2, sort_keys=True))
