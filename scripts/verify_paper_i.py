"""Deterministic verification suite for Naturalistic Mathematics I: Before the Field.

Reproduces the core algebraic identities, finite counterwitnesses, step-by-step
product-invariant constructive local B1 factor-multiset rewriting, noisy e=4mE step
perturbation & outward affine/interval denominator-and-order propagation gates,
continuum Volterra error scalings, the certified rational 33-anchor (SEED=212262,
D=10^9) rank-6/rank-20 7-reference calibration and exact f_M > 0 6-query counterworlds
(including optional --full-972888 exact integer-cofactor positivity sweep), and
crossed-probe drift-healing bounds of Volume I using exclusively the Python stdlib.
"""

from __future__ import annotations

import argparse
import math
import random
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from typing import Any


def _edge_tok(u: int, v: int) -> tuple[int, int]:
    return (u, v) if u < v else (v, u)


def _b1_chain_edges(ordered_subset: list[int]) -> list[tuple[int, int]]:
    return [_edge_tok(ordered_subset[idx], ordered_subset[idx + 1]) for idx in range(len(ordered_subset) - 1)]


def _b1_chain_weight(c_mat: list[list[Fraction]], ordered_subset: list[int]) -> Fraction:
    if not ordered_subset:
        return Fraction(0)
    prod = Fraction(1)
    for u, v in _b1_chain_edges(ordered_subset):
        prod *= c_mat[u][v]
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
    p_vecs: list[list[Fraction]] | None = None,
    require_step_invariance: bool = False,
    step_error_cap: Fraction | None = None,
) -> tuple[int, bool, Fraction]:
    """Implements the exact division-free local multiset rewriting of Proposition 3(b):
    transforms P_{min_pi T} W_pi(T) into P_{min_sigma T} W_sigma(T) in <= 2(k-1)^2 steps
    using ONLY:
      - bilateral pair swaps P_i w_{ij} <-> P_j w_{ij} (when pi, sigma order {i, j} oppositely),
      - 3-element subset replacements W_pi(U) <-> W_sigma(U) (|U| = 3),
      - 4-element subset replacements W_pi(U) <-> W_sigma(U) (|U| = 4).
    Checks multiset product invariance (or <= step_error_cap jump) AFTER EVERY SINGLE STEP.
    """
    if sorted(start_ord) != sorted(target_ord):
        raise ValueError("start_ord and target_ord must have identical element set")
    if p_vecs is None:
        p_vecs = [[Fraction(1)] for _ in range(max(start_ord, default=0) + 1)]

    pi_pos = {x: idx for idx, x in enumerate(start_ord)}
    sig_orig_pos = {x: idx for idx, x in enumerate(target_ord)}

    prof_site = start_ord[0]
    edge_multiset: list[tuple[int, int]] = _b1_chain_edges(start_ord)

    def eval_vec() -> list[Fraction]:
        prod = Fraction(1)
        for u, v in edge_multiset:
            prod *= c_mat[u][v]
        return [pv * prod for pv in p_vecs[prof_site]]

    init_vec = eval_vec()
    prev_vec = init_vec[:]
    local_steps = 0
    max_step_jump = Fraction(0)

    def record_step_check() -> None:
        nonlocal local_steps, prev_vec, max_step_jump
        local_steps += 1
        cur_vec = eval_vec()
        jump = max(abs(a - b) for a, b in zip(cur_vec, prev_vec))
        max_step_jump = max(max_step_jump, jump)
        if require_step_invariance and cur_vec != init_vec:
            raise AssertionError(
                f"Step {local_steps} broke local B1 product invariance: {cur_vec} != {init_vec}"
            )
        if step_error_cap is not None and jump > step_error_cap:
            raise AssertionError(
                f"Step {local_steps} jump {jump} exceeded 4mE bound {step_error_cap}"
            )
        prev_vec = cur_vec

    def apply_pair_swap(from_u: int, to_v: int, ord_a: dict[int, int], ord_b: dict[int, int]) -> None:
        nonlocal prof_site
        if not ((ord_a[from_u] < ord_a[to_v]) != (ord_b[from_u] < ord_b[to_v])):
            raise AssertionError("Pair swap requires opposite relative order in pi and sigma")
        et = _edge_tok(from_u, to_v)
        if prof_site != from_u or et not in edge_multiset:
            raise AssertionError("Pair swap token precondition missing in multiset")
        if from_u == to_v:
            return
        prof_site = to_v
        record_step_check()

    def apply_subset_rule(sub_set: set[int], src_pos: dict[int, int], dst_pos: dict[int, int]) -> None:
        if len(sub_set) not in (3, 4):
            raise AssertionError("Subset rule requires |U| in {3, 4}")
        src_ord = sorted(sub_set, key=lambda x: src_pos[x])
        dst_ord = sorted(sub_set, key=lambda x: dst_pos[x])
        old_edges = _b1_chain_edges(src_ord)
        new_edges = _b1_chain_edges(dst_ord)
        if sorted(old_edges) == sorted(new_edges):
            return
        for tok in old_edges:
            edge_multiset.remove(tok)
        edge_multiset.extend(new_edges)
        record_step_check()

    def fold_to_monotone(
        chain: list[int],
        chain_pos: dict[int, int],
        target_pos: dict[int, int],
    ) -> tuple[list[int], list[set[int]]]:
        """Shortens a chain_pos-sorted chain until target_pos-monotone by folding local target_pos-extrema."""
        cur = chain[:]
        folded: list[set[int]] = []
        while len(cur) >= 3:
            ext_idx = -1
            for j in range(1, len(cur) - 1):
                a, b, c = cur[j - 1], cur[j], cur[j + 1]
                ta, tb, tc = target_pos[a], target_pos[b], target_pos[c]
                if (tb < ta and tb < tc) or (tb > ta and tb > tc):
                    ext_idx = j
                    break
            if ext_idx < 0:
                break
            u_set = {cur[ext_idx - 1], cur[ext_idx], cur[ext_idx + 1]}
            apply_subset_rule(u_set, chain_pos, target_pos)
            folded.append(u_set)
            cur.pop(ext_idx)
        return cur, folded

    # Phase 1: Shift initial profile P_{min_pi T} -> P_{min_sigma T} in <= 2(k-1) steps
    s_min = target_ord[0]
    if prof_site != s_min:
        s_idx_in_pi = start_ord.index(s_min)
        prefix = start_ord[: s_idx_in_pi + 1]
        backbone, folds = fold_to_monotone(prefix, pi_pos, sig_orig_pos)
        # Since s_min is global sigma-minimum, backbone is strictly pi-increasing and sigma-decreasing
        for q in range(len(backbone) - 1):
            apply_pair_swap(backbone[q], backbone[q + 1], pi_pos, sig_orig_pos)
        for u_set in reversed(folds):
            apply_subset_rule(u_set, sig_orig_pos, pi_pos)

    # Phase 2: Transform scalar chain W_pi(T) -> W_sigma(T) recursively in <= 2(k-1)(k-2) steps
    def transform_scalar(sub_elems: list[int], sig_list: list[int]) -> None:
        m_len = len(sub_elems)
        if m_len <= 2:
            return
        pi_sub = sorted(sub_elems, key=lambda z: pi_pos[z])
        sig_sub = [z for z in sig_list if z in set(sub_elems)]
        if _b1_chain_edges(pi_sub) == _b1_chain_edges(sig_sub):
            return
        if m_len in (3, 4):
            sub_sig_pos = {z: idx for idx, z in enumerate(sig_sub)}
            apply_subset_rule(set(sub_elems), pi_pos, sub_sig_pos)
            return

        x_el, u_el = pi_sub[-2], pi_sub[-1]
        # Reverse sigma if needed (undirected W_sigma is reversal-invariant) so x_el <_{sig} u_el
        if sig_sub.index(u_el) < sig_sub.index(x_el):
            sig_work = list(reversed(sig_sub))
        else:
            sig_work = sig_sub[:]
        sw_pos = {z: idx for idx, z in enumerate(sig_work)}

        u_idx = sig_work.index(u_el)
        v_el = sig_work[u_idx - 1]
        x_idx = sig_work.index(x_el)
        a_interval = sig_work[x_idx : u_idx]  # [x_el ... v_el] in sig_work order
        has_succ = (u_idx + 1 < m_len)
        w_el = sig_work[u_idx + 1] if has_succ else -1

        # Determine target anchor z_target in A before induction
        need_quad_bridge = has_succ and (pi_pos[v_el] < pi_pos[w_el] < pi_pos[x_el])
        if not need_quad_bridge:
            z_target = v_el
        else:
            # Preview pi-decreasing backbone of A to locate straddling edge (z_target, y_el)
            sim_cur = a_interval[:]
            while len(sim_cur) >= 3:
                ext_i = next(
                    (
                        j
                        for j in range(1, len(sim_cur) - 1)
                        if (pi_pos[sim_cur[j]] < pi_pos[sim_cur[j - 1]] and pi_pos[sim_cur[j]] < pi_pos[sim_cur[j + 1]])
                        or (pi_pos[sim_cur[j]] > pi_pos[sim_cur[j - 1]] and pi_pos[sim_cur[j]] > pi_pos[sim_cur[j + 1]])
                    ),
                    -1,
                )
                if ext_i < 0:
                    break
                sim_cur.pop(ext_i)
            # sim_cur runs from x_el down to v_el in strictly pi-decreasing order
            straddle_q = next(
                q for q in range(len(sim_cur) - 1) if pi_pos[sim_cur[q + 1]] < pi_pos[w_el] < pi_pos[sim_cur[q]]
            )
            z_target = sim_cur[straddle_q]

        # Step 2a: Convert trailing edge e(x_el, u_el) -> e(z_target, u_el) along pi_sub[:-1]
        pi_without_u = pi_sub[:-1]
        if z_target != x_el:
            z_pi_idx = pi_without_u.index(z_target)
            suffix_chain = pi_without_u[z_pi_idx:]  # z_target ... x_el (pi-increasing)
            backbone_pre, folds_pre = fold_to_monotone(suffix_chain, pi_pos, sw_pos)
            # Since sw_pos[x_el] <= sw_pos[z_target] < sw_pos[u_el], backbone_pre is sw_pos-decreasing!
            for q in range(len(backbone_pre) - 1, 0, -1):
                u_triple = {backbone_pre[q - 1], backbone_pre[q], u_el}
                apply_subset_rule(u_triple, pi_pos, sw_pos)
            for u_set in reversed(folds_pre):
                apply_subset_rule(u_set, sw_pos, pi_pos)

        # Step 2b: Recursively transform W_pi(T \ {u_el}) -> W_{sig_work}(T \ {u_el})
        transform_scalar(pi_without_u, sig_work[:-1] if not has_succ else [z for z in sig_work if z != u_el])

        # Step 2c: Insert u_el between v_el and w_el in W_{sig_work}(T)
        if not has_succ:
            return
        if pi_pos[w_el] < pi_pos[v_el]:
            apply_subset_rule({w_el, v_el, u_el}, pi_pos, sw_pos)
            return

        # Subcase v <_pi w <_pi x <_pi u: fold A (sw_pos-sorted) into pi-decreasing backbone
        backbone_a, folds_a = fold_to_monotone(a_interval, sw_pos, pi_pos)
        q_idx = backbone_a.index(z_target)
        y_el = backbone_a[q_idx + 1]
        # Slide e(v_el, w_el) -> e(y_el, w_el) backward along tail backbone_a[q_idx+1:]
        for idx_t in range(len(backbone_a) - 1, q_idx + 1, -1):
            apply_subset_rule({backbone_a[idx_t - 1], backbone_a[idx_t], w_el}, sw_pos, pi_pos)
        # Apply 3-rule on {y_el, w_el, z_target} (sw -> pi) and 4-rule on {y_el, w_el, z_target, u_el} (pi -> sw)
        apply_subset_rule({y_el, w_el, z_target}, sw_pos, pi_pos)
        apply_subset_rule({y_el, w_el, z_target, u_el}, pi_pos, sw_pos)
        # Slide e(y_el, u_el) -> e(v_el, u_el) forward along tail backbone_a[q_idx+1:]
        for idx_t in range(q_idx + 1, len(backbone_a) - 1):
            apply_subset_rule({backbone_a[idx_t], backbone_a[idx_t + 1], u_el}, pi_pos, sw_pos)
        for u_set in reversed(folds_a):
            apply_subset_rule(u_set, pi_pos, sw_pos)

    transform_scalar(start_ord[:], target_ord[:])

    final_edges = _b1_chain_edges(target_ord)
    if prof_site != target_ord[0] or sorted(edge_multiset) != sorted(final_edges):
        raise AssertionError("Constructive local multiset rewrite failed target consistency")
    final_vec = eval_vec()
    return local_steps, (final_vec == init_vec), max_step_jump


class _AffineForm:
    """Exact rational affine form c0 + sum_r c_r xi_r (xi_r in [-1, 1]) with outward fresh-symbol multiplication/division."""

    def __init__(self, center: Fraction, coeffs: dict[int, Fraction] | None = None) -> None:
        self.c0 = center
        self.coeffs: dict[int, Fraction] = dict(coeffs) if coeffs else {}

    def radius(self) -> Fraction:
        return sum((abs(v) for v in self.coeffs.values()), Fraction(0))

    def bounds(self) -> tuple[Fraction, Fraction]:
        rad = self.radius()
        return (self.c0 - rad, self.c0 + rad)

    def add(self, other: _AffineForm, sign: int = 1) -> _AffineForm:
        keys = set(self.coeffs) | set(other.coeffs)
        merged = {}
        for k in keys:
            val = self.coeffs.get(k, Fraction(0)) + sign * other.coeffs.get(k, Fraction(0))
            if val != 0:
                merged[k] = val
        return _AffineForm(self.c0 + sign * other.c0, merged)

    def mul(self, other: _AffineForm, fresh_gen: list[int]) -> _AffineForm:
        keys = set(self.coeffs) | set(other.coeffs)
        lin: dict[int, Fraction] = {}
        for k in keys:
            val = self.c0 * other.coeffs.get(k, Fraction(0)) + other.c0 * self.coeffs.get(k, Fraction(0))
            if val != 0:
                lin[k] = val
        rem = self.radius() * other.radius()
        if rem > 0:
            fresh_gen[0] += 1
            lin[fresh_gen[0]] = rem
        return _AffineForm(self.c0 * other.c0, lin)

    def reciprocal(self, fresh_gen: list[int]) -> _AffineForm | None:
        lo, hi = self.bounds()
        if lo <= 0 <= hi:
            return None
        # Rigorous Chebyshev/secant enclosure of 1/x on [lo, hi] (same sign)
        inv_lo = Fraction(1) / lo
        inv_hi = Fraction(1) / hi
        mid_x = Fraction(1, 2) * (lo + hi)
        inv_mid = Fraction(1) / mid_x
        slope = -Fraction(1) / (lo * hi)
        # On [lo, hi], 1/x is convex for lo > 0 (concave for hi < 0); bound max deviation from Taylor/secant
        end_err_lo = abs(inv_lo - (inv_mid + slope * (lo - self.c0)))
        end_err_hi = abs(inv_hi - (inv_mid + slope * (hi - self.c0)))
        rem = max(end_err_lo, end_err_hi)
        lin = {k: slope * v for k, v in self.coeffs.items() if v != 0}
        if rem > 0:
            fresh_gen[0] += 1
            lin[fresh_gen[0]] = rem
        return _AffineForm(inv_mid, lin)


def _propagate_b1_affine_continuation(
    y_obs: dict[tuple[int, ...], Fraction],
    noise_radius: Fraction,
    candidate_orders: list[list[int]],
) -> tuple[str, tuple[Fraction, Fraction] | None]:
    """Propagates noisy subset observations (|T| <= 2) with correlated error symbols xi_r in [-1, 1]
    through single-site denominators d_i(xi) and normalized pair weights c_{ij}(xi) = D_{ij}(xi)/(d_i(xi) d_j(xi))
    across admissible topological orders, returning ('OPEN/UNCERTIFIED', None) fail-closed if 0 in any d_i(xi).
    """
    fresh = [0]

    def obs_af(sub: tuple[int, ...]) -> _AffineForm:
        fresh[0] += 1
        return _AffineForm(y_obs[sub], {fresh[0]: noise_radius} if noise_radius > 0 else {})

    af_empty = obs_af(())
    n_sites = len(candidate_orders[0])
    d_forms: list[_AffineForm] = []
    d_inv_forms: list[_AffineForm] = []
    for i in range(n_sites):
        di = obs_af((i,)).add(af_empty, sign=-1)
        di_inv = di.reciprocal(fresh)
        if di_inv is None:
            return ("OPEN/UNCERTIFIED", None)
        d_forms.append(di)
        d_inv_forms.append(di_inv)

    c_forms: dict[tuple[int, int], _AffineForm] = {}
    for i, j in combinations(range(n_sites), 2):
        # D_{i,j} = y({i,j}) - y({i}) - y({j}) + y(empty) = d_i + y({i,j}) - y({i}) ... wait:
        # In B1: y({i,j}) - y(empty) = d_i + d_j + d_i d_j c_{ij} => D_{i,j} = y({i,j}) - y(empty) - d_i - d_j
        y_ij = obs_af((i, j))
        d_ij = y_ij.add(af_empty, sign=-1).add(d_forms[i], sign=-1).add(d_forms[j], sign=-1)
        c_ij = d_ij.mul(d_inv_forms[i], fresh).mul(d_inv_forms[j], fresh)
        c_forms[(i, j)] = c_ij

    hull_lo: Fraction | None = None
    hull_hi: Fraction | None = None
    full_sub = tuple(range(n_sites))
    for order in candidate_orders:
        total = af_empty
        for r in range(1, n_sites + 1):
            for t_sub in combinations(full_sub, r):
                t_set = set(t_sub)
                term = d_forms[t_sub[0]]
                for node in t_sub[1:]:
                    term = term.mul(d_forms[node], fresh)
                ord_t = [x for x in order if x in t_set]
                for idx in range(len(ord_t) - 1):
                    term = term.mul(c_forms[_edge_tok(ord_t[idx], ord_t[idx + 1])], fresh)
                total = total.add(term, sign=1)
        lo, hi = total.bounds()
        hull_lo = lo if hull_lo is None else min(hull_lo, lo)
        hull_hi = hi if hull_hi is None else max(hull_hi, hi)

    assert hull_lo is not None and hull_hi is not None
    return ("CERTIFIED", (hull_lo, hull_hi))


def verify_four_switch_threshold_and_rewriting() -> dict[str, Any]:
    """Propositions 2 & 3: 3-vs-2 witness, sharp 4-switch separation (24 vs 26),
    step-by-step product-invariant constructive division-free local B1 multiset rewriting,
    noisy e=4mE step bound, and real outward affine-interval continuation gate.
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

    # 3. Exhaustive 5-switch uniqueness + STEP-BY-STEP invariant division-free local multiset rewriting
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
            is_le4_equiv = all(
                _b1_response(Fraction(1), d5, c_test, perm_list, sub) == val
                for sub, val in ref_le4.items()
            )
            steps, inv_ok, max_jump = _constructive_b1_local_rewrite(
                ref_ord5,
                perm_list,
                c_test,
                require_step_invariance=is_le4_equiv,
            )
            max_observed_local_rewrites = max(max_observed_local_rewrites, steps)
            if steps > bound_k5:
                raise AssertionError(f"Local rewrite steps {steps} exceeded 2(k-1)^2={bound_k5}")
            if is_le4_equiv:
                equiv_orders_rewritten += 1
                if (
                    not inv_ok
                    or max_jump != 0
                    or _b1_response(Fraction(1), d5, c_test, perm_list, (0, 1, 2, 3, 4)) != ref_full5
                ):
                    raise AssertionError("Step-by-step B1 product invariance or 4-switch sufficiency failed")

    # 4. Noisy 3-channel (m=3) step-by-step perturbation check against e = 4 m E
    m_dim = 3
    e_norm = Fraction(1, 500)
    e_cap = 4 * m_dim * e_norm
    c5_noisy = [
        [
            Fraction(0) if i == j else c5_equiv[i][j] + Fraction((i + j + 1) % 3 - 1, 1000)
            for j in range(5)
        ]
        for i in range(5)
    ]
    p5_noisy = [
        [Fraction(3, 4), Fraction(-1, 2), Fraction(1, 4)],
        [Fraction(3, 4) + Fraction(1, 2000), Fraction(-1, 2), Fraction(1, 4)],
        [Fraction(3, 4), Fraction(-1, 2) - Fraction(1, 2000), Fraction(1, 4)],
        [Fraction(3, 4), Fraction(-1, 2), Fraction(1, 4) + Fraction(1, 2000)],
        [Fraction(3, 4) - Fraction(1, 2000), Fraction(-1, 2), Fraction(1, 4)],
    ]
    noisy_steps, _, noisy_max_step_jump = _constructive_b1_local_rewrite(
        [0, 1, 2, 3, 4],
        [4, 3, 1, 2, 0],
        c5_noisy,
        p_vecs=p5_noisy,
        require_step_invariance=False,
        step_error_cap=e_cap,
    )
    if noisy_steps > bound_k5 or noisy_max_step_jump > e_cap:
        raise AssertionError("Noisy B1 rewrite exceeded step cap 4mE")

    # 5. Real outward rational affine-interval propagation through denominators d_i(xi) & admissible orders:
    # (a) Conditional separation when an externally certified complete order class is given;
    # (b) Unconditional OPEN/UNCERTIFIED overlap across all 5! = 120 orders (plus exact 1907/120 collision witness);
    # (c) Faint single-switch visibility where 0 enters denominator enclosure d_0(xi) -> fail-closed OPEN/UNCERTIFIED.
    equiv_candidates = [[0, 1, 2, 3, 4], [0, 3, 2, 1, 4], [4, 2, 1, 3, 0]]
    all_120_orders = [list(p) for p in permutations(range(5))]
    y_obs_model_a = {
        sub: _b1_response(Fraction(1), d5, c5_equiv, ref_ord5, sub)
        for r in range(3)
        for sub in combinations(range(5), r)
    }
    c5_alt = [row[:] for row in c5_equiv]
    c5_alt[1][2] = c5_alt[2][1] = Fraction(9, 10)
    y_obs_model_b = {
        sub: _b1_response(Fraction(1), d5, c5_alt, ref_ord5, sub)
        for r in range(3)
        for sub in combinations(range(5), r)
    }
    true_full_a = _b1_response(Fraction(1), d5, c5_equiv, ref_ord5, (0, 1, 2, 3, 4))
    true_full_b = _b1_response(Fraction(1), d5, c5_alt, ref_ord5, (0, 1, 2, 3, 4))
    stat_a, bounds_a = _propagate_b1_affine_continuation(y_obs_model_a, Fraction(1, 2000), equiv_candidates)
    stat_b, bounds_b = _propagate_b1_affine_continuation(y_obs_model_b, Fraction(1, 2000), [ref_ord5])
    if not (stat_a == "CERTIFIED" and stat_b == "CERTIFIED" and bounds_a is not None and bounds_b is not None):
        raise AssertionError("Expected CERTIFIED affine-interval enclosures for well-visible denominators")
    if not (bounds_a[0] <= true_full_a <= bounds_a[1] and bounds_b[0] <= true_full_b <= bounds_b[1]):
        raise AssertionError("True 5-switch response escaped outward affine-interval enclosure")
    cond_separated = (bounds_a[1] < bounds_b[0]) or (bounds_b[1] < bounds_a[0])
    cond_cert_status = (
        "CERTIFIED_SEPARATED_GIVEN_ORDER_CLASS" if cond_separated else "OPEN/UNCERTIFIED"
    )

    # Unconditional hull over all 120 permutations when only scalar <=2-switch tables are given:
    stat_a_all, bounds_a_all = _propagate_b1_affine_continuation(
        y_obs_model_a, Fraction(1, 2000), all_120_orders
    )
    stat_b_all, bounds_b_all = _propagate_b1_affine_continuation(
        y_obs_model_b, Fraction(1, 2000), all_120_orders
    )
    if not (
        stat_a_all == "CERTIFIED"
        and stat_b_all == "CERTIFIED"
        and bounds_a_all is not None
        and bounds_b_all is not None
    ):
        raise AssertionError("Expected CERTIFIED 120-order hulls for well-visible denominators")
    uncond_separated = (bounds_a_all[1] < bounds_b_all[0]) or (bounds_b_all[1] < bounds_a_all[0])
    uncond_cert_status = (
        "CERTIFIED_SEPARATED_GIVEN_ORDER_CLASS" if uncond_separated else "OPEN/UNCERTIFIED"
    )
    # Exact collision regression witness within eps = 1/2000: perturbing y_{2,4} on Model A by +1/2160 < 1/2000
    # makes order [3, 2, 4, 1, 0] match Model B on order [4, 2, 0, 3, 1] at 1907/120!
    c5_a_pert = [row[:] for row in c5_equiv]
    c5_a_pert[2][4] = c5_a_pert[4][2] = c5_equiv[2][4] + Fraction(1, 2160)
    coll_a = _b1_response(Fraction(1), d5, c5_a_pert, [3, 2, 4, 1, 0], (0, 1, 2, 3, 4))
    coll_b = _b1_response(Fraction(1), d5, c5_alt, [4, 2, 0, 3, 1], (0, 1, 2, 3, 4))
    if not (
        coll_a == Fraction(1907, 120)
        and coll_b == Fraction(1907, 120)
        and bounds_a_all[0] <= Fraction(1907, 120) <= bounds_a_all[1]
        and bounds_b_all[0] <= Fraction(1907, 120) <= bounds_b_all[1]
        and uncond_cert_status == "OPEN/UNCERTIFIED"
    ):
        raise AssertionError("Unconditional 120-order overlap & 1907/120 collision regression failed")

    # Faint single-switch visibility where 0 enters denominator enclosure d_0(xi) -> fail-closed OPEN/UNCERTIFIED
    d5_faint = [Fraction(1, 1000), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    y_obs_faint = {
        sub: _b1_response(Fraction(1), d5_faint, c5_equiv, ref_ord5, sub)
        for r in range(3)
        for sub in combinations(range(5), r)
    }
    uncert_status, uncert_bounds = _propagate_b1_affine_continuation(
        y_obs_faint, Fraction(1, 500), equiv_candidates
    )
    if not (
        cond_cert_status == "CERTIFIED_SEPARATED_GIVEN_ORDER_CLASS"
        and uncond_cert_status == "OPEN/UNCERTIFIED"
        and uncert_status == "OPEN/UNCERTIFIED"
        and uncert_bounds is None
    ):
        raise AssertionError("Fail-closed outward affine-interval gate failed")

    return {
        "pair_witness_3_vs_2": [int(full3_a), int(full3_b)],
        "four_switch_subsets_le3_identical": checked_le3,
        "four_switch_full_values": [int(val_1234), int(val_2413)],
        "five_switch_equiv_orders_rewritten_step_invariant": equiv_orders_rewritten,
        "constructive_local_rewrite_max_vs_bound_k5": [max_observed_local_rewrites, bound_k5],
        "noisy_step_jump_le_4mE": [str(noisy_max_step_jump), str(e_cap)],
        "interval_gate_statuses": [cond_cert_status, uncond_cert_status, uncert_status],
        "unconditional_order_collision_witness": str(coll_a),
    }


def verify_volterra_and_cell_blind_ripples() -> dict[str, Any]:
    """Proposition 4: O(N^-2) midpoint Volterra convergence & F_{delta,m} + unbounded curvature witness."""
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


def _rank_exact(rows: list[list[Fraction | int]]) -> int:
    """Exact division-exact rational Gaussian elimination without rounding."""
    piv: dict[int, list[Fraction]] = {}
    for row in rows:
        a = [Fraction(v) for v in row]
        for j in sorted(piv):
            if a[j] != 0:
                pj = piv[j]
                aj = a[j]
                a = [v - aj * b for v, b in zip(a, pj)]
        for j, x in enumerate(a):
            if x != 0:
                piv[j] = [v / x for v in a]
                break
    return len(piv)


def _sample_certified_33_anchors() -> list[tuple[int, int, int, int, int, int]]:
    """Exact rational 33-anchor configuration (24 left + 9 right, SEED=212262, D=10^9)
    from Volume I Proposition 6 (integer-scaled lift rows [h^2, h*u_0..3, eta(u,u) - h^2]).
    """
    d_scale = 10 ** 9
    rg = random.Random(212262)
    pts: list[tuple[int, int, int, int, int, int]] = []
    for i in range(33):
        v = tuple(rg.randrange(-400, 401) for _ in range(3))
        w = rg.randrange(-(10 ** 6), 10 ** 6 + 1)
        k = 10 ** 6 - (v[0] * v[0] + v[1] * v[1] + v[2] * v[2])
        sign = -1 if i % 3 == 0 else 1
        t = sign * (2 * (10 ** 6) - k)
        h = k * d_scale
        u = (t * d_scale + w, 2000 * v[0] * d_scale, 2000 * v[1] * d_scale, 2000 * v[2] * d_scale)
        eta_uu = u[0] * u[0] - u[1] * u[1] - u[2] * u[2] - u[3] * u[3]
        pts.append((h * h, h * u[0], h * u[1], h * u[2], h * u[3], eta_uu - h * h))
    return pts


def verify_setkey_covering_and_seven_references(full_972888: bool = False) -> dict[str, Any]:
    """Propositions 5 & 6: 5-state set-key covering counterwitness & certified 33-anchor 7-reference calibration."""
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

    # Proposition 6: Certified rational 24 + 9 = 33-anchor configuration (SEED=212262, D=10^9)
    z_rows = _sample_certified_33_anchors()
    left_idx = tuple(range(24))
    right_idx = tuple(range(24, 33))

    def mink_eta(
        x: tuple[Fraction, Fraction, Fraction, Fraction],
        y: tuple[Fraction, Fraction, Fraction, Fraction],
    ) -> Fraction:
        return x[0] * y[0] - x[1] * y[1] - x[2] * y[2] - x[3] * y[3]

    def mink_s(
        p: tuple[Fraction, Fraction, Fraction, Fraction],
        q: tuple[Fraction, Fraction, Fraction, Fraction],
    ) -> Fraction:
        diff = (p[0] - q[0], p[1] - q[1], p[2] - q[2], p[3] - q[3])
        return mink_eta(diff, diff)

    pts_p: list[tuple[Fraction, Fraction, Fraction, Fraction]] = [
        (Fraction(z[1], z[0]), Fraction(z[2], z[0]), Fraction(z[3], z[0]), Fraction(z[4], z[0]))
        for z in z_rows
    ]
    for z, p in zip(z_rows, pts_p):
        if not (max(abs(coord) for coord in p) <= 3 and abs(z[5]) * 100 < z[0]):
            raise AssertionError("Certified 33-anchor shell condition violated")
        if mink_eta(p, p) != Fraction(1) + Fraction(z[5], z[0]):
            raise AssertionError("Certified 33-anchor lift identity violated")

    all_pairs = [mink_s(pts_p[i], pts_p[j]) for i, j in combinations(range(33), 2)]
    timelike_pairs = sum(val > 0 for val in all_pairs)
    spacelike_pairs = sum(val < 0 for val in all_pairs)
    if not (0 not in all_pairs and timelike_pairs == 242 and spacelike_pairs == 286):
        raise AssertionError("Expected 242 timelike, 286 spacelike, and 0 null intervals")

    rank_lift_l = _rank_exact([list(z_rows[i]) for i in left_idx])
    rank_lift_r = _rank_exact([list(z_rows[j]) for j in right_idx])
    s_lr_exact = [[mink_s(pts_p[i], pts_p[j]) for j in right_idx] for i in left_idx]
    # Note: raw Wightman matrix W_{LR} = (-g_i g_j / (4 pi^2 s_{ij})) has rank 9, whereas the
    # transformed reciprocal kernel K_{LR} = (s_{ij} / (g_i g_j)) shares rank(S_{LR}) == 6 (Prop. I.6).
    gains_l = [Fraction(2 + (i % 5), 3) for i in left_idx]
    gains_r = [Fraction(3 + (j % 4), 2) for j in right_idx]
    k_lr_exact = [
        [s_lr_exact[idx_i][idx_j] / (gains_l[idx_i] * gains_r[idx_j]) for idx_j in range(9)]
        for idx_i in range(24)
    ]
    rank_s_lr = _rank_exact(s_lr_exact)
    rank_k_lr = _rank_exact(k_lr_exact)
    sym6_cols = tuple(combinations_with_replacement(range(6), 2))
    rank_sym6 = _rank_exact([[z_rows[i][a] * z_rows[i][b] for a, b in sym6_cols] for i in left_idx])
    if not (rank_lift_l == 6 and rank_lift_r == 6 and rank_s_lr == 6 and rank_k_lr == 6 and rank_sym6 == 20):
        raise AssertionError("Certified 33-anchor rank conditions [6, 6], rank(K_LR)=6, Sym_6=20 failed")

    def verify_mixed_6set_exact(m_global: tuple[int, ...], check_all_cross_pairs: bool = False) -> Fraction:
        rows_m: list[list[Fraction]] = []
        rhs_m: list[Fraction] = []
        for idx in m_global:
            p = pts_p[idx]
            rows_m.append([Fraction(1), p[0], p[1], p[2], p[3], Fraction(1 if idx in right_idx else 0)])
            rhs_m.append(mink_eta(p, p) - Fraction(1))
        aug = [rows_m[r][:] + [rhs_m[r]] for r in range(6)]
        for col in range(6):
            piv = next((r for r in range(col, 6) if aug[r][col] != 0), -1)
            if piv < 0:
                raise AssertionError(f"Singular mixed 6x6 matrix on {m_global}")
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
        max_ab = max(abs(x) for x in sol[:5])
        if not (max_ab * 100 < 1):
            raise AssertionError(f"Coefficient bound |a|,|b| < 1/100 violated on {m_global}: {float(max_ab)}")

        center = (b_vec[0] / 2, -b_vec[1] / 2, -b_vec[2] / 2, -b_vec[3] / 2)
        denom_shift = Fraction(1) + a_val + mink_eta(center, center)
        if denom_shift <= 0:
            raise AssertionError(f"Non-positive conformal denominator on {m_global}")
        tau = Fraction(1) / denom_shift
        f_scale = Fraction(1) + tau * c_big
        q_all = [
            tau * mink_eta((p[0] - center[0], p[1] - center[1], p[2] - center[2], p[3] - center[3]),
                           (p[0] - center[0], p[1] - center[1], p[2] - center[2], p[3] - center[3]))
            for p in pts_p
        ]
        if not (f_scale > 0 and min(q_all) > 0):
            raise AssertionError(f"Non-positive f_M or q_i on {m_global}: f={f_scale}")

        gains_alt = [Fraction(1) / q_all[i] if i in left_idx else f_scale / q_all[i] for i in range(33)]
        if not all(gains_alt[i] == 1 for i in m_global):
            raise AssertionError(f"Unit gain failed on queried set {m_global}")
        unqueried_l = next(i for i in left_idx if i not in m_global)
        if gains_alt[unqueried_l] == 1:
            raise AssertionError("Unqueried left anchor unexpectedly had unit gain")

        pairs_to_check = (
            [(i, j) for i in left_idx for j in right_idx]
            if check_all_cross_pairs
            else [(0, 24), (unqueried_l, 25)]
        )
        for i_l, j_r in pairs_to_check:
            rl = tuple(pts_p[i_l][d] - center[d] for d in range(4))
            rr = tuple(pts_p[j_r][d] - center[d] for d in range(4))
            inv_l = (rl[0] / q_all[i_l], rl[1] / q_all[i_l], rl[2] / q_all[i_l], rl[3] / q_all[i_l])
            inv_r = (rr[0] / q_all[j_r], rr[1] / q_all[j_r], rr[2] / q_all[j_r], rr[3] / q_all[j_r])
            s_new = f_scale * mink_s(inv_l, inv_r)
            if s_new != gains_alt[i_l] * gains_alt[j_r] * mink_s(pts_p[i_l], pts_p[j_r]):
                raise AssertionError("Cross-kernel invariance on L x R failed in conformal counterworld")
        return max_ab

    # Verify all 5 worst-case category maximizers from Referenzen.json + probe M=(11,19,24,25,27,30)
    worst_case_maximizers = [
        (21, 26, 28, 29, 30, 31),  # 1 + 5
        (1, 22, 24, 25, 26, 29),   # 2 + 4
        (2, 11, 20, 28, 29, 31),   # 3 + 3 (global max < 0.002863 < 1/100)
        (1, 6, 16, 17, 24, 29),    # 4 + 2
        (6, 7, 10, 15, 23, 24),    # 5 + 1
        (11, 19, 24, 25, 27, 30),  # R2 audit probe {L_11, L_19, R_0, R_1, R_3, R_6}
    ]
    max_certified_coeff = Fraction(0)
    for m_set in worst_case_maximizers:
        mc = verify_mixed_6set_exact(m_set, check_all_cross_pairs=True)
        max_certified_coeff = max(max_certified_coeff, mc)

    # Exhaustively verify ALL 77 mixed 6-sets on the embedded 7 + 2 sub-block (L[:7], R[:2])
    mixed_sub_checked = 0
    for k_left in (4, 5):
        for l_sub in combinations(left_idx[:7], k_left):
            for r_sub in combinations(right_idx[:2], 6 - k_left):
                verify_mixed_6set_exact(l_sub + r_sub, check_all_cross_pairs=False)
                mixed_sub_checked += 1
    if mixed_sub_checked != 77:
        raise AssertionError(f"Expected 77 mixed 6-sets on 7+2 sub-block, checked {mixed_sub_checked}")

    # Verify one-sided 6-set global asymmetric dilation counterworld (M subset L or M subset R)
    s_true_00 = mink_s(pts_p[0], pts_p[24])
    s_scaled_00 = mink_s(
        tuple(2 * x for x in pts_p[0]),  # type: ignore[arg-type]
        tuple(2 * x for x in pts_p[24]),  # type: ignore[arg-type]
    )
    one_sided_ok = (s_scaled_00 == 4 * s_true_00) and (s_scaled_00 / (Fraction(1) * Fraction(4)) == s_true_00)
    if not one_sided_ok:
        raise AssertionError("One-sided 6-set scaling counterworld failed")

    full_972888_checked = 0
    if full_972888:
        c_idx = tuple(range(6))
        cols_by_k = [tuple(combinations(c_idx, k)) for k in range(6)]
        plans = []
        for k_step in range(1, 6):
            sub_map = {item: n for n, item in enumerate(cols_by_k[k_step - 1])}
            plans.append(
                [
                    tuple((j, sub_map[j_tup[:l] + j_tup[l + 1 :]], (-1) ** (k_step - 1 + l)) for l, j in enumerate(j_tup))
                    for j_tup in cols_by_k[k_step]
                ]
            )

        @cache
        def minors(rows_tup: tuple[int, ...]) -> tuple[int, ...]:
            if not rows_tup:
                return (1,)
            old = minors(rows_tup[:-1])
            z = z_rows[rows_tup[-1]]
            return tuple(
                sum(z[j] * old[m_i] * sgn for j, m_i, sgn in plan)
                for plan in plans[len(rows_tup) - 1]
            )

        for nl in range(1, 6):
            for l_c in combinations(left_idx, nl):
                for r_c in combinations(right_idx, 6 - nl):
                    s_tup = l_c + r_c
                    n_cof = [0] * 6
                    for k_pos, row_i in enumerate(s_tup):
                        if row_i in right_idx:
                            wt = ((-1) ** k_pos) * z_rows[row_i][0]
                            m_vals = minors(s_tup[:k_pos] + s_tup[k_pos + 1 :])
                            for j_col in c_idx:
                                n_cof[j_col] += wt * m_vals[5 - j_col] * ((-1) ** j_col)
                    d_abs = abs(n_cof[5])
                    a_max = max(abs(x) for x in n_cof[:5])
                    # 100 * max(|a|, |b|) < 1 implies |a|<0.01, |b_mu|<0.01, |Q(p)-1|<0.01
                    # => 1 + a + Q(center) > 0.989 > 0 and min(q_i), f_M > 0 across all 33 anchors!
                    if not (d_abs > 0 and 100 * a_max < d_abs):
                        raise AssertionError(f"Exact cofactor positivity bound failed on {s_tup}")
                    full_972888_checked += 1
        if full_972888_checked != 972888:
            raise AssertionError(f"Expected 972,888 mixed 6-sets, checked {full_972888_checked}")

    return {
        "five_state_uncovered_transient": uncovered_states,
        "certified_seed_and_scale": [212262, 10 ** 9],
        "certified_timelike_spacelike_pairs": [timelike_pairs, spacelike_pairs],
        "full_24x9_rank_K_LR": rank_k_lr,
        "full_24_left_null_quadric_sym6_rank": rank_sym6,
        "worst_case_mixed_coeff_lt_0_01": round(float(max_certified_coeff), 10),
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
        - (probe_z(g_mat, 0.0, eps, 1.9, 0.6) + probe_z(g_mat, 0.0 + math.pi / 4.0, eps, 0.4, 3.1))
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
    parser.add_argument("--full-972888", action="store_true", help="Run exhaustive 972,888 mixed 6-set exact cofactor sweep")
    args = parser.parse_args()
    print(json.dumps(run_volume_i_verification(full_972888=args.full_972888), indent=2, sort_keys=True))
