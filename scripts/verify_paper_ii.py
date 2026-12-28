"""Deterministic verification suite for Naturalistic Mathematics II: Fields, Light, and the Quantum Threshold (v1.1).

Verifies finite-dimensional and numerical witnesses across Propositions 1-8 using exclusively
the Python standard library:
- Prop. 1(a)-(c): von Mangoldt cyclic-clock quotient n/R(n), contiguous query count n-R(n),
  primitive-chord product |Phi_n(1)|^2, 4-quadrature pulse-arrival worst-case perturbation margin
  (L=8, eps=1/32), and Moore partition-refinement minimization of the 60-state (12,5) pointer
  automaton (3 states over {A,B} vs. 15 states over {A,B,Y}).
- Prop. 2(a)-(c): 4-ring 4x4 Gauss-Jordan arrival profile vs. closed form u(q), v(q), critical
  absorption q_c, 3D isometric embedding coordinates, stationary holding power (0 vs. 9 ln 2)
  with passive reversed-bias equilibrium bath cross-ratio invariance, 12-edge identity 2P-60=D-U, 16-vertex
  rook graph K_4 box K_4, explicit K_{3,4} subset K_7 + K_7 graph counterwitness, and distance-2
  overlapping 6-stars on the 6-regular 5x5 triangular torus.
- Prop. 3(a)-(b): Classical complex random-field visibility-coincidence bound V^2 <= g_{AB}^{(2)}(0),
  empty-wave + binary-token witness, 3-mode GHZ +/-1 parity impossibility, and two-qubit
  Bell-CHSH saturation 2*sqrt(2).
- Prop. 4(b): Uniform single-quadrature Sheppard witness vs. lossless displaced Fock parity.
- Prop. 5(a)-(c): Two-sided Fréchet/quantum-effect Eberhard bound |S| <= 2 (including the
  oriented effect-table lower bound -2 + 4(1-a)(1-b) on [1/2,1]^2 across the 5 triangulation
  vertices and equality on the flipped PR effect table along a^{-1}+b^{-1}=3), adaptive
  analytical r_*(a,b) violation check above the hyperbola (including near-boundary (0.67, 0.67)),
  strong-squeezing collapse <= 3/d(r), and effective Fock-parity eigenvalues.
- Prop. 6 & Prop. 7: Incommensurable semigroup S_{1,sqrt(2)}, 3x3 M=2 beam-splitter matrix
  exponential (bosonic c_2=2 HOM dip vs. Pauli c_2=0 and truncated N_max=2), dark-count
  antibunching & HOM sign persistence (plus one-arm eta_A=0, d_A>0 formula evaluation), Cauchy
  rational bracketing with non-additive negative control, and 2x2 density-matrix relative entropy
  D(rho_tilde(vartheta, lambda) || rho_beta) across dephasing lambda in [0, 1].
- Prop. 8(a)-(b): Complete 5-row Table 3 three-ensemble UV entropy chain (plus high-N adaptive
  canonical solver check at N=100,000) and N_cut=48 vs. N_cut=64 displaced-thermal Helstrom
  discrimination with monotonically sound trace-norm (< 1e-10) and decision-error (< 1e-12)
  truncation certificates and independent zero-temperature Jacobi cross-check.
"""

from __future__ import annotations

import cmath
import math
from decimal import Decimal, localcontext
from itertools import combinations, product
from typing import Any


def _lcm(a: int, b: int) -> int:
    return (a * b) // math.gcd(a, b) if (a and b) else 0


def proper_divisor_lcm(n: int) -> int:
    acc = 1
    for d in range(1, n):
        if n % d == 0:
            acc = _lcm(acc, d)
    return acc


def _moore_minimize_dfa(
    num_states: int,
    outputs: list[int],
    transitions: dict[str, list[int]],
) -> int:
    """Exact Moore partition-refinement DFA state minimization."""
    alphabet = sorted(transitions.keys())
    classes = list(outputs)
    while True:
        sigs: dict[tuple[int, ...], int] = {}
        new_classes = [0] * num_states
        for s in range(num_states):
            sig = (classes[s], *(classes[transitions[ch][s]] for ch in alphabet))
            if sig not in sigs:
                sigs[sig] = len(sigs)
            new_classes[s] = sigs[sig]
        if len(sigs) == len(set(classes)):
            return len(sigs)
        classes = new_classes


def verify_clocks_and_rook_counterwitness() -> dict[str, Any]:
    """Propositions 1 & 2: von Mangoldt quotient, chord product, 4-quadrature pulse margin,
    (12,5) Moore automaton, 4-ring Hilbert embedding, holding power, K_4 box K_4,
    explicit K_{3,4} subset K_7 + K_7 graph check, and 5x5 triangular torus 6-stars.
    """
    prime_power_checks = {}
    composite_checks = {}
    max_chord_err = 0.0
    for n in range(2, 37):
        r_n = proper_divisor_lcm(n)
        ratio = n // r_n
        # Check contiguous sequential binary contact readings m_min = n - R(n)
        m_seq = n - r_n
        # Unflashed interval of length n - m_seq = R(n) has pairwise distinct residues mod R(n),
        # whereas m_seq - 1 leaves n - (m_seq - 1) = R(n) + 1 > R(n) with a pigeonhole collision!
        if m_seq > 0:
            unflashed_ok = len({(-t) % r_n for t in range(m_seq, n)}) == (n - m_seq)
            collision_below = len({(-t) % r_n for t in range(m_seq - 1, n)}) < (n - (m_seq - 1))
            if not (unflashed_ok and collision_below):
                raise AssertionError(f"Sequential contact reading threshold failed at n={n}")
        # Primitive-chord thin-sheet product prod_{gcd(k,n)=1} 2*(1 - cos(2*pi*k/n)) == (n/R(n))^2
        chord_prod = 1.0
        for k in range(1, n):
            if math.gcd(k, n) == 1:
                chord_prod *= 2.0 * (1.0 - math.cos(2.0 * math.pi * k / n))
        max_chord_err = max(max_chord_err, abs(chord_prod - float(ratio * ratio)))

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
    if max_chord_err > 1e-9:
        raise AssertionError(f"Primitive-chord thin-sheet product mismatch: {max_chord_err}")

    # Prop. 1(b): 4-quadrature pulse timing (L=8, eps=1/32) across all 16 hypercube noise corners
    l_width = 8
    eps = 1.0 / 32.0
    min_obs_margin = float("inf")
    for th0 in (0.0, 0.37, math.pi / 4.0, 1.13):
        exact_tau0 = [1.0 + math.cos(th0 - r * 0.5 * math.pi) for r in range(4)]
        v_neighbor = 1.0 - 1.0 / l_width
        exact_tau1 = [1.0 + v_neighbor * math.cos(th0 - r * 0.5 * math.pi) for r in range(4)]
        min_v0 = min(
            0.5 * math.hypot((exact_tau0[0] + s0 * eps) - (exact_tau0[2] + s2 * eps),
                             (exact_tau0[1] + s1 * eps) - (exact_tau0[3] + s3 * eps))
            for s0, s1, s2, s3 in product((-1.0, 1.0), repeat=4)
        )
        max_v1 = max(
            0.5 * math.hypot((exact_tau1[0] + s0 * eps) - (exact_tau1[2] + s2 * eps),
                             (exact_tau1[1] + s1 * eps) - (exact_tau1[3] + s3 * eps))
            for s0, s1, s2, s3 in product((-1.0, 1.0), repeat=4)
        )
        min_obs_margin = min(min_obs_margin, min_v0 - max_v1)
    analytic_margin_lb = (1.0 / l_width) - 2.0 * math.sqrt(2.0) * eps
    if min_obs_margin + 1e-15 < analytic_margin_lb or analytic_margin_lb <= 0.0366:
        raise AssertionError(f"Pulse quadrature margin violated: {min_obs_margin} vs {analytic_margin_lb}")

    # Prop. 1(c): (12,5) pointer Moore DFA minimization (3 states over {A,B}, 15 over {A,B,Y})
    states_60 = [(a, b) for a in range(12) for b in range(5)]
    idx_of = {st: idx for idx, st in enumerate(states_60)}
    outputs_60 = [1 if (a % 3 == 0) else 0 for a, _ in states_60]
    trans_a = [idx_of[((a + 1) % 12, b)] for a, b in states_60]
    trans_b = [idx_of[(a, (b + 1) % 5)] for a, b in states_60]
    trans_y = [idx_of[((a + b) % 12, b)] for a, b in states_60]
    dfa_ab_states = _moore_minimize_dfa(60, outputs_60, {"A": trans_a, "B": trans_b})
    dfa_aby_states = _moore_minimize_dfa(60, outputs_60, {"A": trans_a, "B": trans_b, "Y": trans_y})
    if (dfa_ab_states, dfa_aby_states) != (3, 15):
        raise AssertionError(f"Expected (3, 15) minimal states, got {(dfa_ab_states, dfa_aby_states)}")

    # Prop. 2(a): 4-ring 4x4 Gauss-Jordan arrival profile, critical absorption q_c, and 3D folded rhombus
    def ratio_vu(q_val: float) -> tuple[float, float, float]:
        s_val = 1.0 - q_val
        u_val = math.log2(2.0 / s_val - s_val)
        v_val = u_val + math.log2(1.0 / s_val)
        return u_val, v_val, v_val / u_val

    for q_chk in (0.10, 0.30):
        s_chk = 1.0 - q_chk
        # Solve (I_4 - (s/2)(S + S^{-1})) p = q * e_0 on Z_4 via 4x4 elimination
        aug4 = [
            [1.0 if i == j else (-0.5 * s_chk if ((i - j) % 4 in (1, 3)) else 0.0) for j in range(4)]
            + [q_chk if i == 0 else 0.0]
            for i in range(4)
        ]
        for c4 in range(4):
            piv4 = max(range(c4, 4), key=lambda r4: abs(aug4[r4][c4]))
            aug4[c4], aug4[piv4] = aug4[piv4], aug4[c4]
            for r4 in range(4):
                if r4 != c4:
                    fac4 = aug4[r4][c4] / aug4[c4][c4]
                    for k4 in range(c4, 5):
                        aug4[r4][k4] -= fac4 * aug4[c4][k4]
        p0 = [aug4[i][4] / aug4[i][i] for i in range(4)]
        u_mat = 0.5 * math.log2((p0[0] * p0[0]) / (p0[1] * p0[3]))
        v_mat = 0.5 * math.log2((p0[0] * p0[0]) / (p0[2] * p0[2]))
        u_cf, v_cf, _ = ratio_vu(q_chk)
        if max(abs(u_mat - u_cf), abs(v_mat - v_cf), abs(sum(p0) - 1.0)) > 1e-14:
            raise AssertionError("4-ring 4x4 matrix-inverse profile disagreed with closed form")

    q_lo, q_hi = 0.05, 0.45
    for _ in range(80):
        q_mid = 0.5 * (q_lo + q_hi)
        if ratio_vu(q_mid)[2] < math.sqrt(2.0):
            q_lo = q_mid
        else:
            q_hi = q_mid
    q_crit = 0.5 * (q_lo + q_hi)
    if abs(q_crit - 0.185406947315) > 1e-10:
        raise AssertionError(f"4-ring q_c mismatch: {q_crit}")
    u_sub, v_sub, r_sub = ratio_vu(0.10)
    h_3d = 0.5 * math.sqrt(u_sub * u_sub - 0.5 * v_sub * v_sub)
    pts_3d = [(0.5 * v_sub, 0.0, h_3d), (0.0, 0.5 * v_sub, -h_3d), (-0.5 * v_sub, 0.0, h_3d), (0.0, -0.5 * v_sub, -h_3d)]
    side_err = max(
        abs(math.dist(pts_3d[i], pts_3d[(i + 1) % 4]) - u_sub) for i in range(4)
    )
    diag_err = max(abs(math.dist(pts_3d[0], pts_3d[2]) - v_sub), abs(math.dist(pts_3d[1], pts_3d[3]) - v_sub))
    if not (r_sub < math.sqrt(2.0) < ratio_vu(0.30)[2] and max(side_err, diag_err) < 1e-15):
        raise AssertionError("4-ring 3D folded-rhombus embedding check failed")

    # Prop. 2(b): Holding power 0 vs 9 ln 2 and passive reversed-bias equilibrium bath cross-ratio invariance
    # (C(kap; gamma', h') == C(kap; gamma, h) for all kap > 0 iff gamma' == gamma and cosh(h') == cosh(h),
    # i.e. equilibrium contrast x_eq = tanh(h') satisfies |x_eq| == tanh(|h|))
    h_bias = math.log(2.0)
    x_contrast = 0.6
    j_eq = 1.0 * math.cosh(h_bias) * (x_contrast - math.tanh(h_bias))
    j_act = 1.0 * math.cosh(-h_bias) * (x_contrast - math.tanh(-h_bias))
    a_act = 2.5
    p_min_act = 2.0 * j_act * (math.atanh(x_contrast) - (-h_bias) + math.atanh(j_act / a_act))
    if abs(j_eq) > 1e-15 or abs(j_act - 1.5) > 1e-15 or abs(p_min_act - 9.0 * math.log(2.0)) > 1e-14:
        raise AssertionError("Holding-power witness mismatch")
    for kap in (0.4, 1.0, 2.7):
        # Explicit 2x2 inverse of (kap*I + L_bath) for +h (equilibrium x=+0.6) and -h (active x=+0.6)
        for sgn in (1.0, -1.0):
            hb = sgn * h_bias
            km, kp = math.exp(-hb), math.exp(hb)
            det_m = kap * (kap + km + kp)
            p_mat = [[kap * (kap + kp) / det_m, kap * km / det_m], [kap * kp / det_m, kap * (kap + km) / det_m]]
            cr = (p_mat[0][0] * p_mat[1][1]) / (p_mat[0][1] * p_mat[1][0])
            if abs(cr - (1.0 + 2.0 * kap * math.cosh(h_bias) + kap * kap)) > 1e-14:
                raise AssertionError("2x2 passive first-arrival cross-ratio mismatch")
        # Confirm non-matching contrast (e.g. h=0 vs equilibrium x=0.6 at same gamma=1) differs:
        if abs((1.0 + 2.0 * kap * 1.0 + kap * kap) - (1.0 + 2.0 * kap * math.cosh(h_bias) + kap * kap)) < 0.1:
            raise AssertionError("Unmatched equilibrium contrast unexpectedly coincided with C(kap)")

    # Prop. 2(c): 16-vertex rook graph K_4 box K_4 counterwitness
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

    # Prop. 2(c): Genuine graph verification of K_{3,4} subset K_7 + K_7 (14 vertices, 6-regular)
    k7_two_adj = {
        u: ({v for v in range(7) if v != u} if u < 7 else {v for v in range(7, 14) if v != u})
        for u in range(14)
    }
    if {len(k7_two_adj[u]) for u in range(14)} != {6}:
        raise AssertionError("K_7 + K_7 must be 6-regular")
    if not ({0} | k7_two_adj[0]).isdisjoint({7} | k7_two_adj[7]):
        raise AssertionError("K_7 + K_7 must admit disjoint closed 1-balls")
    k34_active_edges = [(u, v) for u in (0, 1, 2) for v in (3, 4, 5, 6)]
    s_k34 = [
        sum(1 for e2 in k34_active_edges if e2 != e1 and (e2[0] in e1 or e2[1] in e1))
        for e1 in k34_active_edges
    ]
    p_k34 = sum(s_k34) // 2
    u_k34 = sum(max(0, 5 - sv) for sv in s_k34)
    d_k34 = sum(max(0, sv - 5) for sv in s_k34)
    active_deg_k34 = sorted(
        sum(1 for e in k34_active_edges if u in e) for u in range(7)
    )
    hub_common_in_k7 = len(k7_two_adj[0] & k7_two_adj[1])
    if not (
        len(k34_active_edges) == 12
        and set(s_k34) == {5}
        and 2 * p_k34 - 60 == d_k34 - u_k34
        and (p_k34, u_k34, d_k34) == (30, 0, 0)
        and active_deg_k34 == [3, 3, 3, 3, 4, 4, 4]
        and hub_common_in_k7 == 5
    ):
        raise AssertionError("Explicit K_{3,4} subset K_7 + K_7 counterwitness verification failed")

    # Also verify 2P - 60 == D - U and distance-2 overlapping 6-stars on 5x5 triangular torus
    tri_verts = [(i, j) for i in range(5) for j in range(5)]
    tri_offs = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1))
    tri_adj = {
        u: {((u[0] + dx) % 5, (u[1] + dy) % 5) for dx, dy in tri_offs}
        for u in tri_verts
    }
    tri_max_common = max(
        len(tri_adj[u] & tri_adj[v]) for u, v in combinations(tri_verts, 2)
    )
    # Disjoint closed balls at (0,0) and (2,3):
    b00 = {(0, 0)} | tri_adj[(0, 0)]
    b23 = {(2, 3)} | tri_adj[(2, 3)]
    # Distance-2 pair (0,0) and (2,0) sharing s = 1 common neighbor (1,0):
    u_d2, v_d2 = (0, 0), (2, 0)
    s_shared = len(tri_adj[u_d2] & tri_adj[v_d2])
    edges_d2 = sorted(
        {tuple(sorted((u_d2, w))) for w in tri_adj[u_d2]}
        | {tuple(sorted((v_d2, w))) for w in tri_adj[v_d2]}
    )
    s_vals_d2 = [
        sum(1 for e2 in edges_d2 if e2 != e1 and (e2[0] in e1 or e2[1] in e1))
        for e1 in edges_d2
    ]
    p_d2 = sum(s_vals_d2) // 2
    u_def_d2 = sum(max(0, 5 - sv) for sv in s_vals_d2)
    d_exc_d2 = sum(max(0, sv - 5) for sv in s_vals_d2)
    if not (
        tri_max_common == 2
        and b00.isdisjoint(b23)
        and u_d2 not in tri_adj[v_d2]
        and s_shared in (1, 2)
        and 2 * p_d2 - 60 == d_exc_d2 - u_def_d2
        and (p_d2, d_exc_d2, u_def_d2) == (30 + s_shared, 2 * s_shared, 0)
    ):
        raise AssertionError("5x5 triangular torus 6-star & distance-2 check failed")

    return {
        "prime_power_ratios_up_to_36": len(prime_power_checks),
        "mixed_composite_unit_ratios_up_to_36": len(composite_checks),
        "max_primitive_chord_product_error": round(max_chord_err, 14),
        "pulse_l8_quadrature_worst_case_margin": round(min_obs_margin, 6),
        "pointer_12x5_minimal_dfa_states": [dfa_ab_states, dfa_aby_states],
        "four_ring_critical_absorption_qc": round(q_crit, 10),
        "holding_power_ratio_over_ln2": round(p_min_act / math.log(2.0), 10),
        "rook_graph_degree": 6,
        "rook_graph_common_neighbors_max": max(common_counts),
        "rook_graph_disjoint_closed_ball_pairs": len(disjoint_pairs),
        "k34_in_k7_disjoint_union_verified": True,
        "triangular_5x5_torus_dist2_shared_leaves": s_shared,
    }


def verify_token_ghz_and_wigner_barrier() -> dict[str, Any]:
    """Propositions 3 & 4: Classical V^2 <= g_{AB}^{(2)}(0), empty-wave + token witness,
    3-mode GHZ contradiction, 2-qubit CHSH 2*sqrt(2), and uniform Sheppard witness vs parity.
    """
    # Prop. 3(a): Ensemble check of V^2 <= g_{AB}^{(2)}(0) on partially coherent random complex fields
    ensemble = [
        (0.25, 0.8 * cmath.exp(0.3j), 0.4 * cmath.exp(0.5j)),
        (0.35, 0.2 * cmath.exp(-0.7j), 0.7 * cmath.exp(-0.2j)),
        (0.40, 0.6 * cmath.exp(1.1j), 0.5 * cmath.exp(1.1j)),
    ]
    mean_ia = sum(w * (abs(ea) ** 2) for w, ea, _ in ensemble)
    mean_ib = sum(w * (abs(eb) ** 2) for w, _, eb in ensemble)
    mean_iaib = sum(w * (abs(ea) ** 2) * (abs(eb) ** 2) for w, ea, eb in ensemble)
    mean_cross = abs(sum(w * (ea.conjugate() * eb) for w, ea, eb in ensemble))
    v_class = 2.0 * mean_cross / (mean_ia + mean_ib)
    g2_class = mean_iaib / (mean_ia * mean_ib)
    if v_class * v_class > g2_class + 1e-15:
        raise AssertionError("Classical V^2 <= g_{AB}^{(2)}(0) violated")

    p_plus_0 = 0.5 * (1.0 + math.cos(0.0))
    p_plus_pi = 0.5 * (1.0 + math.cos(math.pi))
    visibility = p_plus_0 - p_plus_pi
    if abs(visibility - 1.0) > 1e-15:
        raise AssertionError("Token model failed unit recombination visibility")

    ghz_consistent = 0
    for a0, a1, b0, b1, c0, c1 in product((-1, 1), repeat=6):
        lhs_prod = (a1 * b0 * c0) * (a0 * b1 * c0) * (a0 * b0 * c1)
        if lhs_prod != a1 * b1 * c1:
            raise AssertionError("GHZ parity product identity failed")
        if (
            a1 * b0 * c0 == 1
            and a0 * b1 * c0 == 1
            and a0 * b0 * c1 == 1
            and a1 * b1 * c1 == -1
        ):
            ghz_consistent += 1
    if ghz_consistent != 0:
        raise AssertionError("Found impossible GHZ local assignment!")

    # Prop. 3(b): Direct 4x4 matrix verification of <Psi^+ | S_CHSH | Psi^+> = 2*sqrt(2)
    # Basis |ee>, |eg>, |ge>, |gg>; |Psi^+> = (0, 1/sqrt2, 1/sqrt2, 0)
    # A0 = X, A1 = Z, B0 = (X - Z)/sqrt2, B1 = (X + Z)/sqrt2
    s2 = math.sqrt(2.0)
    pauli_x = ((0.0, 1.0), (1.0, 0.0))
    pauli_z = ((1.0, 0.0), (0.0, -1.0))
    b0_op = tuple(tuple((pauli_x[i][j] - pauli_z[i][j]) / s2 for j in range(2)) for i in range(2))
    b1_op = tuple(tuple((pauli_x[i][j] + pauli_z[i][j]) / s2 for j in range(2)) for i in range(2))

    def exp_psi_plus(op_a: tuple[tuple[float, float], ...], op_b: tuple[tuple[float, float], ...]) -> float:
        psi = (0.0, 1.0 / s2, 1.0 / s2, 0.0)
        tot = 0.0
        for i1 in range(2):
            for i2 in range(2):
                for j1 in range(2):
                    for j2 in range(2):
                        tot += psi[2 * i1 + i2] * op_a[i1][j1] * op_b[i2][j2] * psi[2 * j1 + j2]
        return tot

    chsh_psi_plus = (
        exp_psi_plus(pauli_x, b0_op)
        + exp_psi_plus(pauli_x, b1_op)
        + exp_psi_plus(pauli_z, b0_op)
        - exp_psi_plus(pauli_z, b1_op)
    )
    if abs(chsh_psi_plus - 2.0 * s2) > 1e-14:
        raise AssertionError(f"Expected 2*sqrt(2) on |Psi^+>, got {chsh_psi_plus}")

    # Prop. 4(b): Uniform sign-binned quadrature witness angles vs displaced Fock parity
    th0, th1, ph0, ph1 = math.pi / 4.0, -math.pi / 4.0, 0.0, -math.pi / 2.0
    samples = []
    for r in (0.25, 0.5, 1.0, 2.0):
        t2r = math.tanh(2.0 * r)
        s_witness = (2.0 / math.pi) * (
            math.asin(t2r * math.cos(th0 + ph0))
            + math.asin(t2r * math.cos(th0 + ph1))
            + math.asin(t2r * math.cos(th1 + ph0))
            - math.asin(t2r * math.cos(th1 + ph1))
        )
        s_quad_max = (8.0 / math.pi) * math.asin(t2r / math.sqrt(2.0))
        if abs(s_witness - s_quad_max) > 1e-15:
            raise AssertionError("Uniform quadrature witness angles did not attain Sheppard maximum")

        best_par = 2.0
        c2, s2_h = math.cosh(2.0 * r), math.sinh(2.0 * r)
        kap = c2 / s2_h
        for eps in (0.04, 0.08, 0.14, 0.22):
            e00 = math.exp(-2.0 * c2 * (eps ** 2))
            e01 = e00
            e10 = math.exp(-2.0 * c2 * ((kap ** 2 + 1.0) * (eps ** 2)) + 4.0 * s2_h * kap * (eps ** 2))
            e11 = math.exp(-2.0 * c2 * ((kap ** 2 + 1.0) * (eps ** 2)) - 4.0 * s2_h * kap * (eps ** 2))
            best_par = max(best_par, e00 + e01 + e10 - e11)
        if not (s_quad_max < 2.0 < best_par):
            raise AssertionError(f"Wigner vs parity separation failed at r={r}")
        samples.append(
            {
                "r": r,
                "sign_binned_quadrature_chsh_max": round(s_quad_max, 6),
                "displaced_parity_chsh_sample": round(best_par, 6),
            }
        )

    return {
        "classical_field_v_sq_minus_g2": round(v_class * v_class - g2_class, 8),
        "token_recombination_visibility": visibility,
        "ghz_consistent_local_assignments_of_64": ghz_consistent,
        "single_photon_qubit_chsh": round(chsh_psi_plus, 10),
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


def _bs_two_excitation_coincidence(c2_weight: float, theta: float) -> float:
    """Exact M=2 sector P_{1,1}(theta) for N_max >= 2 via explicit 3x3 matrix exponential
    exp(theta * K) of K = -2i * J_y = -(a_A^dagger a_B - a_B^dagger a_A) on {|2,0>, |1,1>, |0,2>},
    cross-checked against cos^2(sqrt(2*c2)*theta) (at Pauli truncation N_max = 1, c2 = 0, the physical
    1D block span{|1,1>} has J_y|1,1> = 0 and P_{1,1}(theta) = 1, matched by uncoupled zero-weight slots).
    """
    sc = math.sqrt(c2_weight)
    # In basis (|2,0>, |1,1>, |0,2>), K|1,1> = (-sc, 0, +sc), K|2,0> = (0, +sc, 0), K|0,2> = (0, -sc, 0)
    k_mat = [
        [0.0, -sc * theta, 0.0],
        [sc * theta, 0.0, -sc * theta],
        [0.0, sc * theta, 0.0],
    ]
    vec = [0.0, 1.0, 0.0]
    term = [0.0, 1.0, 0.0]
    for step in range(1, 35):
        term = [sum(k_mat[i][j] * term[j] for j in range(3)) / float(step) for i in range(3)]
        vec = [vec[i] + term[i] for i in range(3)]
    p11_mat = vec[1] * vec[1]
    p11_analytic = math.cos(math.sqrt(2.0 * c2_weight) * theta) ** 2
    if abs(p11_mat - p11_analytic) > 1e-14:
        raise AssertionError(f"3x3 matrix exponential disagreed with cos^2(sqrt(2*c2)*theta): {p11_mat} vs {p11_analytic}")
    return p11_mat


def verify_eberhard_loss_and_four_rung_bridge() -> dict[str, Any]:
    """Propositions 5, 6, 7: Two-sided Eberhard hyperbola |S| <= 2, adaptive r_*(a,b) above
    hyperbola (including (0.67, 0.67)), <= 3/d(r) strong-squeezing envelope, M=2 beam-splitter
    algebra, dark-count antibunching/HOM sign persistence, Cauchy rational bracket + non-additive
    negative control, and 2x2 dephased Rabi free-energy excess.
    """
    sub_hyperbola_pairs = [(0.5, 0.99), (2.0 / 3.0, 2.0 / 3.0), (0.6, 0.75)]
    max_sub_chsh = 0.0
    for ea, eb in sub_hyperbola_pairs:
        # Verify the oriented effect-table lower bound -2 + 4*(1-ea)*(1-eb) across all 5 triangulation vertices
        # and on the flipped PR no-signaling effect table (x0=x1=y0=y1=1/2, p00=p01=p10=0, p11=1/2)
        lb_expected = -2.0 + 4.0 * (1.0 - ea) * (1.0 - eb)
        s_flipped_pr = 2.0 - 2.0 * ea - 2.0 * eb + 4.0 * ea * eb * (0.0 + 0.0 + 0.0 - 0.5)
        if s_flipped_pr + 1e-15 < lb_expected:
            raise AssertionError("Flipped PR effect table violated oriented lower bound")
        if abs((1.0 / ea) + (1.0 / eb) - 3.0) < 1e-14 and abs(s_flipped_pr - lb_expected) > 1e-14:
            raise AssertionError("Flipped PR effect table did not attain lower bound on Eberhard curve")
        for x0, y0 in ((0.0, 0.0), (1.0, 0.0), (0.0, 1.0), (1.0, 1.0), (0.5, 0.5)):
            f_val = 1.0 - ea * x0 - eb * y0 + ea * eb * (max(0.0, x0 + y0 - 1.0) + max(x0, y0) - 1.0)
            s_lb_vertex = -2.0 + 4.0 * f_val
            if s_lb_vertex + 1e-15 < lb_expected or lb_expected < -2.0 - 1e-15:
                raise AssertionError("Two-sided Eberhard 5-vertex lower bound failed")
        for k in range(1, 80):
            r = 0.015 * k
            max_sub_chsh = max(max_sub_chsh, abs(tmsv_damped_parity_chsh(ea, eb, r)))
    if max_sub_chsh > 2.0 + 1e-12:
        raise AssertionError(f"Sub-hyperbola point exceeded 2: {max_sub_chsh}")

    # Include near-boundary (0.67, 0.67) evaluated via analytical scale r_*(a,b)
    sup_hyperbola_pairs = [(0.67, 0.67), (0.70, 0.70), (0.55, 0.90), (0.85, 0.85)]
    sup_witnesses = []
    for ea, eb in sup_hyperbola_pairs:
        r_star = (3.0 * ea * eb - ea - eb) / (6.0 * ea * eb * (ea + eb))
        cand_rs = [r_star, 0.5 * r_star] + [0.01 * k for k in range(1, 60)]
        best = max(tmsv_damped_parity_chsh(ea, eb, rv) for rv in cand_rs if rv > 0.0)
        if best <= 2.0:
            raise AssertionError(f"Super-hyperbola pair {(ea, eb)} failed to violate CHSH")
        sup_witnesses.append({"eta_a": ea, "eta_b": eb, "max_chsh": round(best, 9)})

    # Strong-squeezing collapse check <= 3 / d(r) on (0,1]^2 \ {(1,1)} vs boundary (0,0)
    if abs(tmsv_damped_parity_chsh(0.0, 0.0, 5.0) - 2.0) > 1e-15:
        raise AssertionError("Expected S=2 at (0,0)")
    d_08_r6 = 1.0 + 2.0 * (0.8 + 0.8 - 2.0 * 0.64) * (math.sinh(6.0) ** 2)
    s_08_r6 = abs(tmsv_damped_parity_chsh(0.8, 0.8, 6.0))
    if not (s_08_r6 <= 3.0 / d_08_r6 + 1e-15 and 3.0 / d_08_r6 < 0.05):
        raise AssertionError("Expected strong-squeezing collapse <= 3/d(r)")

    for eta in (0.15, 0.35, 0.50, 0.75, 1.0):
        eta_eff = max(eta, 0.5)
        for m in range(12):
            eig = (1.0 - ((1.0 - 2.0 * eta) ** m)) / (2.0 * eta_eff)
            if not (-1e-15 <= eig <= 1.0 + 1e-15):
                raise AssertionError(f"Effective parity eigenvalue out of [0,1]: {eig}")

    # Prop. 6(a)(ii): S_{1,sqrt(2)} levels <= 10 and stranded remainder sqrt(2) - 1
    levels_le_10 = [
        m + n * math.sqrt(2.0)
        for m in range(11)
        for n in range(11)
        if m + n * math.sqrt(2.0) <= 10.0 + 1e-12
    ]
    if len(levels_le_10) != 45:
        raise AssertionError(f"Expected 45 levels in S_{{1,sqrt(2)}} <= 10, got {len(levels_le_10)}")

    # Prop. 6(a)(iii): M=2 beam-splitter check (bosonic c_2=2 gives HOM=0 at pi/4 vs Pauli c_2=0 gives 1;
    # finite truncation N_max=2 with c_2=2 mimics pi/4 HOM=0 yet fails [a, a^dagger]=1 at n=2 where c_3=0!)
    p11_boson = _bs_two_excitation_coincidence(2.0, 0.25 * math.pi)
    p11_pauli = _bs_two_excitation_coincidence(0.0, 0.25 * math.pi)
    c_trunc2 = [0, 1, 2, 0]  # N_max = 2 truncation: c_3 - c_2 = -2 != 1!
    nmax2_comm_defect = (c_trunc2[3] - c_trunc2[2]) - 1
    if not (abs(p11_boson) < 1e-15 and abs(p11_pauli - 1.0) < 1e-15 and nmax2_comm_defect == -3):
        raise AssertionError("M=2 beam-splitter / N_max=2 truncation check failed")

    # Prop. 6(b): Dark-count antibunching & HOM sign persistence across extreme (eta, d) regimes
    min_hom_dark_gap = float("inf")
    max_single_cov = -float("inf")
    for ea, eb, da, db in ((0.02, 0.03, 0.85, 0.90), (0.5, 0.5, 0.2, 0.3), (1.0, 0.8, 0.0, 0.4)):
        ua, ub = (1.0 - da) * ea, (1.0 - db) * eb
        pa_s, pb_s = da + 0.5 * ua, db + 0.5 * ub
        pab_s = da * db + 0.5 * ua * db + 0.5 * ub * da
        cov_s = pab_s - pa_s * pb_s
        cov_formula = -0.25 * ua * ub
        pab_pauli = (da + ua) * (db + ub)
        pab_hom = 0.5 * db * (da + ua * (2.0 - ea)) + 0.5 * da * (db + ub * (2.0 - eb))
        hom_gap = pab_pauli - pab_hom
        hom_formula = ua * ub + 0.5 * db * ua * ea + 0.5 * da * ub * eb
        if max(abs(cov_s - cov_formula), abs(hom_gap - hom_formula)) > 1e-15:
            raise AssertionError("Dark-count algebraic identity mismatch")
        max_single_cov = max(max_single_cov, cov_s)
        min_hom_dark_gap = min(min_hom_dark_gap, hom_gap)
    # Also verify one-arm failure limit eta_A = 0, d_A = 0.5, eta_B = 1, d_B = 0 via Eq. (dark_hom_gap) -> HOM gap = 1/4 > 0!
    ea_f, da_f, eb_f, db_f = 0.0, 0.5, 1.0, 0.0
    ua_f, ub_f = (1.0 - da_f) * ea_f, (1.0 - db_f) * eb_f
    one_arm_fail_hom_gap = ua_f * ub_f + 0.5 * db_f * ua_f * ea_f + 0.5 * da_f * ub_f * eb_f
    if not (max_single_cov < 0.0 and min_hom_dark_gap > 0.0 and abs(one_arm_fail_hom_gap - 0.25) < 1e-15):
        raise AssertionError("Dark-count sign persistence check failed")

    # Verify exact chi-square / Pinsker lower bound and paired-window Hoeffding upper bound
    # against marginal-matched independent classical clicks Q_0 at p_A=p_B=1/2, d_A=0.2, d_B=0.3, eta_A=eta_B=0.05
    pa_q, pb_q, da_q, db_q, ea_q, eb_q = 0.5, 0.5, 0.2, 0.3, 0.05, 0.05
    ua_q, ub_q = (1.0 - da_q) * ea_q, (1.0 - db_q) * eb_q
    ma_q, mb_q = da_q + pa_q * ua_q, db_q + pb_q * ub_q
    cov_q = -pa_q * pb_q * ua_q * ub_q
    p11_q = da_q * db_q + pa_q * ua_q * db_q + pb_q * ub_q * da_q
    p_h1_table = [
        ((1.0 - ma_q) - (mb_q - p11_q), (1.0 - ma_q) * (1.0 - mb_q)),
        (mb_q - p11_q, (1.0 - ma_q) * mb_q),
        (ma_q - p11_q, ma_q * (1.0 - mb_q)),
        (p11_q, ma_q * mb_q),
    ]
    chi2_direct = sum(((p_val - q_val) ** 2) / q_val for p_val, q_val in p_h1_table)
    chi2_formula = (cov_q * cov_q) / (ma_q * (1.0 - ma_q) * mb_q * (1.0 - mb_q))
    kl_direct = sum(p_val * math.log(p_val / q_val) for p_val, q_val in p_h1_table)
    alpha_err = 0.05
    n_lb_pinsker = 2.0 * ((1.0 - 2.0 * alpha_err) ** 2) / chi2_formula
    n_ub_hoeffding = 4.0 * math.log(1.0 / alpha_err) / (cov_q * cov_q) + 2.0
    if not (abs(chi2_direct - chi2_formula) < 1e-15 and 0.0 < kl_direct <= chi2_formula + 1e-15 and 1.0 < n_lb_pinsker < n_ub_hoeffding):
        raise AssertionError("Antibunching chi-square/Pinsker vs Hoeffding sample-complexity check failed")

    # Prop. 7(a)-(b): Cauchy rational bracket + non-additive negative control + 2x2 dephased Rabi free energy
    with localcontext() as ctx:
        ctx.prec = 50
        w = Decimal(2).sqrt()
        denom_q = Decimal(10 ** 20)
        q_lo = (int(w * denom_q)) / denom_q
        q_hi = (int(w * denom_q) + 1) / denom_q
        bracket_width = float(q_hi - q_lo)
    anharm_defect = ((1.3 + 2.1) + 0.2 * ((1.3 + 2.1) ** 2)) - (
        (1.3 + 0.2 * (1.3 ** 2)) + (2.1 + 0.2 * (2.1 ** 2))
    )
    if bracket_width > 1e-19 or abs(anharm_defect - 2.0 * 0.2 * 1.3 * 2.1) > 1e-14:
        raise AssertionError("Cauchy rational bracket or anharmonic negative control failed")

    # Direct 2x2 density-matrix relative entropy D(rho_tilde(vartheta, lambda) || rho_beta)
    # for 2*omega_1 = 3*omega_2 (m=2, n=3; omega_1=1.5, omega_2=1.0), beta=0.7, Delta_1=1.8 (hbar_1=1.2), Delta_2=2.0 (hbar_2=2.0)
    beta = 0.7
    m_r, n_r = 2, 3
    del1, del2 = 1.8, 2.0
    z1 = 1.0 / (1.0 - math.exp(-beta * del1))
    z2 = 1.0 / (1.0 - math.exp(-beta * del2))
    p_0n = (1.0 / z1) * (math.exp(-beta * n_r * del2) / z2)
    p_m0 = (math.exp(-beta * m_r * del1) / z1) * (1.0 / z2)
    swap_formula = (
        (1.0 - math.exp(-beta * del1))
        * (1.0 - math.exp(-beta * del2))
        * (math.exp(-beta * n_r * del2) - math.exp(-beta * m_r * del1))
        * (m_r * del1 - n_r * del2)
    )

    def free_energy_excess_2x2(vartheta: float, lam: float) -> float:
        s_ang = math.sin(0.5 * vartheta) ** 2
        d00 = (1.0 - s_ang) * p_0n + s_ang * p_m0
        d11 = s_ang * p_0n + (1.0 - s_ang) * p_m0
        off_abs = 0.5 * (1.0 - lam) * abs(math.sin(vartheta) * (p_0n - p_m0))
        # Eigenvalues of 2x2 Hermitian [[d00, i*off], [-i*off, d11]]
        tr_sub = d00 + d11
        disc = math.hypot(d00 - d11, 2.0 * off_abs)
        ev1, ev2 = 0.5 * (tr_sub + disc), 0.5 * (tr_sub - disc)
        ent_diff = 0.0
        for ev in (ev1, ev2):
            if ev > 0.0:
                ent_diff += ev * math.log(ev)
        for pv in (p_0n, p_m0):
            ent_diff -= pv * math.log(pv)
        # -Tr(rho_tilde ln rho_beta) + Tr(rho_beta ln rho_beta) on subspace:
        cross_term = -(d00 - p_0n) * math.log(p_0n) - (d11 - p_m0) * math.log(p_m0)
        return (ent_diff + cross_term) / beta

    fe_pi_0 = free_energy_excess_2x2(math.pi, 0.0)
    fe_pi_1 = free_energy_excess_2x2(math.pi, 1.0)
    fe_vals = [free_energy_excess_2x2(1.1, lam) for lam in (0.0, 0.35, 0.75, 1.0)]
    if not (
        abs(fe_pi_0 - swap_formula) < 1e-15
        and abs(fe_pi_1 - swap_formula) < 1e-15
        and fe_vals[0] > fe_vals[1] > fe_vals[2] > fe_vals[3] > 0.0
        and abs(fe_vals[0] - (math.sin(0.55) ** 2) * swap_formula) < 1e-15
    ):
        raise AssertionError("2x2 dephased Rabi free-energy monotonicity / swap check failed")

    return {
        "max_chsh_on_or_below_eberhard_hyperbola": round(max_sub_chsh, 8),
        "above_eberhard_violations": sup_witnesses,
        "incommensurable_semigroup_levels_le_10": len(levels_le_10),
        "dark_count_min_hom_gap": round(min_hom_dark_gap, 8),
        "cauchy_rational_bracket_width_1e20": bracket_width,
        "dephased_rabi_free_energy_chain": [round(v, 8) for v in fe_vals],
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


def _displacement_matrix_real(zeta: float, n_cut: int) -> list[list[float]]:
    """Exact real Fock matrix <m | D(zeta) | n> for real zeta >= 0 up to Fock cutoff n_cut."""
    if zeta == 0.0:
        return [[1.0 if i == j else 0.0 for j in range(n_cut)] for i in range(n_cut)]
    pref = math.exp(-0.5 * zeta * zeta)
    log_zeta = math.log(zeta)
    log_fact = [math.lgamma(k + 1) for k in range(n_cut)]
    d_mat = [[0.0] * n_cut for _ in range(n_cut)]
    for m in range(n_cut):
        for n in range(m + 1):
            diff = m - n
            s_val = 0.0
            for r in range(n + 1):
                lg = (
                    0.5 * (log_fact[m] + log_fact[n])
                    - log_fact[r]
                    - log_fact[n - r]
                    - log_fact[diff + r]
                    + (diff + 2 * r) * log_zeta
                )
                s_val += ((-1.0) ** r) * math.exp(lg)
            val = pref * s_val
            d_mat[m][n] = val
            if m != n:
                d_mat[n][m] = ((-1.0) ** diff) * val
    return d_mat


def _jacobi_symmetric_eigenvalues(a_in: list[list[float]], max_sweeps: int = 40) -> list[float]:
    """Pure-stdlib cyclic Jacobi solver for real symmetric matrices with strict convergence assertion."""
    n = len(a_in)
    a = [row[:] for row in a_in]
    max_off = 0.0
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                max_off = max(max_off, abs(apq))
                if abs(apq) < 1e-16:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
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
        if max_off < 1e-15:
            break
    if max_off >= 1e-14:
        raise AssertionError(f"Jacobi solver did not converge to <1e-14: max_off={max_off}")
    return [a[i][i] for i in range(n)]


def _canonical_entropy_bits(n_energy: int) -> float:
    """Adaptive Binary64 Bose-Einstein canonical entropy solver across tested finite energy budgets
    (N in {1, 5, 10, 50, 100, 100_000}).
    """
    if n_energy < 1:
        raise ValueError("n_energy must be >= 1")
    lo = math.pi / (4.0 * math.sqrt(6.0 * float(n_energy)))
    hi = max(3.0, math.log(1.0 + 1.0 / float(n_energy)) + 2.0)

    def mean_energy(beta: float) -> float:
        k_max = int(75.0 / beta) + 2
        return math.fsum(k / math.expm1(beta * k) for k in range(1, k_max) if beta * k < 75.0)

    if not (mean_energy(lo) > float(n_energy) > mean_energy(hi)):
        raise AssertionError(f"Canonical beta bracket failed for N={n_energy}")
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if mean_energy(mid) > float(n_energy):
            lo = mid
        else:
            hi = mid
    beta_n = 0.5 * (lo + hi)
    k_max_final = int(75.0 / beta_n) + 2
    ln_z = math.fsum(-math.log1p(-math.exp(-beta_n * k)) for k in range(1, k_max_final) if beta_n * k < 75.0)
    return (beta_n * float(n_energy) + ln_z) / math.log(2.0)


def _numerical_helstrom_with_trunc_cert(zeta: float, n_th: float, n_cut: int) -> tuple[float, float, float]:
    """Compute Fock-truncated Helstrom error AND monotonically sound cancellation-free
    trace-norm (B_tr) and Helstrom decision-error (B_P = B_tr / 4) truncation bounds.
    """
    n_ext = 2 * n_cut
    d_mat_ext = _displacement_matrix_real(zeta, n_ext)
    q = 0.0 if n_th == 0.0 else (n_th / (n_th + 1.0))
    w_diag = [
        1.0 if (n_th == 0.0 and k == 0) else (0.0 if n_th == 0.0 else (1.0 - q) * (q ** k))
        for k in range(n_cut)
    ]
    tail_prob = 0.0 if n_th == 0.0 else (q ** n_cut)
    # Componentwise leakage delta_k = sum_{i >= n_cut} |<i|D(zeta)|k>|^2 computed without
    # 1 - cap_k cancellation: sum exact non-negative squares on n_cut <= i < 2*n_cut plus
    # closed-form Laguerre upper bound 2 * T_{2*n_cut, k} for i >= 2*n_cut (valid when 2*zeta^2/(n_cut+1) <= 1/2).
    # Exact pure-state block trace norm is f(delta_k) = sqrt(4*delta_k - 3*delta_k^2), which increases
    # strictly on [0, 2/3] to 2/sqrt(3) and decreases on [2/3, 1] to 1; hence for any upper bound
    # delta_k <= bar_delta_k in [0, 1], sup_{0 <= delta <= bar_delta_k} f(delta) = f(min(bar_delta_k, 2/3)).
    x_sq = zeta * zeta
    if 2.0 * x_sq / float(n_cut + 1) > 0.5:
        raise ValueError("Increase n_cut for geometric Laguerre tail bound")
    comp_trace_err = 0.0
    for k in range(n_cut):
        if w_diag[k] == 0.0:
            continue
        mid_tail = math.fsum(d_mat_ext[i][k] * d_mat_ext[i][k] for i in range(n_cut, n_ext))
        rem_tail = (
            0.0
            if x_sq == 0.0
            else 2.0
            * math.exp(
                x_sq
                + n_ext * math.log(2.0)
                + (n_ext - k) * math.log(x_sq)
                - math.lgamma(n_ext - k + 1)
            )
        )
        del_k_bar = min(1.0, mid_tail + rem_tail)
        del_k_eff = min(del_k_bar, 2.0 / 3.0)
        comp_trace_err += w_diag[k] * math.sqrt(max(0.0, 4.0 * del_k_eff - 3.0 * del_k_eff * del_k_eff))
    # ||rho_zeta - rho_zeta_trunc||_1 <= comp_trace_err + tail_prob, ||rho_th - rho_th_trunc||_1 = tail_prob
    # => ||Delta_rho - Delta_rho_trunc||_1 <= 2 * tail_prob + comp_trace_err =: trace_norm_bound
    # => |P_err^true - P_err^trunc| <= (1/4) * trace_norm_bound =: p_err_bound
    trace_norm_bound = 2.0 * tail_prob + comp_trace_err
    p_err_bound = 0.25 * trace_norm_bound

    delta_rho = [
        [
            math.fsum(d_mat_ext[i][k] * w_diag[k] * d_mat_ext[j][k] for k in range(n_cut))
            - (w_diag[i] if i == j else 0.0)
            for j in range(n_cut)
        ]
        for i in range(n_cut)
    ]
    eigs = _jacobi_symmetric_eigenvalues(delta_rho)
    trace_norm = math.fsum(abs(ev) for ev in eigs)
    return 0.5 * (1.0 - 0.5 * trace_norm), p_err_bound, trace_norm_bound


def verify_uv_entropy_and_thermal_horizon() -> dict[str, Any]:
    """Proposition 8 & complete 5-row Table 3: Three-ensemble UV entropy chain (N=1,5,10,50,100
    + high-N scale check at N=100,000) and Binary64 N_cut=48 numerical Helstrom evaluations
    accompanied by analytical Fock-truncation bounds (B_tr, B_P = B_tr/4), a floating-point N_cut=64
    Jacobi cross-check, and root-fidelity/Chernoff brackets across n_th in {0, 0.25, 0.5, 0.8, 1.2}.
    """
    p = _partitions_up_to(100)
    uv_table_rows = []
    for n_val in (1, 5, 10, 50, 100):
        s_micro = math.log2(p[n_val])
        s_cut = math.log2(sum(p[: n_val + 1]))
        s_can = _canonical_entropy_bits(n_val)
        s_uv = (math.pi / math.log(2.0)) * math.sqrt(2.0 * float(n_val) / 3.0)
        if not (s_micro < s_cut < s_can < s_uv):
            raise AssertionError(f"Three-ensemble UV entropy inequality failed at N={n_val}")
        uv_table_rows.append(
            {
                "N": n_val,
                "S_micro_bits": round(s_micro, 4),
                "S_cut_bits": round(s_cut, 4),
                "S_can_bits": round(s_can, 4),
                "UV_bound_bits": round(s_uv, 4),
            }
        )

    # High-N adaptive solver regression check (N = 100,000)
    s_can_100k = _canonical_entropy_bits(100_000)
    s_uv_100k = (math.pi / math.log(2.0)) * math.sqrt(2.0 * 100_000.0 / 3.0)
    if not (0.0 < s_can_100k < s_uv_100k and (s_uv_100k - s_can_100k) < 10.0):
        raise AssertionError(f"High-N canonical solver check failed: {s_can_100k} vs {s_uv_100k}")

    # Regression self-test for monotone envelope f(min(bar_delta, 2/3)) at small n_cut=1, zeta=0.7, n_th=0
    _, _, tr_bound_ncut1 = _numerical_helstrom_with_trunc_cert(0.7, 0.0, 1)
    true_delta_ncut1 = 1.0 - math.exp(-0.49)
    true_f_ncut1 = math.sqrt(4.0 * true_delta_ncut1 - 3.0 * true_delta_ncut1 * true_delta_ncut1)
    if tr_bound_ncut1 + 1e-15 < true_f_ncut1:
        raise AssertionError(f"Monotone envelope failed at n_cut=1: {tr_bound_ncut1} < {true_f_ncut1}")

    # Full 5-row displaced-thermal horizon at 2gt = 3, M = 4, n = 4 with Fock cutoff N_cut = 48
    # (independent Binary64 Jacobi solve including n_th = 0, accompanied by analytical Fock-truncation bounds & N_cut=64 Jacobi cross-check)
    jn = _bessel_j(4, 3.0)
    zeta = 2.0 * abs(jn)
    zeta_sq = 4.0 * (jn ** 2)

    thermal_table_rows = []
    max_p_err_trunc_cert = 0.0
    max_trace_norm_trunc_cert = 0.0
    max_ncut64_diff = 0.0
    for n_th in (0.00, 0.25, 0.50, 0.80, 1.20):
        p_lower = 0.5 * (1.0 - math.sqrt(1.0 - math.exp(-zeta_sq / (2.0 * n_th + 1.0))))
        p_upper = 0.5 * math.exp(-zeta_sq / ((math.sqrt(n_th + 1.0) + math.sqrt(n_th)) ** 2))
        p_hel, p_err_cert, tr_norm_cert = _numerical_helstrom_with_trunc_cert(zeta, n_th, 48)
        p_hel_64, _, _ = _numerical_helstrom_with_trunc_cert(zeta, n_th, 64)
        max_p_err_trunc_cert = max(max_p_err_trunc_cert, p_err_cert)
        max_trace_norm_trunc_cert = max(max_trace_norm_trunc_cert, tr_norm_cert)
        max_ncut64_diff = max(max_ncut64_diff, abs(p_hel - p_hel_64))
        if n_th == 0.0 and abs(p_hel - p_lower) > 1e-14:
            raise AssertionError(f"Independent Jacobi n_th=0 check disagreed with analytical Helstrom: {p_hel} vs {p_lower}")
        if tr_norm_cert > 1e-10 or p_err_cert > 1e-12 or abs(p_hel - p_hel_64) > 1e-12:
            raise AssertionError(f"Fock truncation error too large at n_th={n_th}: tr={tr_norm_cert}, p_err={p_err_cert}")
        if not (0.0 < p_lower <= p_hel + 1e-12 and p_hel <= p_upper + 1e-12 and p_upper < 0.5):
            raise AssertionError(f"Thermal Bures/Helstrom/Chernoff bracket violated at n_th={n_th}")
        thermal_table_rows.append(
            {
                "n_th": n_th,
                "root_fidelity_lower": round(p_lower, 6),
                "numerical_helstrom_ncut48": round(p_hel, 6),
                "chernoff_upper": round(p_upper, 6),
            }
        )

    return {
        "uv_entropy_table3_rows": uv_table_rows,
        "high_n_100000_can_vs_uv_bits": [round(s_can_100k, 4), round(s_uv_100k, 4)],
        "thermal_horizon_table3_rows": thermal_table_rows,
        "max_helstrom_decision_error_trunc_bound_ncut48": max_p_err_trunc_cert,
        "max_helstrom_trace_norm_trunc_bound_ncut48": max_trace_norm_trunc_cert,
        "max_helstrom_ncut48_vs_64_diff": max_ncut64_diff,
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
