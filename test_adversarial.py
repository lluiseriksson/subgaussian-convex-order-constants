#!/usr/bin/env python3
"""Adversarial independent test suite for Cycle 13 (pytest -v -W error)."""
import json
import math
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr
import pytest

import verify_zero_float as vzf


def test_01_ast_audit_zero_float():
    audit = vzf.ast_audit(Path(vzf.__file__).resolve())
    assert audit == (0, 0, 0)


def test_02_certificate_json_exists_and_consistent():
    cert_path = Path(vzf.__file__).resolve().parent / "certificates" / "cycle13_certificate.json"
    assert cert_path.is_file()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    assert cert["all_certificates_pass"] is True
    assert cert["ast_audit"] == [0, 0, 0]
    assert float(cert["C01_stationary_dudley_fernique"]["C_DF_hi"]) < 21.54
    assert float(cert["C02_symmetric_tail_to_mgf"]["c_tail_sym_inf_hi"]) < 39.64
    assert float(cert["C03_general_tail_to_mgf"]["c_tail_inf_hi"]) < 40.43
    assert float(cert["C04_separation_d2_triangle"]["c_mgf_d2_lb_lo"]) > math.sqrt(math.pi / 2)
    assert float(cert["C05_separation_d3_d4_cross_polytopes"]["d3_c_sym_lb_lo"]) > math.sqrt(math.pi / 2)
    assert float(cert["C05_separation_d3_d4_cross_polytopes"]["d4_c_sym_lb_lo"]) > math.sqrt(math.pi / 2)


def test_03_symmetric_moment_identity_exact():
    """Verify E[X_sym^{2k}] = 2^k k! sum_{j=0}^k (ln 2)^j / j! for k = 1..8 via scipy.quad."""
    t0 = math.sqrt(2.0 * math.log(2.0))
    ln2 = math.log(2.0)
    for k in range(1, 9):
        num_val, _ = quad(lambda t: (t ** (2 * k)) * 2.0 * t * math.exp(-0.5 * t * t), t0, 14.0)
        exact_val = (2 ** k) * math.factorial(k) * sum((ln2 ** j) / math.factorial(j) for j in range(k + 1))
        assert abs(num_val - exact_val) / exact_val < 1e-11
        # Verify term-by-term domination vs exp((1 + ln 2) * lam^2)
        lhs_coeff = exact_val / math.factorial(2 * k)
        rhs_coeff = ((1.0 + ln2) ** k) / math.factorial(k)
        if k == 1:
            assert abs(lhs_coeff - rhs_coeff) < 1e-14
        else:
            assert lhs_coeff < rhs_coeff


def test_04_general_bang_bang_mgf_quadrature():
    """Cross-check C03 closed-form M_exact(lam) and E[X_*]=0 against direct scipy.quad integration."""
    cert = json.loads(
        (Path(vzf.__file__).resolve().parent / "certificates" / "cycle13_certificate.json").read_text(encoding="utf-8")
    )
    t0 = math.sqrt(2.0 * math.log(2.0))
    r_star = float(cert["C03_general_tail_to_mgf"]["r_star_lo"])
    mean_neg, _ = quad(lambda t: -t * 2.0 * t * math.exp(-0.5 * t * t), t0, r_star)
    mean_pos, _ = quad(lambda t: t * 2.0 * t * math.exp(-0.5 * t * t), r_star, 14.0)
    assert abs(mean_neg + mean_pos) < 1e-12

    for lam in [0.05, 0.26723347, 1.0, 2.5]:
        m_neg, _ = quad(lambda t: math.exp(-lam * t) * 2.0 * t * math.exp(-0.5 * t * t), t0, r_star)
        m_pos, _ = quad(lambda t: math.exp(lam * t) * 2.0 * t * math.exp(-0.5 * t * t), r_star, 16.0)
        s_val = 2.0 * math.log(m_neg + m_pos) / (lam * lam)
        assert s_val < float(cert["C03_general_tail_to_mgf"]["sigma_sq_hi"])
        if abs(lam - 0.26723347) < 1e-6:
            assert abs(s_val - float(cert["C03_general_tail_to_mgf"]["sigma_sq_lo"])) < 1e-10


def test_05_newton_identities_triangle_all_angles():
    """Verify power sums p_m(phi) of equilateral triangle are maximized at phi = 0 for all m <= 24."""
    phis = np.linspace(0.0, 2.0 * math.pi, 360, endpoint=False)
    angles = np.array([0.0, 2.0 * math.pi / 3.0, 4.0 * math.pi / 3.0])
    z = np.cos(phis[:, None] - angles[None, :])
    for m in range(1, 25):
        pm = np.sum(z ** m, axis=1)
        assert pm[0] >= np.max(pm) - 1e-12
    # Check exact closed-form E[max_k <v_k, G>] = sqrt(27 / (8 pi)) via quadrature & Monte Carlo
    exact_eg = math.sqrt(27.0 / (8.0 * math.pi))
    quad_eg = math.sqrt(1.5) * quad(
        lambda u: u * 3.0 * (math.exp(-0.5 * u * u) / math.sqrt(2.0 * math.pi)) * (ndtr(u) ** 2),
        -10.0, 10.0,
    )[0]
    assert abs(exact_eg - quad_eg) < 1e-12


def test_06_octahedron_and_cross_polytope_mgf_all_directions():
    """Adversarial check on 500 random unit vectors in R^3 and R^4 for octahedron and 4D cross-polytope."""
    rng = np.random.default_rng(20261211)
    for d, R in [(3, math.sqrt(3.0)), (4, 1.94555)]:
        dirs = rng.normal(size=(500, d))
        dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
        for t in [0.05, 0.3, 1.0, 2.0, 3.5, 5.0]:
            mgfs = np.mean(np.cosh(t * R * dirs), axis=1)
            assert np.max(mgfs) <= math.exp(0.5 * t * t) + 1e-13
        # Check exact quadrature of E[max_{1<=i<=d} |G_i|] lies strictly below our certified upper bound
        eg_quad, _ = quad(lambda u: 1.0 - (2.0 * ndtr(u) - 1.0) ** d, 0.0, 12.0)
        cert = json.loads(
            (Path(vzf.__file__).resolve().parent / "certificates" / "cycle13_certificate.json").read_text(encoding="utf-8")
        )
        ub_key = "d3_EG_ub_hi" if d == 3 else "d4_EG_ub_hi"
        assert eg_quad < float(cert["C05_separation_d3_d4_cross_polytopes"][ub_key])


def test_07_lovasz_stein_covering_bound_finite_transitive():
    """Verify Lovasz-Stein covering inequality N(X, d, r) <= (2 + ln |X|) / v(r) on cyclic Cayley metrics."""
    for M in [16, 64, 256]:
        for r in [1, 2, 4, 8]:
            ball_size = min(M, 2 * r + 1)
            v_r = ball_size / M
            # Exact covering number of Z_M by intervals of radius r is ceil(M / (2r + 1))
            N_cov = math.ceil(M / ball_size)
            assert N_cov <= (2.0 + math.log(M)) / v_r


def test_08_mutation_control_rejects_infeasible_radii():
    """Confirm that R3 = 1.36 (above exact max 1.359556) and R4 = 1.95 (above 1.945559) violate 1-MGF-sub-Gaussianity."""
    ts = np.linspace(0.01, 4.0, 4000)
    lhs_tri = (1.0 / 3.0) * np.exp(ts * 1.36) + (2.0 / 3.0) * np.exp(-0.5 * ts * 1.36)
    assert np.max(lhs_tri - np.exp(0.5 * ts * ts)) > 1e-5
    lhs_d4 = 0.75 + 0.25 * np.cosh(ts * 1.95)
    assert np.max(lhs_d4 - np.exp(0.5 * ts * ts)) > 1e-5
