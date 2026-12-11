# Explicit Universal Constants for van Handel's Sub-Gaussian Convex-Order Comparison Theorem

Companion verification repository for AIRR paper **`ARR-2026-27GQPERYZH9D1V2B`** (*Explicit Universal Constants, Tensor-Power Stationary Chaining, Exact Tail-to-MGF Equivalence, and Strict Dimensional Separation for van Handel's Sub-Gaussian Convex-Order Comparison Theorem*).

- **Sovereign AIRR Record:** https://airr.science/papers/ARR-2026-27GQPERYZH9D1V2B/
- **License:** MIT (code) / CC-BY-4.0 (manuscript) / CC0-1.0 (certificates)

## Principal Certified Results

| Quantity | Certified Bound | Certificate / Proof |
|---|---|---|
| Stationary Fernique constant $1/C_{\mathrm{Fern}}^\star$ | $\le 5.6023004 < 5.61$ ($\rho^\star \approx 29.7927$) | `C01`, Lean 4.36.0 |
| Stationary Dudley–Fernique ratio $C_{\mathrm{DF}}^\star$ | $\le 21.536537 < 21.54$ | `C01`, Lean 4.36.0 |
| Universal MGF constant $c_{\mathrm{mgf}}^\infty$ | $\in [1.326455,\; 21.536537]$ | `C01`, `C05` |
| Sharp symmetric tail-to-MGF $\sigma_{\mathrm{sym}}^\star$ | $= \sqrt{2 + 2\ln 2} = 1.840189\dots$ | `C02`, Lean 4.36.0 |
| Sharp general tail-to-MGF $\sigma_{\mathrm{tail}\to\mathrm{mgf}}^\star$ | $\in [1.87699043,\; 1.87699068]$ | `C03`, Lean 4.36.0 |
| Exact 1D symmetric tail constant $c_{\mathrm{tail}}^{\mathrm{sym}}(1)$ | $= \sqrt{\pi\ln 2} + 2\pi(1-\Phi(\sqrt{2\ln 2})) = 2.22660546\dots$ | `C02`, Lean 4.36.0 |
| Universal symmetric tail constant $c_{\mathrm{tail}}^{\mathrm{sym},\infty}$ | $\le 39.631292 < 39.64$ | `C02`, Lean 4.36.0 |
| Universal general tail constant $c_{\mathrm{tail}}^\infty$ | $\le 40.423880 < 40.43$ | `C03`, Lean 4.36.0 |
| $d \ge 2$ regular triangle separation $c_{\mathrm{mgf}}(d)$ | $\ge 1.311696 > \sqrt{\pi/2}$ (`+4.66%`) | `C04`, Lean 4.36.0 |
| $d \ge 3$ computer-free octahedron $c_{\mathrm{mgf}}^{\mathrm{sym}}(d)$ | $\ge \frac{\sqrt{3}\pi^{3/2}}{12\arctan(1/\sqrt{2})} = 1.305841\dots > \sqrt{\pi/2}$ (`+4.19%`) | `C05`, Lean 4.36.0 |
| $d \ge 4$ symmetric cross-polytope $c_{\mathrm{mgf}}^{\mathrm{sym}}(d)$ | $\ge 1.326455 > \sqrt{\pi/2}$ (`+5.84%`) | `C05`, Lean 4.36.0 |

## Independent Machine Verification

1. **Zero-Float 35-Digit Interval Certifier (`verify_zero_float.py`):**
   ```bash
   python verify_zero_float.py
   ```
   Enforces `AST_AUDIT=(0, 0, 0)` (zero floating-point literals, zero `float()` casts, zero `math`/`numpy`/`scipy` imports) and certifies `C01`–`C05` across all infinite domains (`CERT_SHA256=cc825b3477a3a5ea3da528d5ff4e17e44a960c7100724814d5d6217ab09040d9`, `ALL_CERTIFICATES_PASS=TRUE`).

2. **Adversarial Test Suite (`test_adversarial.py`):**
   ```bash
   pytest -v -W error test_adversarial.py
   ```
   `8/8` tests pass (exact moment identity, independent `scipy.quad` cross-check, Newton-identities sweep over 360 angles, 500-direction spherical stress tests in $\mathbb{R}^3/\mathbb{R}^4$, Lovász–Stein Cayley check, and negative mutation controls).

3. **Standalone `Init`-Only Lean 4.36.0 Formalization (`SubgaussianConvexOrder.lean`):**
   ```bash
   lean -DwarningAsError=true SubgaussianConvexOrder.lean
   ```
   `45/45` theorems compile cleanly with zero external imports, zero `sorryAx`, and zero `Lean.ofReduceBool`.
