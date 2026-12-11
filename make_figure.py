#!/usr/bin/env python3
"""Generate publication-grade 4-panel figure fig_subgaussian_cx.png for Cycle 13."""
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import ndtr
from scipy.integrate import quad

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 220,
})

fig, axes = plt.subplots(2, 2, figsize=(11.4, 8.2))
fig.subplots_adjust(left=0.075, right=0.97, top=0.895, bottom=0.08, wspace=0.28, hspace=0.36)

# ------------------------------------------------------------------
# Panel (a): Stationary Dudley-Fernique Constant C_DF(rho) vs rho
# ------------------------------------------------------------------
ax = axes[0, 0]
rhos = np.geomspace(4.5, 160.0, 600)
C_up = math.e * math.sqrt(2.0)
C_fern = ((1.0 - np.sqrt(math.sqrt(2.0) / (rhos - 1.0))) ** 2) / np.log(rhos)
C_DF = C_up / C_fern
inv_C_fern = 1.0 / C_fern

rho_star = 29.792656115
C_DF_star = C_up / (((1.0 - math.sqrt(math.sqrt(2.0) / (rho_star - 1.0))) ** 2) / math.log(rho_star))

ax.plot(rhos, C_DF, color="#1b4965", lw=2.1, label=r"$C_{\mathrm{DF}}(\rho) = e\sqrt{2}/C_{\mathrm{Fern}}(\rho)$")
ax.plot(rhos, inv_C_fern, color="#ca6702", lw=1.8, ls="--", label=r"$1/C_{\mathrm{Fern}}(\rho)$ (Fernique const.)")
ax.axhline(C_DF_star, color="#1b4965", lw=0.9, ls=":", alpha=0.8)
ax.scatter([rho_star], [C_DF_star], color="#ae2012", s=42, zorder=5)
ax.annotate(
    r"$\rho^\star \approx 29.79$" + "\n" + r"$C_{\mathrm{DF}}^\star \approx 21.5365$",
    xy=(rho_star, C_DF_star),
    xytext=(46.0, 29.5),
    arrowprops=dict(arrowstyle="->", color="#ae2012", lw=1.1),
    fontsize=8.5,
    color="#ae2012",
    bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#ae2012", alpha=0.9),
)
ax.set_xscale("log")
ax.set_ylim(0, 52)
ax.set_xlabel(r"Geometric scale ratio $\rho$")
ax.set_ylabel("Universal constant")
ax.set_title(r"(a) Tensor-Power Stationary Chaining ($C_{\mathrm{DF}}^\star < 21.54$)")
ax.grid(True, which="both", alpha=0.22)
ax.legend(loc="upper right", frameon=True, framealpha=0.92)

# ------------------------------------------------------------------
# Panel (b): Exact Tail-to-MGF Equivalence Curve S(lambda)
# ------------------------------------------------------------------
ax = axes[0, 1]
t0 = math.sqrt(2.0 * math.log(2.0))
r_star = 1.803338389684
sqrt2pi = math.sqrt(2.0 * math.pi)

def int_piece(a, b, s):
    t1 = 2.0 * math.exp(-0.5 * a * a + s * a)
    t2 = 0.0 if math.isinf(b) else 2.0 * math.exp(-0.5 * b * b + s * b)
    pb = 1.0 if math.isinf(b) else ndtr(b - s)
    pa = ndtr(a - s)
    return t1 - t2 + 2.0 * s * math.exp(0.5 * s * s) * sqrt2pi * (pb - pa)

lams = np.linspace(0.01, 3.0, 400)
S_sym = []
S_gen = []
for lam in lams:
    m_sym = math.cosh(lam * t0) + lam * math.exp(0.5 * lam * lam) * sqrt2pi * (ndtr(lam - t0) - ndtr(-lam - t0))
    m_gen = int_piece(t0, r_star, -lam) + int_piece(r_star, float("inf"), lam)
    S_sym.append(2.0 * math.log(m_sym) / (lam * lam))
    S_gen.append(2.0 * math.log(m_gen) / (lam * lam))

ax.plot(lams, S_gen, color="#9b2226", lw=2.1, label=r"General bang-bang $X^\star$ ($\sigma^\star \approx 1.8770$)")
ax.plot(lams, S_sym, color="#005f73", lw=1.9, ls="--", label=r"Symmetric $X_{\mathrm{sym}}$ ($\sigma_{\mathrm{sym}}^\star = \sqrt{2+2\ln 2}$)")
ax.axhline(2.309515 ** 2, color="#6c757d", lw=1.4, ls=":", label=r"Davis–Power $c_0^2 \approx 5.3339$")
ax.scatter([0.267233], [3.523093], color="#9b2226", s=38, zorder=5)
ax.annotate(
    r"Peak $3.5231$ at $\lambda^\star \approx 0.267$",
    xy=(0.267233, 3.523093),
    xytext=(0.75, 4.18),
    arrowprops=dict(arrowstyle="->", color="#9b2226", lw=1.1),
    fontsize=8.3,
    color="#9b2226",
    bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#9b2226", alpha=0.9),
)
ax.set_ylim(1.8, 5.75)
ax.set_xlabel(r"Exponential tilt $\lambda$")
ax.set_ylabel(r"$S(\lambda) = \frac{2}{\lambda^2}\ln \mathbb{E}[e^{\lambda X}]$")
ax.set_title(r"(b) Exact Tail-to-MGF Constant ($-18.73\%$ vs $c_0$)")
ax.grid(True, alpha=0.22)
ax.legend(loc="lower right", frameon=True, framealpha=0.92)

# ------------------------------------------------------------------
# Panel (c): Strict Multidimensional Separation c_mgf(d) vs sqrt(pi/2)
# ------------------------------------------------------------------
ax = axes[1, 0]
ds_cross = [1, 2, 3, 4, 5, 6, 8, 10]
lbs_cross = [1.253314, 1.253314, 1.305841, 1.328273, 1.325479, 1.317920, 1.301999, 1.288556]
ds_simp = [1, 2, 3, 4, 5, 7, 9]
lbs_simp = [1.253314, 1.311702, 1.322727, 1.322622, 1.319102, 1.309694, 1.300475]
sqrt_pi_2 = math.sqrt(math.pi / 2.0)

ax.axhline(sqrt_pi_2, color="#495057", lw=1.6, ls="--", label=r"1D sharp $\sqrt{\pi/2} \approx 1.2533$ (Zhang 2026)")
ax.plot(ds_cross, lbs_cross, "o-", color="#1d3557", lw=2.0, ms=5.5, label=r"Symmetric cross-polytope $\pm R_d e_I$")
ax.plot(ds_simp, lbs_simp, "s--", color="#2a9d8f", lw=1.9, ms=5.2, label=r"Regular $d$-simplex $R_{d+1}^{\mathrm{simp}} v_I$")
ax.annotate(
    r"$d=4$: $1.3283$" + "\n" + r"($+5.98\%$)",
    xy=(4, 1.328273),
    xytext=(5.4, 1.331),
    arrowprops=dict(arrowstyle="->", color="#1d3557", lw=1.0),
    fontsize=8.2,
    color="#1d3557",
)
ax.annotate(
    r"$d=2$: $1.3117$",
    xy=(2, 1.311702),
    xytext=(1.15, 1.328),
    arrowprops=dict(arrowstyle="->", color="#2a9d8f", lw=1.0),
    fontsize=8.2,
    color="#2a9d8f",
)
ax.set_xlim(0.7, 10.4)
ax.set_ylim(1.235, 1.352)
ax.set_xticks(range(1, 11))
ax.set_xlabel(r"Dimension $d$")
ax.set_ylabel(r"Lower bound on $c_{\mathrm{mgf}}(d)$")
ax.set_title(r"(c) Strict Dimensional Separation ($c_{\mathrm{mgf}}(d) > \sqrt{\pi/2}$)")
ax.grid(True, alpha=0.22)
ax.legend(loc="lower right", frameon=True, framealpha=0.92)

# ------------------------------------------------------------------
# Panel (d): Log-MGF Deficit ln M(t) - t^2/2 <= 0 for Extremal Polytopes
# ------------------------------------------------------------------
ax = axes[1, 1]
ts = np.linspace(0.0, 3.8, 500)
R3_tri = 1.35955
R4_cross = 1.94555
def_tri = np.log((np.exp(ts * R3_tri) + 2.0 * np.exp(-0.5 * ts * R3_tri)) / 3.0) - 0.5 * ts * ts
def_oct = np.log((2.0 + np.cosh(ts * math.sqrt(3.0))) / 3.0) - 0.5 * ts * ts
def_d4 = np.log(0.75 + 0.25 * np.cosh(ts * R4_cross)) - 0.5 * ts * ts

ax.axhline(0.0, color="#212529", lw=1.0, ls="-")
ax.plot(ts, def_tri, color="#2a9d8f", lw=2.0, label=r"$d=2$ triangle ($R_3 = 1.35955$)")
ax.plot(ts, def_oct, color="#e76f51", lw=1.9, ls="--", label=r"$d=3$ exact octahedron ($R = \sqrt{3}$)")
ax.plot(ts, def_d4, color="#1d3557", lw=2.0, ls="-.", label=r"$d=4$ cross-polytope ($R_4 = 1.94555$)")
ax.set_xlim(0.0, 3.8)
ax.set_ylim(-1.6, 0.14)
ax.set_xlabel(r"Tilt parameter $t$")
ax.set_ylabel(r"$\ln \mathbb{E}[e^{t \langle a^\star, X \rangle}] - \frac{1}{2} t^2$")
ax.set_title(r"(d) Certified $1$-MGF-Sub-Gaussian Deficit ($\leq 0$ for all $t \geq 0$)")
ax.grid(True, alpha=0.22)
ax.legend(loc="lower left", frameon=True, framealpha=0.92)

fig.suptitle(
    "Explicit Universal Constants, Tail-to-MGF Equivalence, and Multidimensional Separation for Sub-Gaussian Convex Order",
    fontsize=11.5,
    fontweight="bold",
    y=0.968,
)
plt.savefig("fig_subgaussian_cx.png", dpi=220)
print("SAVED fig_subgaussian_cx.png")
