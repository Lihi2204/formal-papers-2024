# Formalization of `arXiv:2408.16483`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Novel Interpolation-Based Method for Solving the One-Dimensional Wave Equation on a Domain with a Moving Boundary* by Michiel Lassuyt, Emma Vancayseele, Wouter Deleersnyder, David Dudal, Sebbe Stouten, and Koen Van Den Abeele (`arXiv:2408.16483`; published in *Z. Angew. Math. Phys.* 76, 117 (2025)).

## Source & Attribution

- **Title**: *A Novel Interpolation-Based Method for Solving the One-Dimensional Wave Equation on a Domain with a Moving Boundary*
- **Author(s)**: Michiel Lassuyt, Emma Vancayseele, Wouter Deleersnyder, David Dudal, Sebbe Stouten, Koen Van Den Abeele
- **Copyright**: Copyright © 2025 Michiel Lassuyt, Emma Vancayseele, Wouter Deleersnyder, David Dudal, Sebbe Stouten, Koen Van Den Abeele (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16483 (`arXiv:2408.16483v5`); DOI: https://doi.org/10.1007/s00033-025-02499-6; Z. Angew. Math. Phys. 76, 117 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2408_16483` and are re-exported by [`Papers/arxiv_2408_16483.lean`](Papers/arxiv_2408_16483/).

| Module | Paper Sections | Contents |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2408_16483/Defs.lean) | Sec. 2 (Eqs. 1–7) | Moving-boundary 1D wave equation, d'Alembert representation, Moore's conformal transformation `(s, τ)`, general $C^2$ conformal invariance of the wave operator and null-coordinate equivalence, eigenmode series Eq. (4), generalized Fourier coefficients Eqs. (5)–(6) with change-of-variables wiring, and initial compatibility conditions Eq. (7). |
| [`AnalyticalMethods.lean`](Papers/arxiv_2408_16483/AnalyticalMethods.lean) | Sec. 3.1–3.3.1 (Eqs. 8–14, Table 1) | Linear moving boundary `L(t) = L₀ + v t` and exact conformal map Eq. (8) (including monotonicity for both `0 < v < 1` and `-1 < v < 0`), inverse method ODE Eq. (9) and Table 1 hyperbolic sine benchmark, Moore's perturbation PDE constraint Eq. (11) and recursion Eq. (13), and convergence of Moore's series for linear motion Eq. (14). |
| [`NumericalAndErrorBounds.lean`](Papers/arxiv_2408_16483/NumericalAndErrorBounds.lean) | Sec. 4–5, App. A (Eqs. 17–19, Tables 2–3) | Characteristic monotonicity, initial quadratic seed, backtracing Eq. (17), IMR region-boundary sequence `t̂_i` and no-extrapolation property, IMC characteristic reflection solution and Eq. (1) verification, Table 2 initial conditions, error metrics (`ε_IC`, `ε_{BC,R}`, `ε_{BC,w}`, `ε_RMS`), counterexamples and repair for the `main.tex:380, 502` sign discrepancy (see [Formalization Notes](#formalization-notes)), and Appendix A global error upper bound and sharpness/attainability wired directly to `truncatedEigenmodeWave`. |
| [`MooreExpSetup.lean`](Papers/arxiv_2408_16483/MooreExpSetup.lean) | Sec. 3.3.2 (Eqs. 15–16) | Exponentially decreasing boundary `L(t) = e^{-kt}`, induction for `γ_ℓ(t)`, rescaled recurrence Eq. (15), counterexample and repair for the initial value `c̃_0 = -1` (see [Formalization Notes](#formalization-notes)), asymptotic generating function `π z / sin(π z)`, and integrated terms `α_ℓ(ξ)`. |
| [`MooreExpBounds.lean`](Papers/arxiv_2408_16483/MooreExpBounds.lean) | Sec. 3.3.2 (analysis) | Normalized sequence `S_ℓ = a_ℓ (π e)^{2ℓ}`, finite-`ℓ` kernel `K(ℓ, i)`, residual `ρ_ℓ`, exact convolution inversion `S_n = ∑ β_{n-ℓ} ρ_ℓ`, first-difference identity, and elementary calculus/Taylor bounds on `1 - K(n, i)`. |
| [`MooreExpBaseCases.lean`](Papers/arxiv_2408_16483/MooreExpBaseCases.lean) | Sec. 3.3.2 (base cases) | Kernel-verified pure integer interval arithmetic bounds for `S_ℓ` and `ρ_ℓ` on `0 ≤ ℓ ≤ 34`. |
| [`MooreDivergence.lean`](Papers/arxiv_2408_16483/MooreDivergence.lean) | Abstract & Sec. 3.3.2 | Geometric tail bounds, uniform-in-`N` kernel quadratic envelopes, strong induction for `n ≥ 35`, super-exponential lower bound on `|c_ℓ|`, non-convergence of `c̃_ℓ (π e)^{2ℓ} x^{2ℓ}` for `|x| ≥ 1`, and unconditional divergence of Moore's series `∑ α_ℓ(ξ)` for all `k > 0` and `ξ ≠ 0`. |

## Headline Formalized Theorems

- **Conformal invariance & eigenmode solution** (`Defs.lean`): `waveOperator_dAlembertWave`, `waveOperator_fromNullCoords`, `waveOperator_conformal_pullback`, `waveOperator_conformal_pullback_nonvacuous`, `conformalS_strictMono_and_mem_Ioo`, `eigenmodeXT_right_boundary`, `seriesEigenmodeWave_boundary`, `fourierCoeffC_eq_integral_fourierPsi`, `fourierPsi_boundary_eq_of_compatible`.
- **Exact analytical solutions & Moore's linear convergence** (`AnalyticalMethods.lean`): `linearConformalR_satisfiesRConditionOn`, `linearConformalR_strictMonoOn`, `linearConformalR_strictMonoOn_neg`, `deriv_length_eq_inverseMethodVelocity`, `sinhConformalR_satisfiesRCondition`, `moore_g_pde_constraint`, `hasSum_mooreLinearAlpha`, `tendsto_mooreLinearTruncatedR_boundary_eq`.
- **Numerical methods, IMC solution & Appendix A sharp error bounds** (`NumericalAndErrorBounds.lean`): `quadraticSeedR_c1_gluing`, `backtracing_R_eq`, `strictMono_tHat`, `strictMono_regionBoundaryXi`, `isMovingBoundaryWaveSolution_characteristicWave`, `amplitude_error_le_bound`, `amplitude_error_bound_attained_in_reflection_interval`, `eigenmode_amplitude_error_le_bound`, `eigenmode_amplitude_error_bound_attained_in_reflection_interval`, `wApproxEigenmodePaper_counterexample`, `wTildeInitialPaper_upper_bound_counterexample`.
- **Exponential boundary erratum & unconditional Moore divergence** (`MooreExpSetup.lean`, `MooreDivergence.lean`):
  - `mooreExpTildeCoeff_zero_ne_one` and `mooreExpTildeCoeff_paper_init_counterexample` (sign discrepancy at `main.tex:242-245`, repaired with `c̃_0 = -1`).
  - `hasSum_mooreExpApprox_eq_pi_div_sin`: $\sum_{\ell=0}^\infty d_\ell (\pi e)^{2\ell} z^{2\ell} = \frac{\pi z}{\sin(\pi z)}$ for $0 < |z| < 1$.
  - `not_tendsto_mooreExpTildeCoeff_mul_pow`: $\tilde{c}_\ell (\pi e)^{2\ell} x^{2\ell} \not\to 0$ for all $|x| \ge 1$.
  - `tendsto_abs_mooreExpAlpha_atTop` and `not_summable_mooreExpAlpha`: $|\alpha_\ell(\xi)| \to \infty$ and $\sum_{\ell=0}^\infty \alpha_\ell(\xi)$ diverges for every $k > 0$ and $\xi \ne 0$.
  - `moore_analytic_not_sufficient_for_convergence`: there exists a globally analytic, strictly positive boundary $L$ with $|\dot{L}(t)| < 1$ on $[0, \infty)$ for which Moore's perturbation series diverges at every $\xi \ne 0$.

## Scope

- **Scope**: All mathematical definitions, identities, analytical solutions, numerical method properties, Appendix A error bounds, and the Section 3.3.2 divergence counterexample in `main.tex` are formalized. Empirical plots, floating-point runtime measurements, and benchmark figures in Sections 4–5 are experimental illustrations outside formal theorem scope.
- **Errata**: Two sign discrepancies in `main.tex` — the initial condition for $\tilde{c}_0$ (`main.tex:242-245`) and the signs of $w_{\text{approx}}(\xi)$ and $\tilde{w}(\xi)$ (`main.tex:380, 502`) — are documented with machine-checked counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Formalization Notes

This file records discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2408.16483`, *Z. Angew. Math. Phys.* 76, 117 (2025)) during formalization.

### 1. Initial Value $\tilde{c}_0$ in the Rescaled Recurrence (Section 3.3.2, `main.tex:242-245`)

- **Location**: `main.tex`, lines 242–245 (`arXiv:2408.16483`), immediately preceding and including Eq. (15).
- **Compiled statement**: The paper sets $c_\ell = (-1)^\ell (2\ell - 1)^{2\ell - 1} \tilde{c}_\ell$ and states "such that $\tilde{c}_0 = 1$ and for $\ell \ge 1$:
  $$\tilde{c}_\ell = \sum_{i = 1}^\ell \left(\frac{2\ell - 2i - 1}{2\ell - 1}\right)^{2\ell - 1} \frac{(-1)^{i+1}}{(2i+1)!} \tilde{c}_{\ell - i}.\text{"}$$
- **Discrepancy**: Evaluating the scaling relation at $\ell = 0$ gives
  $$(-1)^0 (2 \cdot 0 - 1)^{2 \cdot 0 - 1} = (-1)^{-1} = -1,$$
  so the initial condition $c_0 = 1$ (from $\gamma_0(t) = 1 / L(t) = e^{kt}$) requires $\tilde{c}_0 = -1$, not $\tilde{c}_0 = 1$. Moreover, substituting $\tilde{c}_0 = 1$ into Eq. (15) at $\ell = 1$ yields
  $$\tilde{c}_1 = \left(\frac{2 \cdot 1 - 2 \cdot 1 - 1}{2 \cdot 1 - 1}\right)^{1} \frac{(-1)^2}{3!} \cdot 1 = -\frac{1}{6},$$
  whereas $c_1 = -\frac{1}{6}$ from $c_\ell = -\sum_{i=1}^\ell \frac{(2\ell - 2i - 1)^{2i}}{(2i+1)!} c_{\ell - i}$ requires $\tilde{c}_1 = (-1)^{-1} \cdot 1^{-1} \cdot c_1 = +\frac{1}{6}$.
- **Machine-checked counterexamples** (`Papers/arxiv_2408_16483/MooreExpSetup.lean`, standard Lean axioms):
  - `Papers.arxiv_2408_16483.mooreExpTildeCoeff_zero_ne_one`: proves `¬ (mooreExpCoeff 0 = (-1 : ℝ) ^ (0 : ℕ) * (2 * (0 : ℝ) - 1) ^ ((-1 : ℤ)) * (1 : ℝ))`, paired with `Papers.arxiv_2408_16483.mooreExpTildeCoeff_zero` (`mooreExpTildeCoeff 0 = -1`).
  - `Papers.arxiv_2408_16483.mooreExpTildeCoeff_paper_init_counterexample`: proves there is no sequence `f : ℕ → ℝ` simultaneously satisfying `f 0 = 1`, Eq. (15) at `ℓ = 1`, and `c_1 = (-1)^1 (2·1 - 1)^1 f 1`.
- **Sharp repair and downstream impact**: Replacing $\tilde{c}_0 = 1$ with $\tilde{c}_0 = -1$ makes Eq. (15) hold identically for all $\ell \ge 1$ (`mooreExpTildeCoeff_rec`), and equivalently the sign-normalized sequence $a_0 = 1$, $a_\ell = \tilde{c}_\ell$ ($\ell \ge 1$) satisfies the unsigned recurrence (`expTildeNorm_rec`) matching the $\pi z / \sin(\pi z)$ approximation. Every downstream asymptotic and divergence result in Section 3.3.2 and the abstract holds unconditionally under this repair (`Papers/arxiv_2408_16483/MooreDivergence.lean`).

### 2. Sign of $w_{\text{approx}}(\xi)$ and $\tilde{w}(\xi)$ (Section 5.1 & Appendix A, `main.tex:380, 502`)

- **Location**: `main.tex`, line 380 (Section 5.1) and lines 501–502 (Appendix A) (`arXiv:2408.16483`).
- **Compiled statements**:
  - From Eq. (4) (`main.tex:99`), the truncated eigenmode wave solution is
    $$u_{\text{approx}}(x, t) = \sum_{\substack{n = -n_{\max} \\ n \ne 0}}^{n_{\max}} C_n \left(e^{-i \pi n R(t - x)} - e^{-i \pi n R(t + x)}\right),$$
    and `main.tex:319, 496` writes $u_{\text{approx}}(x, t) = w_{\text{approx}}(t - x) - w_{\text{approx}}(t + x)$.
  - However, `main.tex:502` prints a minus sign inside the sum,
    $$w_{\text{approx}}(\xi) = \sum_{\substack{n = -n_{\max} \\ n \ne 0}}^{n_{\max}} -C_n e^{-i \pi n R(\xi)},$$
    and `main.tex:380` correspondingly prints
    $$\tilde{w}(\xi) = \sum_{\substack{n = -n_{\max} \\ n \ne 0}}^{n_{\max}} C_n e^{-i \pi n R(\xi)} - \frac{1}{2}\left(f(\xi) + \int_0^\xi g(x)\,dx\right).$$
- **Discrepancy**: Matching $u_{\text{approx}}(x, t) = w_{\text{approx}}(t - x) - w_{\text{approx}}(t + x)$ against Eq. (4) requires $w_{\text{approx}}(\xi) = +\sum_{n \ne 0} C_n e^{-i \pi n R(\xi)}$ (no minus sign on $C_n$). With $w_{\text{exact}}(\xi) = -\frac{1}{2}(f(\xi) + \int_0^\xi g(x)\,dx)$ (`main.tex:321, 506`), the difference $\tilde{w}(\xi) = w_{\text{exact}}(\xi) - w_{\text{approx}}(\xi)$ is
  $$\tilde{w}(\xi) = -\frac{1}{2}\left(f(\xi) + \int_0^\xi g(x)\,dx\right) - \sum_{\substack{n = -n_{\max} \\ n \ne 0}}^{n_{\max}} C_n e^{-i \pi n R(\xi)},$$
  whereas `main.tex:380` computes $w_{\text{exact}}(\xi) + w_{\text{approx}}(\xi)$. On the exact standing mode $L(t) \equiv 1$, $R(\xi) = \xi$, $f(x) = \sin(\pi x)$, $g(x) = 0$, $n_{\max} = 1$, Eq. (5) gives $C_1 = -i/4$ and $C_{-1} = i/4$, for which $u_{\text{approx}} \equiv u_{\text{exact}}$ identically (true amplitude error $0$). Yet the literal `main.tex:502` profile gives $w_{\text{approx}}^{\text{paper}}(0 - 1/2) - w_{\text{approx}}^{\text{paper}}(0 + 1/2) = -1 \ne 1 = u_{\text{approx}}(1/2, 0)$, and the literal `main.tex:380` profile evaluates to $\tilde{w}^{\text{paper}}(1/2) = -1 \ne 0$ (refuting sharpness). Conversely, for sign-flipped coefficients $C'_n = -C_n$, $\tilde{w}^{\text{paper}} \equiv 0$ identically (giving literal bound $M = 0$), while $|u_{\text{exact}}(1/2, 0) - u_{\text{approx}}(1/2, 0)| = 2 > 0$ (refuting the upper bound `main.tex:512`).
- **Machine-checked counterexamples** (`Papers/arxiv_2408_16483/NumericalAndErrorBounds.lean`, standard Lean axioms):
  - `Papers.arxiv_2408_16483.fourierCoeffC_sin_mode`: evaluates Eq. (5) to $C_1 = -i/4$ and $C_{-1} = i/4$ on $L \equiv 1$, $R = \mathrm{id}$, $f(x) = \sin(\pi x)$, $g \equiv 0$.
  - `Papers.arxiv_2408_16483.wApproxEigenmodePaper_counterexample`: refutes `main.tex:496, 502` ($w_{\text{approx}}^{\text{paper}}(0 - 1/2) - w_{\text{approx}}^{\text{paper}}(0 + 1/2) \ne u_{\text{approx}}(1/2, 0)$) and `main.tex:380, 515` ($\tilde{w}^{\text{paper}}(1/2) = -1$ while repaired $\tilde{w} \equiv 0$).
  - `Papers.arxiv_2408_16483.wTildeInitialPaper_upper_bound_counterexample`: for $C'_n = -C_n$, proves $\tilde{w}^{\text{paper}} \equiv 0$ (`amplitudeErrorBound = 0`) while $|u_{\text{exact}}(1/2, 0) - u_{\text{approx}}(1/2, 0)| = 2$, refuting `main.tex:512` under literal `main.tex:380`.
- **Sharp repair and downstream impact**: Using the repaired definitions `wApproxEigenmode` ($+C_n$) and `wTildeInitial` ($w_{\text{exact}} - w_{\text{approx}}$), `wApproxEigenmode_sub_eq_truncatedEigenmodeWave` holds in exact `(t - x) - (t + x)` order, and all Appendix A upper-bound and repeated-attainability theorems hold directly for `truncatedEigenmodeWave` (`eigenmode_amplitude_error_le_bound`, `eigenmode_amplitude_error_bound_attained_in_reflection_interval`). (We also note a benign typographical omission in `main.tex:519`, which prints $t_2 - L(t_2) = L(t_1)$ in place of the Section 4.2.1 region-boundary recurrence $t_2 - L(t_2) = t_1 + L(t_1)$ from `main.tex:309`; the formalization uses the exact `IsRegionBoundarySeq` recurrence.)
