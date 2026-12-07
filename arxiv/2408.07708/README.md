# On the Hartree--Fock Eigenvalue Problem (`arXiv:2408.07708`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section records the mathematical discrepancies, missing hypotheses, regularity adjustments, and minor typographical issues identified while formalizing R. A. Zalik, *On the Hartree--Fock Eigenvalue Problem* (`f.tex`, `arXiv:2408.07708`, updated 2025-11-14). Equation numbers below follow the compiled numbering of `f.tex` (Eqs. (1)–(14); the display in Theorem 6(a) at `f.tex:540–542` is unnumbered). Each falsifiable discrepancy has a corresponding counterexample or discrepancy theorem (proved under standard Lean axioms) in `Papers.arxiv_2408_07708.Errata` or `Papers.arxiv_2408_07708.PoissonErrata`.

### Summary Table

| # | Source Location | Discrepancy / Adjustment | Formal Resolution |
|---|---|---|---|
| 1 | `f.tex:212` (Eq. (2)), `f.tex:417` (Eq. (10)), `f.tex:443` (Eq. (11)), `f.tex:454` (Eq. (13)), `f.tex:540–542` (unnumbered display in Theorem 6(a)) | Multiplying Eq. (1) by `-2` yields `-2 ε_a ψ_a`, whereas Eq. (2) prints `-ε_a ψ_a`; the missing factor `2` propagates to Eqs. (10), (11), (13), and the unnumbered display in Theorem 6(a) (which also drops `2` before `∑_c (s_{a,c} ψ_c) * P_t`) | Repaired `2 * ε a` and `2 * ∑ c, ...` in `IsReducedHartreeFockEq`, `thm3`, `thm4a`, `thm4c`, `thm6a`; literal Eq. (2) and Theorem 6(a) discrepancies proved in `not_isPaperReducedHartreeFockEq_of_isHartreeFockEq`, `eq2_discrepancy_gaussianOrbitals2`, `thm6a_factor_two_discrepancy`, `thm6a_gaussianOrbital0_discrepancy` |
| 2 | `f.tex:197` (Theorem 1), `f.tex:223` | `lim_{x → ∞} ψ_a(x) = 0` alone does not imply `ψ_a ∈ L¹(ℝ³)` or `h_τ ψ_a ∈ L¹(ℝ³)`, and the multi-orbital proof of `∇² ψ_a ∈ L¹` also requires `ψ_c ∈ L¹` for all `c` appearing in the exchange sum `2 ∑_c s_{a,c} ψ_c` | `thm1` requires `∀ c, MemLp (ψ c) 1 volume` (with `n = 1` specialization `thm1_memLp_one_coordLaplacian_single`); counterexample `invOneAddNormSqOrbital` (`ψ(x) = π⁻¹(1 + ‖x‖²)⁻¹`) formalized in `isClosedShellOrbitals_invOneAddNormSqOrbital`, `tendsto_cocompact_invOneAddNormSqOrbital`, `not_memLp_one_invOneAddNormSqOrbital`, `not_memLp_one_coulombKernelShift_mul_invOneAddNormSqOrbital` |
| 3 | `f.tex:230` (Eq. (4)) | Applying Cauchy–Schwarz to `∫_{|s|≤1} |s|⁻² |ψ_a(s+τ)|² ds` gives mismatched exponents (with a divergent `∫_{|s|≤1} |s|⁻⁴ ds`) rather than `4π` | `integral_sq_coulombKernel_ball_one` proves the bound directly from `‖ψ_a‖ ≤ 1`; `eq4_cauchySchwarz_counterexample` exhibits `spikeNormalized50` (`‖ψ‖₂ = 1`, `|ψ(0)| > 1`) violating the `4π + 1` bound |
| 4 | `f.tex:411, 423` (Theorem 3) | Theorem 3 states only that second partial derivatives exist "almost everywhere" and asserts `∂_j² ψ_a ∈ L²` from Section 1, whereas invoking Theorem 2 requires second partial differentiability off a closed discrete set `G` (`IsIsolatedPointSet G`), `SecondPartialDifferentiableAt` of `ψ_a ⋆ℂ w` off `G` (`hconv_diff`), and the standing essential boundedness `∂_j² ψ_a ∈ L^∞` (`f.tex:135–136`), while Theorem 1 yields `∇² ψ_a ∈ L²` rather than `∂_j² ψ_a ∈ L²` | `thm3` explicitly assumes `IsIsolatedPointSet G`, `SecondPartialDifferentiableAt` of `ψ_a` and `ψ_a ⋆ℂ w` off `G` (`hconv_diff`), and `∂_j² ψ_a ∈ L^∞`, while using `thm1_memLp_two_coordLaplacian` to avoid any unproved `∂_j² ψ_a ∈ L²` assumption; `thm3_of_thm2b` and `thm3_schwartz` discharge `hconv_diff` and Eq. (7) automatically via Theorem 2(b) |
| 5 | `f.tex:438` (`s_{a,c,ν}`) | Printed `s_{a,c,ν} = (T^*_{a,ν} T_{c,ν}) * h` reverses the conjugation order relative to `s_{a,c} = (ψ^*_c ψ_a) * h` (`f.tex:205`) | `approxExchangeKernel` uses `star (T c s) * T a s`; `exchangeKernel_swap_discrepancy` proves inequality on `complexGaussianOrbitals2` |
| 6 | `f.tex:443–446` (Theorem 4(a), Eq. (11)) | The nonnegative `L²`-norm ratio in Eq. (11) converges to `|2 ε_a|`, which differs from `ε_a` whenever `ε_a ≠ 0` (in particular for negative bound-state eigenvalues), and has `0/0` denominator if `T_{a,ν} * w = 0` (e.g., `w = 0`) | `thm4a` / `thm4a_with_qApprox` assume `ψ_a ⋆ℂ w ≠ 0` in `L²` and conclude convergence to `|2 * ε a|`; `paperThm4aRatio_nonneg`, `paperThm4aRatio_ne_of_neg`, `paperThm4aRatio_denom_zero_and_pos`, `paperThm4aRatio_eq_abs_two_mul_of_thm3` formalize the discrepancy |
| 7 | `f.tex:476` (Theorem 4(c), Eq. (12)) | The proof deduces uniform `L^∞` boundedness `‖T_{a,ν}‖_u ≤ M_a` from uniform convergence of `T_{a,ν} * w` in Eq. (12), which does not hold without extra hypotheses on `T_{a,ν}` | Bypassed via an `L¹ + L²` decomposition of `(s_{a,c,ν} - s_{a,c}) ψ_c` and Young's inequality (`thm4c`); `spikeL2Approx_counterexample` proves `L²` convergence and uniform convergence of convolutions with any `w ∈ L²` while `‖spikeL2Approx ν‖_∞ → ∞` |
| 8 | `f.tex:515` (Theorem 5(a)) | Claims `(∇² + ∂_t²) v = 0` on the closed upper half-space `\overline{R^{d+1}_+}`, where the boundary `t = 0` is not an open domain of differentiability | `thm5a` / `thm5a_complex` restrict harmonicity to the open `upperHalfSpaceSet E`; `closedUpperHalfSpace_not_harmonic` exhibits `f₁ = 1_{B(0,1)}` and `f₂(x) = max (1 - ‖x‖) 0` whose closed extensions fail to be harmonic at `t = 0` |
| 9 | `f.tex:522` (Theorem 5(f)) | Omits `d ≥ 1`: for `d = 0`, `ℝ⁰` is compact so `f ≡ 1` vanishes along `cocompact`, yet its Poisson extension is identically `1` and does not vanish at infinity | `thm5f_cocompact` / `thm5f_unique` require `[Nontrivial E]` (`dim E ≥ 1`); `poissonExtensionClosed_dim_zero_counterexample` exhibits `f ≡ 1` on `EuclideanSpace ℝ (Fin 0)` |
| 10 | `f.tex:540–542` (Theorem 6(a)) | Applying Theorem 3 to the Poisson kernel `P_t` requires the standing orbital regularity hypotheses from `f.tex:135–136` (isolated singularity set `G` and `∂_j² ψ_a ∈ L^∞`) in order to integrate by parts and commute `∇²` with convolution | `thm6a` explicitly includes `IsIsolatedPointSet G`, `SecondPartialDifferentiableAt` of `ψ_a` off `G`, and `∂_j² ψ_a ∈ L^∞` (while verifying all Theorem 2(b) hypotheses for `P_t` in `poissonKernel_admissible_thm2b`) |
| 11 | `f.tex:544` (Theorem 6(b)) | States `‖u_{a,t}‖_∞ ≤ (√2 π t^{3/2})⁻¹`, which is true (`thm6b`) but loose by a factor of `2` relative to Cauchy–Schwarz with `‖P_t‖₂ = (2 √2 π t^{3/2})⁻¹` | Both sharp `thm6b_sharp` (`(2 √2 π t^{3/2})⁻¹`) and stated `thm6b` (`(√2 π t^{3/2})⁻¹`) are proved |

### Additional Minor Source Typos (Proofs / Statements)

- `f.tex:207`: writes `h_{ξ_c}(x)` inside the integral defining `q(x)` (intended `h(x - s)` matching `4 ∑_c s_{c,c}(x)`).
- `f.tex:216`: prints `C(ℝ²)` instead of `C(ℝ³)`.
- `f.tex:239–240`: prints `(∫_{|s|≤1} |s|⁻² ds)^{1/2} = 2√π` (consistent with `‖|s|⁻¹‖_{L²(B(0,1))} = 2√π`, while line 231 had `4π`).
- `f.tex:256`, `f.tex:273`, `f.tex:278`: `∫_{|s|≤1} |s|⁻² ds = 4π`, `∫_{|s|≤M} |s|⁻¹ ds = 2π M²`, and the `L²` Cauchy–Schwarz bound `2√π + 1` in Eq. (5) are mathematically consistent (modulo `|ψ_a| ≤ 1` inside `I_1`).
- `f.tex:305`: Theorem 2 writes `∇² w ∈ L²` and `∂_j² ψ ∈ L^∞` alongside `w ∈ L¹`, whereas `(a)` assumes `∇² ψ ∈ L²` and `(b)` assumes `(1 + |x|)|∂_j w(x)|, (1 + |x|)|∂_j² w(x)| ∈ L^∞`.
- `f.tex:339`, `f.tex:377`: missing factor `1/2` in `ψ_j[x; 0, η, 2η] = D² ψ_j(x, σ_j)` (mean-value remainder is `1/2 ∂_j² ψ(x + σ_j e_j)` since the divided difference divides by `2 η²`, matching Eqs. (8)–(9)).
- `f.tex:431`: `lim_{n → ∞}` instead of `lim_{ν → ∞}`.
- `f.tex:444`: uses `q` instead of `q_ν` in Eq. (11); both `thm4a` (using `q`) and `thm4a_with_qApprox` (using `q_ν`) are proved.
- `f.tex:454`: stray `]` / misparenthesized `(*)` in `([...] *) w` in Eq. (13).
- `f.tex:538`: prints `sup_{x ∈ ℤ³}` instead of `sup_{x ∈ ℝ³}` in Theorem 6.
- `f.tex:550`: prints `ℝ_+^{d+1}` instead of `ℝ_+⁴` in Theorem 6(e).
- `f.tex:555`: stray `f` in `[f ψ_a * ∇² P_t](x)` in Theorem 6(f).

## Source & Attribution

- **Title**: *On the Hartree-Fock Eigenvalue Problem*
- **Author(s)**: Richard A. Zalik (`R. A. Zalik`)
- **Copyright**: Copyright © 2025 Richard A. Zalik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07708 (`arXiv:2408.07708v3`); arXiv math.CA (2025, updated 2025-11-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and formalization notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes in Lean 4 every definition, construction, theorem, and repaired proof argument from R. A. Zalik, *On the Hartree--Fock Eigenvalue Problem* (`f.tex`, `arXiv:2408.07708`), together with reusable harmonic-analysis and upper-half-space Poisson approximate-identity foundations in `PaperLib` and explicit counterexamples (proved under standard Lean axioms) for source discrepancies documented in [Formalization Notes](#formalization-notes).

All declarations in `Papers/arxiv_2408_07708/` are wrapped in `namespace Papers.arxiv_2408_07708` and proved unconditionally under standard Lean axioms. Non-vacuity is established concretely via `gaussianOrbitals2` (`isClosedShellOrbitals_gaussianOrbitals2`, `gaussianOrbitals2_thm2b_hypotheses`, and `gaussianOrbitals2_thm5_nonvacuous`).

## Scope & Source Notes

Several printed statements in `f.tex` omit constant factors or side conditions (`2 ε_a` in Eqs. (2), (10), (11), (13), and the unnumbered display in Theorem 6(a); `∀ c, ψ_c ∈ L¹` in Theorem 1; `|ψ| ≤ 1` in Eq. (4); isolated-singularity `G`, `hconv_diff`, and `∂_j² ψ_a ∈ L^∞` regularity in Theorems 3 and 6(a); `T^*_{a,ν} T_{c,ν}` vs. `ψ^*_c ψ_a` in `s_{a,c,ν}`; `‖T_{a,ν}‖_u ≤ M_a` in Theorem 4(c); open vs. closed half-space in Theorem 5(a); `d ≥ 1` in Theorem 5(f); and a sharp factor of `1/2` in Theorem 6(b)). For every affected result, both the sharp amended theorem and (where the literal formula is falsifiable) an explicit counterexample theorem are proved in `Papers/arxiv_2408_07708/`; see [Formalization Notes](#formalization-notes) for line-by-line documentation.

## Modules

### Reusable `PaperLib` Modules

* `PaperLib.Analysis.HarmonicAnalysis.ConvolutionVanishing`: uniform continuity and `C₀` decay of `L^p ⋆ L^q` (`1 < p, q < ∞`, `1/p + 1/q = 1`, Folland Theorem 8.8) and `L¹ ⋆ C₀` convolutions on finite-dimensional normed spaces.
* `PaperLib.Analysis.HarmonicAnalysis.PoissonApproximateIdentity`: upper half-space Poisson extension `L^p` bounds and convergence (`1 ≤ p < ∞`), uniform convergence for bounded uniformly continuous data, continuous closed half-space extension, `C₀` decay and harmonic uniqueness (`dim E ≥ 1`), spatial Laplacian commutation, and the explicit `L²` norm in `ℝ³`.

### Paper Modules (`Papers.arxiv_2408_07708`)

* `Papers/arxiv_2408_07708.lean`: top-level umbrella re-exporting all seven submodules.
* `Papers/arxiv_2408_07708/Defs.lean`: ambient `Euclid3`, partial derivatives, `coordLaplacian` (bridged to `InnerProductSpace.laplacian`), second-order divided differences, Coulomb and exchange kernels, `IsClosedShellOrbitals`, `IsHartreeFockEq` (Eq. (1)), and `IsReducedHartreeFockEq` (Eq. (2)).
* `Papers/arxiv_2408_07708/OrbitalRegularity.lean`: Coulomb kernel `L²`/`L¹` ball estimates (Eqs. (3)–(5)), regularity/bounds for `exchangeKernel` and `coulombPotential`, and Theorem 1 (`thm1`, `thm1_laplacian`).
* `Papers/arxiv_2408_07708/LaplacianConvolution.lean`: divided-difference limits, discrete-singularity line avoidance and Fubini integration by parts, Theorem 2 (`thm2a`, `thm2b`), Schwartz admissibility (`schwartzMap_satisfies_thm2b`), and Theorem 3 (`thm3`, `thm3_of_thm2b`, `thm3_schwartz`).
* `Papers/arxiv_2408_07708/BasisApprox.lean`: `L²`-basis approximation convergence via `L¹ + L²` force splitting and Young's inequality (`thm4a`, `thm4a_with_qApprox`, `thm4b`, `thm4b_tendstoUniformly`, `thm4c`, `thm4_of_thm3`, `thm4_of_partialSums`).
* `Papers/arxiv_2408_07708/PoissonHartreeFock.lean`: Theorem 5 (`thm5a`–`thm5g`, real and complex variants), `d = 3` Poisson kernel (Eq. (14)) admissibility (`poissonKernel_admissible_thm2b`), and Theorem 6 (`thm6a`–`thm6f`, including sharp `thm6b_sharp` and stated `thm6b`).
* `Papers/arxiv_2408_07708/Errata.lean`: Gaussian closed-shell witnesses (`gaussianOrbitals2`) and Section 1–4 discrepancy counterexamples.
* `Papers/arxiv_2408_07708/PoissonErrata.lean`: Theorem 5 non-vacuity witness (`gaussianOrbitals2_thm5_nonvacuous`) and Theorem 4(a) / Theorem 5(a) / Theorem 5(f) / Theorem 6(a) counterexamples.
