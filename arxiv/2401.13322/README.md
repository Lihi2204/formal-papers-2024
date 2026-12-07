# Formalization of `arXiv:2401.13322`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Polynomial-free unisolvence of polyharmonic splines with odd exponent by random sampling*
- **Author(s)**: Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2024 Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13322 (`arXiv:2401.13322v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Theorem 1 and its full proof from `main_arxiv.tex` (`arXiv:2401.13322`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2401_13322`, modeling points in $\mathbb{R}^d$ via `EuclideanSpace ℝ (Fin d)` (`d ≥ 2`), odd-order radial power kernels $\Phi_{2k+1}(x, y) = \|x - y\|^{2k+1}$ and symmetric Gram matrices `RadialBasis.phsKernelMatrix` via `RadialBasis`, and i.i.d. random sequences via `ProbabilityTheory.IsIIDSample` with density measures `(volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))` (as well as general absolutely continuous laws `ν ≪ volume.restrict Ω` and `MeasureTheory.HasPDF`).

A few routine conventions are reflected directly in the Lean signatures:

- `IsPreconnected Ω` is used in place of `IsConnected Ω`; because an `ℕ`-indexed `IsIIDSample` forces the marginal law `ν` to be a probability measure supported on `Ω` via `ν ≪ volume.restrict Ω`, `Ω.Nonempty` (and hence `IsConnected Ω`) automatically holds whenever the sampling hypotheses are satisfied.
- `ae_isUnit_phsKernelMatrix` and `ae_det_phsKernelMatrix_ne_zero` take `hX : IsIIDSample X ((volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (σ x)) μ`, which already guarantees probability normalization and absolute continuity on `Ω`. The companion constructor `isIIDSample_infinitePi_withDensity` builds such an i.i.d. sequence explicitly from `IntegrableOn σ Ω`, `0 ≤ᵐ[volume.restrict Ω] σ`, and `∫ x in Ω, σ x = 1`.
- Both 0-based (`fun i : Fin n ↦ X i ω`) and 1-based (`fun i : Fin n ↦ X (i.1 + 1) ω`) finite prefixes are provided.

## Module & Source Correspondence

| Module | Mathematical Content | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2401_13322.lean` | Public umbrella module | Re-exports all three submodules |
| `Papers/arxiv_2401_13322/AnalyticKernel.lean` | Off-diagonal analyticity of $\Phi_\ell(x, y)$ and global analyticity of $\Phi_{2k+1}(x, y)^2$; 1D odd-power singularity $\alpha(t)\lvert t\rvert^{2k+1}$; linear independence iff distinct centers; punctured preconnectedness and Mityagin zero-set nullity | `analyticAt_polyharmonicKernel`, `analyticAt_sq_polyharmonicKernel_odd`, `not_analyticAt_mul_abs_pow_odd`, `linearIndependent_polyharmonicKernel_iff_injective`, `isPreconnected_sdiff_finite`, `volume_zeroLocus_eq_zero_of_continuousOn_analyticOnNhd` |
| `Papers/arxiv_2401_13322/DeterminantAlgebra.lean` | General kernel matrix $V(\phi_1, \dots, \phi_n; y_1, \dots, y_n)$, shifted subdeterminants $\delta_m$, inductive bordered matrix $W(z)$ Laplace expansion, and symmetric bordered determinant quadratic-linear decomposition $U(z)$ | `kernelInterpMatrix`, `det_phsKernelMatrix_fin_two`, `subDet`, `stepWMatrix`, `det_stepWMatrix_snoc`, `exists_coeffs_det_stepWMatrix_eq`, `phsKernelMatrix_snoc_det_eq` |
| `Papers/arxiv_2401_13322/RandomUnisolvence.lean` | Nullity of bordered determinant zero loci, Fubini product-measure conditioning, inductive claims `(i)` and `(ii)`, Theorem 1 (a.s. nonsingularity and invertibility for $n \ge 2$), uniform unit-ball witness, and $n = 1$ sharpness | `volume_det_stepWMatrix_eq_zero`, `exists_mem_det_phsKernelMatrix_snoc_ne_zero`, `volume_det_phsKernelMatrix_snoc_eq_zero`, `ae_pairwise_distinct_sample`, `ae_subDet_ne_zero`, `ae_isUnit_phsKernelMatrix`, `ae_det_phsKernelMatrix_ne_zero`, `ae_isUnit_phsKernelMatrix_succ`, `ae_isUnit_phsKernelMatrix_ball_uniform`, `not_isUnit_phsKernelMatrix_fin_one` |

## Non-Vacuity & Boundary Checks

- `ae_isUnit_phsKernelMatrix_ball_uniform` proves for all `2 ≤ d`, `k : ℕ`, and `2 ≤ n` that uniform sampling on the open unit ball `Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1` satisfies all hypotheses of Theorem 1 via `isIIDSample_infinitePi_withDensity`, yielding both almost-sure invertibility of the kernel Gram matrix and existence of a sample path inside `Metric.ball 0 1` with an invertible matrix.
- `not_isUnit_phsKernelMatrix_fin_one` verifies sharpness of `2 ≤ n` at `n = 1`, where the $1 \times 1$ polyharmonic kernel matrix vanishes identically.
