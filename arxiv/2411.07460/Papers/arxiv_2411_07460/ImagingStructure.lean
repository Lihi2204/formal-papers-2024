module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application of MUSIC
   algorithm in real-world microwave imaging of unknown anomalies from scattering matrix",
   arXiv:2411.07460, https://arxiv.org/abs/2411.07460v1, DOI:
   https://doi.org/10.1016/j.ymssp.2020.107501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07460.JacobiAngerExpansion

import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FarField

/-!
# Asymptotic Structure and Near-Antenna Limits of Zero-Diagonal MUSIC Imaging

This module combines the 2D cylindrical dipole scattering model of
`Papers.arxiv_2411_07460.ForwardScattering`, the zero-diagonal singular-value and perturbation
theory of `Papers.arxiv_2411_07460.SubspaceMusic`, and the Jacobi–Anger Bessel-series identities
of `Papers.arxiv_2411_07460.JacobiAngerExpansion` with the `O(‖x‖^{-3/2})` outgoing Hankel
far-field expansion and logarithmic near-source blowup from
`PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FarField` to prove the main structure
theorem and near-antenna boundary theorems for zero-diagonal MUSIC imaging on a circular antenna
array (all declarations reside in `namespace Papers.arxiv_2411_07460`):

1. **Circular antenna array and hollow-surrogate vs. asymptotic MUSIC functionals**:
   the `N`-element circular array `circularArray`, the hollow-surrogate structure formula
   `hollowSurrogateImaging` matching the `(N - 1) / N` expression obtained from
   `hollowSurrogateMatrix` (`hollowSurrogateImaging_eq_inv_norm`), the genuine rank-one asymptotic
   MUSIC functional `asympMusicImaging` identified with `musicFunctional`
   (`asympMusicImaging_eq_musicFunctional`), and their exact `N / (N - 1)` discrepancy
   (`asympMusicImaging_eq_mul_hollowSurrogateImaging`,
   `hollowSurrogateImaging_lt_asympMusicImaging`).
2. **Far-field Hankel-SVD structure theorem (`R → ∞`)**:
   defining the unit far-field scalar phase `farFieldUnitPhase`, we prove the `O(R⁻¹)` convergence
   of the normalized 2D Hankel test vector `normalizedTestVec` to the plane-wave steering vector
   `asympSteeringVec` (`exists_norm_normalizedTestVec_sub_smul_asympSteeringVec_le`), the `O(R⁻¹)`
   operator-norm convergence of the appropriately rescaled zero-diagonal Hankel matrix
   `diagMissingScatteringMatrix` to `unitPhaseZeroDiagMat 1`
   (`exists_opNorm_rescaled_diagMissingScatteringMatrix_sub_le`), the uniform far-field structure
   theorem for any unit top left-singular vector of `diagMissingScatteringMatrix`
   (`exists_farField_diagMissingMusic_structure`), the singular-value ratio limit `(N - 1)⁻¹`
   (`tendsto_singularValue_ratio_diagMissingScatteringMatrix`), unconditional existence of top
   left-singular vector families (`exists_top_leftSingularVec_family`), and pointwise convergence as
   `R → ∞` (`tendsto_norm_noiseProj_diagMissing_atTop`,
   `tendsto_norm_noiseProj_diagMissing_atTop_self`,
   `tendsto_diagMissingMusic_atTop_of_radicand_pos`).
3. **Near-antenna behavior, repaired limit, unnormalized limit, and zero-limit refutation**:
   near-source blowup of `‖incidentField2D k a r‖` (`tendsto_norm_incidentField2D_atTop`),
   convergence of the normalized noise-projection norm to
   `‖noiseProj U (EuclideanSpace.single n 1)‖` as `r → a n`
   (`tendsto_norm_noiseProj_normalizedTestVec_nhdsNE_antenna`), the repaired near-antenna limit
   `‖noiseProj U (EuclideanSpace.single n 1)‖⁻¹` for `traditionalMusicImaging`
   (`tendsto_traditionalMusicImaging_nhdsNE_antenna` and constant-modulus specialization
   `tendsto_traditionalMusicImaging_single_uniform_modulus`), refutation of the claimed `0` limit
   for the normalized functional (`not_tendsto_traditionalMusicImaging_zero_nhdsNE_antenna`), and
   recovery of the `0` limit for the unnormalized functional
   (`tendsto_unnormalizedMusicImaging_zero_nhdsNE_antenna`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2411_07460`:

* `circularArray`, `hollowSurrogateImaging`, `asympMusicImaging`,
  `hollowSurrogateImaging_eq_inv_norm`, `asympMusicImaging_eq_musicFunctional`,
  `asympMusicImaging_eq_mul_hollowSurrogateImaging`,
  `hollowSurrogateImaging_lt_asympMusicImaging`: circular array coordinates, hollow-surrogate vs.
  asymptotic MUSIC functionals, and their exact `N / (N - 1)` discrepancy.
* `farFieldUnitPhase`, `exists_norm_normalizedTestVec_sub_smul_asympSteeringVec_le`,
  `exists_opNorm_rescaled_diagMissingScatteringMatrix_sub_le`,
  `exists_farField_diagMissingMusic_structure`,
  `tendsto_singularValue_ratio_diagMissingScatteringMatrix`, `exists_top_leftSingularVec_family`,
  `tendsto_norm_noiseProj_diagMissing_atTop`, `tendsto_norm_noiseProj_diagMissing_atTop_self`,
  `eventually_norm_noiseProj_diagMissing_self_lt`, `tendsto_diagMissingMusic_atTop_of_radicand_pos`,
  `not_tendsto_diagMissingMusic_hollowSurrogateImaging`: rigorous `R → ∞` Hankel-SVD structure
  theory for zero-diagonal MUSIC.
* `tendsto_norm_incidentField2D_atTop`,
  `tendsto_norm_noiseProj_normalizedTestVec_nhdsNE_antenna`,
  `tendsto_traditionalMusicImaging_nhdsNE_antenna`,
  `tendsto_traditionalMusicImaging_single_uniform_modulus`,
  `not_tendsto_traditionalMusicImaging_zero_nhdsNE_antenna`,
  `tendsto_unnormalizedMusicImaging_zero_nhdsNE_antenna`: near-antenna asymptotics for normalized
  and unnormalized MUSIC functionals.

## Source correspondence

* Section 3 of `arXiv:2411.07460v1`: `circularArray`,
  `hollowSurrogateImaging`, `asympMusicImaging`, `hollowSurrogateImaging_eq_inv_norm`,
  `asympMusicImaging_eq_musicFunctional`, `asympMusicImaging_eq_mul_hollowSurrogateImaging`,
  `exists_farField_diagMissingMusic_structure`, `tendsto_norm_noiseProj_diagMissing_atTop`,
  `tendsto_norm_noiseProj_diagMissing_atTop_self`, `eventually_norm_noiseProj_diagMissing_self_lt`,
  `tendsto_diagMissingMusic_atTop_of_radicand_pos`,
  `not_tendsto_diagMissingMusic_hollowSurrogateImaging`,
  `tendsto_traditionalMusicImaging_nhdsNE_antenna`,
  `not_tendsto_traditionalMusicImaging_zero_nhdsNE_antenna`, and
  `tendsto_unnormalizedMusicImaging_zero_nhdsNE_antenna`.
* Appendix A of `arXiv:2411.07460v1`: `farFieldUnitPhase`,
  `exists_norm_normalizedTestVec_sub_smul_asympSteeringVec_le`,
  `exists_opNorm_rescaled_diagMissingScatteringMatrix_sub_le`,
  `tendsto_singularValue_ratio_diagMissingScatteringMatrix`, and
  `tendsto_norm_incidentField2D_atTop`.

## Formalization Notes

* **Near-antenna boundary limit in `\label{StructureImaging}` and `\label{sec:A}`**:
  Section 3 and Appendix A state `lim_{r → a_n} F_DM(r) = 0` from
  `|H_0^{(1)}(k |r - a_n|)| → +∞` (`tendsto_norm_incidentField2D_atTop`). Because
  `normalizedTestVec k a r` has unit norm, `1 ≤ traditionalMusicImaging U k a r` holds whenever
  `noiseProj U (normalizedTestVec k a r) ≠ 0`, and as `r → a_n` (`r ≠ a_n`),
  `traditionalMusicImaging U k a r` converges to `‖noiseProj U (EuclideanSpace.single n 1)‖⁻¹`
  whenever `noiseProj U (EuclideanSpace.single n 1) ≠ 0`
  (`tendsto_traditionalMusicImaging_nhdsNE_antenna`; equal to `√(N / (N - 1)) > 1` for a rank-one
  constant-modulus signal vector, `tendsto_traditionalMusicImaging_single_uniform_modulus`),
  refuting convergence to `0` (`not_tendsto_traditionalMusicImaging_zero_nhdsNE_antenna`). The `0`
  limit holds for the unnormalized functional `unnormalizedMusicFunctional`
  (`tendsto_unnormalizedMusicImaging_zero_nhdsNE_antenna`).
* **Exact `(N - 1) / N` vs. `1` prefactor discrepancy in `\label{StructureImagingFunction}`**:
  `\label{StructureImagingFunction}` gives `hollowSurrogateImaging`, which equals
  `(‖(1 - hollowSurrogateMatrix (asympSteeringVec k θ rStar)) (asympSteeringVec k θ r)‖)⁻¹`
  (`hollowSurrogateImaging_eq_inv_norm`), where the rank-one outer product `U₁ U₁^*` (trace `1`) is
  replaced by the traceless `hollowSurrogateMatrix`. For the genuine rank-one SVD projector of
  `diagMissingScatteringMatrix`, `traditionalMusicImaging` converges as `R → ∞` to
  `asympMusicImaging` (`tendsto_diagMissingMusic_atTop_of_radicand_pos`), which equals
  `(N / (N - 1)) * hollowSurrogateImaging` (`asympMusicImaging_eq_mul_hollowSurrogateImaging`) and
  is strictly larger whenever `0 < asympImagingRadicand k θ r rStar`
  (`hollowSurrogateImaging_lt_asympMusicImaging`).
* **Leading Hankel far-field coefficient in `\label{Hankel}`**:
  `\label{Hankel}` writes `(1 - i) / (16 √(k π))` in place of the exact asymptotic prefactor
  `-(1 + i) / (4 √(π k))` (`Complex.exists_norm_neg_quarter_I_mul_hankelH1Int_zero_dist_sub_le`),
  corresponding to squared amplitude `1 / (8 π k R)` rather than `1 / (128 π k R)`; normalization
  of the test vector and singular vectors eliminates this scalar factor in the limit.
-/

public section

namespace Papers.arxiv_2411_07460

open Filter
open scoped InnerProductSpace Matrix Real Topology

/-! ### 1. Circular Antenna Array and Hollow-Surrogate vs. Asymptotic MUSIC Functionals -/

section CircularArrayAndImaging

/-- `N`-element circular antenna array of radius `R` at angular positions `θ : Fin N → ℝ`. -/
noncomputable def circularArray {N : ℕ} (R : ℝ) (θ : Fin N → ℝ) (n : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  circularAntenna R (θ n)

/-- Definitional unfolding of `circularArray`. -/
theorem circularArray_def {N : ℕ} (R : ℝ) (θ : Fin N → ℝ) :
    circularArray R θ = fun n ↦ circularAntenna R (θ n) := by
  rfl

@[simp, grind =]
theorem circularArray_apply {N : ℕ} (R : ℝ) (θ : Fin N → ℝ) (n : Fin N) :
    circularArray R θ n = circularAntenna R (θ n) := by
  rfl

/-- Every antenna in `circularArray R θ` (`0 ≤ R`) lies at distance `R` from the origin. -/
theorem norm_circularArray_of_nonneg {N : ℕ} {R : ℝ} (hR : 0 ≤ R) (θ : Fin N → ℝ) (n : Fin N) :
    ‖circularArray R θ n‖ = R := by
  rw [circularArray_apply, norm_circularAntenna_of_nonneg hR]

/-- Normalizing `circularArray R θ n` for `0 < R` recovers `unitDir2D (θ n)`. -/
theorem norm_inv_smul_circularArray {N : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin N → ℝ) (n : Fin N) :
    ‖circularArray R θ n‖⁻¹ • circularArray R θ n = unitDir2D (θ n) := by
  rw [circularArray_apply, norm_inv_smul_circularAntenna hR]

/-- Hollow-surrogate asymptotic imaging function
`((N - 1) / N) * (√|asympImagingRadicand k θ r rStar|)⁻¹` arising when the rank-one projector
is replaced by `hollowSurrogateMatrix`. -/
noncomputable def hollowSurrogateImaging {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (((N : ℝ) - 1) / (N : ℝ)) * (Real.sqrt (|asympImagingRadicand k θ r rStar|))⁻¹

/-- Definitional unfolding of `hollowSurrogateImaging`. -/
theorem hollowSurrogateImaging_def {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    hollowSurrogateImaging k θ r rStar =
      (((N : ℝ) - 1) / (N : ℝ)) * (Real.sqrt (|asympImagingRadicand k θ r rStar|))⁻¹ := by
  rfl

@[simp, grind =]
theorem hollowSurrogateImaging_self {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    hollowSurrogateImaging k θ rStar rStar = 0 := by
  rw [hollowSurrogateImaging_def]
  simp

/-- Exact asymptotic rank-one MUSIC imaging function
`(√(asympImagingRadicand k θ r rStar))⁻¹` associated with the genuine plane-wave steering vector
`asympSteeringVec k θ rStar`. -/
noncomputable def asympMusicImaging {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.sqrt (asympImagingRadicand k θ r rStar))⁻¹

/-- Definitional unfolding of `asympMusicImaging`. -/
theorem asympMusicImaging_def {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    asympMusicImaging k θ r rStar = (Real.sqrt (asympImagingRadicand k θ r rStar))⁻¹ := by
  rfl

@[simp, grind =]
theorem asympMusicImaging_self {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    asympMusicImaging k θ rStar rStar = 0 := by
  rw [asympMusicImaging_def]
  simp

/-- For `2 ≤ N`, `hollowSurrogateImaging k θ r rStar` equals the reciprocal Euclidean norm of
`(1 - hollowSurrogateMatrix (asympSteeringVec k θ rStar))` applied to `asympSteeringVec k θ r`. -/
theorem hollowSurrogateImaging_eq_inv_norm {N : ℕ} (hN : 2 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    hollowSurrogateImaging k θ r rStar =
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (1 - hollowSurrogateMatrix (asympSteeringVec k θ rStar))
          (asympSteeringVec k θ r)‖)⁻¹ := by
  rw [hollowSurrogateImaging_def, abs_asympImagingRadicand_of_one_le (by omega),
    inv_norm_one_sub_hollowSurrogateMatrix_asympSteeringVec_eq hN]

/-- For `1 ≤ N`, `asympMusicImaging k θ r rStar` equals the genuine rank-one MUSIC functional
evaluated on `asympSteeringVec k θ r` with signal vector `asympSteeringVec k θ rStar`. -/
theorem asympMusicImaging_eq_musicFunctional {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    asympMusicImaging k θ r rStar =
      musicFunctional (fun _ : Fin 1 ↦ asympSteeringVec k θ rStar) (asympSteeringVec k θ r) := by
  have hnorm1 : ‖asympSteeringVec k θ r‖ = 1 := norm_asympSteeringVec hN k θ r
  have hnorm_v : normalizeVec (asympSteeringVec k θ r) = asympSteeringVec k θ r := by
    rw [normalizeVec_def, hnorm1, inv_one, one_smul]
  rw [asympMusicImaging_def, musicFunctional_def, hnorm_v,
    ← norm_sq_noiseProj_asympSteeringVec_eq hN, Real.sqrt_sq (norm_nonneg _)]

/-- **Exact prefactor identity between `asympMusicImaging` and `hollowSurrogateImaging`**: for
`2 ≤ N`, `asympMusicImaging k θ r rStar = (N / (N - 1)) * hollowSurrogateImaging k θ r rStar`. -/
theorem asympMusicImaging_eq_mul_hollowSurrogateImaging {N : ℕ} (hN : 2 ≤ N) (k : ℝ)
    (θ : Fin N → ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    asympMusicImaging k θ r rStar =
      ((N : ℝ) / ((N : ℝ) - 1)) * hollowSurrogateImaging k θ r rStar := by
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [asympMusicImaging_def, hollowSurrogateImaging_def,
    abs_asympImagingRadicand_of_one_le (by omega)]
  field_simp

/-- Whenever `2 ≤ N` and `0 < asympImagingRadicand k θ r rStar`, `hollowSurrogateImaging` is
strictly smaller than `asympMusicImaging`. -/
theorem hollowSurrogateImaging_lt_asympMusicImaging {N : ℕ} (hN : 2 ≤ N) {k : ℝ}
    {θ : Fin N → ℝ} {r rStar : EuclideanSpace ℝ (Fin 2)}
    (hrad : 0 < asympImagingRadicand k θ r rStar) :
    hollowSurrogateImaging k θ r rStar < asympMusicImaging k θ r rStar := by
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (asympImagingRadicand k θ r rStar) := Real.sqrt_pos.mpr hrad
  have hhol_pos : 0 < hollowSurrogateImaging k θ r rStar := by
    rw [hollowSurrogateImaging_def, abs_asympImagingRadicand_of_one_le (by omega)]
    exact mul_pos (div_pos hN1 hN0) (inv_pos.mpr hsqrt_pos)
  have hratio_gt : (1 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) := by
    rw [one_lt_div hN1]
    linarith
  rw [asympMusicImaging_eq_mul_hollowSurrogateImaging hN]
  linarith [lt_mul_of_one_lt_left hhol_pos hratio_gt]

end CircularArrayAndImaging

/-! ### 2. Far-Field Hankel Approximation and Zero-Diagonal MUSIC Structure Theorem -/

section FarFieldStructure

/-- Unit-modulus far-field scalar phase
`-((1 + i) / √2) * exp(i k R)` factored out of the leading 2D dipole Green's function asymptotic
on a circular array of radius `R`. -/
noncomputable def farFieldUnitPhase (k R : ℝ) : ℂ :=
  -((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * Complex.exp (Complex.I * ((k * R : ℝ) : ℂ))

/-- Definitional unfolding of `farFieldUnitPhase`. -/
theorem farFieldUnitPhase_def (k R : ℝ) :
    farFieldUnitPhase k R =
      -((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) := by
  rfl

private theorem norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  have hsq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hsq

@[simp, grind =]
theorem norm_farFieldUnitPhase (k R : ℝ) : ‖farFieldUnitPhase k R‖ = 1 := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [farFieldUnitPhase_def, norm_mul, norm_neg, norm_div, norm_one_add_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hsqrt2, div_self hsqrt2.ne',
    show Complex.I * ((k * R : ℝ) : ℂ) = ((k * R : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- `farFieldUnitPhase k R` is never zero. -/
theorem farFieldUnitPhase_ne_zero (k R : ℝ) : farFieldUnitPhase k R ≠ 0 := by
  intro h
  have h1 := norm_farFieldUnitPhase k R
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

private noncomputable def farFieldAmp (k R : ℝ) : ℝ :=
  Real.sqrt 2 / (4 * Real.sqrt (Real.pi * k) * Real.sqrt R)

private theorem farFieldAmp_pos {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    0 < farFieldAmp k R := by
  rw [farFieldAmp]
  positivity

private theorem farFieldAmp_sq {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    farFieldAmp k R ^ 2 = (8 * Real.pi * k * R)⁻¹ := by
  rw [farFieldAmp, div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (mul_pos Real.pi_pos hk).le, Real.sq_sqrt hR.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hk.ne', hR.ne']
  ring

private theorem farFieldAmp_mul_farFieldUnitPhase {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    ((farFieldAmp k R : ℝ) : ℂ) * farFieldUnitPhase k R =
      -((1 + Complex.I) / (4 * (Real.sqrt (Real.pi * k) : ℂ))) *
        (Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) / (Real.sqrt R : ℂ)) := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hsqrtpk : (Real.sqrt (Real.pi * k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hk)).ne'
  have hsqrtR : (Real.sqrt R : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hR).ne'
  rw [farFieldAmp, farFieldUnitPhase_def]
  push_cast
  field_simp [hsqrt2, hsqrtpk, hsqrtR]

private theorem exists_farField_incidentField2D_relative_bound
    {k M : ℝ} (hk : 0 < k) (hM : 0 ≤ M) :
    ∃ R₀ > 0, ∃ C > 0, ∀ R : ℝ, R₀ ≤ R →
      ∀ (α : ℝ) (r : EuclideanSpace ℝ (Fin 2)), ‖r‖ ≤ M →
        let c : ℂ := ((farFieldAmp k R : ℝ) : ℂ) * farFieldUnitPhase k R
        ‖c⁻¹ * incidentField2D k (circularAntenna R α) r - planeWavePhase k α r‖ ≤ C / R := by
  obtain ⟨CH, hCH, hH⟩ := Complex.exists_norm_neg_quarter_I_mul_hankelH1Int_zero_dist_sub_le hk hM
  let R₀ : ℝ := max (2 * M + 1) (2 / k)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let C : ℝ := CH * (4 * Real.sqrt (Real.pi * k) / Real.sqrt 2)
  have hC_pos : 0 < C := mul_pos hCH (by positivity)
  refine ⟨R₀, hR₀_pos, C, hC_pos, fun R hR α r hr ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
  have hnorm_a : ‖circularAntenna R α‖ = R := norm_circularAntenna_of_nonneg hR_pos.le α
  have hR_bd : max (2 * M + 1) (2 / k) ≤ ‖circularAntenna R α‖ := by
    rw [hnorm_a]
    exact hR
  have hfar := hH (circularAntenna R α) r hr hR_bd
  rw [norm_inv_smul_circularAntenna hR_pos, hnorm_a, ← incidentField2D_def,
    ← planeWavePhase_def, ← farFieldAmp_mul_farFieldUnitPhase hk hR_pos] at hfar
  set c : ℂ := ((farFieldAmp k R : ℝ) : ℂ) * farFieldUnitPhase k R
  have hc_norm : ‖c‖ = farFieldAmp k R := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (farFieldAmp_pos hk hR_pos),
      norm_farFieldUnitPhase, mul_one]
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (hc_norm ▸ (farFieldAmp_pos hk hR_pos).ne')
  have hdiff : c⁻¹ * incidentField2D k (circularAntenna R α) r - planeWavePhase k α r =
      c⁻¹ * (incidentField2D k (circularAntenna R α) r - c * planeWavePhase k α r) := by
    rw [mul_sub, inv_mul_cancel_left₀ hc_ne]
  dsimp only
  rw [hdiff, norm_mul, norm_inv, hc_norm]
  have hscale : (farFieldAmp k R)⁻¹ * (CH * R ^ (-(3 / 2 : ℝ))) = C / R := by
    have hsqrtR_rpow : Real.sqrt R * R ^ (-(3 / 2 : ℝ)) = R⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hR_pos,
        show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [farFieldAmp, inv_div]
    dsimp only [C]
    calc (4 * Real.sqrt (Real.pi * k) * Real.sqrt R / Real.sqrt 2) * (CH * R ^ (-(3 / 2 : ℝ)))
        = CH * (4 * Real.sqrt (Real.pi * k) / Real.sqrt 2) *
            (Real.sqrt R * R ^ (-(3 / 2 : ℝ))) := by ring
      _ = C / R := by dsimp only [C]; rw [hsqrtR_rpow, ← div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hfar (inv_nonneg.mpr (farFieldAmp_pos hk hR_pos).le)).trans_eq
    hscale

private theorem norm_normalizeVec_sub_le_two_mul {N : ℕ}
    {v u : EuclideanSpace ℂ (Fin N)} (hu : ‖u‖ = 1) :
    ‖normalizeVec v - u‖ ≤ 2 * ‖v - u‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [normalizeVec_zero, zero_sub, norm_neg, hu]
    norm_num
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnorm_diff : ‖normalizeVec v - v‖ ≤ ‖v - u‖ := by
      have hsub : normalizeVec v - v = (‖v‖⁻¹ - 1) • v := by
        rw [normalizeVec_def, sub_smul, one_smul]
      calc ‖normalizeVec v - v‖
          = |‖v‖⁻¹ - 1| * ‖v‖ := by rw [hsub, norm_smul, Real.norm_eq_abs]
        _ = |(‖v‖⁻¹ - 1) * ‖v‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg v)]
        _ = |1 - ‖v‖| := by rw [sub_mul, inv_mul_cancel₀ hv_pos.ne', one_mul]
        _ = |‖u‖ - ‖v‖| := by rw [hu]
        _ ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
        _ = ‖v - u‖ := norm_sub_rev u v
    calc ‖normalizeVec v - u‖
        = ‖(normalizeVec v - v) + (v - u)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖normalizeVec v - v‖ + ‖v - u‖ := norm_add_le _ _
      _ ≤ ‖v - u‖ + ‖v - u‖ := add_le_add hnorm_diff le_rfl
      _ = 2 * ‖v - u‖ := by ring

/-- **Far-field test-vector approximation**: for `1 ≤ N`, `0 < k`, angles `θ : Fin N → ℝ`, and
bound `0 ≤ M`, there exist `R₀ > 0` and `C > 0` such that for all `R ≥ R₀` and every `r` with
`‖r‖ ≤ M`, `r` stays strictly away from every antenna `circularArray R θ n`,
`illuminatingVec k (circularArray R θ) r ≠ 0`, and `normalizedTestVec k (circularArray R θ) r`
approximates `farFieldUnitPhase k R • asympSteeringVec k θ r` within `C / R`. -/
theorem exists_norm_normalizedTestVec_sub_smul_asympSteeringVec_le
    {N : ℕ} (hN : 1 ≤ N) {k : ℝ} (hk : 0 < k) (θ : Fin N → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R₀ > 0, ∃ C > 0, ∀ R : ℝ, R₀ ≤ R →
      ∀ r : EuclideanSpace ℝ (Fin 2), ‖r‖ ≤ M →
        (∀ n : Fin N, r ≠ circularArray R θ n) ∧
        illuminatingVec k (circularArray R θ) r ≠ 0 ∧
        ‖normalizedTestVec k (circularArray R θ) r -
          farFieldUnitPhase k R • asympSteeringVec k θ r‖ ≤ C / R := by
  obtain ⟨R₀_raw, hR₀_raw, C₀, hC₀, hrel⟩ := exists_farField_incidentField2D_relative_bound hk hM
  let R₀ : ℝ := max R₀_raw (M + 1)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨R₀, hR₀_pos, 2 * C₀, by positivity, fun R hR r hr ↦ ?_⟩
  have hR_raw : R₀_raw ≤ R := (le_max_left _ _).trans hR
  have hR_M : M + 1 ≤ R := (le_max_right _ _).trans hR
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
  have hr_ne : ∀ n : Fin N, r ≠ circularArray R θ n := by
    intro n heq
    have hnorm : ‖r‖ = R := by rw [heq, norm_circularArray_of_nonneg hR_pos.le]
    linarith
  have hillum_ne : illuminatingVec k (circularArray R θ) r ≠ 0 :=
    illuminatingVec_ne_zero_of_exists hk ⟨⟨0, hN⟩, hr_ne _⟩
  refine ⟨hr_ne, hillum_ne, ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hamp_pos : 0 < farFieldAmp k R := farFieldAmp_pos hk hR_pos
  set rscale : ℝ := (Real.sqrt N * farFieldAmp k R)⁻¹
  have hrscale_pos : 0 < rscale := inv_pos.mpr (mul_pos hsqrtN_pos hamp_pos)
  set v : EuclideanSpace ℂ (Fin N) := (rscale : ℂ) • illuminatingVec k (circularArray R θ) r
  set u : EuclideanSpace ℂ (Fin N) := farFieldUnitPhase k R • asympSteeringVec k θ r
  have hv_norm : normalizeVec v = normalizedTestVec k (circularArray R θ) r := by
    have hcnorm : ‖(rscale : ℂ)‖ = rscale := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrscale_pos]
    rw [normalizedTestVec_def]
    dsimp only [v]
    rw [normalizeVec_smul, hcnorm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hrscale_pos.ne'),
      one_smul]
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_farFieldUnitPhase, one_mul, norm_asympSteeringVec hN]
  have hcoord : ∀ n : Fin N, ‖v n - u n‖ ≤ (Real.sqrt N)⁻¹ * (C₀ / R) := by
    intro n
    set c : ℂ := ((farFieldAmp k R : ℝ) : ℂ) * farFieldUnitPhase k R
    have hamp_ne : (farFieldAmp k R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hamp_pos.ne'
    have hsqrtN_ne : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrtN_pos.ne'
    have hvn : v n = ((Real.sqrt N : ℝ) : ℂ)⁻¹ * farFieldUnitPhase k R *
        (c⁻¹ * incidentField2D k (circularAntenna R (θ n)) r) := by
      simp only [v, rscale, PiLp.smul_apply, smul_eq_mul, illuminatingVec_apply,
        circularArray_apply, c]
      push_cast
      field_simp [hsqrtN_ne, hamp_ne, farFieldUnitPhase_ne_zero k R]
    have hun : u n = ((Real.sqrt N : ℝ) : ℂ)⁻¹ * farFieldUnitPhase k R *
        planeWavePhase k (θ n) r := by
      simp only [u, PiLp.smul_apply, smul_eq_mul, asympSteeringVec_apply]
      ring
    rw [hvn, hun, ← mul_sub, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsqrtN_pos, norm_farFieldUnitPhase, mul_one]
    exact mul_le_mul_of_nonneg_left (hrel R hR_raw (θ n) r hr) (inv_nonneg.mpr hsqrtN_pos.le)
  have hv_sub_u : ‖v - u‖ ≤ C₀ / R := by
    have hsq : ‖v - u‖ ^ 2 ≤ (C₀ / R) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ n : Fin N, ‖(v - u) n‖ ^ 2
          ≤ ∑ _n : Fin N, ((Real.sqrt N)⁻¹ * (C₀ / R)) ^ 2 := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (hcoord n) 2
        _ = (N : ℝ) * ((Real.sqrt N)⁻¹ ^ 2 * (C₀ / R) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
        _ = (C₀ / R) ^ 2 := by
            rw [inv_pow, Real.sq_sqrt hN_pos.le, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg hC₀.le hR_pos.le) two_ne_zero).mp hsq
  rw [← hv_norm]
  calc ‖normalizeVec v - u‖
      ≤ 2 * ‖v - u‖ := norm_normalizeVec_sub_le_two_mul hu_norm
    _ ≤ 2 * (C₀ / R) := mul_le_mul_of_nonneg_left hv_sub_u (by norm_num)
    _ = 2 * C₀ / R := by ring

private theorem opNorm_toEuclideanCLM_le_of_entry_le {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ m n : Fin N, ‖A m n‖ ≤ ε) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ (N : ℝ) ^ 2 * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) hε) fun x ↦ ?_
  have hcoord_le : ∀ n : Fin N, ‖x n‖ ≤ ‖x‖ := fun n ↦ by
    have hsq : ‖x n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ n)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  have hrow : ∀ m : Fin N, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x m‖ ≤ (N : ℝ) * ε * ‖x‖ := by
    intro m
    have happly : Matrix.toEuclideanCLM (𝕜 := ℂ) A x m = ∑ n : Fin N, A m n * x n := by
      have hclm : Matrix.toEuclideanCLM (𝕜 := ℂ) A x = Matrix.toEuclideanLin A x := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A]
        rfl
      rw [hclm, Matrix.toLpLin_apply]
      rfl
    rw [happly]
    calc ‖∑ n : Fin N, A m n * x n‖
        ≤ ∑ n : Fin N, ‖A m n * x n‖ := norm_sum_le _ _
      _ = ∑ n : Fin N, ‖A m n‖ * ‖x n‖ := by simp_rw [norm_mul]
      _ ≤ ∑ _n : Fin N, ε * ‖x‖ := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          exact mul_le_mul (hA m n) (hcoord_le n) (norm_nonneg _) hε
      _ = (N : ℝ) * ε * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 ≤ ((N : ℝ) ^ 2 * ε * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hN_sq : (N : ℝ) * ((N : ℝ) * ε * ‖x‖) ^ 2 ≤ ((N : ℝ) ^ 2 * ε * ‖x‖) ^ 2 := by
      nlinarith [sq_nonneg ((N : ℝ) * ε * ‖x‖), (show (N : ℝ) ≤ (N : ℝ) ^ 2 by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · norm_num
        · have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          nlinarith)]
    calc ∑ m : Fin N, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x m‖ ^ 2
        ≤ ∑ _m : Fin N, ((N : ℝ) * ε * ‖x‖) ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hrow m) 2
      _ = (N : ℝ) * ((N : ℝ) * ε * ‖x‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((N : ℝ) ^ 2 * ε * ‖x‖) ^ 2 := hN_sq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) hε)
    (norm_nonneg _)) two_ne_zero).mp hsq

/-- **Far-field zero-diagonal matrix approximation**: for `3 ≤ N`, `0 < k`, `η ≠ 0`,
`θ : Fin N → ℝ`, and `rStar ∈ ℝ²`, there exist `R₁ > 0` and `C₁ > 0` such that for all `R ≥ R₁`,
rescaling `diagMissingScatteringMatrix k η (circularArray R θ) rStar` by
`((8 * π * k * R / ‖η‖ : ℝ) : ℂ) * (η / ‖η‖ * farFieldUnitPhase k R ^ 2)⁻¹` approximates
`unitPhaseZeroDiagMat 1 (fun n ↦ planeWavePhase k (θ n) rStar)` in Euclidean operator norm
within `C₁ / R`. -/
theorem exists_opNorm_rescaled_diagMissingScatteringMatrix_sub_le
    {N : ℕ} (hN : 3 ≤ N) {k : ℝ} (hk : 0 < k) {η : ℂ} (hη : η ≠ 0) (θ : Fin N → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    ∃ R₁ > 0, ∃ C₁ > 0, ∀ R : ℝ, R₁ ≤ R →
      let D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
      let s : ℂ := ((8 * Real.pi * k * R / ‖η‖ : ℝ) : ℂ) *
        (η / (‖η‖ : ℂ) * farFieldUnitPhase k R ^ 2)⁻¹
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (s • D - unitPhaseZeroDiagMat 1 (fun n ↦ planeWavePhase k (θ n) rStar))‖ ≤ C₁ / R := by
  obtain ⟨R₀, hR₀, C₀, hC₀, hrel⟩ :=
    exists_farField_incidentField2D_relative_bound hk (norm_nonneg rStar)
  let R₁ : ℝ := max R₀ C₀
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR₀ (le_max_left _ _)
  let C₁ : ℝ := (N : ℝ) ^ 2 * (3 * C₀)
  have hN_pos : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hC₁_pos : 0 < C₁ := mul_pos (sq_pos_of_pos hN_pos) (by positivity)
  refine ⟨R₁, hR₁_pos, C₁, hC₁_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos hR
  have hR_raw : R₀ ≤ R := (le_max_left _ _).trans hR
  have hC₀_le_R : C₀ ≤ R := (le_max_right _ _).trans hR
  set D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
  set s : ℂ := ((8 * Real.pi * k * R / ‖η‖ : ℝ) : ℂ) *
    (η / (‖η‖ : ℂ) * farFieldUnitPhase k R ^ 2)⁻¹
  set w : Fin N → ℂ := fun n ↦ planeWavePhase k (θ n) rStar
  set c : ℂ := ((farFieldAmp k R : ℝ) : ℂ) * farFieldUnitPhase k R
  set z : Fin N → ℂ := fun n ↦ c⁻¹ * incidentField2D k (circularAntenna R (θ n)) rStar
  have hη_norm : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη
  have hamp_pos : 0 < farFieldAmp k R := farFieldAmp_pos hk hR_pos
  have hamp_ne : (farFieldAmp k R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hamp_pos.ne'
  have hc_ne : c ≠ 0 := mul_ne_zero hamp_ne (farFieldUnitPhase_ne_zero k R)
  have hs_mul_eta : s * η * c ^ 2 = 1 := by
    have hamp_sq : (farFieldAmp k R : ℂ) ^ 2 = ((8 * Real.pi * k * R : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, farFieldAmp_sq hk hR_pos, Complex.ofReal_inv]
    have hc_sq : c ^ 2 = ((8 * Real.pi * k * R : ℝ) : ℂ)⁻¹ * farFieldUnitPhase k R ^ 2 := by
      dsimp only [c]
      rw [mul_pow, hamp_sq]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hηc_ne : (η : ℂ) ≠ 0 := hη
    have hη_norm_c : (‖η‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_norm
    have hphase_ne : farFieldUnitPhase k R ≠ 0 := farFieldUnitPhase_ne_zero k R
    dsimp only [s]
    rw [hc_sq]
    push_cast
    field_simp [hpi_ne, hk_ne, hR_ne, hηc_ne, hη_norm_c, hphase_ne]
  have hz_err : ∀ n : Fin N, ‖z n - w n‖ ≤ C₀ / R := fun n ↦
    hrel R hR_raw (θ n) rStar le_rfl
  have hz_norm : ∀ n : Fin N, ‖z n‖ ≤ 2 := fun n ↦ by
    have h1 : ‖z n‖ ≤ ‖w n‖ + ‖z n - w n‖ := by
      simpa only [add_sub_cancel] using norm_add_le (w n) (z n - w n)
    have hwn : ‖w n‖ = 1 := norm_planeWavePhase k (θ n) rStar
    have hC_R : C₀ / R ≤ 1 := (div_le_one hR_pos).mpr hC₀_le_R
    linarith [hz_err n]
  have hentry : ∀ m n : Fin N, ‖(s • D - unitPhaseZeroDiagMat 1 w) m n‖ ≤ 3 * C₀ / R := by
    intro m n
    dsimp only [D]
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagMissingScatteringMatrix_apply,
      unitPhaseZeroDiagMat_apply]
    split_ifs with hmn
    · simp only [mul_zero, sub_zero, norm_zero]
      positivity
    · have hprod : s * (η * incidentField2D k (circularArray R θ n) rStar *
          incidentField2D k (circularArray R θ m) rStar) = z m * z n := by
        have hid : ∀ j : Fin N,
            incidentField2D k (circularArray R θ j) rStar = c * z j := fun j ↦ by
          dsimp only [z]
          rw [circularArray_apply, mul_inv_cancel_left₀ hc_ne]
        rw [hid n, hid m]
        calc s * (η * (c * z n) * (c * z m))
            = (s * η * c ^ 2) * (z m * z n) := by ring
          _ = z m * z n := by rw [hs_mul_eta, one_mul]
      rw [hprod, one_mul]
      have hdiff : z m * z n - w m * w n = (z m - w m) * z n + w m * (z n - w n) := by ring
      rw [hdiff]
      calc ‖(z m - w m) * z n + w m * (z n - w n)‖
          ≤ ‖(z m - w m) * z n‖ + ‖w m * (z n - w n)‖ := norm_add_le _ _
        _ = ‖z m - w m‖ * ‖z n‖ + ‖w m‖ * ‖z n - w n‖ := by
            rw [norm_mul (z m - w m) (z n), norm_mul (w m) (z n - w n)]
        _ ≤ (C₀ / R) * 2 + 1 * (C₀ / R) := by
            refine add_le_add (mul_le_mul (hz_err m) (hz_norm n) (norm_nonneg _)
              (div_nonneg hC₀.le hR_pos.le)) ?_
            rw [norm_planeWavePhase, one_mul, one_mul]
            exact hz_err n
        _ = 3 * C₀ / R := by ring
  have hop := opNorm_toEuclideanCLM_le_of_entry_le
    (s • D - unitPhaseZeroDiagMat 1 w) (by positivity) hentry
  exact hop.trans_eq (by dsimp [C₁]; ring)

private theorem singularValues_smul_toEuclideanLin {N : ℕ} (s : ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (i : ℕ) :
    (Matrix.toEuclideanLin (s • D)).singularValues i =
      ‖s‖ * (Matrix.toEuclideanLin D).singularValues i := by
  rw [map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem toEuclideanLin_smul_mul_conjTranspose {N : ℕ} (s : ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (u : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin ((s • D) * (s • D)ᴴ) u =
      ((‖s‖ ^ 2 : ℝ) : ℂ) • Matrix.toEuclideanLin (D * Dᴴ) u := by
  have hs_sq : s * star s = (‖s‖ ^ 2 : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj']
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs_sq,
    map_smul, LinearMap.smul_apply]
  push_cast
  rfl

private noncomputable def farFieldMatrixScale (k R : ℝ) (η : ℂ) : ℂ :=
  ((8 * Real.pi * k * R / ‖η‖ : ℝ) : ℂ) * (η / (‖η‖ : ℂ) * farFieldUnitPhase k R ^ 2)⁻¹

private theorem farFieldMatrixScale_ne_zero {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {η : ℂ} (hη : η ≠ 0) : farFieldMatrixScale k R η ≠ 0 := by
  have hpi : (8 * Real.pi * k * R / ‖η‖ : ℝ) ≠ 0 := by
    have : 0 < ‖η‖ := norm_pos_iff.mpr hη
    positivity
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hpi) (inv_ne_zero (mul_ne_zero ?_ ?_))
  · exact div_ne_zero hη (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hη))
  · exact pow_ne_zero 2 (farFieldUnitPhase_ne_zero k R)

/-- **Main far-field structure theorem for zero-diagonal MUSIC**: for `3 ≤ N`, `0 < k`, `η ≠ 0`,
`θ : Fin N → ℝ`, `rStar ∈ ℝ²`, and `0 ≤ M`, there exist `R₂ > 0` and `C₂ > 0` such that for all
`R ≥ R₂`:
1. the zero-diagonal matrix `D = diagMissingScatteringMatrix k η (circularArray R θ) rStar`
   has a strict top singular-value gap `σ₁(D) < σ₀(D)`;
2. for every unit top left-singular vector `U₁` of `D` (`‖U₁‖ = 1` and
   `D Dᴴ U₁ = σ₀(D)² U₁`) and every search point `r` with `‖r‖ ≤ M`, the noise-subspace
   projection norm `‖noiseProj (fun _ ↦ U₁) (normalizedTestVec k (circularArray R θ) r)‖`
   approximates `√(asympImagingRadicand k θ r rStar)` within `C₂ / R`. -/
theorem exists_farField_diagMissingMusic_structure {N : ℕ} (hN : 3 ≤ N)
    {k : ℝ} (hk : 0 < k) {η : ℂ} (hη : η ≠ 0) (θ : Fin N → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R₂ > 0, ∃ C₂ > 0, ∀ R : ℝ, R₂ ≤ R →
      let D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
      (Matrix.toEuclideanLin D).singularValues 1 <
          (Matrix.toEuclideanLin D).singularValues 0 ∧
        ∀ U₁ : EuclideanSpace ℂ (Fin N), ‖U₁‖ = 1 →
          Matrix.toEuclideanLin (D * Dᴴ) U₁ =
            ((Matrix.toEuclideanLin D).singularValues 0 ^ 2 : ℂ) • U₁ →
          ∀ r : EuclideanSpace ℝ (Fin 2), ‖r‖ ≤ M →
            |‖noiseProj (fun _ : Fin 1 ↦ U₁) (normalizedTestVec k (circularArray R θ) r)‖ -
                Real.sqrt (asympImagingRadicand k θ r rStar)| ≤ C₂ / R := by
  have hN1 : 1 ≤ N := by omega
  let w : Fin N → ℂ := fun n ↦ planeWavePhase k (θ n) rStar
  have hw : ∀ n : Fin N, ‖w n‖ = 1 := fun n ↦ norm_planeWavePhase k (θ n) rStar
  obtain ⟨C_pert, hC_pert, δ, hδ, hpert⟩ :=
    exists_unitPhaseZeroDiagMat_singularProjector_perturbation_bound hN hw
  obtain ⟨R₀, hR₀, C₀, hC₀, hvec⟩ :=
    exists_norm_normalizedTestVec_sub_smul_asympSteeringVec_le hN1 hk θ hM
  obtain ⟨R₁, hR₁, C₁, hC₁, hmat⟩ :=
    exists_opNorm_rescaled_diagMissingScatteringMatrix_sub_le hN hk hη θ rStar
  let R₂ : ℝ := max (max R₀ R₁) (C₁ / δ)
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le hR₀ ((le_max_left _ _).trans (le_max_left _ _))
  let C₂ : ℝ := C_pert * C₁ + C₀
  have hC₂_pos : 0 < C₂ := add_pos (mul_pos hC_pert hC₁) hC₀
  refine ⟨R₂, hR₂_pos, C₂, hC₂_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hR₂_pos hR
  have hR_vec : R₀ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR_mat : R₁ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hR_delta : C₁ / R ≤ δ := by
    have hdiv : C₁ / δ ≤ R := (le_max_right _ _).trans hR
    exact (div_le_iff₀ hR_pos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hdiv)
  set D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
  set s : ℂ := farFieldMatrixScale k R η
  have hs_ne : s ≠ 0 := farFieldMatrixScale_ne_zero hk hR_pos hη
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  set D' : Matrix (Fin N) (Fin N) ℂ := s • D
  have hD'_bound : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D' - unitPhaseZeroDiagMat 1 w)‖ ≤ C₁ / R :=
    hmat R hR_mat
  obtain ⟨hgap', hproj'⟩ := hpert D' (C₁ / R) (div_nonneg hC₁.le hR_pos.le) hR_delta hD'_bound
  have hgap : (Matrix.toEuclideanLin D).singularValues 1 <
      (Matrix.toEuclideanLin D).singularValues 0 := by
    rw [singularValues_smul_toEuclideanLin s D 1, singularValues_smul_toEuclideanLin s D 0] at hgap'
    exact lt_of_mul_lt_mul_left hgap' hs_norm_pos.le
  refine ⟨hgap, fun U₁ hU₁ heig r hr ↦ ?_⟩
  have heig' : Matrix.toEuclideanLin (D' * D'ᴴ) U₁ =
      ((Matrix.toEuclideanLin D').singularValues 0 ^ 2 : ℂ) • U₁ := by
    rw [toEuclideanLin_smul_mul_conjTranspose, heig, smul_smul,
      singularValues_smul_toEuclideanLin s D 0]
    congr 1
    push_cast
    ring
  have hQ_diff : ‖noiseProj (fun _ : Fin 1 ↦ U₁) -
      noiseProj (fun _ : Fin 1 ↦ asympSteeringVec k θ rStar)‖ ≤ C_pert * (C₁ / R) := by
    simpa only [asympSteeringVec_def] using hproj' U₁ hU₁ heig'
  obtain ⟨hr_ne, _, hf_err⟩ := hvec R hR_vec r hr
  set f := normalizedTestVec k (circularArray R θ) r
  set u := farFieldUnitPhase k R • asympSteeringVec k θ r
  set Q₁ := noiseProj (fun _ : Fin 1 ↦ U₁)
  set Q₀ := noiseProj (fun _ : Fin 1 ↦ asympSteeringVec k θ rStar)
  have hf_norm : ‖f‖ = 1 := norm_normalizedTestVec hk ⟨⟨0, hN1⟩, hr_ne _⟩
  have hQ₀_orth : Orthonormal ℂ (fun _ : Fin 1 ↦ asympSteeringVec k θ rStar) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    simp [hij, inner_self_eq_norm_sq_to_K, norm_asympSteeringVec hN1]
  have hQ₀_u_norm : ‖Q₀ u‖ = Real.sqrt (asympImagingRadicand k θ r rStar) := by
    have hsmul : Q₀ u = farFieldUnitPhase k R • Q₀ (asympSteeringVec k θ r) := by
      simp [u]
    rw [hsmul, norm_smul, norm_farFieldUnitPhase, one_mul,
      ← norm_sq_noiseProj_asympSteeringVec_eq hN1, Real.sqrt_sq (norm_nonneg _)]
  have htri : ‖Q₁ f - Q₀ u‖ ≤ (C_pert * C₁ + C₀) / R := by
    have hsplit : Q₁ f - Q₀ u = (Q₁ - Q₀) f + Q₀ (f - u) := by
      simp [map_sub]
    have h1 : ‖(Q₁ - Q₀) f‖ ≤ C_pert * C₁ / R := by
      calc ‖(Q₁ - Q₀) f‖
          ≤ ‖Q₁ - Q₀‖ * ‖f‖ := (Q₁ - Q₀).le_opNorm f
        _ = ‖Q₁ - Q₀‖ := by rw [hf_norm, mul_one]
        _ ≤ C_pert * (C₁ / R) := hQ_diff
        _ = C_pert * C₁ / R := by ring
    have h2 : ‖Q₀ (f - u)‖ ≤ C₀ / R :=
      (norm_noiseProj_le hQ₀_orth (f - u)).trans hf_err
    calc ‖Q₁ f - Q₀ u‖
        ≤ ‖(Q₁ - Q₀) f‖ + ‖Q₀ (f - u)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ C_pert * C₁ / R + C₀ / R := add_le_add h1 h2
      _ = (C_pert * C₁ + C₀) / R := by ring
  rw [← hQ₀_u_norm]
  exact (abs_norm_sub_norm_le (Q₁ f) (Q₀ u)).trans htri

/-- **Asymptotic singular-value ratio of `diagMissingScatteringMatrix`**: for `3 ≤ N`, `0 < k`,
`η ≠ 0`, `θ : Fin N → ℝ`, and `rStar ∈ ℝ²`, the ratio `σ₁(D_R) / σ₀(D_R)` converges to
`(N - 1)⁻¹` as `R → +∞`. -/
theorem tendsto_singularValue_ratio_diagMissingScatteringMatrix
    {N : ℕ} (hN : 3 ≤ N) {k : ℝ} (hk : 0 < k) {η : ℂ} (hη : η ≠ 0) (θ : Fin N → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun R : ℝ ↦
        (Matrix.toEuclideanLin
            (diagMissingScatteringMatrix k η (circularArray R θ) rStar)).singularValues 1 /
          (Matrix.toEuclideanLin
            (diagMissingScatteringMatrix k η (circularArray R θ) rStar)).singularValues 0)
      atTop (𝓝 (((N : ℝ) - 1)⁻¹)) := by
  have hN2 : 2 ≤ N := by omega
  let w : Fin N → ℂ := fun n ↦ planeWavePhase k (θ n) rStar
  have hw : ∀ n : Fin N, ‖w n‖ = 1 := fun n ↦ norm_planeWavePhase k (θ n) rStar
  let D₀ : Matrix (Fin N) (Fin N) ℂ := unitPhaseZeroDiagMat 1 w
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hσ0_D0 : (Matrix.toEuclideanLin D₀).singularValues 0 = (N : ℝ) - 1 := by
    simpa [D₀] using singularValues_unitPhaseZeroDiagMat_zero hN2 1 hw
  have hσ1_D0 : (Matrix.toEuclideanLin D₀).singularValues 1 = 1 := by
    simpa [D₀] using singularValues_unitPhaseZeroDiagMat_of_pos hN2 1 hw i1 Nat.one_pos
  obtain ⟨R₁, hR₁, C₁, hC₁, hmat⟩ :=
    exists_opNorm_rescaled_diagMissingScatteringMatrix_sub_le hN hk hη θ rStar
  let s : ℝ → ℂ := fun R ↦ farFieldMatrixScale k R η
  let D' : ℝ → Matrix (Fin N) (Fin N) ℂ := fun R ↦
    s R • diagMissingScatteringMatrix k η (circularArray R θ) rStar
  have hs_ne : ∀ R : ℝ, 0 < R → s R ≠ 0 := fun R hR ↦ farFieldMatrixScale_ne_zero hk hR hη
  have hσ_lim : ∀ i : Fin N,
      Tendsto (fun R : ℝ ↦ (Matrix.toEuclideanLin (D' R)).singularValues i)
        atTop (𝓝 ((Matrix.toEuclideanLin D₀).singularValues i)) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul C₁)
    filter_upwards [eventually_ge_atTop R₁] with R hR
    exact ((abs_singularValues_sub_le_opNorm (D' R) D₀ i).trans (hmat R hR)).trans_eq
      (div_eq_mul_inv C₁ R)
  have hσ1_lim : Tendsto (fun R : ℝ ↦ (Matrix.toEuclideanLin (D' R)).singularValues 1)
      atTop (𝓝 1) := by
    simpa only [i1, hσ1_D0] using hσ_lim i1
  have hσ0_lim : Tendsto (fun R : ℝ ↦ (Matrix.toEuclideanLin (D' R)).singularValues 0)
      atTop (𝓝 ((N : ℝ) - 1)) := by
    simpa only [i0, hσ0_D0] using hσ_lim i0
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hratio_lim : Tendsto
      (fun R : ℝ ↦
        (Matrix.toEuclideanLin (D' R)).singularValues 1 /
          (Matrix.toEuclideanLin (D' R)).singularValues 0)
      atTop (𝓝 (((N : ℝ) - 1)⁻¹)) := by
    have hdiv := hσ1_lim.div hσ0_lim hN1_ne
    simp only [one_div] at hdiv
    exact hdiv
  refine hratio_lim.congr' ?_
  filter_upwards [eventually_ge_atTop R₁] with R hR
  have hR_pos : 0 < R := lt_of_lt_of_le hR₁ hR
  have hsn : ‖s R‖ ≠ 0 := norm_ne_zero_iff.mpr (hs_ne R hR_pos)
  dsimp only [D']
  rw [singularValues_smul_toEuclideanLin (s R) _ 1, singularValues_smul_toEuclideanLin (s R) _ 0,
    mul_div_mul_left _ _ hsn]

/-- Unconditional existence of a family `U₁ : ℝ → EuclideanSpace ℂ (Fin N)` selecting at each
radius `R` a unit top left-singular vector of
`diagMissingScatteringMatrix k η (circularArray R θ) rStar`. -/
theorem exists_top_leftSingularVec_family {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (η : ℂ)
    (θ : Fin N → ℝ) (rStar : EuclideanSpace ℝ (Fin 2)) :
    ∃ U₁ : ℝ → EuclideanSpace ℂ (Fin N), ∀ R : ℝ,
      let D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
      ‖U₁ R‖ = 1 ∧
      Matrix.toEuclideanLin (D * Dᴴ) (U₁ R) =
        ((Matrix.toEuclideanLin D).singularValues 0 ^ 2 : ℂ) • U₁ R := by
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := finrank_euclideanSpace_fin
  let i0 : Fin N := ⟨0, hN⟩
  let A_of : ℝ → EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) := fun R ↦
    Matrix.toEuclideanLin (diagMissingScatteringMatrix k η (circularArray R θ) rStar)
  let U₁ : ℝ → EuclideanSpace ℂ (Fin N) := fun R ↦
    (A_of R).isSymmetric_self_comp_adjoint.eigenvectorBasis hfin i0
  refine ⟨U₁, fun R ↦ ?_⟩
  set D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
  set A := Matrix.toEuclideanLin D
  refine ⟨(A.isSymmetric_self_comp_adjoint.eigenvectorBasis hfin).norm_eq_one i0, ?_⟩
  have heig := A.isSymmetric_self_comp_adjoint.apply_eigenvectorBasis hfin i0
  have hcomp : Matrix.toEuclideanLin (D * Dᴴ) = A ∘ₗ LinearMap.adjoint A := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same]
  rw [hcomp]
  change (A ∘ₗ LinearMap.adjoint A) (U₁ R) = ((A.singularValues 0 : ℂ) ^ 2) • U₁ R
  rw [heig, ← A.sq_singularValues_eq_eigenvalues_self_comp_adjoint hfin hN]
  push_cast
  rfl

/-- Pointwise far-field convergence of the noise-subspace projection norm for any family `U₁` of
unit top left-singular vectors of `diagMissingScatteringMatrix`: as `R → +∞`,
`‖noiseProj (fun _ ↦ U₁ R) (normalizedTestVec k (circularArray R θ) r)‖` converges to
`√(asympImagingRadicand k θ r rStar)` for every `r ∈ ℝ²`. -/
theorem tendsto_norm_noiseProj_diagMissing_atTop {N : ℕ} (hN : 3 ≤ N)
    {k : ℝ} (hk : 0 < k) {η : ℂ} (hη : η ≠ 0) (θ : Fin N → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2))
    {U₁ : ℝ → EuclideanSpace ℂ (Fin N)}
    (hU₁ : ∀ R : ℝ,
      let D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
      ‖U₁ R‖ = 1 ∧
      Matrix.toEuclideanLin (D * Dᴴ) (U₁ R) =
        ((Matrix.toEuclideanLin D).singularValues 0 ^ 2 : ℂ) • U₁ R)
    (r : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun R : ℝ ↦
        ‖noiseProj (fun _ : Fin 1 ↦ U₁ R) (normalizedTestVec k (circularArray R θ) r)‖)
      atTop (𝓝 (Real.sqrt (asympImagingRadicand k θ r rStar))) := by
  obtain ⟨R₂, _, C₂, _, hstruct⟩ :=
    exists_farField_diagMissingMusic_structure hN hk hη θ rStar (norm_nonneg r)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul C₂)
  filter_upwards [eventually_ge_atTop R₂] with R hR
  obtain ⟨hnorm, heig⟩ := hU₁ R
  exact ((hstruct R hR).2 (U₁ R) hnorm heig r le_rfl).trans_eq (div_eq_mul_inv C₂ R)

/-- At the true anomaly location `r = rStar`, the noise-subspace projection norm converges to `0`
as `R → +∞`. -/
theorem tendsto_norm_noiseProj_diagMissing_atTop_self {N : ℕ} (hN : 3 ≤ N)
    {k : ℝ} (hk : 0 < k) {η : ℂ} (hη : η ≠ 0) (θ : Fin N → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2))
    {U₁ : ℝ → EuclideanSpace ℂ (Fin N)}
    (hU₁ : ∀ R : ℝ,
      let D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
      ‖U₁ R‖ = 1 ∧
      Matrix.toEuclideanLin (D * Dᴴ) (U₁ R) =
        ((Matrix.toEuclideanLin D).singularValues 0 ^ 2 : ℂ) • U₁ R) :
    Tendsto
      (fun R : ℝ ↦
        ‖noiseProj (fun _ : Fin 1 ↦ U₁ R) (normalizedTestVec k (circularArray R θ) rStar)‖)
      atTop (𝓝 0) := by
  simpa only [asympImagingRadicand_self, Real.sqrt_zero] using
    tendsto_norm_noiseProj_diagMissing_atTop hN hk hη θ rStar hU₁ rStar

/-- For `3 ≤ N` and any search point `r` with `0 < asympImagingRadicand k θ r rStar`, the
noise-subspace projection norm at the true anomaly `rStar` is strictly smaller than at `r` for all
sufficiently large array radii `R`. -/
theorem eventually_norm_noiseProj_diagMissing_self_lt {N : ℕ} (hN : 3 ≤ N)
    {k : ℝ} (hk : 0 < k) {η : ℂ} (hη : η ≠ 0) (θ : Fin N → ℝ)
    (rStar r : EuclideanSpace ℝ (Fin 2))
    {U₁ : ℝ → EuclideanSpace ℂ (Fin N)}
    (hU₁ : ∀ R : ℝ,
      let D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
      ‖U₁ R‖ = 1 ∧
      Matrix.toEuclideanLin (D * Dᴴ) (U₁ R) =
        ((Matrix.toEuclideanLin D).singularValues 0 ^ 2 : ℂ) • U₁ R)
    (hrad : 0 < asympImagingRadicand k θ r rStar) :
    ∀ᶠ R : ℝ in atTop,
      ‖noiseProj (fun _ : Fin 1 ↦ U₁ R) (normalizedTestVec k (circularArray R θ) rStar)‖ <
        ‖noiseProj (fun _ : Fin 1 ↦ U₁ R) (normalizedTestVec k (circularArray R θ) r)‖ :=
  (tendsto_norm_noiseProj_diagMissing_atTop_self hN hk hη θ rStar hU₁).eventually_lt
    (tendsto_norm_noiseProj_diagMissing_atTop hN hk hη θ rStar hU₁ r)
    (Real.sqrt_pos.mpr hrad)

/-- **Pointwise far-field convergence of zero-diagonal MUSIC away from zeros of the radicand**:
whenever `0 < asympImagingRadicand k θ r rStar`, `traditionalMusicImaging (fun _ ↦ U₁ R) k
(circularArray R θ) r` converges as `R → +∞` to `asympMusicImaging k θ r rStar` (and thus
strictly exceeds `hollowSurrogateImaging k θ r rStar` by the factor `N / (N - 1)`). -/
theorem tendsto_diagMissingMusic_atTop_of_radicand_pos {N : ℕ} (hN : 3 ≤ N)
    {k : ℝ} (hk : 0 < k) {η : ℂ} (hη : η ≠ 0) (θ : Fin N → ℝ)
    (rStar r : EuclideanSpace ℝ (Fin 2))
    {U₁ : ℝ → EuclideanSpace ℂ (Fin N)}
    (hU₁ : ∀ R : ℝ,
      let D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
      ‖U₁ R‖ = 1 ∧
      Matrix.toEuclideanLin (D * Dᴴ) (U₁ R) =
        ((Matrix.toEuclideanLin D).singularValues 0 ^ 2 : ℂ) • U₁ R)
    (hrad : 0 < asympImagingRadicand k θ r rStar) :
    Tendsto
      (fun R : ℝ ↦ traditionalMusicImaging (fun _ : Fin 1 ↦ U₁ R) k (circularArray R θ) r)
      atTop (𝓝 (asympMusicImaging k θ r rStar)) := by
  have hsqrt_ne : Real.sqrt (asympImagingRadicand k θ r rStar) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  simp_rw [traditionalMusicImaging_eq_inv_norm]
  rw [asympMusicImaging_def]
  exact (tendsto_norm_noiseProj_diagMissing_atTop hN hk hη θ rStar hU₁ r).inv₀ hsqrt_ne

/-- Because the far-field limit `asympMusicImaging k θ r rStar` strictly exceeds
`hollowSurrogateImaging k θ r rStar` by `N / (N - 1)` when `0 < asympImagingRadicand k θ r rStar`,
the genuine zero-diagonal Hankel-SVD imaging functional does not converge to
`hollowSurrogateImaging k θ r rStar` as `R → +∞`. -/
theorem not_tendsto_diagMissingMusic_hollowSurrogateImaging {N : ℕ} (hN : 3 ≤ N)
    {k : ℝ} (hk : 0 < k) {η : ℂ} (hη : η ≠ 0) (θ : Fin N → ℝ)
    (rStar r : EuclideanSpace ℝ (Fin 2))
    {U₁ : ℝ → EuclideanSpace ℂ (Fin N)}
    (hU₁ : ∀ R : ℝ,
      let D := diagMissingScatteringMatrix k η (circularArray R θ) rStar
      ‖U₁ R‖ = 1 ∧
      Matrix.toEuclideanLin (D * Dᴴ) (U₁ R) =
        ((Matrix.toEuclideanLin D).singularValues 0 ^ 2 : ℂ) • U₁ R)
    (hrad : 0 < asympImagingRadicand k θ r rStar) :
    ¬ Tendsto
      (fun R : ℝ ↦ traditionalMusicImaging (fun _ : Fin 1 ↦ U₁ R) k (circularArray R θ) r)
      atTop (𝓝 (hollowSurrogateImaging k θ r rStar)) := by
  intro hlim
  have h1 := tendsto_diagMissingMusic_atTop_of_radicand_pos hN hk hη θ rStar r hU₁ hrad
  exact (hollowSurrogateImaging_lt_asympMusicImaging (by omega) hrad).ne
    (tendsto_nhds_unique hlim h1)

end FarFieldStructure

/-! ### 3. Near-Antenna Behavior, Unnormalized Limit, and Disproof of Zero Limit -/

section NearAntennaLimits

private theorem norm_euclideanSpace_single_one {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (n : Fin N) :
    ‖EuclideanSpace.single n (1 : 𝕜)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single n (1 : 𝕜)‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single n]
    · simp [EuclideanSpace.single]
    · intro m _ hm
      simp [EuclideanSpace.single, hm]
    · simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem tendsto_sum_zero {α ι : Type*} {F : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      simpa using (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem neBot_nhdsNE_euclideanTwo (a : EuclideanSpace ℝ (Fin 2)) :
    (𝓝[≠] a).NeBot := by
  refine Filter.neBot_iff.mpr fun hbot ↦ ?_
  have hmem : (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝[≠] a := by
    rw [hbot]
    trivial
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
  obtain ⟨U, hUa, hU⟩ := hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hUa
  let p : EuclideanSpace ℝ (Fin 2) := a + (ε / 2) • EuclideanSpace.single (0 : Fin 2) 1
  have hp_ball : p ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hε), norm_euclideanSpace_single_one (𝕜 := ℝ) 0, mul_one]
    linarith
  have hp_ne : p ≠ a := by
    intro h
    have h0 : p 0 = a 0 := congrArg (fun x ↦ x 0) h
    simp only [p, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      ite_true, smul_eq_mul, mul_one] at h0
    linarith
  exact hU ⟨hball hp_ball, hp_ne⟩

/-- Near-antenna logarithmic blowup of the 2D cylindrical incident field: for `0 < k` and any
antenna `a`, `‖incidentField2D k a r‖ → +∞` as `r → a` (`r ≠ a`). -/
theorem tendsto_norm_incidentField2D_atTop {k : ℝ} (hk : 0 < k) (a : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun r : EuclideanSpace ℝ (Fin 2) ↦ ‖incidentField2D k a r‖) (𝓝[≠] a) atTop := by
  have hkdist : Tendsto (fun r : EuclideanSpace ℝ (Fin 2) ↦ k * dist a r) (𝓝[≠] a) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun r : EuclideanSpace ℝ (Fin 2) ↦ k * dist a r) :=
        continuous_const.mul (continuous_const.dist continuous_id)
      simpa using (hcont.tendsto a).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ a)
      exact mul_pos hk (dist_pos.mpr hr.symm)
  have hhank := Complex.tendsto_norm_hankelH1Int_zero_nhdsGT_zero.comp hkdist
  have hnorm_eq : (fun r : EuclideanSpace ℝ (Fin 2) ↦ ‖incidentField2D k a r‖) =
      fun r ↦ (1 / 4 : ℝ) * ‖Complex.hankelH1Int 0 (k * dist a r)‖ := by
    ext r
    rw [incidentField2D_def, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
  rw [hnorm_eq]
  exact hhank.const_mul_atTop (by norm_num)

private theorem tendsto_inv_smul_illuminatingVec_nhdsNE {N : ℕ} {k : ℝ} (hk : 0 < k)
    {a : Fin N → EuclideanSpace ℝ (Fin 2)} (ha : Function.Injective a) (n : Fin N) :
    Tendsto (fun r : EuclideanSpace ℝ (Fin 2) ↦
        (incidentField2D k (a n) r)⁻¹ • illuminatingVec k a r)
      (𝓝[≠] (a n)) (𝓝 (EuclideanSpace.single n (1 : ℂ))) := by
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin N) :=
    fun r ↦ (incidentField2D k (a n) r)⁻¹ • illuminatingVec k a r
  have hinv_zero : Tendsto (fun r : EuclideanSpace ℝ (Fin 2) ↦ (incidentField2D k (a n) r)⁻¹)
      (𝓝[≠] (a n)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_inv]
    exact tendsto_inv_atTop_zero.comp (tendsto_norm_incidentField2D_atTop hk (a n))
  have hcoord : ∀ m : Fin N,
      Tendsto (fun r : EuclideanSpace ℝ (Fin 2) ↦
        ‖v r m - (EuclideanSpace.single n (1 : ℂ)) m‖ ^ 2) (𝓝[≠] (a n)) (𝓝 0) := by
    intro m
    by_cases hmn : m = n
    · subst hmn
      have hev : (fun r ↦ ‖v r m - (EuclideanSpace.single m (1 : ℂ)) m‖ ^ 2) =ᶠ[𝓝[≠] (a m)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ a m)
        have hinc_ne : incidentField2D k (a m) r ≠ 0 := incidentField2D_ne_zero hk hr.symm
        simp only [v, PiLp.smul_apply, smul_eq_mul, illuminatingVec_apply,
          inv_mul_cancel₀ hinc_ne, EuclideanSpace.single, PiLp.single_apply, ite_true,
          sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact tendsto_const_nhds.congr' hev.symm
    · have ha_ne : a n ≠ a m := fun h ↦ hmn (ha h).symm
      have hcont : ContinuousAt (incidentField2D k (a m)) (a n) :=
        (contDiffAt_incidentField2D hk ha_ne).continuousAt
      have hprod : Tendsto (fun r ↦ v r m) (𝓝[≠] (a n)) (𝓝 0) := by
        have hmul := hinv_zero.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        rw [zero_mul] at hmul
        simpa only [v, PiLp.smul_apply, smul_eq_mul, illuminatingVec_apply] using hmul
      have hsub : Tendsto (fun r ↦ ‖v r m - (EuclideanSpace.single n (1 : ℂ)) m‖ ^ 2)
          (𝓝[≠] (a n)) (𝓝 0) := by
        have hs : (EuclideanSpace.single n (1 : ℂ)) m = 0 := by
          simp [EuclideanSpace.single, Ne.symm hmn]
        rw [hs]
        simpa using (hprod.norm.pow 2)
      exact hsub
  have hnorm_sq : Tendsto (fun r ↦ ‖v r - EuclideanSpace.single n (1 : ℂ)‖ ^ 2)
      (𝓝[≠] (a n)) (𝓝 0) := by
    have hsum : Tendsto (fun r ↦ ∑ m : Fin N, ‖v r m - (EuclideanSpace.single n (1 : ℂ)) m‖ ^ 2)
        (𝓝[≠] (a n)) (𝓝 0) :=
      tendsto_sum_zero Finset.univ fun m _ ↦ hcoord m
    refine hsum.congr fun r ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun r ↦ Real.sqrt (‖v r - EuclideanSpace.single n (1 : ℂ)‖ ^ 2))
      (𝓝[≠] (a n)) (𝓝 0) := by
    simpa using hnorm_sq.sqrt
  exact hsqrt.congr fun r ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Near-antenna convergence of the normalized noise-projection norm**: for `0 < k`, pairwise
distinct antenna positions `a`, an antenna index `n`, and any signal family `U`, the norm
`‖noiseProj U (normalizedTestVec k a r)‖` converges to `‖noiseProj U (EuclideanSpace.single n 1)‖`
as `r → a n` (`r ≠ a n`). -/
theorem tendsto_norm_noiseProj_normalizedTestVec_nhdsNE_antenna {N M : ℕ} {k : ℝ} (hk : 0 < k)
    {a : Fin N → EuclideanSpace ℝ (Fin 2)} (ha : Function.Injective a) (n : Fin N)
    (U : Fin M → EuclideanSpace ℂ (Fin N)) :
    Tendsto (fun r : EuclideanSpace ℝ (Fin 2) ↦ ‖noiseProj U (normalizedTestVec k a r)‖)
      (𝓝[≠] (a n)) (𝓝 ‖noiseProj U (EuclideanSpace.single n 1)‖) := by
  let eₙ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single n 1
  have heₙ_norm : ‖eₙ‖ = 1 := norm_euclideanSpace_single_one (𝕜 := ℂ) n
  have heₙ_ne : eₙ ≠ 0 := norm_ne_zero_iff.mp (by rw [heₙ_norm]; exact one_ne_zero)
  have hnorm_cont : ContinuousAt normalizeVec eₙ := by
    have heq : normalizeVec = fun w : EuclideanSpace ℂ (Fin N) ↦ ‖w‖⁻¹ • w :=
      funext normalizeVec_def
    rw [heq]
    exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr heₙ_ne)).smul continuousAt_id
  have hv := tendsto_inv_smul_illuminatingVec_nhdsNE hk ha n
  have hnorm_v : Tendsto
      (fun r ↦ ‖noiseProj U (normalizeVec ((incidentField2D k (a n) r)⁻¹ • illuminatingVec k a r))‖)
      (𝓝[≠] (a n)) (𝓝 ‖noiseProj U (normalizeVec eₙ)‖) :=
    ((noiseProj U).continuous.continuousAt.norm.tendsto.comp (hnorm_cont.tendsto.comp hv))
  have hnorm_eₙ : normalizeVec eₙ = eₙ := by
    rw [normalizeVec_def, heₙ_norm, inv_one, one_smul]
  rw [hnorm_eₙ] at hnorm_v
  refine hnorm_v.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ a n)
  have hinc_ne : incidentField2D k (a n) r ≠ 0 := incidentField2D_ne_zero hk hr.symm
  rw [normalizedTestVec_def]
  have hid : illuminatingVec k a r =
      incidentField2D k (a n) r • ((incidentField2D k (a n) r)⁻¹ • illuminatingVec k a r) := by
    rw [smul_smul, mul_inv_cancel₀ hinc_ne, one_smul]
  conv_rhs => rw [hid]
  exact (norm_clm_normalizeVec_smul (noiseProj U) hinc_ne _).symm

/-- **Repaired near-antenna limit for normalized MUSIC**: for `0 < k`, injective antenna array `a`,
and `noiseProj U (EuclideanSpace.single n 1) ≠ 0`, `traditionalMusicImaging U k a r` converges to
`‖noiseProj U (EuclideanSpace.single n 1)‖⁻¹` as `r → a n` (`r ≠ a n`). -/
theorem tendsto_traditionalMusicImaging_nhdsNE_antenna {N M : ℕ} {k : ℝ} (hk : 0 < k)
    {a : Fin N → EuclideanSpace ℝ (Fin 2)} (ha : Function.Injective a) (n : Fin N)
    {U : Fin M → EuclideanSpace ℂ (Fin N)} (hproj : noiseProj U (EuclideanSpace.single n 1) ≠ 0) :
    Tendsto (traditionalMusicImaging U k a) (𝓝[≠] (a n))
      (𝓝 (‖noiseProj U (EuclideanSpace.single n 1)‖⁻¹)) := by
  have hfn : traditionalMusicImaging U k a =
      fun r ↦ (‖noiseProj U (normalizedTestVec k a r)‖)⁻¹ :=
    funext fun r ↦ traditionalMusicImaging_eq_inv_norm U k a r
  rw [hfn]
  exact (tendsto_norm_noiseProj_normalizedTestVec_nhdsNE_antenna hk ha n U).inv₀
    (norm_ne_zero_iff.mpr hproj)

/-- Specialization of the repaired near-antenna limit to a rank-one unit signal vector `U 0` of
uniform coordinate modulus `‖U 0 n‖² = N⁻¹` (`2 ≤ N`): `traditionalMusicImaging U k a` converges to
`√(N / (N - 1)) > 1` as `r → a n` (`r ≠ a n`). -/
theorem tendsto_traditionalMusicImaging_single_uniform_modulus {N : ℕ} (hN : 2 ≤ N)
    {k : ℝ} (hk : 0 < k) {a : Fin N → EuclideanSpace ℝ (Fin 2)} (ha : Function.Injective a)
    (n : Fin N) {U : Fin 1 → EuclideanSpace ℂ (Fin N)} (hU : Orthonormal ℂ U)
    (hUn : ‖U 0 n‖ ^ 2 = (N : ℝ)⁻¹) :
    Tendsto (traditionalMusicImaging U k a) (𝓝[≠] (a n))
        (𝓝 (Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)))) ∧
      1 < Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) := by
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have heₙ_norm : ‖EuclideanSpace.single n (1 : ℂ)‖ = 1 :=
    norm_euclideanSpace_single_one (𝕜 := ℂ) n
  have hsq : ‖noiseProj U (EuclideanSpace.single n 1)‖ ^ 2 = ((N : ℝ) - 1) / (N : ℝ) := by
    rw [norm_sq_noiseProj hU, heₙ_norm, one_pow, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hinner : ‖⟪U 0, EuclideanSpace.single n (1 : ℂ)⟫_ℂ‖ ^ 2 = (N : ℝ)⁻¹ := by
      rw [EuclideanSpace.inner_single_right, one_mul, ← RCLike.star_def, norm_star, hUn]
    rw [hinner]
    field_simp [hN0.ne']
  have hpos_sq : 0 < ((N : ℝ) - 1) / (N : ℝ) := div_pos hN1 hN0
  have hproj_ne : noiseProj U (EuclideanSpace.single n 1) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    linarith
  have hlim_val : ‖noiseProj U (EuclideanSpace.single n 1)‖⁻¹ =
      Real.sqrt ((N : ℝ) / ((N : ℝ) - 1)) := by
    have hnorm_eq : ‖noiseProj U (EuclideanSpace.single n 1)‖ =
        Real.sqrt (((N : ℝ) - 1) / (N : ℝ)) := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_eq, ← Real.sqrt_inv, inv_div]
  refine ⟨?_, ?_⟩
  · simpa only [hlim_val] using tendsto_traditionalMusicImaging_nhdsNE_antenna hk ha n hproj_ne
  · conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by rw [one_lt_div hN1]; linarith)

/-- **Refutation of the near-antenna zero limit for normalized MUSIC**: for `0 < k`, injective
antenna array `a`, orthonormal tuple `U`, and `noiseProj U (EuclideanSpace.single n 1) ≠ 0`,
`traditionalMusicImaging U k a` does not tend to `0` as `r → a n` (`r ≠ a n`). -/
theorem not_tendsto_traditionalMusicImaging_zero_nhdsNE_antenna {N M : ℕ} {k : ℝ} (hk : 0 < k)
    {a : Fin N → EuclideanSpace ℝ (Fin 2)} (ha : Function.Injective a) (n : Fin N)
    {U : Fin M → EuclideanSpace ℂ (Fin N)} (hU : Orthonormal ℂ U)
    (hproj : noiseProj U (EuclideanSpace.single n 1) ≠ 0) :
    ¬ Tendsto (traditionalMusicImaging U k a) (𝓝[≠] (a n)) (𝓝 0) := by
  intro hzero
  have : (𝓝[≠] (a n)).NeBot := neBot_nhdsNE_euclideanTwo (a n)
  have hpos_lim : 0 < ‖noiseProj U (EuclideanSpace.single n 1)‖ := norm_pos_iff.mpr hproj
  have hev_pos : ∀ᶠ r in 𝓝[≠] (a n), 0 < ‖noiseProj U (normalizedTestVec k a r)‖ :=
    (tendsto_norm_noiseProj_normalizedTestVec_nhdsNE_antenna hk ha n U).eventually
      (lt_mem_nhds hpos_lim)
  have hev_ge_one : ∀ᶠ r in 𝓝[≠] (a n), 1 ≤ traditionalMusicImaging U k a r :=
    hev_pos.mono fun r hr ↦ one_le_traditionalMusicImaging hU hr
  exact absurd (ge_of_tendsto hzero hev_ge_one) (by norm_num)

/-- **Near-antenna zero limit for the unnormalized MUSIC functional**: for `0 < k`, injective
antenna array `a`, and `noiseProj U (EuclideanSpace.single n 1) ≠ 0`,
`unnormalizedMusicFunctional U (illuminatingVec k a r) → 0` as `r → a n` (`r ≠ a n`). -/
theorem tendsto_unnormalizedMusicImaging_zero_nhdsNE_antenna {N M : ℕ} {k : ℝ} (hk : 0 < k)
    {a : Fin N → EuclideanSpace ℝ (Fin 2)} (ha : Function.Injective a) (n : Fin N)
    {U : Fin M → EuclideanSpace ℂ (Fin N)} (hproj : noiseProj U (EuclideanSpace.single n 1) ≠ 0) :
    Tendsto
      (fun r : EuclideanSpace ℝ (Fin 2) ↦ unnormalizedMusicFunctional U (illuminatingVec k a r))
      (𝓝[≠] (a n)) (𝓝 0) := by
  have hv := tendsto_inv_smul_illuminatingVec_nhdsNE hk ha n
  have hproj_norm : Tendsto
      (fun r ↦ ‖noiseProj U ((incidentField2D k (a n) r)⁻¹ • illuminatingVec k a r)‖)
      (𝓝[≠] (a n)) (𝓝 ‖noiseProj U (EuclideanSpace.single n 1)‖) :=
    (noiseProj U).continuous.continuousAt.norm.tendsto.comp hv
  have hpos_lim : 0 < ‖noiseProj U (EuclideanSpace.single n 1)‖ := norm_pos_iff.mpr hproj
  have hprod_atTop : Tendsto
      (fun r ↦ ‖incidentField2D k (a n) r‖ *
        ‖noiseProj U ((incidentField2D k (a n) r)⁻¹ • illuminatingVec k a r)‖)
      (𝓝[≠] (a n)) atTop :=
    (tendsto_norm_incidentField2D_atTop hk (a n)).atTop_mul_pos hpos_lim hproj_norm
  have hnorm_atTop : Tendsto (fun r ↦ ‖noiseProj U (illuminatingVec k a r)‖)
      (𝓝[≠] (a n)) atTop := by
    refine hprod_atTop.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ a n)
    have hinc_ne : incidentField2D k (a n) r ≠ 0 := incidentField2D_ne_zero hk hr.symm
    rw [← norm_smul, ← (noiseProj U).map_smul, smul_smul, mul_inv_cancel₀ hinc_ne, one_smul]
  simp_rw [unnormalizedMusicFunctional_def]
  exact tendsto_inv_atTop_zero.comp hnorm_atTop

end NearAntennaLimits

end Papers.arxiv_2411_07460
