module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Ye, Shubin Fu, Eric T. Chung, "A
   fast cosine transformation accelerated method for predicting effective thermal conductivity",
   arXiv:2404.02433, https://arxiv.org/abs/2404.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02433.FastCosine
public import Papers.arxiv_2404_02433.Preconditioner

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples for Source Statement Discrepancies

Concrete, compiling counterexamples on the canonical discrete carriers verifying each printed
notation or hypothesis discrepancy documented in `README.md#formalization-notes` (alongside
`Papers.arxiv_2404_02433.homogeneousAffinePressure_unnegated_effectiveConductivity` in
`Discretization.lean`).

## Main declarations

* `Papers.arxiv_2404_02433.counterexample_lem_cond_off_diagonal_vacuous`: on any positive
  reference medium and a `2 × 2 × 2` heterogeneous positive-conductivity grid (`κx ∈ {1, 4}`), no
  positive constants `0 < Λ' ≤ Λ''` satisfy the two-argument off-diagonal bilinear inequality of
  Lemma 3.1 for all pairs `(z, q)`.
* `Papers.arxiv_2404_02433.literalLambdaLowerPaper`,
  `Papers.arxiv_2404_02433.literalLambdaUpperPaper`,
  `Papers.arxiv_2404_02433.counterexample_literal_lambda_fifth_term_inlet`: dividing the fifth
  (outlet) ratio in `\Lambda', \Lambda''` by `ref.κIn` rather than `ref.κOut` violates both the
  quadratic-form upper bound and the preconditioned condition number bound when
  `ref.κIn ≠ ref.κOut`.
* `Papers.arxiv_2404_02433.literalDCT1DSumToN`,
  `Papers.arxiv_2404_02433.literalBackwardDCT1DSumToN`,
  `Papers.arxiv_2404_02433.counterexample_literal_dct1d_upper_limit_N`: summing `0..N` rather
  than `0..N - 1` in Definition 3.2 fails 1D DCT inversion on `N = 2`.
* `Papers.arxiv_2404_02433.literalIDFT2DUnprimed`,
  `Papers.arxiv_2404_02433.counterexample_idft_unprimed_index`: placing unprimed `\hat{w}_{i,j}`
  inside `\sum_{i', j'}` in the 2D inverse DFT annihilates mode `(1, 0)` on `2 × 2` and fails to
  invert `forwardDFT2D`.
* `Papers.arxiv_2404_02433.counterexample_ifct_pre_self_referential_rhs`: solving the printed
  self-referential `iFCT-Pre` equations on `2 × 2` produces a complex `backwardDFT2D` output with
  nonzero imaginary part that fails to match `backwardDCT2D`.

## Source correspondence & errata

* `main-text.tex` (`arXiv:2404.02433`): lines 409–411, 416–417,
  463, 467, 594, and 630–634. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_02433

open Matrix NumericalAnalysis.DiscontinuousGalerkin
open scoped MatrixOrder

private lemma rayleigh_quotient_ratio_le_precondCondNumber {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {M A : Matrix I I ℝ} (hM : M.PosDef) (hA : A.PosDef) {z₁ z₂ : I → ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (dotProduct z₂ (A *ᵥ z₂) / dotProduct z₂ (M *ᵥ z₂)) /
      (dotProduct z₁ (A *ᵥ z₁) / dotProduct z₁ (M *ᵥ z₁)) ≤ precondCondNumber M A := by
  set S : Matrix I I ℝ := CFC.sqrt M
  have := hM.posSemidef.nonneg
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp (by simpa using (CFC.sqrt_nonneg M).1)
  have hdetM : M.det ≠ 0 := isUnit_iff_ne_zero.mp (M.isUnit_iff_isUnit_det.mp hM.isUnit)
  have hdetS : IsUnit S.det := by
    rw [← CFC.sq_sqrt M, pow_two, det_mul, mul_ne_zero_iff] at hdetM
    exact hdetM.1.isUnit
  have hquadM : ∀ z : I → ℝ, dotProduct (S *ᵥ z) (S *ᵥ z) = dotProduct z (M *ᵥ z) := fun z ↦ by
    rw [hS_symm.dotProduct_mulVec_comm, mulVec_mulVec, ← pow_two, CFC.sq_sqrt M, dotProduct_comm]
  have hquadA : ∀ z : I → ℝ,
      dotProduct (S *ᵥ z) (symmPrecondMatrix M A *ᵥ (S *ᵥ z)) = dotProduct z (A *ᵥ z) :=
    fun z ↦ by
      rw [symmPrecondMatrix_def, mulVec_mulVec, Matrix.mul_assoc (S⁻¹ * A) S⁻¹ S,
        nonsing_inv_mul S hdetS, Matrix.mul_one, ← mulVec_mulVec, dotProduct_comm (S *ᵥ z),
        hS_symm.dotProduct_mulVec_comm, mulVec_mulVec, mul_nonsing_inv S hdetS, one_mulVec,
        dotProduct_comm]
  have hB := posDef_symmPrecondMatrix hM hA
  have hM1 : 0 < dotProduct z₁ (M *ᵥ z₁) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_pos hz₁
  have hM2 : 0 < dotProduct z₂ (M *ᵥ z₂) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_pos hz₂
  have hmin : hB.isHermitian.isSymm.minEigenvalue ≤
      dotProduct z₁ (A *ᵥ z₁) / dotProduct z₁ (M *ᵥ z₁) :=
    (le_div_iff₀ hM1).mpr (by
      simpa only [hquadM z₁, hquadA z₁] using
        hB.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (S *ᵥ z₁))
  have hmax : dotProduct z₂ (A *ᵥ z₂) / dotProduct z₂ (M *ᵥ z₂) ≤
      hB.isHermitian.isSymm.maxEigenvalue :=
    (div_le_iff₀ hM2).mpr (by
      simpa only [hquadM z₂, hquadA z₂] using
        hB.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul (S *ᵥ z₂))
  rw [precondCondNumber_eq_spectralCond_symmPrecond hM hA, PosDef.spectralCond_def]
  exact div_le_div₀ hB.maxEigenvalue_pos.le hmax hB.isSymm_minEigenvalue_pos hmin

/-- Off-diagonal vacuity of the literal two-argument bilinear inequality: on a positive
heterogeneous `2 × 2 × 2` conductivity profile (`κx` taking values `1` and `4`), for every
homogeneous reference medium `ref` there exist no `0 < Λ' ≤ Λ''` bounding `tpfaBilinear`
between `Λ' * refBilinear` and `Λ'' * refBilinear` for all pairs `(z, q)`. -/
theorem counterexample_lem_cond_off_diagonal_vacuous :
    ∃ κx κy κz : GridIndex 2 2 2 → ℝ,
      (∀ idx, 0 < κx idx ∧ 0 < κy idx ∧ 0 < κz idx) ∧
      (∀ idx, κx idx = 1 ∨ κx idx = 4) ∧
      κx (0, 0, 0) = 1 ∧ κx (0, 1, 0) = 4 ∧
      ∀ (ref : HomogeneousReference), ref.IsPositive →
        ¬ ∃ Λ' Λ'' : ℝ, 0 < Λ' ∧ Λ' ≤ Λ'' ∧
          ∀ z q : GridIndex 2 2 2 → ℝ,
            Λ' * refBilinear ref z q ≤ tpfaBilinear κx κy κz z q ∧
            tpfaBilinear κx κy κz z q ≤ Λ'' * refBilinear ref z q := by
  let κx : GridIndex 2 2 2 → ℝ := fun idx ↦ if idx.2.1.1 = 0 then 1 else 4
  let κy : GridIndex 2 2 2 → ℝ := fun _ ↦ 1
  let κz : GridIndex 2 2 2 → ℝ := fun _ ↦ 1
  refine ⟨κx, κy, κz, fun idx ↦ ⟨by dsimp [κx]; split_ifs <;> norm_num, zero_lt_one, zero_lt_one⟩,
    fun idx ↦ by dsimp [κx]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl],
    by simp [κx], by simp [κx], fun ref _ ⟨Λ', Λ'', _, _, hbilin⟩ ↦ ?_⟩
  let z : GridIndex 2 2 2 → ℝ := fun idx ↦
    if idx.1.1 = 0 then (if idx.2.1.1 = 0 then 1 else -1) else 0
  let q : GridIndex 2 2 2 → ℝ := fun idx ↦ if idx.1.1 = 1 then 1 else 0
  have href0 : refBilinear ref z q = 0 := by
    simp [refBilinear_def, refBilinearStar_def, Fin.sum_univ_two, z, q]
  have htpfa6 : tpfaBilinear κx κy κz z q = 6 := by
    simp [tpfaBilinear_def, tpfaBilinearStar_def, Fin.sum_univ_two, z, q, κx, κy, κz,
      harmonicMean_def]
    norm_num
  have hhi := (hbilin z q).2
  rw [href0, htpfa6, mul_zero] at hhi
  linarith

/-- Literal lower ratio expression dividing the fifth (`\kappa^{\mathrm{out}}_{\min}`) entry by
`ref.κIn` rather than `ref.κOut`. -/
noncomputable def literalLambdaLowerPaper {Nx Ny Nz : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz)
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (ref : HomogeneousReference) : ℝ :=
  min (min (min (min (kappaXMin hNx hNy hNz κx / ref.κx) (kappaYMin hNx hNy hNz κy / ref.κy))
    (kappaZMin hNx hNy hNz κz / ref.κz)) (kappaInMin hNx hNy hNz κz / ref.κIn))
    (kappaOutMin hNx hNy hNz κz / ref.κIn)
theorem literalLambdaLowerPaper_def {Nx Ny Nz : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz)
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (ref : HomogeneousReference) :
    literalLambdaLowerPaper hNx hNy hNz κx κy κz ref =
      min (min (min (min (kappaXMin hNx hNy hNz κx / ref.κx) (kappaYMin hNx hNy hNz κy / ref.κy))
        (kappaZMin hNx hNy hNz κz / ref.κz)) (kappaInMin hNx hNy hNz κz / ref.κIn))
        (kappaOutMin hNx hNy hNz κz / ref.κIn) := by rfl

/-- Literal upper ratio expression dividing the fifth (`\kappa^{\mathrm{out}}_{\max}`) entry by
`ref.κIn` rather than `ref.κOut`. -/
noncomputable def literalLambdaUpperPaper {Nx Ny Nz : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz)
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (ref : HomogeneousReference) : ℝ :=
  max (max (max (max (kappaXMax hNx hNy hNz κx / ref.κx) (kappaYMax hNx hNy hNz κy / ref.κy))
    (kappaZMax hNx hNy hNz κz / ref.κz)) (kappaInMax hNx hNy hNz κz / ref.κIn))
    (kappaOutMax hNx hNy hNz κz / ref.κIn)
theorem literalLambdaUpperPaper_def {Nx Ny Nz : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz)
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (ref : HomogeneousReference) :
    literalLambdaUpperPaper hNx hNy hNz κx κy κz ref =
      max (max (max (max (kappaXMax hNx hNy hNz κx / ref.κx) (kappaYMax hNx hNy hNz κy / ref.κy))
        (kappaZMax hNx hNy hNz κz / ref.κz)) (kappaInMax hNx hNy hNz κz / ref.κIn))
        (kappaOutMax hNx hNy hNz κz / ref.κIn) := by rfl

/-- Counterexample showing that dividing the outlet ratio by `ref.κIn` instead of `ref.κOut`
violates both the upper quadratic form bound and the preconditioned condition number bound when
`ref.κIn ≠ ref.κOut`. -/
theorem counterexample_literal_lambda_fifth_term_inlet :
    let h2 : 2 ≤ 2 := le_rfl
    ∃ (κx κy κz : GridIndex 2 2 2 → ℝ) (ref : HomogeneousReference),
      (∀ idx, 0 < κx idx ∧ 0 < κy idx ∧ 0 < κz idx) ∧
      ref.IsPositive ∧ ref.κIn ≠ ref.κOut ∧
      (∃ z : GridIndex 2 2 2 → ℝ,
        literalLambdaUpperPaper h2 h2 h2 κx κy κz ref * refBilinear ref z z <
          tpfaBilinear κx κy κz z z) ∧
      literalLambdaUpperPaper h2 h2 h2 κx κy κz ref /
        literalLambdaLowerPaper h2 h2 h2 κx κy κz ref <
        precondCondNumber (refMatrix 2 2 2 ref) (tpfaMatrix κx κy κz) := by
  intro h2
  let κ : GridIndex 2 2 2 → ℝ := fun _ ↦ 1
  let ref : HomogeneousReference := ⟨1, 1, 1, 1, 1 / 10⟩
  have href : ref.IsPositive := by rw [HomogeneousReference.isPositive_iff]; norm_num [ref]
  have hκ : ∀ idx, 0 < κ idx := fun _ ↦ zero_lt_one
  have hx1 : kappaXMin h2 h2 h2 κ = 1 := le_antisymm
    (((le_kappaXMin_iff h2 h2 h2 κ _).mp le_rfl 0 0 0).trans_eq (by simp [κ, harmonicFaceX_apply]))
    ((le_kappaXMin_iff h2 h2 h2 κ 1).mpr fun _ _ _ ↦ by simp [κ, harmonicFaceX_apply])
  have hx2 : kappaXMax h2 h2 h2 κ = 1 := le_antisymm
    ((kappaXMax_le_iff h2 h2 h2 κ 1).mpr fun _ _ _ ↦ by simp [κ, harmonicFaceX_apply])
    (((kappaXMax_le_iff h2 h2 h2 κ _).mp le_rfl 0 0 0).trans_eq' (by simp [κ, harmonicFaceX_apply]))
  have hy1 : kappaYMin h2 h2 h2 κ = 1 := le_antisymm
    (((le_kappaYMin_iff h2 h2 h2 κ _).mp le_rfl 0 0 0).trans_eq (by simp [κ, harmonicFaceY_apply]))
    ((le_kappaYMin_iff h2 h2 h2 κ 1).mpr fun _ _ _ ↦ by simp [κ, harmonicFaceY_apply])
  have hy2 : kappaYMax h2 h2 h2 κ = 1 := le_antisymm
    ((kappaYMax_le_iff h2 h2 h2 κ 1).mpr fun _ _ _ ↦ by simp [κ, harmonicFaceY_apply])
    (((kappaYMax_le_iff h2 h2 h2 κ _).mp le_rfl 0 0 0).trans_eq' (by simp [κ, harmonicFaceY_apply]))
  have hz1 : kappaZMin h2 h2 h2 κ = 1 := le_antisymm
    (((le_kappaZMin_iff h2 h2 h2 κ _).mp le_rfl 0 0 0).trans_eq (by simp [κ, harmonicFaceZ_apply]))
    ((le_kappaZMin_iff h2 h2 h2 κ 1).mpr fun _ _ _ ↦ by simp [κ, harmonicFaceZ_apply])
  have hz2 : kappaZMax h2 h2 h2 κ = 1 := le_antisymm
    ((kappaZMax_le_iff h2 h2 h2 κ 1).mpr fun _ _ _ ↦ by simp [κ, harmonicFaceZ_apply])
    (((kappaZMax_le_iff h2 h2 h2 κ _).mp le_rfl 0 0 0).trans_eq' (by simp [κ, harmonicFaceZ_apply]))
  have hin1 : kappaInMin h2 h2 h2 κ = 1 := le_antisymm
    ((le_kappaInMin_iff h2 h2 h2 κ _).mp le_rfl 0 0)
    ((le_kappaInMin_iff h2 h2 h2 κ 1).mpr fun _ _ ↦ le_rfl)
  have hin2 : kappaInMax h2 h2 h2 κ = 1 := le_antisymm
    ((kappaInMax_le_iff h2 h2 h2 κ 1).mpr fun _ _ ↦ le_rfl)
    ((kappaInMax_le_iff h2 h2 h2 κ _).mp le_rfl 0 0)
  have hout1 : kappaOutMin h2 h2 h2 κ = 1 := le_antisymm
    ((le_kappaOutMin_iff h2 h2 h2 κ _).mp le_rfl 0 0)
    ((le_kappaOutMin_iff h2 h2 h2 κ 1).mpr fun _ _ ↦ le_rfl)
  have hout2 : kappaOutMax h2 h2 h2 κ = 1 := le_antisymm
    ((kappaOutMax_le_iff h2 h2 h2 κ 1).mpr fun _ _ ↦ le_rfl)
    ((kappaOutMax_le_iff h2 h2 h2 κ _).mp le_rfl 0 0)
  have hlo : literalLambdaLowerPaper h2 h2 h2 κ κ κ ref = 1 := by
    rw [literalLambdaLowerPaper_def, hx1, hy1, hz1, hin1, hout1]; norm_num [ref]
  have hhi : literalLambdaUpperPaper h2 h2 h2 κ κ κ ref = 1 := by
    rw [literalLambdaUpperPaper_def, hx2, hy2, hz2, hin2, hout2]; norm_num [ref]
  let z₁ : GridIndex 2 2 2 → ℝ := fun idx ↦ if idx.2.2.1 = 0 then 1 else 0
  let z₂ : GridIndex 2 2 2 → ℝ := fun idx ↦ if idx.2.2.1 = 1 then 1 else 0
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by simpa [z₁] using congrFun h0 (0, 0, 0)
  have hz₂_ne : z₂ ≠ 0 := fun h0 ↦ by simpa [z₂] using congrFun h0 (0, 0, 1)
  have hM1 : refBilinear ref z₁ z₁ = 12 := by
    simp [refBilinear_def, refBilinearStar_def, z₁, ref]; norm_num
  have hM2 : refBilinear ref z₂ z₂ = 24 / 5 := by
    simp [refBilinear_def, refBilinearStar_def, z₂, ref]; norm_num
  have hA1 : tpfaBilinear κ κ κ z₁ z₁ = 12 := by
    simp [tpfaBilinear_def, tpfaBilinearStar_def, z₁, κ]; norm_num
  have hA2 : tpfaBilinear κ κ κ z₂ z₂ = 12 := by
    simp [tpfaBilinear_def, tpfaBilinearStar_def, z₂, κ]; norm_num
  refine ⟨κ, κ, κ, ref, fun idx ↦ ⟨hκ idx, hκ idx, hκ idx⟩, href, by norm_num [ref],
    ⟨z₂, by rw [hhi, hM2, hA2]; norm_num⟩, ?_⟩
  have hray := rayleigh_quotient_ratio_le_precondCondNumber (posDef_refMatrix 2 2 2 href)
    (posDef_tpfaMatrix hκ hκ hκ) hz₁_ne hz₂_ne
  simp only [dotProduct_tpfaMatrix_mulVec, dotProduct_refMatrix_mulVec, hA1, hA2, hM1, hM2] at hray
  rw [hhi, hlo]; linarith

/-- Literal forward 1D DCT sum over `i = 0, …, N` (`Fin (N + 1)`) instead of `0, …, N - 1`. -/
noncomputable def literalDCT1DSumToN (N : ℕ) (u : Fin (N + 1) → ℝ) (i' : Fin (N + 1)) : ℝ :=
  ∑ i : Fin (N + 1), u i * Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ)))
theorem literalDCT1DSumToN_def (N : ℕ) (u : Fin (N + 1) → ℝ) :
    literalDCT1DSumToN N u = fun i' ↦ ∑ i : Fin (N + 1),
      u i * Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ))) := by rfl
@[simp, grind =] theorem literalDCT1DSumToN_apply (N : ℕ) (u : Fin (N + 1) → ℝ)
    (i' : Fin (N + 1)) : literalDCT1DSumToN N u i' = ∑ i : Fin (N + 1),
      u i * Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ))) := by rfl

/-- Literal backward 1D DCT sum over `i' = 0, …, N` (`Fin (N + 1)`) instead of `0, …, N - 1`. -/
noncomputable def literalBackwardDCT1DSumToN (N : ℕ) (uHat : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : ℝ :=
  (2 / (N : ℝ)) * ∑ i' : Fin (N + 1), uHat i' * dctWeight i'.1 *
    Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ)))
theorem literalBackwardDCT1DSumToN_def (N : ℕ) (uHat : Fin (N + 1) → ℝ) :
    literalBackwardDCT1DSumToN N uHat = fun i ↦ (2 / (N : ℝ)) * ∑ i' : Fin (N + 1),
      uHat i' * dctWeight i'.1 *
        Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ))) := by rfl
@[simp, grind =] theorem literalBackwardDCT1DSumToN_apply (N : ℕ) (uHat : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : literalBackwardDCT1DSumToN N uHat i = (2 / (N : ℝ)) * ∑ i' : Fin (N + 1),
      uHat i' * dctWeight i'.1 *
        Real.cos (Real.pi * ((2 * (i.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (N : ℝ))) := by rfl

/-- For `N = 2` and constant input `u = fun _ ↦ 1`, summing `0..N` (`Fin (N + 1)`) produces `2` at
index `1` rather than `1`, failing the 1D DCT inversion identity. -/
theorem counterexample_literal_dct1d_upper_limit_N :
    let u : Fin 3 → ℝ := fun _ ↦ 1
    literalBackwardDCT1DSumToN 2 (literalDCT1DSumToN 2 u) 1 = 2 ∧
      literalBackwardDCT1DSumToN 2 (literalDCT1DSumToN 2 u) ≠ u ∧
      backwardDCT1D (fun i' : Fin 2 ↦ literalDCT1DSumToN 2 u ⟨i'.1, by omega⟩) ≠ fun _ ↦ 1 := by
  intro u
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hc1 : Real.cos (Real.pi * ((2 * 0 + 1) * 1) / (2 * 2)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * ((2 * 0 + 1) * 1) / (2 * 2) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hc3 : Real.cos (Real.pi * ((2 * 1 + 1) * 1) / (2 * 2)) = -Real.sqrt 2 / 2 := by
    rw [show Real.pi * ((2 * 1 + 1) * 1) / (2 * 2) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  have hc5 : Real.cos (Real.pi * ((2 * 2 + 1) * 1) / (2 * 2)) = -Real.sqrt 2 / 2 := by
    rw [show Real.pi * ((2 * 2 + 1) * 1) / (2 * 2) = Real.pi / 4 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_four]; ring
  have hc6 : Real.cos (Real.pi * ((2 * 1 + 1) * 2) / (2 * 2)) = 0 := by
    rw [show Real.pi * ((2 * 1 + 1) * 2) / (2 * 2) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have h0 : literalDCT1DSumToN 2 u 0 = 3 := by
    rw [literalDCT1DSumToN_apply, Fin.sum_univ_three]
    simp [u]; norm_num
  have h1 : literalDCT1DSumToN 2 u 1 = -Real.sqrt 2 / 2 := by
    rw [literalDCT1DSumToN_apply, Fin.sum_univ_three]
    simp only [u, one_mul, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    rw [hc1, hc3, hc5]; ring
  have hback : literalBackwardDCT1DSumToN 2 (literalDCT1DSumToN 2 u) 1 = 2 := by
    rw [literalBackwardDCT1DSumToN_apply, Fin.sum_univ_three, h0, h1]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, dctWeight_zero,
      dctWeight_of_ne_zero one_ne_zero, dctWeight_of_ne_zero (by decide : (2 : ℕ) ≠ 0),
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Real.cos_zero]
    rw [hc3, hc6]; nlinarith [hs2]
  have hback2 : backwardDCT1D (fun i' : Fin 2 ↦ literalDCT1DSumToN 2 u ⟨i'.1, by omega⟩) 1 = 2 := by
    rw [backwardDCT1D_apply, Fin.sum_univ_two]
    have hi0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 3) = 0 := rfl
    have hi1 : (⟨(1 : Fin 2).1, by omega⟩ : Fin 3) = 1 := rfl
    rw [hi0, hi1, h0, h1]
    simp only [Fin.val_zero, Fin.val_one, dctWeight_zero, dctWeight_of_ne_zero one_ne_zero,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Real.cos_zero]
    rw [hc3]; nlinarith [hs2]
  refine ⟨hback, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval := congrFun h 1; rw [hback] at hval; norm_num [u] at hval
  · have hval := congrFun h 1; rw [hback2] at hval; norm_num at hval

/-- Literal printed 2D inverse DFT sum placing unprimed `\hat{w}_{i, j}` inside `\sum_{i', j'}`. -/
noncomputable def literalIDFT2DUnprimed {Nx Ny : ℕ}
    (wHat : Fin Nx → Fin Ny → ℂ) (i : Fin Nx) (j : Fin Ny) : ℂ :=
  (1 / ((Nx : ℂ) * (Ny : ℂ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny,
    wHat i j * Complex.exp
      (2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (Nx : ℂ) +
        (j.1 : ℂ) * (j'.1 : ℂ) / (Ny : ℂ)))
theorem literalIDFT2DUnprimed_def {Nx Ny : ℕ} (wHat : Fin Nx → Fin Ny → ℂ) :
    literalIDFT2DUnprimed wHat = fun i j ↦
      (1 / ((Nx : ℂ) * (Ny : ℂ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny,
        wHat i j * Complex.exp
          (2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (Nx : ℂ) +
            (j.1 : ℂ) * (j'.1 : ℂ) / (Ny : ℂ))) := by rfl
@[simp, grind =] theorem literalIDFT2DUnprimed_apply {Nx Ny : ℕ}
    (wHat : Fin Nx → Fin Ny → ℂ) (i : Fin Nx) (j : Fin Ny) :
    literalIDFT2DUnprimed wHat i j =
      (1 / ((Nx : ℂ) * (Ny : ℂ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny,
        wHat i j * Complex.exp
          (2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (Nx : ℂ) +
            (j.1 : ℂ) * (j'.1 : ℂ) / (Ny : ℂ))) := by rfl

/-- Summing `\hat{w}_{i, j}` instead of `\hat{w}_{i', j'}` in the 2D inverse DFT annihilates mode
`(1, 0)` on `2 × 2` for every spectral array `wHat`, failing to invert `forwardDFT2D`. -/
theorem counterexample_idft_unprimed_index :
    (∀ wHat : Fin 2 → Fin 2 → ℂ, literalIDFT2DUnprimed wHat 1 0 = 0) ∧
    ∃ w : Fin 2 → Fin 2 → ℂ, literalIDFT2DUnprimed (forwardDFT2D w) ≠ w := by
  have hzero : ∀ wHat : Fin 2 → Fin 2 → ℂ, literalIDFT2DUnprimed wHat 1 0 = 0 := fun wHat ↦ by
    rw [literalIDFT2DUnprimed_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, mul_zero, zero_div, add_zero, Complex.exp_zero, mul_one]
    have hexp : Complex.exp (2 * Complex.I * Real.pi * (1 * 1 / 2)) = -1 := by
      rw [show 2 * Complex.I * (Real.pi : ℂ) * (1 * 1 / 2) = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
    rw [show 2 * Complex.I * (Real.pi : ℂ) * (1 / 2) = 2 * Complex.I * Real.pi * (1 * 1 / 2)
      by ring, hexp]
    ring
  refine ⟨hzero, fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then 1 else 0, fun h ↦ ?_⟩
  have hval := congrFun (congrFun h 1) 0
  rw [hzero] at hval; norm_num at hval

/-- On `Nx = 2, Ny = 2` with `vHat 1 0 = 1` and `0` elsewhere, solving all four printed
self-referential `iFCT-Pre` equations yields a unique `2 × 2` spectral array `\hat{w}` whose
`backwardDFT2D` output has nonzero imaginary part at `(0, 0)` and fails to recover
`backwardDCT2D vHat` (even after taking real parts and `iFctPost2D`). -/
theorem counterexample_ifct_pre_self_referential_rhs :
    let vHat : Fin 2 → Fin 2 → ℝ := fun i' j' ↦ if i'.1 = 1 ∧ j'.1 = 0 then 1 else 0
    let ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)
    (∃! w10 : ℂ, w10 = ω * ((vHat 1 0 : ℂ) - Complex.I * w10)) ∧
    ∀ wHat : Fin 2 → Fin 2 → ℂ,
      wHat 0 0 = (vHat 0 0 : ℂ) →
      wHat 0 1 = ω * ((vHat 0 1 : ℂ) - Complex.I * wHat 0 1) →
      wHat 1 0 = ω * ((vHat 1 0 : ℂ) - Complex.I * wHat 1 0) →
      wHat 1 1 = iFctPre2D vHat 1 1 →
      (backwardDFT2D wHat 0 0).im ≠ 0 ∧
        iFctPost2D (fun i j ↦ (backwardDFT2D wHat i j).re) 0 0 ≠ backwardDCT2D vHat 0 0 ∧
        backwardDFT2D wHat 0 0 ≠ (backwardDCT2D vHat 0 0 : ℂ) := by
  intro vHat ω
  have hω : ω = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [ω]
    rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hden_ne : (1 : ℂ) + Complex.I * ω ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [hω] at him
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
    linarith [Real.sqrt_pos.mpr two_pos]
  have hexists : ∃! w10 : ℂ, w10 = ω * ((vHat 1 0 : ℂ) - Complex.I * w10) := by
    have hv1 : (vHat 1 0 : ℂ) = 1 := by simp [vHat]
    refine ⟨ω / (1 + Complex.I * ω), ?_, fun y hy ↦ ?_⟩
    · rw [hv1]
      have hmul := div_mul_cancel₀ ω hden_ne
      linear_combination hmul
    · rw [hv1] at hy
      exact (eq_div_iff hden_ne).mpr (by linear_combination hy)
  refine ⟨hexists, fun wHat hw00_eq hw01_eq hw10_eq hw11_eq ↦ ?_⟩
  have hw00_z : wHat 0 0 = 0 := by simp [hw00_eq, vHat]
  have hw01_z : wHat 0 1 = 0 := by
    have hv01 : (vHat 0 1 : ℂ) = 0 := by simp [vHat]
    rw [hv01] at hw01_eq
    have hmul0 : wHat 0 1 * (1 + Complex.I * ω) = 0 := by linear_combination hw01_eq
    exact (mul_eq_zero.mp hmul0).resolve_right hden_ne
  have hw11_z : wHat 1 1 = 0 := by
    rw [hw11_eq, iFctPre2D_apply]
    simp [vHat]
  have hw00 : backwardDFT2D wHat 0 0 = (1 / 4 : ℂ) * wHat 1 0 := by
    rw [backwardDFT2D_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_mul, zero_div, add_zero, mul_zero, Complex.exp_zero, mul_one,
      hw00_z, hw01_z, hw11_z]
    ring
  have hv1 : (vHat 1 0 : ℂ) = 1 := by simp [vHat]
  rw [hv1, hω] at hw10_eq
  have hdct : backwardDCT2D vHat 0 0 = Real.sqrt 2 / 4 := by
    rw [backwardDCT2D_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, vHat, one_ne_zero, and_self,
      and_false, ↓reduceIte, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero,
      zero_mul, zero_div, Real.cos_zero, mul_one, zero_add, add_zero, dctWeight_zero,
      dctWeight_of_ne_zero one_ne_zero]
    rw [show Real.pi / (2 * 2) = Real.pi / 4 by ring, Real.cos_pi_div_four]; norm_num; ring
  set a := (wHat 1 0).re
  set b := (wHat 1 0).im
  have hre : a = Real.sqrt 2 / 2 * (1 + b + a) := by
    have h := congrArg Complex.re hw10_eq
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im,
      Complex.one_im, Complex.mul_im] at h
    linarith
  have him : b = Real.sqrt 2 / 2 * (1 + b - a) := by
    have h := congrArg Complex.im hw10_eq
    simp only [Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im,
      Complex.one_im, Complex.mul_re] at h
    linarith
  have hw_re : (backwardDFT2D wHat 0 0).re = a / 4 := by rw [hw00]; simp [a]; ring
  have hw_im : (backwardDFT2D wHat 0 0).im = b / 4 := by rw [hw00]; simp [b]; ring
  have hb_ne : b ≠ 0 := by
    intro hb0; rw [hb0] at hre him
    have ha1 : a = 1 := by nlinarith
    rw [ha1] at hre; nlinarith [hs2_sq]
  have him_ne : (backwardDFT2D wHat 0 0).im ≠ 0 := by
    rw [hw_im]; exact div_ne_zero hb_ne (by norm_num)
  have hpost00 : iFctPost2D (fun i j ↦ (backwardDFT2D wHat i j).re) 0 0 =
      (backwardDFT2D wHat 0 0).re := by
    simp [iFctPost2D_apply, iFctPostIndex1D_apply]
  have hre_ne : iFctPost2D (fun i j ↦ (backwardDFT2D wHat i j).re) 0 0 ≠
      backwardDCT2D vHat 0 0 := by
    rw [hpost00, hw_re, hdct]
    intro ha_eq
    have ha_s2 : a = Real.sqrt 2 := by linarith
    have hsum : a + b = Real.sqrt 2 * (1 + b) := by linarith [hre, him]
    rw [ha_s2] at hsum
    rcases mul_eq_zero.mp (by linear_combination -hsum : b * (Real.sqrt 2 - 1) = 0) with hb0 | _
    · exact hb_ne hb0
    · nlinarith [hs2_sq]
  exact ⟨him_ne, hre_ne, fun h ↦ him_ne (by rw [h, Complex.ofReal_im])⟩

end Papers.arxiv_2404_02433
