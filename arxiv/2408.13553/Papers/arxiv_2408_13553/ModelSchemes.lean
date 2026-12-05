module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Decoupling
   technology for systems of evolutionary equations", arXiv:2408.13553v1,
   https://arxiv.org/abs/2408.13553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13553.Basic
public import Papers.arxiv_2408_13553.ExplicitImplicit
public import Papers.arxiv_2408_13553.ModelProblem
public import Papers.arxiv_2408_13553.Multicomponent

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Component Scheme Realizations, Equivalences, and Model Stability

Formalization of the Section 5 (`Numerical experiments`) componentwise `2 × 2` scheme realizations
`(5.7)`--`(5.25)`, algebraic scheme equivalences, `(5.13)` discrepancy counterexample, and
unconditional stability instantiations on the discontinuous `P₁` cross-diffusion operator
`modelDiffusionZeroMeanOp` from Petr N. Vabishchevich, *"Decoupling technology for systems of
evolutionary equations"* (`arXiv:2408.13553v1`).

## Main declarations

- **Componentwise `2 × 2` realizations (`(5.7)`--`(5.13)`)**: `scheme_5_7_iff`, `scheme_5_8_iff`,
  `scheme_3_8_fin2_iff`, `scheme_5_9_erratum_counterexample`, `IsDouglasRachford2x2Step`,
  `scheme_5_10_iff`, `IsPeacemanRachford2x2Step`, `scheme_5_11_iff`,
  `IsInhomPeacemanRachford2x2Step`, `scheme_5_12_iff`, `scheme_3_16_half_componentwise_iff`,
  `scheme_5_13_erratum_counterexample`.
- **Row/column `2 × 2` realizations & equivalences (`(5.14)`--`(5.25)`)**:
  `scheme_5_14_row_sum`, `scheme_5_14_col_sum`, `scheme_5_15_row_blocks`,
  `scheme_5_16_col_blocks`, `IsRowSplit2x2Step`, `scheme_5_18_iff`,
  `scheme_5_18_sigma_one_iff_3_8`, `IsColSplit2x2Step`, `scheme_5_19_iff`,
  `scheme_5_20_row_iff_5_8`, `IsColRegularized2x2Step`, `scheme_5_23_iff`,
  `IsFryazinovStrang4StageStep`, `scheme_5_25_row_iff_5_11`.
- **Unconditional stability on `modelDiffusionZeroMeanOp`**:
  `modelDiffusion_diagExplicitImplicit_stability`,
  `modelDiffusion_triangExplicitImplicit_stability`,
  `modelDiffusion_factorizedAltTriang_stability`,
  `modelDiffusion_threeLevelDiag_stability`,
  `modelDiffusion_threeLevelAltTriang_stability`,
  `modelDiffusion_rowComponentwise_stability`,
  `modelDiffusion_colComponentwise_stability`,
  `modelDiffusion_rowRegularized_stability`,
  `modelDiffusion_colRegularized_stability`,
  `modelDiffusion_fryazinovStrangRow_stability`,
  `modelDiffusion_fryazinovStrangCol_stability`.

## Source correspondence

- `DC-sys.tex`:
  - Equations `(\ref{5.7})`--`(\ref{5.12})`: `scheme_5_7_iff`, `scheme_5_8_iff`,
    `scheme_3_8_fin2_iff`, `scheme_5_9_erratum_counterexample`, `scheme_5_10_iff`,
    `scheme_5_11_iff`, `scheme_5_12_iff`.
  - Equation `(\ref{5.13})`: `scheme_3_16_half_componentwise_iff`,
    `scheme_5_13_erratum_counterexample`.
  - Equations `(\ref{5.14})`--`(\ref{5.25})`: `scheme_5_14_row_sum`, `scheme_5_14_col_sum`,
    `scheme_5_15_row_blocks`, `scheme_5_16_col_blocks`, `scheme_5_18_iff`,
    `scheme_5_18_sigma_one_iff_3_8`, `scheme_5_19_iff`, `scheme_5_20_row_iff_5_8`,
    `scheme_5_23_iff`, `scheme_5_25_row_iff_5_11`.

## Formalization Notes

- **Equation `(\ref{5.9})` (`DC-sys.tex:1119–1124`)**: The first component equation is printed
  with explicit `A_{11} y_1^n` rather than implicit `A_{11} y_1^{n+1}` from `(\ref{3.8})`.
  `scheme_3_8_fin2_iff` gives the exact `2 × 2` realization of `(\ref{3.8})`,
  `scheme_5_9_erratum_counterexample` refutes the printed equation on `modelDiffusionZeroMeanOp 1`,
  and `scheme_5_18_sigma_one_iff_3_8` establishes its equivalence with `(\ref{5.18})` at `σ = 1`.
- **Equation `(\ref{5.13})` (`DC-sys.tex:1312–1317`)**: Printed with `(y_α^{n+1} - y_α^n)/(2τ)` and
  unscaled `A_{αα} (y_α^{n+1} - 2 y_α^n + y_α^{n-1})` instead of `(y_α^{n+1} - y_α^{n-1})/(2τ)`
  and `(1 / 2) A_{αα} (y_α^{n+1} - 2 y_α^n + y_α^{n-1})` when specializing `(\ref{3.16})` to
  `σ = 1 / 2`. Verified in `scheme_3_16_half_componentwise_iff` and refuted on the discontinuous
  `P₁` cross-diffusion operator `modelDiffusionZeroMeanOp` in
  `scheme_5_13_erratum_counterexample`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap FiniteElement FiniteElement.TaylorHood NumericalAnalysis
open scoped InnerProductSpace

namespace Papers.arxiv_2408_13553

/-! ### Helper Lemmas on `Fin 2` Block Operators -/

section Fin2Helpers

variable {H : Fin 2 → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

private lemma fin2_forall_iff {P : Fin 2 → Prop} : (∀ i : Fin 2, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i; exacts [h0, h1]⟩

omit [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] in
private lemma fin2_ext_iff {x y : PiLp 2 H} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  rw [PiLp.ext_iff, fin2_forall_iff]

private lemma fin2_apply_zero (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    (A x) 0 = blockEntry A 0 0 (x 0) + blockEntry A 0 1 (x 1) := by
  rw [apply_eq_sum_blockEntry, Fin.sum_univ_two]

private lemma fin2_apply_one (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    (A x) 1 = blockEntry A 1 0 (x 0) + blockEntry A 1 1 (x 1) := by
  rw [apply_eq_sum_blockEntry, Fin.sum_univ_two]

private lemma fin2_strictLower_zero (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    (strictLowerBlockOp A x) 0 = 0 := by
  rw [strictLowerBlockOp_apply]
  exact Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_filter.mp hj).2 (Nat.not_lt_zero j.1)

private lemma fin2_strictLower_one (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    (strictLowerBlockOp A x) 1 = blockEntry A 1 0 (x 0) := by
  rw [strictLowerBlockOp_apply, Finset.sum_eq_single 0]
  · intro j _ hj0
    exact absurd (Finset.mem_filter.mp ‹_›).2 (by fin_cases j; exacts [absurd rfl hj0, lt_irrefl 1])
  · intro h0
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, show (0 : Fin 2) < 1 by decide⟩) h0

private lemma fin2_strictUpper_zero (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    (strictUpperBlockOp A x) 0 = blockEntry A 0 1 (x 1) := by
  rw [strictUpperBlockOp_apply, Finset.sum_eq_single 1]
  · intro j hj hj1
    exact absurd (Finset.mem_filter.mp hj).2 (by fin_cases j; exacts [lt_irrefl 0, absurd rfl hj1])
  · intro h1
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, show (0 : Fin 2) < 1 by decide⟩) h1

private lemma fin2_strictUpper_one (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    (strictUpperBlockOp A x) 1 = 0 := by
  rw [strictUpperBlockOp_apply]
  exact Finset.sum_eq_zero fun j hj ↦
    absurd (Finset.mem_filter.mp hj).2 (by fin_cases j <;> decide)

private lemma fin2_lowerHalf_zero (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    (lowerHalfTriangOp A x) 0 = (1 / 2 : ℝ) • blockEntry A 0 0 (x 0) := by
  rw [lowerHalfTriangOp_def, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    fin2_strictLower_zero, diagBlockOp_apply, zero_add]

private lemma fin2_lowerHalf_one (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    (lowerHalfTriangOp A x) 1 =
      blockEntry A 1 0 (x 0) + (1 / 2 : ℝ) • blockEntry A 1 1 (x 1) := by
  rw [lowerHalfTriangOp_def, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    fin2_strictLower_one, diagBlockOp_apply]

private lemma fin2_upperHalf_zero (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    (upperHalfTriangOp A x) 0 =
      (1 / 2 : ℝ) • blockEntry A 0 0 (x 0) + blockEntry A 0 1 (x 1) := by
  rw [upperHalfTriangOp_def, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    diagBlockOp_apply, fin2_strictUpper_zero]

private lemma fin2_upperHalf_one (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    (upperHalfTriangOp A x) 1 = (1 / 2 : ℝ) • blockEntry A 1 1 (x 1) := by
  rw [upperHalfTriangOp_def, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    diagBlockOp_apply, fin2_strictUpper_one, add_zero]

private lemma isUnit_lowerHalf_step [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) {c : ℝ} (hc : 0 < c) :
    IsUnit ((1 : PiLp 2 H →L[ℝ] PiLp 2 H) + c • lowerHalfTriangOp A) := by
  have hform : FormLe ((c / 2) • A) (1 + c • lowerHalfTriangOp A) := by
    intro x
    simp only [smul_apply, add_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
    have hAeq : ⟪A x, x⟫_ℝ = 2 * ⟪lowerHalfTriangOp A x, x⟫_ℝ := by
      have hU : ⟪upperHalfTriangOp A x, x⟫_ℝ = ⟪lowerHalfTriangOp A x, x⟫_ℝ := by
        have hadj := lowerHalfTriangOp_adjoint_of_isSelfAdjoint hA.isSelfAdjoint
        rw [← hadj, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      conv_lhs => rw [← lowerHalfTriangOp_add_upperHalfTriangOp A]
      simp only [add_apply, inner_add_left, hU]; ring
    nlinarith [hc, hAeq, real_inner_self_nonneg (x := x)]
  exact isUnit_of_formLe_smul hA (half_pos hc) hform

end Fin2Helpers

/-! ### Explicit-Implicit and Alternating-Triangular `2 × 2` Schemes `(5.7)`--`(5.13)` -/

section ExplicitImplicit2x2

variable {H : Fin 2 → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Exact componentwise equivalence for the `2 × 2` weighted scheme `(5.7)`. -/
theorem scheme_5_7_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ) (yPrev yNext : PiLp 2 H) :
    IsWeightedTwoLevelStep 1 A τ σ yPrev yNext ↔
      τ⁻¹ • (yNext 0 - yPrev 0) +
          blockEntry A 0 0 (σ • yNext 0 + (1 - σ) • yPrev 0) +
          blockEntry A 0 1 (σ • yNext 1 + (1 - σ) • yPrev 1) = 0 ∧
        τ⁻¹ • (yNext 1 - yPrev 1) +
          blockEntry A 1 0 (σ • yNext 0 + (1 - σ) • yPrev 0) +
          blockEntry A 1 1 (σ • yNext 1 + (1 - σ) • yPrev 1) = 0 := by
  rw [isWeightedTwoLevelStep_iff, one_apply_eq_self, fin2_ext_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    fin2_apply_zero, fin2_apply_one, add_assoc]

/-- Exact componentwise equivalence for the `2 × 2` diagonal explicit-implicit scheme `(5.8)`. -/
theorem scheme_5_8_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    (yPrev yNext : PiLp 2 H) :
    IsDiagExplicitImplicitStep A τ σ yPrev yNext ↔
      (1 + (σ * τ) • blockEntry A 0 0) (τ⁻¹ • (yNext 0 - yPrev 0)) +
          blockEntry A 0 0 (yPrev 0) + blockEntry A 0 1 (yPrev 1) = 0 ∧
        (1 + (σ * τ) • blockEntry A 1 1) (τ⁻¹ • (yNext 1 - yPrev 1)) +
          blockEntry A 1 0 (yPrev 0) + blockEntry A 1 1 (yPrev 1) = 0 := by
  rw [isDiagExplicitImplicitStep_iff hτ, isTwoLevelStep_iff, fin2_ext_iff]
  have h0 : ∀ i : Fin 2,
      (τ⁻¹ • ((1 + (σ * τ) • diagBlockOp A) (yNext - yPrev)) + A yPrev) i =
        (1 + (σ * τ) • blockEntry A i i) (τ⁻¹ • (yNext i - yPrev i)) + (A yPrev) i := fun i ↦ by
    simp only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, diagBlockOp_apply, map_smul]
  rw [PiLp.zero_apply, PiLp.zero_apply, h0 0, h0 1, fin2_apply_zero, fin2_apply_one,
    ← add_assoc, ← add_assoc]

/-- Exact componentwise equivalence for the `2 × 2` lower-triangular explicit-implicit scheme
`(3.8)` (`(L + D) y^{n+1} + L^* y^n = 0`). -/
theorem scheme_3_8_fin2_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ : ℝ) (yPrev yNext : PiLp 2 H) :
    IsTriangExplicitImplicitStep A τ yPrev yNext ↔
      τ⁻¹ • (yNext 0 - yPrev 0) + blockEntry A 0 0 (yNext 0) + blockEntry A 0 1 (yPrev 1) = 0 ∧
        τ⁻¹ • (yNext 1 - yPrev 1) + blockEntry A 1 0 (yNext 0) +
          blockEntry A 1 1 (yNext 1) = 0 := by
  rw [isTriangExplicitImplicitStep_def, fin2_ext_iff]
  simp only [add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    fin2_strictLower_zero, fin2_strictLower_one, fin2_strictUpper_zero, fin2_strictUpper_one,
    diagBlockOp_apply, zero_add, add_zero, add_assoc]

/-- Counterexample on the discontinuous `P₁` cross-diffusion operator
`modelDiffusionZeroMeanOp 1 (by norm_num)` demonstrating that a trajectory step satisfying the
lower-triangular explicit-implicit scheme `(3.8)` violates the first component equation printed
in `(5.9)` (`τ⁻¹ (y^{n+1}_1 - y^n_1) + A_{11} y^n_1 + A_{12} y^n_2 = 0`). -/
theorem scheme_5_9_erratum_counterexample :
    let hmesh := isConformingMesh_uniformTriMesh 1 (by norm_num)
    let A := modelDiffusionZeroMeanOp 1 (by norm_num)
    ∃ yPrev yNext : PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh 1),
      IsTriangExplicitImplicitStep A 1 yPrev yNext ∧
        (1 : ℝ)⁻¹ • (yNext 0 - yPrev 0) +
            blockEntry A 0 0 (yPrev 0) + blockEntry A 0 1 (yPrev 1) ≠ 0 := by
  intro hmesh A
  let q : zeroMeanScalarSubmodule hmesh 1 :=
    ⟨unitSquareZeroMeanLinearPressure 1 (by norm_num) 1 le_rfl,
      unitSquareZeroMeanLinearPressure_mem_zeroMean 1 (by norm_num) 1 le_rfl⟩
  have hq_ne : q ≠ 0 := fun h ↦
    unitSquareZeroMeanLinearPressure_ne_zero 1 (by norm_num) 1 le_rfl (congrArg Subtype.val h)
  let yPrev : PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh 1) := PiLp.single 2 0 q
  have hApos : IsPosDefOp A := modelDiffusionZeroMeanOp_isPosDefOp 1 (by norm_num)
  have hB : FormLe (((1 : ℝ) / 2) • A)
      (1 + (1 : ℝ) • (strictLowerBlockOp A + diagBlockOp A)) := by
    intro x
    simp only [smul_apply, add_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
    have hdiag_nonneg : 0 ≤ ⟪diagBlockOp A x, x⟫_ℝ := by
      have hgam : ⟪A x, x⟫_ℝ ≤ 2 * ⟪diagBlockOp A x, x⟫_ℝ := by
        simpa [smul_apply, inner_smul_left] using
          modelDiffusionZeroMeanOp_gamma_two 1 (by norm_num) x
      linarith [hApos.inner_nonneg x]
    have hsym_eq : ⟪strictLowerBlockOp A x, x⟫_ℝ + ⟪diagBlockOp A x, x⟫_ℝ =
        (1 / 2 : ℝ) * (⟪A x, x⟫_ℝ + ⟪diagBlockOp A x, x⟫_ℝ) := by
      have hU : ⟪strictUpperBlockOp A x, x⟫_ℝ = ⟪strictLowerBlockOp A x, x⟫_ℝ := by
        have hadj := lowerHalfTriangOp_adjoint_of_isSelfAdjoint hApos.isSelfAdjoint
        have hLU : ⟪upperHalfTriangOp A x, x⟫_ℝ = ⟪lowerHalfTriangOp A x, x⟫_ℝ := by
          rw [← hadj, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
        rw [upperHalfTriangOp_def, lowerHalfTriangOp_def] at hLU
        simp only [add_apply, smul_apply, inner_add_left, inner_smul_left,
          RCLike.conj_to_real] at hLU
        linarith
      have hsum : ⟪A x, x⟫_ℝ =
          ⟪strictLowerBlockOp A x, x⟫_ℝ + ⟪diagBlockOp A x, x⟫_ℝ +
            ⟪strictUpperBlockOp A x, x⟫_ℝ := by
        conv_lhs => rw [eq_strictLower_add_diag_add_strictUpper A]
        simp only [add_apply, inner_add_left]
      linarith
    linarith [real_inner_self_nonneg (x := x), hdiag_nonneg, hsym_eq]
  obtain ⟨yNext, hyNext, _⟩ := existsUnique_twoLevelStep (by norm_num : (0 : ℝ) < 1) hApos hB yPrev
  have hstep : IsTriangExplicitImplicitStep A 1 yPrev yNext :=
    (isTriangExplicitImplicitStep_iff (by norm_num : (1 : ℝ) ≠ 0) yPrev yNext).mpr hyNext
  refine ⟨yPrev, yNext, hstep, ?_⟩
  have hexact := ((scheme_3_8_fin2_iff A 1 yPrev yNext).mp hstep).1
  simp only [yPrev, PiLp.single_eq_same, PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0),
    inv_one, one_smul, map_zero, add_zero] at hexact ⊢
  intro hprint
  have hA00pos : IsPosDefOp (blockEntry A 0 0) := by
    have hA' : IsPosDefOp (blockMatrixOp (blockEntry A)) := by rwa [blockMatrixOp_blockEntry]
    exact IsPosDefOp.blockMatrixOp_diag hA' 0
  have hdiff : blockEntry A 0 0 (yNext 0 - q) = 0 := by
    rw [map_sub, show blockEntry A 0 0 (yNext 0) - blockEntry A 0 0 q =
      (yNext 0 - q + blockEntry A 0 0 (yNext 0)) - (yNext 0 - q + blockEntry A 0 0 q) by abel,
      hexact, hprint, sub_self]
  have hy0 : yNext 0 = q := sub_eq_zero.mp (hA00pos.injective (by rw [hdiff, map_zero]))
  rw [hy0, sub_self, zero_add] at hprint
  have hAq_zero : ⟪blockEntry A 0 0 q, q⟫_ℝ = 0 := by rw [hprint, inner_zero_left]
  linarith [hA00pos.inner_pos hq_ne]

/-- Componentwise predictor-corrector step of the `2 × 2` Douglas--Rachford alternating-triangular
scheme `(5.10)` (`σ = 1` in `IsFactorizedAltTriangStep`). -/
def IsDouglasRachford2x2Step (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ : ℝ)
    (yPrev yHalf yNext : PiLp 2 H) : Prop :=
  (1 + (τ / 2) • blockEntry A 0 0) (τ⁻¹ • (yHalf 0 - yPrev 0)) +
      blockEntry A 0 0 (yPrev 0) + blockEntry A 0 1 (yPrev 1) = 0 ∧
    (1 + (τ / 2) • blockEntry A 1 1) (τ⁻¹ • (yHalf 1 - yPrev 1)) +
      blockEntry A 1 0 (yHalf 0) + blockEntry A 1 1 (yPrev 1) = 0 ∧
    τ⁻¹ • (yNext 1 - yHalf 1) + (1 / 2 : ℝ) • blockEntry A 1 1 (yNext 1 - yPrev 1) = 0 ∧
    τ⁻¹ • (yNext 0 - yHalf 0) + (1 / 2 : ℝ) • blockEntry A 0 0 (yNext 0 - yPrev 0) +
      blockEntry A 0 1 (yNext 1 - yPrev 1) = 0

/-- Equivalence between the componentwise `2 × 2` Douglas--Rachford system `(5.10)` and the
factorized alternating-triangular step `IsFactorizedAltTriangStep A τ 1`. -/
theorem scheme_5_10_iff
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} {τ : ℝ} (hτ : 0 < τ)
    (yPrev yNext : PiLp 2 H) :
    IsFactorizedAltTriangStep A τ 1 yPrev yNext ↔
      ∃ yHalf : PiLp 2 H, IsDouglasRachford2x2Step A τ yPrev yHalf yNext := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hhalf_eq : ∀ yHalf : PiLp 2 H,
      IsDouglasRachford2x2Step A τ yPrev yHalf yNext ↔
        τ⁻¹ • (yHalf - yPrev) + lowerHalfTriangOp A yHalf + upperHalfTriangOp A yPrev = 0 ∧
          τ⁻¹ • (yNext - yHalf) + upperHalfTriangOp A (yNext - yPrev) = 0 := by
    intro yHalf
    have h1 :
        τ⁻¹ • (yHalf - yPrev) + lowerHalfTriangOp A yHalf + upperHalfTriangOp A yPrev = 0 ↔
          (1 + (τ / 2) • blockEntry A 0 0) (τ⁻¹ • (yHalf 0 - yPrev 0)) +
              blockEntry A 0 0 (yPrev 0) + blockEntry A 0 1 (yPrev 1) = 0 ∧
            (1 + (τ / 2) • blockEntry A 1 1) (τ⁻¹ • (yHalf 1 - yPrev 1)) +
              blockEntry A 1 0 (yHalf 0) + blockEntry A 1 1 (yPrev 1) = 0 := by
      rw [fin2_ext_iff]
      have hc1 : τ / 2 * τ⁻¹ = 1 / 2 := by field_simp
      apply and_congr
      · have h0eq :
            (τ⁻¹ • (yHalf - yPrev) + lowerHalfTriangOp A yHalf + upperHalfTriangOp A yPrev) 0 =
              (1 + (τ / 2) • blockEntry A 0 0) (τ⁻¹ • (yHalf 0 - yPrev 0)) +
                blockEntry A 0 0 (yPrev 0) + blockEntry A 0 1 (yPrev 1) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, fin2_lowerHalf_zero,
            fin2_upperHalf_zero, add_apply, one_apply_eq_self, smul_apply]
          rw [map_smul, map_sub, smul_smul, hc1, smul_sub]
          module
        rw [PiLp.zero_apply, h0eq]
      · have h1eq :
            (τ⁻¹ • (yHalf - yPrev) + lowerHalfTriangOp A yHalf + upperHalfTriangOp A yPrev) 1 =
              (1 + (τ / 2) • blockEntry A 1 1) (τ⁻¹ • (yHalf 1 - yPrev 1)) +
                blockEntry A 1 0 (yHalf 0) + blockEntry A 1 1 (yPrev 1) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, fin2_lowerHalf_one,
            fin2_upperHalf_one, add_apply, one_apply_eq_self, smul_apply]
          rw [map_smul, map_sub, smul_smul, hc1, smul_sub]
          module
        rw [PiLp.zero_apply, h1eq]
    have h2 :
        τ⁻¹ • (yNext - yHalf) + upperHalfTriangOp A (yNext - yPrev) = 0 ↔
          τ⁻¹ • (yNext 1 - yHalf 1) + (1 / 2 : ℝ) • blockEntry A 1 1 (yNext 1 - yPrev 1) = 0 ∧
            τ⁻¹ • (yNext 0 - yHalf 0) + (1 / 2 : ℝ) • blockEntry A 0 0 (yNext 0 - yPrev 0) +
              blockEntry A 0 1 (yNext 1 - yPrev 1) = 0 := by
      rw [fin2_ext_iff, and_comm]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        fin2_upperHalf_zero, fin2_upperHalf_one, add_assoc]
    rw [IsDouglasRachford2x2Step, ← h2, ← and_assoc, ← h1]
  rw [isFactorizedAltTriangStep_def, isTwoLevelStep_iff, one_mul]
  constructor
  · intro hstep
    let yHalf : PiLp 2 H := yNext + τ • upperHalfTriangOp A (yNext - yPrev)
    refine ⟨yHalf, (hhalf_eq yHalf).mpr ⟨?_, ?_⟩⟩
    · have hcomb :
          (1 + τ • lowerHalfTriangOp A) (τ⁻¹ • (yHalf - yPrev)) + A yPrev =
            τ⁻¹ • ((1 + τ • lowerHalfTriangOp A)
              ((1 + τ • upperHalfTriangOp A) (yNext - yPrev))) + A yPrev := by
        have hyh : τ⁻¹ • (yHalf - yPrev) =
            (1 + τ • upperHalfTriangOp A) (τ⁻¹ • (yNext - yPrev)) := by
          dsimp only [yHalf]
          simp only [add_apply, one_apply_eq_self, smul_apply, map_smul]
          rw [show yNext + τ • upperHalfTriangOp A (yNext - yPrev) - yPrev =
              (yNext - yPrev) + τ • upperHalfTriangOp A (yNext - yPrev) by abel,
            smul_add, smul_smul, inv_mul_cancel₀ hτ0, one_smul]
        rw [hyh, map_smul, map_smul]
      have h0 : (1 + τ • lowerHalfTriangOp A) (τ⁻¹ • (yHalf - yPrev)) + A yPrev = 0 := by
        rw [hcomb]; exact hstep
      have hsum : lowerHalfTriangOp A yPrev + upperHalfTriangOp A yPrev = A yPrev := by
        rw [← add_apply, lowerHalfTriangOp_add_upperHalfTriangOp]
      rw [← h0, ← hsum]
      simp only [add_apply, one_apply_eq_self, smul_apply]
      rw [map_smul, map_sub, smul_smul, mul_inv_cancel₀ hτ0, one_smul]
      abel
    · dsimp only [yHalf]
      rw [show yNext - (yNext + τ • upperHalfTriangOp A (yNext - yPrev)) =
          - (τ • upperHalfTriangOp A (yNext - yPrev)) by abel,
        smul_neg, smul_smul, inv_mul_cancel₀ hτ0, one_smul, neg_add_cancel]
  · rintro ⟨yHalf, hDR⟩
    obtain ⟨hDR1, hDR2⟩ := (hhalf_eq yHalf).mp hDR
    have hyh : yHalf - yNext = τ • upperHalfTriangOp A (yNext - yPrev) := by
      have h0 := congrArg (τ • ·) hDR2
      rw [smul_add, smul_smul, mul_inv_cancel₀ hτ0, one_smul, smul_zero] at h0
      exact sub_eq_zero.mp (by
        have h0' : -(yNext - yHalf + τ • upperHalfTriangOp A (yNext - yPrev)) = 0 := by
          rw [h0, neg_zero]
        rw [← h0']; abel)
    have h1 : (1 + τ • lowerHalfTriangOp A) (yHalf - yPrev) + τ • A yPrev = 0 := by
      have h0 := congrArg (τ • ·) hDR1
      have hsum : lowerHalfTriangOp A yPrev + upperHalfTriangOp A yPrev = A yPrev := by
        rw [← add_apply, lowerHalfTriangOp_add_upperHalfTriangOp]
      rw [smul_add, smul_add, smul_smul, mul_inv_cancel₀ hτ0, one_smul, smul_zero] at h0
      rw [← hsum]
      simp only [add_apply, one_apply_eq_self, smul_apply, map_sub, smul_add]
      rw [← h0]; abel
    have h2 : (1 + τ • upperHalfTriangOp A) (yNext - yPrev) = yHalf - yPrev := by
      simp only [add_apply, one_apply_eq_self, smul_apply]
      rw [← hyh]; abel
    rw [comp_apply, h2]
    have h3 := congrArg (τ⁻¹ • ·) h1
    rwa [smul_add, smul_smul, inv_mul_cancel₀ hτ0, one_smul, smul_zero] at h3

/-- Componentwise predictor-corrector step of the `2 × 2` Peaceman--Rachford alternating-triangular
scheme `(5.11)` (`σ = 1 / 2` in `IsFactorizedAltTriangStep`). -/
def IsPeacemanRachford2x2Step (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ : ℝ)
    (yPrev yHalf yNext : PiLp 2 H) : Prop :=
  (1 + (τ / 4) • blockEntry A 0 0) (yHalf 0) -
      (1 - (τ / 4) • blockEntry A 0 0) (yPrev 0) +
      (τ / 2) • blockEntry A 0 1 (yPrev 1) = 0 ∧
    (1 + (τ / 4) • blockEntry A 1 1) (yHalf 1) -
      (1 - (τ / 4) • blockEntry A 1 1) (yPrev 1) +
      (τ / 2) • blockEntry A 1 0 (yHalf 0) = 0 ∧
    (1 + (τ / 4) • blockEntry A 1 1) (yNext 1) -
      (1 - (τ / 4) • blockEntry A 1 1) (yHalf 1) +
      (τ / 2) • blockEntry A 1 0 (yHalf 0) = 0 ∧
    (1 + (τ / 4) • blockEntry A 0 0) (yNext 0) -
      (1 - (τ / 4) • blockEntry A 0 0) (yHalf 0) +
      (τ / 2) • blockEntry A 0 1 (yNext 1) = 0

/-- Componentwise predictor-corrector step of the `2 × 2` inhomogeneous Peaceman--Rachford
realization `(5.12)` of the three-level regularized alternating-triangular scheme `(3.19)` at
`σ = 1 / 2`. -/
def IsInhomPeacemanRachford2x2Step (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ : ℝ)
    (yPrev2 yPrev1 yHalf yNext : PiLp 2 H) : Prop :=
  let φ₁ : H 0 := (τ / 8) • (blockEntry A 0 0 (yPrev1 0 - yPrev2 0) +
    (2 : ℝ) • blockEntry A 0 1 (yPrev1 1 - yPrev2 1))
  let φ₂ : H 1 := (τ / 8) • blockEntry A 1 1 (yPrev1 1 - yPrev2 1)
  (1 + (τ / 4) • blockEntry A 0 0) (yHalf 0) -
      (1 - (τ / 4) • blockEntry A 0 0) (yPrev1 0) +
      (τ / 2) • blockEntry A 0 1 (yPrev1 1) = -φ₁ ∧
    (1 + (τ / 4) • blockEntry A 1 1) (yHalf 1) -
      (1 - (τ / 4) • blockEntry A 1 1) (yPrev1 1) +
      (τ / 2) • blockEntry A 1 0 (yHalf 0) = -φ₂ ∧
    (1 + (τ / 4) • blockEntry A 1 1) (yNext 1) -
      (1 - (τ / 4) • blockEntry A 1 1) (yHalf 1) +
      (τ / 2) • blockEntry A 1 0 (yHalf 0) = φ₂ ∧
    (1 + (τ / 4) • blockEntry A 0 0) (yNext 0) -
      (1 - (τ / 4) • blockEntry A 0 0) (yHalf 0) +
      (τ / 2) • blockEntry A 0 1 (yNext 1) = φ₁

private lemma peacemanRachford_inhom_vector_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ : ℝ)
    (yPrev yHalf yNext f₁ f₂ : PiLp 2 H) :
    ((1 + (τ / 2) • lowerHalfTriangOp A) yHalf -
        (1 - (τ / 2) • upperHalfTriangOp A) yPrev = f₁ ∧
      (1 + (τ / 2) • upperHalfTriangOp A) yNext -
        (1 - (τ / 2) • lowerHalfTriangOp A) yHalf = f₂) ↔
      ((1 + (τ / 4) • blockEntry A 0 0) (yHalf 0) -
          (1 - (τ / 4) • blockEntry A 0 0) (yPrev 0) +
          (τ / 2) • blockEntry A 0 1 (yPrev 1) = f₁ 0 ∧
        (1 + (τ / 4) • blockEntry A 1 1) (yHalf 1) -
          (1 - (τ / 4) • blockEntry A 1 1) (yPrev 1) +
          (τ / 2) • blockEntry A 1 0 (yHalf 0) = f₁ 1 ∧
        (1 + (τ / 4) • blockEntry A 1 1) (yNext 1) -
          (1 - (τ / 4) • blockEntry A 1 1) (yHalf 1) +
          (τ / 2) • blockEntry A 1 0 (yHalf 0) = f₂ 1 ∧
        (1 + (τ / 4) • blockEntry A 0 0) (yNext 0) -
          (1 - (τ / 4) • blockEntry A 0 0) (yHalf 0) +
          (τ / 2) • blockEntry A 0 1 (yNext 1) = f₂ 0) := by
  have hc : τ / 2 * (1 / 2 : ℝ) = τ / 4 := by ring
  have hL :
      (1 + (τ / 2) • lowerHalfTriangOp A) yHalf -
          (1 - (τ / 2) • upperHalfTriangOp A) yPrev = f₁ ↔
        (1 + (τ / 4) • blockEntry A 0 0) (yHalf 0) -
            (1 - (τ / 4) • blockEntry A 0 0) (yPrev 0) +
            (τ / 2) • blockEntry A 0 1 (yPrev 1) = f₁ 0 ∧
          (1 + (τ / 4) • blockEntry A 1 1) (yHalf 1) -
            (1 - (τ / 4) • blockEntry A 1 1) (yPrev 1) +
            (τ / 2) • blockEntry A 1 0 (yHalf 0) = f₁ 1 := by
    rw [fin2_ext_iff]
    apply and_congr
    · simp only [PiLp.sub_apply, add_apply, sub_apply, one_apply_eq_self, smul_apply,
        PiLp.add_apply, PiLp.smul_apply, fin2_lowerHalf_zero, fin2_upperHalf_zero,
        smul_add, smul_smul, hc]
      constructor <;> intro h <;> [ (rw [← h]; abel); (rw [← h]; abel) ]
    · simp only [PiLp.sub_apply, add_apply, sub_apply, one_apply_eq_self, smul_apply,
        PiLp.add_apply, PiLp.smul_apply, fin2_lowerHalf_one, fin2_upperHalf_one,
        smul_add, smul_smul, hc]
      constructor <;> intro h <;> [ (rw [← h]; abel); (rw [← h]; abel) ]
  have hR :
      (1 + (τ / 2) • upperHalfTriangOp A) yNext -
          (1 - (τ / 2) • lowerHalfTriangOp A) yHalf = f₂ ↔
        (1 + (τ / 4) • blockEntry A 1 1) (yNext 1) -
            (1 - (τ / 4) • blockEntry A 1 1) (yHalf 1) +
            (τ / 2) • blockEntry A 1 0 (yHalf 0) = f₂ 1 ∧
          (1 + (τ / 4) • blockEntry A 0 0) (yNext 0) -
            (1 - (τ / 4) • blockEntry A 0 0) (yHalf 0) +
            (τ / 2) • blockEntry A 0 1 (yNext 1) = f₂ 0 := by
    rw [fin2_ext_iff, and_comm]
    apply and_congr
    · simp only [PiLp.sub_apply, add_apply, sub_apply, one_apply_eq_self, smul_apply,
        PiLp.add_apply, PiLp.smul_apply, fin2_upperHalf_one, fin2_lowerHalf_one,
        smul_add, smul_smul, hc]
      constructor <;> intro h <;> [ (rw [← h]; abel); (rw [← h]; abel) ]
    · simp only [PiLp.sub_apply, add_apply, sub_apply, one_apply_eq_self, smul_apply,
        PiLp.add_apply, PiLp.smul_apply, fin2_upperHalf_zero, fin2_lowerHalf_zero,
        smul_add, smul_smul, hc]
      constructor <;> intro h <;> [ (rw [← h]; abel); (rw [← h]; abel) ]
  rw [hL, hR, and_assoc]

private lemma peacemanRachford_eliminate [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) {τ : ℝ} (hτ : 0 < τ)
    (yPrev yNext f₁ f₂ : PiLp 2 H) :
    (∃ yHalf : PiLp 2 H,
      (1 + (τ / 2) • lowerHalfTriangOp A) yHalf -
          (1 - (τ / 2) • upperHalfTriangOp A) yPrev = f₁ ∧
        (1 + (τ / 2) • upperHalfTriangOp A) yNext -
          (1 - (τ / 2) • lowerHalfTriangOp A) yHalf = f₂) ↔
      ((1 + (τ / 2) • lowerHalfTriangOp A) ∘L (1 + (τ / 2) • upperHalfTriangOp A))
          (yNext - yPrev) + τ • A yPrev =
        (1 - (τ / 2) • lowerHalfTriangOp A) f₁ + (1 + (τ / 2) • lowerHalfTriangOp A) f₂ := by
  set Lplus : PiLp 2 H →L[ℝ] PiLp 2 H := 1 + (τ / 2) • lowerHalfTriangOp A
  set Lminus : PiLp 2 H →L[ℝ] PiLp 2 H := 1 - (τ / 2) • lowerHalfTriangOp A
  set Uplus : PiLp 2 H →L[ℝ] PiLp 2 H := 1 + (τ / 2) • upperHalfTriangOp A
  set Uminus : PiLp 2 H →L[ℝ] PiLp 2 H := 1 - (τ / 2) • upperHalfTriangOp A
  have hcomm : Lplus ∘L Lminus = Lminus ∘L Lplus := by
    ext x i
    simp only [Lplus, Lminus, comp_apply, add_apply, sub_apply, one_apply_eq_self, smul_apply,
      map_add, map_sub, map_smul, smul_sub, smul_add, smul_smul]
    abel_nf
  have hsum : ∀ x : PiLp 2 H,
      Lplus (Uplus (yNext - yPrev)) + τ • A yPrev =
        Lplus (Uplus yNext) - Lminus (Uminus yPrev) := fun _ ↦ by
    have hAU : lowerHalfTriangOp A yPrev + upperHalfTriangOp A yPrev = A yPrev := by
      rw [← add_apply, lowerHalfTriangOp_add_upperHalfTriangOp]
    simp only [Lplus, Lminus, Uplus, Uminus, add_apply, sub_apply, one_apply_eq_self, smul_apply,
      map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    rw [← hAU]
    module
  obtain ⟨uL, huL⟩ := isUnit_lowerHalf_step hA (half_pos hτ)
  have hLinj : Function.Injective Lplus := (isUnit_iff_bijective.mp ⟨uL, huL⟩).injective
  constructor
  · rintro ⟨yHalf, h1, h2⟩
    have hf1 : Lplus yHalf = f₁ + Uminus yPrev := sub_eq_iff_eq_add.mp h1
    have hf2 : Uplus yNext = f₂ + Lminus yHalf := sub_eq_iff_eq_add.mp h2
    rw [comp_apply, hsum yPrev, hf2, map_add]
    have hLM : Lplus (Lminus yHalf) = Lminus (Lplus yHalf) := DFunLike.congr_fun hcomm yHalf
    rw [hLM, hf1, map_add]; abel
  · intro heq
    let yHalf : PiLp 2 H := (↑uL⁻¹ : PiLp 2 H →L[ℝ] PiLp 2 H) (f₁ + Uminus yPrev)
    have hyHalf : Lplus yHalf = f₁ + Uminus yPrev := by
      dsimp only [yHalf, Lplus]; rw [← huL]
      simpa only [mul_def, comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun uL.mul_inv (f₁ + Uminus yPrev)
    refine ⟨yHalf, by rw [hyHalf]; abel, ?_⟩
    apply hLinj
    rw [map_sub]
    have hLM : Lplus (Lminus yHalf) = Lminus (f₁ + Uminus yPrev) := by
      rw [← hyHalf]; exact DFunLike.congr_fun hcomm yHalf
    rw [hLM, map_add]
    rw [comp_apply, hsum yPrev] at heq
    exact sub_eq_iff_eq_add.mpr (by rw [show Lplus (Uplus yNext) =
      (Lplus (Uplus yNext) - Lminus (Uminus yPrev)) + Lminus (Uminus yPrev) by abel, heq]; abel)

/-- Equivalence between the componentwise `2 × 2` Peaceman--Rachford system `(5.11)` and the
factorized alternating-triangular step `IsFactorizedAltTriangStep A τ (1 / 2)`. -/
theorem scheme_5_11_iff [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) {τ : ℝ} (hτ : 0 < τ)
    (yPrev yNext : PiLp 2 H) :
    IsFactorizedAltTriangStep A τ (1 / 2) yPrev yNext ↔
      ∃ yHalf : PiLp 2 H, IsPeacemanRachford2x2Step A τ yPrev yHalf yNext := by
  have h12 : (1 / 2 : ℝ) * τ = τ / 2 := by ring
  have hstep : IsFactorizedAltTriangStep A τ (1 / 2) yPrev yNext ↔
      ((1 + (τ / 2) • lowerHalfTriangOp A) ∘L (1 + (τ / 2) • upperHalfTriangOp A))
        (yNext - yPrev) + τ • A yPrev = 0 := by
    rw [isFactorizedAltTriangStep_def, isTwoLevelStep_iff, h12]
    constructor
    · intro h
      have h0 := congrArg (τ • ·) h
      rwa [smul_add, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, smul_zero] at h0
    · intro h
      have h0 := congrArg (τ⁻¹ • ·) h
      rwa [smul_add, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, smul_zero] at h0
  rw [hstep]
  have helim := peacemanRachford_eliminate hA hτ yPrev yNext 0 0
  simp only [map_zero, add_zero] at helim
  rw [← helim]
  refine exists_congr fun yHalf ↦ ?_
  simpa only [IsPeacemanRachford2x2Step, PiLp.zero_apply] using
    peacemanRachford_inhom_vector_iff A τ yPrev yHalf yNext 0 0

/-- Equivalence between the componentwise `2 × 2` inhomogeneous Peaceman--Rachford system `(5.12)`
and the three-level regularized alternating-triangular step
`IsThreeLevelAltTriangStep A τ (1 / 2)`. -/
theorem scheme_5_12_iff [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) {τ : ℝ} (hτ : 0 < τ)
    (yPrev2 yPrev1 yNext : PiLp 2 H) :
    IsThreeLevelAltTriangStep A τ (1 / 2) yPrev2 yPrev1 yNext ↔
      ∃ yHalf : PiLp 2 H, IsInhomPeacemanRachford2x2Step A τ yPrev2 yPrev1 yHalf yNext := by
  let f₂ : PiLp 2 H := (τ / 4) • upperHalfTriangOp A (yPrev1 - yPrev2)
  let f₁ : PiLp 2 H := -f₂
  have hf2_0 : f₂ 0 = (τ / 8) • (blockEntry A 0 0 (yPrev1 0 - yPrev2 0) +
      (2 : ℝ) • blockEntry A 0 1 (yPrev1 1 - yPrev2 1)) := by
    simp only [f₂, PiLp.smul_apply, fin2_upperHalf_zero, PiLp.sub_apply, smul_add, smul_smul]
    rw [show τ / 4 * (1 / 2 : ℝ) = τ / 8 by ring, show τ / 8 * 2 = τ / 4 by ring]
  have hf2_1 : f₂ 1 = (τ / 8) • blockEntry A 1 1 (yPrev1 1 - yPrev2 1) := by
    simp only [f₂, PiLp.smul_apply, fin2_upperHalf_one, PiLp.sub_apply, smul_smul]
    rw [show τ / 4 * (1 / 2 : ℝ) = τ / 8 by ring]
  have hrhs :
      (1 - (τ / 2) • lowerHalfTriangOp A) f₁ + (1 + (τ / 2) • lowerHalfTriangOp A) f₂ =
        (τ ^ 2 / 4) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A) (yPrev1 - yPrev2) := by
    simp only [f₁, f₂, map_neg, add_apply, sub_apply, one_apply_eq_self, smul_apply, comp_apply,
      map_smul, smul_sub, smul_add, smul_smul]
    module
  have hstep :
      IsThreeLevelAltTriangStep A τ (1 / 2) yPrev2 yPrev1 yNext ↔
        ((1 + (τ / 2) • lowerHalfTriangOp A) ∘L (1 + (τ / 2) • upperHalfTriangOp A))
            (yNext - yPrev1) + τ • A yPrev1 =
          (τ ^ 2 / 4) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A) (yPrev1 - yPrev2) := by
    have h12 : (1 / 2 : ℝ) * τ = τ / 2 := by ring
    have h14 : (1 / 2 : ℝ) ^ 2 * τ = τ / 4 := by ring
    have hfac := factorizedPreconditioner_eq A τ (1 / 2)
    rw [h12, show (1 / 2 : ℝ) ^ 2 * τ ^ 2 = τ ^ 2 / 4 by ring] at hfac
    have h3term :
        (τ / 4) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)
            (yNext - (2 : ℝ) • yPrev1 + yPrev2) =
          (τ / 4) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A) (yNext - yPrev1) -
            (τ / 4) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A) (yPrev1 - yPrev2) := by
      rw [show yNext - (2 : ℝ) • yPrev1 + yPrev2 = (yNext - yPrev1) - (yPrev1 - yPrev2) by module,
        map_sub, smul_sub]
    rw [isThreeLevelAltTriangStep_def, h12, h14, hfac, h3term]
    constructor
    · intro h
      have h0 := congrArg (τ • ·) h
      rw [smul_add, smul_add, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, smul_sub, smul_smul,
        smul_smul, show τ * (τ / 4) = τ ^ 2 / 4 by ring, smul_zero] at h0
      simp only [add_apply, smul_apply] at h0 ⊢
      exact sub_eq_zero.mp (by rw [← h0]; abel)
    · intro h
      simp only [add_apply, smul_apply] at h
      have h0 : (1 + (τ / 2) • A) (yNext - yPrev1) +
          ((τ ^ 2 / 4) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A) (yNext - yPrev1) -
            (τ ^ 2 / 4) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A) (yPrev1 - yPrev2)) +
          τ • A yPrev1 = 0 := by
        simp only [add_apply, smul_apply]
        rw [← sub_eq_zero.mpr h]; abel
      have h1 := congrArg (τ⁻¹ • ·) h0
      rw [smul_add, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hτ.ne',
        one_smul, show τ⁻¹ * (τ ^ 2 / 4) = τ / 4 by field_simp, smul_zero] at h1
      exact h1
  rw [hstep, ← hrhs, ← peacemanRachford_eliminate hA hτ yPrev1 yNext f₁ f₂]
  refine exists_congr fun yHalf ↦ ?_
  rw [peacemanRachford_inhom_vector_iff, IsInhomPeacemanRachford2x2Step]
  simp only [f₁, PiLp.neg_apply, hf2_0, hf2_1]

/-- Exact componentwise form of the three-level diagonal explicit-implicit scheme `(3.16)` at
`σ = 1 / 2` on `Fin 2` (repairing the print discrepancy in `(5.13)`). -/
theorem scheme_3_16_half_componentwise_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ : ℝ)
    (yPrev2 yPrev1 yNext : PiLp 2 H) :
    IsThreeLevelDiagExplicitImplicitStep A τ (1 / 2) yPrev2 yPrev1 yNext ↔
      (2 * τ)⁻¹ • (yNext 0 - yPrev2 0) +
          (1 / 2 : ℝ) • blockEntry A 0 0 (yNext 0 - (2 : ℝ) • yPrev1 0 + yPrev2 0) +
          blockEntry A 0 0 (yPrev1 0) + blockEntry A 0 1 (yPrev1 1) = 0 ∧
        (2 * τ)⁻¹ • (yNext 1 - yPrev2 1) +
          (1 / 2 : ℝ) • blockEntry A 1 1 (yNext 1 - (2 : ℝ) • yPrev1 1 + yPrev2 1) +
          blockEntry A 1 0 (yPrev1 0) + blockEntry A 1 1 (yPrev1 1) = 0 := by
  rw [isThreeLevelDiagExplicitImplicitStep_iff A τ (1 / 2), isThreeLevelStep_iff, fin2_ext_iff]
  simp only [one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.zero_apply, diagBlockOp_apply, fin2_apply_zero, fin2_apply_one, add_assoc]

/-- Counterexample on the discontinuous `P₁` cross-diffusion operator
`modelDiffusionZeroMeanOp 1 (by norm_num)` demonstrating that a trajectory step satisfying the
three-level diagonal scheme `(3.16)` at `σ = 1 / 2` violates the printed equation `(5.13)`
(`(2τ)⁻¹ (y^{n+1}_1 - y^n_1) + A_{11} (y^{n+1}_1 - 2 y^n_1 + y^{n-1}_1) + A_{11} y^n_1 +
A_{12} y^n_2 = 0`). -/
theorem scheme_5_13_erratum_counterexample :
    let hmesh := isConformingMesh_uniformTriMesh 1 (by norm_num)
    let A := modelDiffusionZeroMeanOp 1 (by norm_num)
    ∃ yPrev2 yPrev1 yNext : PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh 1),
      IsThreeLevelDiagExplicitImplicitStep A 1 (1 / 2) yPrev2 yPrev1 yNext ∧
        (2 * (1 : ℝ))⁻¹ • (yNext 0 - yPrev1 0) +
            blockEntry A 0 0 (yNext 0 - (2 : ℝ) • yPrev1 0 + yPrev2 0) +
            blockEntry A 0 0 (yPrev1 0) + blockEntry A 0 1 (yPrev1 1) ≠ 0 := by
  intro hmesh A
  let q : zeroMeanScalarSubmodule hmesh 1 :=
    ⟨unitSquareZeroMeanLinearPressure 1 (by norm_num) 1 le_rfl,
      unitSquareZeroMeanLinearPressure_mem_zeroMean 1 (by norm_num) 1 le_rfl⟩
  have hq_ne : q ≠ 0 := fun h ↦
    unitSquareZeroMeanLinearPressure_ne_zero 1 (by norm_num) 1 le_rfl (congrArg Subtype.val h)
  let yPrev2 : PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh 1) := PiLp.single 2 0 q
  let yPrev1 : PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh 1) := 0
  have hApos : IsPosDefOp A := modelDiffusionZeroMeanOp_isPosDefOp 1 (by norm_num)
  have hRA : FormLe ((1 / 4 : ℝ) • A) ((1 / 2 : ℝ) • diagBlockOp A) := by
    intro x
    simp only [smul_apply, inner_smul_left, RCLike.conj_to_real]
    have hgam : ⟪A x, x⟫_ℝ ≤ 2 * ⟪diagBlockOp A x, x⟫_ℝ := by
      simpa [smul_apply, inner_smul_left] using modelDiffusionZeroMeanOp_gamma_two 1 (by norm_num) x
    linarith
  have hunit : IsUnit ((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule hmesh 1) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦
        zeroMeanScalarSubmodule hmesh 1)) + (1 / 2 : ℝ) • diagBlockOp A) := by
    have hform : FormLe ((1 / 4 : ℝ) • A) ((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 2 ↦
        zeroMeanScalarSubmodule hmesh 1) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦
          zeroMeanScalarSubmodule hmesh 1)) + (1 / 2 : ℝ) • diagBlockOp A) := fun x ↦ by
      simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
        RCLike.conj_to_real]
      have hRx := hRA x
      simp only [smul_apply, inner_smul_left, RCLike.conj_to_real] at hRx
      linarith [real_inner_self_nonneg (x := x)]
    exact isUnit_of_formLe_smul hApos (by norm_num : (0 : ℝ) < 1 / 4) hform
  obtain ⟨uOp, huOp⟩ := hunit
  let rhs : PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh 1) :=
    (1 / 2 : ℝ) • yPrev2 - (1 / 2 : ℝ) • diagBlockOp A yPrev2
  let yNext : PiLp 2 (fun _ : Fin 2 ↦ zeroMeanScalarSubmodule hmesh 1) :=
    (↑uOp⁻¹ : _ →L[ℝ] _) rhs
  have hyNext_eq : ((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule hmesh 1) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦
        zeroMeanScalarSubmodule hmesh 1)) + (1 / 2 : ℝ) • diagBlockOp A) yNext = rhs := by
    dsimp only [yNext]; rw [← huOp]
    simpa only [mul_def, comp_apply, one_apply_eq_self] using DFunLike.congr_fun uOp.mul_inv rhs
  have hstep : IsThreeLevelDiagExplicitImplicitStep A 1 (1 / 2) yPrev2 yPrev1 yNext := by
    rw [isThreeLevelDiagExplicitImplicitStep_iff A 1 (1 / 2), isThreeLevelStep_iff]
    simp only [yPrev1, one_apply_eq_self, smul_zero, sub_zero, map_zero, add_zero]
    simp only [rhs, add_apply, smul_apply, one_apply_eq_self] at hyNext_eq
    have hcoeff : (2 * (1 : ℝ))⁻¹ = 1 / 2 := by norm_num
    rw [hcoeff, smul_sub, map_add, smul_apply, smul_apply]
    rw [← sub_eq_zero.mpr hyNext_eq]; abel
  refine ⟨yPrev2, yPrev1, yNext, hstep, ?_⟩
  have hexact := ((scheme_3_16_half_componentwise_iff A 1 yPrev2 yPrev1 yNext).mp hstep).1
  simp only [yPrev1, yPrev2, PiLp.zero_apply, PiLp.single_eq_same, smul_zero, sub_zero, map_zero,
    add_zero] at hexact ⊢
  intro hprint
  have hA00pos : IsPosDefOp (blockEntry A 0 0) := by
    have hA' : IsPosDefOp (blockMatrixOp (blockEntry A)) := by rwa [blockMatrixOp_blockEntry]
    exact IsPosDefOp.blockMatrixOp_diag hA' 0
  have h1 : yNext 0 - q + blockEntry A 0 0 (yNext 0 + q) = 0 := by
    have h2x := congrArg ((2 : ℝ) • ·) hexact
    rw [smul_add, smul_smul, smul_smul, smul_zero] at h2x
    simpa only [show (2 : ℝ) * (2 * (1 : ℝ))⁻¹ = 1 by norm_num,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using h2x
  have hprint' : (1 / 2 : ℝ) • yNext 0 + blockEntry A 0 0 (yNext 0 + q) = 0 := by
    simpa only [show (2 * (1 : ℝ))⁻¹ = (1 / 2 : ℝ) by norm_num] using hprint
  have hy0 : yNext 0 = (2 : ℝ) • q := by
    have h2 : (1 / 2 : ℝ) • yNext 0 - q = 0 := by
      have hsub : (yNext 0 - q + blockEntry A 0 0 (yNext 0 + q)) -
          ((1 / 2 : ℝ) • yNext 0 + blockEntry A 0 0 (yNext 0 + q)) = 0 := by
        rw [h1, hprint', sub_self]
      rw [← hsub]; module
    have h4 := congrArg ((2 : ℝ) • ·) (sub_eq_zero.mp h2)
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using h4
  rw [hy0] at hprint'
  have hq3 : (1 / 2 : ℝ) • (2 : ℝ) • q + blockEntry A 0 0 ((2 : ℝ) • q + q) =
      q + (3 : ℝ) • blockEntry A 0 0 q := by
    rw [show (2 : ℝ) • q + q = (3 : ℝ) • q by module, map_smul, smul_smul]
    norm_num
  rw [hq3] at hprint'
  have hin : ⟪q + (3 : ℝ) • blockEntry A 0 0 q, q⟫_ℝ = 0 := by rw [hprint', inner_zero_left]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hin
  have hqq : 0 < ⟪q, q⟫_ℝ := by
    simpa [real_inner_self_eq_norm_sq] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq_ne)
  have hAq : 0 < ⟪blockEntry A 0 0 q, q⟫_ℝ := hA00pos.inner_pos hq_ne
  linarith

end ExplicitImplicit2x2

/-! ### Row/Column `2 × 2` Schemes & Algebraic Equivalences `(5.14)`--`(5.25)` -/

section RowCol2x2

variable {H : Fin 2 → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Two-component row-splitting decomposition `A = rowSplitOp A 0 + rowSplitOp A 1` (`(5.14)`). -/
theorem scheme_5_14_row_sum (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    rowSplitOp A 0 + rowSplitOp A 1 = A := by
  simpa only [Fin.sum_univ_two] using sum_rowSplitOp_eq A

/-- Two-component column-splitting decomposition `A = colSplitOp A 0 + colSplitOp A 1`
(`(5.14)`). -/
theorem scheme_5_14_col_sum (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    colSplitOp A 0 + colSplitOp A 1 = A := by
  simpa only [Fin.sum_univ_two] using sum_colSplitOp_eq A

/-- Block entries of the `2 × 2` row-splitting summands `(5.15)`. -/
theorem scheme_5_15_row_blocks (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    ((rowSplitOp A 0 x) 0 = blockEntry A 0 0 (x 0) + blockEntry A 0 1 (x 1) ∧
      (rowSplitOp A 0 x) 1 = 0) ∧
    ((rowSplitOp A 1 x) 0 = 0 ∧
      (rowSplitOp A 1 x) 1 = blockEntry A 1 0 (x 0) + blockEntry A 1 1 (x 1)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [rowSplitOp_apply, PiLp.single_eq_same, fin2_apply_zero]
  · rw [rowSplitOp_apply, PiLp.single_eq_of_ne 2 (by decide)]
  · rw [rowSplitOp_apply, PiLp.single_eq_of_ne 2 (by decide)]
  · rw [rowSplitOp_apply, PiLp.single_eq_same, fin2_apply_one]

/-- Block entries of the `2 × 2` column-splitting summands `(5.16)`. -/
theorem scheme_5_16_col_blocks (A : PiLp 2 H →L[ℝ] PiLp 2 H) (x : PiLp 2 H) :
    ((colSplitOp A 0 x) 0 = blockEntry A 0 0 (x 0) ∧
      (colSplitOp A 0 x) 1 = blockEntry A 1 0 (x 0)) ∧
    ((colSplitOp A 1 x) 0 = blockEntry A 0 1 (x 1) ∧
      (colSplitOp A 1 x) 1 = blockEntry A 1 1 (x 1)) := by
  simp only [colSplitOp_apply, and_self]

/-- Componentwise step of the `2 × 2` row-splitting scheme `(5.18)`. -/
def IsRowSplit2x2Step (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev yNext : PiLp 2 H) : Prop :=
  (1 + (σ * τ) • blockEntry A 0 0) (τ⁻¹ • (yNext 0 - yPrev 0)) +
      blockEntry A 0 0 (yPrev 0) + blockEntry A 0 1 (yPrev 1) = 0 ∧
    (1 + (σ * τ) • blockEntry A 1 1) (τ⁻¹ • (yNext 1 - yPrev 1)) +
      blockEntry A 1 0 (yNext 0) + blockEntry A 1 1 (yPrev 1) = 0

/-- Exact equivalence between the `2 × 2` two-substep row-splitting scheme `(5.17)` with `(5.15)`
and the componentwise system `(5.18)` (eliminating `yHalf` via `yHalf 0 = yNext 0` and
`yHalf 1 = yPrev 1`). -/
theorem scheme_5_18_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    (yPrev yNext : PiLp 2 H) :
    (∃ yHalf : PiLp 2 H,
      IsWeightedTwoLevelStep 1 (rowSplitOp A 0) τ σ yPrev yHalf ∧
        IsWeightedTwoLevelStep 1 (rowSplitOp A 1) τ σ yHalf yNext) ↔
      IsRowSplit2x2Step A τ σ yPrev yNext := by
  have hsub0 : ∀ u v : PiLp 2 H,
      IsWeightedTwoLevelStep 1 (rowSplitOp A 0) τ σ u v ↔
        (1 + (σ * τ) • blockEntry A 0 0) (τ⁻¹ • (v 0 - u 0)) +
            blockEntry A 0 0 (u 0) + blockEntry A 0 1 (u 1) = 0 ∧ v 1 = u 1 := by
    intro u v
    rw [weightedTwoLevelStep_one_iff_decrement _ hτ, rowSplitDecrement_iff, Fin.sum_univ_two]
    have hcoord : (∀ β : Fin 2, β ≠ 0 → (u - v) β = 0) ↔ v 1 = u 1 := by
      constructor
      · intro h; exact (sub_eq_zero.mp (h 1 (by decide))).symm
      · intro h β hβ
        fin_cases β
        · exact absurd rfl hβ
        · change (u - v) 1 = 0
          rw [PiLp.sub_apply, h, sub_self]
    rw [hcoord]
    apply and_congr_left'
    simp only [PiLp.sub_apply, smul_add]
    constructor
    · intro h
      have h1 := congrArg (τ⁻¹ • ·) h
      rw [← map_smul, ← neg_sub (v 0) (u 0), smul_neg, map_neg, smul_add,
        smul_smul, inv_mul_cancel₀ hτ, one_smul, smul_smul, inv_mul_cancel₀ hτ, one_smul] at h1
      rw [add_assoc, ← h1, add_neg_cancel]
    · intro h
      have h1 := congrArg (τ • ·) h
      rw [smul_add, smul_add, ← map_smul, smul_smul, mul_inv_cancel₀ hτ, one_smul, smul_zero] at h1
      have h2 : (1 + (σ * τ) • blockEntry A 0 0) (v 0 - u 0) =
          -(τ • blockEntry A 0 0 (u 0) + τ • blockEntry A 0 1 (u 1)) :=
        eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at h1)
      rw [show u 0 - v 0 = -(v 0 - u 0) by abel, map_neg, h2, neg_neg]
  have hsub1 : ∀ u v : PiLp 2 H,
      IsWeightedTwoLevelStep 1 (rowSplitOp A 1) τ σ u v ↔
        (1 + (σ * τ) • blockEntry A 1 1) (τ⁻¹ • (v 1 - u 1)) +
            blockEntry A 1 0 (u 0) + blockEntry A 1 1 (u 1) = 0 ∧ v 0 = u 0 := by
    intro u v
    rw [weightedTwoLevelStep_one_iff_decrement _ hτ, rowSplitDecrement_iff, Fin.sum_univ_two]
    have hcoord : (∀ β : Fin 2, β ≠ 1 → (u - v) β = 0) ↔ v 0 = u 0 := by
      constructor
      · intro h; exact (sub_eq_zero.mp (h 0 (by decide))).symm
      · intro h β hβ
        fin_cases β
        · change (u - v) 0 = 0
          rw [PiLp.sub_apply, h, sub_self]
        · exact absurd rfl hβ
    rw [hcoord]
    apply and_congr_left'
    simp only [PiLp.sub_apply, smul_add]
    constructor
    · intro h
      have h1 := congrArg (τ⁻¹ • ·) h
      rw [← map_smul, ← neg_sub (v 1) (u 1), smul_neg, map_neg, smul_add,
        smul_smul, inv_mul_cancel₀ hτ, one_smul, smul_smul, inv_mul_cancel₀ hτ, one_smul] at h1
      rw [add_assoc, ← h1, add_neg_cancel]
    · intro h
      have h1 := congrArg (τ • ·) h
      rw [smul_add, smul_add, ← map_smul, smul_smul, mul_inv_cancel₀ hτ, one_smul, smul_zero] at h1
      have h2 : (1 + (σ * τ) • blockEntry A 1 1) (v 1 - u 1) =
          -(τ • blockEntry A 1 0 (u 0) + τ • blockEntry A 1 1 (u 1)) :=
        eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at h1)
      rw [show u 1 - v 1 = -(v 1 - u 1) by abel, map_neg, h2, neg_neg]
  constructor
  · rintro ⟨yHalf, h0, h1⟩
    obtain ⟨heq0, hyh1⟩ := (hsub0 yPrev yHalf).mp h0
    obtain ⟨heq1, hyh0⟩ := (hsub1 yHalf yNext).mp h1
    rw [IsRowSplit2x2Step, hyh0]
    exact ⟨heq0, by rwa [hyh1] at heq1⟩
  · rintro ⟨heq0, heq1⟩
    let yHalf : PiLp 2 H := WithLp.toLp 2 fun i : Fin 2 ↦ if h : i = 0 then h ▸ yNext 0 else
      (show i = 1 by fin_cases i; exacts [absurd rfl h, rfl]) ▸ yPrev 1
    have hyh0 : yHalf 0 = yNext 0 := rfl
    have hyh1 : yHalf 1 = yPrev 1 := rfl
    refine ⟨yHalf, (hsub0 yPrev yHalf).mpr ⟨by rwa [hyh0], hyh1⟩,
      (hsub1 yHalf yNext).mpr ⟨by rwa [hyh0, hyh1], hyh0.symm⟩⟩

/-- At `σ = 1`, the `2 × 2` row-splitting scheme `(5.18)` coincides with the lower-triangular
explicit-implicit scheme `(3.8)` (`IsTriangExplicitImplicitStep A τ`), matching `DC-sys.tex:1378`
and showing that `(5.9)` is `(3.8)` (with implicit `A_{11} y_1^{n+1}`). -/
theorem scheme_5_18_sigma_one_iff_3_8 (A : PiLp 2 H →L[ℝ] PiLp 2 H) {τ : ℝ} (hτ : τ ≠ 0)
    (yPrev yNext : PiLp 2 H) :
    IsRowSplit2x2Step A τ 1 yPrev yNext ↔ IsTriangExplicitImplicitStep A τ yPrev yNext := by
  rw [IsRowSplit2x2Step, scheme_3_8_fin2_iff, one_mul]
  have h0 :
      (1 + τ • blockEntry A 0 0) (τ⁻¹ • (yNext 0 - yPrev 0)) + blockEntry A 0 0 (yPrev 0) +
        blockEntry A 0 1 (yPrev 1) =
      τ⁻¹ • (yNext 0 - yPrev 0) + blockEntry A 0 0 (yNext 0) + blockEntry A 0 1 (yPrev 1) := by
    simp only [add_apply, one_apply_eq_self, smul_apply]
    rw [map_smul, map_sub, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    abel
  have h1 :
      (1 + τ • blockEntry A 1 1) (τ⁻¹ • (yNext 1 - yPrev 1)) + blockEntry A 1 0 (yNext 0) +
        blockEntry A 1 1 (yPrev 1) =
      τ⁻¹ • (yNext 1 - yPrev 1) + blockEntry A 1 0 (yNext 0) + blockEntry A 1 1 (yNext 1) := by
    simp only [add_apply, one_apply_eq_self, smul_apply]
    rw [map_smul, map_sub, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    abel
  rw [h0, h1]

/-- Componentwise step of the `2 × 2` column-splitting scheme `(5.19)`. -/
def IsColSplit2x2Step (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev yHalf yNext : PiLp 2 H) : Prop :=
  (1 + (σ * τ) • blockEntry A 0 0) (τ⁻¹ • (yHalf 0 - yPrev 0)) +
      blockEntry A 0 0 (yPrev 0) = 0 ∧
    yHalf 1 = yPrev 1 - (σ * τ) • blockEntry A 1 0 (yHalf 0 - yPrev 0) -
      τ • blockEntry A 1 0 (yPrev 0) ∧
    (1 + (σ * τ) • blockEntry A 1 1) (τ⁻¹ • (yNext 1 - yHalf 1)) +
      blockEntry A 1 1 (yHalf 1) = 0 ∧
    yNext 0 = yHalf 0 - (σ * τ) • blockEntry A 0 1 (yNext 1 - yHalf 1) -
      τ • blockEntry A 0 1 (yHalf 1)

/-- Exact equivalence between the `2 × 2` two-substep column-splitting scheme `(5.17)` with
`(5.16)` and the componentwise system `(5.19)`. -/
theorem scheme_5_19_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    (yPrev yHalf yNext : PiLp 2 H) :
    (IsWeightedTwoLevelStep 1 (colSplitOp A 0) τ σ yPrev yHalf ∧
      IsWeightedTwoLevelStep 1 (colSplitOp A 1) τ σ yHalf yNext) ↔
      IsColSplit2x2Step A τ σ yPrev yHalf yNext := by
  have h0 :
      IsWeightedTwoLevelStep 1 (colSplitOp A 0) τ σ yPrev yHalf ↔
        (1 + (σ * τ) • blockEntry A 0 0) (τ⁻¹ • (yHalf 0 - yPrev 0)) +
            blockEntry A 0 0 (yPrev 0) = 0 ∧
          yHalf 1 = yPrev 1 - (σ * τ) • blockEntry A 1 0 (yHalf 0 - yPrev 0) -
            τ • blockEntry A 1 0 (yPrev 0) := by
    rw [weightedTwoLevelStep_one_iff_decrement _ hτ, colSplitDecrement_iff]
    have hβ : (∀ β : Fin 2, β ≠ 0 → (yPrev - yHalf) β =
        τ • blockEntry A β 0 (yPrev 0 - σ • (yPrev - yHalf) 0)) ↔
        yHalf 1 = yPrev 1 - (σ * τ) • blockEntry A 1 0 (yHalf 0 - yPrev 0) -
          τ • blockEntry A 1 0 (yPrev 0) := by
      constructor
      · intro h
        have h1 := h 1 (by decide)
        simp only [PiLp.sub_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm τ σ] at h1 ⊢
        have h1' : -(yPrev 1 - yHalf 1 - (τ • blockEntry A 1 0 (yPrev 0) -
            ((σ * τ) • blockEntry A 1 0 (yPrev 0) - (σ * τ) • blockEntry A 1 0 (yHalf 0)))) =
            0 := by rw [sub_eq_zero.mpr h1, neg_zero]
        exact sub_eq_zero.mp (by rw [← h1']; abel)
      · intro h β hβ
        fin_cases β
        · exact absurd rfl hβ
        · change (yPrev - yHalf) 1 = τ • blockEntry A 1 0 (yPrev 0 - σ • (yPrev - yHalf) 0)
          simp only [PiLp.sub_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm τ σ] at h ⊢
          rw [h]; abel
    rw [hβ]
    apply and_congr_left'
    simp only [PiLp.sub_apply]
    constructor
    · intro hd
      have h1 := congrArg (τ⁻¹ • ·) hd
      rw [← map_smul, ← neg_sub (yHalf 0) (yPrev 0), smul_neg, map_neg,
        smul_smul, inv_mul_cancel₀ hτ, one_smul] at h1
      rw [← h1, add_neg_cancel]
    · intro hd
      have h1 := congrArg (τ • ·) hd
      rw [smul_add, ← map_smul, smul_smul, mul_inv_cancel₀ hτ, one_smul, smul_zero] at h1
      rw [show yPrev 0 - yHalf 0 = -(yHalf 0 - yPrev 0) by abel, map_neg,
        eq_neg_of_add_eq_zero_left h1, neg_neg]
  have h1 :
      IsWeightedTwoLevelStep 1 (colSplitOp A 1) τ σ yHalf yNext ↔
        (1 + (σ * τ) • blockEntry A 1 1) (τ⁻¹ • (yNext 1 - yHalf 1)) +
            blockEntry A 1 1 (yHalf 1) = 0 ∧
          yNext 0 = yHalf 0 - (σ * τ) • blockEntry A 0 1 (yNext 1 - yHalf 1) -
            τ • blockEntry A 0 1 (yHalf 1) := by
    rw [weightedTwoLevelStep_one_iff_decrement _ hτ, colSplitDecrement_iff]
    have hβ : (∀ β : Fin 2, β ≠ 1 → (yHalf - yNext) β =
        τ • blockEntry A β 1 (yHalf 1 - σ • (yHalf - yNext) 1)) ↔
        yNext 0 = yHalf 0 - (σ * τ) • blockEntry A 0 1 (yNext 1 - yHalf 1) -
          τ • blockEntry A 0 1 (yHalf 1) := by
      constructor
      · intro h
        have h0' := h 0 (by decide)
        simp only [PiLp.sub_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm τ σ] at h0' ⊢
        have h0'' : -(yHalf 0 - yNext 0 - (τ • blockEntry A 0 1 (yHalf 1) -
            ((σ * τ) • blockEntry A 0 1 (yHalf 1) - (σ * τ) • blockEntry A 0 1 (yNext 1)))) =
            0 := by rw [sub_eq_zero.mpr h0', neg_zero]
        exact sub_eq_zero.mp (by rw [← h0'']; abel)
      · intro h β hβ
        fin_cases β
        · change (yHalf - yNext) 0 = τ • blockEntry A 0 1 (yHalf 1 - σ • (yHalf - yNext) 1)
          simp only [PiLp.sub_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm τ σ] at h ⊢
          rw [h]; abel
        · exact absurd rfl hβ
    rw [hβ]
    apply and_congr_left'
    simp only [PiLp.sub_apply]
    constructor
    · intro hd
      have h1' := congrArg (τ⁻¹ • ·) hd
      rw [← map_smul, ← neg_sub (yNext 1) (yHalf 1), smul_neg, map_neg,
        smul_smul, inv_mul_cancel₀ hτ, one_smul] at h1'
      rw [← h1', add_neg_cancel]
    · intro hd
      have h1' := congrArg (τ • ·) hd
      rw [smul_add, ← map_smul, smul_smul, mul_inv_cancel₀ hτ, one_smul, smul_zero] at h1'
      rw [show yHalf 1 - yNext 1 = -(yNext 1 - yHalf 1) by abel, map_neg,
        eq_neg_of_add_eq_zero_left h1', neg_neg]
  rw [h0, h1, IsColSplit2x2Step, and_assoc]

/-- Exact algebraic equivalence between the `2 × 2` regularized row-splitting scheme
`(5.20)`--`(5.22)` and the diagonal explicit-implicit scheme `(5.8)`
(`IsDiagExplicitImplicitStep A τ σ`). -/
theorem scheme_5_20_row_iff_5_8 [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ)
    (yPrev yNext : PiLp 2 H) :
    IsRegularizedAdditiveStep (rowSplitOp A) τ σ yPrev yNext ↔
      IsDiagExplicitImplicitStep A τ σ yPrev yNext := by
  rw [rowRegularizedStep_parallel_iff hA hτ hσ yPrev yNext,
    diagExplicitImplicitStep_componentwise hτ.ne' σ yPrev yNext]
  constructor
  · rintro ⟨z, hz, rfl⟩ α
    have hcoord := rowRegularizedStep_parallel_coord A τ σ yPrev
      (yPrev - ∑ i : Fin 2, z i) z hz rfl α
    have hdec := ((rowSplitDecrement_iff A α τ σ yPrev (z α)).mp (hz α)).1
    rw [hcoord, map_sub, hdec]
  · intro hdiag
    let z : Fin 2 → PiLp 2 H := fun α ↦ PiLp.single 2 α (yPrev α - yNext α)
    refine ⟨z, fun α ↦ (rowSplitDecrement_iff A α τ σ yPrev (z α)).mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [z, PiLp.single_eq_same, map_sub]
      exact sub_eq_iff_eq_add.mpr (by rw [hdiag α]; abel)
    · intro β hβα
      simp [z, hβα]
    · ext α
      rw [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single α]
      · simp [z]
      · intro β _ hβα; simp [z, hβα.symm]
      · intro hα; exact absurd (Finset.mem_univ α) hα

/-- Componentwise increment system `(5.21)` + `(5.23)` for the `2 × 2` regularized column-splitting
scheme. -/
def IsColRegularized2x2Step (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev yNext : PiLp 2 H) : Prop :=
  ∃ (q₁ g₁ : H 0) (q₂ g₂ : H 1),
    (1 + (σ * τ) • blockEntry A 0 0) q₁ + τ • blockEntry A 0 0 (yPrev 0) = 0 ∧
      q₂ + τ • blockEntry A 1 0 (yPrev 0 + σ • q₁) = 0 ∧
      (1 + (σ * τ) • blockEntry A 1 1) g₂ + τ • blockEntry A 1 1 (yPrev 1) = 0 ∧
      g₁ + (σ * τ) • blockEntry A 0 1 g₂ + τ • blockEntry A 0 1 (yPrev 1) = 0 ∧
      yNext 0 = yPrev 0 + q₁ + g₁ ∧
      yNext 1 = yPrev 1 + q₂ + g₂

/-- Invertibility of `1 + c • colSplitOp A α` when `IsPosDefOp A` and `0 ≤ c`. -/
private lemma isUnit_one_add_smul_colSplit [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) {c : ℝ} (hc : 0 ≤ c) (α : Fin 2) :
    IsUnit (1 + c • colSplitOp A α) := by
  set S : PiLp 2 H →L[ℝ] PiLp 2 H := A.invSqrt
  have hsymmPos : 0 ≤ c • symmRowSplit A α := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp (symmRowSplit_nonneg A α)).smul_of_nonneg hc)
  have hinter : S ∘L (1 + c • colSplitOp A α) = (1 + c • symmRowSplit A α) ∘L S := by
    ext x i
    have hcomp : S (colSplitOp A α x) = symmRowSplit A α (S x) := by
      rw [colSplitOp_def, symmRowSplit_def, ← comp_apply, ← comp_apply,
        invSqrt_comp_colSplit hA (coordProjOp H α)]
    simp only [comp_apply, add_apply, one_apply_eq_self, smul_apply, map_add, map_smul, hcomp]
  obtain ⟨uS, huS⟩ := hA.invSqrt_isPosDefOp.isUnit
  obtain ⟨uM, huM⟩ := (isPosDefOp_one.add_nonneg hsymmPos).isUnit
  refine ⟨uS⁻¹ * uM * uS, ?_⟩; ext x i
  have h1 : S ((↑(uS⁻¹ * uM * uS) : PiLp 2 H →L[ℝ] PiLp 2 H) x) =
      (1 + c • symmRowSplit A α) (S x) := by
    dsimp only [S]; rw [← huS, ← comp_apply, ← mul_def, ← Units.val_mul]
    rw [show uS * (uS⁻¹ * uM * uS) = uM * uS by
      rw [← mul_assoc uS, ← mul_assoc uS, mul_inv_cancel, one_mul]]
    rw [Units.val_mul, mul_def, comp_apply, huM, huS]
  exact congrArg (fun v : PiLp 2 H ↦ v i)
    (hA.invSqrt_isPosDefOp.injective (h1.trans (DFunLike.congr_fun hinter x).symm))

/-- Exact equivalence between the `2 × 2` regularized column-splitting scheme `(5.20)` with `(5.16)`
and the componentwise system `(5.21)` + `(5.23)`. -/
theorem scheme_5_23_iff [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ)
    (yPrev yNext : PiLp 2 H) :
    IsRegularizedAdditiveStep (colSplitOp A) τ σ yPrev yNext ↔
      IsColRegularized2x2Step A τ σ yPrev yNext := by
  have hunit := isUnit_one_add_smul_colSplit hA (mul_nonneg hσ hτ.le)
  have huniq : ∀ α : Fin 2, ∀ v : PiLp 2 H,
      (1 + (σ * τ) • colSplitOp A α) v + τ • colSplitOp A α yPrev = 0 ↔
        v = - (τ • Ring.inverse (1 + (σ * τ) • colSplitOp A α) (colSplitOp A α yPrev)) := by
    intro α v; obtain ⟨u, hu⟩ := hunit α
    have hmul : (1 + (σ * τ) • colSplitOp A α)
        (- (τ • Ring.inverse (1 + (σ * τ) • colSplitOp A α) (colSplitOp A α yPrev))) +
        τ • colSplitOp A α yPrev = 0 := by
      rw [map_neg, map_smul, ← hu, Ring.inverse_unit u, ← comp_apply, ← mul_def, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_apply_eq_self, neg_add_cancel]
    exact ⟨fun hv ↦ (isUnit_iff_bijective.mp ⟨u, hu⟩).injective
        (eq_neg_of_add_eq_zero_left hv |>.trans (eq_neg_of_add_eq_zero_left hmul).symm),
      fun hv ↦ by rw [hv, hmul]⟩
  have hpar :
      IsRegularizedAdditiveStep (colSplitOp A) τ σ yPrev yNext ↔
        ∃ q g : PiLp 2 H,
          (1 + (σ * τ) • colSplitOp A 0) q + τ • colSplitOp A 0 yPrev = 0 ∧
            (1 + (σ * τ) • colSplitOp A 1) g + τ • colSplitOp A 1 yPrev = 0 ∧
            yNext = yPrev + q + g := by
    rw [isRegularizedAdditiveStep_iff, Fin.sum_univ_two]
    constructor
    · intro hstep
      refine ⟨- (τ • Ring.inverse (1 + (σ * τ) • colSplitOp A 0) (colSplitOp A 0 yPrev)),
        - (τ • Ring.inverse (1 + (σ * τ) • colSplitOp A 1) (colSplitOp A 1 yPrev)),
        (huniq 0 _).mpr rfl, (huniq 1 _).mpr rfl, ?_⟩
      have h1 := congrArg (τ • ·) hstep
      rw [smul_add, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, smul_add, smul_zero] at h1
      exact sub_eq_zero.mp (by rw [← h1]; abel)
    · rintro ⟨q, g, hq, hg, rfl⟩
      rw [(huniq 0 q).mp hq, (huniq 1 g).mp hg]
      have hdiff :
          yPrev + (- (τ • Ring.inverse (1 + (σ * τ) • colSplitOp A 0) (colSplitOp A 0 yPrev))) +
            (- (τ • Ring.inverse (1 + (σ * τ) • colSplitOp A 1) (colSplitOp A 1 yPrev))) -
            yPrev =
          - (τ • (Ring.inverse (1 + (σ * τ) • colSplitOp A 0) (colSplitOp A 0 yPrev) +
            Ring.inverse (1 + (σ * τ) • colSplitOp A 1) (colSplitOp A 1 yPrev))) := by
        rw [smul_add]; abel
      rw [hdiff, smul_neg, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, neg_add_cancel]
  rw [hpar, IsColRegularized2x2Step]
  constructor
  · rintro ⟨q, g, hq, hg, hy⟩
    have hq0 := congrArg (fun x : PiLp 2 H ↦ x 0) hq
    have hq1 := congrArg (fun x : PiLp 2 H ↦ x 1) hq
    have hg0 := congrArg (fun x : PiLp 2 H ↦ x 0) hg
    have hg1 := congrArg (fun x : PiLp 2 H ↦ x 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, add_apply, one_apply_eq_self,
      smul_apply, colSplitOp_apply] at hq0 hq1 hg0 hg1
    refine ⟨q 0, g 0, q 1, g 1, hq0, ?_, hg1, hg0,
      congrArg (fun x : PiLp 2 H ↦ x 0) hy, congrArg (fun x : PiLp 2 H ↦ x 1) hy⟩
    rw [map_add, map_smul, smul_add, smul_smul, mul_comm τ σ, ← add_assoc, add_right_comm]
    exact hq1
  · rintro ⟨q₁, g₁, q₂, g₂, hq0, hq1, hg1, hg0, hy0, hy1⟩
    let q : PiLp 2 H := PiLp.single 2 0 q₁ + PiLp.single 2 1 q₂
    let g : PiLp 2 H := PiLp.single 2 0 g₁ + PiLp.single 2 1 g₂
    have hq_0 : q 0 = q₁ := by simp [q]
    have hq_1 : q 1 = q₂ := by simp [q]
    have hg_0 : g 0 = g₁ := by simp [g]
    have hg_1 : g 1 = g₂ := by simp [g]
    refine ⟨q, g, ?_, ?_, ?_⟩
    · rw [fin2_ext_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, add_apply, one_apply_eq_self,
        smul_apply, colSplitOp_apply, hq_0, hq_1]
      refine ⟨hq0, ?_⟩
      rw [map_add, map_smul, smul_add, smul_smul, mul_comm τ σ, ← add_assoc, add_right_comm] at hq1
      exact hq1
    · rw [fin2_ext_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, add_apply, one_apply_eq_self,
        smul_apply, colSplitOp_apply, hg_0, hg_1]
      exact ⟨hg0, hg1⟩
    · rw [fin2_ext_iff]
      simp only [PiLp.add_apply, hq_0, hq_1, hg_0, hg_1]
      exact ⟨hy0, hy1⟩

/-- Four-stage step predicate `(5.25)` for the `2 × 2` Fryazinov--Strang symmetrized splitting
(`(5.24)` with `p = 2` and `σ = 1 / 2`). -/
def IsFryazinovStrang4StageStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A_stage : Fin 4 → (E →L[ℝ] E)) (τ : ℝ) (y₀ y₁ y₂ y₃ y₄ : E) : Prop :=
  IsWeightedTwoLevelStep 1 (A_stage 0) τ (1 / 2) y₀ y₁ ∧
    IsWeightedTwoLevelStep 1 (A_stage 1) τ (1 / 2) y₁ y₂ ∧
    IsWeightedTwoLevelStep 1 (A_stage 2) τ (1 / 2) y₂ y₃ ∧
    IsWeightedTwoLevelStep 1 (A_stage 3) τ (1 / 2) y₃ y₄

/-- Exact algebraic equivalence between the `4`-stage Fryazinov--Strang row-splitting step `(5.25)`
(`fryazinovStrangRowOp A` on `Fin (2 * 2)`) and the Peaceman--Rachford alternating-triangular step
`(5.11)` (`DC-sys.tex:1478`). -/
theorem scheme_5_25_row_iff_5_11 (A : PiLp 2 H →L[ℝ] PiLp 2 H) {τ : ℝ} (hτ : τ ≠ 0)
    (yPrev yNext : PiLp 2 H) :
    (∃ y₁ y₂ y₃ : PiLp 2 H,
      IsFryazinovStrang4StageStep (fryazinovStrangRowOp (p := 2) A) τ yPrev y₁ y₂ y₃ yNext) ↔
      ∃ yHalf : PiLp 2 H, IsPeacemanRachford2x2Step A τ yPrev yHalf yNext := by
  have hstage0 : fryazinovStrangRowOp (p := 2) A 0 = (1 / 2 : ℝ) • rowSplitOp A 0 :=
    fryazinovStrangRowOp_of_lt A (by decide : (0 : Fin 4).1 < 2)
  have hstage1 : fryazinovStrangRowOp (p := 2) A 1 = (1 / 2 : ℝ) • rowSplitOp A 1 :=
    fryazinovStrangRowOp_of_lt A (by decide : (1 : Fin 4).1 < 2)
  have hstage2 : fryazinovStrangRowOp (p := 2) A 2 = (1 / 2 : ℝ) • rowSplitOp A 1 :=
    fryazinovStrangRowOp_of_ge A (by decide : 2 ≤ (2 : Fin 4).1)
  have hstage3 : fryazinovStrangRowOp (p := 2) A 3 = (1 / 2 : ℝ) • rowSplitOp A 0 :=
    fryazinovStrangRowOp_of_ge A (by decide : 2 ≤ (3 : Fin 4).1)
  have hrow0 : ∀ u v : PiLp 2 H,
      IsWeightedTwoLevelStep 1 ((1 / 2 : ℝ) • rowSplitOp A 0) τ (1 / 2) u v ↔
        (1 + (τ / 4) • blockEntry A 0 0) (v 0) -
            (1 - (τ / 4) • blockEntry A 0 0) (u 0) +
            (τ / 2) • blockEntry A 0 1 (u 1) = 0 ∧ v 1 = u 1 := by
    intro u v
    rw [isWeightedTwoLevelStep_iff, one_apply_eq_self, fin2_ext_iff]
    simp only [smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      rowSplitOp_apply, PiLp.single_eq_same, PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0),
      smul_zero, add_zero, fin2_apply_zero, map_add, map_smul]
    have hcoord1 : τ⁻¹ • (v 1 - u 1) = 0 ↔ v 1 = u 1 := by
      rw [smul_eq_zero, or_iff_right (inv_ne_zero hτ), sub_eq_zero]
    rw [hcoord1]
    refine and_congr_left fun hv1 ↦ ?_
    rw [hv1]
    have hlhs :
        (1 + (τ / 4) • blockEntry A 0 0) (v 0) - (1 - (τ / 4) • blockEntry A 0 0) (u 0) +
            (τ / 2) • blockEntry A 0 1 (u 1) =
          τ • (τ⁻¹ • (v 0 - u 0) +
            ((1 / 2 : ℝ) • (1 / 2 : ℝ) • (blockEntry A 0 0 (v 0) + blockEntry A 0 1 (u 1)) +
              (1 - 1 / 2 : ℝ) • (1 / 2 : ℝ) •
                (blockEntry A 0 0 (u 0) + blockEntry A 0 1 (u 1)))) := by
      simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, smul_add, smul_sub,
        smul_smul, mul_inv_cancel₀ hτ, one_smul]
      module
    rw [hlhs, smul_eq_zero, or_iff_right hτ]
  have hrow1 : ∀ u v : PiLp 2 H,
      IsWeightedTwoLevelStep 1 ((1 / 2 : ℝ) • rowSplitOp A 1) τ (1 / 2) u v ↔
        (1 + (τ / 4) • blockEntry A 1 1) (v 1) -
            (1 - (τ / 4) • blockEntry A 1 1) (u 1) +
            (τ / 2) • blockEntry A 1 0 (u 0) = 0 ∧ v 0 = u 0 := by
    intro u v
    rw [isWeightedTwoLevelStep_iff, one_apply_eq_self, fin2_ext_iff, and_comm]
    simp only [smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      rowSplitOp_apply, PiLp.single_eq_same, PiLp.single_eq_of_ne 2 (by decide : (0 : Fin 2) ≠ 1),
      smul_zero, add_zero, fin2_apply_one, map_add, map_smul]
    have hcoord0 : τ⁻¹ • (v 0 - u 0) = 0 ↔ v 0 = u 0 := by
      rw [smul_eq_zero, or_iff_right (inv_ne_zero hτ), sub_eq_zero]
    rw [hcoord0]
    refine and_congr_left fun hv0 ↦ ?_
    rw [hv0]
    have hlhs :
        (1 + (τ / 4) • blockEntry A 1 1) (v 1) - (1 - (τ / 4) • blockEntry A 1 1) (u 1) +
            (τ / 2) • blockEntry A 1 0 (u 0) =
          τ • (τ⁻¹ • (v 1 - u 1) +
            ((1 / 2 : ℝ) • (1 / 2 : ℝ) • (blockEntry A 1 0 (u 0) + blockEntry A 1 1 (v 1)) +
              (1 - 1 / 2 : ℝ) • (1 / 2 : ℝ) •
                (blockEntry A 1 0 (u 0) + blockEntry A 1 1 (u 1)))) := by
      simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, smul_add, smul_sub,
        smul_smul, mul_inv_cancel₀ hτ, one_smul]
      module
    rw [hlhs, smul_eq_zero, or_iff_right hτ]
  simp only [IsFryazinovStrang4StageStep, hstage0, hstage1, hstage2, hstage3, hrow0, hrow1]
  constructor
  · rintro ⟨y₁, y₂, y₃, ⟨heq1, hy1_1⟩, ⟨heq2, hy2_0⟩, ⟨heq3, hy3_0⟩, ⟨heq4, hy4_1⟩⟩
    refine ⟨y₂, ?_, ?_, ?_, ?_⟩
    · rwa [hy2_0]
    · rwa [hy1_1, ← hy2_0] at heq2
    · rwa [hy4_1]
    · rwa [hy3_0, ← hy4_1] at heq4
  · rintro ⟨yHalf, hPR1, hPR2, hPR3, hPR4⟩
    let y₁ : PiLp 2 H := PiLp.single 2 0 (yHalf 0) + PiLp.single 2 1 (yPrev 1)
    let y₃ : PiLp 2 H := PiLp.single 2 0 (yHalf 0) + PiLp.single 2 1 (yNext 1)
    have hy1_0 : y₁ 0 = yHalf 0 := by simp [y₁]
    have hy1_1 : y₁ 1 = yPrev 1 := by simp [y₁]
    have hy3_0 : y₃ 0 = yHalf 0 := by simp [y₃]
    have hy3_1 : y₃ 1 = yNext 1 := by simp [y₃]
    refine ⟨y₁, yHalf, y₃, ⟨by rwa [hy1_0], hy1_1⟩, ⟨by rwa [hy1_0, hy1_1], hy1_0.symm⟩,
      ⟨by rwa [hy3_1], hy3_0⟩, ⟨by rwa [hy3_0, hy3_1], hy3_1.symm⟩⟩

end RowCol2x2

/-! ### Unconditional Stability on the Discontinuous `P₁` Cross-Diffusion Model Operator -/

section ModelStability

/-- Stability of the diagonal explicit-implicit scheme `(3.2)` / `(5.8)` on the discontinuous
`P₁` cross-diffusion operator `modelDiffusionZeroMeanOp m hm` for `σ ≥ 1` (`γ = 2`). -/
theorem modelDiffusion_diagExplicitImplicit_stability (m : ℕ) (hm : 0 < m)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsDiagExplicitImplicitScheme (modelDiffusionZeroMeanOp m hm) τ σ y) (n : ℕ) :
    (modelDiffusionZeroMeanOp m hm).deformedNorm (y n) ≤
      (modelDiffusionZeroMeanOp m hm).deformedNorm (y 0) :=
  theorem_1 hτ (modelDiffusionZeroMeanOp_isPosDefOp m hm) (by norm_num : (0 : ℝ) < 2)
    (modelDiffusionZeroMeanOp_gamma_two m hm) (by linarith) hy n

/-- Unconditional stability of the triangular explicit-implicit scheme `(3.8)` on
`modelDiffusionZeroMeanOp m hm` for every `τ > 0`. -/
theorem modelDiffusion_triangExplicitImplicit_stability (m : ℕ) (hm : 0 < m)
    {τ : ℝ} (hτ : 0 < τ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsTriangExplicitImplicitScheme (modelDiffusionZeroMeanOp m hm) τ y) (n : ℕ) :
    (modelDiffusionZeroMeanOp m hm).deformedNorm (y n) ≤
      (modelDiffusionZeroMeanOp m hm).deformedNorm (y 0) :=
  theorem_2 hτ (modelDiffusionZeroMeanOp_isPosDefOp m hm) hy n

/-- Unconditional stability of the factorized alternating-triangular scheme `(3.11)` (including
Douglas--Rachford `(5.10)` at `σ = 1` and Peaceman--Rachford `(5.11)` at `σ = 1 / 2`) on
`modelDiffusionZeroMeanOp m hm` for `σ ≥ 1 / 2`. -/
theorem modelDiffusion_factorizedAltTriang_stability (m : ℕ) (hm : 0 < m)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 2 ≤ σ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsFactorizedAltTriangScheme (modelDiffusionZeroMeanOp m hm) τ σ y) (n : ℕ) :
    (modelDiffusionZeroMeanOp m hm).deformedNorm (y n) ≤
      (modelDiffusionZeroMeanOp m hm).deformedNorm (y 0) :=
  theorem_3 hτ (modelDiffusionZeroMeanOp_isPosDefOp m hm) hσ hy n

/-- Unconditional three-level energy stability of the diagonal explicit-implicit scheme `(3.16)` on
`modelDiffusionZeroMeanOp m hm` for `σ > 1 / 2` (`4 * σ > γ = 2`). -/
theorem modelDiffusion_threeLevelDiag_stability (m : ℕ) (hm : 0 < m)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 2 < σ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsThreeLevelDiagExplicitImplicitScheme (modelDiffusionZeroMeanOp m hm) τ σ y) (n : ℕ) :
    threeLevelEnergy (σ • diagBlockOp (modelDiffusionZeroMeanOp m hm))
        (modelDiffusionZeroMeanOp m hm) (y n) (y (n + 1)) ≤
      threeLevelEnergy (σ • diagBlockOp (modelDiffusionZeroMeanOp m hm))
        (modelDiffusionZeroMeanOp m hm) (y 0) (y 1) :=
  theorem_4 hτ (modelDiffusionZeroMeanOp_isPosDefOp m hm) (by norm_num : (0 : ℝ) < 2)
    (modelDiffusionZeroMeanOp_gamma_two m hm) (by linarith) hy n

/-- Unconditional three-level energy stability of the regularized alternating-triangular scheme
`(3.19)` / `(5.12)` on `modelDiffusionZeroMeanOp m hm` for `σ ≥ 1 / 2`. -/
theorem modelDiffusion_threeLevelAltTriang_stability (m : ℕ) (hm : 0 < m)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 2 ≤ σ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsThreeLevelAltTriangScheme (modelDiffusionZeroMeanOp m hm) τ σ y) (n : ℕ) :
    let A := modelDiffusionZeroMeanOp m hm
    let R := (2 * τ)⁻¹ • (1 + (σ * τ) • A) +
      (σ ^ 2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)
    threeLevelEnergy R A (y n) (y (n + 1)) ≤ threeLevelEnergy R A (y 0) (y 1) :=
  (theorem_5_repaired hτ (modelDiffusionZeroMeanOp_isPosDefOp m hm) hσ).2.2.2 hy n

/-- Unconditional `H_A`-stability of the row-split componentwise scheme `(5.18)` on
`modelDiffusionZeroMeanOp m hm` for `σ ≥ 1 / 2`. -/
theorem modelDiffusion_rowComponentwise_stability (m : ℕ) (hm : 0 < m)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 2 ≤ σ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsRowComponentwiseSplittingScheme (modelDiffusionZeroMeanOp m hm) τ σ y) (n : ℕ) :
    (modelDiffusionZeroMeanOp m hm).deformedNorm (y (n * 2)) ≤
      (modelDiffusionZeroMeanOp m hm).deformedNorm (y 0) :=
  rowComponentwiseSplitting_stability (modelDiffusionZeroMeanOp_isPosDefOp m hm) hτ hσ hy n

/-- Unconditional `H_{A⁻¹}`-stability of the column-split componentwise scheme `(5.19)` on
`modelDiffusionZeroMeanOp m hm` for `σ ≥ 1 / 2`. -/
theorem modelDiffusion_colComponentwise_stability (m : ℕ) (hm : 0 < m)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 2 ≤ σ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsColComponentwiseSplittingScheme (modelDiffusionZeroMeanOp m hm) τ σ y) (n : ℕ) :
    (modelDiffusionZeroMeanOp_isPosDefOp m hm).inv.deformedNorm (y (n * 2)) ≤
      (modelDiffusionZeroMeanOp_isPosDefOp m hm).inv.deformedNorm (y 0) :=
  colComponentwiseSplitting_stability (modelDiffusionZeroMeanOp_isPosDefOp m hm) hτ hσ hy n

/-- Unconditional `H_A`-stability of the regularized row-splitting scheme `(5.20)` on
`modelDiffusionZeroMeanOp m hm` for `σ ≥ 1` (`p / 2 = 1`). -/
theorem modelDiffusion_rowRegularized_stability (m : ℕ) (hm : 0 < m)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsRegularizedAdditiveScheme (rowSplitOp (modelDiffusionZeroMeanOp m hm)) τ σ y) (n : ℕ) :
    (modelDiffusionZeroMeanOp m hm).deformedNorm (y n) ≤
      (modelDiffusionZeroMeanOp m hm).deformedNorm (y 0) :=
  rowRegularized_stability (by norm_num : 0 < 2) (modelDiffusionZeroMeanOp_isPosDefOp m hm)
    hτ (by norm_num; linarith) hy n

/-- Unconditional `H_{A⁻¹}`-stability of the regularized column-splitting scheme `(5.23)` on
`modelDiffusionZeroMeanOp m hm` for `σ ≥ 1` (`p / 2 = 1`). -/
theorem modelDiffusion_colRegularized_stability (m : ℕ) (hm : 0 < m)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsRegularizedAdditiveScheme (colSplitOp (modelDiffusionZeroMeanOp m hm)) τ σ y) (n : ℕ) :
    (modelDiffusionZeroMeanOp_isPosDefOp m hm).inv.deformedNorm (y n) ≤
      (modelDiffusionZeroMeanOp_isPosDefOp m hm).inv.deformedNorm (y 0) :=
  colRegularized_stability (by norm_num : 0 < 2) (modelDiffusionZeroMeanOp_isPosDefOp m hm)
    hτ (by norm_num; linarith) hy n

/-- Unconditional `H_A`-stability of the `4`-stage Fryazinov--Strang row-splitting scheme `(5.25)`
on `modelDiffusionZeroMeanOp m hm` at `σ = 1 / 2`. -/
theorem modelDiffusion_fryazinovStrangRow_stability (m : ℕ) (hm : 0 < m)
    {τ : ℝ} (hτ : 0 < τ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsComponentwiseSplittingScheme (fryazinovStrangRowOp (modelDiffusionZeroMeanOp m hm))
      τ (1 / 2) y) (n : ℕ) :
    (modelDiffusionZeroMeanOp m hm).deformedNorm (y (n * (2 * 2))) ≤
      (modelDiffusionZeroMeanOp m hm).deformedNorm (y 0) :=
  fryazinovStrangRow_stability (modelDiffusionZeroMeanOp_isPosDefOp m hm) hτ hy n

/-- Unconditional `H_{A⁻¹}`-stability of the `4`-stage Fryazinov--Strang column-splitting scheme
on `modelDiffusionZeroMeanOp m hm` at `σ = 1 / 2`. -/
theorem modelDiffusion_fryazinovStrangCol_stability (m : ℕ) (hm : 0 < m)
    {τ : ℝ} (hτ : 0 < τ)
    {y : ℕ → PiLp 2 (fun _ : Fin 2 ↦
      zeroMeanScalarSubmodule (isConformingMesh_uniformTriMesh m hm) 1)}
    (hy : IsComponentwiseSplittingScheme (fryazinovStrangColOp (modelDiffusionZeroMeanOp m hm))
      τ (1 / 2) y) (n : ℕ) :
    (modelDiffusionZeroMeanOp_isPosDefOp m hm).inv.deformedNorm (y (n * (2 * 2))) ≤
      (modelDiffusionZeroMeanOp_isPosDefOp m hm).inv.deformedNorm (y 0) :=
  fryazinovStrangCol_stability (modelDiffusionZeroMeanOp_isPosDefOp m hm) hτ hy n

end ModelStability

end Papers.arxiv_2408_13553
