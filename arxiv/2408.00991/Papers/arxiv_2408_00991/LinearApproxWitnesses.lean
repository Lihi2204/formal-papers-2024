module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.LinearApproximation

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Non-Vacuity Witnesses for Linear Function Approximations

Concrete non-vacuity witnesses on `Fin 2` and `Fin 3` instantiating coordinated least squares,
the `d < M_x` matrix-dimension erratum, coordinated `(x, u)`-indexed exact model recovery on
`posTrainingSeq`, nearly linear uniform error bounds, a singular-Gram counterexample for Section
3.2 without positive `minGramEigenvalue`, and discretization uniform error bounds from Sections
2.1 and 3 of Bayraktar and Kara (`arXiv:2408.00991`).

## Main declarations

- `least_squares_witness`
- `coord_exact_linear_model_recovery_witness`
- `uniform_error_nearly_linear_witness_fin_two`
- `counterexample_nearly_linear_singular_gram`
- `uniform_error_discretization_witness_fin_two`
-/

public section

namespace Papers.arxiv_2408_00991

open scoped BigOperators ENNReal Matrix
open Function MeasureTheory

@[instance_reducible]
private def pmfFin2MeasurableSpace : MeasurableSpace (PMF (Fin 2)) :=
  MeasurableSpace.comap (fun μ : PMF (Fin 2) ↦ fun j : Fin 2 ↦ (μ j).toReal) inferInstance

private lemma pmfFin2_one_eq (μ : PMF (Fin 2)) : (μ 1).toReal = 1 - (μ 0).toReal := by
  have hsum := μ.sum_toReal_eq_one; rw [Fin.sum_univ_two] at hsum; linarith

/-- Concrete non-vacuity witness for coordinated least squares and the `d < M_x` erratum
(`M_x = 3`, `d = 2`). -/
theorem least_squares_witness :
    (∀ A_bad : Matrix (Fin 2) (Fin 3) ℝ,
      ¬ LinearIndependent ℝ A_bad.col ∧ ¬ IsUnit (A_badᵀ * A_bad)) ∧
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (θTrue : Fin 2 → ℝ) (QTrue : Matrix (Fin 2) (Fin 2) ℝ),
      LinearIndependent ℝ A.col ∧ IsUnit (Aᵀ * A) ∧
      lsCoeff A (A *ᵥ θTrue) = θTrue ∧ lsKernelMatrix A (A * QTrue) = QTrue := by
  refine ⟨fun A_bad ↦ ⟨not_linearIndependent_cols_of_lt (by decide) A_bad,
    not_isUnit_transpose_mul_self_of_lt (by decide) A_bad⟩, ?_⟩
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i k ↦ if k = 0 then 1 else (i : ℝ)
  have hA : LinearIndependent ℝ A.col := by
    rw [Fintype.linearIndependent_iff]; intro v hv
    have h0 : v 0 = 0 := by simpa [A, Fin.sum_univ_two] using congr_fun hv 0
    have h1 : v 0 + v 1 = 0 := by simpa [A, Fin.sum_univ_two] using congr_fun hv 1
    exact Fin.forall_fin_two.mpr ⟨h0, by linarith⟩
  exact ⟨A, fun k ↦ if k = 0 then 2 else 3, 1, hA, isUnit_transpose_mul_self hA,
    lsCoeff_mulVec_eq hA _, lsKernelMatrix_mul_eq hA _⟩

/-- Concrete non-vacuity witness for coordinated `(x, u)`-indexed least squares and exact linear
model recovery over `posTrainingSeq` (`X = Fin 2`, `U = Fin 2`, `M = 4`, `M_x = 3`, `d = 2`). -/
theorem coord_exact_linear_model_recovery_witness :
    ∃ (TSeq : Fin 4 → PMF (Fin 2)) (Φ : Fin 2 → Fin 2 → PMF (Fin 2) → Fin 2 → ℝ)
      (c : Fin 2 → Fin 2 → PMF (Fin 2) → ℝ) (T : Fin 2 → Fin 2 → PMF (Fin 2) → PMF (Fin 2))
      (θTrue : Fin 2 → Fin 2 → Fin 2 → ℝ) (QTrue : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ x, Fintype.card (posTrainingIdx TSeq x) = 3) ∧
      ∀ (x u : Fin 2),
        coordLsCoeff Φ c (posTrainingSeq TSeq x) x u = θTrue x u ∧
        coordLsKernel Φ T (posTrainingSeq TSeq x) x u = QTrue x u ∧
        (∀ μ : PMF (Fin 2),
          ∑ k, Φ x u μ k * coordLsCoeff Φ c (posTrainingSeq TSeq x) x u k = c x u μ) ∧
        (∀ (μ : PMF (Fin 2)) (j : Fin 2),
          ∑ k, Φ x u μ k * coordLsKernel Φ T (posTrainingSeq TSeq x) x u k j =
            (T x u μ j).toReal) ∧
        (∀ μ : PMF (Fin 2),
          simplexProj
            (fun j ↦ ∑ k, Φ x u μ k * coordLsKernel Φ T (posTrainingSeq TSeq x) x u k j) =
            T x u μ) := by
  classical
  let TSeq : Fin 4 → PMF (Fin 2) := fun i ↦ match i with
    | 0 => PMF.pure 0
    | 1 => PMF.pure 1
    | 2 => uniformFin2
    | 3 => bernoulliPMF (1 / 4)
  let Φ : Fin 2 → Fin 2 → PMF (Fin 2) → Fin 2 → ℝ := fun _ _ μ k ↦ (μ k).toReal
  let θTrue : Fin 2 → Fin 2 → Fin 2 → ℝ := fun x u k ↦
    if k = 0 then (if u = 0 then 2 else 3) else (if x = 0 then 5 else 7)
  let q0 : Fin 2 → Fin 2 → ℝ := fun x u ↦
    if x = 0 then (if u = 0 then 1 / 5 else 2 / 5) else 3 / 5
  let q1 : Fin 2 → Fin 2 → ℝ := fun _ u ↦ if u = 0 then 4 / 5 else 1 / 4
  let QTrue : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun x u ↦ Matrix.of fun k j ↦
    if k = 0 then (if j = 0 then q0 x u else 1 - q0 x u)
    else (if j = 0 then q1 x u else 1 - q1 x u)
  let c : Fin 2 → Fin 2 → PMF (Fin 2) → ℝ := fun x u μ ↦ ∑ k, Φ x u μ k * θTrue x u k
  let T : Fin 2 → Fin 2 → PMF (Fin 2) → PMF (Fin 2) := fun x u μ ↦
    bernoulliPMF ((μ 0).toReal * q0 x u + (μ 1).toReal * q1 x u)
  have hTSeq0 : TSeq 0 = PMF.pure 0 := rfl
  have hTSeq1 : TSeq 1 = PMF.pure 1 := rfl
  have hTSeq2 : TSeq 2 = uniformFin2 := rfl
  have hTSeq3 : TSeq 3 = bernoulliPMF (1 / 4) := rfl
  have hcard : ∀ x : Fin 2, Fintype.card (posTrainingIdx TSeq x) = 3 := fun x ↦ by
    rw [card_posTrainingIdx_eq TSeq x]
    have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ 0 < (TSeq i x).toReal) =
        if x = 0 then ({0, 2, 3} : Finset (Fin 4)) else ({1, 2, 3} : Finset (Fin 4)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      fin_cases x <;> fin_cases i <;>
        simp [hTSeq0, hTSeq1, hTSeq2, hTSeq3] <;> norm_num
    rw [hfilt]; fin_cases x <;> decide
  have hA : ∀ x u, LinearIndependent ℝ (coordDesignMatrix Φ (posTrainingSeq TSeq x) x u).col := by
    intro x u
    rw [Fintype.linearIndependent_iff]; intro v hv
    have hmem : ∀ μ ∈ posTrainingSet TSeq x,
        v 0 * (μ 0).toReal + v 1 * (μ 1).toReal = 0 := fun μ hμ ↦ by
      rw [← range_posTrainingSeq TSeq x] at hμ
      obtain ⟨r, rfl⟩ := hμ
      have hr := congr_fun hv r
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        Matrix.col_apply, coordDesignMatrix_apply, smul_eq_mul, Φ] at hr
      linarith
    have h0_mem : PMF.pure (0 : Fin 2) ∈ posTrainingSet TSeq 0 :=
      (mem_posTrainingSet_iff TSeq 0 _).mpr ⟨⟨0, hTSeq0⟩, by simp⟩
    have h1_mem : PMF.pure (1 : Fin 2) ∈ posTrainingSet TSeq 1 :=
      (mem_posTrainingSet_iff TSeq 1 _).mpr ⟨⟨1, hTSeq1⟩, by simp⟩
    have hu_mem : ∀ z : Fin 2, uniformFin2 ∈ posTrainingSet TSeq z := fun z ↦
      (mem_posTrainingSet_iff TSeq z _).mpr ⟨⟨2, hTSeq2⟩, by simp⟩
    rcases (show x = 0 ∨ x = 1 by fin_cases x <;> simp) with rfl | rfl
    · have hv0 : v 0 = 0 := by simpa using hmem _ h0_mem
      have hvu := hmem _ (hu_mem 0)
      rw [toReal_uniformFin2_apply, toReal_uniformFin2_apply, hv0] at hvu
      intro k; rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
      · exact hv0
      · linarith
    · have hv1 : v 1 = 0 := by simpa using hmem _ h1_mem
      have hvu := hmem _ (hu_mem 1)
      rw [toReal_uniformFin2_apply, toReal_uniformFin2_apply, hv1] at hvu
      intro k; rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
      · linarith
      · exact hv1
  have hT_lin : ∀ x u μ j, (T x u μ j).toReal = ∑ k, Φ x u μ k * QTrue x u k j := by
    intro x u μ j
    have hq0 : 0 ≤ q0 x u ∧ q0 x u ≤ 1 := by
      fin_cases x <;> fin_cases u <;> simp [q0] <;> norm_num
    have hq1 : 0 ≤ q1 x u ∧ q1 x u ≤ 1 := by
      fin_cases u <;> simp [q1] <;> norm_num
    have hμ0 : 0 ≤ (μ 0).toReal := ENNReal.toReal_nonneg
    have hμ1 : 0 ≤ (μ 1).toReal := ENNReal.toReal_nonneg
    have hsum1 : (μ 0).toReal + (μ 1).toReal = 1 := by
      have := μ.sum_toReal_eq_one; rwa [Fin.sum_univ_two] at this
    have hcomb0 : 0 ≤ (μ 0).toReal * q0 x u + (μ 1).toReal * q1 x u := by positivity
    have hcomb1 : (μ 0).toReal * q0 x u + (μ 1).toReal * q1 x u ≤ 1 := by nlinarith
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · simp only [T, toReal_bernoulliPMF_zero hcomb0 hcomb1, Fin.sum_univ_two, Φ, QTrue,
        Matrix.of_apply, ↓reduceIte, one_ne_zero]
    · simp only [T, toReal_bernoulliPMF_one hcomb0 hcomb1, Fin.sum_univ_two, Φ, QTrue,
        Matrix.of_apply, ↓reduceIte, one_ne_zero]
      linarith
  exact ⟨TSeq, Φ, c, T, θTrue, QTrue, hcard,
    posTrainingSeq_exact_linear_model_recovery TSeq Φ hA (fun _ _ _ ↦ rfl) hT_lin⟩

section LocalPMFFin2

attribute [local instance] pmfFin2MeasurableSpace

private lemma measurable_pmfFin2_coord (j : Fin 2) :
    Measurable (fun μ : PMF (Fin 2) ↦ (μ j).toReal) :=
  @Measurable.comp (PMF (Fin 2)) (Fin 2 → ℝ) ℝ pmfFin2MeasurableSpace MeasurableSpace.pi
    Real.measurableSpace (fun f ↦ f j) (fun μ j ↦ (μ j).toReal) (measurable_pi_apply j)
    (@measurable_iff_comap_le _ _ pmfFin2MeasurableSpace _ _ |>.mpr le_rfl)

private lemma integral_two_dirac (μ₀ μ₁ : PMF (Fin 2)) (g : PMF (Fin 2) → ℝ) (hg : Measurable g) :
    ∫ μ, g μ ∂((1 / 2 : ℝ≥0∞) • Measure.dirac μ₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac μ₁) =
      (1 / 2 : ℝ) * g μ₀ + (1 / 2 : ℝ) * g μ₁ := by
  have hint : ∀ μ, Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac μ) := fun _ ↦
    (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure (by simp)
  rw [integral_add_measure (hint μ₀) (hint μ₁), integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hg.stronglyMeasurable, integral_dirac' _ _ hg.stronglyMeasurable]
  simp [smul_eq_mul]

private lemma witness_nearly_linear_aux :
    ∃ (P : Measure (PMF (Fin 2))) (_ : IsProbabilityMeasure P)
      (φ : PMF (Fin 2) → Fin 2 → ℝ) (c : PMF (Fin 2) → ℝ) (T : PMF (Fin 2) → PMF (Fin 2))
      (θStar : Fin 2 → ℝ) (QStar : Fin 2 → Fin 2 → ℝ),
      (c ≠ fun μ ↦ ∑ k, φ μ k * θStar k) ∧ (∀ s k, |φ s k| ≤ 1) ∧
      0 < minGramEigenvalue P (by decide : 0 < 2) φ ∧
      ∀ μ : PMF (Fin 2),
        |c μ - ∑ k, φ μ k * θStar k| ≤ (1 / 8 : ℝ) * (1 + 2 * Real.sqrt 2 / Real.sqrt (1 / 2)) ∧
        pmfTvDist (T μ) (simplexProj (fun j' ↦ ∑ k, φ μ k * QStar j' k)) ≤
          (1 / 8 : ℝ) * (1 + 2 * Real.sqrt 2 / Real.sqrt (1 / 2)) := by
  let μ₀ : PMF (Fin 2) := PMF.pure 0; let μ₁ : PMF (Fin 2) := PMF.pure 1
  let P : Measure (PMF (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac μ₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac μ₁
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let φ : PMF (Fin 2) → Fin 2 → ℝ := fun μ k ↦ (μ k).toReal
  let pNL : PMF (Fin 2) → ℝ := fun μ ↦ (μ 0).toReal + (1 / 4 : ℝ) * (μ 0).toReal * (μ 1).toReal
  have hpNL_bounds : ∀ μ : PMF (Fin 2),
      0 ≤ pNL μ ∧ pNL μ ≤ 1 ∧ |pNL μ - (μ 0).toReal| ≤ 1 / 16 := fun μ ↦ by
    have hx0 : 0 ≤ (μ 0).toReal := ENNReal.toReal_nonneg
    have hx1 : 0 ≤ (μ 1).toReal := ENNReal.toReal_nonneg
    have hsum := pmfFin2_one_eq μ
    have hprod_le : (μ 0).toReal * (μ 1).toReal ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((μ 0).toReal - (μ 1).toReal)]
    refine ⟨by dsimp [pNL]; positivity, by dsimp [pNL]; nlinarith, ?_⟩
    rw [show pNL μ - (μ 0).toReal = (1 / 4 : ℝ) * (μ 0).toReal * (μ 1).toReal by
      dsimp [pNL]; ring, abs_of_nonneg (by positivity)]; linarith
  let T : PMF (Fin 2) → PMF (Fin 2) := fun μ ↦ bernoulliPMF (pNL μ)
  let θStar : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 0
  let QStar : Fin 2 → Fin 2 → ℝ := fun j k ↦ if j = k then 1 else 0
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr measurable_pmfFin2_coord
  have hpNL_meas : Measurable pNL :=
    (measurable_pmfFin2_coord 0).add
      ((measurable_const.mul (measurable_pmfFin2_coord 0)).mul (measurable_pmfFin2_coord 1))
  have hT_meas : ∀ j : Fin 2, Measurable (fun μ ↦ (T μ j).toReal) := fun j ↦ by
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · have heq : (fun μ ↦ (T μ 0).toReal) = pNL := funext fun μ ↦
        toReal_bernoulliPMF_zero (hpNL_bounds μ).1 (hpNL_bounds μ).2.1
      exact heq.symm ▸ hpNL_meas
    · have heq : (fun μ ↦ (T μ 1).toReal) = fun μ ↦ 1 - pNL μ := funext fun μ ↦
        toReal_bernoulliPMF_one (hpNL_bounds μ).1 (hpNL_bounds μ).2.1
      exact heq.symm ▸ (measurable_const.sub hpNL_meas)
  have hφ_bdd : ∀ s k, |φ s k| ≤ 1 := fun μ k ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ k)).trans_eq
      μ.sum_toReal_eq_one
  have hlam : minGramEigenvalue P (by decide : 0 < 2) φ = 1 / 2 := by
    apply le_antisymm
    · rw [minGramEigenvalue_def]
      refine (Finset.inf'_le _ (Finset.mem_univ 0)).trans ?_
      let hb := (isHermitian_gramMatrix P φ).eigenvectorBasis
      have hnorm : ∑ k : Fin 2, (hb 0).ofLp k ^ 2 = 1 := by
        simpa [hb.orthonormal.1 0] using (EuclideanSpace.norm_sq_eq (hb 0)).symm
      have hquad : dotProduct (hb 0).ofLp ((gramMatrix P φ) *ᵥ (hb 0).ofLp) =
          (isHermitian_gramMatrix P φ).eigenvalues 0 := by
        rw [(isHermitian_gramMatrix P φ).mulVec_eigenvectorBasis 0, dotProduct_smul, smul_eq_mul,
          show dotProduct (hb 0).ofLp (hb 0).ofLp = 1 by simpa [dotProduct, sq] using hnorm,
          mul_one]
      have hm_sq : Measurable (fun μ ↦ (∑ k, φ μ k * (hb 0).ofLp k) ^ 2) :=
        (Finset.measurable_sum _ fun k _ ↦
          (measurable_pmfFin2_coord k).mul measurable_const).pow_const 2
      rw [← hquad, dotProduct_mulVec_gramMatrix (integrable_feature_mul hφ_meas hφ_bdd) _,
        show P = (1 / 2 : ℝ≥0∞) • Measure.dirac μ₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac μ₁ from rfl,
        integral_two_dirac μ₀ μ₁ _ hm_sq]
      rw [Fin.sum_univ_two] at hnorm
      simp [φ, μ₀, μ₁, Fin.sum_univ_two]; linarith
    · refine le_minGramEigenvalue_of_forall (by decide) fun v ↦ ?_
      have hm_sq : Measurable (fun μ ↦ (∑ k, φ μ k * v k) ^ 2) :=
        (Finset.measurable_sum _ fun k _ ↦
          (measurable_pmfFin2_coord k).mul measurable_const).pow_const 2
      rw [dotProduct_mulVec_gramMatrix (integrable_feature_mul hφ_meas hφ_bdd) v,
        show P = (1 / 2 : ℝ≥0∞) • Measure.dirac μ₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac μ₁ from rfl,
        integral_two_dirac μ₀ μ₁ _ hm_sq]
      simp [φ, μ₀, μ₁, Fin.sum_univ_two]; linarith
  have hc_min : IsL2Minimizer P φ pNL θStar := by
    rw [isL2Minimizer_def]; intro θ
    have hm0 : Measurable (fun μ ↦ (pNL μ - ∑ k, φ μ k * θStar k) ^ 2) :=
      (hpNL_meas.sub (Finset.measurable_sum _ fun k _ ↦
        (measurable_pmfFin2_coord k).mul measurable_const)).pow_const 2
    rw [show P = (1 / 2 : ℝ≥0∞) • Measure.dirac μ₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac μ₁ from rfl,
      integral_two_dirac μ₀ μ₁ _ hm0]
    have h0 : pNL μ₀ - ∑ k : Fin 2, φ μ₀ k * θStar k = 0 := by simp [pNL, φ, μ₀, θStar]
    have h1 : pNL μ₁ - ∑ k : Fin 2, φ μ₁ k * θStar k = 0 := by simp [pNL, φ, μ₁, θStar]
    rw [h0, h1]; simpa using integral_nonneg fun _ ↦ sq_nonneg _
  have hQ_min : ∀ j : Fin 2, IsL2Minimizer P φ (fun μ ↦ (T μ j).toReal) (QStar j) := by
    intro j; rw [isL2Minimizer_def]; intro θ
    have hmj : Measurable (fun μ ↦ ((T μ j).toReal - ∑ k, φ μ k * QStar j k) ^ 2) :=
      ((hT_meas j).sub (Finset.measurable_sum _ fun k _ ↦
        (measurable_pmfFin2_coord k).mul measurable_const)).pow_const 2
    rw [show P = (1 / 2 : ℝ≥0∞) • Measure.dirac μ₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac μ₁ from rfl,
      integral_two_dirac μ₀ μ₁ _ hmj]
    have hμ0 : (T μ₀ j).toReal - ∑ k : Fin 2, φ μ₀ k * QStar j k = 0 := by
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
        simp [T, toReal_bernoulliPMF_zero, toReal_bernoulliPMF_one, pNL, φ, μ₀, QStar]
    have hμ1 : (T μ₁ j).toReal - ∑ k : Fin 2, φ μ₁ k * QStar j k = 0 := by
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
        simp [T, toReal_bernoulliPMF_zero, toReal_bernoulliPMF_one, pNL, φ, μ₁, QStar]
    rw [hμ0, hμ1]; simpa using integral_nonneg fun _ ↦ sq_nonneg _
  have hmis : ∃ (θBar : Fin 2 → ℝ) (QBar : Fin 2 → Fin 2 → ℝ),
      (∀ s, |pNL s - ∑ k, φ s k * θBar k| ≤ (1 / 8 : ℝ)) ∧
      (∀ s j, |(T s j).toReal - ∑ k, φ s k * QBar j k| ≤ (1 / 16 : ℝ)) ∧
      ∑ _j : Fin 2, (1 / 16 : ℝ) ≤ (1 / 8 : ℝ) := by
    refine ⟨θStar, QStar, fun s ↦ ?_, fun s j ↦ ?_, by norm_num⟩
    · rw [show ∑ k : Fin 2, φ s k * θStar k = (s 0).toReal by simp [φ, θStar]]
      exact (hpNL_bounds s).2.2.trans (by norm_num)
    · rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · rw [show ∑ k : Fin 2, φ s k * QStar 0 k = (s 0).toReal by simp [φ, QStar],
          show ((T s) 0).toReal = pNL s from
            toReal_bernoulliPMF_zero (hpNL_bounds s).1 (hpNL_bounds s).2.1]
        exact (hpNL_bounds s).2.2
      · rw [show ∑ k : Fin 2, φ s k * QStar 1 k = (s 1).toReal by simp [φ, QStar],
          pmfFin2_one_eq s, show ((T s) 1).toReal = 1 - pNL s from
            toReal_bernoulliPMF_one (hpNL_bounds s).1 (hpNL_bounds s).2.1,
          show 1 - pNL s - (1 - (s 0).toReal) = -(pNL s - (s 0).toReal) by ring, abs_neg]
        exact (hpNL_bounds s).2.2
  have hc_ne : pNL ≠ fun μ ↦ ∑ k, φ μ k * θStar k := fun h ↦ by
    have hu := congr_fun h uniformFin2
    simp [pNL, φ, θStar, toReal_uniformFin2_apply] at hu
  have hlam_pos : 0 < minGramEigenvalue P (by decide : 0 < 2) φ := by linarith
  refine ⟨P, hP_prob, φ, pNL, T, θStar, QStar, hc_ne, hφ_bdd, hlam_pos, fun μ ↦ ?_⟩
  have hres := uniform_error_nearly_linear (by decide) hφ_meas hφ_bdd hlam_pos hpNL_meas hT_meas
    hc_min hQ_min (by norm_num) (fun _ ↦ by norm_num) hmis μ
  rwa [hlam] at hres

private lemma counterexample_nearly_linear_singular_gram_aux :
    ∃ (P : Measure (PMF (Fin 2))) (_ : IsProbabilityMeasure P)
      (φ : PMF (Fin 2) → Fin 2 → ℝ) (c : PMF (Fin 2) → ℝ) (T : PMF (Fin 2) → PMF (Fin 2))
      (QStar : Fin 2 → Fin 2 → ℝ),
      Measurable φ ∧ (∀ s k, |φ s k| ≤ 1) ∧ Measurable c ∧
      (∀ j : Fin 2, Measurable (fun μ ↦ (T μ j).toReal)) ∧
      (∃ (θBar : Fin 2 → ℝ) (QBar : Fin 2 → Fin 2 → ℝ),
        (∀ s, c s = ∑ k, φ s k * θBar k) ∧
        (∀ s j, (T s j).toReal = ∑ k, φ s k * QBar j k)) ∧
      (∃ (θBar : Fin 2 → ℝ) (QBar : Fin 2 → Fin 2 → ℝ),
        (∀ s, |c s - ∑ k, φ s k * θBar k| ≤ (1 / 8 : ℝ)) ∧
        (∀ s j, |(T s j).toReal - ∑ k, φ s k * QBar j k| ≤ (1 / 16 : ℝ)) ∧
        ∑ _j : Fin 2, (1 / 16 : ℝ) ≤ (1 / 8 : ℝ)) ∧
      minGramEigenvalue P (by decide : 0 < 2) φ = 0 ∧
      (1 / 8 : ℝ) *
          (1 + 2 * Real.sqrt 2 / Real.sqrt (minGramEigenvalue P (by decide : 0 < 2) φ)) =
        1 / 8 ∧
      (∀ M : ℝ, ∃ θStar : Fin 2 → ℝ, IsL2Minimizer P φ c θStar ∧
        M < |c (PMF.pure 0) - ∑ k, φ (PMF.pure 0) k * θStar k|) ∧
      (∀ j : Fin 2, IsL2Minimizer P φ (fun μ ↦ (T μ j).toReal) (QStar j)) ∧
      pmfTvDist (T (PMF.pure 0))
          (simplexProj (fun j' ↦ ∑ k, φ (PMF.pure 0) k * QStar j' k)) = 1 ∧
      (1 / 8 : ℝ) *
          (1 + 2 * Real.sqrt 2 / Real.sqrt (minGramEigenvalue P (by decide : 0 < 2) φ)) <
        pmfTvDist (T (PMF.pure 0))
          (simplexProj (fun j' ↦ ∑ k, φ (PMF.pure 0) k * QStar j' k)) := by
  let μ₀ : PMF (Fin 2) := PMF.pure 0
  let μ₁ : PMF (Fin 2) := PMF.pure 1
  let P : Measure (PMF (Fin 2)) := Measure.dirac μ₁
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  let φ : PMF (Fin 2) → Fin 2 → ℝ := fun μ k ↦ if k = 0 then (1 : ℝ) else (μ 0).toReal
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun k ↦ by
    fin_cases k
    · exact measurable_const
    · exact measurable_pmfFin2_coord 0
  have hφ_bdd : ∀ s k, |φ s k| ≤ 1 := fun μ k ↦ by
    by_cases hk : k = 0
    · simp [φ, hk]
    · rw [show φ μ k = (μ 0).toReal from ite_eq_right_iff.mpr (fun h ↦ (hk h).elim),
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ 0)).trans_eq
        μ.sum_toReal_eq_one
  have hφ_μ₁_0 : φ μ₁ 0 = 1 := by simp [φ]
  have hφ_μ₁_1 : φ μ₁ 1 = 0 := by simp [φ, μ₁]
  have hφ_μ₀_0 : φ μ₀ 0 = 1 := by simp [φ]
  have hφ_μ₀_1 : φ μ₀ 1 = 1 := by simp [φ, μ₀]
  have hlam_zero : minGramEigenvalue P (by decide : 0 < 2) φ = 0 := by
    refine le_antisymm ?_
      (minGramEigenvalue_nonneg (by decide) (integrable_feature_mul hφ_meas hφ_bdd))
    let v : Fin 2 → ℝ := ![0, 1]
    have hm_sq : Measurable (fun μ ↦ (∑ k : Fin 2, φ μ k * v k) ^ 2) :=
      (Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp hφ_meas).mul measurable_const).pow_const 2
    have hquad : dotProduct v ((gramMatrix P φ) *ᵥ v) = 0 := by
      rw [dotProduct_mulVec_gramMatrix (integrable_feature_mul hφ_meas hφ_bdd) v,
        show P = Measure.dirac μ₁ from rfl, integral_dirac' _ _ hm_sq.stronglyMeasurable]
      simp [v, Fin.sum_univ_two, hφ_μ₁_0, hφ_μ₁_1]
    have hmul := minGramEigenvalue_mul_sum_sq_le P (by decide : 0 < 2) φ v
    have hv_norm : ∑ k : Fin 2, v k ^ 2 = 1 := by simp [v, Fin.sum_univ_two]
    rw [hv_norm, hquad, mul_one] at hmul
    exact hmul
  let c : PMF (Fin 2) → ℝ := fun _ ↦ 0
  let T : PMF (Fin 2) → PMF (Fin 2) := fun _ ↦ μ₁
  have hc_meas : Measurable c := measurable_const
  have hT_meas : ∀ j : Fin 2, Measurable (fun μ ↦ (T μ j).toReal) :=
    fun _ ↦ by dsimp [T]; exact measurable_const
  let θBar : Fin 2 → ℝ := ![0, 0]
  let QBar : Fin 2 → Fin 2 → ℝ := fun j ↦ if j = 0 then ![0, 0] else ![1, 0]
  have hexact :
      (∃ (θBar : Fin 2 → ℝ) (QBar : Fin 2 → Fin 2 → ℝ),
        (∀ s, c s = ∑ k, φ s k * θBar k) ∧
        (∀ s j, (T s j).toReal = ∑ k, φ s k * QBar j k)) := by
    refine ⟨θBar, QBar, fun s ↦ ?_, fun s j ↦ ?_⟩
    · simp [c, θBar, Fin.sum_univ_two]
    · fin_cases j <;> simp [T, μ₁, QBar, φ, Fin.sum_univ_two]
  have hmis :
      (∃ (θBar : Fin 2 → ℝ) (QBar : Fin 2 → Fin 2 → ℝ),
        (∀ s, |c s - ∑ k, φ s k * θBar k| ≤ (1 / 8 : ℝ)) ∧
        (∀ s j, |(T s j).toReal - ∑ k, φ s k * QBar j k| ≤ (1 / 16 : ℝ)) ∧
        ∑ _j : Fin 2, (1 / 16 : ℝ) ≤ (1 / 8 : ℝ)) := by
    obtain ⟨θB, QB, hθB, hQB⟩ := hexact
    refine ⟨θB, QB, fun s ↦ ?_, fun s j ↦ ?_, by norm_num⟩
    · rw [hθB s, sub_self, abs_zero]; norm_num
    · rw [hQB s j, sub_self, abs_zero]; norm_num
  have hcost_unbounded : ∀ M : ℝ, ∃ θStar : Fin 2 → ℝ, IsL2Minimizer P φ c θStar ∧
      M < |c μ₀ - ∑ k, φ μ₀ k * θStar k| := by
    intro M
    let θStar : Fin 2 → ℝ := ![0, max M 0 + 1]
    refine ⟨θStar, ?_, ?_⟩
    · rw [isL2Minimizer_def]; intro θ
      have hm0 : Measurable (fun μ ↦ (c μ - ∑ k : Fin 2, φ μ k * θStar k) ^ 2) :=
        (hc_meas.sub (Finset.measurable_sum _ fun k _ ↦
          ((measurable_pi_apply k).comp hφ_meas).mul measurable_const)).pow_const 2
      rw [show P = Measure.dirac μ₁ from rfl, integral_dirac' _ _ hm0.stronglyMeasurable]
      have hμ₁ : (c μ₁ - ∑ k : Fin 2, φ μ₁ k * θStar k) ^ 2 = 0 := by
        simp [c, θStar, Fin.sum_univ_two, hφ_μ₁_0, hφ_μ₁_1]
      rw [hμ₁]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    · have hval : c μ₀ - ∑ k : Fin 2, φ μ₀ k * θStar k = -(max M 0 + 1) := by
        simp [c, θStar, Fin.sum_univ_two, hφ_μ₀_0, hφ_μ₀_1]
      rw [hval, abs_neg, abs_of_pos (by linarith [le_max_right M 0])]
      linarith [le_max_left M 0]
  let QStar : Fin 2 → Fin 2 → ℝ := fun j ↦ if j = 0 then ![0, 1] else ![1, -1]
  have hQ_min : ∀ j : Fin 2, IsL2Minimizer P φ (fun μ ↦ (T μ j).toReal) (QStar j) := by
    intro j; rw [isL2Minimizer_def]; intro θ
    have hmj : Measurable (fun μ ↦ ((T μ j).toReal - ∑ k : Fin 2, φ μ k * QStar j k) ^ 2) :=
      ((hT_meas j).sub (Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp hφ_meas).mul measurable_const)).pow_const 2
    rw [show P = Measure.dirac μ₁ from rfl, integral_dirac' _ _ hmj.stronglyMeasurable]
    have hμ₁ : ((T μ₁ j).toReal - ∑ k : Fin 2, φ μ₁ k * QStar j k) ^ 2 = 0 := by
      fin_cases j <;> simp [T, μ₁, QStar, Fin.sum_univ_two, hφ_μ₁_0, hφ_μ₁_1]
    rw [hμ₁]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hpred_eq : (fun j' : Fin 2 ↦ ∑ k : Fin 2, φ μ₀ k * QStar j' k) =
      fun j' : Fin 2 ↦ (μ₀ j').toReal := by
    ext j'; fin_cases j' <;> simp [μ₀, QStar, Fin.sum_univ_two, hφ_μ₀_0, hφ_μ₀_1]
  have hproj_eq : simplexProj (fun j' : Fin 2 ↦ ∑ k : Fin 2, φ μ₀ k * QStar j' k) = μ₀ := by
    rw [hpred_eq, simplexProj_toReal_eq_self]
  have htv_eq : pmfTvDist (T μ₀) (simplexProj (fun j' ↦ ∑ k, φ μ₀ k * QStar j' k)) = 1 := by
    rw [hproj_eq, pmfTvDist_fin_two]
    simp [T, μ₀, μ₁]
  have htotal_eq :
      (1 / 8 : ℝ) *
          (1 + 2 * Real.sqrt 2 / Real.sqrt (minGramEigenvalue P (by decide : 0 < 2) φ)) =
        1 / 8 := by
    rw [hlam_zero, Real.sqrt_zero, div_zero, add_zero, mul_one]
  refine ⟨P, hP_prob, φ, c, T, QStar, hφ_meas, hφ_bdd, hc_meas, hT_meas, hexact, hmis,
    hlam_zero, htotal_eq, hcost_unbounded, hQ_min, htv_eq, ?_⟩
  rw [htotal_eq, htv_eq]
  norm_num

private lemma witness_discretization_aux :
    ∃ (P : Measure (PMF (Fin 2))) (_ : IsProbabilityMeasure P)
      (B : Fin 2 → Set (PMF (Fin 2))) (c : PMF (Fin 2) → ℝ) (T : PMF (Fin 2) → PMF (Fin 2))
      (hT_meas : ∀ j, Measurable (fun μ ↦ (T μ j).toReal))
      (hB_pos : ∀ i, 0 < (P (B i)).toReal),
      (¬ ∀ i j : Fin 2, ∫ s, discBasis B s i * discBasis B s j ∂P = if i = j then 1 else 0) ∧
      (∀ i μ, μ ∈ B i → pmfTvDist (T μ) (discKernelPMF hT_meas (hB_pos i)) ≤ 1 / 2) ∧
      ∀ μ : PMF (Fin 2),
        |c μ - ∑ i, discBasis B μ i * discCostAvg P B c i| ≤ 1 / 2 ∧
        halfL1Dist (fun j ↦ (T μ j).toReal)
            (fun j ↦ ∑ i, discBasis B μ i * discKernelAvg P B T i j) ≤ 1 / 2 := by
  let μ₀ : PMF (Fin 2) := PMF.pure 1
  let μ₁ : PMF (Fin 2) := PMF.pure 0
  let P : Measure (PMF (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac μ₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac μ₁
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let B : Fin 2 → Set (PMF (Fin 2)) :=
    fun i ↦ if i = 0 then {μ | (μ 0).toReal ≤ 1 / 2} else {μ | 1 / 2 < (μ 0).toReal}
  have hB_disj : Pairwise (Disjoint on B) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro μ hμi hμj
    fin_cases i <;> fin_cases j <;> simp_all [B] <;> linarith
  have hB_union : ⋃ i, B i = Set.univ := by
    ext μ; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h : (μ 0).toReal ≤ 1 / 2
    · exact ⟨0, by simpa [B] using h⟩
    · exact ⟨1, by simpa [B] using lt_of_not_ge h⟩
  have hB_meas : ∀ i : Fin 2, MeasurableSet (B i) := fun i ↦ by
    fin_cases i
    · exact (measurable_pmfFin2_coord 0) measurableSet_Iic
    · exact (measurable_pmfFin2_coord 0) measurableSet_Ioi
  have hB_pos : ∀ i : Fin 2, 0 < (P (B i)).toReal := fun i ↦ by
    have hμ₀_mem : μ₀ ∈ B 0 := by simp [B, μ₀]
    have hμ₀_not : μ₀ ∉ B 1 := by simp [B, μ₀]
    have hμ₁_mem : μ₁ ∈ B 1 := by simp [B, μ₁]; norm_num
    have hμ₁_not : μ₁ ∉ B 0 := by simp [B, μ₁]; norm_num
    fin_cases i
    · simp [P, Measure.dirac_apply' _ (hB_meas 0), hμ₀_mem, hμ₁_not]
    · simp [P, Measure.dirac_apply' _ (hB_meas 1), hμ₀_not, hμ₁_mem]
  have hB_diam : ∀ i : Fin 2, ∀ μ ∈ B i, ∀ ν ∈ B i, pmfTvDist μ ν ≤ 1 / 2 :=
      fun i μ hμ ν hν ↦ by
    rw [pmfTvDist_fin_two]
    have h01 : ∀ ρ : PMF (Fin 2), 0 ≤ (ρ 0).toReal ∧ (ρ 0).toReal ≤ 1 := fun ρ ↦
      ⟨ENNReal.toReal_nonneg,
        (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ 0)).trans_eq
          ρ.sum_toReal_eq_one⟩
    fin_cases i
    · change (μ 0).toReal ≤ 1 / 2 at hμ; change (ν 0).toReal ≤ 1 / 2 at hν
      exact abs_sub_le_iff.mpr
        ⟨by linarith [(h01 μ).1, (h01 ν).1], by linarith [(h01 μ).1, (h01 ν).1]⟩
    · change 1 / 2 < (μ 0).toReal at hμ; change 1 / 2 < (ν 0).toReal at hν
      exact abs_sub_le_iff.mpr
        ⟨by linarith [(h01 μ).2, (h01 ν).2], by linarith [(h01 μ).2, (h01 ν).2]⟩
  let T : PMF (Fin 2) → PMF (Fin 2) := id
  have hT_meas : ∀ j, Measurable (fun μ ↦ (T μ j).toReal) := measurable_pmfFin2_coord
  refine ⟨P, hP_prob, B, fun μ ↦ (μ 0).toReal, T, hT_meas, hB_pos,
    not_orthonormal_discBasis_of_two_le (by decide) hB_disj hB_union hB_meas, ?_, ?_⟩
  · intro i μ hμ
    simpa using uniform_error_discretization_kernel_pmf (K_f := 1) (L := 1 / 2) (T := T)
      hB_disj hB_union hB_meas hB_pos pmfTvDist zero_le_one hT_meas
      (fun μ ν ↦ by rw [one_mul]; rfl) hB_diam i μ hμ
  · intro μ
    simpa using uniform_error_discretization (K_c := 1) (K_f := 1) (L := 1 / 2) (T := T)
      hB_disj hB_union hB_meas hB_pos pmfTvDist zero_le_one zero_le_one
      (measurable_pmfFin2_coord 0) hT_meas
      (fun μ ν ↦ by rw [one_mul, pmfTvDist_fin_two])
      (fun μ ν ↦ by rw [one_mul]; rfl) hB_diam μ

end LocalPMFFin2

/-- Concrete non-vacuity witness on `PMF (Fin 2)` instantiating the nearly linear uniform error
bound (`d = 2`, `lamMin = 1 / 2`, `ε = 1 / 8`). -/
theorem uniform_error_nearly_linear_witness_fin_two :
    ∃ (m : MeasurableSpace (PMF (Fin 2))) (P : @Measure (PMF (Fin 2)) m)
      (_ : @IsProbabilityMeasure (PMF (Fin 2)) m P)
      (φ : PMF (Fin 2) → Fin 2 → ℝ) (c : PMF (Fin 2) → ℝ) (T : PMF (Fin 2) → PMF (Fin 2))
      (θStar : Fin 2 → ℝ) (QStar : Fin 2 → Fin 2 → ℝ),
      (c ≠ fun μ ↦ ∑ k, φ μ k * θStar k) ∧ (∀ s k, |φ s k| ≤ 1) ∧
      0 < @minGramEigenvalue (PMF (Fin 2)) m P 2 (by decide) φ ∧
      ∀ μ : PMF (Fin 2),
        |c μ - ∑ k, φ μ k * θStar k| ≤ (1 / 8 : ℝ) * (1 + 2 * Real.sqrt 2 / Real.sqrt (1 / 2)) ∧
        pmfTvDist (T μ) (simplexProj (fun j' ↦ ∑ k, φ μ k * QStar j' k)) ≤
          (1 / 8 : ℝ) * (1 + 2 * Real.sqrt 2 / Real.sqrt (1 / 2)) :=
  ⟨pmfFin2MeasurableSpace, witness_nearly_linear_aux⟩

/-- Counterexample showing `0 < minGramEigenvalue P hd φ` is essential in the Section 3.2 nearly
linear proposition: on `PMF (Fin 2)` with `P = Measure.dirac (PMF.pure 1)` and
`φ μ = ![1, (μ 0).toReal]`, `c = 0` and `T = PMF.pure 1` are exact linear, yet
`minGramEigenvalue P (by decide : 0 < 2) φ = 0`, `L^2(P)` cost minimizers incur arbitrarily large
error at `PMF.pure 0`, and an `L^2(P)` kernel minimizer has `pmfTvDist` error `1 > 1 / 8`. -/
theorem counterexample_nearly_linear_singular_gram :
    ∃ (m : MeasurableSpace (PMF (Fin 2))) (P : @Measure (PMF (Fin 2)) m)
      (_ : @IsProbabilityMeasure (PMF (Fin 2)) m P)
      (φ : PMF (Fin 2) → Fin 2 → ℝ) (c : PMF (Fin 2) → ℝ) (T : PMF (Fin 2) → PMF (Fin 2))
      (QStar : Fin 2 → Fin 2 → ℝ),
      @Measurable (PMF (Fin 2)) (Fin 2 → ℝ) m _ φ ∧
      (∀ s k, |φ s k| ≤ 1) ∧
      @Measurable (PMF (Fin 2)) ℝ m _ c ∧
      (∀ j : Fin 2, @Measurable (PMF (Fin 2)) ℝ m _ (fun μ ↦ (T μ j).toReal)) ∧
      (∃ (θBar : Fin 2 → ℝ) (QBar : Fin 2 → Fin 2 → ℝ),
        (∀ s, c s = ∑ k, φ s k * θBar k) ∧
        (∀ s j, (T s j).toReal = ∑ k, φ s k * QBar j k)) ∧
      (∃ (θBar : Fin 2 → ℝ) (QBar : Fin 2 → Fin 2 → ℝ),
        (∀ s, |c s - ∑ k, φ s k * θBar k| ≤ (1 / 8 : ℝ)) ∧
        (∀ s j, |(T s j).toReal - ∑ k, φ s k * QBar j k| ≤ (1 / 16 : ℝ)) ∧
        ∑ _j : Fin 2, (1 / 16 : ℝ) ≤ (1 / 8 : ℝ)) ∧
      @minGramEigenvalue (PMF (Fin 2)) m P 2 (by decide) φ = 0 ∧
      (1 / 8 : ℝ) * (1 + 2 * Real.sqrt 2 /
          Real.sqrt (@minGramEigenvalue (PMF (Fin 2)) m P 2 (by decide) φ)) = 1 / 8 ∧
      (∀ M : ℝ, ∃ θStar : Fin 2 → ℝ, @IsL2Minimizer (PMF (Fin 2)) m P 2 φ c θStar ∧
        M < |c (PMF.pure 0) - ∑ k, φ (PMF.pure 0) k * θStar k|) ∧
      (∀ j : Fin 2, @IsL2Minimizer (PMF (Fin 2)) m P 2 φ (fun μ ↦ (T μ j).toReal) (QStar j)) ∧
      pmfTvDist (T (PMF.pure 0))
          (simplexProj (fun j' ↦ ∑ k, φ (PMF.pure 0) k * QStar j' k)) = 1 ∧
      (1 / 8 : ℝ) * (1 + 2 * Real.sqrt 2 /
          Real.sqrt (@minGramEigenvalue (PMF (Fin 2)) m P 2 (by decide) φ)) <
        pmfTvDist (T (PMF.pure 0))
          (simplexProj (fun j' ↦ ∑ k, φ (PMF.pure 0) k * QStar j' k)) :=
  ⟨pmfFin2MeasurableSpace, counterexample_nearly_linear_singular_gram_aux⟩

/-- Concrete non-vacuity witness on `PMF (Fin 2)` instantiating the discretization uniform error
bounds (`d = 2`, `L = 1 / 2`) alongside `not_orthonormal_discBasis_of_two_le`. -/
theorem uniform_error_discretization_witness_fin_two :
    ∃ (m : MeasurableSpace (PMF (Fin 2))) (P : @Measure (PMF (Fin 2)) m)
      (hP : @IsProbabilityMeasure (PMF (Fin 2)) m P)
      (B : Fin 2 → Set (PMF (Fin 2))) (c : PMF (Fin 2) → ℝ) (T : PMF (Fin 2) → PMF (Fin 2))
      (hT_meas : ∀ j, @Measurable (PMF (Fin 2)) ℝ m _ (fun μ ↦ (T μ j).toReal))
      (hB_pos : ∀ i, 0 < (P (B i)).toReal),
      (¬ ∀ i j : Fin 2,
        @integral (PMF (Fin 2)) ℝ _ _ m P (fun s ↦ discBasis B s i * discBasis B s j) =
          if i = j then (1 : ℝ) else 0) ∧
      (∀ i μ, μ ∈ B i →
        pmfTvDist (T μ) (@discKernelPMF (PMF (Fin 2)) (Fin 2) m inferInstance P
          (@IsFiniteMeasure.mk (PMF (Fin 2)) m P (hP.measure_univ.symm ▸ ENNReal.one_lt_top))
          2 B T hT_meas i (hB_pos i)) ≤ 1 / 2) ∧
      ∀ μ : PMF (Fin 2),
        |c μ - ∑ i, discBasis B μ i * @discCostAvg (PMF (Fin 2)) m P 2 B c i| ≤ 1 / 2 ∧
        halfL1Dist (fun j ↦ (T μ j).toReal)
            (fun j ↦ ∑ i, discBasis B μ i *
              @discKernelAvg (PMF (Fin 2)) (Fin 2) m P 2 B T i j) ≤ 1 / 2 :=
  ⟨pmfFin2MeasurableSpace, witness_discretization_aux⟩

end Papers.arxiv_2408_00991

end
