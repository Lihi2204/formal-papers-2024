module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangil Han, Kyoowon Kim, Sungkyu Jung,
   "Robust SVD Made Easy: A fast and reliable algorithm for large-scale data analysis",
   arXiv:2402.09754 (v1), https://arxiv.org/abs/2402.09754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09754.EllipticalSecondMoment
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Statistical Accuracy and Strong Consistency of Spherically Normalized SVD

This module formalizes the finite-sample statistical accuracy under row contamination and the
strong consistency of Spherically Normalized SVD (`SpSVD`) for mean-zero elliptical distributions,
from Han, Kim, and Jung, *"Robust SVD Made Easy: A fast and reliable algorithm for large-scale
data analysis"* (`arXiv:2402.09754v1`).

## Main declarations

* **Sample concentration and expectation bound**:
  `sampleDataMatrix`, `sampleNormalizedMatrix`, `sampleSecondMoment`,
  `sampleSecondMoment_tail_le` (exponential concentration via
  `Matrix.intrinsic_matrix_bernstein_norm` with intrinsic dimension `p`), and
  `sampleSecondMoment_expectation_le` (`E[‖Shat - S₀‖] ≤ 16 √(p/n)` via layer-cake Fubini
  integration).
* **Repaired finite-sample accuracy, strong consistency, and witnesses**:
  `contaminatedDataMatrix`, `finite_sample_accuracy_rightSingularVec_general`,
  `finite_sample_accuracy_rightSingularVec`, `finite_sample_accuracy_spsvd_rankOne_general`,
  `finite_sample_accuracy_spsvd_rankOne`, `consistency_rightSingularVec`,
  `consistency_spsvd_rankOne`, `not_consistency_without_sign_alignment`, and the continuous
  two-dimensional elliptical witness `ellipticalCircle_witness`.

## Source correspondence

* `AISTAT_main.tex`, Section 2 (`\label{thm:finsamp}`, Equation
  `\eqref{eq:acc}`) and Appendix A.1 (`\label{subapp:consistency}`, `\label{thm:consistency}`):
  `finite_sample_accuracy_rightSingularVec`, `finite_sample_accuracy_spsvd_rankOne`,
  `consistency_rightSingularVec`, `consistency_spsvd_rankOne`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2402_09754

noncomputable section

/-! ### 1. Sample Normalized Second-Moment Concentration and Expectation Bound -/

section SampleConcentration

private lemma norm_rankOne_normalizeVec_le_one' {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    ‖rankOneMatrix (normalizeVec x) (normalizeVec x)‖ ≤ 1 := by
  rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_le_iff zero_le_one]
  intro w
  have heq : (rankOneMatrix (normalizeVec x) (normalizeVec x)).toEuclideanLin w =
      ⟪normalizeVec x, w⟫_ℝ • normalizeVec x := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      rankOneMatrix_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, norm_smul, Real.norm_eq_abs, one_mul]
  have h1 := norm_normalizeVec_le_one x
  calc |⟪normalizeVec x, w⟫_ℝ| * ‖normalizeVec x‖
      ≤ (‖normalizeVec x‖ * ‖w‖) * ‖normalizeVec x‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ w) (norm_nonneg _)
    _ ≤ (1 * ‖w‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg w)) h1 (norm_nonneg _)
          (by positivity)
    _ = ‖w‖ := by ring

private lemma isSymm_rankOne_self' {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    (rankOneMatrix u u).IsSymm := by
  ext i j; simp [rankOneMatrix_apply, mul_comm]

private lemma integrable_rankOne_normalizeVec' {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : AEMeasurable X μ) :
    Integrable (fun ω ↦ rankOneMatrix (normalizeVec (X ω)) (normalizeVec (X ω))) μ := by
  have hnv : Measurable (normalizeVec : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
    (measurable_inv.comp continuous_norm.measurable).smul measurable_id
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      rankOneMatrix q.1 q.2) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [rankOneMatrix_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp continuous_snd)
  have hm : AEMeasurable (fun ω ↦ rankOneMatrix (normalizeVec (X ω)) (normalizeVec (X ω))) μ :=
    hcont.measurable.comp_aemeasurable
      ((hnv.comp_aemeasurable hX).prodMk (hnv.comp_aemeasurable hX))
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ norm_rankOne_normalizeVec_le_one' (X ω))

/-- Sample data matrix `Matrix (Fin n) (Fin p) ℝ` whose `i`-th row is `X i`. -/
def sampleDataMatrix {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i k ↦ (X i).ofLp k

/-- Definitional expansion of `sampleDataMatrix`. -/
theorem sampleDataMatrix_def {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleDataMatrix X = Matrix.of fun i k ↦ (X i).ofLp k :=
  (rfl)

/-- Entrywise evaluation of `sampleDataMatrix`. -/
@[simp, grind =] theorem sampleDataMatrix_apply {n p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) (k : Fin p) :
    sampleDataMatrix X i k = (X i).ofLp k :=
  (rfl)

/-- Row-normalized sample matrix `Matrix (Fin n) (Fin p) ℝ` whose `i`-th row is
`normalizeVec (X i)`. -/
def sampleNormalizedMatrix {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin n) (Fin p) ℝ :=
  rowNormalize (sampleDataMatrix X)

/-- Definitional expansion of `sampleNormalizedMatrix`. -/
theorem sampleNormalizedMatrix_def {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleNormalizedMatrix X = rowNormalize (sampleDataMatrix X) :=
  (rfl)

/-- Entrywise evaluation of `sampleNormalizedMatrix`. -/
@[simp, grind =] theorem sampleNormalizedMatrix_apply {n p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) (k : Fin p) :
    sampleNormalizedMatrix X i k = (normalizeVec (X i)).ofLp k :=
  (rfl)

/-- Sample normalized second-moment matrix `(1 / n) • (X_normᵀ * X_norm)`. -/
def sampleSecondMoment {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 / (n : ℝ)) • ((sampleNormalizedMatrix X)ᵀ * sampleNormalizedMatrix X)

/-- Definitional expansion of `sampleSecondMoment`. -/
theorem sampleSecondMoment_def {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleSecondMoment X =
      (1 / (n : ℝ)) • ((sampleNormalizedMatrix X)ᵀ * sampleNormalizedMatrix X) :=
  (rfl)

/-- `sampleSecondMoment X` equals the sample average
`(1 / n) • ∑ i, rankOneMatrix (normalizeVec (X i)) (normalizeVec (X i))`. -/
theorem sampleSecondMoment_eq_smul_sum_rankOne {n p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleSecondMoment X =
      (1 / (n : ℝ)) • ∑ i : Fin n, rankOneMatrix (normalizeVec (X i)) (normalizeVec (X i)) := by
  ext j k
  simp [sampleSecondMoment_def, Matrix.mul_apply, Matrix.sum_apply, rankOneMatrix_apply]

/-- Operator norm of `sampleSecondMoment X` is at most `1`. -/
theorem spectralNorm_sampleSecondMoment_le_one {n p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    Matrix.spectralNorm (sampleSecondMoment X) ≤ 1 := by
  rw [Matrix.spectralNorm_eq_l2OpNorm, sampleSecondMoment_eq_smul_sum_rankOne, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsum : ‖∑ i : Fin n, rankOneMatrix (normalizeVec (X i)) (normalizeVec (X i))‖ ≤ n := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ _i : Fin n, ‖rankOneMatrix (normalizeVec (X _i)) (normalizeVec (X _i))‖
          ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ norm_rankOne_normalizeVec_le_one' (X i)
        _ = n := by simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    calc (1 / (n : ℝ)) *
          ‖∑ i : Fin n, rankOneMatrix (normalizeVec (X i)) (normalizeVec (X i))‖
        ≤ (1 / (n : ℝ)) * n := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hn_pos.ne'

private lemma sq_le_norm_sq_smul_one_of_isSymm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) {b : ℝ} (hb : ‖M‖ ≤ b) :
    M ^ 2 ≤ (b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    have hM2 : (M ^ 2).IsSymm := by
      change (M ^ 2)ᵀ = M ^ 2
      rw [Matrix.transpose_pow, hM]
    exact (Matrix.isSymm_one.smul (b ^ 2)).sub hM2
  · let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    have h1 : star x ⬝ᵥ (((b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) - M ^ 2) *ᵥ x) =
        b ^ 2 * ‖w‖ ^ 2 - ‖M.toEuclideanLin w‖ ^ 2 := by
      have hsymm : M.toEuclideanLin.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.2 (Matrix.isHermitian_iff_isSymm.2 hM)
      have hMw : star x ⬝ᵥ ((M ^ 2) *ᵥ x) = ‖M.toEuclideanLin w‖ ^ 2 := by
        rw [sq, ← Matrix.mulVec_mulVec, ← real_inner_self_eq_norm_sq,
          ← hsymm (M.toEuclideanLin w) w]
        simp [w, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin]
      have h1w : star x ⬝ᵥ (((b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x) = b ^ 2 * ‖w‖ ^ 2 := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        have hnw : star x ⬝ᵥ x = ‖w‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
          rfl
        rw [hnw]
      rw [Matrix.sub_mulVec, dotProduct_sub, h1w, hMw]
    rw [h1]
    have hnorm_Mw : ‖M.toEuclideanLin w‖ ≤ b * ‖w‖ :=
      ((Matrix.spectralNorm_le_iff (by linarith [norm_nonneg M, hb])).1
        (Matrix.spectralNorm_eq_l2OpNorm M ▸ hb)) w
    have hsq_Mw : ‖M.toEuclideanLin w‖ ^ 2 ≤ b ^ 2 * ‖w‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hnorm_Mw 2
      rwa [mul_pow] at h
    linarith

private lemma integral_sq_le_smul_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {p : ℕ} (Y : Ω → Matrix (Fin p) (Fin p) ℝ)
    (hY_meas : AEMeasurable Y μ) (hY_symm : ∀ ω, (Y ω).IsSymm)
    {b : ℝ} (hY_bdd : ∀ ω, ‖Y ω‖ ≤ b) :
    ∫ ω, (Y ω) ^ 2 ∂μ ≤ (b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  obtain ⟨ω₀⟩ := Measure.nonempty_of_neZero μ
  have hb_nonneg : 0 ≤ b := (norm_nonneg (Y ω₀)).trans (hY_bdd ω₀)
  have hsq_int : Integrable (fun ω ↦ (Y ω) ^ 2) μ :=
    Integrable.of_bound (hY_meas.pow_const 2).aestronglyMeasurable (b ^ 2)
      (Eventually.of_forall fun ω ↦ (norm_pow_le' _ (by omega)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hY_bdd ω) 2))
  have hconst_int :
      (∫ _ω : Ω, (b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) ∂μ) =
        (b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    simp [integral_const, Measure.real_def]
  rw [Matrix.le_iff, ← hconst_int, ← integral_sub (integrable_const _) hsq_int]
  have hpsd_pt : ∀ ω, ((b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) - (Y ω) ^ 2).PosSemidef :=
    fun ω ↦ Matrix.le_iff.1 (sq_le_norm_sq_smul_one_of_isSymm (hY_symm ω) (hY_bdd ω))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    let T : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
          map_smul' := Matrix.transpose_smul }
    have hT :=
      T.integral_comp_comm
        ((integrable_const ((b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))).sub hsq_int)
    have hTM : ∀ M : Matrix (Fin p) (Fin p) ℝ, T M = Mᵀ := fun _ ↦ rfl
    simp only [hTM, Pi.sub_apply] at hT
    rw [Matrix.IsSymm, ← hT]
    exact congrArg (integral μ) (funext fun ω ↦
      Matrix.isHermitian_iff_isSymm.1 (hpsd_pt ω).isHermitian)
  · let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ star x ⬝ᵥ M *ᵥ x
        map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    have hL :=
      (L.integral_comp_comm
        ((integrable_const ((b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))).sub hsq_int)).symm
    dsimp only [Pi.sub_apply] at hL
    change RCLike.re (L (∫ ω, ((b ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) - (Y ω) ^ 2) ∂μ)) ≥ 0
    rw [hL, RCLike.re_to_real]
    exact integral_nonneg fun ω ↦ by simpa [L] using (hpsd_pt ω).re_dotProduct_nonneg x

private lemma measurable_sampleSecondMoment {n p : ℕ} :
    Measurable (sampleSecondMoment : (Fin n → EuclideanSpace ℝ (Fin p)) →
      Matrix (Fin p) (Fin p) ℝ) := by
  have hnv : Measurable (normalizeVec : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
    (measurable_inv.comp continuous_norm.measurable).smul measurable_id
  change Measurable (fun (X : Fin n → EuclideanSpace ℝ (Fin p)) (j k : Fin p) ↦
    sampleSecondMoment X j k)
  rw [measurable_pi_iff]; intro j
  rw [measurable_pi_iff]; intro k
  simp only [sampleSecondMoment_eq_smul_sum_rankOne, Matrix.smul_apply, Matrix.sum_apply,
    rankOneMatrix_apply, smul_eq_mul]
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
  exact ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp
    (hnv.comp (measurable_pi_apply i))).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) k).measurable.comp
      (hnv.comp (measurable_pi_apply i)))

private lemma measurable_opNorm_sub {p : ℕ} (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦
      ‖(M - S₀).toEuclideanLin.toContinuousLinearMap‖) := by
  have hcont : Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦
      ‖(M - S₀).toEuclideanLin.toContinuousLinearMap‖) := by
    have heq : (fun M : Matrix (Fin p) (Fin p) ℝ ↦
        ‖(M - S₀).toEuclideanLin.toContinuousLinearMap‖) =
        fun M : Matrix (Fin p) (Fin p) ℝ ↦ ‖M - S₀‖ :=
      funext fun M ↦ (Matrix.spectralNorm_eq_l2OpNorm (M - S₀)).symm
    rw [heq]
    exact (continuous_id.sub continuous_const).norm
  exact hcont.measurable

/-- **Exponential tail bound for the sample normalized second-moment matrix**:
for `n₁` i.i.d. observations `X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p)` with population
normalized second moment `S₀ = normalizedSecondMoment μ (X ⟨0, hn₁⟩)` and `u > 0`,
`μ.real {ω | u ≤ ‖(sampleSecondMoment (X · ω) - S₀).toEuclideanLin.toContinuousLinearMap‖} ≤
  4 * p * Real.exp (- (n₁ * u ^ 2) / (8 + 4 * u / 3))`. -/
theorem sampleSecondMoment_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n₁ p : ℕ} (hn₁ : 0 < n₁) (hp : 1 ≤ p)
    (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p))
    (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i : Fin n₁, Measurable (X i))
    (hX_id : ∀ i : Fin n₁, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ)
    {u : ℝ} (hu : 0 < u) :
    let S₀ := normalizedSecondMoment μ (X ⟨0, hn₁⟩)
    μ.real {ω | u ≤
        ‖(sampleSecondMoment (fun i ↦ X i ω) - S₀).toEuclideanLin.toContinuousLinearMap‖} ≤
      4 * (p : ℝ) * Real.exp (-((n₁ : ℝ) * u ^ 2) / (8 + 4 * u / 3)) := by
  intro S₀
  have hnv : Measurable (normalizeVec : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
    (measurable_inv.comp continuous_norm.measurable).smul measurable_id
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      rankOneMatrix q.1 q.2) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [rankOneMatrix_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp continuous_snd)
  let φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ :=
    fun x ↦ rankOneMatrix (normalizeVec x) (normalizeVec x) - S₀
  have hφ_meas : Measurable φ :=
    (hcont.measurable.comp (hnv.prodMk hnv)).sub measurable_const
  let Z : Fin n₁ → Ω → Matrix (Fin p) (Fin p) ℝ := fun i ω ↦ φ (X i ω)
  have hZ_ind : ProbabilityTheory.iIndepFun Z μ := hX_ind.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ (hφ_meas.comp (hX_meas i)).aemeasurable
  have hZ_symm_pt : ∀ i : Fin n₁, ∀ ω : Ω, (Z i ω).IsSymm := fun i ω ↦
    (isSymm_rankOne_self' (normalizeVec (X i ω))).sub
      (isSymm_normalizedSecondMoment μ (X ⟨0, hn₁⟩))
  have hS₀_norm : ‖S₀‖ ≤ 1 := by
    rw [← Matrix.spectralNorm_eq_l2OpNorm]
    exact spectralNorm_normalizedSecondMoment_le_one μ (X ⟨0, hn₁⟩) (hX_meas ⟨0, hn₁⟩).aemeasurable
  have hZ_bdd_pt : ∀ i : Fin n₁, ∀ ω : Ω, ‖Z i ω‖ ≤ 2 := fun i ω ↦
    ((norm_sub_le _ _).trans
      (add_le_add (norm_rankOne_normalizeVec_le_one' (X i ω)) hS₀_norm)).trans (by norm_num)
  have hZ_mean : ∀ i ∈ (Finset.univ : Finset (Fin n₁)), ∫ ω, Z i ω ∂μ = 0 := by
    intro i _
    have hint := integrable_rankOne_normalizeVec' μ (X i) (hX_meas i).aemeasurable
    rw [integral_sub hint (integrable_const S₀), integral_const, probReal_univ, one_smul,
      ← normalizedSecondMoment_eq_integral_rankOne μ (X i) (hX_meas i).aemeasurable,
      normalizedSecondMoment_congr_identDistrib μ (hX_id i), sub_self]
  let V : Matrix (Fin p) (Fin p) ℝ := (4 * (n₁ : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)
  have _ : Nonempty (Fin p) := Fin.pos_iff_nonempty.1 hp
  have h4n_pos : 0 < 4 * (n₁ : ℝ) := by positivity
  have hV_psd : V.PosSemidef := Matrix.PosDef.one.posSemidef.smul h4n_pos.le
  have hV_le : ∑ i ∈ (Finset.univ : Finset (Fin n₁)), ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
    have hi_le : ∀ i : Fin n₁, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ (4 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) :=
      fun i ↦ by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        integral_sq_le_smul_one μ (Z i) (hZ_meas i) (hZ_symm_pt i) (hZ_bdd_pt i)
    rw [Matrix.le_iff]
    have hconst_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n₁)),
        (4 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) = V := by
      simp [V, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, mul_comm]
    rw [← hconst_sum, ← Finset.sum_sub_distrib]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      change (∑ i ∈ (Finset.univ : Finset (Fin n₁)),
          ((4 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) - ∫ ω, (Z i ω) ^ 2 ∂μ))ᵀ = _
      rw [Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        Matrix.isHermitian_iff_isSymm.1 (Matrix.le_iff.1 (hi_le i)).isHermitian
    · simp only [Matrix.sum_mulVec, dotProduct_sum]
      change 0 ≤ RCLike.re (∑ i ∈ (Finset.univ : Finset (Fin n₁)),
        star x ⬝ᵥ (((4 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) - ∫ ω, (Z i ω) ^ 2 ∂μ) *ᵥ x))
      rw [map_sum]
      exact Finset.sum_nonneg fun i _ ↦ (Matrix.le_iff.1 (hi_le i)).re_dotProduct_nonneg x
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.2 hn₁
  have hs_pos : 0 < (n₁ : ℝ) * u := mul_pos hn₁_pos hu
  have hbern := Matrix.intrinsic_matrix_bernstein_norm hZ_ind hZ_meas (b := 2) (by norm_num)
    (fun i _ ↦ Eventually.of_forall (hZ_symm_pt i)) hZ_mean
    (fun i _ ↦ Eventually.of_forall (hZ_bdd_pt i)) hV_psd hV_le hs_pos.le
  have hset_eq :
      {ω | u ≤ ‖(sampleSecondMoment (fun i ↦ X i ω) - S₀).toEuclideanLin.toContinuousLinearMap‖} =
      {ω | (n₁ : ℝ) * u ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin n₁)), Z i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hdiff : ∑ i ∈ (Finset.univ : Finset (Fin n₁)), Z i ω =
        (n₁ : ℝ) • (sampleSecondMoment (fun i ↦ X i ω) - S₀) := by
      rw [sampleSecondMoment_eq_smul_sum_rankOne, smul_sub, smul_smul,
        mul_one_div_cancel hn₁_pos.ne', one_smul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hn₁_pos.le]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hn₁_pos.le,
      fun h ↦ le_of_mul_le_mul_left h hn₁_pos⟩
  have hV_dim : V.intrinsicDim = (p : ℝ) := by
    rw [Matrix.intrinsicDim_smul_of_pos _ h4n_pos, Matrix.intrinsicDim_one, Fintype.card_fin]
  have hV_norm : ‖V‖ = 4 * (n₁ : ℝ) := by
    have h1_norm : Matrix.spectralNorm (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
      rw [← Matrix.diagonal_one, Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
      simp
    rw [norm_smul, Real.norm_of_nonneg h4n_pos.le, ← Matrix.spectralNorm_eq_l2OpNorm, h1_norm,
      mul_one]
  have hexp_eq : -(((n₁ : ℝ) * u) ^ 2 / 2) / (‖V‖ + 2 * ((n₁ : ℝ) * u) / 3) =
      -((n₁ : ℝ) * u ^ 2) / (8 + 4 * u / 3) := by
    rw [hV_norm]
    have hdenom : 4 * (n₁ : ℝ) + 2 * ((n₁ : ℝ) * u) / 3 ≠ 0 := by positivity
    field_simp [hn₁_pos.ne', hdenom]
    ring
  rw [← hset_eq, hV_dim, hexp_eq] at hbern
  exact hbern (Or.inl hs_pos)

private lemma integral_exp_neg_mul_le {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    ∫ u in a..b, Real.exp (-α * u) ≤ (1 / α) * Real.exp (-α * a) := by
  let F : ℝ → ℝ := fun u ↦ -(1 / α) * Real.exp (-α * u)
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-α * u)) u := fun u _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) u := by
      simpa using (hasDerivAt_id u).const_mul (-α)
    convert hd.exp.const_mul (-(1 / α)) using 1
    field_simp [hα.ne']
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-α * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  simp only [F]
  have hterm : 0 ≤ (1 / α) * Real.exp (-α * b) :=
    mul_nonneg (one_div_nonneg.2 hα.le) (Real.exp_pos _).le
  linarith

/-- **Expectation bound for the sample normalized second-moment matrix**:
for `n₁` i.i.d. observations `X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p)` (`1 ≤ n₁`, `1 ≤ p`) with
population normalized second moment `S₀ = normalizedSecondMoment μ (X ⟨0, hn₁⟩)`,
the expected operator-norm error of `sampleSecondMoment (X · ω) - S₀` is at most
`16 * √((p : ℝ) / n₁)`. -/
theorem sampleSecondMoment_expectation_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n₁ p : ℕ} (hn₁ : 1 ≤ n₁) (hp : 1 ≤ p)
    (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p))
    (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i : Fin n₁, Measurable (X i))
    (hX_id : ∀ i : Fin n₁, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ) :
    let S₀ := normalizedSecondMoment μ (X ⟨0, hn₁⟩)
    ∫ ω, ‖(sampleSecondMoment (fun i ↦ X i ω) - S₀).toEuclideanLin.toContinuousLinearMap‖ ∂μ ≤
      16 * √((p : ℝ) / n₁) := by
  intro S₀
  let W : Ω → ℝ := fun ω ↦
    ‖(sampleSecondMoment (fun i ↦ X i ω) - S₀).toEuclideanLin.toContinuousLinearMap‖
  have hW_meas : Measurable W :=
    (measurable_opNorm_sub S₀).comp
      (measurable_sampleSecondMoment.comp (measurable_pi_iff.2 hX_meas))
  have hS₀_norm : Matrix.spectralNorm S₀ ≤ 1 :=
    spectralNorm_normalizedSecondMoment_le_one μ (X ⟨0, hn₁⟩) (hX_meas ⟨0, hn₁⟩).aemeasurable
  have hW_nonneg : ∀ ω, 0 ≤ W ω := fun _ ↦ norm_nonneg _
  have hW_le_two : ∀ ω, W ω ≤ 2 := fun ω ↦ by
    change Matrix.spectralNorm (sampleSecondMoment (fun i ↦ X i ω) - S₀) ≤ 2
    linarith [Matrix.spectralNorm_sub_le (sampleSecondMoment (fun i ↦ X i ω)) S₀,
      spectralNorm_sampleSecondMoment_le_one (fun i ↦ X i ω), hS₀_norm]
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 2)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  let F : Ω × ℝ → ℝ := fun q ↦ if q.2 ≤ W q.1 then 1 else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_le measurable_snd (hW_meas.comp measurable_fst))
      measurable_const measurable_const
  have hF_int : Integrable F (μ.prod ν) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ by
      dsimp only [F]; split_ifs <;> norm_num)
  have hinner_u : ∀ u : ℝ, (∫ ω, F (ω, u) ∂μ) = μ.real {ω | u ≤ W ω} := fun u ↦ by
    set Su : Set Ω := W ⁻¹' Set.Ici u
    have hind_eq : (fun ω ↦ F (ω, u)) = Su.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; dsimp only [F, Su, Set.indicator, Set.mem_preimage, Set.mem_Ici]; rfl
    change ∫ ω, F (ω, u) ∂μ = μ.real Su
    rw [hind_eq, integral_indicator (hW_meas measurableSet_Ici), setIntegral_const, smul_eq_mul,
      mul_one]
  have hlayer : ∫ ω, W ω ∂μ = ∫ u in Set.Ioc (0 : ℝ) 2, μ.real {ω | u ≤ W ω} := by
    have hinner_ω : ∀ ω, (∫ u in Set.Ioc (0 : ℝ) 2, F (ω, u)) = W ω := fun ω ↦ by
      have hind : (fun u ↦ F (ω, u)) = (Set.Iic (W ω)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext u; dsimp only [F, Set.indicator, Set.mem_Iic]; rfl
      have hinter : Set.Ioc (0 : ℝ) 2 ∩ Set.Iic (W ω) = Set.Ioc 0 (W ω) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h0, _⟩, hw⟩ ↦ ⟨h0, hw⟩, fun ⟨h0, hw⟩ ↦ ⟨⟨h0, hw.trans (hW_le_two ω)⟩, hw⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Iic, hinter, setIntegral_const, smul_eq_mul,
        mul_one, Real.volume_real_Ioc_of_le (hW_nonneg ω), sub_zero]
    calc ∫ ω, W ω ∂μ
        = ∫ ω, (∫ u, F (ω, u) ∂ν) ∂μ := congrArg (integral μ) (funext fun ω ↦ (hinner_ω ω).symm)
      _ = ∫ u, (∫ ω, F (ω, u) ∂μ) ∂ν := integral_integral_swap hF_int
      _ = ∫ u in Set.Ioc (0 : ℝ) 2, μ.real {ω | u ≤ W ω} :=
          congrArg (integral ν) (funext hinner_u)
  have htail_int : IntervalIntegrable (fun u ↦ μ.real {ω | u ≤ W ω}) volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
      (hF_int.integral_prod_right.congr (Eventually.of_forall hinner_u))
  rw [hlayer, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  set u₀ : ℝ := 4 * √((p : ℝ) / n₁)
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.2 hn₁
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hu₀_pos : 0 < u₀ := by positivity
  by_cases hu₀_ge : 2 ≤ u₀
  · have hbound : ∫ u in (0 : ℝ)..2, μ.real {ω | u ≤ W ω} ≤ ∫ _u in (0 : ℝ)..2, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) htail_int intervalIntegrable_const
        fun u _ ↦ measureReal_le_one
    have hconst : ∫ _u in (0 : ℝ)..2, (1 : ℝ) = 2 := by simp
    linarith [hbound, hconst]
  · push Not at hu₀_ge
    have hsub_l : Set.uIcc (0 : ℝ) u₀ ⊆ Set.uIcc 0 2 :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hu₀_pos.le hu₀_ge.le)
    have hsub_r : Set.uIcc u₀ (2 : ℝ) ⊆ Set.uIcc 0 2 :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hu₀_pos.le hu₀_ge.le) Set.right_mem_uIcc
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (htail_int.mono_set hsub_l) (htail_int.mono_set hsub_r)]
    have hpart1 : ∫ u in (0 : ℝ)..u₀, μ.real {ω | u ≤ W ω} ≤ u₀ := by
      simpa using intervalIntegral.integral_mono_on hu₀_pos.le
        (htail_int.mono_set hsub_l) intervalIntegrable_const fun u _ ↦ measureReal_le_one
    let α : ℝ := (n₁ : ℝ) * u₀ / 12
    have hα_pos : 0 < α := by positivity
    have hpart2 : ∫ u in u₀..2, μ.real {ω | u ≤ W ω} ≤ 3 * u₀ := by
      have hdom : ∀ u ∈ Set.Icc u₀ 2,
          μ.real {ω | u ≤ W ω} ≤ 4 * (p : ℝ) * Real.exp (-α * u) := by
        intro u ⟨hu1, hu2⟩
        have hu_pos : 0 < u := lt_of_lt_of_le hu₀_pos hu1
        refine (sampleSecondMoment_tail_le μ hn₁ hp X hX_ind hX_meas hX_id hu_pos).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have hdenom_pos : 0 < 8 + 4 * u / 3 := by linarith
        have hdenom_le : 8 + 4 * u / 3 ≤ 12 := by linarith
        have hu_sq : u₀ * u ≤ u ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hu1 hu_pos.le
        have h1 : α * u ≤ ((n₁ : ℝ) * u ^ 2) / (8 + 4 * u / 3) := by
          calc α * u
              = ((n₁ : ℝ) * (u₀ * u)) / 12 := by dsimp [α]; ring
            _ ≤ ((n₁ : ℝ) * u ^ 2) / 12 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hu_sq hn₁_pos.le) (by norm_num)
            _ ≤ ((n₁ : ℝ) * u ^ 2) / (8 + 4 * u / 3) :=
                div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
        rw [neg_div, neg_mul]; exact neg_le_neg h1
      have hexp_int : IntervalIntegrable (fun u ↦ 4 * (p : ℝ) * Real.exp (-α * u)) volume u₀ 2 :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          (4 * (p : ℝ))).intervalIntegrable u₀ 2
      have hint_le : ∫ u in u₀..2, μ.real {ω | u ≤ W ω} ≤
          ∫ u in u₀..2, 4 * (p : ℝ) * Real.exp (-α * u) :=
        intervalIntegral.integral_mono_on hu₀_ge.le
          (htail_int.mono_set hsub_r) hexp_int hdom
      rw [intervalIntegral.integral_const_mul] at hint_le
      have hftc := integral_exp_neg_mul_le hα_pos u₀ 2
      have hexp1 : Real.exp (-α * u₀) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hα_pos, hu₀_pos])
      have hcoeff : 4 * (p : ℝ) * (1 / α) = 3 * u₀ := by
        have hsq : (n₁ : ℝ) * u₀ ^ 2 = 16 * (p : ℝ) := by
          dsimp [u₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn₁_pos.ne']; ring
        dsimp [α]; field_simp [hn₁_pos.ne', hu₀_pos.ne']
        linarith [hsq]
      calc ∫ u in u₀..2, μ.real {ω | u ≤ W ω}
          ≤ 4 * (p : ℝ) * ∫ u in u₀..2, Real.exp (-α * u) := hint_le
        _ ≤ 4 * (p : ℝ) * ((1 / α) * Real.exp (-α * u₀)) :=
            mul_le_mul_of_nonneg_left hftc (by positivity)
        _ = (4 * (p : ℝ) * (1 / α)) * Real.exp (-α * u₀) := by ring
        _ ≤ 3 * u₀ * 1 := by
            rw [hcoeff]; exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = 3 * u₀ := mul_one _
    calc (∫ u in (0 : ℝ)..u₀, μ.real {ω | u ≤ W ω}) +
          (∫ u in u₀..2, μ.real {ω | u ≤ W ω})
        ≤ u₀ + 3 * u₀ := add_le_add hpart1 hpart2
      _ = 16 * √((p : ℝ) / n₁) := by dsimp [u₀]; ring

end SampleConcentration

/-! ### 2. Finite-Sample Accuracy, Strong Consistency, and Elliptical Witness -/

section MainTheorems

/-- Contaminated data matrix `Matrix (Fin (n₁ + n₂)) (Fin p) ℝ` stacking `n₁` uncontaminated
observations `X` followed by `n₂` outlier observations `Y`. -/
def contaminatedDataMatrix {n₁ n₂ p : ℕ}
    (X : Fin n₁ → EuclideanSpace ℝ (Fin p)) (Y : Fin n₂ → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin (n₁ + n₂)) (Fin p) ℝ :=
  Matrix.of fun i k ↦ (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin p)) X Y i).ofLp k

/-- Definitional expansion of `contaminatedDataMatrix`. -/
theorem contaminatedDataMatrix_def {n₁ n₂ p : ℕ}
    (X : Fin n₁ → EuclideanSpace ℝ (Fin p)) (Y : Fin n₂ → EuclideanSpace ℝ (Fin p)) :
    contaminatedDataMatrix X Y =
      Matrix.of fun i k ↦
        (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin p)) X Y i).ofLp k :=
  (rfl)

/-- Entrywise evaluation of `contaminatedDataMatrix`. -/
@[simp, grind =] theorem contaminatedDataMatrix_apply {n₁ n₂ p : ℕ}
    (X : Fin n₁ → EuclideanSpace ℝ (Fin p)) (Y : Fin n₂ → EuclideanSpace ℝ (Fin p))
    (i : Fin (n₁ + n₂)) (k : Fin p) :
    contaminatedDataMatrix X Y i k =
      (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin p)) X Y i).ofLp k :=
  (rfl)

private lemma rowNormalize_contaminatedDataMatrix_eq {n₁ n₂ p : ℕ}
    (X : Fin n₁ → EuclideanSpace ℝ (Fin p)) (Y : Fin n₂ → EuclideanSpace ℝ (Fin p)) :
    rowNormalize (contaminatedDataMatrix X Y) =
      sampleNormalizedMatrix
        (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin p)) X Y) :=
  rfl

/-- Spectral-norm perturbation bound between the contaminated sample normalized second moment and
`S₀` in terms of the clean sample normalized second moment (`Theorem 1` deterministic bound). -/
theorem sampleSecondMoment_contaminated_sub_le {n₁ n₂ p : ℕ} (hn₁ : 0 < n₁)
    (X : Fin n₁ → EuclideanSpace ℝ (Fin p)) (Y : Fin n₂ → EuclideanSpace ℝ (Fin p))
    {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : Matrix.spectralNorm S₀ ≤ 1) :
    let n : ℕ := n₁ + n₂
    let ε : ℝ := (n₂ : ℝ) / n
    Matrix.spectralNorm
        (sampleSecondMoment
          (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin p)) X Y) - S₀) ≤
      (1 - ε) * Matrix.spectralNorm (sampleSecondMoment X - S₀) + 2 * ε := by
  intro n ε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.2 hn₁
  have hsplit : sampleSecondMoment
        (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin p)) X Y) - S₀ =
      ((n₁ : ℝ) / n) • (sampleSecondMoment X - S₀) +
        (1 / (n : ℝ)) • ∑ k : Fin n₂,
          (rankOneMatrix (normalizeVec (Y k)) (normalizeVec (Y k)) - S₀) := by
    rw [sampleSecondMoment_eq_smul_sum_rankOne, sampleSecondMoment_eq_smul_sum_rankOne,
      Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have h1 : (n₁ : ℝ) / n + (n₂ : ℝ) / n = 1 := by
      rw [← add_div, ← Nat.cast_add, div_self hn_pos.ne']
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have h1' : (n₁ : ℝ) / (n : ℝ) * S₀ a b + (n₂ : ℝ) / (n : ℝ) * S₀ a b = S₀ a b := by
      rw [← add_mul, h1, one_mul]
    have h2 : (n₁ : ℝ) / (n : ℝ) * ((1 / (n₁ : ℝ)) *
        ∑ i : Fin n₁, rankOneMatrix (normalizeVec (X i)) (normalizeVec (X i)) a b) =
        (1 / (n : ℝ)) *
          ∑ i : Fin n₁, rankOneMatrix (normalizeVec (X i)) (normalizeVec (X i)) a b := by
      field_simp [hn_pos.ne', hn₁_pos.ne']
    dsimp only [n] at *
    rw [mul_add, mul_sub, mul_sub] at *
    have h3 : (1 / ((n₁ + n₂ : ℕ) : ℝ)) * ((n₂ : ℝ) * S₀ a b) =
        (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) * S₀ a b := by ring
    linarith [h1', h2, h3]
  have h1eps : 1 - ε = (n₁ : ℝ) / n := by
    dsimp [ε, n]; rw [Nat.cast_add]; field_simp [hn_pos.ne']; ring
  rw [hsplit, h1eps]
  refine (Matrix.spectralNorm_add_le _ _).trans ?_
  have hnorm1 : Matrix.spectralNorm (((n₁ : ℝ) / n) • (sampleSecondMoment X - S₀)) =
      ((n₁ : ℝ) / n) * Matrix.spectralNorm (sampleSecondMoment X - S₀) := by
    rw [Matrix.spectralNorm_smul, abs_of_nonneg (by positivity)]
  have hnorm2 : Matrix.spectralNorm ((1 / (n : ℝ)) • ∑ k : Fin n₂,
        (rankOneMatrix (normalizeVec (Y k)) (normalizeVec (Y k)) - S₀)) ≤ 2 * ε := by
    rw [Matrix.spectralNorm_smul, abs_of_nonneg (by positivity)]
    have hsum : Matrix.spectralNorm (∑ k : Fin n₂,
          (rankOneMatrix (normalizeVec (Y k)) (normalizeVec (Y k)) - S₀)) ≤ 2 * (n₂ : ℝ) := by
      rw [Matrix.spectralNorm_eq_l2OpNorm]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k : Fin n₂, ‖rankOneMatrix (normalizeVec (Y k)) (normalizeVec (Y k)) - S₀‖
          ≤ ∑ _k : Fin n₂, (2 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            have hS : ‖S₀‖ ≤ 1 := Matrix.spectralNorm_eq_l2OpNorm S₀ ▸ hS₀
            exact (norm_sub_le _ _).trans (by linarith [norm_rankOne_normalizeVec_le_one' (Y k)])
        _ = 2 * (n₂ : ℝ) := by simp [mul_comm]
    calc (1 / (n : ℝ)) * Matrix.spectralNorm (∑ k : Fin n₂,
          (rankOneMatrix (normalizeVec (Y k)) (normalizeVec (Y k)) - S₀))
        ≤ (1 / (n : ℝ)) * (2 * (n₂ : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * ε := by dsimp [ε]; ring
  linarith

/-- Borel measurability of the row-normalized contaminated data matrix
`ω ↦ rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))`. -/
theorem measurable_rowNormalize_contaminatedDataMatrix {Ω : Type*} [MeasurableSpace Ω]
    {n₁ n₂ p : ℕ}
    {X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p)} (hX_meas : ∀ i : Fin n₁, Measurable (X i))
    {Y : Fin n₂ → Ω → EuclideanSpace ℝ (Fin p)} (hY_meas : ∀ k : Fin n₂, Measurable (Y k)) :
    Measurable (fun ω ↦ rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) := by
  have hnv : Measurable (normalizeVec : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
    (measurable_inv.comp continuous_norm.measurable).smul measurable_id
  change Measurable (fun (ω : Ω) (i : Fin (n₁ + n₂)) (k : Fin p) ↦
    rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω)) i k)
  rw [measurable_pi_iff]; intro i
  rw [measurable_pi_iff]; intro k
  simp_rw [rowNormalize_contaminatedDataMatrix_eq, sampleNormalizedMatrix_apply]
  refine (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) k).measurable.comp (hnv.comp ?_)
  refine Fin.addCases (motive := fun idx ↦ Measurable fun ω ↦
    Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin p)) (X · ω) (Y · ω) idx)
    (fun i₁ ↦ by simpa [Fin.addCases_left] using hX_meas i₁)
    (fun k₂ ↦ by simpa [Fin.addCases_right] using hY_meas k₂) i

/-- Integrability of the sign-aligned error
`ω ↦ min ‖rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j - u‖
  ‖rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j + u‖`
under any finite measure `μ`. -/
theorem integrable_signAlignedError_rightSingularVec {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {n₁ n₂ p : ℕ}
    {X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p)} (hX_meas : ∀ i : Fin n₁, Measurable (X i))
    {Y : Fin n₂ → Ω → EuclideanSpace ℝ (Fin p)} (hY_meas : ∀ k : Fin n₂, Measurable (Y k))
    (j : Fin p) (u : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun ω ↦
      min ‖rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j - u‖
        ‖rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j + u‖) μ := by
  have hvhat_meas : Measurable (fun ω ↦
      rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j) :=
    (measurable_rightSingularVec j).comp
      (measurable_rowNormalize_contaminatedDataMatrix hX_meas hY_meas)
  have herr_meas : Measurable (fun ω ↦
      min ‖rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j - u‖
        ‖rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j + u‖) :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).min
      (continuous_norm.comp (continuous_id.add continuous_const))).measurable.comp hvhat_meas
  refine Integrable.of_bound herr_meas.aestronglyMeasurable (1 + ‖u‖)
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ min
      ‖rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j - u‖
      ‖rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j + u‖ :=
    le_min (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  exact (min_le_left _ _).trans ((norm_sub_le _ _).trans (by rw [norm_rightSingularVec]))

/-- General finite-sample statistical accuracy bound under arbitrary row contamination (without
requiring `n₂ > 0` or `n ≥ C * p / ε`). -/
theorem finite_sample_accuracy_rightSingularVec_general {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n₁ n₂ p : ℕ} (hn₁ : 0 < n₁) (hp : 2 ≤ p)
    (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p))
    (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i : Fin n₁, Measurable (X i))
    (hX_id : ∀ i : Fin n₁, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ)
    (Y : Fin n₂ → Ω → EuclideanSpace ℝ (Fin p))
    (hY_meas : ∀ k : Fin n₂, Measurable (Y k))
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ (X ⟨0, hn₁⟩) S)
    (hX0 : μ {ω | X ⟨0, hn₁⟩ ω = 0} = 0) (hS : S.PosSemidef)
    (hStrict : StrictAnti
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
        finrank_euclideanSpace_fin))
    (j : Fin p) :
    let v := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
      finrank_euclideanSpace_fin
    let S₀ := normalizedSecondMoment μ (X ⟨0, hn₁⟩)
    let δ := eigengap (fun k : Fin p ↦ ⟪v k, S₀.toEuclideanLin (v k)⟫_ℝ) j
    let ε : ℝ := (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)
    let vhat : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
      rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j
    Integrable (fun ω ↦ min ‖vhat ω - v j‖ ‖vhat ω + v j‖) μ ∧
      ∫ ω, min ‖vhat ω - v j‖ ‖vhat ω + v j‖ ∂μ ≤
        (1 / δ) * (4 * √2 * ε + 32 * √2 * (1 - ε) * √((p : ℝ) / n₁)) := by
  intro v S₀ δ ε vhat
  have herr_int : Integrable (fun ω ↦ min ‖vhat ω - v j‖ ‖vhat ω + v j‖) μ :=
    integrable_signAlignedError_rightSingularVec μ hX_meas hY_meas j (v j)
  refine ⟨herr_int, ?_⟩
  obtain ⟨_, hS₀_symm, hdiag, hd_strict, hgap_pos⟩ :=
    elliptical_normalized_second_moment μ (X ⟨0, hn₁⟩) (hX_meas ⟨0, hn₁⟩) hEll hX0 hS hStrict
  have hδ_pos : 0 < δ := hgap_pos hp j
  have hS₀_norm : Matrix.spectralNorm S₀ ≤ 1 :=
    spectralNorm_normalizedSecondMoment_le_one μ (X ⟨0, hn₁⟩) (hX_meas ⟨0, hn₁⟩).aemeasurable
  let W : Ω → ℝ := fun ω ↦
    ‖(sampleSecondMoment (fun i ↦ X i ω) - S₀).toEuclideanLin.toContinuousLinearMap‖
  have hW_meas : Measurable W :=
    (measurable_opNorm_sub S₀).comp
      (measurable_sampleSecondMoment.comp (measurable_pi_iff.2 hX_meas))
  have hW_int : Integrable W μ :=
    Integrable.of_bound hW_meas.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      change Matrix.spectralNorm (sampleSecondMoment (fun i ↦ X i ω) - S₀) ≤ 2
      linarith [Matrix.spectralNorm_sub_le (sampleSecondMoment (fun i ↦ X i ω)) S₀,
        spectralNorm_sampleSecondMoment_le_one (fun i ↦ X i ω), hS₀_norm])
  have hpt : ∀ ω, min ‖vhat ω - v j‖ ‖vhat ω + v j‖ ≤
      (2 * √2 / δ) * ((1 - ε) * W ω + 2 * ε) := fun ω ↦ by
    have hdet := min_norm_sub_add_rightSingularVec_of_gram_le
      (Matrix.isSymmetric_toEuclideanLin_iff.2 (Matrix.isHermitian_iff_isSymm.2 hS₀_symm))
      v hd_strict.antitone hdiag j hδ_pos (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω)))
    have hgram : (1 / ((n₁ + n₂ : ℕ) : ℝ)) •
          ((rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω)))ᵀ *
            rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) =
        sampleSecondMoment
          (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin p)) (X · ω) (Y · ω)) := by
      rw [sampleSecondMoment_def, rowNormalize_contaminatedDataMatrix_eq]
    rw [hgram] at hdet
    have hspec : ‖(sampleSecondMoment
        (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin p)) (X · ω) (Y · ω)) -
        S₀).toEuclideanLin.toContinuousLinearMap‖ ≤ (1 - ε) * W ω + 2 * ε :=
      sampleSecondMoment_contaminated_sub_le hn₁ (X · ω) (Y · ω) hS₀_norm
    exact hdet.trans (mul_le_mul_of_nonneg_left hspec (by positivity))
  let G : Ω → ℝ := fun ω ↦ (2 * √2 / δ) * ((1 - ε) * W ω + 2 * ε)
  have hG_int : Integrable G μ :=
    ((hW_int.const_mul (1 - ε)).add (integrable_const (2 * ε))).const_mul _
  have hint_mono : ∫ ω, min ‖vhat ω - v j‖ ‖vhat ω + v j‖ ∂μ ≤ ∫ ω, G ω ∂μ :=
    integral_mono herr_int hG_int hpt
  have hG_eq : ∫ ω, G ω ∂μ = (2 * √2 / δ) * ((1 - ε) * (∫ ω, W ω ∂μ) + 2 * ε) := by
    dsimp only [G]
    rw [integral_const_mul, integral_add (hW_int.const_mul (1 - ε)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have hEW : ∫ ω, W ω ∂μ ≤ 16 * √((p : ℝ) / n₁) :=
    sampleSecondMoment_expectation_le μ hn₁ (by omega) X hX_ind hX_meas hX_id
  have h1eps_nn : 0 ≤ 1 - ε := by
    have hn_pos : (0 : ℝ) < (n₁ + n₂ : ℕ) := Nat.cast_pos.2 (by omega)
    have hn₂_le : (n₂ : ℝ) ≤ (n₁ + n₂ : ℕ) := Nat.cast_le.2 (by omega)
    dsimp [ε]; linarith [(div_le_one hn_pos).2 hn₂_le]
  calc ∫ ω, min ‖vhat ω - v j‖ ‖vhat ω + v j‖ ∂μ
      ≤ (2 * √2 / δ) * ((1 - ε) * (∫ ω, W ω ∂μ) + 2 * ε) := hint_mono.trans_eq hG_eq
    _ ≤ (2 * √2 / δ) * ((1 - ε) * (16 * √((p : ℝ) / n₁)) + 2 * ε) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hEW h1eps_nn) le_rfl) (by positivity)
    _ = (1 / δ) * (4 * √2 * ε + 32 * √2 * (1 - ε) * √((p : ℝ) / n₁)) := by ring

/-- **Finite-sample statistical accuracy under contamination**:
for `n₁` i.i.d. elliptical samples `X` (`0 < n₁`) and `n₂` arbitrary measurable outliers `Y`
(`0 < n₂`, `n = n₁ + n₂`, `ε = n₂ / n`), if `n ≥ C * p / ε` with `C ≥ 1`, then for every
`j : Fin p` (`2 ≤ p`), the sign-aligned error of `rightSingularVec (rowNormalize Zmat) j` is
Bochner integrable and its expectation is at most
`(1 / δ_j) * (4 * √2 * ε + 32 * √2 * √((1 - ε) * ε))`. -/
theorem finite_sample_accuracy_rightSingularVec {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n₁ n₂ p : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hp : 2 ≤ p)
    (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p))
    (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i : Fin n₁, Measurable (X i))
    (hX_id : ∀ i : Fin n₁, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ)
    (Y : Fin n₂ → Ω → EuclideanSpace ℝ (Fin p))
    (hY_meas : ∀ k : Fin n₂, Measurable (Y k))
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ (X ⟨0, hn₁⟩) S)
    (hX0 : μ {ω | X ⟨0, hn₁⟩ ω = 0} = 0) (hS : S.PosSemidef)
    (hStrict : StrictAnti
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
        finrank_euclideanSpace_fin))
    {C : ℝ} (hC : 1 ≤ C)
    (hn_ge : C * (p : ℝ) / ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) ≤ ((n₁ + n₂ : ℕ) : ℝ))
    (j : Fin p) :
    let v := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
      finrank_euclideanSpace_fin
    let δ := eigengap (fun k : Fin p ↦
      ⟪v k, (normalizedSecondMoment μ (X ⟨0, hn₁⟩)).toEuclideanLin (v k)⟫_ℝ) j
    let ε : ℝ := (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)
    let vhat : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
      rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) j
    Integrable (fun ω ↦ min ‖vhat ω - v j‖ ‖vhat ω + v j‖) μ ∧
      ∫ ω, min ‖vhat ω - v j‖ ‖vhat ω + v j‖ ∂μ ≤
        (1 / δ) * (4 * √2 * ε + 32 * √2 * √((1 - ε) * ε)) := by
  intro v δ ε vhat
  obtain ⟨herr_int, hgen⟩ :=
    finite_sample_accuracy_rightSingularVec_general μ hn₁ hp X hX_ind hX_meas hX_id
      Y hY_meas hEll hX0 hS hStrict j
  refine ⟨herr_int, ?_⟩
  have hn_pos : (0 : ℝ) < (n₁ + n₂ : ℕ) := Nat.cast_pos.2 (by omega)
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.2 hn₁
  have hε_pos : 0 < ε := div_pos (Nat.cast_pos.2 hn₂) hn_pos
  have h1eps : 1 - ε = (n₁ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) := by
    dsimp [ε]; rw [Nat.cast_add]; field_simp [hn_pos.ne']; ring
  have hpn_le : (p : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) ≤ ε := by
    have h2 : C * (p : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) * ε := (div_le_iff₀ hε_pos).1 hn_ge
    have h1 : C * ((p : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hn_pos]; linarith
    calc (p : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) ≤ C * ((p : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hC
      _ ≤ ε := h1
  have hsqrt_le : (1 - ε) * √((p : ℝ) / n₁) ≤ √((1 - ε) * ε) := by
    rw [h1eps]
    have hsq_eq : ((n₁ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) * √((p : ℝ) / n₁)) ^ 2 =
        ((n₁ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) * ((p : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne', hn₁_pos.ne']
    have h1 : (n₁ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) * √((p : ℝ) / n₁) =
        √(((n₁ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) * ((p : ℝ) / ((n₁ + n₂ : ℕ) : ℝ))) := by
      rw [← hsq_eq, Real.sqrt_sq (by positivity)]
    rw [h1]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpn_le (by positivity))
  have hterm_le : 32 * √2 * (1 - ε) * √((p : ℝ) / n₁) ≤ 32 * √2 * √((1 - ε) * ε) := by
    calc 32 * √2 * (1 - ε) * √((p : ℝ) / n₁)
        = 32 * √2 * ((1 - ε) * √((p : ℝ) / n₁)) := by ring
      _ ≤ 32 * √2 * √((1 - ε) * ε) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hdelta_nn : 0 ≤ 1 / δ := one_div_nonneg.2 (eigengap_nonneg _ _)
  exact hgen.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm_le) hdelta_nn)

/-- General finite-sample accuracy bound for rank-1 `SpSVD` (`(spsvd Zmat 1 ...).v 0`) under
arbitrary row contamination. -/
theorem finite_sample_accuracy_spsvd_rankOne_general {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n₁ n₂ p : ℕ} (hn₁ : 0 < n₁) (hp : 2 ≤ p)
    (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p))
    (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i : Fin n₁, Measurable (X i))
    (hX_id : ∀ i : Fin n₁, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ)
    (Y : Fin n₂ → Ω → EuclideanSpace ℝ (Fin p))
    (hY_meas : ∀ k : Fin n₂, Measurable (Y k))
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ (X ⟨0, hn₁⟩) S)
    (hX0 : μ {ω | X ⟨0, hn₁⟩ ω = 0} = 0) (hS : S.PosSemidef)
    (hStrict : StrictAnti
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
        finrank_euclideanSpace_fin)) :
    let v := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
      finrank_euclideanSpace_fin
    let δ := eigengap (fun k : Fin p ↦
      ⟪v k, (normalizedSecondMoment μ (X ⟨0, hn₁⟩)).toEuclideanLin (v k)⟫_ℝ) ⟨0, by omega⟩
    let ε : ℝ := (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)
    let vhat : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
      (spsvd (contaminatedDataMatrix (X · ω) (Y · ω)) 1 (by omega) (by omega)).v 0
    Integrable (fun ω ↦ min ‖vhat ω - v ⟨0, by omega⟩‖ ‖vhat ω + v ⟨0, by omega⟩‖) μ ∧
      ∫ ω, min ‖vhat ω - v ⟨0, by omega⟩‖ ‖vhat ω + v ⟨0, by omega⟩‖ ∂μ ≤
        (1 / δ) * (4 * √2 * ε + 32 * √2 * (1 - ε) * √((p : ℝ) / n₁)) := by
  intro v δ ε vhat
  have hv_eq : vhat = fun ω ↦
      rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) ⟨0, by omega⟩ :=
    funext fun ω ↦ spsvd_rankOne_v_eq _ _ _
  rw [hv_eq]
  exact finite_sample_accuracy_rightSingularVec_general μ hn₁ hp X hX_ind hX_meas hX_id
    Y hY_meas hEll hX0 hS hStrict ⟨0, by omega⟩

/-- **Finite-sample statistical accuracy for rank-1 `SpSVD`**:
under `n ≥ C * p / ε` with `C ≥ 1` and `0 < n₂`, the sign-aligned error of
`(spsvd Zmat 1 ...).v 0` is Bochner integrable and its expectation is at most
`(1 / δ₀) * (4 * √2 * ε + 32 * √2 * √((1 - ε) * ε))`. -/
theorem finite_sample_accuracy_spsvd_rankOne {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n₁ n₂ p : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hp : 2 ≤ p)
    (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p))
    (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i : Fin n₁, Measurable (X i))
    (hX_id : ∀ i : Fin n₁, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ)
    (Y : Fin n₂ → Ω → EuclideanSpace ℝ (Fin p))
    (hY_meas : ∀ k : Fin n₂, Measurable (Y k))
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ (X ⟨0, hn₁⟩) S)
    (hX0 : μ {ω | X ⟨0, hn₁⟩ ω = 0} = 0) (hS : S.PosSemidef)
    (hStrict : StrictAnti
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
        finrank_euclideanSpace_fin))
    {C : ℝ} (hC : 1 ≤ C)
    (hn_ge : C * (p : ℝ) / ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) ≤ ((n₁ + n₂ : ℕ) : ℝ)) :
    let v := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
      finrank_euclideanSpace_fin
    let δ := eigengap (fun k : Fin p ↦
      ⟪v k, (normalizedSecondMoment μ (X ⟨0, hn₁⟩)).toEuclideanLin (v k)⟫_ℝ) ⟨0, by omega⟩
    let ε : ℝ := (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)
    let vhat : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
      (spsvd (contaminatedDataMatrix (X · ω) (Y · ω)) 1 (by omega) (by omega)).v 0
    Integrable (fun ω ↦ min ‖vhat ω - v ⟨0, by omega⟩‖ ‖vhat ω + v ⟨0, by omega⟩‖) μ ∧
      ∫ ω, min ‖vhat ω - v ⟨0, by omega⟩‖ ‖vhat ω + v ⟨0, by omega⟩‖ ∂μ ≤
        (1 / δ) * (4 * √2 * ε + 32 * √2 * √((1 - ε) * ε)) := by
  intro v δ ε vhat
  have hv_eq : vhat = fun ω ↦
      rightSingularVec (rowNormalize (contaminatedDataMatrix (X · ω) (Y · ω))) ⟨0, by omega⟩ :=
    funext fun ω ↦ spsvd_rankOne_v_eq _ _ _
  rw [hv_eq]
  exact finite_sample_accuracy_rightSingularVec μ hn₁ hn₂ hp X hX_ind hX_meas hX_id
    Y hY_meas hEll hX0 hS hStrict hC hn_ge ⟨0, by omega⟩

private lemma tendsto_sign_seq_of_tendsto_min {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {u : ℕ → E} {v : E}
    (hmin : Filter.Tendsto (fun n : ℕ ↦ min ‖u n - v‖ ‖u n + v‖) Filter.atTop (nhds 0)) :
    ∃ s : ℕ → ℝ, (∀ n, s n = 1 ∨ s n = -1) ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖s n • u n - v‖) Filter.atTop (nhds 0) := by
  refine ⟨fun n ↦ if ‖u n - v‖ ≤ ‖u n + v‖ then 1 else -1,
    fun n ↦ by dsimp only; split_ifs <;> simp, ?_⟩
  have heq : (fun n : ℕ ↦ ‖(if ‖u n - v‖ ≤ ‖u n + v‖ then (1 : ℝ) else -1) • u n - v‖) =
      fun n : ℕ ↦ min ‖u n - v‖ ‖u n + v‖ := by
    ext n
    split_ifs with h
    · rw [one_smul, min_eq_left h]
    · push Not at h
      rw [neg_one_smul, neg_sub_left, norm_neg, add_comm v (u n), min_eq_right h.le]
  rw [heq]
  exact hmin

/-- **Strong consistency of canonical right singular vectors**:
for an i.i.d. sequence `X : ℕ → Ω → EuclideanSpace ℝ (Fin p)` (`2 ≤ p`) from an elliptical
distribution with positive-semidefinite scatter matrix `S` having strictly decreasing eigenvalues
and `μ {ω | X 0 ω = 0} = 0`, for every `j : Fin p`, `rightSingularVec (rowNormalize (Xmat n ω)) j`
converges almost surely up to sign to `v j`. -/
theorem consistency_rightSingularVec {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℕ} (hp : 2 ≤ p)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_id : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ (X 0) S)
    (hX0 : μ {ω | X 0 ω = 0} = 0) (hS : S.PosSemidef)
    (hStrict : StrictAnti
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
        finrank_euclideanSpace_fin))
    (j : Fin p) :
    let v := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
      finrank_euclideanSpace_fin
    let Xmat : (n : ℕ) → Ω → Matrix (Fin n) (Fin p) ℝ := fun n ω ↦
      sampleDataMatrix (fun i : Fin n ↦ X i.1 ω)
    ∀ᵐ ω ∂μ,
      Filter.Tendsto
        (fun n : ℕ ↦ min ‖rightSingularVec (rowNormalize (Xmat n ω)) j - v j‖
          ‖rightSingularVec (rowNormalize (Xmat n ω)) j + v j‖)
        Filter.atTop (nhds 0) ∧
      ∃ s : ℕ → ℝ, (∀ n, s n = 1 ∨ s n = -1) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ‖s n • rightSingularVec (rowNormalize (Xmat n ω)) j - v j‖)
          Filter.atTop (nhds 0) := by
  intro v Xmat
  obtain ⟨_, hS₀_symm, hdiag, hd_strict, hgap_pos⟩ :=
    elliptical_normalized_second_moment μ (X 0) (hX_meas 0) hEll hX0 hS hStrict
  set S₀ := normalizedSecondMoment μ (X 0)
  set δ := eigengap (fun k : Fin p ↦ ⟪v k, S₀.toEuclideanLin (v k)⟫_ℝ) j
  have hδ_pos : 0 < δ := hgap_pos hp j
  let W : ℕ → Ω → ℝ := fun n ω ↦
    ‖(sampleSecondMoment (fun i : Fin n ↦ X i.1 ω) - S₀).toEuclideanLin.toContinuousLinearMap‖
  have hW_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ W n ω) Filter.atTop (nhds 0) := by
    have hm_ae : ∀ m : ℕ, ∀ᵐ ω ∂μ,
        ∀ᶠ n in Filter.atTop, W n ω < 1 / ((m : ℝ) + 1) := by
      intro m
      set u : ℝ := 1 / ((m : ℝ) + 1)
      have hu_pos : 0 < u := by positivity
      let E : ℕ → Set Ω := fun n ↦ {ω | u ≤ W n ω}
      have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
        (measurable_opNorm_sub S₀).comp
          (measurable_sampleSecondMoment.comp
            (measurable_pi_iff.2 fun i : Fin n ↦ hX_meas i.1)) measurableSet_Ici
      set c : ℝ := u ^ 2 / (8 + 4 * u / 3)
      have hc_pos : 0 < c := by positivity
      have hE_le : ∀ n : ℕ, μ (E n) ≤ ENNReal.ofReal (4 * (p : ℝ) * Real.exp (-c * n)) := by
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have h1 : μ (E 0) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
          have h4p : (1 : ℝ) ≤ 4 * (p : ℝ) := by
            have : (2 : ℝ) ≤ p := Nat.cast_le.2 hp; linarith
          exact h1.trans (by simpa using ENNReal.ofReal_le_ofReal h4p)
        · have htail := sampleSecondMoment_tail_le μ hn (by omega)
            (fun i : Fin n ↦ X i.1) (hX_ind.precomp Fin.val_injective)
            (fun i ↦ hX_meas i.1) (fun i ↦ hX_id i.1) hu_pos
          have hσ0 : normalizedSecondMoment μ (X (⟨0, hn⟩ : Fin n).1) = S₀ := rfl
          rw [hσ0] at htail
          have hexp_eq : -((n : ℝ) * u ^ 2) / (8 + 4 * u / 3) = -c * (n : ℝ) := by
            dsimp [c]; ring
          rw [hexp_eq] at htail
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n))]
          exact ENNReal.ofReal_le_ofReal htail
      have hsum_ne_top : (∑' n : ℕ, μ (E n)) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_le)
        have hgeom : Summable (fun n : ℕ ↦ 4 * (p : ℝ) * (Real.exp (-c)) ^ n) :=
          (summable_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
        have hrew : (fun n : ℕ ↦ ENNReal.ofReal (4 * (p : ℝ) * Real.exp (-c * n))) =
            fun n : ℕ ↦ ENNReal.ofReal (4 * (p : ℝ) * (Real.exp (-c)) ^ n) := by
          ext n; rw [← Real.exp_nat_mul]; ring_nf
        rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hgeom]
        exact ENNReal.ofReal_ne_top
      filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
      exact hω.mono fun n hn ↦ lt_of_not_ge hn
    filter_upwards [ae_all_iff.2 hm_ae] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hω m)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hN n hn).trans hm
  filter_upwards [hW_ae] with ω hω
  have hmin_tend : Filter.Tendsto
      (fun n : ℕ ↦ min ‖rightSingularVec (rowNormalize (Xmat n ω)) j - v j‖
        ‖rightSingularVec (rowNormalize (Xmat n ω)) j + v j‖)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hω.const_mul (2 * √2 / δ))
      (Eventually.of_forall fun n ↦ le_min (norm_nonneg _) (norm_nonneg _))
      (Eventually.of_forall fun n ↦ ?_)
    have hdet := min_norm_sub_add_rightSingularVec_of_gram_le
      (Matrix.isSymmetric_toEuclideanLin_iff.2 (Matrix.isHermitian_iff_isSymm.2 hS₀_symm))
      v hd_strict.antitone hdiag j hδ_pos (rowNormalize (Xmat n ω))
    have hgram : (1 / (n : ℝ)) • ((rowNormalize (Xmat n ω))ᵀ * rowNormalize (Xmat n ω)) =
        sampleSecondMoment (fun i : Fin n ↦ X i.1 ω) := rfl
    rwa [hgram] at hdet
  exact ⟨hmin_tend, tendsto_sign_seq_of_tendsto_min hmin_tend⟩

/-- **Strong consistency of rank-1 `SpSVD`**:
for an i.i.d. elliptical sequence `X : ℕ → Ω → EuclideanSpace ℝ (Fin p)` (`2 ≤ p`), the rank-1
`SpSVD` right singular vector `(spsvd (Xmat (n + 1) ω) 1 ...).v 0` converges almost surely up
to sign to the leading population eigenvector `v 0`. -/
theorem consistency_spsvd_rankOne {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℕ} (hp : 2 ≤ p)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_id : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ (X 0) S)
    (hX0 : μ {ω | X 0 ω = 0} = 0) (hS : S.PosSemidef)
    (hStrict : StrictAnti
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
        finrank_euclideanSpace_fin)) :
    let v := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
      finrank_euclideanSpace_fin
    let j₀ : Fin p := ⟨0, by omega⟩
    let Xmat : (n : ℕ) → Ω → Matrix (Fin n) (Fin p) ℝ := fun n ω ↦
      sampleDataMatrix (fun i : Fin n ↦ X i.1 ω)
    let vhat : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦
      (spsvd (Xmat (n + 1) ω) 1 (Nat.succ_pos n) (by omega)).v 0
    ∀ᵐ ω ∂μ,
      Filter.Tendsto
        (fun n : ℕ ↦ min ‖vhat n ω - v j₀‖ ‖vhat n ω + v j₀‖)
        Filter.atTop (nhds 0) ∧
      ∃ s : ℕ → ℝ, (∀ n, s n = 1 ∨ s n = -1) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ‖s n • vhat n ω - v j₀‖)
          Filter.atTop (nhds 0) := by
  intro v j₀ Xmat vhat
  have hv_eq : ∀ n ω, vhat n ω = rightSingularVec (rowNormalize (Xmat (n + 1) ω)) j₀ :=
    fun n ω ↦ spsvd_rankOne_v_eq (Xmat (n + 1) ω) (Nat.succ_pos n) (by omega)
  filter_upwards [consistency_rightSingularVec μ hp X hX_ind hX_meas hX_id hEll hX0 hS hStrict j₀]
    with ω ⟨hmin, _⟩
  have hmin' : Filter.Tendsto
      (fun n : ℕ ↦ min ‖vhat n ω - v j₀‖ ‖vhat n ω + v j₀‖)
      Filter.atTop (nhds 0) := by
    simp_rw [hv_eq]; exact (tendsto_add_atTop_iff_nat 1).2 hmin
  exact ⟨hmin', tendsto_sign_seq_of_tendsto_min hmin'⟩

/-- **Sign-alignment necessity counterexample for consistency**:
for any unit eigenvector `v` of a symmetric matrix, the sign-flipped unit eigenvector sequence
`u n := -v` satisfies `min ‖u n - v‖ ‖u n + v‖ = 0` for all `n` (converging up to sign), whereas
the raw unaligned distance `‖u n - v‖ = 2` does not converge to `0`. -/
theorem not_consistency_without_sign_alignment {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (j : Fin p) :
    let v := ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
      finrank_euclideanSpace_fin) j
    let u : ℕ → EuclideanSpace ℝ (Fin p) := fun _ ↦ -v
    (∀ n, ‖u n‖ = 1 ∧ S.toEuclideanLin (u n) =
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
        finrank_euclideanSpace_fin j) • u n) ∧
      Filter.Tendsto (fun n ↦ min ‖u n - v‖ ‖u n + v‖) Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun n ↦ ‖u n - v‖) Filter.atTop (nhds 0) := by
  let hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  intro v u
  have hv1 : ‖v‖ = 1 := (hSymm.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 j
  have hdist : ∀ n, ‖u n - v‖ = 2 := fun n ↦ by
    dsimp [u]
    have hsub : -v - v = (-2 : ℝ) • v := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, hv1]
    norm_num
  have hmin : ∀ n, min ‖u n - v‖ ‖u n + v‖ = 0 := fun n ↦ by
    have hadd : u n + v = 0 := neg_add_cancel v
    rw [hdist n, hadd, norm_zero]
    norm_num
  refine ⟨fun n ↦ ⟨by simp [u, hv1], ?_⟩, ?_, ?_⟩
  · dsimp [u]
    rw [map_neg, hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin j,
      RCLike.ofReal_real_eq_id, id_eq, smul_neg]
  · simp_rw [hmin]
    exact tendsto_const_nhds
  · simp_rw [hdist]
    intro hlim
    exact absurd (tendsto_nhds_unique hlim (tendsto_const_nhds (x := (2 : ℝ)))) (by norm_num)

/-- Continuous elliptical map `θ ↦ (2 cos θ, sin θ)` on `EuclideanSpace ℝ (Fin 2)`. -/
def ellipticalCircleMap (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * Real.cos θ, Real.sin θ]

/-- Definitional expansion of `ellipticalCircleMap`. -/
theorem ellipticalCircleMap_def (θ : ℝ) :
    ellipticalCircleMap θ = WithLp.toLp 2 ![2 * Real.cos θ, Real.sin θ] :=
  (rfl)

/-- Uniform probability measure on `[0, 2π]` for the elliptical circle witness. -/
def ellipticalCircleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))

/-- Scatter matrix `diagonal ![4, 1]` for the elliptical circle witness. -/
def ellipticalCircleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![4, 1]

/-- Definitional expansion of `ellipticalCircleMatrix`. -/
theorem ellipticalCircleMatrix_def :
    ellipticalCircleMatrix = Matrix.diagonal ![4, 1] :=
  (rfl)

/-- **Continuous elliptical distribution witness**: `θ ↦ (2 cos θ, sin θ)` under the uniform
probability measure on `[0, 2π]` is a continuous elliptical distribution on
`EuclideanSpace ℝ (Fin 2)` with positive-semidefinite scatter matrix `diagonal ![4, 1]`, strictly
decreasing eigenvalues `4 > 1`, and zero probability at the origin. -/
theorem ellipticalCircle_witness :
    IsProbabilityMeasure ellipticalCircleMeasure ∧
      Measurable ellipticalCircleMap ∧
      IsElliptical ellipticalCircleMeasure ellipticalCircleMap ellipticalCircleMatrix ∧
      ellipticalCircleMeasure {θ | ellipticalCircleMap θ = 0} = 0 ∧
      ∃ hS : ellipticalCircleMatrix.PosSemidef,
        StrictAnti
          ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
            finrank_euclideanSpace_fin) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hprob : IsProbabilityMeasure ellipticalCircleMeasure := ⟨by
    rw [ellipticalCircleMeasure, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h2pi_pos).ne' ENNReal.ofReal_ne_top]⟩
  have hcont : Continuous ellipticalCircleMap := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const.mul Real.continuous_cos
    · exact Real.continuous_sin
  have hmeas : Measurable ellipticalCircleMap := hcont.measurable
  have hquad : ∀ t : EuclideanSpace ℝ (Fin 2),
      ⟪t, ellipticalCircleMatrix.toEuclideanLin t⟫_ℝ = (2 * t.ofLp 0) ^ 2 + t.ofLp 1 ^ 2 := by
    intro t
    simp only [PiLp.inner_apply, ellipticalCircleMatrix, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  have hell : IsElliptical ellipticalCircleMeasure ellipticalCircleMap ellipticalCircleMatrix := by
    intro t₁ t₂ hq
    have hq' : (2 * t₁.ofLp 0) ^ 2 + t₁.ofLp 1 ^ 2 = (2 * t₂.ofLp 0) ^ 2 + t₂.ofLp 1 ^ 2 := by
      simpa [hquad] using hq
    let z₁ : ℂ := ↑(2 * t₁.ofLp 0) + ↑(t₁.ofLp 1) * Complex.I
    let z₂ : ℂ := ↑(2 * t₂.ofLp 0) + ↑(t₂.ofLp 1) * Complex.I
    have hnorm_eq : ‖z₁‖ = ‖z₂‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      dsimp only [z₁, z₂]
      rw [Complex.normSq_add_mul_I, Complex.normSq_add_mul_I, hq']
    have hchar_eq : ∀ t : EuclideanSpace ℝ (Fin 2),
        let z : ℂ := ↑(2 * t.ofLp 0) + ↑(t.ofLp 1) * Complex.I
        MeasureTheory.charFun (ellipticalCircleMeasure.map ellipticalCircleMap) t =
          (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (↑(‖z‖ * Real.cos θ) * Complex.I) := by
      intro t z
      rw [MeasureTheory.charFun_apply, integral_map hmeas.aemeasurable (by fun_prop),
        ellipticalCircleMeasure, integral_smul_measure, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal h2pi_pos.le,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h2pi_pos.le]
      congr 1
      let f : ℝ → ℂ := fun θ ↦ Complex.exp (↑(‖z‖ * Real.cos θ) * Complex.I)
      have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
        dsimp only [f]; rw [Real.cos_add_two_pi]
      have hinner_eq : ∀ θ : ℝ,
          Complex.exp (↑⟪ellipticalCircleMap θ, t⟫_ℝ * Complex.I) = f (θ - z.arg) := by
        intro θ
        have h1 : ⟪ellipticalCircleMap θ, t⟫_ℝ =
            (2 * t.ofLp 0) * Real.cos θ + t.ofLp 1 * Real.sin θ := by
          simp only [PiLp.inner_apply, ellipticalCircleMap, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
          ring
        have h2 : (2 * t.ofLp 0) * Real.cos θ + t.ofLp 1 * Real.sin θ =
            ‖z‖ * Real.cos (θ - z.arg) := by
          have hcos := Complex.norm_mul_cos_arg z
          have hsin := Complex.norm_mul_sin_arg z
          have hre : z.re = 2 * t.ofLp 0 := by simp [z]
          have him : z.im = t.ofLp 1 := by simp [z]
          rw [hre] at hcos; rw [him] at hsin
          rw [← hcos, ← hsin, Real.cos_sub]; ring
        rw [h1, h2]
      simp_rw [hinner_eq]
      rw [intervalIntegral.integral_comp_sub_right f z.arg, zero_sub, sub_eq_neg_add]
      simpa [f] using hf_per.intervalIntegral_add_eq (-z.arg) 0
    rw [hchar_eq t₁, hchar_eq t₂, hnorm_eq]
  have hzero : ellipticalCircleMeasure {θ | ellipticalCircleMap θ = 0} = 0 := by
    have hempty : {θ | ellipticalCircleMap θ = 0} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h0
      have hnorm : ‖ellipticalCircleMap θ‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
      have hcalc : ‖ellipticalCircleMap θ‖ ^ 2 = 4 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [ellipticalCircleMap, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hsc := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_nonneg (Real.cos θ)]
    rw [hempty, measure_empty]
  have hS : ellipticalCircleMatrix.PosSemidef := by
    rw [ellipticalCircleMatrix, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hstrict : StrictAnti
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
        finrank_euclideanSpace_fin) := by
    let hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hb_eig : ∀ i : Fin 2, ellipticalCircleMatrix.toEuclideanLin (b i) =
        ((![4, 1] : Fin 2 → ℝ) i) • b i := fun i ↦ by
      ext k; fin_cases i <;> fin_cases k <;>
        simp [b, ellipticalCircleMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hanti : Antitone (![4, 1] : Fin 2 → ℝ) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    rw [hSymm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b hanti hb_eig]
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  exact ⟨hprob, hmeas, hell, hzero, hS, hstrict⟩

end MainTheorems

end

end Papers.arxiv_2402_09754
