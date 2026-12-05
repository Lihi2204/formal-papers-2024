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

public import Papers.arxiv_2402_09754.Defs
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.InnerProductSpace.Spectral.Eigenframe
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.InnerProductSpace.YuWangSamworth.SinTheta

/-!
# Elliptical Normalized Second-Moment Spectrum and Eigenbasis Perturbation

This module formalizes the normalized second-moment spectral structure for mean-zero elliptical
distributions and the deterministic unit-eigenvector perturbation bridge for Han, Kim, and Jung,
*"Robust SVD Made Easy: A fast and reliable algorithm for large-scale data analysis"*
(`arXiv:2402.09754v1`).

## Main declarations

* **Elliptical distributions and normalized second-moment spectrum**:
  `IsElliptical`, `normalizedSecondMoment`, `eigengap`, and `elliptical_normalized_second_moment`,
  proving via characteristic-function sign-flip and coordinate-swap symmetries that for any
  elliptical random vector `X` with positive-semidefinite scatter matrix `S` having strictly
  decreasing eigenvalues and `μ {X = 0} = 0`, the normalized second-moment matrix
  `S₀ = E[normalizeVec X ⊗ normalizeVec X]` shares the eigenbasis of `S`, has strictly decreasing
  eigenvalues, and has strictly positive eigengaps `δ_j > 0` when `2 ≤ p`.
* **Deterministic eigenbasis perturbation**:
  `min_norm_sub_add_le_of_orderedEigenframe`, `min_norm_sub_add_rightSingularVec_le`, and
  `min_norm_sub_add_rightSingularVec_of_gram_le`, bridging
  `LinearMap.IsSymmetric.sinThetaFrobenius_orderedEigenframe_le` to the sign-aligned unit-vector
  error `min ‖vhat - v j‖ ‖vhat + v j‖ ≤ (2 * √2 / δ_j) * ‖Shat - S₀‖`.

## Source correspondence

* `AISTAT_main.tex`, Section 2 (`\label{thm:finsamp}`) and
  Appendix A.1 (`\label{subapp:consistency}`, `\label{thm:consistency}`): `IsElliptical`,
  `normalizedSecondMoment`, `eigengap`, `elliptical_normalized_second_moment`, and
  `min_norm_sub_add_rightSingularVec_of_gram_le`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_09754

noncomputable section

/-! ### 1. Elliptical Distributions, Normalized Second Moment, and Eigenvalue Separation -/

section EllipticalDistribution

/-- Mean-zero `p`-dimensional elliptical distribution predicate: `X` is elliptical with scatter
matrix `S` when `charFun (μ.map X) t` depends on `t` only through the quadratic form
`⟪t, S.toEuclideanLin t⟫_ℝ`. -/
def IsElliptical {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ t₁ t₂ : EuclideanSpace ℝ (Fin p),
    ⟪t₁, S.toEuclideanLin t₁⟫_ℝ = ⟪t₂, S.toEuclideanLin t₂⟫_ℝ →
      MeasureTheory.charFun (μ.map X) t₁ = MeasureTheory.charFun (μ.map X) t₂

/-- Definitional expansion of `IsElliptical`. -/
theorem isElliptical_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    IsElliptical μ X S ↔
      ∀ t₁ t₂ : EuclideanSpace ℝ (Fin p),
        ⟪t₁, S.toEuclideanLin t₁⟫_ℝ = ⟪t₂, S.toEuclideanLin t₂⟫_ℝ →
          MeasureTheory.charFun (μ.map X) t₁ = MeasureTheory.charFun (μ.map X) t₂ :=
  Iff.rfl

/-- Population normalized second-moment matrix
`S₀ = E[(X / ‖X‖₂)(X / ‖X‖₂)ᵀ]` (mapping `0 ↦ 0` via `normalizeVec`). -/
def normalizedSecondMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (normalizeVec (X ω)).ofLp i * (normalizeVec (X ω)).ofLp j ∂μ

/-- Definitional expansion of `normalizedSecondMoment`. -/
theorem normalizedSecondMoment_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) :
    normalizedSecondMoment μ X =
      Matrix.of fun i j ↦ ∫ ω, (normalizeVec (X ω)).ofLp i * (normalizeVec (X ω)).ofLp j ∂μ :=
  (rfl)

/-- Entrywise evaluation of `normalizedSecondMoment`. -/
@[simp, grind =] theorem normalizedSecondMoment_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℕ} (X : Ω → EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    normalizedSecondMoment μ X i j =
      ∫ ω, (normalizeVec (X ω)).ofLp i * (normalizeVec (X ω)).ofLp j ∂μ :=
  (rfl)

private lemma measurable_normalizeVec {p : ℕ} :
    Measurable (normalizeVec : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
  (measurable_inv.comp continuous_norm.measurable).smul measurable_id

private lemma continuous_rankOneMatrix {n p : ℕ} :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      rankOneMatrix q.1 q.2) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [rankOneMatrix_apply]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp continuous_snd)

private lemma norm_rankOneMatrix_le {n p : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) :
    ‖rankOneMatrix u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_le_iff (by positivity)]
  intro w
  have heq : (rankOneMatrix u v).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      rankOneMatrix_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, norm_smul, Real.norm_eq_abs]
  calc |⟪v, w⟫_ℝ| * ‖u‖
      ≤ (‖v‖ * ‖w‖) * ‖u‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v w) (norm_nonneg _)
    _ = (‖u‖ * ‖v‖) * ‖w‖ := by ring

private lemma norm_rankOne_normalizeVec_le_one {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    ‖rankOneMatrix (normalizeVec x) (normalizeVec x)‖ ≤ 1 := by
  refine (norm_rankOneMatrix_le (normalizeVec x) (normalizeVec x)).trans ?_
  have h1 := norm_normalizeVec_le_one x
  nlinarith [norm_nonneg (normalizeVec x)]

private lemma isSymm_rankOne_self {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    (rankOneMatrix u u).IsSymm := by
  ext i j; simp [rankOneMatrix_apply, mul_comm]

private lemma inner_euclideanSpace_single_one {p : ℕ} (i : Fin p)
    (y : EuclideanSpace ℝ (Fin p)) :
    ⟪EuclideanSpace.single i (1 : ℝ), y⟫_ℝ = y.ofLp i := by
  simp [PiLp.inner_apply]

private lemma integrable_normalized_inner_prod {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : AEMeasurable X μ)
    (u w : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun ω ↦ ⟪u, normalizeVec (X ω)⟫_ℝ * ⟪w, normalizeVec (X ω)⟫_ℝ) μ := by
  have hm : AEMeasurable (fun ω ↦ ⟪u, normalizeVec (X ω)⟫_ℝ * ⟪w, normalizeVec (X ω)⟫_ℝ) μ :=
    ((continuous_const.inner continuous_id).measurable.comp_aemeasurable
      (measurable_normalizeVec.comp_aemeasurable hX)).mul
      ((continuous_const.inner continuous_id).measurable.comp_aemeasurable
        (measurable_normalizeVec.comp_aemeasurable hX))
  refine Integrable.of_bound hm.aestronglyMeasurable (‖u‖ * ‖w‖) (Eventually.of_forall fun ω ↦ ?_)
  have hu : |⟪u, normalizeVec (X ω)⟫_ℝ| ≤ ‖u‖ := by
    simpa using (abs_real_inner_le_norm u (normalizeVec (X ω))).trans
      (mul_le_of_le_one_right (norm_nonneg u) (norm_normalizeVec_le_one (X ω)))
  have hw : |⟪w, normalizeVec (X ω)⟫_ℝ| ≤ ‖w‖ := by
    simpa using (abs_real_inner_le_norm w (normalizeVec (X ω))).trans
      (mul_le_of_le_one_right (norm_nonneg w) (norm_normalizeVec_le_one (X ω)))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hu hw (abs_nonneg _) (norm_nonneg u)

private lemma integrable_rankOne_normalizeVec {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : AEMeasurable X μ) :
    Integrable (fun ω ↦ rankOneMatrix (normalizeVec (X ω)) (normalizeVec (X ω))) μ := by
  let _ : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (MeasurableSpace (Fin p → Fin p → ℝ))
  have _ : BorelSpace (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (BorelSpace (Fin p → Fin p → ℝ))
  have hm : AEMeasurable (fun ω ↦ rankOneMatrix (normalizeVec (X ω)) (normalizeVec (X ω))) μ :=
    continuous_rankOneMatrix.measurable.comp_aemeasurable
      ((measurable_normalizeVec.comp_aemeasurable hX).prodMk
        (measurable_normalizeVec.comp_aemeasurable hX))
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ norm_rankOne_normalizeVec_le_one (X ω))

private lemma integral_pos_of_ae_nonneg_of_ae_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_int : Integrable f μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) : 0 < ∫ ω, f ω ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg_of_ae hf_nn) fun heq ↦ ?_
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).1 heq.symm
  have hfalse : ∀ᵐ _ : Ω ∂μ, False := by
    filter_upwards [hzero, hf_pos] with ω h1 h2
    dsimp at h1
    linarith
  exact absurd (ae_iff.1 hfalse) (by simp)

/-- `normalizedSecondMoment μ X` equals the Bochner integral of the rank-one outer products
`rankOneMatrix (normalizeVec (X ω)) (normalizeVec (X ω))`. -/
theorem normalizedSecondMoment_eq_integral_rankOne {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : AEMeasurable X μ) :
    normalizedSecondMoment μ X =
      ∫ ω, rankOneMatrix (normalizeVec (X ω)) (normalizeVec (X ω)) ∂μ := by
  have hint := integrable_rankOne_normalizeVec μ X hX
  ext i j
  let evalIJ : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have heval : ∀ M : Matrix (Fin p) (Fin p) ℝ, evalIJ M = M i j := fun _ ↦ rfl
  have hcomm := evalIJ.integral_comp_comm hint
  rw [heval] at hcomm
  simp only [heval, rankOneMatrix_apply] at hcomm
  rw [normalizedSecondMoment_apply, hcomm]

/-- `normalizedSecondMoment μ X` is symmetric. -/
theorem isSymm_normalizedSecondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℕ} (X : Ω → EuclideanSpace ℝ (Fin p)) :
    (normalizedSecondMoment μ X).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, normalizedSecondMoment_apply, mul_comm]

/-- `normalizedSecondMoment μ X` is positive semidefinite. -/
theorem posSemidef_normalizedSecondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : AEMeasurable X μ) :
    (normalizedSecondMoment μ X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.2 (isSymm_normalizedSecondMoment μ X)) fun x ↦ ?_
  have hint_ij : ∀ i j : Fin p,
      Integrable (fun ω ↦ (normalizeVec (X ω)).ofLp i * (normalizeVec (X ω)).ofLp j) μ :=
    fun i j ↦ by
      simpa [inner_euclideanSpace_single_one] using
        integrable_normalized_inner_prod μ X hX
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hint_sum : ∀ i : Fin p,
      Integrable (fun ω ↦ ∑ j : Fin p, x i * (((normalizeVec (X ω)).ofLp i *
        (normalizeVec (X ω)).ofLp j) * x j)) μ := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hint_ij i j).mul_const (x j)).const_mul (x i)
  have hdot : star x ⬝ᵥ (normalizedSecondMoment μ X *ᵥ x) =
      ∫ ω, (∑ i : Fin p, x i * (normalizeVec (X ω)).ofLp i) ^ 2 ∂μ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, normalizedSecondMoment_apply,
      Finset.mul_sum]
    have hinner : ∀ i : Fin p,
        (∑ j : Fin p, x i * ((∫ ω, (normalizeVec (X ω)).ofLp i *
          (normalizeVec (X ω)).ofLp j ∂μ) * x j)) =
        ∫ ω, ∑ j : Fin p, x i * (((normalizeVec (X ω)).ofLp i *
          (normalizeVec (X ω)).ofLp j) * x j) ∂μ := by
      intro i
      have hterm : ∀ j : Fin p,
          x i * ((∫ ω, (normalizeVec (X ω)).ofLp i * (normalizeVec (X ω)).ofLp j ∂μ) * x j) =
            ∫ ω, x i * (((normalizeVec (X ω)).ofLp i * (normalizeVec (X ω)).ofLp j) * x j) ∂μ :=
        fun j ↦ by rw [← integral_mul_const, ← integral_const_mul]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
      exact (integral_finsetSum Finset.univ fun j _ ↦
        ((hint_ij i j).mul_const (x j)).const_mul (x i)).symm
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i,
      ← integral_finsetSum Finset.univ fun i _ ↦ hint_sum i]
    congr 1; ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdot]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Operator norm of `normalizedSecondMoment μ X` is at most `1` on any probability space. -/
theorem spectralNorm_normalizedSecondMoment_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : AEMeasurable X μ) :
    Matrix.spectralNorm (normalizedSecondMoment μ X) ≤ 1 := by
  rw [Matrix.spectralNorm_eq_l2OpNorm, normalizedSecondMoment_eq_integral_rankOne μ X hX]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ ω, ‖rankOneMatrix (normalizeVec (X ω)) (normalizeVec (X ω))‖ ∂μ
      ≤ ∫ _ω : Ω, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const 1)
          (Eventually.of_forall fun ω ↦ norm_rankOne_normalizeVec_le_one (X ω))
    _ = 1 := by simp

/-- Identically distributed random vectors have identical `normalizedSecondMoment`. -/
theorem normalizedSecondMoment_congr_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin p)}
    (hXY : IdentDistrib X Y μ μ) :
    normalizedSecondMoment μ X = normalizedSecondMoment μ Y := by
  ext i j
  simp only [normalizedSecondMoment_apply]
  exact (hXY.comp (u := fun z : EuclideanSpace ℝ (Fin p) ↦
      (normalizeVec z).ofLp i * (normalizeVec z).ofLp j)
    (((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).measurable.comp measurable_normalizeVec).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp
        measurable_normalizeVec))).integral_eq

/-- Minimum eigenvalue gap `δ_j = min_{k ≠ j} |d_k - d_j|` around index `j : Fin p`
(`0` when `p ≤ 1`). -/
def eigengap {p : ℕ} (d : Fin p → ℝ) (j : Fin p) : ℝ :=
  if h : (Finset.univ.erase j).Nonempty then
    (Finset.univ.erase j).inf' h fun k ↦ |d k - d j|
  else 0

/-- Definitional expansion of `eigengap`. -/
theorem eigengap_def {p : ℕ} (d : Fin p → ℝ) (j : Fin p) :
    eigengap d j =
      if h : (Finset.univ.erase j).Nonempty then
        (Finset.univ.erase j).inf' h fun k ↦ |d k - d j|
      else 0 :=
  (rfl)

/-- `eigengap d j` is always nonnegative. -/
theorem eigengap_nonneg {p : ℕ} (d : Fin p → ℝ) (j : Fin p) : 0 ≤ eigengap d j := by
  rw [eigengap_def]
  split_ifs with h
  · exact (Finset.le_inf'_iff _ _).2 fun k _ ↦ abs_nonneg _
  · exact le_rfl

/-- For every `k ≠ j`, `eigengap d j ≤ |d k - d j|`. -/
theorem eigengap_le_abs_sub {p : ℕ} (d : Fin p → ℝ) {k j : Fin p} (hkj : k ≠ j) :
    eigengap d j ≤ |d k - d j| := by
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩
  have hne : (Finset.univ.erase j).Nonempty := ⟨k, hk⟩
  rw [eigengap_def, dite_eq_left hne]
  exact Finset.inf'_le _ hk

/-- For `2 ≤ p`, if `d` is injective, then `0 < eigengap d j` for every `j : Fin p`. -/
theorem eigengap_pos_of_injective {p : ℕ} (hp : 2 ≤ p) {d : Fin p → ℝ}
    (hd : Function.Injective d) (j : Fin p) : 0 < eigengap d j := by
  have hcard : 0 < (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
  have hne : (Finset.univ.erase j).Nonempty := Finset.card_pos.1 hcard
  rw [eigengap_def, dite_eq_left hne, Finset.lt_inf'_iff]
  intro k hk
  exact abs_pos.2 (sub_ne_zero.2 (hd.ne (Finset.mem_erase.1 hk).1))

/-- For `2 ≤ p`, if `d` is strictly decreasing, then `0 < eigengap d j` for every `j : Fin p`. -/
theorem eigengap_pos_of_strictAnti {p : ℕ} (hp : 2 ≤ p) {d : Fin p → ℝ}
    (hd : StrictAnti d) (j : Fin p) : 0 < eigengap d j :=
  eigengap_pos_of_injective hp hd.injective j

/-- For antitone `d` and an interior index `0 < j.1`, `j.1 + 1 < p`, `eigengap d j` equals
`min (d ⟨j.1 - 1, _⟩ - d j) (d j - d ⟨j.1 + 1, _⟩)`. -/
theorem eigengap_eq_min_adjacent {p : ℕ} {d : Fin p → ℝ} (hd : Antitone d)
    (j : Fin p) (hj0 : 0 < j.1) (hjp : j.1 + 1 < p) :
    eigengap d j =
      min (d ⟨j.1 - 1, by omega⟩ - d j) (d j - d ⟨j.1 + 1, hjp⟩) := by
  let jl : Fin p := ⟨j.1 - 1, by omega⟩
  let jr : Fin p := ⟨j.1 + 1, hjp⟩
  have hjl : jl ≠ j := Fin.ne_of_val_ne (by dsimp [jl]; omega)
  have hjr : jr ≠ j := Fin.ne_of_val_ne (by dsimp [jr]; omega)
  have hle_l : eigengap d j ≤ d jl - d j := by
    have h1 := eigengap_le_abs_sub d hjl
    rwa [abs_of_nonneg (sub_nonneg.2 (hd (Fin.le_def.2 (by dsimp [jl]; omega))))] at h1
  have hle_r : eigengap d j ≤ d j - d jr := by
    have h1 := eigengap_le_abs_sub d hjr
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hd (Fin.le_def.2 (by dsimp [jr]; omega))))]
      at h1
    exact h1
  refine le_antisymm (le_min hle_l hle_r) ?_
  have hne : (Finset.univ.erase j).Nonempty := ⟨jl, Finset.mem_erase.2 ⟨hjl, Finset.mem_univ _⟩⟩
  rw [eigengap_def, dite_eq_left hne, Finset.le_inf'_iff]
  intro k hk
  have hne_k : k.1 ≠ j.1 := Fin.val_ne_of_ne (Finset.mem_erase.1 hk).1
  rcases Nat.lt_or_gt_of_ne hne_k with hlt | hgt
  · have hkl : k ≤ jl := Fin.le_def.2 (by dsimp [jl]; omega)
    rw [abs_of_nonneg (sub_nonneg.2 (hd hlt.le))]
    exact (min_le_left _ _).trans (sub_le_sub_right (hd hkl) _)
  · have hrk : jr ≤ k := Fin.le_def.2 (by dsimp [jr]; omega)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hd hgt.le))]
    exact (min_le_right _ _).trans (sub_le_sub_left (hd hrk) _)

private lemma posSemidef_eigenvalues_nonneg {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (k : Fin p) :
    0 ≤ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
      finrank_euclideanSpace_fin k := by
  let hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  let v := hSymm.eigenvectorBasis finrank_euclideanSpace_fin
  have h1 := hS.2 (Finsupp.equivFunOnFinite.symm (v k).ofLp)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, star_trivial] at h1
  have h1' : 0 ≤ ∑ i : Fin p, ∑ j : Fin p, (v k).ofLp i * S i j * (v k).ofLp j := by
    refine h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp
  have h2 : (∑ i : Fin p, ∑ j : Fin p, (v k).ofLp i * S i j * (v k).ofLp j) =
      hSymm.eigenvalues finrank_euclideanSpace_fin k := by
    have hmv : S *ᵥ (v k).ofLp = (hSymm.eigenvalues finrank_euclideanSpace_fin k) • (v k).ofLp :=
      congrArg WithLp.ofLp (hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin k)
    have hnorm : (v k).ofLp ⬝ᵥ (v k).ofLp = 1 := by
      have hn := congrArg (· ^ 2) (v.orthonormal.1 k)
      simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        one_pow] at hn
      exact hn
    have hdot : (v k).ofLp ⬝ᵥ (S *ᵥ (v k).ofLp) =
        ∑ i : Fin p, ∑ j : Fin p, (v k).ofLp i * S i j * (v k).ofLp j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [← hdot, hmv, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
  linarith

private lemma charFun_map_inner_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℕ} (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : Measurable X)
    (w : EuclideanSpace ℝ (Fin p)) (s : ℝ) :
    MeasureTheory.charFun (μ.map (fun ω ↦ ⟪w, X ω⟫_ℝ)) s =
      MeasureTheory.charFun (μ.map X) (s • w) := by
  have hm : Measurable (fun ω ↦ ⟪w, X ω⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable.comp hX
  rw [MeasureTheory.charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    MeasureTheory.charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
  congr 1; ext ω
  rw [inner_smul_right, real_inner_comm (X ω) w]
  simp [mul_comm]

private lemma map_eq_of_isElliptical_linearMap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : Measurable X)
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ X S)
    (T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (hquad : ∀ t : EuclideanSpace ℝ (Fin p),
      ⟪LinearMap.adjoint T t, S.toEuclideanLin (LinearMap.adjoint T t)⟫_ℝ =
        ⟪t, S.toEuclideanLin t⟫_ℝ) :
    μ.map (T ∘ X) = μ.map X := by
  have hTcont : Continuous T := T.continuous_of_finiteDimensional
  have _ : IsFiniteMeasure (μ.map (T ∘ X)) := Measure.isFiniteMeasure_map μ (T ∘ X)
  have _ : IsFiniteMeasure (μ.map X) := Measure.isFiniteMeasure_map μ X
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [MeasureTheory.charFun_apply,
    integral_map (hTcont.measurable.comp hX).aemeasurable (by fun_prop)]
  have heq : (∫ ω, Complex.exp (↑⟪(T ∘ X) ω, t⟫_ℝ * Complex.I) ∂μ) =
      MeasureTheory.charFun (μ.map X) (LinearMap.adjoint T t) := by
    rw [MeasureTheory.charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
    congr 1; ext ω; rw [Function.comp_apply, LinearMap.adjoint_inner_right]
  rw [heq]
  exact hEll (LinearMap.adjoint T t) t (hquad t)

private lemma coord_ae_zero_of_eigenvalue_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : Measurable X)
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ X S)
    (hS : S.PosSemidef) {k : Fin p}
    (hk : (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
      finrank_euclideanSpace_fin k = 0) :
    ∀ᵐ ω ∂μ, ⟪(Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
      finrank_euclideanSpace_fin k, X ω⟫_ℝ = 0 := by
  let hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  let v := hSymm.eigenvectorBasis finrank_euclideanSpace_fin
  let Zk : Ω → ℝ := fun ω ↦ ⟪v k, X ω⟫_ℝ
  have hZk_meas : Measurable Zk := (continuous_const.inner continuous_id).measurable.comp hX
  have _ : IsFiniteMeasure (μ.map Zk) := Measure.isFiniteMeasure_map μ Zk
  have hchar :
      MeasureTheory.charFun (μ.map Zk) = MeasureTheory.charFun (Measure.dirac (0 : ℝ)) := by
    ext s
    rw [charFun_map_inner_eq μ X hX (v k) s, MeasureTheory.charFun_dirac, inner_zero_left,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have hq : ⟪s • v k, S.toEuclideanLin (s • v k)⟫_ℝ = ⟪(0 : EuclideanSpace ℝ (Fin p)),
        S.toEuclideanLin 0⟫_ℝ := by
      simp [v, map_smul, hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin k, hk]
    rw [hEll (s • v k) 0 hq, MeasureTheory.charFun_zero, probReal_univ, Complex.ofReal_one]
  have hnull : μ {ω | Zk ω ≠ 0} = 0 := by
    rw [show {ω | Zk ω ≠ 0} = Zk ⁻¹' ({0}ᶜ : Set ℝ) from rfl,
      ← Measure.map_apply hZk_meas (measurableSet_singleton (0 : ℝ)).compl,
      Measure.ext_of_charFun hchar,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
    simp
  exact ae_iff.2 (by simpa [Zk] using hnull)

private lemma coord_plane_zero_null {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : Measurable X)
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ X S)
    (hS : S.PosSemidef) {j k : Fin p} (hjk : j ≠ k)
    (hj : 0 < (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
      finrank_euclideanSpace_fin j)
    (hk : 0 < (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
      finrank_euclideanSpace_fin k) :
    μ {ω | ⟪(Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
        finrank_euclideanSpace_fin j, X ω⟫_ℝ = 0 ∧
      ⟪(Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
        finrank_euclideanSpace_fin k, X ω⟫_ℝ ≠ 0} = 0 := by
  let hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  let v := hSymm.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hSymm.eigenvalues finrank_euclideanSpace_fin
  let Zj : Ω → ℝ := fun ω ↦ ⟪v j, X ω⟫_ℝ
  let Zk : Ω → ℝ := fun ω ↦ ⟪v k, X ω⟫_ℝ
  have hZj_meas : Measurable Zj := (continuous_const.inner continuous_id).measurable.comp hX
  have hZk_meas : Measurable Zk := (continuous_const.inner continuous_id).measurable.comp hX
  let w : ℕ → EuclideanSpace ℝ (Fin p) := fun m ↦
    (1 / (Real.sqrt (1 + (m : ℝ) ^ 2) * Real.sqrt (lam j))) • v j +
      ((m : ℝ) / (Real.sqrt (1 + (m : ℝ) ^ 2) * Real.sqrt (lam k))) • v k
  let w₀ : EuclideanSpace ℝ (Fin p) := (1 / Real.sqrt (lam j)) • v j
  have hquad_w : ∀ m : ℕ, ∀ s : ℝ,
      ⟪s • w m, S.toEuclideanLin (s • w m)⟫_ℝ = ⟪s • w₀, S.toEuclideanLin (s • w₀)⟫_ℝ := by
    intro m s
    have hnorm_j : ⟪v j, v j⟫_ℝ = 1 := by simp [v.orthonormal.1 j]
    have hnorm_k : ⟪v k, v k⟫_ℝ = 1 := by simp [v.orthonormal.1 k]
    have h1m : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
    simp only [map_smul, map_add, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, RCLike.conj_to_real, w, w₀]
    rw [hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin j,
      hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin k]
    simp only [inner_smul_right, RCLike.ofReal_real_eq_id, id_eq]
    change s * (1 / (Real.sqrt (1 + (m : ℝ) ^ 2) * Real.sqrt (lam j)) *
        (s * (1 / (Real.sqrt (1 + (m : ℝ) ^ 2) * Real.sqrt (lam j)) * (lam j * ⟪v j, v j⟫_ℝ) +
          (m : ℝ) / (Real.sqrt (1 + (m : ℝ) ^ 2) * Real.sqrt (lam k)) * (lam j * ⟪v k, v j⟫_ℝ))) +
        (m : ℝ) / (Real.sqrt (1 + (m : ℝ) ^ 2) * Real.sqrt (lam k)) *
        (s * (1 / (Real.sqrt (1 + (m : ℝ) ^ 2) * Real.sqrt (lam j)) * (lam k * ⟪v j, v k⟫_ℝ) +
          (m : ℝ) / (Real.sqrt (1 + (m : ℝ) ^ 2) * Real.sqrt (lam k)) * (lam k * ⟪v k, v k⟫_ℝ)))) =
      s * (1 / Real.sqrt (lam j) * (s * (1 / Real.sqrt (lam j) * (lam j * ⟪v j, v j⟫_ℝ))))
    rw [v.orthonormal.2 hjk, v.orthonormal.2 hjk.symm, hnorm_j, hnorm_k]
    dsimp only [lam]
    simp only [mul_zero, zero_add, add_zero]
    field_simp [h1m.ne', hj.ne', hk.ne']
    rw [Real.sq_sqrt h1m.le, Real.sq_sqrt hj.le, Real.sq_sqrt hk.le]
    ring
  have hmeas_E : ∀ m : ℕ, μ {ω | ⟪w m, X ω⟫_ℝ = 0} = μ {ω | Zj ω = 0} := by
    intro m
    have hm1 : Measurable (fun ω ↦ ⟪w m, X ω⟫_ℝ) :=
      (continuous_const.inner continuous_id).measurable.comp hX
    have hm0 : Measurable (fun ω ↦ ⟪w₀, X ω⟫_ℝ) :=
      (continuous_const.inner continuous_id).measurable.comp hX
    have _ := Measure.isFiniteMeasure_map μ (fun ω ↦ ⟪w m, X ω⟫_ℝ)
    have _ := Measure.isFiniteMeasure_map μ (fun ω ↦ ⟪w₀, X ω⟫_ℝ)
    have hmap : μ.map (fun ω ↦ ⟪w m, X ω⟫_ℝ) = μ.map (fun ω ↦ ⟪w₀, X ω⟫_ℝ) :=
      Measure.ext_of_charFun (funext fun s ↦ by
        rw [charFun_map_inner_eq μ X hX (w m) s, charFun_map_inner_eq μ X hX w₀ s]
        exact hEll (s • w m) (s • w₀) (hquad_w m s))
    have h0 : μ {ω | ⟪w m, X ω⟫_ℝ = 0} = μ {ω | ⟪w₀, X ω⟫_ℝ = 0} := by
      rw [show {ω | ⟪w m, X ω⟫_ℝ = 0} = (fun ω ↦ ⟪w m, X ω⟫_ℝ) ⁻¹' ({0} : Set ℝ) from rfl,
        show {ω | ⟪w₀, X ω⟫_ℝ = 0} = (fun ω ↦ ⟪w₀, X ω⟫_ℝ) ⁻¹' ({0} : Set ℝ) from rfl,
        ← Measure.map_apply hm1 (measurableSet_singleton 0),
        ← Measure.map_apply hm0 (measurableSet_singleton 0), hmap]
    refine h0.trans (congrArg μ (Set.ext fun ω ↦ ?_))
    simp only [Set.mem_ofPred_eq, w₀, inner_smul_left, RCLike.conj_to_real, mul_eq_zero,
      one_div, inv_eq_zero, Real.sqrt_eq_zero']
    exact ⟨fun h ↦ h.resolve_left (by linarith), fun h ↦ Or.inr h⟩
  let B : Set Ω := {ω | Zj ω = 0 ∧ Zk ω = 0}
  let A : ℕ → Set Ω := fun m ↦ {ω | ⟪w m, X ω⟫_ℝ = 0} \ B
  have hB_meas : MeasurableSet B :=
    (hZj_meas (measurableSet_singleton 0)).inter (hZk_meas (measurableSet_singleton 0))
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦
    ((continuous_const.inner continuous_id).measurable.comp hX (measurableSet_singleton 0)).diff
      hB_meas
  have hscale : ∀ (m : ℕ) (ω : Ω), ⟪w m, X ω⟫_ℝ = 0 →
      Zj ω / Real.sqrt (lam j) + (m : ℝ) * (Zk ω / Real.sqrt (lam k)) = 0 := by
    intro m ω h
    have hs : (0 : ℝ) < Real.sqrt (1 + (m : ℝ) ^ 2) := Real.sqrt_pos.2 (by positivity)
    simp only [w, inner_add_left, inner_smul_left, RCLike.conj_to_real] at h
    have hmul := congrArg (Real.sqrt (1 + (m : ℝ) ^ 2) * ·) h
    rw [mul_zero] at hmul
    convert hmul using 1
    simp only [Zj, Zk]; field_simp [hs.ne']
  have hA_disj : Pairwise fun m₁ m₂ ↦ Disjoint (A m₁) (A m₂) := by
    intro m₁ m₂ hm
    rw [Set.disjoint_left]
    rintro ω ⟨h1, hnotB⟩ ⟨h2, _⟩
    apply hnotB
    have h1' := hscale m₁ ω h1
    have h2' := hscale m₂ ω h2
    have hdiff : ((m₁ : ℝ) - (m₂ : ℝ)) * (Zk ω / Real.sqrt (lam k)) = 0 := by linarith
    have hm' : (m₁ : ℝ) - (m₂ : ℝ) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hm)
    have hZk0 : Zk ω = 0 :=
      (div_eq_zero_iff.1 ((mul_eq_zero.1 hdiff).resolve_left hm')).resolve_right
        (Real.sqrt_pos.2 hk).ne'
    have hZj0 : Zj ω = 0 := by
      rw [hZk0, zero_div, mul_zero, add_zero] at h1'
      exact (div_eq_zero_iff.1 h1').resolve_right (Real.sqrt_pos.2 hj).ne'
    exact ⟨hZj0, hZk0⟩
  have hB_sub : ∀ m : ℕ, B ⊆ {ω | ⟪w m, X ω⟫_ℝ = 0} := by
    rintro m ω ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, w, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    dsimp only [Zj, Zk] at h1 h2
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  have hA_real : ∀ m : ℕ, μ.real (A m) = μ.real {ω | Zj ω = 0} - μ.real B := fun m ↦ by
    have hE : μ.real {ω | ⟪w m, X ω⟫_ℝ = 0} = μ.real {ω | Zj ω = 0} := by
      simp [Measure.real_def, hmeas_E m]
    dsimp only [A]
    rw [Measure.real_def, measure_sdiff (hB_sub m) hB_meas.nullMeasurableSet (measure_ne_top μ _),
      ENNReal.toReal_sub_of_le (measure_mono (hB_sub m)) (measure_ne_top μ _),
      ← Measure.real_def, ← Measure.real_def, hE]
  have hle_one : ∀ N : ℕ, (N : ℝ) * (μ.real {ω | Zj ω = 0} - μ.real B) ≤ 1 := fun N ↦ by
    have hsum := measureReal_biUnion_finset (μ := μ) (s := Finset.range N)
      (fun m₁ _ m₂ _ h ↦ hA_disj h) (fun m _ ↦ hA_meas m)
    calc (N : ℝ) * (μ.real {ω | Zj ω = 0} - μ.real B)
        = ∑ m ∈ Finset.range N, μ.real (A m) := by
          rw [Finset.sum_congr rfl fun m _ ↦ hA_real m, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ = μ.real (⋃ m ∈ Finset.range N, A m) := hsum.symm
      _ ≤ 1 := measureReal_le_one
  have hB_eq : μ.real B = μ.real {ω | Zj ω = 0} := by
    refine le_antisymm (measureReal_mono fun _ h ↦ h.1) ?_
    by_contra hlt; push Not at hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ.real {ω | Zj ω = 0} - μ.real B))
    have h1 : 1 < (N : ℝ) * (μ.real {ω | Zj ω = 0} - μ.real B) := (div_lt_iff₀ (by linarith)).1 hN
    linarith [hle_one N]
  have htarget : {ω | Zj ω = 0 ∧ Zk ω ≠ 0} = {ω | Zj ω = 0} \ B := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, B]; tauto
  have hB_sub_j : B ⊆ {ω | Zj ω = 0} := fun _ h ↦ h.1
  change μ {ω | Zj ω = 0 ∧ Zk ω ≠ 0} = 0
  rw [htarget, measure_sdiff hB_sub_j hB_meas.nullMeasurableSet (measure_ne_top μ _),
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).1 hB_eq, tsub_self]

private lemma coord_ae_ne_zero_of_eigenvalue_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : Measurable X)
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ X S)
    (hX0 : μ {ω | X ω = 0} = 0) (hS : S.PosSemidef) {j : Fin p}
    (hj : 0 < (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
      finrank_euclideanSpace_fin j) :
    ∀ᵐ ω ∂μ, ⟪(Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
      finrank_euclideanSpace_fin j, X ω⟫_ℝ ≠ 0 := by
  let hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  let v := hSymm.eigenvectorBasis finrank_euclideanSpace_fin
  have hk_null : ∀ k : Fin p, μ {ω | ⟪v j, X ω⟫_ℝ = 0 ∧ ⟪v k, X ω⟫_ℝ ≠ 0} = 0 := by
    intro k
    by_cases hjk : j = k
    · subst hjk; simp
    · rcases lt_or_eq_of_le (posSemidef_eigenvalues_nonneg hS k) with hk | hk
      · exact coord_plane_zero_null μ X hX hEll hS hjk hj hk
      · exact measure_mono_null (fun _ h ↦ h.2)
          (ae_iff.1 (coord_ae_zero_of_eigenvalue_zero μ X hX hEll hS hk.symm))
  have hsub : {ω | ⟪v j, X ω⟫_ℝ = 0} ⊆
      {ω | X ω = 0} ∪ ⋃ k : Fin p, {ω | ⟪v j, X ω⟫_ℝ = 0 ∧ ⟪v k, X ω⟫_ℝ ≠ 0} := by
    intro ω hω
    by_cases hXω : X ω = 0
    · exact Or.inl hXω
    · right
      obtain ⟨k, hk⟩ : ∃ k : Fin p, ⟪v k, X ω⟫_ℝ ≠ 0 := by
        by_contra hall; push Not at hall; apply hXω
        rw [← v.sum_repr' (X ω)]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
      exact Set.mem_iUnion.2 ⟨k, hω, hk⟩
  have hunion : μ ({ω | X ω = 0} ∪
      ⋃ k : Fin p, {ω | ⟪v j, X ω⟫_ℝ = 0 ∧ ⟪v k, X ω⟫_ℝ ≠ 0}) = 0 :=
    le_antisymm ((measure_union_le _ _).trans
      (by rw [hX0, zero_add]; exact (measure_iUnion_le _).trans (by simp [hk_null]))) bot_le
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hunion
  simp only [Set.mem_ofPred_eq, Classical.not_not] at hω
  exact hsub hω

private lemma coord_swap_symmetrize_alg (lamJ lamK yJ yK D : ℝ) :
    (lamJ * yJ ^ 2 - lamK * yK ^ 2) * (lamJ * yK ^ 2 + lamK * yJ ^ 2 + D) +
      (lamJ * yK ^ 2 - lamK * yJ ^ 2) * (lamJ * yJ ^ 2 + lamK * yK ^ 2 + D) =
      2 * (lamJ ^ 2 - lamK ^ 2) * yJ ^ 2 * yK ^ 2 + (lamJ - lamK) * (yJ ^ 2 + yK ^ 2) * D := by
  ring

private lemma norm_sq_eq_add_erase_erase {p : ℕ}
    (v : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)))
    {j k : Fin p} (hjk : j ≠ k) (u : EuclideanSpace ℝ (Fin p)) :
    ‖u‖ ^ 2 = ⟪v j, u⟫_ℝ ^ 2 + ⟪v k, u⟫_ℝ ^ 2 +
      ∑ i ∈ (Finset.univ.erase j).erase k, ⟪v i, u⟫_ℝ ^ 2 := by
  have hparseval : ∑ i : Fin p, ⟪v i, u⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using v.sum_sq_norm_inner_right u
  rw [← hparseval]
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.add_sum_erase _ (fun a ↦ ⟪v a, u⟫_ℝ ^ 2) (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun a ↦ ⟪v a, u⟫_ℝ ^ 2) hk_mem]
  ring

/-- **Normalized Second-Moment Theorem for Elliptical Distributions**:
if `X` is elliptical with positive-semidefinite scatter matrix `S` having strictly decreasing
eigenvalues and `μ {ω | X ω = 0} = 0`, then `S₀ = normalizedSecondMoment μ X` is positive
semidefinite and symmetric, is diagonalized by the ordered eigenbasis `v` of `S`, has strictly
decreasing eigenvalues `d_j = ⟪v j, S₀.toEuclideanLin (v j)⟫_ℝ`, and satisfies `0 < eigengap d j`
for all `j : Fin p` whenever `2 ≤ p`. -/
theorem elliptical_normalized_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hX : Measurable X)
    {S : Matrix (Fin p) (Fin p) ℝ} (hEll : IsElliptical μ X S)
    (hX0 : μ {ω | X ω = 0} = 0) (hS : S.PosSemidef)
    (hStrict : StrictAnti
      (((Matrix.isSymmetric_toEuclideanLin_iff (A := S)).2 hS.isHermitian).eigenvalues
        finrank_euclideanSpace_fin)) :
    let v := ((Matrix.isSymmetric_toEuclideanLin_iff (A := S)).2 hS.isHermitian).eigenvectorBasis
      finrank_euclideanSpace_fin
    let S₀ := normalizedSecondMoment μ X
    let d := fun j : Fin p ↦ ⟪v j, S₀.toEuclideanLin (v j)⟫_ℝ
    S₀.PosSemidef ∧ S₀.IsSymm ∧
      (∀ j : Fin p, S₀.toEuclideanLin (v j) = d j • v j) ∧
      StrictAnti d ∧
      (2 ≤ p → ∀ j : Fin p, 0 < eigengap d j) := by
  let hSymm := (Matrix.isSymmetric_toEuclideanLin_iff (A := S)).2 hS.isHermitian
  intro v S₀ d
  have hS₀_psd : S₀.PosSemidef := posSemidef_normalizedSecondMoment μ X hX.aemeasurable
  have hS₀_symm : S₀.IsSymm := isSymm_normalizedSecondMoment μ X
  have hinner_eq : ∀ j k : Fin p,
      ⟪v j, S₀.toEuclideanLin (v k)⟫_ℝ =
        ∫ ω, ⟪v j, normalizeVec (X ω)⟫_ℝ * ⟪v k, normalizeVec (X ω)⟫_ℝ ∂μ := by
    intro j k
    have hint : ∀ a b : Fin p,
        Integrable (fun ω ↦ (normalizeVec (X ω)).ofLp a * (normalizeVec (X ω)).ofLp b) μ :=
      fun a b ↦ by
        simpa [inner_euclideanSpace_single_one] using
          integrable_normalized_inner_prod μ X hX.aemeasurable
            (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))
    have hint_sum : ∀ a : Fin p,
        Integrable (fun ω ↦ (∑ b : Fin p, ((normalizeVec (X ω)).ofLp a *
          (normalizeVec (X ω)).ofLp b) * (v k).ofLp b) * (v j).ofLp a) μ := fun a ↦
      (integrable_finsetSum Finset.univ fun b _ ↦
        (hint a b).mul_const ((v k).ofLp b)).mul_const ((v j).ofLp a)
    dsimp only [S₀]
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, normalizedSecondMoment_apply, RCLike.inner_apply, conj_trivial]
    have hinner_b : ∀ a : Fin p,
        (∑ b : Fin p, (∫ ω, (normalizeVec (X ω)).ofLp a *
          (normalizeVec (X ω)).ofLp b ∂μ) * (v k).ofLp b) * (v j).ofLp a =
        ∫ ω, (∑ b : Fin p, ((normalizeVec (X ω)).ofLp a *
          (normalizeVec (X ω)).ofLp b) * (v k).ofLp b) * (v j).ofLp a ∂μ := by
      intro a
      have hterm : ∀ b : Fin p,
          (∫ ω, (normalizeVec (X ω)).ofLp a * (normalizeVec (X ω)).ofLp b ∂μ) * (v k).ofLp b =
            ∫ ω, ((normalizeVec (X ω)).ofLp a * (normalizeVec (X ω)).ofLp b) * (v k).ofLp b ∂μ :=
        fun b ↦ (integral_mul_const _ _).symm
      rw [Finset.sum_congr rfl fun b _ ↦ hterm b,
        ← integral_finsetSum Finset.univ fun b _ ↦ (hint a b).mul_const ((v k).ofLp b),
        ← integral_mul_const]
    rw [Finset.sum_congr rfl fun a _ ↦ hinner_b a,
      ← integral_finsetSum Finset.univ fun a _ ↦ hint_sum a]
    congr 1; ext ω
    calc (∑ a : Fin p, (∑ b : Fin p,
            ((normalizeVec (X ω)).ofLp a * (normalizeVec (X ω)).ofLp b) * (v k).ofLp b) *
          (v j).ofLp a)
        = ∑ a : Fin p, ∑ b : Fin p,
            (normalizeVec (X ω)).ofLp a * (v j).ofLp a *
              ((normalizeVec (X ω)).ofLp b * (v k).ofLp b) :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.sum_mul (s := Finset.univ) (R := ℝ)]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ a : Fin p, (normalizeVec (X ω)).ofLp a * (v j).ofLp a *
            ∑ b : Fin p, (normalizeVec (X ω)).ofLp b * (v k).ofLp b :=
          Finset.sum_congr rfl fun a _ ↦
            (Finset.mul_sum (s := Finset.univ) (R := ℝ)
              (fun b : Fin p ↦ (normalizeVec (X ω)).ofLp b * (v k).ofLp b)
              ((normalizeVec (X ω)).ofLp a * (v j).ofLp a)).symm
      _ = (∑ a : Fin p, (normalizeVec (X ω)).ofLp a * (v j).ofLp a) *
            ∑ b : Fin p, (normalizeVec (X ω)).ofLp b * (v k).ofLp b :=
          (Finset.sum_mul (s := Finset.univ) (R := ℝ)
            (fun a : Fin p ↦ (normalizeVec (X ω)).ofLp a * (v j).ofLp a)
            (∑ b : Fin p, (normalizeVec (X ω)).ofLp b * (v k).ofLp b)).symm
  have hoff : ∀ j k : Fin p, j ≠ k → ⟪v j, S₀.toEuclideanLin (v k)⟫_ℝ = 0 := by
    intro j k hjk
    let Rj : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
      { toFun := fun x ↦ x - (2 * ⟪v j, x⟫_ℝ) • v j
        map_add' := fun x y ↦ by rw [inner_add_right]; module
        map_smul' := fun c x ↦ by rw [inner_smul_right]; simp only [RingHom.id_apply]; module }
    have hRj_symm : Rj.IsSymmetric := fun x y ↦ by
      simp only [Rj, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [real_inner_comm y (v j), real_inner_comm x (v j)]; ring
    have hjj : ⟪v j, v j⟫_ℝ = 1 := by simp [v.orthonormal.1 j]
    have hRj_quad : ∀ t : EuclideanSpace ℝ (Fin p),
        ⟪LinearMap.adjoint Rj t, S.toEuclideanLin (LinearMap.adjoint Rj t)⟫_ℝ =
          ⟪t, S.toEuclideanLin t⟫_ℝ := by
      intro t
      rw [hRj_symm.adjoint_eq]
      simp only [Rj, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hsymm_t : ⟪v j, S.toEuclideanLin t⟫_ℝ = ⟪t, S.toEuclideanLin (v j)⟫_ℝ :=
        ((Matrix.isSymmetric_toEuclideanLin_iff.2 hS.isHermitian) (v j) t).symm.trans
          (real_inner_comm _ _)
      rw [hsymm_t, hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin j]
      simp only [inner_smul_right, RCLike.ofReal_real_eq_id, id_eq]
      dsimp only [v]
      rw [hjj, real_inner_comm t]
      ring
    have hmap_Rj : μ.map (Rj ∘ X) = μ.map X :=
      map_eq_of_isElliptical_linearMap μ X hX hEll Rj hRj_quad
    have hnorm_Rj : ∀ x : EuclideanSpace ℝ (Fin p), ‖Rj x‖ = ‖x‖ := fun x ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
        simp only [← real_inner_self_eq_norm_sq, Rj, LinearMap.coe_mk, AddHom.coe_mk,
          inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        rw [hjj, real_inner_comm x (v j)]; ring)
    let f : EuclideanSpace ℝ (Fin p) → ℝ :=
      fun x ↦ ⟪v j, normalizeVec x⟫_ℝ * ⟪v k, normalizeVec x⟫_ℝ
    have hf_meas : Measurable f :=
      ((continuous_const.inner continuous_id).measurable.comp measurable_normalizeVec).mul
        ((continuous_const.inner continuous_id).measurable.comp measurable_normalizeVec)
    have hf_Rj : ∀ x : EuclideanSpace ℝ (Fin p), f (Rj x) = -f x := fun x ↦ by
      have hnv : normalizeVec (Rj x) = Rj (normalizeVec x) := by
        rw [normalizeVec_def, normalizeVec_def, hnorm_Rj, map_smul]
      dsimp only [f]
      rw [hnv]
      simp only [Rj, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, inner_smul_right]
      rw [hjj, v.orthonormal.2 hjk.symm]; ring
    have hint_eq : ∫ ω, f (Rj (X ω)) ∂μ = ∫ ω, f (X ω) ∂μ := by
      change ∫ ω, f ((Rj ∘ X) ω) ∂μ = ∫ ω, f (X ω) ∂μ
      rw [← integral_map (Rj.continuous_of_finiteDimensional.measurable.comp hX).aemeasurable
        hf_meas.aestronglyMeasurable, hmap_Rj, integral_map hX.aemeasurable
        hf_meas.aestronglyMeasurable]
    have hneg_eq : -(∫ ω, f (X ω) ∂μ) = ∫ ω, f (X ω) ∂μ := by
      simpa [hf_Rj, integral_neg] using hint_eq
    rw [hinner_eq j k]; linarith
  have hdiag : ∀ j : Fin p, S₀.toEuclideanLin (v j) = d j • v j := fun j ↦ by
    rw [← v.sum_repr' (S₀.toEuclideanLin (v j))]
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ j)))
    rw [hoff k j hkj, zero_smul]
  have hd_strict : StrictAnti d := by
    intro j k hjk
    let lam := hSymm.eigenvalues finrank_euclideanSpace_fin
    have hj_pos : 0 < lam j := lt_of_le_of_lt (posSemidef_eigenvalues_nonneg hS k) (hStrict hjk)
    have hZj_ae : ∀ᵐ ω ∂μ, ⟪v j, X ω⟫_ℝ ≠ 0 :=
      coord_ae_ne_zero_of_eigenvalue_pos μ X hX hEll hX0 hS hj_pos
    have hX0_ae : ∀ᵐ ω ∂μ, X ω ≠ 0 := ae_iff.2 (by simpa using hX0)
    rcases lt_or_eq_of_le (posSemidef_eigenvalues_nonneg hS k) with hk_pos | hk_zero
    · have hZk_ae : ∀ᵐ ω ∂μ, ⟪v k, X ω⟫_ℝ ≠ 0 :=
        coord_ae_ne_zero_of_eigenvalue_pos μ X hX hEll hX0 hS hk_pos
      let cj : ℝ := Real.sqrt (lam j / lam k)
      let ck : ℝ := Real.sqrt (lam k / lam j)
      have hcj_pos : 0 < cj := Real.sqrt_pos.2 (div_pos hj_pos hk_pos)
      have hck_pos : 0 < ck := Real.sqrt_pos.2 (div_pos hk_pos hj_pos)
      let T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
        { toFun := fun x ↦ x + (cj * ⟪v k, x⟫_ℝ - ⟪v j, x⟫_ℝ) • v j +
            (ck * ⟪v j, x⟫_ℝ - ⟪v k, x⟫_ℝ) • v k
          map_add' := fun x y ↦ by rw [inner_add_right, inner_add_right]; module
          map_smul' := fun r x ↦ by
            rw [inner_smul_right, inner_smul_right]; simp only [RingHom.id_apply]; module }
      have hjj : ⟪v j, v j⟫_ℝ = 1 := by simp [v.orthonormal.1 j]
      have hkk : ⟪v k, v k⟫_ℝ = 1 := by simp [v.orthonormal.1 k]
      have hT_inner : ∀ x : EuclideanSpace ℝ (Fin p),
          ⟪v j, T x⟫_ℝ = cj * ⟪v k, x⟫_ℝ ∧
          ⟪v k, T x⟫_ℝ = ck * ⟪v j, x⟫_ℝ ∧
          ∀ i : Fin p, i ≠ j → i ≠ k → ⟪v i, T x⟫_ℝ = ⟪v i, x⟫_ℝ := fun x ↦
        ⟨by simp only [T, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, inner_smul_right]
            rw [hjj, v.orthonormal.2 hjk.ne]; ring,
         by simp only [T, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, inner_smul_right]
            rw [v.orthonormal.2 hjk.ne', hkk]; ring,
         fun i hij hik ↦ by simp only [T, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
            inner_smul_right, v.orthonormal.2 hij, v.orthonormal.2 hik, mul_zero, add_zero]⟩
      have hTv_j : T (v j) = ck • v k := by
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hjj, v.orthonormal.2 hjk.ne']
        module
      have hTv_k : T (v k) = cj • v j := by
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hkk, v.orthonormal.2 hjk.ne]
        module
      have hTv_i : ∀ i : Fin p, i ≠ j → i ≠ k → T (v i) = v i := fun i hij hik ↦ by
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, v.orthonormal.2 hij.symm,
          v.orthonormal.2 hik.symm]
        module
      have hT_adj : ∀ t : EuclideanSpace ℝ (Fin p),
          ⟪v j, LinearMap.adjoint T t⟫_ℝ = ck * ⟪v k, t⟫_ℝ ∧
          ⟪v k, LinearMap.adjoint T t⟫_ℝ = cj * ⟪v j, t⟫_ℝ ∧
          ∀ i : Fin p, i ≠ j → i ≠ k → ⟪v i, LinearMap.adjoint T t⟫_ℝ = ⟪v i, t⟫_ℝ := fun t ↦
        ⟨by rw [LinearMap.adjoint_inner_right, hTv_j, inner_smul_left, RCLike.conj_to_real],
         by rw [LinearMap.adjoint_inner_right, hTv_k, inner_smul_left, RCLike.conj_to_real],
         fun i hij hik ↦ by rw [LinearMap.adjoint_inner_right, hTv_i i hij hik]⟩
      have hquad_T : ∀ t : EuclideanSpace ℝ (Fin p),
          ⟪LinearMap.adjoint T t, S.toEuclideanLin (LinearMap.adjoint T t)⟫_ℝ =
            ⟪t, S.toEuclideanLin t⟫_ℝ := by
        intro t
        have hexpand : ∀ u : EuclideanSpace ℝ (Fin p),
            ⟪u, S.toEuclideanLin u⟫_ℝ = ∑ i : Fin p, lam i * ⟪v i, u⟫_ℝ ^ 2 := by
          intro u
          conv_lhs => rw [← v.sum_repr' u]
          simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single a
            (fun b _ hba ↦ by
              rw [hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin a, inner_smul_right]
              change ⟪v b, u⟫_ℝ * (↑(lam a) * ⟪v b, v a⟫_ℝ) = 0
              rw [v.orthonormal.2 hba]; simp)
            (fun h ↦ False.elim (h (Finset.mem_univ a)))]
          have haa : ⟪v a, v a⟫_ℝ = 1 := by simp [v.orthonormal.1 a]
          rw [hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin a, inner_smul_right]
          change ⟪v a, u⟫_ℝ * (⟪v a, u⟫_ℝ * (↑(lam a) * ⟪v a, v a⟫_ℝ)) = lam a * ⟪v a, u⟫_ℝ ^ 2
          rw [haa]; ring
        rw [hexpand (LinearMap.adjoint T t), hexpand t]
        have hsplit : ∀ f : Fin p → ℝ,
            ∑ i : Fin p, f i = f j + f k + ∑ i ∈ (Finset.univ.erase j).erase k, f i := fun f ↦ by
          have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hjk.ne', Finset.mem_univ k⟩
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ j), ← Finset.add_sum_erase _ f hk_mem]
          ring
        rw [hsplit, hsplit]
        obtain ⟨hj_adj, hk_adj, hi_adj⟩ := hT_adj t
        have htail : ∑ i ∈ (Finset.univ.erase j).erase k,
            lam i * ⟪v i, LinearMap.adjoint T t⟫_ℝ ^ 2 =
            ∑ i ∈ (Finset.univ.erase j).erase k, lam i * ⟪v i, t⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_erase, Finset.mem_erase] at hi; rw [hi_adj i hi.2.1 hi.1]
        rw [htail, hj_adj, hk_adj, mul_pow, mul_pow, Real.sq_sqrt (div_pos hj_pos hk_pos).le,
          Real.sq_sqrt (div_pos hk_pos hj_pos).le]
        field_simp [hj_pos.ne', hk_pos.ne']; ring
      have hmap_T : μ.map (T ∘ X) = μ.map X :=
        map_eq_of_isElliptical_linearMap μ X hX hEll T hquad_T
      let g : EuclideanSpace ℝ (Fin p) → ℝ :=
        fun x ↦ ⟪v j, normalizeVec x⟫_ℝ ^ 2 - ⟪v k, normalizeVec x⟫_ℝ ^ 2
      have hg_meas : Measurable g :=
        (((continuous_const.inner continuous_id).measurable.comp
          measurable_normalizeVec).pow_const 2).sub
          (((continuous_const.inner continuous_id).measurable.comp
            measurable_normalizeVec).pow_const 2)
      have hg_int : Integrable (fun ω ↦ g (X ω)) μ :=
        ((integrable_normalized_inner_prod μ X hX.aemeasurable (v j) (v j)).sub
          (integrable_normalized_inner_prod μ X hX.aemeasurable (v k) (v k))).congr
          (Eventually.of_forall fun ω ↦ by simp [g, sq])
      have hgT_int : Integrable (fun ω ↦ g (T (X ω))) μ :=
        ((integrable_normalized_inner_prod μ (T ∘ X)
          (T.continuous_of_finiteDimensional.measurable.comp hX).aemeasurable (v j) (v j)).sub
          (integrable_normalized_inner_prod μ (T ∘ X)
            (T.continuous_of_finiteDimensional.measurable.comp hX).aemeasurable (v k) (v k))).congr
          (Eventually.of_forall fun ω ↦ by simp [g, sq])
      have hdiff_eq : 2 * (d j - d k) = ∫ ω, (g (X ω) + g (T (X ω))) ∂μ := by
        have hint_T : ∫ ω, g (T (X ω)) ∂μ = ∫ ω, g (X ω) ∂μ := by
          change ∫ ω, g ((T ∘ X) ω) ∂μ = ∫ ω, g (X ω) ∂μ
          rw [← integral_map (T.continuous_of_finiteDimensional.measurable.comp hX).aemeasurable
            hg_meas.aestronglyMeasurable, hmap_T, integral_map hX.aemeasurable
            hg_meas.aestronglyMeasurable]
        have hg_sub : ∫ ω, g (X ω) ∂μ = d j - d k := by
          rw [integral_sub
            (by simpa [sq] using integrable_normalized_inner_prod μ X hX.aemeasurable (v j) (v j))
            (by simpa [sq] using integrable_normalized_inner_prod μ X hX.aemeasurable (v k) (v k))]
          simp [d, hinner_eq, sq]
        rw [integral_add hg_int hgT_int, hint_T, hg_sub, two_mul]
      have hsymm_formula : ∀ x : EuclideanSpace ℝ (Fin p), x ≠ 0 →
          let yJ := ⟪v j, x⟫_ℝ / Real.sqrt (lam j)
          let yK := ⟪v k, x⟫_ℝ / Real.sqrt (lam k)
          let D := ∑ i ∈ (Finset.univ.erase j).erase k, ⟪v i, x⟫_ℝ ^ 2
          g x + g (T x) =
            (2 * (lam j ^ 2 - lam k ^ 2) * yJ ^ 2 * yK ^ 2 +
              (lam j - lam k) * (yJ ^ 2 + yK ^ 2) * D) / (‖x‖ ^ 2 * ‖T x‖ ^ 2) := by
        intro x hx yJ yK D
        obtain ⟨h1, h2, h3⟩ := hT_inner x
        have hTx_ne : T x ≠ 0 := by
          intro hTx0; apply hx; rw [← v.sum_repr' x]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp only [hTx0, inner_zero_right] at h1 h2 h3
          by_cases hij : i = j
          · subst hij; simp [(mul_eq_zero.1 h2.symm).resolve_left hck_pos.ne']
          · by_cases hik : i = k
            · subst hik; simp [(mul_eq_zero.1 h1.symm).resolve_left hcj_pos.ne']
            · simp [h3 i hij hik]
        have hzj : ⟪v j, x⟫_ℝ ^ 2 = lam j * yJ ^ 2 := by
          dsimp [yJ]; rw [div_pow, Real.sq_sqrt hj_pos.le]; field_simp [hj_pos.ne']
        have hzk : ⟪v k, x⟫_ℝ ^ 2 = lam k * yK ^ 2 := by
          dsimp [yK, lam]; rw [div_pow, Real.sq_sqrt hk_pos.le]; field_simp [hk_pos.ne']
        have hTzj : ⟪v j, T x⟫_ℝ ^ 2 = lam j * yK ^ 2 := by
          rw [h1]; dsimp [cj, yK, lam]
          rw [mul_pow, div_pow, Real.sq_sqrt (div_pos hj_pos hk_pos).le, Real.sq_sqrt hk_pos.le]
          field_simp [hk_pos.ne']; ring
        have hTzk : ⟪v k, T x⟫_ℝ ^ 2 = lam k * yJ ^ 2 := by
          rw [h2]; dsimp [ck, yJ, lam]
          rw [mul_pow, div_pow, Real.sq_sqrt (div_pos hk_pos hj_pos).le, Real.sq_sqrt hj_pos.le]
          field_simp [hj_pos.ne']
        have hTD : ∑ i ∈ (Finset.univ.erase j).erase k, ⟪v i, T x⟫_ℝ ^ 2 = D :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_erase, Finset.mem_erase] at hi; rw [h3 i hi.2.1 hi.1]
        have hx_sq : ‖x‖ ^ 2 = lam j * yJ ^ 2 + lam k * yK ^ 2 + D := by
          rw [norm_sq_eq_add_erase_erase v hjk.ne x, hzj, hzk]
        have hTx_sq : ‖T x‖ ^ 2 = lam j * yK ^ 2 + lam k * yJ ^ 2 + D := by
          rw [norm_sq_eq_add_erase_erase v hjk.ne (T x), hTzj, hTzk, hTD]
        have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
        have hTx2_pos : 0 < ‖T x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hTx_ne)
        have hgx : g x = (⟪v j, x⟫_ℝ ^ 2 - ⟪v k, x⟫_ℝ ^ 2) / ‖x‖ ^ 2 := by
          simp only [g, normalizeVec_def, inner_smul_right]; ring
        have hgTx : g (T x) = (⟪v j, T x⟫_ℝ ^ 2 - ⟪v k, T x⟫_ℝ ^ 2) / ‖T x‖ ^ 2 := by
          simp only [g, normalizeVec_def, inner_smul_right]; ring
        rw [hgx, hgTx, div_add_div _ _ hx2_pos.ne' hTx2_pos.ne', hzj, hzk, hTzj, hTzk,
          hx_sq, hTx_sq]
        congr 1
        linarith [coord_swap_symmetrize_alg (lam j) (lam k) yJ yK D]
      have hlam_gt : lam k < lam j := hStrict hjk
      have hae_nonneg : 0 ≤ᵐ[μ] (fun ω ↦ g (X ω) + g (T (X ω))) :=
        Eventually.of_forall fun ω ↦ by
          dsimp only
          by_cases hx : X ω = 0
          · simp [g, hx]
          · rw [hsymm_formula (X ω) hx]
            have hD : 0 ≤ ∑ i ∈ (Finset.univ.erase j).erase k, ⟪v i, X ω⟫_ℝ ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            have hsq_diff : 0 < lam j ^ 2 - lam k ^ 2 := by nlinarith
            positivity
      have hae_pos : ∀ᵐ ω ∂μ, 0 < g (X ω) + g (T (X ω)) := by
        filter_upwards [hX0_ae, hZj_ae, hZk_ae] with ω hx hzj hzk
        rw [hsymm_formula (X ω) hx]
        have hyJ : 0 < (⟪v j, X ω⟫_ℝ / Real.sqrt (lam j)) ^ 2 :=
          sq_pos_of_ne_zero (div_ne_zero hzj (Real.sqrt_pos.2 hj_pos).ne')
        have hyK : 0 < (⟪v k, X ω⟫_ℝ / Real.sqrt (lam k)) ^ 2 :=
          sq_pos_of_ne_zero (div_ne_zero hzk (Real.sqrt_pos.2 hk_pos).ne')
        have hD : 0 ≤ ∑ i ∈ (Finset.univ.erase j).erase k, ⟪v i, X ω⟫_ℝ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hsq_diff : 0 < lam j ^ 2 - lam k ^ 2 := by nlinarith
        have hTx_ne : T (X ω) ≠ 0 := fun hTx0 ↦ by
          obtain ⟨h1, _, _⟩ := hT_inner (X ω)
          rw [hTx0, inner_zero_right] at h1
          exact hzk ((mul_eq_zero.1 h1.symm).resolve_left hcj_pos.ne')
        have ht1 : 0 < 2 * (lam j ^ 2 - lam k ^ 2) *
            (⟪v j, X ω⟫_ℝ / Real.sqrt (lam j)) ^ 2 *
            (⟪v k, X ω⟫_ℝ / Real.sqrt (lam k)) ^ 2 := by positivity
        have ht2 : 0 ≤ (lam j - lam k) * ((⟪v j, X ω⟫_ℝ / Real.sqrt (lam j)) ^ 2 +
            (⟪v k, X ω⟫_ℝ / Real.sqrt (lam k)) ^ 2) *
            ∑ i ∈ (Finset.univ.erase j).erase k, ⟪v i, X ω⟫_ℝ ^ 2 := by positivity
        exact div_pos (by linarith)
          (mul_pos (sq_pos_of_pos (norm_pos_iff.2 hx)) (sq_pos_of_pos (norm_pos_iff.2 hTx_ne)))
      have hint_pos := integral_pos_of_ae_nonneg_of_ae_pos μ (hg_int.add hgT_int) hae_nonneg hae_pos
      dsimp only [Pi.add_apply] at hint_pos
      rw [← hdiff_eq] at hint_pos
      linarith
    · have hZk_ae : ∀ᵐ ω ∂μ, ⟪v k, X ω⟫_ℝ = 0 :=
        coord_ae_zero_of_eigenvalue_zero μ X hX hEll hS hk_zero.symm
      have hdk0 : d k = 0 := by
        dsimp only [d]; rw [hinner_eq k k]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hZk_ae] with ω hzk
        simp [normalizeVec_def, inner_smul_right, hzk]
      have hdj_pos : 0 < d j := by
        dsimp only [d]; rw [hinner_eq j j]
        refine integral_pos_of_ae_nonneg_of_ae_pos μ
          (integrable_normalized_inner_prod μ X hX.aemeasurable (v j) (v j))
          (Eventually.of_forall fun ω ↦ mul_self_nonneg _) ?_
        filter_upwards [hX0_ae, hZj_ae] with ω hx hzj
        simp only [normalizeVec_def, inner_smul_right]
        exact mul_self_pos.2 (mul_ne_zero (inv_ne_zero (norm_pos_iff.2 hx).ne') hzj)
      linarith
  exact ⟨hS₀_psd, hS₀_symm, hdiag, hd_strict, fun hp j ↦ eigengap_pos_of_strictAnti hp hd_strict j⟩

end EllipticalDistribution

/-! ### 2. Deterministic Eigenbasis and Singular Vector Perturbation Bounds -/

section PerturbationBridge

private lemma min_norm_sub_add_le_of_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    min ‖u - w‖ ‖u + w‖ ≤ √2 * √(1 - ⟪w, u⟫_ℝ ^ 2) := by
  have hsub_sq : ‖u - w‖ ^ 2 = 2 - 2 * ⟪w, u⟫_ℝ := by
    rw [norm_sub_sq_real, hu, hw, real_inner_comm u w]; ring
  have hadd_sq : ‖u + w‖ ^ 2 = 2 + 2 * ⟪w, u⟫_ℝ := by
    rw [norm_add_sq_real, hu, hw, real_inner_comm u w]; ring
  have hmin_sq : (min ‖u - w‖ ‖u + w‖) ^ 2 = 2 * (1 - |⟪w, u⟫_ℝ|) := by
    rcases le_total 0 ⟪w, u⟫_ℝ with hpos | hneg
    · rw [min_eq_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)), hsub_sq,
        abs_of_nonneg hpos]; ring
    · rw [min_eq_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)), hadd_sq,
        abs_of_nonpos hneg]; ring
  have habs_le : |⟪w, u⟫_ℝ| ≤ 1 := by simpa [hw, hu] using abs_real_inner_le_norm w u
  have hsq_le : 1 - |⟪w, u⟫_ℝ| ≤ 1 - ⟪w, u⟫_ℝ ^ 2 := by
    rw [← sq_abs ⟪w, u⟫_ℝ]; nlinarith [abs_nonneg ⟪w, u⟫_ℝ]
  have hnonneg : 0 ≤ 1 - ⟪w, u⟫_ℝ ^ 2 := by linarith [hsq_le, sub_nonneg.2 habs_le]
  refine (sq_le_sq₀ (le_min (norm_nonneg _) (norm_nonneg _)) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hnonneg, hmin_sq]; linarith

/-- Bridge from `sinThetaFrobenius_orderedEigenframe_le` to `min ‖vhat - v j‖ ‖vhat + v j‖` for
any unit eigenvector `vhat` of `Shat.toEuclideanLin` at sorted index `j`. -/
theorem min_norm_sub_add_le_of_orderedEigenframe {p : ℕ}
    {S₀ Shat : Matrix (Fin p) (Fin p) ℝ}
    (hS₀ : S₀.toEuclideanLin.IsSymmetric) (hShat : Shat.toEuclideanLin.IsSymmetric)
    (v : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)))
    {d : Fin p → ℝ} (hd : Antitone d)
    (hv : ∀ k : Fin p, S₀.toEuclideanLin (v k) = d k • v k)
    (j : Fin p) (hδ : 0 < eigengap d j)
    {vhat : EuclideanSpace ℝ (Fin p)}
    (hvhat : LinearMap.IsSymmetric.IsOrderedEigenframe hShat finrank_euclideanSpace_fin
      ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _⟩ (fun _ ↦ vhat)) :
    min ‖vhat - v j‖ ‖vhat + v j‖ ≤
      (2 * √2 / eigengap d j) * ‖(Shat - S₀).toEuclideanLin.toContinuousLinearMap‖ := by
  have heig : hS₀.eigenvalues finrank_euclideanSpace_fin = d :=
    hS₀.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin v hd hv
  let e : Unit ↪ Fin p := ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _⟩
  let u : Unit → EuclideanSpace ℝ (Fin p) := fun _ ↦ v j
  let w : Unit → EuclideanSpace ℝ (Fin p) := fun _ ↦ vhat
  have hu_frame : LinearMap.IsSymmetric.IsOrderedEigenframe hS₀ finrank_euclideanSpace_fin e u :=
    LinearMap.IsSymmetric.isOrderedEigenframe_iff.2
      { orthonormal := orthonormal_subsingleton_iff.2 fun _ ↦ v.orthonormal.1 j
        apply_eq := fun _ ↦ by rw [heig]; exact hv j }
  have hgap : ∀ (_ : Unit) (k : Fin p), k ∉ Set.range e →
      eigengap d j ≤ |hS₀.eigenvalues finrank_euclideanSpace_fin (e ()) -
        hS₀.eigenvalues finrank_euclideanSpace_fin k| := fun _ k hk ↦ by
    rw [heig, abs_sub_comm]
    exact eigengap_le_abs_sub d (fun h ↦ hk ⟨(), h.symm⟩)
  have hsin := LinearMap.IsSymmetric.sinThetaFrobenius_orderedEigenframe_le
    hu_frame hvhat hδ hgap
  let U := Submodule.span ℝ (Set.range u)
  let V := Submodule.span ℝ (Set.range w)
  have hsin_sq : V.sinThetaFrobenius U ^ 2 = 1 - ⟪v j, vhat⟫_ℝ ^ 2 := by
    have hu_orth : Orthonormal ℝ u := orthonormal_subsingleton_iff.2 fun _ ↦ v.orthonormal.1 j
    have hw_orth : Orthonormal ℝ w :=
      (LinearMap.IsSymmetric.isOrderedEigenframe_iff.1 hvhat).orthonormal
    rw [Submodule.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal U V hu_orth hw_orth rfl rfl,
      TauCeti.sinThetaSq_eq_card_sub_sum_norm_inner_sq]
    simp [u, w]
  have hunit_w : ‖vhat‖ = 1 :=
    (LinearMap.IsSymmetric.isOrderedEigenframe_iff.1 hvhat).orthonormal.1 ()
  have hmin_le : min ‖vhat - v j‖ ‖vhat + v j‖ ≤ √2 * U.sinThetaFrobenius V := by
    rw [U.sinThetaFrobenius_comm V (hu_frame.finrank_span.trans hvhat.finrank_span.symm),
      ← Real.sqrt_sq (Submodule.sinThetaFrobenius_nonneg V U), hsin_sq]
    exact min_norm_sub_add_le_of_unit hunit_w (v.orthonormal.1 j)
  have hsin_le : U.sinThetaFrobenius V ≤
      2 * ‖(Shat - S₀).toEuclideanLin.toContinuousLinearMap‖ / eigengap d j := by
    refine hsin.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hδ.le)
    simp [map_sub]
  calc min ‖vhat - v j‖ ‖vhat + v j‖
      ≤ √2 * U.sinThetaFrobenius V := hmin_le
    _ ≤ √2 * (2 * ‖(Shat - S₀).toEuclideanLin.toContinuousLinearMap‖ / eigengap d j) :=
        mul_le_mul_of_nonneg_left hsin_le (Real.sqrt_nonneg 2)
    _ = (2 * √2 / eigengap d j) * ‖(Shat - S₀).toEuclideanLin.toContinuousLinearMap‖ := by ring

private lemma orderedEigenframe_rightSingularVec_of_posSemidef {p : ℕ}
    {Shat : Matrix (Fin p) (Fin p) ℝ} (hShat : Shat.PosSemidef) (j : Fin p) :
    LinearMap.IsSymmetric.IsOrderedEigenframe
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat.isHermitian)
      finrank_euclideanSpace_fin
      ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _⟩
      (fun _ ↦ rightSingularVec Shat j) := by
  let hB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat.isHermitian
  let μ := hB.eigenvalues finrank_euclideanSpace_fin
  let w := hB.eigenvectorBasis finrank_euclideanSpace_fin
  have hμ_nonneg : ∀ k : Fin p, 0 ≤ μ k := posSemidef_eigenvalues_nonneg hShat
  have hsq_eig : Shat.singularValue j ^ 2 = μ j ^ 2 := by
    have hgram : ∀ k : Fin p,
        (LinearMap.adjoint Shat.toEuclideanLin ∘ₗ Shat.toEuclideanLin) (w k) =
          (μ k ^ 2 : ℝ) • w k := fun k ↦ by
      simp only [LinearMap.comp_apply, hB.adjoint_eq,
        hB.apply_eigenvectorBasis finrank_euclideanSpace_fin k, map_smul, smul_smul, sq, μ, w,
        RCLike.ofReal_real_eq_id, id_eq]
    have hanti : Antitone (fun k : Fin p ↦ μ k ^ 2) := fun a b hab ↦
      pow_le_pow_left₀ (hμ_nonneg b) (hB.eigenvalues_antitone finrank_euclideanSpace_fin hab) 2
    simpa [Matrix.singularValue_def] using
      Shat.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hanti hgram j
  let u := rightSingularVec Shat j
  have hu_gram : Shat.toEuclideanLin (Shat.toEuclideanLin u) = (μ j ^ 2) • u := by
    have hsymm : Shatᵀ * Shat = Shat * Shat := by
      rw [Matrix.isHermitian_iff_isSymm.1 hShat.isHermitian]
    have hadj := transpose_mul_self_toEuclideanLin_rightSingularVec Shat j
    rw [hsymm, hsq_eig] at hadj
    have hmul : (Shat * Shat).toEuclideanLin u = Shat.toEuclideanLin (Shat.toEuclideanLin u) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    rwa [hmul] at hadj
  have hu_eig : Shat.toEuclideanLin u = μ j • u := by
    have hcoord : ∀ k : Fin p, (μ k - μ j) * ⟪w k, u⟫_ℝ = 0 := fun k ↦ by
      have hsq_diff : (μ k ^ 2 - μ j ^ 2) * ⟪w k, u⟫_ℝ = 0 := by
        have h1 : ⟪w k, Shat.toEuclideanLin (Shat.toEuclideanLin u)⟫_ℝ = μ j ^ 2 * ⟪w k, u⟫_ℝ := by
          rw [hu_gram, inner_smul_right]
        have h2 : ⟪w k, Shat.toEuclideanLin (Shat.toEuclideanLin u)⟫_ℝ = μ k ^ 2 * ⟪w k, u⟫_ℝ := by
          rw [← hB (w k), hB.apply_eigenvectorBasis finrank_euclideanSpace_fin k, inner_smul_left,
            RCLike.conj_to_real, ← hB (w k), hB.apply_eigenvectorBasis finrank_euclideanSpace_fin k,
            inner_smul_left, RCLike.conj_to_real]
          simp only [RCLike.ofReal_real_eq_id, id_eq]
          dsimp only [μ, w]; ring
        linarith
      rcases mul_eq_zero.1 hsq_diff with hμ | hinner
      · rw [(sq_eq_sq₀ (hμ_nonneg k) (hμ_nonneg j)).1 (sub_eq_zero.1 hμ), sub_self, zero_mul]
      · rw [hinner, mul_zero]
    rw [← w.sum_repr' u, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hB.apply_eigenvectorBasis finrank_euclideanSpace_fin k, smul_smul, smul_smul]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    dsimp only [w, μ]
    have h1 : μ k * ⟪w k, u⟫_ℝ = μ j * ⟪w k, u⟫_ℝ := sub_eq_zero.1 (by linarith [hcoord k])
    dsimp only [w, μ] at h1
    rw [mul_comm (⟪w k, u⟫_ℝ), h1]
  exact LinearMap.IsSymmetric.isOrderedEigenframe_iff.2
    { orthonormal := orthonormal_subsingleton_iff.2 fun _ ↦ norm_rightSingularVec Shat j
      apply_eq := fun _ ↦ hu_eig }

/-- Deterministic perturbation bound for `rightSingularVec Shat j` against a gap-separated
eigenbasis vector `v j` of symmetric `S₀`. -/
theorem min_norm_sub_add_rightSingularVec_le {p : ℕ}
    {S₀ Shat : Matrix (Fin p) (Fin p) ℝ}
    (hS₀ : S₀.toEuclideanLin.IsSymmetric) (hShat : Shat.PosSemidef)
    (v : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)))
    {d : Fin p → ℝ} (hd : Antitone d)
    (hv : ∀ k : Fin p, S₀.toEuclideanLin (v k) = d k • v k)
    (j : Fin p) (hδ : 0 < eigengap d j) :
    min ‖rightSingularVec Shat j - v j‖ ‖rightSingularVec Shat j + v j‖ ≤
      (2 * √2 / eigengap d j) * ‖(Shat - S₀).toEuclideanLin.toContinuousLinearMap‖ :=
  min_norm_sub_add_le_of_orderedEigenframe hS₀
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat.isHermitian) v hd hv j hδ
    (orderedEigenframe_rightSingularVec_of_posSemidef hShat j)

/-- Deterministic perturbation bound for `rightSingularVec A j` against a gap-separated
eigenbasis vector `v j` of symmetric `S₀`, where `Shat = (1 / n) • (Aᵀ * A)`. -/
theorem min_norm_sub_add_rightSingularVec_of_gram_le {n p : ℕ}
    {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀.toEuclideanLin.IsSymmetric)
    (v : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)))
    {d : Fin p → ℝ} (hd : Antitone d)
    (hv : ∀ k : Fin p, S₀.toEuclideanLin (v k) = d k • v k)
    (j : Fin p) (hδ : 0 < eigengap d j)
    (A : Matrix (Fin n) (Fin p) ℝ) :
    let Shat : Matrix (Fin p) (Fin p) ℝ := (1 / (n : ℝ)) • (Aᵀ * A)
    min ‖rightSingularVec A j - v j‖ ‖rightSingularVec A j + v j‖ ≤
      (2 * √2 / eigengap d j) * ‖(Shat - S₀).toEuclideanLin.toContinuousLinearMap‖ := by
  intro Shat
  have hShat_symm : Shat.toEuclideanLin.IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff, Matrix.isHermitian_iff_isSymm]
    have hgram_symm : (Aᵀ * A).IsSymm := by
      change (Aᵀ * A)ᵀ = Aᵀ * A
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact hgram_symm.smul (1 / (n : ℝ))
  let b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
    orthonormalBasis_measurableRightSingularVec A
  have hb_eq : ∀ k : Fin p, b k = rightSingularVec A k := fun k ↦ by
    simp [b, rightSingularVec_def]
  let μ : Fin p → ℝ := fun k ↦ (1 / (n : ℝ)) * A.singularValue k ^ 2
  have hμ_anti : Antitone μ := fun a b hab ↦
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Matrix.singularValue_nonneg A b) (Matrix.singularValue_antitone A hab) 2)
      (by positivity)
  have hb_eig : ∀ k : Fin p, Shat.toEuclideanLin (b k) = μ k • b k := fun k ↦ by
    rw [hb_eq k]
    have hlin : Shat.toEuclideanLin (rightSingularVec A k) =
        (1 / (n : ℝ)) • (Aᵀ * A).toEuclideanLin (rightSingularVec A k) := by
      ext i
      simp [Shat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
    rw [hlin, transpose_mul_self_toEuclideanLin_rightSingularVec A k, smul_smul]
  have heig_eq : hShat_symm.eigenvalues finrank_euclideanSpace_fin = μ :=
    hShat_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b hμ_anti hb_eig
  let e : Unit ↪ Fin p := ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _⟩
  have hframe : LinearMap.IsSymmetric.IsOrderedEigenframe hShat_symm finrank_euclideanSpace_fin
      e (fun _ ↦ rightSingularVec A j) :=
    LinearMap.IsSymmetric.isOrderedEigenframe_iff.2
      { orthonormal := orthonormal_subsingleton_iff.2 fun _ ↦ norm_rightSingularVec A j
        apply_eq := fun x ↦ by
          have hx : e x = j := rfl
          rw [hx, heig_eq]
          simpa [hb_eq j, μ] using hb_eig j }
  exact min_norm_sub_add_le_of_orderedEigenframe hS₀ hShat_symm v hd hv j hδ hframe

end PerturbationBridge

end

end Papers.arxiv_2402_09754
