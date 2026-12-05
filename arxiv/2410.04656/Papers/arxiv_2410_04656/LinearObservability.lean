module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, "Nonuniform complete
   observability; preservation by output feedback and duality results", arXiv:2410.04656,
   https://arxiv.org/abs/2410.04656. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2410_04656.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 1 Linear Observability Criteria, Gramian Positivity, and UCO Implications

This module formalizes the Section 1 observability theory of `arXiv:2410.04656v1`:

1. **LTV observability Gramian criteria**: positive definiteness and invertibility of
   `observabilityGramian A C t₀ t_f` characterize `IsObservableOn`, `IsObservableAt`, and
   `IsCompletelyObservable` (`\eqref{gramianobservability}`).
2. **LTI observability Gramian and Kalman equivalences**: identification of
   `ltiObservabilityGramian A C t₀ t₁` with `Matrix.weightedControllabilityGramian (-Aᵀ) Cᵀ 1`,
   symmetry and positive semidefiniteness, and full equivalence between trajectory observability,
   `Matrix.IsObservable A C`, full `Matrix.observabilityRank`, Gramian positive definiteness, and
   Gramian invertibility (`\eqref{LTIsystem1a}`–`\eqref{LTIsystem1b}`).
3. **Differentiable LTV rank criterion**: for $C$ of class $C^q$ and $A$ of class $C^{q-1}$, full
   column rank of `ltvObsDerivMatrix A C q t_a` at some $t_a \in [t_0, t_f]$ implies trajectory
   observability on $[t_0, t_f]$ (`\eqref{control1a}`–`\eqref{control1b}`).
4. **Uniform complete observability (UCO) and NUCO implications**: UCO implies complete
   observability and `IsNUCO`, follows from uniform matrix bounds plus a lower Gramian bound, and
   is recovered from `IsNUCO` with zero exponents and constant horizon threshold; conversely,
   `IsNUCO` implies complete observability (Definition 1.1 / `\eqref{UCO}` and Remark 3.1 b)–c)).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2410_04656

section Helpers

private noncomputable def quadFormCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (Matrix n n ℝ) :=
    FiniteDimensional.of_injective (LinearEquiv.refl ℝ (n → n → ℝ)).toLinearMap
      (LinearEquiv.refl ℝ (n → n → ℝ)).injective
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v),
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add],
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private noncomputable def matrixEntryCLM {p q : Type*} [Fintype p] [Fintype q]
    (r : p) (c : q) : Matrix p q ℝ →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ (Matrix p q ℝ) :=
    FiniteDimensional.of_injective (LinearEquiv.refl ℝ (p → q → ℝ)).toLinearMap
      (LinearEquiv.refl ℝ (p → q → ℝ)).injective
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M r c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def matrixOfCLM {p q : Type*} [Fintype p] [Fintype q] :
    (p → q → ℝ) →L[ℝ] Matrix p q ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma contDiffOn_matrix_mul {l p q : Type*} [Fintype l] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] {k : WithTop ℕ∞} {U : Set ℝ} {M : ℝ → Matrix l p ℝ}
    {N : ℝ → Matrix p q ℝ} (hM : ContDiffOn ℝ k M U) (hN : ContDiffOn ℝ k N U) :
    ContDiffOn ℝ k (fun t ↦ M t * N t) U := by
  have hbil : IsBoundedBilinearMap ℝ (fun z : Matrix l p ℝ × Matrix p q ℝ ↦ z.1 * z.2) :=
    { add_left := fun _ _ _ ↦ Matrix.add_mul _ _ _,
      smul_left := fun _ _ _ ↦ Matrix.smul_mul _ _ _,
      add_right := fun _ _ _ ↦ Matrix.mul_add _ _ _,
      smul_right := fun _ _ _ ↦ Matrix.mul_smul _ _ _,
      bound := ⟨1, zero_lt_one, fun A B ↦ by
        simpa only [one_mul] using Matrix.l2_opNorm_mul A B⟩ }
  exact hbil.contDiff.comp_contDiffOn (hM.prodMk hN)

private lemma norm_sq_mulVec_mulVec_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (C : Matrix m n ℝ) (Φ : Matrix n n ℝ) (v : n → ℝ) :
    ‖(EuclideanSpace.equiv m ℝ).symm (C *ᵥ (Φ *ᵥ v))‖ ^ 2 ≤ (‖C‖ * ‖Φ‖) ^ 2 * (v ⬝ᵥ v) := by
  have hv_sq : ‖(EuclideanSpace.equiv n ℝ).symm v‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  have h1 : ‖(EuclideanSpace.equiv m ℝ).symm (C *ᵥ (Φ *ᵥ v))‖ ≤
      (‖C‖ * ‖Φ‖) * ‖(EuclideanSpace.equiv n ℝ).symm v‖ :=
    (Matrix.l2_opNorm_mulVec C ((EuclideanSpace.equiv n ℝ).symm (Φ *ᵥ v))).trans
      ((mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec Φ ((EuclideanSpace.equiv n ℝ).symm v))
        (norm_nonneg C)).trans_eq (mul_assoc _ _ _).symm)
  calc ‖(EuclideanSpace.equiv m ℝ).symm (C *ᵥ (Φ *ᵥ v))‖ ^ 2
    _ ≤ ((‖C‖ * ‖Φ‖) * ‖(EuclideanSpace.equiv n ℝ).symm v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (‖C‖ * ‖Φ‖) ^ 2 * (v ⬝ᵥ v) := by rw [mul_pow, hv_sq]

private lemma integrableOn_obsEnergy {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ} (_hA : IsLocBoundedMeasurable A)
    (hC : IsLocBoundedMeasurable C) {t₀ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (v : n → ℝ) :
    IntegrableOn
      (fun s ↦ ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t₀ *ᵥ v))‖ ^ 2)
      (Set.Icc a b) := by
  classical
  have hG_loc : IsLocBoundedMeasurable
      (fun s ↦ (transitionMatrix A s t₀)ᵀ * (C s)ᵀ * C s * transitionMatrix A s t₀) :=
    (((IsLocBoundedMeasurable.of_continuous
      (continuous_transitionMatrix_fst A t₀).matrix_transpose).mul hC.transpose).mul hC).mul
      (IsLocBoundedMeasurable.of_continuous (continuous_transitionMatrix_fst A t₀))
  refine ((quadFormCLM v).integrable_comp (hG_loc.integrableOn_Icc ha hab)).congr
    (Eventually.of_forall fun s ↦ ?_)
  change v ⬝ᵥ (((transitionMatrix A s t₀)ᵀ * (C s)ᵀ * C s * transitionMatrix A s t₀) *ᵥ v) = _
  rw [Matrix.mul_assoc _ (C s) (transitionMatrix A s t₀),
    ← Matrix.transpose_mul (C s) (transitionMatrix A s t₀), ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  dsimp only
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self, EuclideanSpace.equiv,
    PiLp.coe_symm_continuousLinearEquiv]

private lemma eq_zero_on_Icc_of_continuousOn_of_ae_eq_zero {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ t_f : ℝ} (ht₀f : t₀ < t_f) (hf : ContinuousOn f (Set.Icc t₀ t_f))
    (hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ t_f), f t = 0) :
    ∀ t ∈ Set.Icc t₀ t_f, f t = 0 := by
  intro t ht
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hf t ht ‖f t‖ (norm_pos_iff.mpr hne)
  let a' : ℝ := max t₀ (t - δ)
  let b' : ℝ := min t_f (t + δ)
  have hab : a' < b' :=
    max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨ht₀f, by linarith [ht.1]⟩,
      lt_min_iff.mpr ⟨by linarith [ht.2], by linarith⟩⟩
  have hsub_Icc : Set.Ioo a' b' ⊆ Set.Icc t₀ t_f := fun s hs ↦
    ⟨(le_max_left t₀ (t - δ)).trans hs.1.le, hs.2.le.trans (min_le_left t_f (t + δ))⟩
  have hsub_ne : Set.Ioo a' b' ⊆ {s | f s ≠ 0} := fun s hs h0 ↦ by
    have hs_dist : dist s t < δ := Real.dist_eq s t ▸ abs_lt.mpr
      ⟨by linarith [(le_max_right t₀ (t - δ)).trans_lt hs.1],
        by linarith [hs.2.trans_le (min_le_right t_f (t + δ))]⟩
    have hft := hball s (hsub_Icc hs) hs_dist
    rw [h0, dist_zero_left] at hft
    exact lt_irrefl _ hft
  have hmeas_Ioo : MeasureTheory.volume.restrict (Set.Icc t₀ t_f) (Set.Ioo a' b') = 0 :=
    measure_mono_null hsub_ne (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Icc,
    Real.volume_Ioo] at hmeas_Ioo
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hmeas_Ioo

private lemma norm_transitionMatrix_le_exp {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : IsLocBoundedMeasurable A) {t s M : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hM0 : 0 ≤ M) (hbnd : ∀ τ ∈ Set.Icc t s, ‖A τ‖ ≤ M) :
    ‖transitionMatrix A s t‖ ≤ Real.exp (M * (s - t)) := by
  have hone : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hgr : ∀ r ∈ Set.Icc t s,
      ‖transitionMatrix A r t‖ ≤ 1 + ∫ τ in t..r, M * ‖transitionMatrix A τ t‖ := by
    intro r hr
    rw [transitionMatrix_eq_one_add_integral hA (ht.trans hr.1) ht]
    have hint : IntervalIntegrable (fun τ ↦ M * ‖transitionMatrix A τ t‖) volume t r :=
      (continuous_const.mul (continuous_transitionMatrix_fst A t).norm).intervalIntegrable t r
    have hpt : ∀ᵐ τ, τ ∈ Set.Ioc t r →
        ‖A τ * transitionMatrix A τ t‖ ≤ M * ‖transitionMatrix A τ t‖ :=
      Eventually.of_forall fun τ hτ ↦ (Matrix.l2_opNorm_mul (A τ) _).trans
        (mul_le_mul_of_nonneg_right (hbnd τ ⟨hτ.1.le, hτ.2.trans hr.2⟩) (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add hone
      (intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt hint))
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (continuous_transitionMatrix_fst A t).norm.continuousOn
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hM0)
    hgr s ⟨hts, le_rfl⟩
  simpa only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t) M] using hres

end Helpers

/-! ### LTV Observability Gramian Criteria -/

section LTVGramianCriteria
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Trajectory observability of $(A, C)$ on $[t_0, t_f]$ ($0 \le t_0 < t_f$) is equivalent to
positive definiteness of the LTV observability Gramian $M(t_0, t_f)$. -/
theorem isObservableOn_iff_posDef_observabilityGramian {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C)
    {t₀ t_f : ℝ} (ht₀ : 0 ≤ t₀) (ht₀f : t₀ < t_f) :
    IsObservableOn A C t₀ t_f ↔ (observabilityGramian A C t₀ t_f).PosDef := by
  have hpsd : (observabilityGramian A C t₀ t_f).PosSemidef :=
    posSemidef_observabilityGramian hA hC ht₀ ht₀f.le
  rw [isObservableOn_iff, hpsd.posDef_iff_mulVec_injective]
  have hae_iff (v : n → ℝ) :
      observabilityGramian A C t₀ t_f *ᵥ v = 0 ↔
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ t_f),
          C t *ᵥ (transitionMatrix A t t₀ *ᵥ v) = 0 := by
    let g : ℝ → ℝ :=
      fun s ↦ ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t₀ *ᵥ v))‖ ^ 2
    have hg_int : IntegrableOn g (Set.Ioc t₀ t_f) :=
      (integrableOn_obsEnergy hA hC ht₀ ht₀f.le v).mono_set Set.Ioc_subset_Icc_self
    rw [← hpsd.dotProduct_mulVec_zero_iff, star_trivial,
      dotProduct_observabilityGramian_mulVec hA hC ht₀ (ht₀.trans ht₀f.le) v,
      intervalIntegral.integral_of_le ht₀f.le,
      MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hg_int,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine eventually_congr (Eventually.of_forall fun s ↦ ?_)
    change g s = 0 ↔ _
    simp only [g, sq_eq_zero_iff, norm_eq_zero, AddEquivClass.map_eq_zero_iff]
  constructor
  · rintro ⟨_, hobs⟩ v₁ v₂ hv
    refine sub_eq_zero.mp (hobs (v₁ - v₂) 0 ?_)
    have hdiff : observabilityGramian A C t₀ t_f *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    filter_upwards [(hae_iff (v₁ - v₂)).mp hdiff] with t ht
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, ht]
  · intro hinj
    refine ⟨ht₀f, fun x₁ x₂ hx ↦ sub_eq_zero.mp (hinj ?_)⟩
    have hsub_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ t_f),
        C t *ᵥ (transitionMatrix A t t₀ *ᵥ (x₁ - x₂)) = 0 := by
      filter_upwards [hx] with t ht
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ht, sub_self]
    exact (hae_iff (x₁ - x₂)).mpr hsub_ae |>.trans (Matrix.mulVec_zero _).symm

/-- Trajectory observability of $(A, C)$ on $[t_0, t_f]$ ($0 \le t_0 < t_f$) is equivalent to
invertibility (`IsUnit`) of the LTV observability Gramian $M(t_0, t_f)$. -/
theorem isObservableOn_iff_isUnit_observabilityGramian {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C)
    {t₀ t_f : ℝ} (ht₀ : 0 ≤ t₀) (ht₀f : t₀ < t_f) :
    IsObservableOn A C t₀ t_f ↔ IsUnit (observabilityGramian A C t₀ t_f) :=
  (isObservableOn_iff_posDef_observabilityGramian hA hC ht₀ ht₀f).trans
    (posSemidef_observabilityGramian hA hC ht₀ ht₀f.le).posDef_iff_isUnit

/-- LTV observability at time $t_0 \ge 0$ is equivalent to existence of $t_f > t_0$ with
$M(t_0, t_f)$ positive definite. -/
theorem isObservableAt_iff_exists_posDef_observabilityGramian {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsObservableAt A C t₀ ↔ ∃ t_f : ℝ, t₀ < t_f ∧ (observabilityGramian A C t₀ t_f).PosDef := by
  rw [isObservableAt_iff]
  refine exists_congr fun t_f ↦ ⟨fun h ↦ ?_, fun ⟨ht₀f, hpos⟩ ↦ ?_⟩
  · have ht₀f : t₀ < t_f := (isObservableOn_iff A C t₀ t_f).mp h |>.1
    exact ⟨ht₀f, (isObservableOn_iff_posDef_observabilityGramian hA hC ht₀ ht₀f).mp h⟩
  · exact (isObservableOn_iff_posDef_observabilityGramian hA hC ht₀ ht₀f).mpr hpos

/-- Complete observability of $(A, C)$ on $[0, +\infty)$ is equivalent to: for every $t_0 \ge 0$
there exists $t_f > t_0$ such that $M(t_0, t_f)$ is positive definite. -/
theorem isCompletelyObservable_iff_forall_exists_posDef_observabilityGramian
    {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ} (hA : IsLocBoundedMeasurable A)
    (hC : IsLocBoundedMeasurable C) :
    IsCompletelyObservable A C ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ t_f : ℝ, t₀ < t_f ∧ (observabilityGramian A C t₀ t_f).PosDef := by
  rw [isCompletelyObservable_iff]
  exact forall₂_congr fun t₀ ht₀ ↦
    isObservableAt_iff_exists_posDef_observabilityGramian hA hC ht₀

end LTVGramianCriteria

/-! ### LTI Observability Gramian and Kalman Equivalences -/

section LTIEquivalences
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Change-of-variables duality between the continuous-time LTI observability Gramian and the
weighted controllability Gramian:
$W_{\mathcal{O}}(t_0, t_1) = W_c^{1}(-A^\top, C^\top; 0, t_1 - t_0)$. -/
theorem ltiObservabilityGramian_eq_weightedControllabilityGramian {m : Type*} [Fintype m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (t₀ t₁ : ℝ) :
    ltiObservabilityGramian A C t₀ t₁ =
      Matrix.weightedControllabilityGramian (-Aᵀ) Cᵀ (fun _ ↦ 1) 0 (t₁ - t₀) := by
  rw [ltiObservabilityGramian_def, Matrix.weightedControllabilityGramian_def]
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun u ↦ (NormedSpace.exp (u • A))ᵀ * Cᵀ * C * NormedSpace.exp (u • A)) t₀
    (a := t₀) (b := t₁)
  simp only [sub_self] at hsub
  rw [hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [one_smul, neg_smul_neg, Matrix.transpose_transpose, Matrix.transpose_neg,
    Matrix.transpose_transpose, neg_smul_neg, ← Matrix.exp_transpose, Matrix.transpose_smul]

/-- Transposing `ltiObservabilityGramian` leaves it invariant. -/
@[simp] theorem transpose_ltiObservabilityGramian {m : Type*} [Fintype m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (t₀ t₁ : ℝ) :
    (ltiObservabilityGramian A C t₀ t₁)ᵀ = ltiObservabilityGramian A C t₀ t₁ := by
  simp only [ltiObservabilityGramian_eq_weightedControllabilityGramian,
    Matrix.transpose_weightedControllabilityGramian]

/-- Symmetry of `ltiObservabilityGramian`. -/
theorem isSymm_ltiObservabilityGramian {m : Type*} [Fintype m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (t₀ t₁ : ℝ) : (ltiObservabilityGramian A C t₀ t₁).IsSymm :=
  transpose_ltiObservabilityGramian A C t₀ t₁

/-- Hermitian symmetry of `ltiObservabilityGramian`. -/
theorem isHermitian_ltiObservabilityGramian {m : Type*} [Fintype m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (t₀ t₁ : ℝ) : (ltiObservabilityGramian A C t₀ t₁).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_ltiObservabilityGramian A C t₀ t₁

/-- Positive semidefiniteness of `ltiObservabilityGramian` for $t_0 \le t_1$. -/
theorem posSemidef_ltiObservabilityGramian {m : Type*} [Fintype m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    (ltiObservabilityGramian A C t₀ t₁).PosSemidef := by
  rw [ltiObservabilityGramian_eq_weightedControllabilityGramian]
  exact Matrix.posSemidef_weightedControllabilityGramian (-Aᵀ) Cᵀ (sub_nonneg.mpr ht)
    continuousOn_const fun _ _ ↦ zero_le_one

/-- Trajectory observability of the constant LTI system $(A, C)$ on $[t_0, t_f]$ ($0 \le t_0 < t_f$)
is equivalent to positive definiteness of `ltiObservabilityGramian A C t₀ t_f`. -/
theorem isObservableOn_const_iff_posDef_ltiObservabilityGramian {m : Type*} [Fintype m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) {t₀ t_f : ℝ} (ht₀ : 0 ≤ t₀) (ht₀f : t₀ < t_f) :
    IsObservableOn (fun _ ↦ A) (fun _ ↦ C) t₀ t_f ↔
      (ltiObservabilityGramian A C t₀ t_f).PosDef := by
  rw [isObservableOn_iff_posDef_observabilityGramian (isLocBoundedMeasurable_const A)
      (isLocBoundedMeasurable_const C) ht₀ ht₀f,
    observabilityGramian_const A C ht₀ (ht₀.trans ht₀f.le)]

/-- Trajectory observability of the constant LTI system $(A, C)$ on $[t_0, t_f]$ ($0 \le t_0 < t_f$)
is equivalent to invertibility (`IsUnit`) of `ltiObservabilityGramian A C t₀ t_f`. -/
theorem isObservableOn_const_iff_isUnit_ltiObservabilityGramian {m : Type*} [Fintype m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) {t₀ t_f : ℝ} (ht₀ : 0 ≤ t₀) (ht₀f : t₀ < t_f) :
    IsObservableOn (fun _ ↦ A) (fun _ ↦ C) t₀ t_f ↔
      IsUnit (ltiObservabilityGramian A C t₀ t_f) :=
  (isObservableOn_const_iff_posDef_ltiObservabilityGramian A C ht₀ ht₀f).trans
    (posSemidef_ltiObservabilityGramian A C ht₀f.le).posDef_iff_isUnit

/-- Trajectory observability of the constant LTI system $(A, C)$ on $[t_0, t_f]$ ($0 \le t_0 < t_f$)
is equivalent to Kalman algebraic observability `Matrix.IsObservable A C`. -/
theorem isObservableOn_const_iff_isObservable {m : Type*} (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {t₀ t_f : ℝ} (ht₀ : 0 ≤ t₀) (ht₀f : t₀ < t_f) :
    IsObservableOn (fun _ ↦ A) (fun _ ↦ C) t₀ t_f ↔ Matrix.IsObservable A C := by
  have htr : ∀ s ∈ Set.Icc t₀ t_f,
      transitionMatrix (fun _ ↦ A) s t₀ = NormedSpace.exp ((s - t₀) • A) :=
    fun s hs ↦ transitionMatrix_const A (ht₀.trans hs.1) ht₀
  constructor
  · intro hobs
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    refine (isObservableOn_iff _ _ t₀ t_f).mp hobs |>.2 x 0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, htr s hs]
    ext r
    let L : Matrix n n ℝ →L[ℝ] ℝ :=
      let _ : FiniteDimensional ℝ (Matrix n n ℝ) :=
        FiniteDimensional.of_injective (LinearEquiv.refl ℝ (n → n → ℝ)).toLinearMap
          (LinearEquiv.refl ℝ (n → n → ℝ)).injective
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (C *ᵥ (M *ᵥ x)) r,
          map_add' := fun M N ↦ by simp [Matrix.add_mulVec, Matrix.mulVec_add],
          map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, Matrix.mulVec_smul] }
    have hsum := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((s - t₀) • A))
    have hzero : (fun k : ℕ ↦ L ((Nat.factorial k : ℝ)⁻¹ • ((s - t₀) • A) ^ k)) = 0 := by
      ext k
      change (C *ᵥ (((Nat.factorial k : ℝ)⁻¹ • ((s - t₀) • A) ^ k) *ᵥ x)) r = 0
      rw [smul_pow, smul_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hx k, smul_zero, Pi.zero_apply]
    rw [hzero] at hsum
    rw [Pi.zero_apply]
    change L (NormedSpace.exp ((s - t₀) • A)) = 0
    exact hsum.unique hasSum_zero
  · intro hobs
    rw [isObservableOn_iff]
    refine ⟨ht₀f, fun x₁ x₂ hx ↦ sub_eq_zero.mp ?_⟩
    set x : n → ℝ := x₁ - x₂
    have hy_cont : ContinuousOn (fun s ↦ NormedSpace.exp ((s - t₀) • A) *ᵥ x) (Set.Icc t₀ t_f) :=
      (continuous_iff_continuousAt.mpr fun s ↦
        (HasDerivAt.comp_sub_const s t₀
          (Matrix.hasDerivAt_exp_smul_mulVec A x (s - t₀))).continuousAt).continuousOn
    have hpow : ∀ k : ℕ, ∀ s ∈ Set.Icc t₀ t_f,
        (C * A ^ k) *ᵥ (NormedSpace.exp ((s - t₀) • A) *ᵥ x) = 0 := by
      intro k
      induction k with
      | zero =>
        intro s hs
        rw [pow_zero, Matrix.mul_one]
        ext r
        have hr_cont : ContinuousOn
            (fun τ ↦ (C *ᵥ (NormedSpace.exp ((τ - t₀) • A) *ᵥ x)) r) (Set.Icc t₀ t_f) :=
          ((continuous_apply r).comp_continuousOn
            ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hy_cont))
        have hr_ae : ∀ᵐ τ ∂MeasureTheory.volume.restrict (Set.Icc t₀ t_f),
            (C *ᵥ (NormedSpace.exp ((τ - t₀) • A) *ᵥ x)) r = 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Icc, hx] with τ hτ hτx
          rw [← htr τ hτ]
          dsimp only [x]
          rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hτx, sub_self, Pi.zero_apply]
        exact eq_zero_on_Icc_of_continuousOn_of_ae_eq_zero ht₀f hr_cont hr_ae s hs
      | succ k ih =>
        intro s hs
        ext r
        have hy_deriv : ∀ τ, HasDerivAt (fun u ↦ NormedSpace.exp ((u - t₀) • A) *ᵥ x)
            (A *ᵥ (NormedSpace.exp ((τ - t₀) • A) *ᵥ x)) τ := fun τ ↦ by
          simpa only [Matrix.mulVec_mulVec] using HasDerivAt.comp_sub_const τ t₀
            (Matrix.hasDerivAt_exp_smul_mulVec A x (τ - t₀))
        have hsum : HasDerivWithinAt
            (fun u ↦ ((C * A ^ k) *ᵥ (NormedSpace.exp ((u - t₀) • A) *ᵥ x)) r)
            (((C * A ^ (k + 1)) *ᵥ (NormedSpace.exp ((s - t₀) • A) *ᵥ x)) r)
            (Set.Icc t₀ t_f) s := by
          have hs' := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
            ((hasDerivAt_pi.mp (hy_deriv s) j).const_mul ((C * A ^ k) r j)).hasDerivWithinAt
              (s := Set.Icc t₀ t_f)
          refine hs'.congr_deriv ?_
          rw [pow_succ, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          simp only [Matrix.mulVec, dotProduct]
        have hd0 : HasDerivWithinAt
            (fun u ↦ ((C * A ^ k) *ᵥ (NormedSpace.exp ((u - t₀) • A) *ᵥ x)) r)
            0 (Set.Icc t₀ t_f) s :=
          (hasDerivWithinAt_const s (Set.Icc t₀ t_f) (0 : ℝ)).congr
            (fun u hu ↦ congrFun (ih u hu) r) (congrFun (ih s hs) r)
        exact (uniqueDiffOn_Icc ht₀f s hs).eq_deriv (Set.Icc t₀ t_f) hsum hd0
    refine Matrix.isObservable_iff_forall_eq_zero.mp hobs x fun k ↦ ?_
    simpa only [sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using
      hpow k t₀ ⟨le_rfl, ht₀f.le⟩

/-- Trajectory observability of the constant LTI system $(A, C)$ on $[t_0, t_f]$ ($0 \le t_0 < t_f$)
is equivalent to full Kalman observability rank `Matrix.observabilityRank A C = Fintype.card n`. -/
theorem isObservableOn_const_iff_observabilityRank_eq_card {m : Type*} [Fintype m]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) {t₀ t_f : ℝ} (ht₀ : 0 ≤ t₀) (ht₀f : t₀ < t_f) :
    IsObservableOn (fun _ ↦ A) (fun _ ↦ C) t₀ t_f ↔
      Matrix.observabilityRank A C = Fintype.card n :=
  (isObservableOn_const_iff_isObservable A C ht₀ ht₀f).trans
    (Matrix.observabilityRank_eq_card_iff_isObservable A C).symm

/-- Complete observability of a constant LTI system $(A, C)$ on $[0, +\infty)$ is equivalent to
Kalman algebraic observability `Matrix.IsObservable A C`. -/
theorem isCompletelyObservable_const_iff_isObservable {m : Type*} (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) :
    IsCompletelyObservable (fun _ ↦ A) (fun _ ↦ C) ↔ Matrix.IsObservable A C := by
  rw [isCompletelyObservable_iff]
  constructor
  · intro h
    obtain ⟨t_f, ht_f⟩ := (isObservableAt_iff _ _ 0).mp (h 0 le_rfl)
    exact (isObservableOn_const_iff_isObservable A C le_rfl
      ((isObservableOn_iff _ _ 0 t_f).mp ht_f).1).mp ht_f
  · intro h t₀ ht₀
    exact (isObservableAt_iff _ _ t₀).mpr ⟨t₀ + 1,
      (isObservableOn_const_iff_isObservable A C ht₀ (lt_add_one t₀)).mpr h⟩

end LTIEquivalences

/-! ### Differentiable LTV Rank Criterion -/

section LTVRankCriterion
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma contDiffOn_ltvObsDerivBlock {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    {U : Set ℝ} (hU : IsOpen U) {q : ℕ} (hA : ContDiffOn ℝ (q - 1 : ℕ) A U)
    (hC : ContDiffOn ℝ q C U) :
    ∀ k ≤ q, ContDiffOn ℝ ((q - k : ℕ) : WithTop ℕ∞) (ltvObsDerivBlock A C k) U := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa only [Nat.sub_zero, ltvObsDerivBlock_def] using hC
  | succ k ih =>
    intro hk
    have hLk := ih (Nat.le_of_succ_le hk)
    have hsucc : ((q - k : ℕ) : WithTop ℕ∞) = ((q - (k + 1) : ℕ) : WithTop ℕ∞) + 1 := by
      have hk1 : q - k = (q - (k + 1)) + 1 := by omega
      rw [hk1, Nat.cast_add, Nat.cast_one]
    have hLA : ContDiffOn ℝ ((q - (k + 1) : ℕ) : WithTop ℕ∞)
        (fun t ↦ ltvObsDerivBlock A C k t * A t) U :=
      contDiffOn_matrix_mul (hLk.of_le (Nat.cast_le.mpr (by omega)))
        (hA.of_le (Nat.cast_le.mpr (by omega)))
    have hderiv_entry : ∀ (r : m) (c : n),
        ContDiffOn ℝ ((q - (k + 1) : ℕ) : WithTop ℕ∞)
          (deriv (fun s ↦ ltvObsDerivBlock A C k s r c)) U := fun r c ↦
      ((matrixEntryCLM r c).contDiff.comp_contDiffOn hLk).deriv_of_isOpen hU (le_of_eq hsucc.symm)
    have hderiv_mat : ContDiffOn ℝ ((q - (k + 1) : ℕ) : WithTop ℕ∞)
        (fun t ↦ Matrix.of fun r c ↦ deriv (fun s ↦ ltvObsDerivBlock A C k s r c) t) U :=
      (matrixOfCLM (p := m) (q := n)).contDiff.comp_contDiffOn
        (contDiffOn_pi.2 fun r ↦ contDiffOn_pi.2 fun c ↦ hderiv_entry r c)
    exact (hLA.add hderiv_mat).congr fun t _ ↦ (ltvObsDerivBlock_succ A C k t).symm

private lemma hasDerivWithinAt_transitionMatrix_Icc {A : ℝ → Matrix n n ℝ} {t₀ t_f t : ℝ}
    (hA_loc : IsLocBoundedMeasurable A) (hA_cont : ContinuousOn A (Set.Icc t₀ t_f))
    (ht₀ : 0 ≤ t₀) (ht : t ∈ Set.Icc t₀ t_f) :
    HasDerivWithinAt (fun r ↦ transitionMatrix A r t₀)
      (A t * transitionMatrix A t t₀) (Set.Icc t₀ t_f) t := by
  let g : ℝ → Matrix n n ℝ := fun τ ↦ A τ * transitionMatrix A τ t₀
  have hg_cont : ContinuousOn g (Set.Icc t₀ t_f) :=
    hA_cont.mul (continuous_transitionMatrix_fst A t₀).continuousOn
  have hg_int : IntervalIntegrable g MeasureTheory.volume t₀ t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1]
    exact hg_cont.mono (Set.Icc_subset_Icc_right ht.2)
  let _ : Fact (t ∈ Set.Icc t₀ t_f) := ⟨ht⟩
  have hftc := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc t₀ t_f) hg_int
    (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg_cont t ht)
  have heq : ∀ r ∈ Set.Icc t₀ t_f, transitionMatrix A r t₀ = 1 + ∫ τ in t₀..r, g τ :=
    fun r hr ↦ transitionMatrix_eq_one_add_integral hA_loc (ht₀.trans hr.1) ht₀
  exact (hftc.const_add (1 : Matrix n n ℝ)).congr heq (heq t ht)

private lemma hasDerivWithinAt_ltvObsDerivBlock_mulVec {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} {U : Set ℝ} (hU : IsOpen U) {q : ℕ}
    (hA_loc : IsLocBoundedMeasurable A) (hA : ContDiffOn ℝ (q - 1 : ℕ) A U)
    (hC : ContDiffOn ℝ q C U) {t₀ t_f : ℝ} (hIcc : Set.Icc t₀ t_f ⊆ U) (ht₀ : 0 ≤ t₀)
    {i : ℕ} (hi : i < q) (x : n → ℝ) {t : ℝ} (ht : t ∈ Set.Icc t₀ t_f) :
    HasDerivWithinAt (fun s ↦ ltvObsDerivBlock A C i s *ᵥ (transitionMatrix A s t₀ *ᵥ x))
      (ltvObsDerivBlock A C (i + 1) t *ᵥ (transitionMatrix A t t₀ *ᵥ x)) (Set.Icc t₀ t_f) t := by
  have hLi := contDiffOn_ltvObsDerivBlock hU hA hC i hi.le
  have hLi_diff : ∀ (r : m) (c : n),
      HasDerivWithinAt (fun s ↦ ltvObsDerivBlock A C i s r c)
        (deriv (fun s ↦ ltvObsDerivBlock A C i s r c) t) (Set.Icc t₀ t_f) t := fun r c ↦ by
    have hentry : ContDiffOn ℝ 1 (fun s ↦ ltvObsDerivBlock A C i s r c) U :=
      ((matrixEntryCLM r c).contDiff.comp_contDiffOn hLi).of_le
        (by exact_mod_cast (by omega : 1 ≤ q - i))
    exact ((hentry.differentiableOn one_ne_zero t (hIcc ht)).differentiableAt
      (hU.mem_nhds (hIcc ht))).hasDerivAt.hasDerivWithinAt
  have hΦ := hasDerivWithinAt_transitionMatrix_Icc hA_loc (hA.continuousOn.mono hIcc) ht₀ ht
  let evalCol : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    let _ : FiniteDimensional ℝ (Matrix n n ℝ) :=
      FiniteDimensional.of_injective (LinearEquiv.refl ℝ (n → n → ℝ)).toLinearMap
        (LinearEquiv.refl ℝ (n → n → ℝ)).injective
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ x, map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _,
        map_smul' := fun _ _ ↦ Matrix.smul_mulVec _ _ _ }
  have hy : HasDerivWithinAt (fun s ↦ transitionMatrix A s t₀ *ᵥ x)
      (A t *ᵥ (transitionMatrix A t t₀ *ᵥ x)) (Set.Icc t₀ t_f) t := by
    simpa only [evalCol, Function.comp_def, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec] using
      evalCol.hasFDerivAt.comp_hasDerivWithinAt t hΦ
  rw [hasDerivWithinAt_pi]
  intro r
  have hsum : HasDerivWithinAt
      (fun s ↦ ∑ c : n, ltvObsDerivBlock A C i s r c * (transitionMatrix A s t₀ *ᵥ x) c)
      (∑ c : n, (deriv (fun s ↦ ltvObsDerivBlock A C i s r c) t * (transitionMatrix A t t₀ *ᵥ x) c +
        ltvObsDerivBlock A C i t r c * (A t *ᵥ (transitionMatrix A t t₀ *ᵥ x)) c))
      (Set.Icc t₀ t_f) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun c _ ↦
      (hLi_diff r c).mul (hasDerivWithinAt_pi.mp hy c)
  refine (hsum.congr (fun s _ ↦ by simp [Matrix.mulVec, dotProduct])
    (by simp [Matrix.mulVec, dotProduct])).congr_deriv ?_
  rw [ltvObsDerivBlock_succ, Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec, add_comm]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_add_distrib]

/-- **Differentiable LTV rank criterion (open-domain form).**
If $A$ is locally bounded measurable on $[0, +\infty)$ and $C^{q-1}$ on an open set
$U \supseteq [t_0, t_f]$ ($0 \le t_0 < t_f$), $C$ is $C^q$ on $U$, and `ltvObsDerivMatrix A C q t_a`
has full column rank $|n|$ at some $t_a \in [t_0, t_f]$, then $(A, C)$ is observable on
$[t_0, t_f]$. -/
theorem isObservableOn_of_rank_ltvObsDerivMatrix_eq_card_on {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} {U : Set ℝ} (hU : IsOpen U) {q : ℕ} {t₀ t_f t_a : ℝ}
    (hA_loc : IsLocBoundedMeasurable A) (hA : ContDiffOn ℝ (q - 1 : ℕ) A U)
    (hC : ContDiffOn ℝ q C U) (hIcc : Set.Icc t₀ t_f ⊆ U) (ht₀ : 0 ≤ t₀) (ht₀f : t₀ < t_f)
    (hta : t_a ∈ Set.Icc t₀ t_f)
    (hrank : (ltvObsDerivMatrix A C q t_a).rank = Fintype.card n) :
    IsObservableOn A C t₀ t_f := by
  rw [isObservableOn_iff]
  refine ⟨ht₀f, fun x₁ x₂ hx ↦ sub_eq_zero.mp ?_⟩
  set x : n → ℝ := x₁ - x₂
  have hy_cont : ContinuousOn (fun t ↦ C t *ᵥ (transitionMatrix A t t₀ *ᵥ x)) (Set.Icc t₀ t_f) := by
    have hprod : ContinuousOn (fun t ↦ C t * transitionMatrix A t t₀) (Set.Icc t₀ t_f) :=
      (continuous_fst.matrix_mul continuous_snd).comp_continuousOn
        ((hC.continuousOn.mono hIcc).prodMk (continuous_transitionMatrix_fst A t₀).continuousOn)
    exact ((continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
      (hprod.prodMk (continuousOn_const (c := x)))).congr
      fun t _ ↦ Matrix.mulVec_mulVec x (C t) (transitionMatrix A t t₀)
  have hy_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ t_f),
      C t *ᵥ (transitionMatrix A t t₀ *ᵥ x) = 0 := by
    filter_upwards [hx] with t ht
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ht, sub_self]
  have hL0 : ∀ t ∈ Set.Icc t₀ t_f,
      ltvObsDerivBlock A C 0 t *ᵥ (transitionMatrix A t t₀ *ᵥ x) = 0 := by
    simpa only [ltvObsDerivBlock_zero] using
      eq_zero_on_Icc_of_continuousOn_of_ae_eq_zero ht₀f hy_cont hy_ae
  have hLi : ∀ i ≤ q, ∀ t ∈ Set.Icc t₀ t_f,
      ltvObsDerivBlock A C i t *ᵥ (transitionMatrix A t t₀ *ᵥ x) = 0 := by
    intro i
    induction i with
    | zero => exact fun _ ↦ hL0
    | succ i ih =>
      intro hi t ht
      have ih_all := ih (Nat.le_of_succ_le hi)
      have hd1 := hasDerivWithinAt_ltvObsDerivBlock_mulVec hU hA_loc hA hC hIcc ht₀ hi x ht
      have hd0 : HasDerivWithinAt
          (fun s ↦ ltvObsDerivBlock A C i s *ᵥ (transitionMatrix A s t₀ *ᵥ x))
          0 (Set.Icc t₀ t_f) t :=
        (hasDerivWithinAt_const t (Set.Icc t₀ t_f) (0 : m → ℝ)).congr
          (fun s hs ↦ ih_all s hs) (ih_all t ht)
      exact (uniqueDiffOn_Icc ht₀f t ht).eq_deriv (Set.Icc t₀ t_f) hd1 hd0
  have hLvec : ltvObsDerivMatrix A C q t_a *ᵥ (transitionMatrix A t_a t₀ *ᵥ x) = 0 := by
    ext p
    have hblk := congrFun (hLi p.1 (Nat.le_of_lt_succ p.1.isLt) t_a hta) p.2
    simpa only [Matrix.mulVec, dotProduct, ltvObsDerivMatrix_apply, Pi.zero_apply] using hblk
  have hΦx : transitionMatrix A t_a t₀ *ᵥ x = 0 :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp hrank
      (hLvec.trans (Matrix.mulVec_zero _).symm)
  calc x
    _ = (1 : Matrix n n ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (transitionMatrix A t₀ t_a * transitionMatrix A t_a t₀) *ᵥ x := by
        rw [transitionMatrix_mul_symm]
    _ = transitionMatrix A t₀ t_a *ᵥ (transitionMatrix A t_a t₀ *ᵥ x) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hΦx, Matrix.mulVec_zero]

/-- **Differentiable LTV rank criterion.**
If $C$ is $q$ times continuously differentiable and $A$ is $(q - 1)$ times continuously
differentiable, and `ltvObsDerivMatrix A C q t_a` has full column rank $|n|$ at some
$t_a \in [t_0, t_f]$ ($0 \le t_0 < t_f$), then $(A, C)$ is observable on $[t_0, t_f]$. -/
theorem isObservableOn_of_rank_ltvObsDerivMatrix_eq_card {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} {q : ℕ} {t₀ t_f t_a : ℝ} (hA : ContDiff ℝ (q - 1 : ℕ) A)
    (hC : ContDiff ℝ q C) (ht₀ : 0 ≤ t₀) (ht₀f : t₀ < t_f) (hta : t_a ∈ Set.Icc t₀ t_f)
    (hrank : (ltvObsDerivMatrix A C q t_a).rank = Fintype.card n) :
    IsObservableOn A C t₀ t_f :=
  isObservableOn_of_rank_ltvObsDerivMatrix_eq_card_on isOpen_univ
    (IsLocBoundedMeasurable.of_continuous hA.continuous) hA.contDiffOn hC.contDiffOn
    (Set.subset_univ _) ht₀ ht₀f hta hrank

end LTVRankCriterion

/-! ### Uniform Complete Observability and NUCO Implications -/

section UCOImplications
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma posDef_observabilityGramian_of_smul_one_le {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} {t₀ t_f c : ℝ} (hc : 0 < c)
    (hlow : c • (1 : Matrix n n ℝ) ≤ observabilityGramian A C t₀ t_f) :
    (observabilityGramian A C t₀ t_f).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_observabilityGramian A C t₀ t_f)
    fun v hv ↦ ?_
  rw [star_trivial]
  have hv_pos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Matrix.dotProduct_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  exact lt_of_lt_of_le (mul_pos hc hv_pos)
    ((smul_one_le_observabilityGramian_iff A C t₀ t_f c).mp hlow v)

private lemma observabilityGramian_le_of_bounds {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C) {t σ B_C B_Φ : ℝ}
    (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hBC0 : 0 ≤ B_C) (hC_bnd : ∀ s ∈ Set.Icc t (t + σ), ‖C s‖ ≤ B_C)
    (hΦ_bnd : ∀ s ∈ Set.Icc t (t + σ), ‖transitionMatrix A s t‖ ≤ B_Φ) :
    observabilityGramian A C t (t + σ) ≤ (σ * (B_C * B_Φ) ^ 2 + 1) • (1 : Matrix n n ℝ) := by
  rw [observabilityGramian_le_smul_one_iff]
  intro v
  have hint_sq : IntervalIntegrable
      (fun s ↦ ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ^ 2)
      MeasureTheory.volume t (t + σ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t ≤ t + σ)).mpr
      (integrableOn_obsEnergy hA hC ht (by linarith) v)
  have hle_const : (∫ s in t..(t + σ),
        ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ^ 2) ≤
      ∫ _ in t..(t + σ), (B_C * B_Φ) ^ 2 * (v ⬝ᵥ v) := by
    refine intervalIntegral.integral_mono_on (by linarith) hint_sq intervalIntegrable_const
      fun s hs ↦ ?_
    have hmul_le : ‖C s‖ * ‖transitionMatrix A s t‖ ≤ B_C * B_Φ :=
      mul_le_mul (hC_bnd s hs) (hΦ_bnd s hs) (norm_nonneg _) hBC0
    exact (norm_sq_mulVec_mulVec_le (C s) (transitionMatrix A s t) v).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hmul_le 2)
        (Matrix.dotProduct_self_nonneg v))
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hle_const
  calc v ⬝ᵥ (observabilityGramian A C t (t + σ) *ᵥ v)
    _ = ∫ s in t..(t + σ),
          ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ^ 2 :=
        dotProduct_observabilityGramian_mulVec hA hC ht (by linarith) v
    _ ≤ σ * ((B_C * B_Φ) ^ 2 * (v ⬝ᵥ v)) := hle_const
    _ ≤ (σ * (B_C * B_Φ) ^ 2 + 1) * (v ⬝ᵥ v) := by
        have hv_nn : 0 ≤ v ⬝ᵥ v := Matrix.dotProduct_self_nonneg v
        nlinarith

/-- Every uniformly completely observable pair $(A, C)$ on $[0, +\infty)$ is completely
observable. -/
theorem IsUniformlyCompletelyObservable.isCompletelyObservable {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C)
    (huco : IsUniformlyCompletelyObservable A C) : IsCompletelyObservable A C := by
  obtain ⟨σ, α₀, _, hσ, hα₀, _, hbnd⟩ := (isUniformlyCompletelyObservable_iff A C).mp huco
  rw [isCompletelyObservable_iff_forall_exists_posDef_observabilityGramian hA hC]
  exact fun t₀ ht₀ ↦ ⟨t₀ + σ, lt_add_of_pos_right t₀ hσ,
    posDef_observabilityGramian_of_smul_one_le hα₀ (hbnd t₀ ht₀).1⟩

/-- Every uniformly completely observable pair $(A, C)$ on $[0, +\infty)$ is nonuniformly completely
observable (`IsNUCO`), with zero nonuniformity exponents $\nu_0 = \nu_1 = 0$ and horizon threshold
$\sigma_0(t) = \sigma_{\mathrm{uco}} + t$. -/
theorem IsUniformlyCompletelyObservable.isNUCO {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C)
    (huco : IsUniformlyCompletelyObservable A C) : IsNUCO A C := by
  classical
  obtain ⟨σ_uco, α₀, _, hσ_uco, hα₀, _, hbnd⟩ :=
    (isUniformlyCompletelyObservable_iff A C).mp huco
  have hC_bdd : ∀ σ : ℝ, 0 ≤ σ → ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc 0 (2 * σ), ‖C s‖ ≤ B :=
    fun σ _ ↦ let ⟨B, hB⟩ := hC.2 0 (2 * σ) le_rfl (by linarith)
    ⟨max B 0, le_max_right _ _, fun s hs ↦ (hB s hs).trans (le_max_left _ _)⟩
  have hΦ_bdd : ∀ σ : ℝ, 0 ≤ σ → ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc 0 (2 * σ),
      ∀ t ∈ Set.Icc 0 (2 * σ), ‖transitionMatrix A s t‖ ≤ B := fun σ _ ↦ by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((continuous_transitionMatrix A).continuousOn (s := Set.Icc 0 (2 * σ) ×ˢ Set.Icc 0 (2 * σ)))
    exact ⟨max B 0, le_max_right _ _, fun s hs t ht ↦ (hB (s, t) ⟨hs, ht⟩).trans (le_max_left _ _)⟩
  let bC (σ : ℝ) : ℝ := if hσ : 0 ≤ σ then (hC_bdd σ hσ).choose else 0
  let bΦ (σ : ℝ) : ℝ := if hσ : 0 ≤ σ then (hΦ_bdd σ hσ).choose else 0
  let ϑ₁ (σ : ℝ) : ℝ := σ * (bC σ * bΦ σ) ^ 2 + 1
  rw [isNUCO_iff]
  refine ⟨0, 0, le_rfl, le_rfl, fun _ ↦ α₀, ϑ₁, fun _ _ ↦ hα₀,
    fun s hs ↦ by dsimp only [ϑ₁]; positivity,
    fun t ht ↦ ⟨σ_uco + t, add_pos_of_pos_of_nonneg hσ_uco ht, fun σ hσ ↦ ?_⟩⟩
  have hσ_nonneg : 0 ≤ σ := by linarith
  have hbC_spec : 0 ≤ bC σ ∧ ∀ s ∈ Set.Icc 0 (2 * σ), ‖C s‖ ≤ bC σ := by
    dsimp only [bC]; rw [dite_eq_left hσ_nonneg]; exact (hC_bdd σ hσ_nonneg).choose_spec
  have hbΦ_spec : 0 ≤ bΦ σ ∧ ∀ s ∈ Set.Icc 0 (2 * σ), ∀ r ∈ Set.Icc 0 (2 * σ),
      ‖transitionMatrix A s r‖ ≤ bΦ σ := by
    dsimp only [bΦ]; rw [dite_eq_left hσ_nonneg]; exact (hΦ_bdd σ hσ_nonneg).choose_spec
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  exact ⟨(hbnd t ht).1.trans (observabilityGramian_mono_right hA hC ht (by linarith) (by linarith)),
    observabilityGramian_le_of_bounds hA hC ht hσ_nonneg hbC_spec.1
      (fun s hs ↦ hbC_spec.2 s ⟨ht.trans hs.1, by linarith [hs.2]⟩)
      (fun s hs ↦ hbΦ_spec.2 s ⟨ht.trans hs.1, by linarith [hs.2]⟩ t ⟨ht, by linarith⟩)⟩

/-- If $A$ and $C$ are uniformly bounded on $[0, +\infty)$ and satisfy a uniform lower Gramian bound
$\alpha_0 I \le M(t, t + \sigma)$ for some $\sigma > 0$, $\alpha_0 > 0$, then $(A, C)$ is uniformly
completely observable (`IsUniformlyCompletelyObservable`). -/
theorem isUniformlyCompletelyObservable_of_bounded_and_lower_bound {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C)
    (hAbnd : ∃ M_A : ℝ, ∀ t : ℝ, 0 ≤ t → ‖A t‖ ≤ M_A)
    (hCbnd : ∃ M_C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖C t‖ ≤ M_C)
    (hlow : ∃ σ α₀ : ℝ, 0 < σ ∧ 0 < α₀ ∧
      ∀ t : ℝ, 0 ≤ t → α₀ • (1 : Matrix n n ℝ) ≤ observabilityGramian A C t (t + σ)) :
    IsUniformlyCompletelyObservable A C := by
  obtain ⟨M_A, hMA⟩ := hAbnd
  obtain ⟨M_C, hMC⟩ := hCbnd
  obtain ⟨σ, α₀, hσ, hα₀, hlow⟩ := hlow
  let M_A' : ℝ := max M_A 0
  let M_C' : ℝ := max M_C 0
  let α₁ : ℝ := σ * (M_C' * Real.exp (M_A' * σ)) ^ 2 + 1
  rw [isUniformlyCompletelyObservable_iff]
  refine ⟨σ, α₀, α₁, hσ, hα₀, by dsimp only [α₁]; positivity, fun t ht ↦ ⟨hlow t ht, ?_⟩⟩
  exact observabilityGramian_le_of_bounds hA hC ht hσ.le (le_max_right _ _)
    (fun s hs ↦ (hMC s (ht.trans hs.1)).trans (le_max_left _ _))
    (fun s hs ↦ (norm_transitionMatrix_le_exp hA ht hs.1 (le_max_right _ _)
      fun τ hτ ↦ (hMA τ (ht.trans hτ.1)).trans (le_max_left _ _)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (le_max_right _ _))))

/-- Every nonuniformly completely observable pair $(A, C)$ on $[0, +\infty)$ is completely
observable. -/
theorem IsNUCO.isCompletelyObservable {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C) (hnuco : IsNUCO A C) :
    IsCompletelyObservable A C := by
  obtain ⟨ν₀, _, _, _, ϑ₀, _, hϑ₀, _, hbnd⟩ := (isNUCO_iff A C).mp hnuco
  rw [isCompletelyObservable_iff_forall_exists_posDef_observabilityGramian hA hC]
  intro t₀ ht₀
  obtain ⟨σ₀, hσ₀, hM⟩ := hbnd t₀ ht₀
  exact ⟨t₀ + σ₀, lt_add_of_pos_right t₀ hσ₀, posDef_observabilityGramian_of_smul_one_le
    (mul_pos (hϑ₀ σ₀ hσ₀.le) (Real.exp_pos _)) (hM σ₀ le_rfl).1⟩

/-- When the NUCO exponents vanish ($\nu_0 = \nu_1 = 0$) and the horizon threshold $\sigma_0$ is
constant across $t \ge 0$, `IsNUCO` specializes back to `IsUniformlyCompletelyObservable`. -/
theorem isUniformlyCompletelyObservable_of_nuco_zero_const_sigma {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} {ϑ₀ ϑ₁ : ℝ → ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hϑ₀ : ∀ s : ℝ, 0 ≤ s → 0 < ϑ₀ s) (hϑ₁ : ∀ s : ℝ, 0 ≤ s → 0 < ϑ₁ s)
    (hbnd : ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ₀ ≤ σ →
      (ϑ₀ σ * Real.exp (-2 * 0 * t)) • (1 : Matrix n n ℝ) ≤ observabilityGramian A C t (t + σ) ∧
        observabilityGramian A C t (t + σ) ≤
          (ϑ₁ σ * Real.exp (2 * 0 * t)) • (1 : Matrix n n ℝ)) :
    IsUniformlyCompletelyObservable A C := by
  rw [isUniformlyCompletelyObservable_iff]
  refine ⟨σ₀, ϑ₀ σ₀, ϑ₁ σ₀, hσ₀, hϑ₀ σ₀ hσ₀.le, hϑ₁ σ₀ hσ₀.le, fun t ht ↦ ?_⟩
  simpa using hbnd t ht σ₀ le_rfl

end UCOImplications

end Papers.arxiv_2410_04656
