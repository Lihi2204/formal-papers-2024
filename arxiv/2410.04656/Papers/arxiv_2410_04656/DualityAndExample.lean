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

public import Papers.arxiv_2410_04656.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonuniform Complete Observability: Duality and Examples

Formalization of Section 3 of `arXiv:2410.04656v1`: single-exponent and uniform complete
observability equivalences, complete observability from NUCO, Gramian and bounded-growth duality
between NUCO and NUCC, quantitative NUCO bounds, and Section 3.2 counterexamples.

## Main declarations

* `Papers.arxiv_2410_04656.isNUCO_iff_equal_exponents`,
  `Papers.arxiv_2410_04656.isUniformlyCompletelyObservable_of_nuco_zero_const_sigma`,
  `Papers.arxiv_2410_04656.isUniformlyCompletelyObservable_iff_nuco_zero_const_sigma_of_bounded`,
  `Papers.arxiv_2410_04656.IsNUCO.isCompletelyObservable`: single-exponent NUCO, uniform
  complete observability equivalences, and complete observability from NUCO.
* `Papers.arxiv_2410_04656.observabilityGramian_eq_controllabilityGramian_dual`,
  `Papers.arxiv_2410_04656.HasNonuniformBoundedGrowthWith.neg_transpose`,
  `Papers.arxiv_2410_04656.HasNonuniformBoundedGrowth.neg_transpose`,
  `Papers.arxiv_2410_04656.hasControllabilityGramianKAt_of_WAt_and_nubg`,
  `Papers.arxiv_2410_04656.isNUCO_iff_isNUCC_dual`: Gramian and bounded-growth duality between
  NUCO and NUCC.
* `Papers.arxiv_2410_04656.observabilityGramian_bounds_of_nubg`,
  `Papers.arxiv_2410_04656.isNUCO_of_nubg_and_output_bounds`,
  `Papers.arxiv_2410_04656.isNUCO_of_nubg_and_const_output`: quantitative NUCO bounds.
* `Papers.arxiv_2410_04656.section32_upper_bound_counterexample`,
  `Papers.arxiv_2410_04656.section32_lower_bound_counterexample`: counterexamples to the literal
  Section 3.2 exponent and $c_0^2, c_1^2$ bound formulas.

## Source correspondence

* Section 3, Remark 3.1 (a)–(c) (lines 303–313).
* Section 3.1 (`\eqref{RelacionObsCont}`, lines 341–367, Theorem 3.1 `\label{dualidad}`).
* Section 3.2 (lines 369–422).

## Formalization Notes

In Section 3.2 of `arXiv:2410.04656v1` (lines 391–419), $c_0, c_1$ are squared to $c_0^2, c_1^2$
and transition-matrix exponent swaps shift the $\sigma$-rate from $a + \gamma_1$ to
$a + \varepsilon + \gamma_1$ in $\vartheta_1$ and from $a + \varepsilon + \gamma_0$ to
$a + \gamma_0$ in $\vartheta_0$. We formalize the sharp repaired bounds and counterexamples.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2410_04656

section Helpers

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_norm_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    v ⬝ᵥ v = ‖(EuclideanSpace.equiv n ℝ).symm v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self,
    EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv]

private lemma norm_sq_mulVec_eq_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖(EuclideanSpace.equiv m ℝ).symm (M *ᵥ v)‖ ^ 2 = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by
  symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_self_eq_norm_sq]

private lemma norm_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma mulVec_norm_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖(EuclideanSpace.equiv m ℝ).symm (M *ᵥ v)‖ ^ 2 ≤ ‖M‖ ^ 2 * (v ⬝ᵥ v) := by
  have h : ‖(EuclideanSpace.equiv m ℝ).symm (M *ᵥ v)‖ ≤
      ‖M‖ * ‖(EuclideanSpace.equiv n ℝ).symm v‖ := by
    simpa only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] using
      Matrix.l2_opNorm_mulVec M ((EuclideanSpace.equiv n ℝ).symm v)
  rw [dotProduct_self_eq_norm_sq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h 2

private lemma le_dotProduct_mulVec_of_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {c : ℝ} (h : c • (1 : Matrix n n ℝ) ≤ M) (v : n → ℝ) :
    c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] using (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v

private lemma dotProduct_mulVec_le_of_le_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {c : ℝ} (h : M ≤ c • (1 : Matrix n n ℝ)) (v : n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] using (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v

private lemma integral_exp_mul {r a b : ℝ} (hr : r ≠ 0) :
    ∫ s in a..b, Real.exp (r * s) = (Real.exp (r * b) - Real.exp (r * a)) / r := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ Real.exp (r * x) / r) (Real.exp (r * s)) s := fun s _ ↦ by
    simpa [mul_div_cancel_left₀ _ hr, mul_comm] using
      (((hasDerivAt_id s).const_mul r).exp).div_const r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]; ring

private lemma const_mul_exp_le_integral_of_le {f : ℝ → ℝ} {c r t σ : ℝ} (hσ : 0 ≤ σ) (hr : r ≠ 0)
    (hf : IntervalIntegrable f volume t (t + σ))
    (hpt : ∀ s ∈ Set.Icc t (t + σ), c * Real.exp (r * s) ≤ f s) :
    c * ((Real.exp (r * (t + σ)) - Real.exp (r * t)) / r) ≤ ∫ s in t..t + σ, f s := by
  have hmono := intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) t (t + σ) :
      IntervalIntegrable (fun s ↦ c * Real.exp (r * s)) volume t (t + σ)) hf hpt
  rwa [intervalIntegral.integral_const_mul, integral_exp_mul hr] at hmono

private lemma integral_le_const_mul_exp_of_le {f : ℝ → ℝ} {c r t σ : ℝ} (hσ : 0 ≤ σ) (hr : r ≠ 0)
    (hf : IntervalIntegrable f volume t (t + σ))
    (hpt : ∀ s ∈ Set.Icc t (t + σ), f s ≤ c * Real.exp (r * s)) :
    (∫ s in t..t + σ, f s) ≤ c * ((Real.exp (r * (t + σ)) - Real.exp (r * t)) / r) := by
  have hmono := intervalIntegral.integral_mono_on (by linarith) hf
    (Continuous.intervalIntegrable (by fun_prop) t (t + σ) :
      IntervalIntegrable (fun s ↦ c * Real.exp (r * s)) volume t (t + σ)) hpt
  rwa [intervalIntegral.integral_const_mul, integral_exp_mul hr] at hmono

private lemma intervalIntegrable_obsEnergy {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ} (hC : IsLocBoundedMeasurable C)
    {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) (v : n → ℝ) :
    IntervalIntegrable (fun s ↦
      ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ^ 2)
      volume t (t + σ) := by
  classical
  have hG : IntegrableOn (fun s ↦ (transitionMatrix A s t)ᵀ * (C s)ᵀ * C s *
      transitionMatrix A s t) (Set.Icc t (t + σ)) :=
    ((((IsLocBoundedMeasurable.of_continuous (continuous_transitionMatrix_fst A t).matrix_transpose
      ).mul hC.transpose).mul hC).mul (IsLocBoundedMeasurable.of_continuous
        (continuous_transitionMatrix_fst A t))).integrableOn_Icc ht (by linarith)
  have _ : FiniteDimensional ℝ (Matrix n n ℝ) := FiniteDimensional.of_injective
    (LinearEquiv.refl ℝ (n → n → ℝ)).toLinearMap (LinearEquiv.refl ℝ (n → n → ℝ)).injective
  let q : Matrix n n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v),
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add],
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
    (IntegrableOn.congr_fun (q.integrable_comp hG) (fun s _ ↦ ?_) measurableSet_Icc)
  change v ⬝ᵥ (((transitionMatrix A s t)ᵀ * (C s)ᵀ * C s * transitionMatrix A s t) *ᵥ v) = _
  rw [show (transitionMatrix A s t)ᵀ * (C s)ᵀ * C s * transitionMatrix A s t =
    (C s * transitionMatrix A s t)ᵀ * (C s * transitionMatrix A s t) by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc],
    ← norm_sq_mulVec_eq_dotProduct, Matrix.mulVec_mulVec]

private lemma transitionMatrix_norm_le_exp_of_bounded {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : IsLocBoundedMeasurable A) {M_A : ℝ}
    (hbA : ∀ r : ℝ, 0 ≤ r → ‖A r‖ ≤ M_A) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    ‖transitionMatrix A s t‖ ≤ Real.exp (M_A * (s - t)) := by
  have hone : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [show (1 : Matrix n n ℝ) = Matrix.diagonal (fun _ ↦ 1) by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply], Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  simpa only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t) M_A] using
    ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (u := fun r ↦ ‖transitionMatrix A r t‖)
      (k := fun _ ↦ M_A) (a := t) (b := s) (C := 1)
      (continuous_transitionMatrix_fst A t).norm.continuousOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ (norm_nonneg (A 0)).trans (hbA 0 le_rfl))
      (fun r hr ↦ by
        rw [transitionMatrix_eq_one_add_integral hA (ht.trans hr.1) ht]
        exact (norm_add_le _ _).trans (add_le_add hone (intervalIntegral.norm_integral_le_of_norm_le
          hr.1 (Eventually.of_forall fun τ hτ ↦ (Matrix.l2_opNorm_mul (A τ) _).trans
            (mul_le_mul_of_nonneg_right (hbA τ (ht.trans hτ.1.le)) (norm_nonneg _)))
          ((continuous_const.mul
            (continuous_transitionMatrix_fst A t).norm).intervalIntegrable t r)))) s ⟨hts, le_rfl⟩

private lemma diagConst_fin1_transitionMatrix (a₀ : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    transitionMatrix (fun _ ↦ Matrix.diagonal (fun _ : Fin 1 ↦ a₀)) t s =
      Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp (a₀ * (t - s))) := by
  rw [transitionMatrix_const _ ht hs,
    show (t - s) • Matrix.diagonal (fun _ : Fin 1 ↦ a₀) =
      Matrix.diagonal (algebraMap ℝ (Fin 1 → ℝ) (a₀ * (t - s))) by
      ext i j; simp [Matrix.diagonal_apply, mul_comm],
    Matrix.exp_diagonal, ← NormedSpace.algebraMap_exp_comm (𝔸 := Fin 1 → ℝ), ← Real.exp_eq_exp_ℝ]
  rfl

private lemma diagConst_fin1_nubg (a₀ K₀ a ε : ℝ) (hK₀ : 1 ≤ K₀) (ha : 0 < a) (hε : 0 < ε)
    (h1 : a₀ ≤ a) (h2 : -a₀ ≤ a + ε) :
    HasNonuniformBoundedGrowthWith (fun _ ↦ Matrix.diagonal (fun _ : Fin 1 ↦ a₀)) K₀ a ε := by
  rw [hasNonuniformBoundedGrowthWith_iff]; refine ⟨by linarith, ha, hε, fun t ht τ hτ ↦ ?_⟩
  rw [diagConst_fin1_transitionMatrix a₀ ht hτ, Matrix.l2_opNorm_diagonal]
  have hpi : ‖fun _ : Fin 1 ↦ Real.exp (a₀ * (t - τ))‖ = Real.exp (a₀ * (t - τ)) :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun _ ↦
      by rw [Real.norm_of_nonneg (Real.exp_pos _).le])
      (by simp [Real.norm_of_nonneg (Real.exp_pos _).le])
  have hexp : a₀ * (t - τ) ≤ ε * τ + a * |t - τ| := by
    rcases le_total τ t with hτt | htτ
    · rw [abs_of_nonneg (sub_nonneg.mpr hτt)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hτt), mul_nonneg hε.le hτ]
    · rw [abs_of_nonpos (sub_nonpos.mpr htτ)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr htτ), mul_nonneg hε.le ht]
  rw [hpi]
  calc Real.exp (a₀ * (t - τ))
    _ ≤ 1 * Real.exp (ε * τ) * Real.exp (a * |t - τ|) := by
        rw [one_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr hexp
    _ ≤ K₀ * Real.exp (ε * τ) * Real.exp (a * |t - τ|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₀ (Real.exp_pos _).le)
          (Real.exp_pos _).le

private lemma diagConst_fin1_gramian (a₀ : ℝ) {C : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    (hC : IsLocBoundedMeasurable C) {σ : ℝ} (hσ : 0 ≤ σ) :
    observabilityGramian (fun _ ↦ Matrix.diagonal (fun _ : Fin 1 ↦ a₀)) C 0 σ 0 0 =
      ∫ s in (0 : ℝ)..σ, (C s 0 0) ^ 2 * Real.exp (2 * a₀ * s) := by
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal (fun _ : Fin 1 ↦ a₀)
  let v : Fin 1 → ℝ := fun _ ↦ 1
  rw [show observabilityGramian A C 0 σ 0 0 = v ⬝ᵥ (observabilityGramian A C 0 σ *ᵥ v) by
      simp [v, dotProduct, Matrix.mulVec],
    dotProduct_observabilityGramian_mulVec (isLocBoundedMeasurable_const _) hC le_rfl hσ v]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [diagConst_fin1_transitionMatrix a₀ (Set.uIcc_subset_Icc ⟨le_rfl, hσ⟩ ⟨hσ, le_rfl⟩ hs).1
    le_rfl, EuclideanSpace.norm_sq_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, Matrix.mulVec, dotProduct,
    Matrix.diagonal_apply_eq, sub_zero, v, mul_one]
  rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

private lemma fin1_posSemidef_iff (M : Matrix (Fin 1) (Fin 1) ℝ) : M.PosSemidef ↔ 0 ≤ M 0 0 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ ↦ by simpa [star_trivial, dotProduct, Matrix.mulVec] using h (fun _ ↦ 1),
    fun h0 ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]
  · simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec]
    nlinarith [sq_nonneg (v 0)]

private lemma smul_one_le_fin1_iff (M : Matrix (Fin 1) (Fin 1) ℝ) (c : ℝ) :
    c • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ M ↔ c ≤ M 0 0 := by
  rw [Matrix.le_iff, fin1_posSemidef_iff]; simp [sub_nonneg]

private lemma le_smul_one_fin1_iff (M : Matrix (Fin 1) (Fin 1) ℝ) (c : ℝ) :
    M ≤ c • (1 : Matrix (Fin 1) (Fin 1) ℝ) ↔ M 0 0 ≤ c := by
  rw [Matrix.le_iff, fin1_posSemidef_iff]; simp [sub_nonneg]

end Helpers

/-! ### Section 3 Basic Properties of Nonuniform Complete Observability -/

section Remark31
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Nonuniform complete observability holds with independent nonuniformity exponents $\nu_0, \nu_1$
if and only if it holds with a single common exponent $\omega \ge 0$. -/
theorem isNUCO_iff_equal_exponents (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ) :
    IsNUCO A C ↔
      ∃ ω : ℝ, 0 ≤ ω ∧
        ∃ ϑ₀ ϑ₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < ϑ₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < ϑ₁ s) ∧
          ∀ t : ℝ, 0 ≤ t → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
            (ϑ₀ σ * Real.exp (-2 * ω * t)) • (1 : Matrix n n ℝ) ≤
                observabilityGramian A C t (t + σ) ∧
              observabilityGramian A C t (t + σ) ≤
                (ϑ₁ σ * Real.exp (2 * ω * t)) • (1 : Matrix n n ℝ) := by
  rw [isNUCO_iff]
  refine ⟨fun ⟨ν₀, ν₁, hν₀, hν₁, ϑ₀, ϑ₁, hϑ₀, hϑ₁, hobs⟩ ↦ ?_,
    fun ⟨ω, hω, ϑ₀, ϑ₁, hϑ₀, hϑ₁, hobs⟩ ↦ ⟨ω, ω, hω, hω, ϑ₀, ϑ₁, hϑ₀, hϑ₁, hobs⟩⟩
  refine ⟨max ν₀ ν₁, le_max_of_le_left hν₀, ϑ₀, ϑ₁, hϑ₀, hϑ₁, fun t ht ↦ ?_⟩
  obtain ⟨σ₀, hσ₀, hbnd⟩ := hobs t ht; refine ⟨σ₀, hσ₀, fun σ hσ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbnd σ hσ
  have hc₀ : ϑ₀ σ * Real.exp (-2 * max ν₀ ν₁ * t) ≤ ϑ₀ σ * Real.exp (-2 * ν₀ * t) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [le_max_left ν₀ ν₁]))
      (hϑ₀ σ (hσ₀.le.trans hσ)).le
  have hc₁ : ϑ₁ σ * Real.exp (2 * ν₁ * t) ≤ ϑ₁ σ * Real.exp (2 * max ν₀ ν₁ * t) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [le_max_right ν₀ ν₁]))
      (hϑ₁ σ (hσ₀.le.trans hσ)).le
  exact ⟨(smul_one_le_observabilityGramian_iff A C t (t + σ) _).mpr fun v ↦
      (mul_le_mul_of_nonneg_right hc₀ (dotProduct_self_nonneg v)).trans
        ((smul_one_le_observabilityGramian_iff A C t (t + σ) _).mp hlo v),
    (observabilityGramian_le_smul_one_iff A C t (t + σ) _).mpr fun v ↦
      ((observabilityGramian_le_smul_one_iff A C t (t + σ) _).mp hhi v).trans
        (mul_le_mul_of_nonneg_right hc₁ (dotProduct_self_nonneg v))⟩

/-- Remark 3.1 (b): nonuniform complete observability with zero nonuniformity exponents
($\nu_0 = \nu_1 = 0$) and a time-independent horizon threshold $\bar{\sigma} > 0$ implies uniform
complete observability. -/
theorem remark31b_uco_of_nuco_zero_const_sigma
    {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (h : ∃ σ_bar : ℝ, 0 < σ_bar ∧
      ∃ ϑ₀ ϑ₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < ϑ₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < ϑ₁ s) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ_bar ≤ σ →
          ϑ₀ σ • (1 : Matrix n n ℝ) ≤ observabilityGramian A C t (t + σ) ∧
            observabilityGramian A C t (t + σ) ≤ ϑ₁ σ • (1 : Matrix n n ℝ)) :
    IsUniformlyCompletelyObservable A C := by
  obtain ⟨σ_bar, hσ, ϑ₀, ϑ₁, hϑ₀, hϑ₁, hbnd⟩ := h
  exact (isUniformlyCompletelyObservable_iff A C).mpr ⟨σ_bar, ϑ₀ σ_bar, ϑ₁ σ_bar, hσ,
    hϑ₀ σ_bar hσ.le, hϑ₁ σ_bar hσ.le, fun t ht ↦ hbnd t ht σ_bar le_rfl⟩

/-- When $A$ and $C$ are locally bounded measurable and uniformly bounded on $[0, +\infty)$, uniform
complete observability is equivalent to the zero-nonuniformity, constant-horizon NUCO condition. -/
theorem isUniformlyCompletelyObservable_iff_nuco_zero_const_sigma_of_bounded
    {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C)
    (hbA : ∃ M_A : ℝ, ∀ t : ℝ, 0 ≤ t → ‖A t‖ ≤ M_A)
    (hbC : ∃ M_C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖C t‖ ≤ M_C) :
    IsUniformlyCompletelyObservable A C ↔
      ∃ σ_bar : ℝ, 0 < σ_bar ∧
        ∃ ϑ₀ ϑ₁ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ s → 0 < ϑ₀ s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < ϑ₁ s) ∧
          ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, σ_bar ≤ σ →
            ϑ₀ σ • (1 : Matrix n n ℝ) ≤ observabilityGramian A C t (t + σ) ∧
              observabilityGramian A C t (t + σ) ≤ ϑ₁ σ • (1 : Matrix n n ℝ) := by
  refine ⟨fun hUCO ↦ ?_, remark31b_uco_of_nuco_zero_const_sigma⟩
  obtain ⟨σ_bar, α₀, α₁, hσ_bar, hα₀, hα₁, huco⟩ :=
    (isUniformlyCompletelyObservable_iff A C).mp hUCO
  obtain ⟨M_A, hM_A⟩ := hbA; obtain ⟨M_C, hM_C⟩ := hbC
  have hMA0 : 0 ≤ M_A := (norm_nonneg (A 0)).trans (hM_A 0 le_rfl)
  refine ⟨σ_bar, hσ_bar, fun _ ↦ α₀, fun s ↦ α₁ + M_C ^ 2 * Real.exp (2 * M_A * s) * s,
    fun _ _ ↦ hα₀, fun s hs ↦ by positivity, fun t ht σ hσ ↦ ⟨?_, ?_⟩⟩
  · exact (huco t ht).1.trans (observabilityGramian_mono_right hA hC ht (by linarith) (by linarith))
  · have hσ0 : 0 ≤ σ := hσ_bar.le.trans hσ
    rw [observabilityGramian_le_smul_one_iff]; intro v
    rw [dotProduct_observabilityGramian_mulVec hA hC ht (by linarith) v]
    have hpt : ∀ s ∈ Set.Icc t (t + σ),
        ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ^ 2 ≤
          M_C ^ 2 * Real.exp (2 * M_A * σ) * (v ⬝ᵥ v) := fun s hs ↦ by
      have hΦ_sq : ‖transitionMatrix A s t‖ ^ 2 ≤ Real.exp (2 * M_A * σ) :=
        (pow_le_pow_left₀ (norm_nonneg _)
          ((transitionMatrix_norm_le_exp_of_bounded hA hM_A ht hs.1).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show s - t ≤ σ by linarith [hs.2])
              hMA0))) 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
      refine (mulVec_norm_sq_le (C s) (transitionMatrix A s t *ᵥ v)).trans ?_
      rw [dotProduct_self_eq_norm_sq]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM_C s (ht.trans hs.1)) 2)
        ((mulVec_norm_sq_le (transitionMatrix A s t) v).trans
          (mul_le_mul_of_nonneg_right hΦ_sq (dotProduct_self_nonneg v)))
        (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    have hint := intervalIntegral.integral_mono_on (by linarith : t ≤ t + σ)
      (intervalIntegrable_obsEnergy hC ht hσ0 v) intervalIntegrable_const hpt
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint
    linarith [mul_nonneg hα₁.le (dotProduct_self_nonneg v),
      show σ * (M_C ^ 2 * Real.exp (2 * M_A * σ) * (v ⬝ᵥ v)) =
        M_C ^ 2 * Real.exp (2 * M_A * σ) * σ * (v ⬝ᵥ v) by ring]

/-- Remark 3.1 (c): nonuniform complete observability implies complete observability when $A$ and
$C$ are locally bounded measurable on $[0, +\infty)$. -/
theorem remark31c_isCompletelyObservable_of_isNUCO {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C) (h : IsNUCO A C) :
    IsCompletelyObservable A C := by
  obtain ⟨ν₀, _, _, _, ϑ₀, _, hϑ₀, _, hobs⟩ := (isNUCO_iff A C).mp h
  rw [isCompletelyObservable_iff]; intro t₀ ht₀
  obtain ⟨σ₀, hσ₀, hbnd⟩ := hobs t₀ ht₀; rw [isObservableAt_iff]
  refine ⟨t₀ + σ₀, (isObservableOn_iff A C t₀ (t₀ + σ₀)).mpr ⟨by linarith, fun x₁ x₂ heq ↦ ?_⟩⟩
  set v : n → ℝ := x₁ - x₂
  have hzero : v ⬝ᵥ (observabilityGramian A C t₀ (t₀ + σ₀) *ᵥ v) = 0 := by
    rw [dotProduct_observabilityGramian_mulVec hA hC ht₀ (by linarith) v,
      intervalIntegral.integral_of_le (by linarith)]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) heq] with s hs
    have hCv : C s *ᵥ (transitionMatrix A s t₀ *ᵥ v) = 0 := by
      dsimp only [v]; rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hs, sub_self]
    simp [hCv]
  have hlo := (smul_one_le_observabilityGramian_iff A C t₀ (t₀ + σ₀) _).mp (hbnd σ₀ le_rfl).1 v
  rw [hzero] at hlo
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hlo (mul_pos (hϑ₀ σ₀ hσ₀.le) (Real.exp_pos _)))
    (dotProduct_self_nonneg v)))

end Remark31

/-! ### Section 3.1 Duality Between Observability and Controllability -/

section Section31Duality
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Exact Gramian duality $M_{(A, C)}(t_0, t_1) = W_{(-A^\top, C^\top)}(t_0, t_1)$. -/
theorem observabilityGramian_eq_controllabilityGramian_dual (A : ℝ → Matrix n n ℝ)
    (C : ℝ → Matrix m n ℝ) (t₀ t₁ : ℝ) :
    observabilityGramian A C t₀ t₁ =
      controllabilityGramian (fun r ↦ -(A r)ᵀ) (fun r ↦ (C r)ᵀ) t₀ t₁ := by
  rw [controllabilityGramian_eq_observabilityGramian_dual,
    show (fun r ↦ -(-(A r)ᵀ)ᵀ) = A by ext r i j; simp,
    show (fun r ↦ ((C r)ᵀ)ᵀ) = C by ext r i j; simp]

/-- Nonuniform bounded growth with constants $(K_0, a, \varepsilon)$ transfers to the dual
plant $-A^\top$ with constants $(K_0, a + \varepsilon, \varepsilon)$. -/
theorem HasNonuniformBoundedGrowthWith.neg_transpose {A : ℝ → Matrix n n ℝ} {K₀ a ε : ℝ}
    (h : HasNonuniformBoundedGrowthWith A K₀ a ε) :
    HasNonuniformBoundedGrowthWith (fun r ↦ -(A r)ᵀ) K₀ (a + ε) ε := by
  obtain ⟨hK₀, ha, hε, hbnd⟩ := (hasNonuniformBoundedGrowthWith_iff A K₀ a ε).mp h
  rw [hasNonuniformBoundedGrowthWith_iff]
  refine ⟨hK₀, add_pos ha hε, hε, fun t ht τ hτ ↦ ?_⟩
  rw [transitionMatrix_neg_transpose, norm_transpose]
  refine (hbnd τ hτ t ht).trans ?_
  have hexp : ε * t + a * |τ - t| ≤ ε * τ + (a + ε) * |t - τ| := by
    rw [abs_sub_comm τ t]; nlinarith [le_abs_self (t - τ)]
  rw [mul_assoc K₀, ← Real.exp_add, mul_assoc K₀, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hK₀.le

/-- Nonuniform bounded growth of $A$ implies nonuniform bounded growth of $-A^\top$. -/
theorem HasNonuniformBoundedGrowth.neg_transpose {A : ℝ → Matrix n n ℝ}
    (h : HasNonuniformBoundedGrowth A) : HasNonuniformBoundedGrowth (fun r ↦ -(A r)ᵀ) := by
  obtain ⟨K₀, a, ε, hwith⟩ := (hasNonuniformBoundedGrowth_iff A).mp h
  exact (hasNonuniformBoundedGrowth_iff _).mpr ⟨K₀, a + ε, ε, hwith.neg_transpose⟩

/-- Under nonuniform bounded growth of $A$, the $W$-Gramian sandwich at $\sigma_0$ implies the
pushed $K$-Gramian sandwich at the same $\sigma_0$. -/
theorem hasControllabilityGramianKAt_of_WAt_and_nubg {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {σ₀ : ℝ → ℝ} (hN : HasNonuniformBoundedGrowth A)
    (hW : HasControllabilityGramianWAt A B σ₀) : HasControllabilityGramianKAt A B σ₀ := by
  obtain ⟨K₀, a, ε, hwith⟩ := (hasNonuniformBoundedGrowth_iff A).mp hN
  obtain ⟨hK₀, _, hε, hΦ⟩ := (hasNonuniformBoundedGrowthWith_iff A K₀ a ε).mp hwith
  obtain ⟨hσ₀, μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, hWbnd⟩ :=
    (hasControllabilityGramianWAt_iff A B σ₀).mp hW
  rw [hasControllabilityGramianKAt_iff]
  refine ⟨hσ₀, μ₀ + ε, μ₁ + ε, add_nonneg hμ₀ hε.le, add_nonneg hμ₁ hε.le,
    fun s ↦ α₀ s / K₀ ^ 2 * Real.exp (-2 * (a + ε) * s),
    fun s ↦ K₀ ^ 2 * α₁ s * Real.exp (2 * a * s),
    fun s hs ↦ by positivity [hα₀ s hs], fun s hs ↦ by positivity [hα₁ s hs], fun t ht σ hσ ↦ ?_⟩
  have hσ_pos : 0 < σ := (hσ₀ t ht).trans_le hσ; have htσ : 0 ≤ t + σ := by linarith
  obtain ⟨hWlo, hWhi⟩ := hWbnd t ht σ hσ
  have hquad : ∀ v : n → ℝ, v ⬝ᵥ (pushedControllabilityGramian A B t σ *ᵥ v) =
      ((transitionMatrix A (t + σ) t)ᵀ *ᵥ v) ⬝ᵥ
        (controllabilityGramian A B t (t + σ) *ᵥ ((transitionMatrix A (t + σ) t)ᵀ *ᵥ v)) :=
    fun v ↦ by rw [pushedControllabilityGramian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
  refine ⟨(smul_one_le_pushedControllabilityGramian_iff A B t σ _).mpr fun v ↦ ?_,
    (pushedControllabilityGramian_le_smul_one_iff A B t σ _).mpr fun v ↦ ?_⟩
  · set w : n → ℝ := (transitionMatrix A (t + σ) t)ᵀ *ᵥ v
    have hΦ_inv : ‖(transitionMatrix A t (t + σ))ᵀ‖ ≤ K₀ * Real.exp (ε * t + (a + ε) * σ) := by
      rw [norm_transpose]; refine (hΦ t ht (t + σ) htσ).trans_eq ?_
      rw [show |t - (t + σ)| = σ by rw [sub_add_cancel_left, abs_neg, abs_of_pos hσ_pos],
        mul_assoc, ← Real.exp_add]; congr 2; ring
    have hv_le_w : v ⬝ᵥ v ≤ K₀ ^ 2 * Real.exp (2 * ε * t + 2 * (a + ε) * σ) * (w ⬝ᵥ w) := by
      have hid : v = (transitionMatrix A t (t + σ))ᵀ *ᵥ w := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, transitionMatrix_mul_symm,
          Matrix.transpose_one, Matrix.one_mulVec]
      have hsq : ‖(EuclideanSpace.equiv n ℝ).symm v‖ ^ 2 ≤
          ‖(transitionMatrix A t (t + σ))ᵀ‖ ^ 2 * (w ⬝ᵥ w) := by
        conv_lhs => rw [hid]
        exact mulVec_norm_sq_le _ w
      have hΦ2 : ‖(transitionMatrix A t (t + σ))ᵀ‖ ^ 2 ≤
          K₀ ^ 2 * Real.exp (2 * ε * t + 2 * (a + ε) * σ) :=
        (pow_le_pow_left₀ (norm_nonneg _) hΦ_inv 2).trans_eq
          (by simp only [mul_pow, ← Real.exp_nat_mul]; ring_nf)
      rw [dotProduct_self_eq_norm_sq v]
      exact hsq.trans (mul_le_mul_of_nonneg_right hΦ2 (dotProduct_self_nonneg w))
    have hc : Real.exp (-2 * (μ₀ + ε) * t) * (α₀ σ / K₀ ^ 2 * Real.exp (-2 * (a + ε) * σ)) *
        (K₀ ^ 2 * Real.exp (2 * ε * t + 2 * (a + ε) * σ)) = Real.exp (-2 * μ₀ * t) * α₀ σ := by
      rw [show Real.exp (-2 * (μ₀ + ε) * t) * (α₀ σ / K₀ ^ 2 * Real.exp (-2 * (a + ε) * σ)) *
          (K₀ ^ 2 * Real.exp (2 * ε * t + 2 * (a + ε) * σ)) = α₀ σ * (K₀ ^ 2 / K₀ ^ 2) *
          (Real.exp (-2 * (μ₀ + ε) * t) *
            (Real.exp (-2 * (a + ε) * σ) * Real.exp (2 * ε * t + 2 * (a + ε) * σ))) by ring,
        div_self (pow_ne_zero 2 hK₀.ne'), mul_one, ← Real.exp_add, ← Real.exp_add,
        show -2 * (μ₀ + ε) * t + (-2 * (a + ε) * σ + (2 * ε * t + 2 * (a + ε) * σ)) =
          -2 * μ₀ * t by ring, mul_comm (α₀ σ)]
    exact ((mul_le_mul_of_nonneg_left hv_le_w (by positivity [hα₀ σ hσ_pos.le])).trans_eq
        (by rw [← mul_assoc, hc])).trans
      (((smul_one_le_controllabilityGramian_iff A B t (t + σ) _).mp hWlo w).trans_eq
        (hquad v).symm)
  · set w : n → ℝ := (transitionMatrix A (t + σ) t)ᵀ *ᵥ v
    have hΦ_fwd : ‖(transitionMatrix A (t + σ) t)ᵀ‖ ^ 2 ≤
        K₀ ^ 2 * Real.exp (2 * ε * t) * Real.exp (2 * a * σ) := by
      rw [norm_transpose]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((hΦ (t + σ) htσ t ht).trans_eq (by
        rw [show |t + σ - t| = σ by rw [add_sub_cancel_left, abs_of_pos hσ_pos]])) 2).trans_eq
        (by simp only [mul_pow, ← Real.exp_nat_mul]; ring_nf)
    have hw_le_v : w ⬝ᵥ w ≤ K₀ ^ 2 * Real.exp (2 * ε * t) * Real.exp (2 * a * σ) * (v ⬝ᵥ v) := by
      rw [dotProduct_self_eq_norm_sq w]
      exact (mulVec_norm_sq_le (transitionMatrix A (t + σ) t)ᵀ v).trans
        (mul_le_mul_of_nonneg_right hΦ_fwd (dotProduct_self_nonneg v))
    calc v ⬝ᵥ (pushedControllabilityGramian A B t σ *ᵥ v)
      _ = w ⬝ᵥ (controllabilityGramian A B t (t + σ) *ᵥ w) := hquad v
      _ ≤ Real.exp (2 * μ₁ * t) * α₁ σ * (w ⬝ᵥ w) :=
          (controllabilityGramian_le_smul_one_iff A B t (t + σ) _).mp hWhi w
      _ ≤ Real.exp (2 * μ₁ * t) * α₁ σ *
            (K₀ ^ 2 * Real.exp (2 * ε * t) * Real.exp (2 * a * σ) * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_left hw_le_v (by positivity [hα₁ σ hσ_pos.le])
      _ = Real.exp (2 * (μ₁ + ε) * t) * (K₀ ^ 2 * α₁ σ * Real.exp (2 * a * σ)) * (v ⬝ᵥ v) := by
          rw [show 2 * (μ₁ + ε) * t = 2 * μ₁ * t + 2 * ε * t by ring, Real.exp_add]; ring

/-- Under nonuniform bounded growth of $A$, $(A, C)$ is nonuniformly completely observable if and
only if the dual pair $(-A^\top, C^\top)$ is nonuniformly completely controllable. -/
theorem isNUCO_iff_isNUCC_dual {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (hA : HasNonuniformBoundedGrowth A) :
    IsNUCO A C ↔ IsNUCC (fun r ↦ -(A r)ᵀ) (fun r ↦ (C r)ᵀ) := by
  classical
  constructor
  · intro hobs
    obtain ⟨ν₀, ν₁, hν₀, hν₁, ϑ₀, ϑ₁, hϑ₀, hϑ₁, hhall⟩ := (isNUCO_iff A C).mp hobs
    let σ₀ : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then Classical.choose (hhall t ht) else 1
    have hσ₀_eq (t : ℝ) (ht : 0 ≤ t) : σ₀ t = Classical.choose (hhall t ht) := by
      dsimp only [σ₀]; split_ifs; rfl
    have hW : HasControllabilityGramianWAt (fun r ↦ -(A r)ᵀ) (fun r ↦ (C r)ᵀ) σ₀ := by
      rw [hasControllabilityGramianWAt_iff]
      refine ⟨fun t ht ↦ ?_, ν₀, ν₁, hν₀, hν₁, ϑ₀, ϑ₁, hϑ₀, hϑ₁, fun t ht σ hσ ↦ ?_⟩
      · rw [hσ₀_eq t ht]; exact (Classical.choose_spec (hhall t ht)).1
      · rw [hσ₀_eq t ht] at hσ
        obtain ⟨hlo, hhi⟩ := (Classical.choose_spec (hhall t ht)).2 σ hσ
        rw [← observabilityGramian_eq_controllabilityGramian_dual A C t (t + σ)]
        exact ⟨by simpa only [mul_comm (Real.exp _)] using hlo,
          by simpa only [mul_comm (Real.exp _)] using hhi⟩
    exact (isNUCC_iff _ _).mpr
      ⟨σ₀, hW, hasControllabilityGramianKAt_of_WAt_and_nubg hA.neg_transpose hW⟩
  · intro hcc
    obtain ⟨σ₀, hW, _⟩ := (isNUCC_iff _ _).mp hcc
    obtain ⟨hσ₀, μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, hWbnd⟩ :=
      (hasControllabilityGramianWAt_iff _ _ σ₀).mp hW
    rw [isNUCO_iff]
    refine ⟨μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, fun t ht ↦ ⟨σ₀ t, hσ₀ t ht, fun σ hσ ↦ ?_⟩⟩
    obtain ⟨hlo, hhi⟩ := hWbnd t ht σ hσ
    rw [observabilityGramian_eq_controllabilityGramian_dual A C t (t + σ)]
    exact ⟨by simpa only [mul_comm (α₀ σ)] using hlo,
      by simpa only [mul_comm (α₁ σ)] using hhi⟩

end Section31Duality

/-! ### Section 3.2 Example Under Nonuniform Bounded Growth and Counterexamples -/

section Section32Example
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Corrected quantitative Gramian bounds for a system with nonuniform bounded growth
$(K_0, a, \varepsilon)$ and exponential sandwich bounds
$c_0 e^{-2\gamma_0 t} I \le C(t)^\top C(t) \le c_1 e^{2\gamma_1 t} I$. -/
theorem observabilityGramian_bounds_of_nubg {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    {K₀ a ε c₀ c₁ γ₀ γ₁ : ℝ} (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁)
    (hCbnd : ∀ t : ℝ, 0 ≤ t →
      (c₀ * Real.exp (-2 * γ₀ * t)) • (1 : Matrix n n ℝ) ≤ (C t)ᵀ * C t ∧
        (C t)ᵀ * C t ≤ (c₁ * Real.exp (2 * γ₁ * t)) • (1 : Matrix n n ℝ))
    {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) :
    ((c₀ / (2 * K₀ ^ 2 * (a + ε + γ₀))) * (1 - Real.exp (-2 * (a + ε + γ₀) * σ)) *
        Real.exp (-2 * (ε + γ₀) * t)) • (1 : Matrix n n ℝ) ≤
      observabilityGramian A C t (t + σ) ∧
    observabilityGramian A C t (t + σ) ≤
      ((K₀ ^ 2 * c₁ / (2 * (a + γ₁))) * (Real.exp (2 * (a + γ₁) * σ) - 1) *
        Real.exp (2 * (ε + γ₁) * t)) • (1 : Matrix n n ℝ) := by
  obtain ⟨hK₀, ha, hε, hΦ⟩ := (hasNonuniformBoundedGrowthWith_iff A K₀ a ε).mp hN
  refine ⟨(smul_one_le_observabilityGramian_iff A C t (t + σ) _).mpr fun v ↦ ?_,
    (observabilityGramian_le_smul_one_iff A C t (t + σ) _).mpr fun v ↦ ?_⟩
  · rw [dotProduct_observabilityGramian_mulVec hA hC ht (by linarith) v]
    have hpt : ∀ s ∈ Set.Icc t (t + σ),
        (c₀ / K₀ ^ 2) * Real.exp (2 * a * t) * (v ⬝ᵥ v) * Real.exp (-2 * (a + ε + γ₀) * s) ≤
          ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ^ 2 := by
      intro s hs
      have hΦ_inv : ‖transitionMatrix A t s‖ ≤ K₀ * Real.exp (ε * s + a * (s - t)) :=
        (hΦ t ht s (ht.trans hs.1)).trans_eq
          (by rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub, mul_assoc, ← Real.exp_add])
      have hv_le : v ⬝ᵥ v ≤ K₀ ^ 2 * Real.exp (2 * ε * s + 2 * a * (s - t)) *
          (transitionMatrix A s t *ᵥ v ⬝ᵥ (transitionMatrix A s t *ᵥ v)) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          ((norm_vec_le_norm_transitionMatrix_mulVec A s t v).trans
            (mul_le_mul_of_nonneg_right hΦ_inv (norm_nonneg _))) 2
        rw [dotProduct_self_eq_norm_sq v, dotProduct_self_eq_norm_sq]
        exact hsq.trans_eq (by simp only [mul_pow, ← Real.exp_nat_mul]; ring_nf)
      have hC_lo := le_dotProduct_mulVec_of_smul_one_le (hCbnd s (ht.trans hs.1)).1
        (transitionMatrix A s t *ᵥ v)
      rw [← norm_sq_mulVec_eq_dotProduct] at hC_lo
      have hexp : Real.exp (2 * a * t) * Real.exp (-2 * (a + ε + γ₀) * s) =
          Real.exp (-2 * γ₀ * s) / Real.exp (2 * ε * s + 2 * a * (s - t)) := by
        rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hK : (c₀ / K₀ ^ 2) * Real.exp (2 * a * t) * (v ⬝ᵥ v) *
            Real.exp (-2 * (a + ε + γ₀) * s) = (c₀ * Real.exp (-2 * γ₀ * s) /
            (K₀ ^ 2 * Real.exp (2 * ε * s + 2 * a * (s - t)))) * (v ⬝ᵥ v) := by
        calc _ = (c₀ / K₀ ^ 2) * (Real.exp (2 * a * t) * Real.exp (-2 * (a + ε + γ₀) * s)) *
              (v ⬝ᵥ v) := by ring
          _ = _ := by rw [hexp]; ring
      rw [hK]
      exact (mul_le_mul_of_nonneg_left hv_le (by positivity)).trans
        (by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]; exact hC_lo)
    refine le_of_eq_of_le ?_ (const_mul_exp_le_integral_of_le hσ
      (by linarith : -2 * (a + ε + γ₀) ≠ 0) (intervalIntegrable_obsEnergy hC ht hσ v) hpt)
    have hK2 : K₀ ^ 2 ≠ 0 := pow_ne_zero 2 hK₀.ne'; have hsum : a + ε + γ₀ ≠ 0 := by linarith
    rw [show -2 * (a + ε + γ₀) * (t + σ) = -2 * (a + ε + γ₀) * t + -2 * (a + ε + γ₀) * σ by ring,
      Real.exp_add, show Real.exp (-2 * (ε + γ₀) * t) = Real.exp (2 * a * t) *
        Real.exp (-2 * (a + ε + γ₀) * t) by rw [← Real.exp_add]; congr 1; ring]
    field_simp; ring
  · rw [dotProduct_observabilityGramian_mulVec hA hC ht (by linarith) v]
    have hpt : ∀ s ∈ Set.Icc t (t + σ),
        ‖(EuclideanSpace.equiv m ℝ).symm (C s *ᵥ (transitionMatrix A s t *ᵥ v))‖ ^ 2 ≤
          K₀ ^ 2 * c₁ * Real.exp (2 * (ε - a) * t) * (v ⬝ᵥ v) * Real.exp (2 * (a + γ₁) * s) := by
      intro s hs
      have hC_hi := dotProduct_mulVec_le_of_le_smul_one (hCbnd s (ht.trans hs.1)).2
        (transitionMatrix A s t *ᵥ v)
      rw [← norm_sq_mulVec_eq_dotProduct] at hC_hi
      have hΦ_fwd : ‖transitionMatrix A s t‖ ^ 2 ≤
          K₀ ^ 2 * Real.exp (2 * ε * t + 2 * a * (s - t)) :=
        (pow_le_pow_left₀ (norm_nonneg _) ((hΦ s (ht.trans hs.1) t ht).trans_eq (by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), mul_assoc, ← Real.exp_add])) 2).trans_eq
          (by simp only [mul_pow, ← Real.exp_nat_mul]; ring_nf)
      have hy_sq : transitionMatrix A s t *ᵥ v ⬝ᵥ (transitionMatrix A s t *ᵥ v) ≤
          K₀ ^ 2 * Real.exp (2 * ε * t + 2 * a * (s - t)) * (v ⬝ᵥ v) := by
        rw [dotProduct_self_eq_norm_sq]; exact (mulVec_norm_sq_le _ v).trans
          (mul_le_mul_of_nonneg_right hΦ_fwd (dotProduct_self_nonneg v))
      refine hC_hi.trans ((mul_le_mul_of_nonneg_left hy_sq (by positivity)).trans_eq ?_)
      have hexp_eq : Real.exp (2 * γ₁ * s) * Real.exp (2 * ε * t + 2 * a * (s - t)) =
          Real.exp (2 * (ε - a) * t) * Real.exp (2 * (a + γ₁) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc c₁ * Real.exp (2 * γ₁ * s) *
            (K₀ ^ 2 * Real.exp (2 * ε * t + 2 * a * (s - t)) * (v ⬝ᵥ v))
        _ = K₀ ^ 2 * c₁ * (Real.exp (2 * γ₁ * s) * Real.exp (2 * ε * t + 2 * a * (s - t))) *
              (v ⬝ᵥ v) := by ring
        _ = K₀ ^ 2 * c₁ * (Real.exp (2 * (ε - a) * t) * Real.exp (2 * (a + γ₁) * s)) *
              (v ⬝ᵥ v) := by rw [hexp_eq]
        _ = K₀ ^ 2 * c₁ * Real.exp (2 * (ε - a) * t) * (v ⬝ᵥ v) *
              Real.exp (2 * (a + γ₁) * s) := by ring
    refine (integral_le_const_mul_exp_of_le hσ (by linarith : 2 * (a + γ₁) ≠ 0)
      (intervalIntegrable_obsEnergy hC ht hσ v) hpt).trans_eq ?_
    have hsum : a + γ₁ ≠ 0 := by linarith
    rw [show 2 * (a + γ₁) * (t + σ) = 2 * (a + γ₁) * t + 2 * (a + γ₁) * σ by ring, Real.exp_add,
      show Real.exp (2 * (ε + γ₁) * t) = Real.exp (2 * (ε - a) * t) *
        Real.exp (2 * (a + γ₁) * t) by rw [← Real.exp_add]; congr 1; ring]
    field_simp

/-- A system with nonuniform bounded growth and exponential bounds
$c_0 e^{-2\gamma_0 t} I \le C(t)^\top C(t) \le c_1 e^{2\gamma_1 t} I$ on $[0, +\infty)$ is
nonuniformly completely observable (with constant horizon threshold $\sigma_0 = 1$). -/
theorem isNUCO_of_nubg_and_output_bounds {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    {K₀ a ε c₀ c₁ γ₀ γ₁ : ℝ} (hA : IsLocBoundedMeasurable A) (hC : IsLocBoundedMeasurable C)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hCbnd : ∀ t : ℝ, 0 ≤ t →
      (c₀ * Real.exp (-2 * γ₀ * t)) • (1 : Matrix n n ℝ) ≤ (C t)ᵀ * C t ∧
        (C t)ᵀ * C t ≤ (c₁ * Real.exp (2 * γ₁ * t)) • (1 : Matrix n n ℝ)) :
    IsNUCO A C := by
  obtain ⟨hK₀, ha, hε, _⟩ := (hasNonuniformBoundedGrowthWith_iff A K₀ a ε).mp hN
  let ϑ₀ : ℝ → ℝ := fun s ↦
    (c₀ / (2 * K₀ ^ 2 * (a + ε + γ₀))) * (1 - Real.exp (-2 * (a + ε + γ₀) * max s 1))
  let ϑ₁ : ℝ → ℝ := fun s ↦
    (K₀ ^ 2 * c₁ / (2 * (a + γ₁))) * (Real.exp (2 * (a + γ₁) * max s 1) - 1)
  have hϑ₀ : ∀ s : ℝ, 0 ≤ s → 0 < ϑ₀ s := fun s _ ↦ mul_pos (by positivity) (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by nlinarith [lt_of_lt_of_le zero_lt_one (le_max_right s 1)])))
  have hϑ₁ : ∀ s : ℝ, 0 ≤ s → 0 < ϑ₁ s := fun s _ ↦ mul_pos (by positivity) (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by nlinarith [lt_of_lt_of_le zero_lt_one (le_max_right s 1)])))
  rw [isNUCO_iff]
  refine ⟨ε + γ₀, ε + γ₁, by positivity, by positivity, ϑ₀, ϑ₁, hϑ₀, hϑ₁,
    fun t ht ↦ ⟨1, zero_lt_one, fun σ hσ ↦ ?_⟩⟩
  simpa only [ϑ₀, ϑ₁, max_eq_left hσ, show -2 * (ε + γ₀) * t = -(2 * (ε + γ₀) * t) by ring] using
    observabilityGramian_bounds_of_nubg hA hC hN hc₀ hc₁ hγ₀.le hγ₁.le hCbnd ht
      (zero_le_one.trans hσ)

/-- A system whose plant has nonuniform bounded growth and whose output matrix $C_0$ is constant
with $C_0^\top C_0 > 0$ is nonuniformly completely observable. -/
theorem isNUCO_of_nubg_and_const_output {A : ℝ → Matrix n n ℝ}
    (hA : IsLocBoundedMeasurable A) (hN : HasNonuniformBoundedGrowth A)
    (C₀ : Matrix m n ℝ) (hC₀ : ((C₀)ᵀ * C₀).PosDef) :
    IsNUCO A (fun _ ↦ C₀) := by
  obtain ⟨K₀, a, ε, hwith⟩ := (hasNonuniformBoundedGrowth_iff A).mp hN
  have hc₀_ex : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ • (1 : Matrix n n ℝ) ≤ (C₀)ᵀ * C₀ := by
    by_cases hne : Nonempty n
    · have huniv : (Finset.univ : Finset n).Nonempty := Finset.univ_nonempty
      let c₀ : ℝ := Finset.univ.inf' huniv hC₀.1.eigenvalues
      refine ⟨c₀, (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hC₀.eigenvalues_pos i, ?_⟩
      rw [Matrix.le_iff]; let U := hC₀.1.eigenvectorUnitary
      have hspec : (C₀)ᵀ * C₀ - c₀ • (1 : Matrix n n ℝ) = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U
            (Matrix.diagonal fun i ↦ hC₀.1.eigenvalues i - c₀) := by
        conv_lhs => rw [hC₀.1.spectral_theorem]
        rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U),
          ← map_smul (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U),
          ← map_sub (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U)]
        congr 1; ext i j
        simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq]
        split_ifs <;> ring
      have hU : IsUnit (U : Matrix n n ℝ) :=
        ⟨⟨U, star U, Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩, rfl⟩
      rw [hspec, Unitary.conjStarAlgAut_apply]
      refine (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU).mpr ?_
      rw [Matrix.posSemidef_diagonal_iff]
      exact fun i ↦ sub_nonneg.mpr (Finset.inf'_le hC₀.1.eigenvalues (Finset.mem_univ i))
    · refine ⟨1, zero_lt_one, Matrix.le_iff.mpr (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨?_, fun v ↦ by have : IsEmpty n := not_nonempty_iff.mp hne; simp [dotProduct]⟩)⟩
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i; exact (hne ⟨i⟩).elim
  obtain ⟨c₀, hc₀, hc₀_le⟩ := hc₀_ex
  let c₁ : ℝ := max (‖C₀‖ ^ 2) 1
  have hc₁ : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc₁_ge : (C₀)ᵀ * C₀ ≤ c₁ • (1 : Matrix n n ℝ) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp),
      fun v ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sub_nonneg, ← norm_sq_mulVec_eq_dotProduct]
    exact (mulVec_norm_sq_le C₀ v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (dotProduct_self_nonneg v))
  refine isNUCO_of_nubg_and_output_bounds hA (isLocBoundedMeasurable_const C₀) hwith
    hc₀ hc₁ zero_lt_one zero_lt_one fun t ht ↦ ⟨?_, ?_⟩
  · exact (Matrix.le_iff.mpr (by
      rw [← sub_smul]
      exact (Matrix.PosSemidef.one : (1 : Matrix n n ℝ).PosSemidef).smul (sub_nonneg.mpr
        (mul_le_of_le_one_right hc₀.le (Real.exp_le_one_iff.mpr (by linarith)))))).trans hc₀_le
  · exact hc₁_ge.trans (Matrix.le_iff.mpr (by
      rw [← sub_smul]
      exact (Matrix.PosSemidef.one : (1 : Matrix n n ℝ).PosSemidef).smul (sub_nonneg.mpr
        (le_mul_of_one_le_right hc₁.le (Real.one_le_exp (by linarith))))))

/-- Scalar counterexample refuting the literal upper Gramian bound formula with $c_1^2$ and shifted
$\sigma$-rate $a + \varepsilon + \gamma_1$. -/
theorem section32_upper_bound_counterexample :
    ∃ (A : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (K₀ a ε c₀ c₁ γ₀ γ₁ : ℝ),
      IsLocBoundedMeasurable A ∧ IsLocBoundedMeasurable C ∧
      HasNonuniformBoundedGrowthWith A K₀ a ε ∧
      0 < c₀ ∧ 0 < c₁ ∧ 0 < γ₀ ∧ 0 < γ₁ ∧
      (∀ t : ℝ, 0 ≤ t →
        (c₀ * Real.exp (-2 * γ₀ * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (C t)ᵀ * C t ∧
        (C t)ᵀ * C t ≤ (c₁ * Real.exp (2 * γ₁ * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      ¬ (∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, 0 < σ →
        observabilityGramian A C t (t + σ) ≤
          ((K₀ ^ 2 * c₁ ^ 2 / (2 * (a + ε + γ₁))) *
            (Real.exp (2 * (a + ε + γ₁) * σ) - 1) * Real.exp (2 * (ε + γ₁) * t)) •
            (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal (fun _ ↦ (0 : ℝ))
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ Matrix.diagonal (fun _ ↦ Real.exp s / 2)
  have hA : IsLocBoundedMeasurable A := isLocBoundedMeasurable_const _
  have hC : IsLocBoundedMeasurable C := IsLocBoundedMeasurable.of_continuous <| by
    rw [show C = fun s ↦ (Real.exp s / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      ext s i j; simp [C, Matrix.diagonal_apply, Matrix.one_apply]]
    exact (Real.continuous_exp.div_const 2).smul continuous_const
  have hN := diagConst_fin1_nubg 0 1 (1 / 100) (1 / 100) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨A, C, 1, 1 / 100, 1 / 100, 1 / 4, 1 / 4, 1, 1, hA, hC, hN,
    by norm_num, by norm_num, by norm_num, by norm_num, fun t ht ↦ ?_, fun hbad ↦ ?_⟩
  · have hCTC : (C t)ᵀ * C t =
        (1 / 4 * Real.exp (2 * 1 * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; simp only [C, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs with h
      · rw [show Real.exp t / 2 * (Real.exp t / 2) = 1 / 4 * (Real.exp t * Real.exp t) by ring,
          ← Real.exp_add]; ring_nf
      · simp
    rw [hCTC]
    exact ⟨(smul_one_le_fin1_iff _ _).mpr (by
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)), le_rfl⟩
  · have h01 := (le_smul_one_fin1_iff _ _).mp (hbad 0 le_rfl 1 zero_lt_one)
    have hM01 : observabilityGramian A C 0 (0 + 1) 0 0 = 1 / 8 * (Real.exp 2 - 1) := by
      rw [zero_add, diagConst_fin1_gramian 0 hC zero_le_one]
      have hint_eq : (∫ s in (0 : ℝ)..1, (C s 0 0) ^ 2 * Real.exp (2 * 0 * s)) =
          ∫ s in (0 : ℝ)..1, (1 / 4 : ℝ) * Real.exp (2 * s) :=
        intervalIntegral.integral_congr fun s _ ↦ by
          simp only [C, Matrix.diagonal_apply_eq, mul_zero, zero_mul, pow_two]
          rw [Real.exp_zero, mul_one, show Real.exp s / 2 * (Real.exp s / 2) =
            (1 / 4 : ℝ) * (Real.exp s * Real.exp s) by ring, ← Real.exp_add, two_mul]
      rw [hint_eq, intervalIntegral.integral_const_mul, integral_exp_mul (by norm_num)]
      simp only [mul_one, mul_zero, Real.exp_zero]; ring
    have hexp004 : Real.exp (4 / 100) ≤ 25 / 24 := by
      have hneg := Real.add_one_le_exp (-(4 / 100 : ℝ)); rw [Real.exp_neg] at hneg
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < -(4 / 100) + 1) hneg
      rw [inv_inv] at hinv; exact hinv.trans_eq (by norm_num)
    have hexp2_gt : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp204 : Real.exp (2 * (1 / 100 + 1 / 100 + 1) * 1) ≤ 25 / 24 * Real.exp 2 := by
      calc Real.exp (2 * (1 / 100 + 1 / 100 + 1) * 1)
        _ = Real.exp (2 + 4 / 100) := by congr 1; norm_num
        _ = Real.exp (4 / 100) * Real.exp 2 := by rw [Real.exp_add, mul_comm]
        _ ≤ 25 / 24 * Real.exp 2 := mul_le_mul_of_nonneg_right hexp004 (Real.exp_pos _).le
    rw [hM01] at h01; norm_num at h01; linarith

/-- Scalar counterexample refuting the literal lower Gramian bound formula with $c_0^2$ and
unshifted $\sigma$-rate $a + \gamma_0$ (even when $c_0 = 1$ and $\sigma$ is arbitrarily large). -/
theorem section32_lower_bound_counterexample :
    ∃ (A : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (K₀ a ε c₀ c₁ γ₀ γ₁ : ℝ),
      IsLocBoundedMeasurable A ∧ IsLocBoundedMeasurable C ∧
      HasNonuniformBoundedGrowthWith A K₀ a ε ∧
      0 < c₀ ∧ 0 < c₁ ∧ 0 < γ₀ ∧ 0 < γ₁ ∧
      (∀ t : ℝ, 0 ≤ t →
        (c₀ * Real.exp (-2 * γ₀ * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (C t)ᵀ * C t ∧
        (C t)ᵀ * C t ≤ (c₁ * Real.exp (2 * γ₁ * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      ¬ (∀ t : ℝ, 0 ≤ t → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ →
        ((c₀ ^ 2 / (2 * K₀ ^ 2 * (a + γ₀))) *
            (1 - Real.exp (-2 * (a + γ₀) * σ)) * Real.exp (-2 * (ε + γ₀) * t)) •
            (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
          observabilityGramian A C t (t + σ)) := by
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal (fun _ ↦ (-2 : ℝ))
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hA : IsLocBoundedMeasurable A := isLocBoundedMeasurable_const _
  have hC : IsLocBoundedMeasurable C := isLocBoundedMeasurable_const _
  have hN := diagConst_fin1_nubg (-2) 1 1 1 le_rfl zero_lt_one zero_lt_one
    (by norm_num) (by norm_num)
  refine ⟨A, C, 1, 1, 1, 1, 1, 1 / 100, 1 / 100, hA, hC, hN,
    zero_lt_one, zero_lt_one, by norm_num, by norm_num, fun t ht ↦ ?_, fun hbad ↦ ?_⟩
  · have hCTC : (C t)ᵀ * C t = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [C]
    rw [hCTC]
    exact ⟨(smul_one_le_fin1_iff _ _).mpr (by
      simp only [Matrix.one_apply_eq, one_mul]; exact Real.exp_le_one_iff.mpr (by linarith)),
      (le_smul_one_fin1_iff _ _).mpr (by
      simp only [Matrix.one_apply_eq, one_mul]; exact Real.one_le_exp (by linarith))⟩
  · obtain ⟨σ₀, _, hσ⟩ := hbad 0 le_rfl
    set σ : ℝ := max σ₀ 1; have hσ_ge1 : 1 ≤ σ := le_max_right _ _
    have h0σ := (smul_one_le_fin1_iff _ _).mp (hσ σ (le_max_left _ _))
    have hM0σ : observabilityGramian A C 0 (0 + σ) 0 0 = 1 / 4 * (1 - Real.exp (-4 * σ)) := by
      rw [zero_add, diagConst_fin1_gramian (-2) hC (zero_le_one.trans hσ_ge1)]
      have hint_eq : (∫ s in (0 : ℝ)..σ, (C s 0 0) ^ 2 * Real.exp (2 * (-2) * s)) =
          ∫ s in (0 : ℝ)..σ, Real.exp (-4 * s) :=
        intervalIntegral.integral_congr fun s _ ↦ by
          simp only [C, Matrix.one_apply_eq, one_pow, one_mul]
          rw [show 2 * (-2 : ℝ) * s = -4 * s by ring]
      rw [hint_eq, integral_exp_mul (by norm_num)]; simp only [mul_zero, Real.exp_zero]; ring
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have hexp_neg : Real.exp (-(101 / 50 * σ)) < 1 / 4 := by
      refine (Real.exp_le_exp.mpr (show -(101 / 50 * σ) ≤ -2 by nlinarith)).trans_lt ?_
      rw [Real.exp_neg]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp2 |>.trans_eq (by norm_num)
    have hexp_neg4 : 0 < Real.exp (-(4 * σ)) := Real.exp_pos _
    rw [hM0σ] at h0σ; norm_num at h0σ; linarith

end Section32Example

end Papers.arxiv_2410_04656
