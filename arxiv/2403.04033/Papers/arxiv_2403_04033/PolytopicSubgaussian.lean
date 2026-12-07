module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.Corollaries
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Martingale.Azuma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded Conditionally Sub-Gaussian and Gaussian Extensions for Corollary 6.2

Formalization of Corollary 6.2 (`cor:ex:linearalgorithmbound`, `sec_extensions.tex:7–17`) under
unbounded conditionally sub-Gaussian and independent standard normal vector feedback, using the
unclipped Vovk–Azoury–Warmuth forecaster via paired exponential `lintegral` supermartingales,
for Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"*
(`arXiv:2403.04033v1`), under standard Lean axioms.

## Main declarations

- `linearVawUnclippedZHat`, `linearVawSubgaussianRegOR`, `linearVawSubgaussianVersionSpace`,
  `polytopicSubgaussianOracleDist`: unclipped shifted VAW forecaster, high-probability regret
  budget, confidence version spaces, and scaled polytopic action distribution for conditionally
  sub-Gaussian feedback.
- `vaw_euclidean_sq_error_prob_le_of_subgaussian`: high-probability online squared-error bound
  for the unclipped VAW forecaster under conditionally `R ^ 2`-sub-Gaussian feedback.
- `cor_polytopic_algorithm_subgaussian_bound`,
  `cor_polytopic_algorithm_subgaussian_bigO_unconditional`,
  `cor_polytopic_algorithm_subgaussian_bigO`: finite-sample and `Big-O` polytopic Corollary 6.2
  under unbounded conditionally `R ^ 2`-sub-Gaussian feedback.
- `cor_polytopic_algorithm_gaussian_bigO_unconditional`,
  `cor_polytopic_algorithm_gaussian_bigO`: specialization to independent standard normal
  feedback (`gaussianReal 0 1`) matching `sec_extensions.tex:7–17`.
-/

public section

namespace Papers.arxiv_2403_04033

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Unclipped VAW Forecaster and Polytopic Definitions -/

/-- Shifted unclipped Vovk–Azoury–Warmuth prediction `vawPredict lam a (zObs + b) t - b`
for unbounded conditionally sub-Gaussian observations `zObs t` with mean `⟪wStar, a t⟫ - b`. -/
noncomputable def linearVawUnclippedZHat {d : ℕ} (lam b : ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (zObs : ℕ → ℝ) (t : ℕ) : ℝ :=
  vawPredict lam (fun s ↦ WithLp.ofLp (a s)) (fun s ↦ zObs s + b) t - b

/-- Definitional expansion of `linearVawUnclippedZHat`. -/
theorem linearVawUnclippedZHat_def {d : ℕ} (lam b : ℝ) (a : ℕ → EuclideanSpace ℝ (Fin d))
    (zObs : ℕ → ℝ) (t : ℕ) :
    linearVawUnclippedZHat lam b a zObs t =
      vawPredict lam (fun s ↦ WithLp.ofLp (a s)) (fun s ↦ zObs s + b) t - b := by rfl

/-- High-probability online squared-error regret budget for the unclipped VAW forecaster under
conditionally `R ^ 2`-sub-Gaussian noise with `‖wStar‖ ≤ 1`. -/
noncomputable def linearVawSubgaussianRegOR (d T : ℕ) (lam D_a : ℝ) (R : ℝ≥0) (δ : ℝ) : ℝ :=
  2 * lam + 4 * (D_a ^ 2 + 2 * (R : ℝ) ^ 2) * (d : ℝ) *
      Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) +
    24 * (R : ℝ) ^ 2 * Real.log (2 / δ)

/-- Definitional expansion of `linearVawSubgaussianRegOR`. -/
theorem linearVawSubgaussianRegOR_def (d T : ℕ) (lam D_a : ℝ) (R : ℝ≥0) (δ : ℝ) :
    linearVawSubgaussianRegOR d T lam D_a R δ =
      2 * lam + 4 * (D_a ^ 2 + 2 * (R : ℝ) ^ 2) * (d : ℝ) *
          Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) +
        24 * (R : ℝ) ^ 2 * Real.log (2 / δ) := by rfl

/-- Confidence version space at round `t` for the unclipped shifted VAW forecaster. -/
noncomputable def linearVawSubgaussianVersionSpace {d : ℕ} (T : ℕ) (lam D_a : ℝ) (R : ℝ≥0)
    (b δ : ℝ) (a : ℕ → EuclideanSpace ℝ (Fin d)) (zObs : ℕ → ℝ) (t : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) :=
  versionSpace (unitLinearConstraintClass d b) a (fun _ ↦ ())
    (linearVawUnclippedZHat lam b a zObs) (linearVawSubgaussianRegOR d T lam D_a R δ) t

/-- Definitional expansion of `linearVawSubgaussianVersionSpace`. -/
theorem linearVawSubgaussianVersionSpace_def {d : ℕ} (T : ℕ) (lam D_a : ℝ) (R : ℝ≥0) (b δ : ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (zObs : ℕ → ℝ) (t : ℕ) :
    linearVawSubgaussianVersionSpace T lam D_a R b δ a zObs t =
      versionSpace (unitLinearConstraintClass d b) a (fun _ ↦ ())
        (linearVawUnclippedZHat lam b a zObs) (linearVawSubgaussianRegOR d T lam D_a R δ) t := by
  rfl

/-- Played action distribution at round `t` for `m` parallel linear constraints with unclipped
VAW forecasters under conditionally `R ^ 2`-sub-Gaussian feedback. -/
noncomputable def polytopicSubgaussianOracleDist {Ω : Type*} {d m : ℕ} (_hm : 1 ≤ m) (T : ℕ)
    (lam D_a D_ℓ : ℝ) (R : ℝ≥0) (b δ : ℝ) (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (zVec : Fin m → ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let F_seq : Ω → ℕ → Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) := fun ω' s i ↦
    if s < T then linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω') (zVec i · ω') s
    else unitLinearConstraintClass d b
  linearScalingMapping (linearConstructiveOracleDist (fun s ω' ↦
    X_act ∩ ⋂ i : Fin m, optimisticSet X_act (F_seq ω' s i) ()) g (ogdStepSize D_a D_ℓ T)
    a_init t ω)
    (X_act ∩ ⋂ i : Fin m, pessimisticSet X_act (F_seq ω t i) ())

/-- Definitional expansion of `polytopicSubgaussianOracleDist`. -/
theorem polytopicSubgaussianOracleDist_def {Ω : Type*} {d m : ℕ} (_hm : 1 ≤ m) (T : ℕ)
    (lam D_a D_ℓ : ℝ) (R : ℝ≥0) (b δ : ℝ) (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (zVec : Fin m → ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    polytopicSubgaussianOracleDist _hm T lam D_a D_ℓ R b δ X_act a g zVec a_init t ω =
      let F_seq : Ω → ℕ → Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) := fun ω' s i ↦
        if s < T then
          linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω') (zVec i · ω') s
        else unitLinearConstraintClass d b
      linearScalingMapping (linearConstructiveOracleDist (fun s ω' ↦
        X_act ∩ ⋂ i : Fin m, optimisticSet X_act (F_seq ω' s i) ()) g (ogdStepSize D_a D_ℓ T)
        a_init t ω)
        (X_act ∩ ⋂ i : Fin m, pessimisticSet X_act (F_seq ω t i) ()) := by rfl

/-! ### Unclipped VAW High-Probability Bound for Conditionally Sub-Gaussian Noise -/

private lemma exp_neg_two_mul_le_one_sub {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    Real.exp (-(2 * c)) ≤ 1 - c := by
  have hexp_inv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - 2 * c) (by linarith : 0 ≤ 2 * c) (by ring : (1 - 2 * c) + 2 * c = 1)
  simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
  exact hconv.trans (by nlinarith)

private lemma lintegral_exp_half_mul_sq_gaussianReal {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / 2) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal (Real.exp ((c / 2) * ξ ^ 2)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp c) := by
  have h1c_pos : 0 < 1 - c := by linarith
  set v' : ℝ≥0 := ⟨(1 - c)⁻¹, inv_nonneg.mpr h1c_pos.le⟩
  have hv' : v' ≠ 0 := by
    intro h; have : ((v' : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h
    dsimp [v'] at this; exact (inv_pos.mpr h1c_pos).ne' this
  have hsqrt_le : Real.sqrt (1 - c)⁻¹ ≤ Real.exp c := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos c).le, ?_⟩
    rw [inv_le_comm₀ h1c_pos (sq_pos_of_pos (Real.exp_pos c)),
      show ((Real.exp c) ^ 2)⁻¹ = Real.exp (-(2 * c)) by
        rw [Real.exp_neg, sq, ← Real.exp_add, two_mul]]
    exact exp_neg_two_mul_le_one_sub hc0 hc1.le
  have hgauss : gaussianReal 0 (1 : ℝ≥0) = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hmeas_exp : Measurable (fun ξ : ℝ ↦ ENNReal.ofReal (Real.exp ((c / 2) * ξ ^ 2))) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.pow_const 2))).ennreal_ofReal
  rw [hgauss, lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable
    hmeas_exp.aemeasurable]
  have hfac : ∀ ξ : ℝ, gaussianPDF 0 1 ξ * ENNReal.ofReal (Real.exp ((c / 2) * ξ ^ 2)) =
      ENNReal.ofReal (Real.sqrt (1 - c)⁻¹) * ENNReal.ofReal (gaussianPDFReal 0 v' ξ) := fun ξ ↦ by
    rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 ξ),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    have hsqrt : Real.sqrt (1 - c)⁻¹ * (Real.sqrt (2 * Real.pi * (v' : ℝ)))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hv'_coe : (v' : ℝ) = (1 - c)⁻¹ := rfl
      rw [hv'_coe, Real.sqrt_mul (by positivity), mul_inv, mul_comm (Real.sqrt (2 * Real.pi))⁻¹,
        ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (inv_pos.mpr h1c_pos)), one_mul]
    have hexp_eq : Real.exp (-ξ ^ 2 / 2) * Real.exp (c / 2 * ξ ^ 2) =
        Real.exp (-ξ ^ 2 / (2 * (v' : ℝ))) := by
      have hv'_coe : (v' : ℝ) = (1 - c)⁻¹ := rfl
      rw [hv'_coe, ← Real.exp_add]; congr 1; field_simp [h1c_pos.ne']; ring
    rw [mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, hexp_eq,
      ← mul_assoc (Real.sqrt (1 - c)⁻¹), hsqrt]
  rw [show (∫⁻ a, (gaussianPDF 0 1 * fun ξ ↦ ENNReal.ofReal (Real.exp ((c / 2) * ξ ^ 2))) a
      ∂volume) = ∫⁻ ξ, ENNReal.ofReal (Real.sqrt (1 - c)⁻¹) *
        ENNReal.ofReal (gaussianPDFReal 0 v' ξ) ∂volume from
      lintegral_congr fun ξ ↦ by simp only [Pi.mul_apply, hfac],
    lintegral_const_mul _ (measurable_gaussianPDFReal 0 v').ennreal_ofReal,
    lintegral_gaussianPDFReal_eq_one 0 hv', mul_one]
  exact ENNReal.ofReal_le_ofReal hsqrt_le

private lemma lintegral_exp_sq_le_of_subgaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {κ : Measure Ω} [IsProbabilityMeasure κ] {η : Ω → ℝ} {R : ℝ≥0} (hR : 0 < (R : ℝ))
    (hη_meas : Measurable η) (hint : ∀ t : ℝ, Integrable (fun y ↦ Real.exp (t * η y)) κ)
    (hmgf : ∀ t : ℝ, mgf η κ t ≤ Real.exp ((R : ℝ) ^ 2 * t ^ 2 / 2))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∫⁻ y, ENNReal.ofReal (Real.exp ((q / (4 * (R : ℝ) ^ 2)) * (η y) ^ 2)) ∂κ ≤
      ENNReal.ofReal (Real.exp (q / 2)) := by
  let ν : Measure ℝ := gaussianReal 0 1
  let u : Ω → ℝ := fun y ↦ Real.sqrt (q / (2 * (R : ℝ) ^ 2)) * η y
  have hgauss_eq : ∀ y : Ω,
      ENNReal.ofReal (Real.exp ((q / (4 * (R : ℝ) ^ 2)) * (η y) ^ 2)) =
        ∫⁻ ξ : ℝ, ENNReal.ofReal (Real.exp (u y * ξ)) ∂ν := fun y ↦ by
    have hmgf_g := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (u y)
    simp only [mgf, id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf_g
    have hlin := ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (u y))
      (ae_of_all ν fun _ ↦ (Real.exp_pos _).le)
    rw [← hlin, show ∫ x, Real.exp (u y * x) ∂ν = Real.exp ((u y) ^ 2 / 2) from hmgf_g]
    congr 2; dsimp [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hF_meas : Measurable (fun p : Ω × ℝ ↦ ENNReal.ofReal (Real.exp (u p.1 * p.2))) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (hη_meas.comp measurable_fst)).mul measurable_snd)).ennreal_ofReal
  have htonelli : ∫⁻ y, (∫⁻ ξ, ENNReal.ofReal (Real.exp (u y * ξ)) ∂ν) ∂κ =
      ∫⁻ ξ, (∫⁻ y, ENNReal.ofReal (Real.exp (u y * ξ)) ∂κ) ∂ν :=
    (lintegral_prod _ hF_meas.aemeasurable).symm.trans (lintegral_prod_symm' _ hF_meas)
  calc
    ∫⁻ y, ENNReal.ofReal (Real.exp ((q / (4 * (R : ℝ) ^ 2)) * (η y) ^ 2)) ∂κ
      = ∫⁻ ξ, (∫⁻ y, ENNReal.ofReal (Real.exp ((Real.sqrt (q / (2 * (R : ℝ) ^ 2)) * ξ) *
            η y)) ∂κ) ∂ν := by
          simp_rw [hgauss_eq]; rw [htonelli]
          refine lintegral_congr fun ξ ↦ lintegral_congr fun y ↦ ?_
          dsimp [u]; ring_nf
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (Real.exp ((q / 4) * ξ ^ 2)) ∂ν := by
          refine lintegral_mono fun ξ ↦ ?_
          set t : ℝ := Real.sqrt (q / (2 * (R : ℝ) ^ 2)) * ξ
          rw [← ofReal_integral_eq_lintegral_ofReal (hint t)
            (ae_of_all κ fun _ ↦ (Real.exp_pos _).le)]
          refine ENNReal.ofReal_le_ofReal ((hmgf t).trans_eq ?_)
          congr 1; dsimp [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hR.ne']; ring
    _ ≤ ENNReal.ofReal (Real.exp (q / 2)) := by
          simpa only [show (q / 2) / 2 = q / 4 by ring] using
            lintegral_exp_half_mul_sq_gaussianReal (c := q / 2) (by linarith) (by linarith)

private lemma stronglyMeasurable_matrix_det_local {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι]
    [DecidableEq ι] {A : Ω → Matrix ι ι ℝ}
    (hA : ∀ i j, StronglyMeasurable[m] (fun ω ↦ A ω i j)) :
    StronglyMeasurable[m] (fun ω ↦ (A ω).det) := by
  have heq : (fun ω ↦ (A ω).det) =
      ∑ σ : Equiv.Perm ι, fun ω ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A ω (σ i) i := by
    ext ω; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact Finset.stronglyMeasurable_sum Finset.univ fun σ _ ↦
    StronglyMeasurable.const_mul
      (Finset.stronglyMeasurable_fun_prod Finset.univ fun i _ ↦ hA (σ i) i) _

private lemma stronglyMeasurable_matrix_inv_entry_local {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {A : Ω → Matrix ι ι ℝ}
    (hA : ∀ i j, StronglyMeasurable[m] (fun ω ↦ A ω i j)) (i j : ι) :
    StronglyMeasurable[m] (fun ω ↦ (A ω)⁻¹ i j) := by
  have hdet : StronglyMeasurable[m] (fun ω ↦ (A ω).det⁻¹) :=
    (stronglyMeasurable_matrix_det_local hA).measurable.inv.stronglyMeasurable
  have hadj : StronglyMeasurable[m] (fun ω ↦ (A ω).adjugate i j) := by
    have heq : (fun ω ↦ (A ω).adjugate i j) =
        fun ω ↦ ((A ω).updateRow j (Pi.single i (1 : ℝ))).det := by
      ext ω; exact Matrix.adjugate_apply (A ω) i j
    rw [heq]
    refine stronglyMeasurable_matrix_det_local fun k l ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simpa [Matrix.updateRow_self] using stronglyMeasurable_const
    · simpa [Matrix.updateRow_ne hkj] using hA k l
  have hinv : (fun ω ↦ (A ω)⁻¹ i j) = fun ω ↦ (A ω).det⁻¹ * (A ω).adjugate i j := by
    ext ω; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv]
  exact hdet.mul hadj

private lemma stronglyMeasurable_vawQuadraticForm {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℕ m} (lam : ℝ)
    {x : ℕ → Ω → ι → ℝ} (hx : ∀ s, StronglyMeasurable[ℱ s] (x s)) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦
      x t ω ⬝ᵥ ((vawDesignMatrix lam (fun s ↦ x s ω) (t + 1))⁻¹ *ᵥ x t ω)) := by
  have hx_coord : ∀ s ≤ t, ∀ i, StronglyMeasurable[ℱ t] (fun ω ↦ x s ω i) := fun s hs i ↦
    ((continuous_apply i).comp_stronglyMeasurable (hx s)).mono (ℱ.mono hs)
  have hV_entry : ∀ i j,
      StronglyMeasurable[ℱ t] (fun ω ↦ vawDesignMatrix lam (fun s ↦ x s ω) (t + 1) i j) := by
    intro i j
    have heq : (fun ω ↦ vawDesignMatrix lam (fun s ↦ x s ω) (t + 1) i j) =
        (fun ω ↦ (lam • (1 : Matrix ι ι ℝ)) i j) +
          ∑ s ∈ Finset.range (t + 1), fun ω ↦ x s ω i * x s ω j := by
      ext ω
      simp [vawDesignMatrix_def, Matrix.vecMulVec_apply, Finset.sum_range_succ, add_assoc]
    rw [heq]
    exact stronglyMeasurable_const.add (Finset.stronglyMeasurable_sum _ fun s hs ↦
      (hx_coord s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) i).mul
        (hx_coord s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) j))
  have heq : (fun ω ↦ x t ω ⬝ᵥ ((vawDesignMatrix lam (fun s ↦ x s ω) (t + 1))⁻¹ *ᵥ x t ω)) =
      ∑ i : ι, fun ω ↦ x t ω i *
        (∑ j : ι, fun ω ↦ (vawDesignMatrix lam (fun s ↦ x s ω) (t + 1))⁻¹ i j * x t ω j) ω := by
    ext ω; simp [dotProduct, Matrix.mulVec]
  rw [heq]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
    (hx_coord t le_rfl i).mul (Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
      (stronglyMeasurable_matrix_inv_entry_local hV_entry i j).mul (hx_coord t le_rfl j))

private lemma hasCondSubgaussianMGF_zero_const {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ≥0) :
    HasCondSubgaussianMGF m hm (fun _ ↦ (0 : ℝ)) c P := by
  refine ⟨fun _ ↦ by simp, ?_⟩
  filter_upwards [(HasCondSubgaussianMGF.fun_zero (m := m) (hm := hm) (μ := P)).mgf_le] with ω h t
  exact (h t).trans (Real.exp_le_exp.mpr (by
    simp only [NNReal.coe_zero, zero_mul, zero_div]; positivity))

private lemma ae_condExpKernel_eq_of_stronglyMeasurable {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) :
    ∀ᵐ ω ∂P, f =ᵐ[condExpKernel P m ω] fun _ ↦ f ω := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P, ∀ᵐ y ∂(condExpKernel P m ω), f y ≤ q ↔ f ω ≤ q := fun q ↦ by
    let S : Set Ω := {ω | f ω ≤ (q : ℝ)}
    have hSm : MeasurableSet[m] S := measurableSet_le hf.measurable measurable_const
    have hS : MeasurableSet S := hm S hSm
    have hint : Integrable (S.indicator fun _ ↦ (1 : ℝ)) P := (integrable_const 1).indicator hS
    have hce : P[S.indicator fun _ ↦ (1 : ℝ) | m] =ᵐ[P] S.indicator fun _ ↦ (1 : ℝ) :=
      Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator hSm) hint)
    filter_upwards [condExpKernel_ae_eq_condExp hm hS, hce] with ω hker hself
    rw [hself] at hker
    by_cases hω : ω ∈ S
    · have h1 : (condExpKernel P m ω).real S = 1 := by simpa [S, hω] using hker
      have h0 : (condExpKernel P m ω) Sᶜ = 0 := by
        have hc := probReal_compl_eq_one_sub (μ := condExpKernel P m ω) hS
        rw [h1, sub_self, measureReal_def, ENNReal.toReal_eq_zero_iff] at hc
        exact hc.resolve_right (measure_ne_top _ _)
      have hω' : f ω ≤ (q : ℝ) := by simpa [S] using hω
      filter_upwards [compl_mem_ae_iff.mpr h0] with y hy
      have hy' : f y ≤ (q : ℝ) := by simpa [S] using hy
      exact ⟨fun _ ↦ hω', fun _ ↦ hy'⟩
    · have h0r : (condExpKernel P m ω).real S = 0 := by simpa [S, hω] using hker
      have h0 : (condExpKernel P m ω) S = 0 := by
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0r
        exact h0r.resolve_right (measure_ne_top _ _)
      have hω' : ¬ f ω ≤ (q : ℝ) := by simpa [S] using hω
      filter_upwards [compl_mem_ae_iff.mpr h0] with y hy
      have hy' : ¬ f y ≤ (q : ℝ) := by simpa [S] using hy
      exact ⟨fun hfy ↦ absurd hfy hy', fun hfω ↦ absurd hfω hω'⟩
  rw [← ae_all_iff] at hq
  filter_upwards [hq] with ω hω
  rw [← ae_all_iff] at hω
  filter_upwards [hω] with y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact not_le_of_gt h2 ((hy q).mp h1.le)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hgt
    exact not_le_of_gt h2 ((hy q).mpr h1.le)

private lemma supermartingale_lintegral_log_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ) {S M : ℕ → Ω → ℝ}
    (hM_eq : ∀ n ω, M n ω = Real.exp (S n ω)) (hS0 : ∀ ω, S 0 ω = 0)
    (hM_adp : ∀ n, StronglyMeasurable[𝒢 n] (M n))
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ∫⁻ y, ENNReal.ofReal (M (n + 1) y) ∂(condExpKernel P (𝒢 n) ω) ≤ ENNReal.ofReal (M n ω)) :
    1 - δ / 2 ≤ P.real {ω | S T ω ≤ Real.log (2 / δ)} := by
  have hM_meas : ∀ n, Measurable (M n) := fun n ↦ ((hM_adp n).mono (𝒢.le n)).measurable
  have hlint_le : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (M n ω) ∂P ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp [hM_eq, hS0]
    | succ n ih =>
      have htrim : ∀ᵐ ω ∂(P.trim (𝒢.le n)),
          ∫⁻ y, ENNReal.ofReal (M (n + 1) y) ∂(condExpKernel P (𝒢 n) ω) ≤
            ENNReal.ofReal (M n ω) := by
        have hS : MeasurableSet[𝒢 n] {ω | ∫⁻ y, ENNReal.ofReal (M (n + 1) y)
            ∂(condExpKernel P (𝒢 n) ω) ≤ ENNReal.ofReal (M n ω)}ᶜ :=
          (measurableSet_le (hM_meas (n + 1)).ennreal_ofReal.lintegral_kernel
            (hM_adp n).measurable.ennreal_ofReal).compl
        rw [Filter.eventually_iff, mem_ae_iff, trim_measurableSet_eq (𝒢.le n) hS]
        exact mem_ae_iff.mp (hstep n)
      rw [← condExpKernel_comp_trim (μ := P) (𝒢.le n), Measure.lintegral_bind
        (Kernel.measurable (condExpKernel P (𝒢 n))).aemeasurable
        (hM_meas (n + 1)).ennreal_ofReal.aemeasurable]
      refine (lintegral_mono_ae htrim).trans ?_
      rwa [lintegral_trim (𝒢.le n) (hM_adp n).measurable.ennreal_ofReal]
  have h2δ_pos : 0 < 2 / δ := div_pos zero_lt_two hδ.1
  have hmark : ENNReal.ofReal (2 / δ) * P {ω | 2 / δ ≤ M T ω} ≤ 1 := by
    have h1 := mul_meas_ge_le_lintegral₀ (μ := P) (hM_meas T).ennreal_ofReal.aemeasurable
      (ENNReal.ofReal (2 / δ))
    have hset : {ω | ENNReal.ofReal (2 / δ) ≤ ENNReal.ofReal (M T ω)} = {ω | 2 / δ ≤ M T ω} := by
      ext ω; exact ENNReal.ofReal_le_ofReal_iff (hM_eq T ω ▸ (Real.exp_pos _).le)
    rw [hset] at h1
    exact h1.trans (hlint_le T)
  have hbad_le : P.real {ω | 2 / δ ≤ M T ω} ≤ δ / 2 := by
    have h1 : P {ω | 2 / δ ≤ M T ω} ≤ ENNReal.ofReal (δ / 2) := by
      have hpos : ENNReal.ofReal (2 / δ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr h2δ_pos
      have hne : ENNReal.ofReal (2 / δ) ≠ ⊤ := ENNReal.ofReal_ne_top
      have h2 : P {ω | 2 / δ ≤ M T ω} ≤ 1 / ENNReal.ofReal (2 / δ) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hne)).mpr (by rwa [mul_comm])
      refine h2.trans_eq ?_
      rw [one_div, ← ENNReal.ofReal_inv_of_pos h2δ_pos, inv_div]
    simpa [Measure.real, ENNReal.toReal_ofReal (div_nonneg hδ.1.le zero_le_two)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have hmeas_bad : MeasurableSet {ω | 2 / δ ≤ M T ω} :=
    measurableSet_le measurable_const (hM_meas T)
  have hgood_ge : 1 - δ / 2 ≤ P.real {ω | M T ω < 2 / δ} := by
    have hcompl : {ω | M T ω < 2 / δ} = {ω | 2 / δ ≤ M T ω}ᶜ := by ext ω; simp [not_le]
    rw [hcompl, measureReal_compl hmeas_bad, probReal_univ]
    linarith
  refine hgood_ge.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [hM_eq T ω] at hω
  simpa using Real.log_le_log (Real.exp_pos _) hω.le

private lemma vaw_subgaussian_M1_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {R : ℝ≥0} (hR : 0 < (R : ℝ)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ)
    {Δ η : ℕ → Ω → ℝ} (hΔ : ∀ s, StronglyMeasurable[𝒢 s] (Δ s))
    (hη_meas : ∀ s, StronglyMeasurable[𝒢 (s + 1)] (η s))
    (hsubG : ∀ s, HasCondSubgaussianMGF (𝒢 s) (𝒢.le s) (η s) (R ^ 2) P) :
    1 - δ / 2 ≤ P.real {ω |
      2 * ∑ t ∈ Finset.range T, η t ω * Δ t ω ≤
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, (Δ t ω) ^ 2 + 4 * (R : ℝ) ^ 2 * Real.log (2 / δ)} := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ s ∈ Finset.range n,
    (Δ s ω * η s ω / (2 * (R : ℝ) ^ 2) - (Δ s ω) ^ 2 / (8 * (R : ℝ) ^ 2))
  let M : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (S n ω)
  have hM_adp : ∀ n, StronglyMeasurable[𝒢 n] (M n) := fun n ↦
    Real.continuous_exp.comp_stronglyMeasurable (by
      rw [show S n = ∑ s ∈ Finset.range n, fun ω ↦
          Δ s ω * η s ω * (2 * (R : ℝ) ^ 2)⁻¹ - (Δ s ω) ^ 2 * (8 * (R : ℝ) ^ 2)⁻¹ by
        ext ω; simp [S, div_eq_mul_inv]]
      exact Finset.stronglyMeasurable_sum _ fun s hs ↦
        (((((hΔ s).mono (𝒢.mono (Finset.mem_range.mp hs).le)).mul
          ((hη_meas s).mono (𝒢.mono (Finset.mem_range.mp hs)))).mul_const _).sub
          ((((hΔ s).mono (𝒢.mono (Finset.mem_range.mp hs).le)).pow 2).mul_const _)))
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ∫⁻ y, ENNReal.ofReal (M (n + 1) y) ∂(condExpKernel P (𝒢 n) ω) ≤
        ENNReal.ofReal (M n ω) := fun n ↦ by
    filter_upwards [ae_condExpKernel_eq_of_stronglyMeasurable (𝒢.le n) (hM_adp n),
      ae_condExpKernel_eq_of_stronglyMeasurable (𝒢.le n) (hΔ n),
      ae_of_ae_trim (𝒢.le n) (hsubG n).mgf_le,
      ae_of_ae_trim (μ := P) (𝒢.le n)
        (Kernel.HasSubgaussianMGF.ae_forall_integrable_exp_mul (hsubG n))]
      with ω hMn hΔn hmgf_ω hint_ω
    let κ := condExpKernel P (𝒢 n) ω
    set θ : ℝ := Δ n ω / (2 * (R : ℝ) ^ 2)
    have hae : (fun y ↦ ENNReal.ofReal (M (n + 1) y)) =ᵐ[κ] fun y ↦
        ENNReal.ofReal (M n ω * Real.exp (-((Δ n ω) ^ 2 / (8 * (R : ℝ) ^ 2)))) *
          ENNReal.ofReal (Real.exp (θ * η n y)) := by
      filter_upwards [hMn, hΔn] with y hyM hyΔ
      have hS : S n y = S n ω := Real.exp_injective hyM
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      congr 1; dsimp only [M, θ]; rw [← Real.exp_add, ← Real.exp_add]; congr 1
      dsimp only [S] at hS ⊢; rw [Finset.sum_range_succ, hS, hyΔ]; ring
    have hη_exp_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (Real.exp (θ * η n y))) κ :=
      (((hη_meas n).mono (𝒢.le (n + 1))).const_mul θ).measurable.exp.ennreal_ofReal.aemeasurable
    rw [lintegral_congr_ae hae, lintegral_const_mul'' _ hη_exp_meas,
      ← ofReal_integral_eq_lintegral_ofReal (hint_ω θ)
        (ae_of_all κ fun _ ↦ (Real.exp_pos _).le)]
    have hmgf_bd : ∫ y, Real.exp (θ * η n y) ∂κ ≤
        Real.exp ((Δ n ω) ^ 2 / (8 * (R : ℝ) ^ 2)) := (hmgf_ω θ).trans_eq (by
      simp only [NNReal.coe_pow, θ]; congr 1; field_simp [hR.ne']; ring)
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hmgf_bd) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine (supermartingale_lintegral_log_prob_le hδ T (fun _ _ ↦ rfl)
    (fun _ ↦ by simp [S]) hM_adp hstep).trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hmul := mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ 4 * (R : ℝ) ^ 2)
  rw [Finset.mul_sum] at hmul
  have hrhs : ∑ t ∈ Finset.range T, 4 * (R : ℝ) ^ 2 *
      (Δ t ω * η t ω / (2 * (R : ℝ) ^ 2) - (Δ t ω) ^ 2 / (8 * (R : ℝ) ^ 2)) =
      2 * ∑ t ∈ Finset.range T, η t ω * Δ t ω -
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, (Δ t ω) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    field_simp [hR.ne']; ring
  linarith

private lemma vaw_subgaussian_M2_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {R : ℝ≥0} (hR : 0 < (R : ℝ)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ)
    {q η : ℕ → Ω → ℝ} (hq_meas : ∀ s, StronglyMeasurable[𝒢 s] (q s))
    (hq_Ico : ∀ s ω, 0 ≤ q s ω ∧ q s ω < 1)
    (hη_meas : ∀ s, StronglyMeasurable[𝒢 (s + 1)] (η s))
    (hsubG : ∀ s, HasCondSubgaussianMGF (𝒢 s) (𝒢.le s) (η s) (R ^ 2) P) :
    1 - δ / 2 ≤ P.real {ω |
      2 * ∑ t ∈ Finset.range T, q t ω * (η t ω) ^ 2 ≤
        4 * (R : ℝ) ^ 2 * ∑ t ∈ Finset.range T, q t ω + 8 * (R : ℝ) ^ 2 * Real.log (2 / δ)} := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ s ∈ Finset.range n,
    (q s ω / (4 * (R : ℝ) ^ 2) * (η s ω) ^ 2 - q s ω / 2)
  let M : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (S n ω)
  have hM_adp : ∀ n, StronglyMeasurable[𝒢 n] (M n) := fun n ↦
    Real.continuous_exp.comp_stronglyMeasurable (by
      rw [show S n = ∑ s ∈ Finset.range n, fun ω ↦
          q s ω * (4 * (R : ℝ) ^ 2)⁻¹ * (η s ω) ^ 2 - q s ω * (2 : ℝ)⁻¹ by
        ext ω; simp [S, div_eq_mul_inv]]
      exact Finset.stronglyMeasurable_sum _ fun s hs ↦
        ((((hq_meas s).mono (𝒢.mono (Finset.mem_range.mp hs).le)).mul_const _).mul
          (((hη_meas s).mono (𝒢.mono (Finset.mem_range.mp hs))).pow 2)).sub
          (((hq_meas s).mono (𝒢.mono (Finset.mem_range.mp hs).le)).mul_const _))
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ∫⁻ y, ENNReal.ofReal (M (n + 1) y) ∂(condExpKernel P (𝒢 n) ω) ≤
        ENNReal.ofReal (M n ω) := fun n ↦ by
    filter_upwards [ae_condExpKernel_eq_of_stronglyMeasurable (𝒢.le n) (hM_adp n),
      ae_condExpKernel_eq_of_stronglyMeasurable (𝒢.le n) (hq_meas n),
      ae_of_ae_trim (𝒢.le n) (hsubG n).mgf_le,
      ae_of_ae_trim (μ := P) (𝒢.le n)
        (Kernel.HasSubgaussianMGF.ae_forall_integrable_exp_mul (hsubG n))]
      with ω hMn hqn hmgf_ω hint_ω
    let κ := condExpKernel P (𝒢 n) ω
    have hae : (fun y ↦ ENNReal.ofReal (M (n + 1) y)) =ᵐ[κ] fun y ↦
        ENNReal.ofReal (M n ω * Real.exp (-(q n ω / 2))) *
          ENNReal.ofReal (Real.exp ((q n ω / (4 * (R : ℝ) ^ 2)) * (η n y) ^ 2)) := by
      filter_upwards [hMn, hqn] with y hyM hyq
      have hS : S n y = S n ω := Real.exp_injective hyM
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      congr 1; dsimp only [M]; rw [← Real.exp_add, ← Real.exp_add]; congr 1
      dsimp only [S] at hS ⊢; rw [Finset.sum_range_succ, hS, hyq]; ring
    have hmeas_exp : Measurable (fun y ↦
        ENNReal.ofReal (Real.exp ((q n ω / (4 * (R : ℝ) ^ 2)) * (η n y) ^ 2))) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (((hη_meas n).mono (𝒢.le (n + 1))).measurable.pow_const 2))).ennreal_ofReal
    rw [lintegral_congr_ae hae, lintegral_const_mul _ hmeas_exp]
    have hsq := lintegral_exp_sq_le_of_subgaussian hR
      ((hη_meas n).mono (𝒢.le (n + 1))).measurable hint_ω hmgf_ω
      (hq_Ico n ω).1 (hq_Ico n ω).2
    refine (mul_le_mul_right hsq _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine (supermartingale_lintegral_log_prob_le hδ T (fun _ _ ↦ rfl)
    (fun _ ↦ by simp [S]) hM_adp hstep).trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hmul := mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ 8 * (R : ℝ) ^ 2)
  rw [Finset.mul_sum] at hmul
  have hrhs : ∑ t ∈ Finset.range T, 8 * (R : ℝ) ^ 2 *
      (q t ω / (4 * (R : ℝ) ^ 2) * (η t ω) ^ 2 - q t ω / 2) =
      2 * ∑ t ∈ Finset.range T, q t ω * (η t ω) ^ 2 -
        4 * (R : ℝ) ^ 2 * ∑ t ∈ Finset.range T, q t ω := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    field_simp [hR.ne']; ring
  linarith

/-- **High-probability online squared-error bound for the unclipped VAW forecaster under
unbounded conditionally `R ^ 2`-sub-Gaussian noise**: if `‖a t ω‖ ≤ L` and
`y t ω - ⟪wStar, a t ω⟫` is conditionally `R ^ 2`-sub-Gaussian with respect to `𝒢 t` for all
`t < T`, then with probability at least `1 - δ`, the cumulative squared prediction error of
`vawPredict` against `⟪wStar, a t ω⟫` is at most
`2 * lam * ‖wStar‖ ^ 2 + 4 * (‖wStar‖ ^ 2 * L ^ 2 + 2 * R ^ 2) * d *`
`log (1 + T * L ^ 2 / (d * lam)) + 24 * R ^ 2 * log (2 / δ)`. -/
theorem vaw_euclidean_sq_error_prob_le_of_subgaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {d : ℕ} (hd : 1 ≤ d) {lam L : ℝ} (hlam : 0 < lam) (hL : 0 ≤ L) (R : ℝ≥0)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} {a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t))
    (hy_meas : ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (y t))
    (ha_bdd : ∀ t < T, ∀ ω, ‖a t ω‖ ≤ L)
    (hsubG : ∀ t < T,
      HasCondSubgaussianMGF (𝒢 t) (𝒢.le t) (fun ω ↦ y t ω - @inner ℝ _ _ wStar (a t ω))
        (R ^ 2) P) :
    1 - δ ≤ P.real {ω | ∑ t ∈ Finset.range T,
        (vawPredict lam (fun s ↦ WithLp.ofLp (a s ω)) (fun s ↦ y s ω) t -
          @inner ℝ _ _ wStar (a t ω)) ^ 2 ≤
      2 * lam * ‖wStar‖ ^ 2 + 4 * (‖wStar‖ ^ 2 * L ^ 2 + 2 * (R : ℝ) ^ 2) * (d : ℝ) *
        Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam)) +
        24 * (R : ℝ) ^ 2 * Real.log (2 / δ)} := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hinner : ∀ (u v : EuclideanSpace ℝ (Fin d)),
      @inner ℝ _ _ u v = (WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp v) := fun u v ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hw_sq : (WithLp.ofLp wStar) ⬝ᵥ (WithLp.ofLp wStar) = ‖wStar‖ ^ 2 := by
    rw [← hinner wStar wStar, real_inner_self_eq_norm_sq]
  let x : ℕ → Ω → Fin d → ℝ := fun s ω ↦ if s < T then WithLp.ofLp (a s ω) else 0
  let y' : ℕ → Ω → ℝ := fun s ω ↦ if s < T then y s ω else 0
  let η : ℕ → Ω → ℝ := fun s ω ↦ if s < T then y s ω - @inner ℝ _ _ wStar (a s ω) else 0
  let μ : ℕ → Ω → ℝ := fun s ω ↦ (WithLp.ofLp wStar) ⬝ᵥ x s ω
  have hμ_eq : ∀ t < T, ∀ ω, μ t ω = @inner ℝ _ _ wStar (a t ω) := fun t ht ω ↦ by
    simp only [μ, x, ht, ↓reduceIte, ← hinner]
  have hη_eq : ∀ s ω, η s ω = y' s ω - μ s ω := fun s ω ↦ by
    by_cases hs : s < T
    · simp only [η, y', hs, ↓reduceIte, hμ_eq s hs ω]
    · simp only [η, y', μ, x, hs, ↓reduceIte, dotProduct_zero, sub_self]
  have hvaw_eq : ∀ t < T, ∀ ω,
      vawPredict lam (fun s ↦ WithLp.ofLp (a s ω)) (fun s ↦ y s ω) t =
        vawPredict lam (fun s ↦ x s ω) (fun s ↦ y' s ω) t := fun t ht ω ↦ by
    simp only [vawPredict_def, vawDesignMatrix_def, vawResponseVec_def]
    have hx_t : WithLp.ofLp (a t ω) = x t ω := by simp only [x, ht, ↓reduceIte]
    have hV : ∑ s ∈ Finset.range (t + 1),
          Matrix.vecMulVec (WithLp.ofLp (a s ω)) (WithLp.ofLp (a s ω)) =
        ∑ s ∈ Finset.range (t + 1), Matrix.vecMulVec (x s ω) (x s ω) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hst : s < T := Nat.lt_of_lt_of_le (Finset.mem_range.mp hs) ht
        simp [x, hst]
    have hr : ∑ s ∈ Finset.range t, y s ω • WithLp.ofLp (a s ω) =
        ∑ s ∈ Finset.range t, y' s ω • x s ω :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hst : s < T := lt_trans (Finset.mem_range.mp hs) ht
        simp [x, y', hst]
    rw [hx_t, hV, hr]
  have hx_sq : ∀ t < T, ∀ ω, ∑ i : Fin d, (x t ω i) ^ 2 ≤ L ^ 2 := fun t ht ω ↦ by
    simp only [x, ht, ↓reduceIte]
    calc
      ∑ i : Fin d, (a t ω i) ^ 2 = ∑ i : Fin d, ‖a t ω i‖ ^ 2 := by simp [Real.norm_eq_abs]
      _ = ‖a t ω‖ ^ 2 := (EuclideanSpace.norm_sq_eq (a t ω)).symm
      _ ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ha_bdd t ht ω) 2
  have hμ_sq : ∀ t < T, ∀ ω, (μ t ω) ^ 2 ≤ ‖wStar‖ ^ 2 * L ^ 2 := fun t ht ω ↦ by
    have h1 := (abs_real_inner_le_norm wStar (a t ω)).trans
      (mul_le_mul_of_nonneg_left (ha_bdd t ht ω) (norm_nonneg wStar))
    have h2 : (μ t ω) ^ 2 ≤ (‖wStar‖ * L) ^ 2 := by
      rw [hμ_eq t ht ω]
      exact sq_le_sq.mpr (h1.trans_eq (abs_of_nonneg (mul_nonneg (norm_nonneg _) hL)).symm)
    exact h2.trans_eq (by ring)
  have hq_sum : ∀ ω, ∑ t ∈ Finset.range T,
      x t ω ⬝ᵥ ((vawDesignMatrix lam (fun s ↦ x s ω) (t + 1))⁻¹ *ᵥ x t ω) ≤
      (d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam)) := fun ω ↦ by
    simpa using sum_vawQuadraticForm_le_card_mul_log (ι := Fin d) hlam
      (x := fun s ↦ x s ω) (L := L) (T := T) fun t ht ↦ hx_sq t ht ω
  have hofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  have hx_meas : ∀ s, StronglyMeasurable[𝒢 s] (x s) := fun s ↦ by
    by_cases hs : s < T
    · simpa [x, hs] using hofLp.comp_stronglyMeasurable (ha_meas s hs)
    · simpa [x, hs] using stronglyMeasurable_const
  have hy'_meas : ∀ s, StronglyMeasurable[𝒢 (s + 1)] (y' s) := fun s ↦ by
    by_cases hs : s < T
    · simpa [y', hs] using hy_meas s hs
    · simpa [y', hs] using stronglyMeasurable_const
  have hη_meas : ∀ s, StronglyMeasurable[𝒢 (s + 1)] (η s) := fun s ↦ by
    by_cases hs : s < T
    · have ha1 : StronglyMeasurable[𝒢 (s + 1)] (a s) :=
        (ha_meas s hs).mono (𝒢.mono (Nat.le_succ s))
      have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ @inner ℝ _ _ wStar v) :=
        continuous_inner.comp (continuous_const.prodMk continuous_id)
      have hμ1 : StronglyMeasurable[𝒢 (s + 1)] (fun ω ↦ @inner ℝ _ _ wStar (a s ω)) :=
        hc.comp_stronglyMeasurable ha1
      have hsub : StronglyMeasurable[𝒢 (s + 1)] (fun ω ↦ y s ω - @inner ℝ _ _ wStar (a s ω)) :=
        (hy_meas s hs).sub hμ1
      simpa [η, hs] using hsub
    · simpa [η, hs] using stronglyMeasurable_const
  have hsubG_all : ∀ s, HasCondSubgaussianMGF (𝒢 s) (𝒢.le s) (η s) (R ^ 2) P := fun s ↦ by
    by_cases hs : s < T
    · simpa [η, hs] using hsubG s hs
    · simpa [η, hs] using hasCondSubgaussianMGF_zero_const (𝒢.le s) (R ^ 2)
  have hlog_vaw_nn : 0 ≤ Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rcases eq_zero_or_pos R with rfl | hR_pos
  · have hη_zero : ∀ᵐ ω ∂P, ∀ s ∈ Finset.range T, η s ω = 0 :=
      (ae_ball_iff (Finset.range T).countable_toSet).mpr fun s hs ↦ by
        have h0 : HasCondSubgaussianMGF (𝒢 s) (𝒢.le s) (η s) 0 P := by
          simpa using hsubG_all s
        have hker := Kernel.HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero' h0
        rwa [condExpKernel_comp_trim (𝒢.le s)] at hker
    let E_good : Set Ω := {ω | ∑ t ∈ Finset.range T,
          (vawPredict lam (fun s ↦ WithLp.ofLp (a s ω)) (fun s ↦ y s ω) t -
            @inner ℝ _ _ wStar (a t ω)) ^ 2 ≤
        2 * lam * ‖wStar‖ ^ 2 + 4 * (‖wStar‖ ^ 2 * L ^ 2 + 2 * ((0 : ℝ≥0) : ℝ) ^ 2) * (d : ℝ) *
          Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam)) +
          24 * ((0 : ℝ≥0) : ℝ) ^ 2 * Real.log (2 / δ)}
    have hae_good : ∀ᵐ ω ∂P, ω ∈ E_good := by
      filter_upwards [hη_zero] with ω hω
      have hv := vaw_sq_regret_le_sum_quadraticForm hlam (fun s ↦ x s ω) (fun s ↦ y' s ω) T
        (WithLp.ofLp wStar)
      have hy_eq : ∀ t ∈ Finset.range T, y' t ω = μ t ω := fun t ht ↦ by
        have := hω t ht; rw [hη_eq t ω] at this; linarith
      have hLHS : ∑ t ∈ Finset.range T,
          (vawPredict lam (fun s ↦ WithLp.ofLp (a s ω)) (fun s ↦ y s ω) t -
            @inner ℝ _ _ wStar (a t ω)) ^ 2 =
          ∑ t ∈ Finset.range T, (vawPredict lam (fun s ↦ x s ω) (fun s ↦ y' s ω) t - y' t ω) ^ 2 :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [hvaw_eq t (Finset.mem_range.mp ht) ω, hy_eq t ht,
            hμ_eq t (Finset.mem_range.mp ht) ω]
      have hmid0 : ∑ t ∈ Finset.range T, (WithLp.ofLp wStar ⬝ᵥ x t ω - y' t ω) ^ 2 = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          dsimp [μ] at hy_eq; rw [hy_eq t ht, sub_self, zero_pow two_ne_zero]
      have hq_y : ∑ t ∈ Finset.range T,
          (x t ω ⬝ᵥ ((vawDesignMatrix lam (fun s ↦ x s ω) (t + 1))⁻¹ *ᵥ x t ω)) * (y' t ω) ^ 2 ≤
          ‖wStar‖ ^ 2 * L ^ 2 *
            ((d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam))) := by
        let q' : ℕ → ℝ := fun t ↦
          x t ω ⬝ᵥ ((vawDesignMatrix lam (fun s ↦ x s ω) (t + 1))⁻¹ *ᵥ x t ω)
        calc
          ∑ t ∈ Finset.range T, q' t * (y' t ω) ^ 2
            ≤ ∑ t ∈ Finset.range T, q' t * (‖wStar‖ ^ 2 * L ^ 2) :=
              Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
                (by rw [hy_eq t ht]; exact hμ_sq t (Finset.mem_range.mp ht) ω)
                (vawQuadraticForm_succ_nonneg hlam (fun s ↦ x s ω) t)
          _ = (∑ t ∈ Finset.range T, q' t) * (‖wStar‖ ^ 2 * L ^ 2) := by rw [← Finset.sum_mul]
          _ ≤ ((d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam))) *
                (‖wStar‖ ^ 2 * L ^ 2) := mul_le_mul_of_nonneg_right (hq_sum ω) (by positivity)
          _ = _ := by ring
      dsimp only [E_good, Set.mem_ofPred_eq]
      rw [hLHS]; rw [hmid0, sub_zero, hw_sq] at hv
      have h1 : lam * ‖wStar‖ ^ 2 + ‖wStar‖ ^ 2 * L ^ 2 *
          ((d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam))) ≤
          2 * lam * ‖wStar‖ ^ 2 + 4 * (‖wStar‖ ^ 2 * L ^ 2 + 2 * ((0 : ℝ≥0) : ℝ) ^ 2) * (d : ℝ) *
            Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam)) +
            24 * ((0 : ℝ≥0) : ℝ) ^ 2 * Real.log (2 / δ) := by
        simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, add_zero, zero_mul]
        linarith [show 0 ≤ lam * ‖wStar‖ ^ 2 by positivity,
          show 0 ≤ ‖wStar‖ ^ 2 * L ^ 2 *
            ((d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam))) by positivity]
      linarith
    have h0 : P E_goodᶜ = 0 := ae_iff.mp hae_good
    have hu := measure_union_le (μ := P) E_good E_goodᶜ
    simp only [Set.union_compl_self, measure_univ, h0, add_zero] at hu
    have heq : P E_good = 1 := le_antisymm prob_le_one hu
    linarith [hδ.1, show P.real E_good = 1 by simp [Measure.real, heq]]
  · have hR_coe : 0 < (R : ℝ) := NNReal.coe_pos.mpr hR_pos
    let Δ : ℕ → Ω → ℝ := fun s ω ↦ vawPredict lam (fun k ↦ x k ω) (fun k ↦ y' k ω) s - μ s ω
    let q : ℕ → Ω → ℝ := fun s ω ↦
      x s ω ⬝ᵥ ((vawDesignMatrix lam (fun k ↦ x k ω) (s + 1))⁻¹ *ᵥ x s ω)
    have hΔ_meas : ∀ s, StronglyMeasurable[𝒢 s] (Δ s) := fun s ↦ by
      refine (stronglyMeasurable_vawPredict (ℱ := 𝒢) lam (x := x) (y := y') (t := s)
        (fun k _ ↦ hx_meas k) (fun k _ ↦ hy'_meas k)).sub ?_
      rw [show μ s = ∑ i : Fin d, fun ω ↦ wStar i * x s ω i by ext ω; simp [μ, dotProduct]]
      exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        StronglyMeasurable.const_mul ((continuous_apply i).comp_stronglyMeasurable (hx_meas s)) _
    have hq_meas : ∀ s, StronglyMeasurable[𝒢 s] (q s) :=
      fun s ↦ stronglyMeasurable_vawQuadraticForm lam hx_meas s
    have hM1 := vaw_subgaussian_M1_prob_le hR_coe hδ T hΔ_meas hη_meas hsubG_all
    have hM2 := vaw_subgaussian_M2_prob_le hR_coe hδ T hq_meas
      (fun s ω ↦ ⟨vawQuadraticForm_succ_nonneg hlam (fun k ↦ x k ω) s,
        vawQuadraticForm_succ_lt_one hlam (fun k ↦ x k ω) s⟩)
      hη_meas hsubG_all
    let E₁ : Set Ω := {ω | 2 * ∑ t ∈ Finset.range T, η t ω * Δ t ω ≤
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, (Δ t ω) ^ 2 + 4 * (R : ℝ) ^ 2 * Real.log (2 / δ)}
    let E₂ : Set Ω := {ω | 2 * ∑ t ∈ Finset.range T, q t ω * (η t ω) ^ 2 ≤
      4 * (R : ℝ) ^ 2 * ∑ t ∈ Finset.range T, q t ω + 8 * (R : ℝ) ^ 2 * Real.log (2 / δ)}
    have hinter : 1 - δ ≤ P.real (E₁ ∩ E₂) := by
      have hm1 : MeasurableSet E₁ := measurableSet_le
        (measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
          ((hη_meas t).mono (𝒢.le _)).measurable.mul ((hΔ_meas t).mono (𝒢.le _)).measurable))
        ((measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
          (((hΔ_meas t).mono (𝒢.le _)).measurable).pow_const 2)).add measurable_const)
      have hm2 : MeasurableSet E₂ := measurableSet_le
        (measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
          ((hq_meas t).mono (𝒢.le _)).measurable.mul
            ((((hη_meas t).mono (𝒢.le _)).measurable).pow_const 2)))
        ((measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
          ((hq_meas t).mono (𝒢.le _)).measurable)).add measurable_const)
      have hu := measureReal_union_le (μ := P) E₁ᶜ E₂ᶜ
      rw [← Set.compl_inter E₁ E₂, probReal_compl_eq_one_sub (hm1.inter hm2),
        probReal_compl_eq_one_sub hm1, probReal_compl_eq_one_sub hm2] at hu
      linarith
    refine hinter.trans (measureReal_mono fun ω ⟨h1, h2⟩ ↦ ?_)
    have hv := vaw_sq_regret_le_sum_quadraticForm hlam (fun s ↦ x s ω) (fun s ↦ y' s ω) T
      (WithLp.ofLp wStar)
    have hsplit : ∑ t ∈ Finset.range T,
        (vawPredict lam (fun s ↦ x s ω) (fun s ↦ y' s ω) t - y' t ω) ^ 2 -
        ∑ t ∈ Finset.range T, (WithLp.ofLp wStar ⬝ᵥ x t ω - y' t ω) ^ 2 =
        ∑ t ∈ Finset.range T, (Δ t ω) ^ 2 - 2 * ∑ t ∈ Finset.range T, η t ω * Δ t ω := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hyt : y' t ω = μ t ω + η t ω := by rw [hη_eq t ω]; ring
      dsimp [Δ]; rw [hyt]; change (vawPredict lam (fun s ↦ x s ω) (fun s ↦ y' s ω) t -
        (μ t ω + η t ω)) ^ 2 - (μ t ω - (μ t ω + η t ω)) ^ 2 = _
      ring
    have hy_sq : ∑ t ∈ Finset.range T, q t ω * (y' t ω) ^ 2 ≤
        2 * (‖wStar‖ ^ 2 * L ^ 2) * ∑ t ∈ Finset.range T, q t ω +
          2 * ∑ t ∈ Finset.range T, q t ω * (η t ω) ^ 2 := by
      have hstep_sq : ∀ t ∈ Finset.range T,
          q t ω * (y' t ω) ^ 2 ≤
            2 * (‖wStar‖ ^ 2 * L ^ 2) * q t ω + 2 * (q t ω * (η t ω) ^ 2) := fun t ht ↦ by
        have hq0 := vawQuadraticForm_succ_nonneg hlam (fun s ↦ x s ω) t
        have hyt : y' t ω = μ t ω + η t ω := by rw [hη_eq t ω]; ring
        have hy2 : (y' t ω) ^ 2 ≤ 2 * (μ t ω) ^ 2 + 2 * (η t ω) ^ 2 := by
          rw [hyt]; nlinarith [sq_nonneg (μ t ω - η t ω)]
        have hμ2 := hμ_sq t (Finset.mem_range.mp ht) ω
        have hq_mul : q t ω * (y' t ω) ^ 2 ≤
            q t ω * (2 * (‖wStar‖ ^ 2 * L ^ 2) + 2 * (η t ω) ^ 2) :=
          mul_le_mul_of_nonneg_left (hy2.trans (by linarith)) hq0
        exact hq_mul.trans_eq (by ring)
      calc
        ∑ t ∈ Finset.range T, q t ω * (y' t ω) ^ 2
          ≤ ∑ t ∈ Finset.range T, (2 * (‖wStar‖ ^ 2 * L ^ 2) * q t ω +
              2 * (q t ω * (η t ω) ^ 2)) := Finset.sum_le_sum hstep_sq
        _ = 2 * (‖wStar‖ ^ 2 * L ^ 2) * ∑ t ∈ Finset.range T, q t ω +
              2 * ∑ t ∈ Finset.range T, q t ω * (η t ω) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hq_bd := hq_sum ω
    have hhalf_Δ : (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, (Δ t ω) ^ 2 ≤
        lam * ‖wStar‖ ^ 2 + 2 * (‖wStar‖ ^ 2 * L ^ 2 + 2 * (R : ℝ) ^ 2) *
          ((d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam))) +
          12 * (R : ℝ) ^ 2 * Real.log (2 / δ) := by
      have hv' : ∑ t ∈ Finset.range T, (Δ t ω) ^ 2 -
          2 * ∑ t ∈ Finset.range T, η t ω * Δ t ω ≤
          lam * ‖wStar‖ ^ 2 + ∑ t ∈ Finset.range T, q t ω * (y' t ω) ^ 2 := by
        simpa only [hsplit, hw_sq] using hv
      have hcoef : 0 ≤ 2 * (‖wStar‖ ^ 2 * L ^ 2 + 2 * (R : ℝ) ^ 2) := by positivity
      have hq_bd' := mul_le_mul_of_nonneg_left hq_bd hcoef
      dsimp only [q, E₁, E₂, Set.mem_ofPred_eq] at hv' hy_sq h1 h2
      linarith
    have hLHS_eq : ∑ t ∈ Finset.range T,
        (vawPredict lam (fun s ↦ WithLp.ofLp (a s ω)) (fun s ↦ y s ω) t -
          @inner ℝ _ _ wStar (a t ω)) ^ 2 =
        ∑ t ∈ Finset.range T, (Δ t ω) ^ 2 :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [hvaw_eq t (Finset.mem_range.mp ht) ω, ← hμ_eq t (Finset.mem_range.mp ht) ω]
    rw [Set.mem_ofPred_eq, hLHS_eq]
    linarith

/-! ### Corollary 6.2 Under Unbounded Conditionally Sub-Gaussian and Gaussian Noise -/

private lemma vaw_unclipped_shifted_regressionOracle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {d : ℕ} (hd : 1 ≤ d) {b lam D_a δ : ℝ} (hlam : 0 < lam) (hDa : 0 ≤ D_a) (R : ℝ≥0)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} {a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {zObs : ℕ → Ω → ℝ} {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : ‖wStar‖ ≤ 1)
    (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t))
    (hz_meas : ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zObs t))
    (ha_bdd : ∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a)
    (hsubG : ∀ t < T,
      HasCondSubgaussianMGF (𝒢 t) (𝒢.le t)
        (fun ω ↦ zObs t ω - (@inner ℝ _ _ wStar (a t ω) - b)) (R ^ 2) P) :
    SatisfiesOnlineRegressionOracle P (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
        @inner ℝ _ _ wStar p.1 - b) T δ a (fun _ _ ↦ ())
      (fun t ω ↦ linearVawUnclippedZHat lam b (a · ω) (zObs · ω) t)
      (linearVawSubgaussianRegOR d T lam D_a R δ) := by
  let yShift : ℕ → Ω → ℝ := fun t ω ↦ zObs t ω + b
  have hy_sub : ∀ t < T,
      HasCondSubgaussianMGF (𝒢 t) (𝒢.le t) (fun ω ↦ yShift t ω - @inner ℝ _ _ wStar (a t ω))
        (R ^ 2) P := fun t ht ↦ by
    simpa only [yShift, show ∀ ω, zObs t ω + b - @inner ℝ _ _ wStar (a t ω) =
      zObs t ω - (@inner ℝ _ _ wStar (a t ω) - b) from fun ω ↦ by ring] using hsubG t ht
  have hvaw := vaw_euclidean_sq_error_prob_le_of_subgaussian hd hlam hDa R hδ ha_meas
    (fun t ht ↦ (hz_meas t ht).add stronglyMeasurable_const) ha_bdd hy_sub
  rw [satisfiesOnlineRegressionOracle_iff]
  refine hvaw.trans (measureReal_mono fun ω hω ↦ ?_); simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [show ∑ t ∈ Finset.range T,
      (linearVawUnclippedZHat lam b (a · ω) (zObs · ω) t - (@inner ℝ _ _ wStar (a t ω) - b)) ^ 2 =
    ∑ t ∈ Finset.range T, (vawPredict lam (fun s ↦ WithLp.ofLp (a s ω))
      (fun s ↦ yShift s ω) t - @inner ℝ _ _ wStar (a t ω)) ^ 2 from
    Finset.sum_congr rfl fun t _ ↦ by rw [linearVawUnclippedZHat_def]; dsimp [yShift]; ring]
  have hw_sq : ‖wStar‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg wStar]
  have hlog_nn : 0 ≤ Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h1 : 2 * lam * ‖wStar‖ ^ 2 ≤ 2 * lam := by nlinarith
  have h2 : 4 * (‖wStar‖ ^ 2 * D_a ^ 2 + 2 * (R : ℝ) ^ 2) * (d : ℝ) *
      Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) ≤
      4 * (D_a ^ 2 + 2 * (R : ℝ) ^ 2) * (d : ℝ) *
        Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) := by
    have : ‖wStar‖ ^ 2 * D_a ^ 2 ≤ D_a ^ 2 := by nlinarith [sq_nonneg D_a]
    gcongr
  rw [linearVawSubgaussianRegOR_def]
  exact hω.trans (by linarith)

private lemma vaw_unclipped_shifted_meas {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {d : ℕ} (lam b : ℝ) {T : ℕ}
    {a : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {zObs : ℕ → Ω → ℝ}
    (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t))
    (hz_meas : ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zObs t)) :
    ∀ t < T, Measurable fun ω ↦ linearVawUnclippedZHat lam b (a · ω) (zObs · ω) t := fun t ht ↦ by
  have hofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  have hsm := stronglyMeasurable_vawPredict (ι := Fin d) (ℱ := 𝒢) lam
    (x := fun s ω ↦ WithLp.ofLp (a s ω)) (y := fun s ω ↦ zObs s ω + b) (t := t)
    (fun s hs ↦ hofLp.comp_stronglyMeasurable (ha_meas s (lt_of_le_of_lt hs ht)))
    (fun s hs ↦ (hz_meas s (lt_trans hs ht)).add stronglyMeasurable_const)
  exact ((hsm.sub stronglyMeasurable_const).mono (𝒢.le t)).measurable

private lemma measurable_fStar_linear_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d)) (b : ℝ) {T : ℕ}
    {a : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t)) :
    ∀ t < T, Measurable fun ω ↦ @inner ℝ _ _ wStar (a t ω) - b := fun t ht ↦
  (((continuous_const.inner continuous_id).sub continuous_const).comp_stronglyMeasurable
    (ha_meas t ht) |>.mono (𝒢.le t)).measurable

/-- **Corollary 6.2 (`cor:ex:linearalgorithmbound`, finite-sample unbounded conditionally
sub-Gaussian form)**: running `m` parallel unclipped shifted VAW forecasters each at failure
probability `δ / m` (`1 ≤ m`, `1 ≤ d`) under unbounded conditionally `R ^ 2`-sub-Gaussian feedback,
Algorithm 3 (OGD + Carathéodory on `polytopicOptimisticSet`), and radial scaling onto
`polytopicPessimisticSet`, with probability at least `1 - 3 * δ` every played action satisfies all
`m` linear constraints simultaneously and achieves the infimized eluder-complexity regret bound. -/
theorem cor_polytopic_algorithm_subgaussian_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ}
    {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {T : ℕ} (hT : 1 ≤ T) {b lam D_a D_ℓ δ : ℝ}
    (R : ℝ≥0) (hb : 0 < b) (hlam : 0 < lam) (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ)
    (hδ : δ ∈ Set.Ioo 0 1) {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hX_closed : IsClosed X_act) (hX_conv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a)
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ X_act)
    (hA₀_ball : A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b})
    {wStar : Fin m → EuclideanSpace ℝ (Fin d)} (hwStar : ∀ i, ‖wStar i‖ ≤ 1)
    {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zVec : Fin m → ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t))
    (hz_meas : ∀ i, ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zVec i t))
    (ha_bdd : ∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) (hg_bdd : ∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ)
    (hsubG : ∀ i, ∀ t < T,
      HasCondSubgaussianMGF (𝒢 t) (𝒢.le t)
        (fun ω ↦ zVec i t ω - (@inner ℝ _ _ (wStar i) (a t ω) - b)) (R ^ 2) P)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω)))
    (hW_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ polytopicWidth hm (fun i ↦
      linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t) (a t ω)))
    (hcond_ℓ : ∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', @inner ℝ _ _ (g t ω) a'
        ∂(polytopicSubgaussianOracleDist hm T lam D_a D_ℓ R b δ X_act a g zVec a_init t ω))
    (hcond_W : ∀ t < T, P[fun ω ↦ polytopicWidth hm (fun i ↦
        linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)
          (a t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ a', polytopicWidth hm (fun i ↦
        linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t) a'
        ∂(polytopicSubgaussianOracleDist hm T lam D_a D_ℓ R b δ X_act a g zVec a_init t ω))
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ polytopicPessimisticSet X_act
      (fun i ↦ linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)) :
    let regOR_m := linearVawSubgaussianRegOR d T lam D_a R (δ / m)
    let B_f := D_a + b; let κ_bar := D_ℓ * D_a / b
    1 - 3 * δ ≤ P.real {ω |
      (∀ i : Fin m, ∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
        @inner ℝ _ _ (wStar i) p.1 - b) (a t ω) ()) ∧
      cumLoss (linearLoss d Unit) T (a · ω) (fun _ ↦ ()) (g · ω) -
        sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) ''
          {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}) ≤
        κ_bar * eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR_m T *
          (m : ℝ) + 2 * D_ℓ * D_a * Real.sqrt T +
          (2 * D_ℓ * D_a + 2 * B_f * κ_bar) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))} := by
  dsimp only; set regOR_m := linearVawSubgaussianRegOR d T lam D_a R (δ / m)
  set B_f := D_a + b; set κ_bar := D_ℓ * D_a / b
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1m : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hδm : δ / m ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hδ.1 hm_pos, (div_lt_one hm_pos).mpr (hδ.2.trans_le h1m)⟩
  let fStar : Fin m → EuclideanSpace ℝ (Fin d) × Unit → ℝ :=
    fun i p ↦ @inner ℝ _ _ (wStar i) p.1 - b
  let F_seq : Ω → ℕ → Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ) := fun ω s i ↦
    if s < T then linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) s
    else unitLinearConstraintClass d b
  let O_seq : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d)) :=
    fun s ω ↦ polytopicOptimisticSet X_act (F_seq ω s)
  let pTilde := linearConstructiveOracleDist O_seq g (ogdStepSize D_a D_ℓ T) a_init
  let p : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun t ω ↦ linearScalingMapping (pTilde t ω) (polytopicPessimisticSet X_act (F_seq ω t))
  have hBf_pos : 0 < B_f := by positivity
  have hκ_nn : 0 ≤ κ_bar := by positivity
  have hreg_nn : 0 ≤ regOR_m := by
    have : 0 ≤ Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have : 0 ≤ Real.log (2 / (δ / m)) := Real.log_nonneg (by
      rw [le_div_iff₀ hδm.1]; linarith [hδm.2])
    dsimp [regOR_m]; rw [linearVawSubgaussianRegOR_def]; positivity
  have hF_unit : ∀ ω s i, F_seq ω s i ⊆ unitLinearConstraintClass d b := fun ω s i ↦ by
    dsimp [F_seq]; split_ifs <;> [exact versionSpace_subset _ _ _ _ _ s; exact Set.Subset.rfl]
  have hF_lt : ∀ t < T, ∀ ω, F_seq ω t = fun i ↦
      linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t :=
    fun t ht ω ↦ funext fun i ↦ by dsimp [F_seq]; split_ifs; rfl
  have ha_pess_F : ∀ t < T, ∀ ω, a t ω ∈ polytopicPessimisticSet X_act (F_seq ω t) :=
    fun t ht ω ↦ by rw [hF_lt t ht ω]; exact ha_pess t ht ω
  have hW_meas_F : ∀ t < T, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ polytopicWidth hm (F_seq ω t) (a t ω)) := fun t ht ↦ by
    simpa [show (fun ω ↦ polytopicWidth hm (F_seq ω t) (a t ω)) = _ from
      funext fun ω ↦ by rw [hF_lt t ht ω]] using hW_meas t ht
  have ha_X : ∀ t < T, ∀ ω, a t ω ∈ X_act :=
    fun t ht ω ↦ polytopicPessimisticSet_subset X_act (F_seq ω t) (ha_pess_F t ht ω)
  have hF_bdd_on := abs_le_of_mem_unitLinearConstraintClass hb hX_bdd
  let E_OR : Fin m → Set Ω := fun i ↦ {ω | ∑ t ∈ Finset.range T,
    (linearVawUnclippedZHat lam b (a · ω) (zVec i · ω) t - fStar i (a t ω, ())) ^ 2 ≤ regOR_m}
  have hOR_meas : ∀ i : Fin m, MeasurableSet (E_OR i) := fun i ↦
    measurableSet_le (Finset.measurable_sum _ fun t ht ↦
      ((vaw_unclipped_shifted_meas lam b ha_meas (hz_meas i) t (Finset.mem_range.mp ht)).sub
        (measurable_fStar_linear_sub (wStar i) b ha_meas t (Finset.mem_range.mp ht))).pow_const 2)
      measurable_const
  have hOR_all : 1 - δ ≤ P.real (⋂ i : Fin m, E_OR i) :=
    measureReal_inter_fintype_ge hm hOR_meas fun i ↦ by
      have h := vaw_unclipped_shifted_regressionOracle hd hlam hDa R hδm (hwStar i) ha_meas
        (hz_meas i) ha_bdd (hsubG i)
      rwa [satisfiesOnlineRegressionOracle_def] at h
  have hO_eq : ∀ F' : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ),
      polytopicOptimisticSet X_act F' = X_act ∩ ⋂ i, optimisticSet X_act (F' i) () :=
    fun _ ↦ Set.ext fun _ ↦ by simp
  have hP_eq : ∀ F' : Fin m → Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ),
      polytopicPessimisticSet X_act F' = X_act ∩ ⋂ i, pessimisticSet X_act (F' i) () :=
    fun _ ↦ Set.ext fun _ ↦ by simp
  have hOL : SatisfiesOnlineLearningOracle P (linearLoss d Unit) T δ
      (fun t ω ↦ O_seq t ω) (fun _ _ ↦ ()) g pTilde (2 * D_ℓ * D_a * Real.sqrt T) :=
    satisfiesOnlineLearningOracle_linearConstructiveOracle_sharp P T hδ.1.le O_seq
      (fun _ _ ↦ ()) g a_init hDa hDℓ
      (fun t _ ω ↦ by
        dsimp only [O_seq]; rw [hO_eq]
        exact (isCompact_closedBall 0 D_a).of_isClosed_subset
          (hX_closed.inter (isClosed_iInter fun i ↦
            (isCompact_optimisticSet_linear hX_closed hX_bdd (hF_unit ω t i)).isClosed))
          fun a' ha' ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hX_bdd a' ha'.1)
      (fun t _ ω a' ha' ↦ hX_bdd a' (polytopicOptimisticSet_subset X_act (F_seq ω t) ha'))
      hg_bdd (fun ω ↦ ⟨0, Set.mem_iInter₂.mpr fun t _ ↦ mem_polytopicOptimisticSet_iff.mpr
        ⟨h0, fun i ↦ zero_mem_optimisticSet_linear hb.le h0 (hF_unit ω t i)⟩⟩)
  let Z : ℕ → Ω → ℝ :=
    fun t ω ↦ @inner ℝ _ _ (g t ω) (a t ω) - κ_bar * polytopicWidth hm (F_seq ω t) (a t ω)
  let M : ℕ → Ω → ℝ := fun t ω ↦ (∫ a', @inner ℝ _ _ (g t ω) a' ∂(p t ω)) -
    κ_bar * (∫ a', polytopicWidth hm (F_seq ω t) a' ∂(p t ω))
  have hW_bdd : ∀ t < T, ∀ ω, polytopicWidth hm (F_seq ω t) (a t ω) ≤ 2 * B_f := fun t ht ω ↦ by
    rw [polytopicWidth_def]
    exact Finset.sup'_le _ _ fun i _ ↦ ProbabilityTheory.classWidth_le_two_mul hBf_pos.le
      fun f hf ↦ hF_bdd_on f (hF_unit ω t i hf) (a t ω) (ha_X t ht ω)
  have hZ_bdd : ∀ t < T, ∀ᵐ ω ∂P,
      Z t ω ∈ Set.Icc (-(D_ℓ * D_a) - 2 * B_f * κ_bar) (D_ℓ * D_a) := fun t ht ↦
    Filter.Eventually.of_forall fun ω ↦ by
      obtain ⟨hl1, hl2⟩ := abs_le.mp ((abs_real_inner_le_norm (g t ω) (a t ω)).trans
        (mul_le_mul (hg_bdd t ht ω) (ha_bdd t ht ω) (norm_nonneg _) hDℓ))
      have := polytopicWidth_nonneg hm (F_seq ω t) (a t ω); have := hW_bdd t ht ω
      dsimp [Z]; exact ⟨by nlinarith, by nlinarith⟩
  have hcond_Z : ∀ t < T, P[Z t | ℱ t] =ᵐ[P] M t := fun t ht ↦ by
    have hℓ_int : Integrable (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω)) P :=
      Integrable.of_bound ((hg_meas t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable (D_ℓ * D_a)
        (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).symm ▸
          (abs_real_inner_le_norm (g t ω) (a t ω)).trans
            (mul_le_mul (hg_bdd t ht ω) (ha_bdd t ht ω) (norm_nonneg _) hDℓ))
    have hW_int : Integrable (fun ω ↦ polytopicWidth hm (F_seq ω t) (a t ω)) P :=
      Integrable.of_bound ((hW_meas_F t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable (2 * B_f)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (polytopicWidth_nonneg hm (F_seq ω t) (a t ω))]
          exact hW_bdd t ht ω)
    have hW_eq1 : (fun ω ↦ polytopicWidth hm (F_seq ω t) (a t ω)) = fun ω ↦ polytopicWidth hm
        (fun i ↦ linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)
        (a t ω) := funext fun ω ↦ by rw [hF_lt t ht ω]
    filter_upwards [condExp_sub hℓ_int (hW_int.const_mul κ_bar) (ℱ t),
      condExp_smul (m := ℱ t) (μ := P) κ_bar (fun ω ↦ polytopicWidth hm (F_seq ω t) (a t ω)),
      hcond_ℓ t ht, hcond_W t ht] with ω hsub hsm h1 h2
    have h1' : P[fun ω' ↦ @inner ℝ _ _ (g t ω') (a t ω') | ℱ t] ω =
        ∫ a', @inner ℝ _ _ (g t ω) a' ∂(p t ω) := by
      rw [h1, polytopicSubgaussianOracleDist_def]
      dsimp only [p, pTilde, O_seq]; simp only [hO_eq, hP_eq]; rfl
    have h2' : P[fun ω' ↦ polytopicWidth hm (F_seq ω' t) (a t ω') | ℱ t] ω =
        ∫ a', polytopicWidth hm (F_seq ω t) a' ∂(p t ω) := by
      rw [hW_eq1, h2, polytopicSubgaussianOracleDist_def]
      dsimp only [p, pTilde, O_seq]; simp only [hO_eq, hP_eq]
      congr 2 with a'; rw [hF_lt t ht ω]
    have hsub' : P[Z t | ℱ t] ω = P[fun ω' ↦ @inner ℝ _ _ (g t ω') (a t ω') | ℱ t] ω -
        P[fun ω' ↦ κ_bar * polytopicWidth hm (F_seq ω' t) (a t ω') | ℱ t] ω := hsub
    have hsm' : P[fun ω' ↦ κ_bar * polytopicWidth hm (F_seq ω' t) (a t ω') | ℱ t] ω =
        κ_bar * P[fun ω' ↦ polytopicWidth hm (F_seq ω' t) (a t ω') | ℱ t] ω := hsm
    dsimp [M]; rw [hsub', hsm', h1', h2']
  obtain ⟨E_az, hmeas_az, hprob_az, hle_az⟩ := azuma_sum_sub_condExp_le
    (by nlinarith : -(D_ℓ * D_a) - 2 * B_f * κ_bar ≤ D_ℓ * D_a) hδ
    (fun t ht ↦ (hg_meas t ht).sub ((hW_meas_F t ht).const_mul κ_bar)) hZ_bdd hcond_Z
  rw [satisfiesOnlineLearningOracle_def] at hOL
  have hinter :=
    measureReal_inter₃_ge (MeasurableSet.iInter hOR_meas) hmeas_az hOR_all hOL.2 hprob_az
  refine (by linarith : 1 - 3 * δ ≤ 1 - δ - δ - δ).trans (hinter.trans (measureReal_mono ?_))
  rintro ω ⟨⟨hω_OR, hω_OL⟩, hω_az⟩; simp only [Set.mem_ofPred_eq] at hω_OL ⊢
  have hf_mem : ∀ i : Fin m, ∀ t < T, fStar i ∈ F_seq ω t i := fun i t ht ↦ by
    dsimp [F_seq]; split_ifs
    exact fStar_mem_versionSpace_of_sq_error_le (F₀ := unitLinearConstraintClass d b)
      (mem_unitLinearConstraintClass_iff.mpr ⟨wStar i, hwStar i, fun _ ↦ rfl⟩)
      (Set.mem_iInter.mp hω_OR i) t ht.le
  have hsafe : ∀ i : Fin m, ∀ t < T, IsSafeAction (fStar i) (a t ω) () := fun i t ht ↦
    isSafeAction_iff.mpr (mem_safeSet_iff.mp (pessimisticSet_subset_safeSet (A_set := X_act)
      (hf_mem i t ht) () ((mem_polytopicPessimisticSet_iff.mp (ha_pess_F t ht ω)).2 i))).2
  let S_safe : Set (EuclideanSpace ℝ (Fin d)) :=
    {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}
  have hS_ne : S_safe.Nonempty := hA₀_ne.mono fun a' ha' ↦ ⟨hA₀_sub ha', fun i ↦ by
    linarith [(real_inner_le_norm (wStar i) a').trans
      (mul_le_mul (hwStar i) (hA₀_ball ha') (norm_nonneg a') zero_le_one)]⟩
  have hbest_le : sInf ((fun a' ↦ ∑ t ∈ Finset.range T, linearLoss d Unit a' () (g t ω)) ''
        (⋂ t ∈ Finset.range T, O_seq t ω)) ≤
      sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) ''
        S_safe) := by
    refine csInf_le_csInf ⟨(T : ℝ) * -(D_ℓ * D_a), ?_⟩ (hS_ne.image _) ?_
    · rintro _ ⟨a', ha', rfl⟩
      have ha'X := polytopicOptimisticSet_subset X_act (F_seq ω 0)
        (Set.mem_iInter₂.mp ha' 0 (Finset.mem_range.mpr hT))
      calc
        (T : ℝ) * -(D_ℓ * D_a)
          = ∑ _t ∈ Finset.range T, -(D_ℓ * D_a) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range T, linearLoss d Unit a' () (g t ω) :=
            Finset.sum_le_sum fun t ht ↦ by
              rw [linearLoss_apply]
              exact (abs_le.mp ((abs_real_inner_le_norm (g t ω) a').trans
                (mul_le_mul (hg_bdd t (Finset.mem_range.mp ht) ω) (hX_bdd a' ha'X)
                  (norm_nonneg _) hDℓ))).1
    · rw [show (fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) =
        fun a' ↦ ∑ t ∈ Finset.range T, linearLoss d Unit a' () (g t ω) from
        funext fun a' ↦ fixedActionLoss_def _ _ _ _ _]
      refine Set.image_mono fun a' ⟨haX, hasafe⟩ ↦ Set.mem_iInter₂.mpr fun t ht ↦
        mem_polytopicOptimisticSet_iff.mpr ⟨haX, fun i ↦ safeSet_subset_optimisticSet (L := -B_f)
          (hf_mem i t (Finset.mem_range.mp ht))
          (fun a'' ha'' f hf ↦ (abs_le.mp (hF_bdd_on f (hF_unit ω t i hf) a'' ha'')).1)
          (mem_safeSet_iff.mpr ⟨haX, hasafe i⟩)⟩
  have hstep_sum :
      ∑ t ∈ Finset.range T, ((∫ a', linearLoss d Unit a' () (g t ω) ∂(p t ω)) -
          (∫ a', linearLoss d Unit a' () (g t ω) ∂(pTilde t ω))) ≤
        κ_bar * ∑ t ∈ Finset.range T, ∫ a', polytopicWidth hm (F_seq ω t) a' ∂(p t ω) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    refine polytopic_loss_diff_le_mul_width hm (g t ω) hb hDℓ hDa hX_closed hX_conv h0 hX_bdd
      (fun a₁ _ a₂ _ ↦ by
        rw [linearLoss_apply, linearLoss_apply, ← inner_sub_right]
        exact (abs_real_inner_le_norm (g t ω) (a₁ - a₂)).trans
          (mul_le_mul_of_nonneg_right (hg_bdd t ht' ω) (norm_nonneg _)))
      (hF_unit ω t) (hOL.1 t ht' ω)
  have haz : ∑ t ∈ Finset.range T, (Z t ω - M t ω) ≤
      (2 * D_ℓ * D_a + 2 * B_f * κ_bar) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) := by
    have haz0 := hle_az ω hω_az
    rwa [show D_ℓ * D_a - (-(D_ℓ * D_a) - 2 * B_f * κ_bar) = 2 * D_ℓ * D_a + 2 * B_f * κ_bar by
      ring] at haz0
  have hcum_split : cumLoss (linearLoss d Unit) T (a · ω) (fun _ ↦ ()) (g · ω) =
      (∑ t ∈ Finset.range T, (Z t ω - M t ω)) + (∑ t ∈ Finset.range T,
        ((∫ a', linearLoss d Unit a' () (g t ω) ∂(p t ω)) -
          (∫ a', linearLoss d Unit a' () (g t ω) ∂(pTilde t ω)))) +
      (∑ t ∈ Finset.range T, ∫ a', linearLoss d Unit a' () (g t ω) ∂(pTilde t ω)) +
      κ_bar * (∑ t ∈ Finset.range T, polytopicWidth hm (F_seq ω t) (a t ω)) -
      κ_bar * (∑ t ∈ Finset.range T, ∫ a', polytopicWidth hm (F_seq ω t) a' ∂(p t ω)) := by
    rw [cumLoss_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp [Z, M]; simp only [linearLoss_apply]; ring
  have hpoly_sum : ∑ t ∈ Finset.range T, polytopicWidth hm (F_seq ω t) (a t ω) ≤
      eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR_m T * (m : ℝ) := by
    have h1 : ∑ t ∈ Finset.range T, polytopicWidth hm (F_seq ω t) (a t ω) ≤
        ∑ i : Fin m, ∑ t ∈ Finset.range T, ProbabilityTheory.classWidth
          (linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)
          (a t ω, ()) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun t ht ↦ by
        rw [hF_lt t (Finset.mem_range.mp ht) ω]; exact polytopicWidth_le_sum hm _ (a t ω)
    have h2 : ∑ i : Fin m, ∑ t ∈ Finset.range T, ProbabilityTheory.classWidth
          (linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)
          (a t ω, ()) ≤
        ∑ _i : Fin m, eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR_m T :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [show eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR_m T =
            eluderComplexityBoundBounded (linearActionClassSub X_act b) (D_a + |b|) regOR_m T by
          simp only [B_f, abs_of_pos hb]]
        exact sum_versionSpace_width_linear_le_bounded
          (by rw [abs_of_pos hb]; exact hBf_pos) hX_bdd hreg_nn (fun t ht ↦ ha_X t ht ω)
    exact h1.trans (h2.trans_eq (by simp [mul_comm]))
  exact ⟨hsafe, by linarith [mul_le_mul_of_nonneg_left hpoly_sum hκ_nn]⟩

universe u

/-- **Corollary 6.2 (`cor:ex:linearalgorithmbound`, unconditional unbounded conditionally
sub-Gaussian big-O bound)**: given `lam > 0`, `D_a, D_ℓ ≥ 0`, and sub-Gaussian parameter `R : ℝ≥0`,
there exists a constant `C > 0` depending only on `(lam, D_a, D_ℓ, R)` such that for all
standard Borel probability spaces, `1 ≤ m`, `1 ≤ d`, `1 ≤ T`, `0 < b`, `δ ∈ (0, 1)`, and
unbounded conditionally `R ^ 2`-sub-Gaussian feedback, with probability at least `1 - 3 * δ`, all
`m` constraints hold on all `T` rounds and regret is
`≤ C * (m * d / b) * √T * log (2 + T / (d * δ))`. -/
theorem cor_polytopic_algorithm_subgaussian_bigO_unconditional {lam D_a D_ℓ : ℝ} (hlam : 0 < lam)
    (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ) (R : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ} {d m : ℕ} (hm : 1 ≤ m) {T : ℕ} {b δ : ℝ}
      {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))} {wStar : Fin m → EuclideanSpace ℝ (Fin d)}
      {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zVec : Fin m → ℕ → Ω → ℝ)
      (a_init : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 1 ≤ T → 0 < b → δ ∈ Set.Ioo 0 1 →
      IsClosed X_act → Convex ℝ X_act → (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act →
      (∀ a' ∈ X_act, ‖a'‖ ≤ D_a) → A₀.Nonempty → A₀ ⊆ X_act →
      A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} →
      {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} ⊆ A₀ →
      (∀ i, ‖wStar i‖ ≤ 1) →
      (∀ t < T, StronglyMeasurable[𝒢 t] (a t)) →
      (∀ i, ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zVec i t)) →
      (∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) → (∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ) →
      (∀ i, ∀ t < T,
        HasCondSubgaussianMGF (𝒢 t) (𝒢.le t)
          (fun ω ↦ zVec i t ω - (@inner ℝ _ _ (wStar i) (a t ω) - b)) (R ^ 2) P) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω))) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ polytopicWidth hm
        (fun i ↦ linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)
        (a t ω))) →
      (∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a', @inner ℝ _ _ (g t ω) a'
          ∂(polytopicSubgaussianOracleDist hm T lam D_a D_ℓ R b δ X_act a g zVec a_init t ω)) →
      (∀ t < T,
        P[fun ω ↦ polytopicWidth hm (fun i ↦
            linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)
              (a t ω) | ℱ t] =ᵐ[P]
        fun ω ↦ ∫ a', polytopicWidth hm (fun i ↦
            linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t) a'
          ∂(polytopicSubgaussianOracleDist hm T lam D_a D_ℓ R b δ X_act a g zVec a_init t ω)) →
      (∀ t < T, ∀ ω, a t ω ∈ polytopicPessimisticSet X_act
        (fun i ↦ linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)) →
      1 - 3 * δ ≤ P.real {ω |
        (∀ i : Fin m, ∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
          @inner ℝ _ _ (wStar i) p.1 - b) (a t ω) ()) ∧
        cumLoss (linearLoss d Unit) T (a · ω) (fun _ ↦ ()) (g · ω) -
          sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) ''
            {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}) ≤
          C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))} := by
  let L_vaw := 2 * Real.log (1 + D_a ^ 2 / lam) + 2
  let K_or := 4 * lam + 4 * (D_a ^ 2 + 2 * (R : ℝ) ^ 2) * L_vaw + 120 * (R : ℝ) ^ 2
  let C_E := (2 / Real.log (3 / 2)) * (2 * Real.log (5 * max 5 (8 * D_a ^ 2)) + 1)
  let K_U := 20 * K_or + 16 * D_a + 2
  let C_core := 1 + D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E) + 28 * D_ℓ * D_a * D_a
  let C := max (3 * C_core) (1 + 4 * D_ℓ * D_a ^ 2)
  have hC_pos : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C, hC_pos, fun {Ω mΩ _ P _ ℱ 𝒢 d m} hm {T b δ X_act A₀ wStar a g} zVec a_init hd hT
      hb hδ hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar ha_meas hz_meas
      ha_bdd hg_bdd hsubG hg_meas hW_meas hcond_ℓ hcond_W ha_pess ↦ ?_⟩
  have hbDa := ball_subset_norm_le hd hA₀_sub hX_bdd hball_A₀ hb.le
  have hmain := cor_polytopic_algorithm_subgaussian_bound hd hm hT R hb hlam hDa hDℓ hδ hX_closed
    hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hwStar zVec a_init ha_meas hz_meas ha_bdd hg_bdd
    hsubG hg_meas hW_meas hcond_ℓ hcond_W ha_pess
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by
    simpa using log_two_add_div_ge (m := 1) le_rfl hT hd hδ.1
  have hlog_nn : 0 ≤ Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by linarith
  by_cases hm_le : (m : ℝ) ≤ (T : ℝ) / ((d : ℝ) * δ)
  · have hLvaw_nn : 0 ≤ L_vaw := by
      have : 0 ≤ Real.log (1 + D_a ^ 2 / lam) :=
        Real.log_nonneg (by linarith [show 0 ≤ D_a ^ 2 / lam by positivity])
      linarith
    have h1m : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have h1d : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hδ0 := hδ.1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    set L := Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ))
    have hL_ge := log_two_add_div_ge hm hT hd hδ0
    have hreg_nn : 0 ≤ linearVawSubgaussianRegOR d T lam D_a R (δ / m) := by
      have : 0 ≤ Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) :=
        Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      have : 0 ≤ Real.log (2 / (δ / m)) := Real.log_nonneg (by
        rw [le_div_iff₀ (div_pos hδ0 hm_pos), one_mul]
        exact (div_lt_one hm_pos |>.mpr (hδ.2.trans_le h1m)).le.trans one_le_two)
      rw [linearVawSubgaussianRegOR_def]; positivity
    have hreg_le : linearVawSubgaussianRegOR d T lam D_a R (δ / m) ≤ K_or * (d : ℝ) * L := by
      rw [linearVawSubgaussianRegOR_def]
      have hd2L : 1 ≤ (d : ℝ) * (2 * L) := one_le_mul_of_one_le_of_one_le h1d (by linarith)
      have h1 : 2 * lam ≤ 4 * lam * (d : ℝ) * L :=
        (le_mul_of_one_le_right (by positivity) hd2L).trans_eq (by ring)
      have h2 : 4 * (D_a ^ 2 + 2 * (R : ℝ) ^ 2) * (d : ℝ) *
            Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) ≤
          4 * (D_a ^ 2 + 2 * (R : ℝ) ^ 2) * L_vaw * (d : ℝ) * L := by
        have hlog_vaw := log_vaw_le_mul hd hT hm hlam hδ (D_a := D_a)
        have hmul := mul_le_mul_of_nonneg_left hlog_vaw
          (by positivity : 0 ≤ 4 * (D_a ^ 2 + 2 * (R : ℝ) ^ 2) * (d : ℝ))
        exact hmul.trans_eq (by ring)
      have h3 : 24 * (R : ℝ) ^ 2 * Real.log (2 / (δ / m)) ≤ 120 * (R : ℝ) ^ 2 * (d : ℝ) * L := by
        have hlog2 : Real.log 2 ≤ 2 * L := (Real.log_le_sub_one_of_pos two_pos).trans (by linarith)
        have hlog_md : Real.log ((m : ℝ) / δ) ≤ 3 * (d : ℝ) * L := log_m_inv_le hm hT hd hδ
        have h2dL : 2 * L ≤ 2 * (d : ℝ) * L := by
          have := mul_le_mul_of_nonneg_right h1d (by linarith : 0 ≤ 2 * L)
          linarith
        have hlog_split : Real.log (2 / (δ / m)) ≤ 5 * (d : ℝ) * L := by
          rw [div_div_eq_mul_div, mul_div_assoc,
            Real.log_mul two_ne_zero (div_pos hm_pos hδ0).ne']
          linarith
        exact (mul_le_mul_of_nonneg_left hlog_split (by positivity)).trans_eq (by ring)
      exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp [K_or]; ring)
    obtain ⟨_, hbig⟩ := polytopic_bigO_of_regOR_le hm hd hT hb hDa hDℓ hbDa (by positivity)
      hreg_nn hδ hX_bdd hreg_le
    have hlog := log_two_add_mul_le_two_mul_log hδ0 hm_le
    have hle_C : 2 * C_core ≤ C := (by linarith : 2 * C_core ≤ 3 * C_core).trans (le_max_left _ _)
    refine hmain.trans (measureReal_mono fun ω ⟨hsafe, hreg⟩ ↦ ⟨hsafe, ?_⟩)
    have h1 : C_core * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T * L ≤
        C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T * Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by
      calc
        C_core * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T * L
          ≤ C_core * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
              (2 * Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))) := by gcongr
        _ = 2 * C_core * (((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
              Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))) := by ring
        _ ≤ C * (((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
              Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))) := by gcongr
        _ = C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
              Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by ring
    exact (hreg.trans hbig).trans h1
  · push Not at hm_le
    have hcaseB := polytopic_caseB_bound hm hd hT hb hDa hDℓ hbDa hδ hm_le
    have hle_C : 1 + 4 * D_ℓ * D_a ^ 2 ≤ C := le_max_right _ _
    refine hmain.trans (measureReal_mono fun ω ⟨hsafe, _⟩ ↦ ⟨hsafe, ?_⟩)
    have hwc := polytopic_worst_case_regret_le (wStar := wStar) hb hDℓ h0 hX_bdd
      (fun t ht ↦ ha_bdd t ht ω) (fun t ht ↦ hg_bdd t ht ω)
    exact (hwc.trans hcaseB).trans (by gcongr)

/-- **Corollary 6.2 (`cor:ex:linearalgorithmbound`, literal `log (T / (d * δ))` unbounded
conditionally sub-Gaussian big-O bound)**: when `2 * d ≤ T` and `δ ∈ Set.Ioc 0 (1 / 2)`, with
probability at least `1 - 3 * δ`, all `m` constraints hold on all `T` rounds and regret is
bounded by `C * (m * d / b) * √T * log (T / (d * δ))`. -/
theorem cor_polytopic_algorithm_subgaussian_bigO {lam D_a D_ℓ : ℝ} (hlam : 0 < lam)
    (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ) (R : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ} {d m : ℕ} (hm : 1 ≤ m) {T : ℕ} {b δ : ℝ}
      {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))} {wStar : Fin m → EuclideanSpace ℝ (Fin d)}
      {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zVec : Fin m → ℕ → Ω → ℝ)
      (a_init : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 1 ≤ T → 2 * d ≤ T → 0 < b → δ ∈ Set.Ioc 0 (1 / 2 : ℝ) →
      IsClosed X_act → Convex ℝ X_act → (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act →
      (∀ a' ∈ X_act, ‖a'‖ ≤ D_a) → A₀.Nonempty → A₀ ⊆ X_act →
      A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} →
      {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} ⊆ A₀ →
      (∀ i, ‖wStar i‖ ≤ 1) →
      (∀ t < T, StronglyMeasurable[𝒢 t] (a t)) →
      (∀ i, ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zVec i t)) →
      (∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) → (∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ) →
      (∀ i, ∀ t < T,
        HasCondSubgaussianMGF (𝒢 t) (𝒢.le t)
          (fun ω ↦ zVec i t ω - (@inner ℝ _ _ (wStar i) (a t ω) - b)) (R ^ 2) P) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω))) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ polytopicWidth hm
        (fun i ↦ linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)
        (a t ω))) →
      (∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a', @inner ℝ _ _ (g t ω) a'
          ∂(polytopicSubgaussianOracleDist hm T lam D_a D_ℓ R b δ X_act a g zVec a_init t ω)) →
      (∀ t < T,
        P[fun ω ↦ polytopicWidth hm (fun i ↦
            linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)
              (a t ω) | ℱ t] =ᵐ[P]
        fun ω ↦ ∫ a', polytopicWidth hm (fun i ↦
            linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t) a'
          ∂(polytopicSubgaussianOracleDist hm T lam D_a D_ℓ R b δ X_act a g zVec a_init t ω)) →
      (∀ t < T, ∀ ω, a t ω ∈ polytopicPessimisticSet X_act
        (fun i ↦ linearVawSubgaussianVersionSpace T lam D_a R b (δ / m) (a · ω) (zVec i · ω) t)) →
      1 - 3 * δ ≤ P.real {ω |
        (∀ i : Fin m, ∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
          @inner ℝ _ _ (wStar i) p.1 - b) (a t ω) ()) ∧
        cumLoss (linearLoss d Unit) T (a · ω) (fun _ ↦ ()) (g · ω) -
          sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) ''
            {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}) ≤
          C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log ((T : ℝ) / ((d : ℝ) * δ))} := by
  obtain ⟨C₀, hC₀, hprob⟩ :=
    cor_polytopic_algorithm_subgaussian_bigO_unconditional hlam hDa hDℓ R
  refine ⟨2 * C₀, by linarith, fun {Ω mΩ _ P _ ℱ 𝒢 d m} hm {T b δ X_act A₀ wStar a g} zVec
      a_init hd hT h2d hb hδ hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar
      ha_meas hz_meas ha_bdd hg_bdd hsubG hg_meas hW_meas hcond_ℓ hcond_W ha_pess ↦ ?_⟩
  have h1 := hprob hm zVec a_init hd hT hb ⟨hδ.1, lt_of_le_of_lt hδ.2 (by norm_num)⟩
    hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar ha_meas hz_meas ha_bdd
    hg_bdd hsubG hg_meas hW_meas hcond_ℓ hcond_W ha_pess
  refine h1.trans (measureReal_mono fun ω ⟨hsafe, hreg⟩ ↦ ⟨hsafe, ?_⟩)
  have hlog := log_two_add_div_le_two_mul (m := 1) hd (by simpa using h2d) hδ
  simp only [Nat.cast_one, one_mul] at hlog
  exact hreg.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring))

private lemma hasCondSubgaussianMGF_of_gaussianReal_indep {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {η : Ω → ℝ} (hη_meas : Measurable η)
    (hgauss : HasLaw η (gaussianReal 0 1) P)
    (hindep : Indep (MeasurableSpace.comap η inferInstance) m P) :
    HasCondSubgaussianMGF m hm η (1 ^ 2) P := by
  have hint : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * η ω)) P := fun t ↦
    (integrable_map_measure
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
      hη_meas.aemeasurable).mp (by
        rw [hgauss.map_eq]; exact integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t)
  refine Kernel.HasSubgaussianMGF.of_rat
    (fun t ↦ by rw [condExpKernel_comp_trim hm]; exact hint t) fun q ↦ ?_
  let f : Ω → ℝ := fun ω ↦ Real.exp ((q : ℝ) * η ω)
  let c : ℝ := Real.exp ((((1 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) * (q : ℝ) ^ 2 / 2)
  have hf_meas : Measurable[MeasurableSpace.comap η inferInstance]
      (fun ω ↦ ENNReal.ofReal (f ω)) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal.comp
      (measurable_iff_comap_le.mpr le_rfl)
  have hcond_eq : P[f | m] =ᵐ[P] fun _ ↦ c := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hint q)
      (fun s _ _ ↦ (integrable_const c).integrableOn) (fun s hs _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    have hset_l : ∫⁻ ω in s, ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal c * P s := by
      rw [← lintegral_indicator (hm s hs)]
      have hind_eq : (fun ω ↦ s.indicator (fun ω' ↦ ENNReal.ofReal (f ω')) ω) =
          fun ω ↦ ENNReal.ofReal (f ω) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
        ext ω; by_cases hω : ω ∈ s <;> simp [hω]
      rw [hind_eq, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        hη_meas.comap_le hm hindep hf_meas (measurable_const.indicator hs)]
      have htot : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal c := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint q)
          (ae_of_all P fun _ ↦ (Real.exp_pos _).le)]
        congr 1
        simpa [f, c, mgf, NNReal.coe_one] using mgf_gaussianReal hgauss (q : ℝ)
      rw [htot, lintegral_indicator (hm s hs), setLIntegral_const, one_mul]
    have hl_real : ENNReal.ofReal (∫ ω in s, f ω ∂P) = ENNReal.ofReal (∫ _ in s, c ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint q).integrableOn
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hset_l, setIntegral_const, smul_eq_mul,
        Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top P s), mul_comm]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg (hm s hs) fun _ _ ↦ (Real.exp_pos _).le)
      (setIntegral_nonneg (hm s hs) fun _ _ ↦ (Real.exp_pos _).le)).mp hl_real.symm
  have htrim_c : P[f | m] =ᵐ[P.trim hm] fun _ ↦ c :=
    (stronglyMeasurable_condExp.ae_eq_trim_iff hm stronglyMeasurable_const).mpr hcond_eq
  filter_upwards [condExp_ae_eq_trim_integral_condExpKernel hm (hint q), htrim_c] with ω hker hc
  rw [mgf, ← hker, hc]

/-- **Corollary 6.2 (`cor:ex:linearalgorithmbound`, unconditional independent standard normal
feedback)**: specialization of `cor_polytopic_algorithm_subgaussian_bigO_unconditional` to
standard normal noise coordinates `η_{i,t} = zVec i t - (⟪wStar i, a t⟫ - b) ~ 𝒩(0, 1)`
independent of `𝒢 t`. -/
theorem cor_polytopic_algorithm_gaussian_bigO_unconditional {lam D_a D_ℓ : ℝ} (hlam : 0 < lam)
    (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ) :
    ∃ C > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ} {d m : ℕ} (hm : 1 ≤ m) {T : ℕ} {b δ : ℝ}
      {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))} {wStar : Fin m → EuclideanSpace ℝ (Fin d)}
      {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zVec : Fin m → ℕ → Ω → ℝ)
      (a_init : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 1 ≤ T → 0 < b → δ ∈ Set.Ioo 0 1 →
      IsClosed X_act → Convex ℝ X_act → (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act →
      (∀ a' ∈ X_act, ‖a'‖ ≤ D_a) → A₀.Nonempty → A₀ ⊆ X_act →
      A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} →
      {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} ⊆ A₀ →
      (∀ i, ‖wStar i‖ ≤ 1) →
      (∀ t < T, StronglyMeasurable[𝒢 t] (a t)) →
      (∀ i, ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zVec i t)) →
      (∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) → (∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ) →
      (∀ i, ∀ t < T, HasLaw (fun ω ↦ zVec i t ω - (@inner ℝ _ _ (wStar i) (a t ω) - b))
        (gaussianReal 0 1) P) →
      (∀ i, ∀ t < T, Indep (MeasurableSpace.comap
        (fun ω ↦ zVec i t ω - (@inner ℝ _ _ (wStar i) (a t ω) - b)) inferInstance) (𝒢 t) P) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω))) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ polytopicWidth hm
        (fun i ↦ linearVawSubgaussianVersionSpace T lam D_a 1 b (δ / m) (a · ω) (zVec i · ω) t)
        (a t ω))) →
      (∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a', @inner ℝ _ _ (g t ω) a'
          ∂(polytopicSubgaussianOracleDist hm T lam D_a D_ℓ 1 b δ X_act a g zVec a_init t ω)) →
      (∀ t < T,
        P[fun ω ↦ polytopicWidth hm (fun i ↦
            linearVawSubgaussianVersionSpace T lam D_a 1 b (δ / m) (a · ω) (zVec i · ω) t)
              (a t ω) | ℱ t] =ᵐ[P]
        fun ω ↦ ∫ a', polytopicWidth hm (fun i ↦
            linearVawSubgaussianVersionSpace T lam D_a 1 b (δ / m) (a · ω) (zVec i · ω) t) a'
          ∂(polytopicSubgaussianOracleDist hm T lam D_a D_ℓ 1 b δ X_act a g zVec a_init t ω)) →
      (∀ t < T, ∀ ω, a t ω ∈ polytopicPessimisticSet X_act
        (fun i ↦ linearVawSubgaussianVersionSpace T lam D_a 1 b (δ / m) (a · ω) (zVec i · ω) t)) →
      1 - 3 * δ ≤ P.real {ω |
        (∀ i : Fin m, ∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
          @inner ℝ _ _ (wStar i) p.1 - b) (a t ω) ()) ∧
        cumLoss (linearLoss d Unit) T (a · ω) (fun _ ↦ ()) (g · ω) -
          sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) ''
            {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}) ≤
          C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))} := by
  obtain ⟨C, hC, hprob⟩ := cor_polytopic_algorithm_subgaussian_bigO_unconditional hlam hDa hDℓ 1
  refine ⟨C, hC, fun {Ω mΩ _ P _ ℱ 𝒢 d m} hm {T b δ X_act A₀ wStar a g} zVec a_init hd hT hb hδ
      hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar ha_meas hz_meas ha_bdd
      hg_bdd hgauss hindep hg_meas hW_meas hcond_ℓ hcond_W ha_pess ↦ ?_⟩
  have hsubG : ∀ i, ∀ t < T, HasCondSubgaussianMGF (𝒢 t) (𝒢.le t)
      (fun ω ↦ zVec i t ω - (@inner ℝ _ _ (wStar i) (a t ω) - b)) (1 ^ 2) P := fun i t ht ↦ by
    have ha1 := (ha_meas t ht).mono (𝒢.le t)
    have hz1 := (hz_meas i t ht).mono (𝒢.le (t + 1))
    have hη_m : Measurable (fun ω ↦ zVec i t ω - (@inner ℝ _ _ (wStar i) (a t ω) - b)) :=
      hz1.measurable.sub
        ((((continuous_const.inner continuous_id).sub continuous_const).comp_stronglyMeasurable
          ha1).measurable)
    exact hasCondSubgaussianMGF_of_gaussianReal_indep (𝒢.le t) hη_m (hgauss i t ht)
      (hindep i t ht)
  exact hprob hm zVec a_init hd hT hb hδ hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball
    hball_A₀ hwStar ha_meas hz_meas ha_bdd hg_bdd hsubG hg_meas hW_meas hcond_ℓ hcond_W ha_pess

/-- **Corollary 6.2 (`cor:ex:linearalgorithmbound`, literal `log (T / (d * δ))` with standard
normal noise `sec_extensions.tex:7–17`)**: under independent standard normal feedback coordinates
`zVec i t - (⟪wStar i, a t⟫ - b) ~ 𝒩(0, 1)` with `2 * d ≤ T` and `δ ∈ Set.Ioc 0 (1 / 2)`, with
probability at least `1 - 3 * δ`, all `m` constraints hold on all `T` rounds and regret is
bounded by `C * (m * d / b) * √T * log (T / (d * δ))`. -/
theorem cor_polytopic_algorithm_gaussian_bigO {lam D_a D_ℓ : ℝ} (hlam : 0 < lam) (hDa : 0 ≤ D_a)
    (hDℓ : 0 ≤ D_ℓ) :
    ∃ C > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ} {d m : ℕ} (hm : 1 ≤ m) {T : ℕ} {b δ : ℝ}
      {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))} {wStar : Fin m → EuclideanSpace ℝ (Fin d)}
      {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zVec : Fin m → ℕ → Ω → ℝ)
      (a_init : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 1 ≤ T → 2 * d ≤ T → 0 < b → δ ∈ Set.Ioc 0 (1 / 2 : ℝ) →
      IsClosed X_act → Convex ℝ X_act → (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act →
      (∀ a' ∈ X_act, ‖a'‖ ≤ D_a) → A₀.Nonempty → A₀ ⊆ X_act →
      A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} →
      {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} ⊆ A₀ →
      (∀ i, ‖wStar i‖ ≤ 1) →
      (∀ t < T, StronglyMeasurable[𝒢 t] (a t)) →
      (∀ i, ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zVec i t)) →
      (∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) → (∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ) →
      (∀ i, ∀ t < T, HasLaw (fun ω ↦ zVec i t ω - (@inner ℝ _ _ (wStar i) (a t ω) - b))
        (gaussianReal 0 1) P) →
      (∀ i, ∀ t < T, Indep (MeasurableSpace.comap
        (fun ω ↦ zVec i t ω - (@inner ℝ _ _ (wStar i) (a t ω) - b)) inferInstance) (𝒢 t) P) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω))) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ polytopicWidth hm
        (fun i ↦ linearVawSubgaussianVersionSpace T lam D_a 1 b (δ / m) (a · ω) (zVec i · ω) t)
        (a t ω))) →
      (∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a', @inner ℝ _ _ (g t ω) a'
          ∂(polytopicSubgaussianOracleDist hm T lam D_a D_ℓ 1 b δ X_act a g zVec a_init t ω)) →
      (∀ t < T,
        P[fun ω ↦ polytopicWidth hm (fun i ↦
            linearVawSubgaussianVersionSpace T lam D_a 1 b (δ / m) (a · ω) (zVec i · ω) t)
              (a t ω) | ℱ t] =ᵐ[P]
        fun ω ↦ ∫ a', polytopicWidth hm (fun i ↦
            linearVawSubgaussianVersionSpace T lam D_a 1 b (δ / m) (a · ω) (zVec i · ω) t) a'
          ∂(polytopicSubgaussianOracleDist hm T lam D_a D_ℓ 1 b δ X_act a g zVec a_init t ω)) →
      (∀ t < T, ∀ ω, a t ω ∈ polytopicPessimisticSet X_act
        (fun i ↦ linearVawSubgaussianVersionSpace T lam D_a 1 b (δ / m) (a · ω) (zVec i · ω) t)) →
      1 - 3 * δ ≤ P.real {ω |
        (∀ i : Fin m, ∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
          @inner ℝ _ _ (wStar i) p.1 - b) (a t ω) ()) ∧
        cumLoss (linearLoss d Unit) T (a · ω) (fun _ ↦ ()) (g · ω) -
          sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) ''
            {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}) ≤
          C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log ((T : ℝ) / ((d : ℝ) * δ))} := by
  obtain ⟨C₀, hC₀, hprob⟩ :=
    cor_polytopic_algorithm_gaussian_bigO_unconditional hlam hDa hDℓ
  refine ⟨2 * C₀, by linarith, fun {Ω mΩ _ P _ ℱ 𝒢 d m} hm {T b δ X_act A₀ wStar a g} zVec
      a_init hd hT h2d hb hδ hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar
      ha_meas hz_meas ha_bdd hg_bdd hgauss hindep hg_meas hW_meas hcond_ℓ hcond_W ha_pess ↦ ?_⟩
  have h1 := hprob hm zVec a_init hd hT hb ⟨hδ.1, lt_of_le_of_lt hδ.2 (by norm_num)⟩
    hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar ha_meas hz_meas ha_bdd
    hg_bdd hgauss hindep hg_meas hW_meas hcond_ℓ hcond_W ha_pess
  refine h1.trans (measureReal_mono fun ω ⟨hsafe, hreg⟩ ↦ ⟨hsafe, ?_⟩)
  have hlog := log_two_add_div_le_two_mul (m := 1) hd (by simpa using h2d) hδ
  simp only [Nat.cast_one, one_mul] at hlog
  exact hreg.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring))

end Papers.arxiv_2403_04033
