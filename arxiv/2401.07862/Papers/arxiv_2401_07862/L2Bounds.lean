module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.KernelAlgebra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spatial $L^2([0, 1])$ and Weighted $L^2_c([0, 1])$ Inequalities

This module formalizes the spatial $L^2([0, 1])$ norm `l2Norm01`, squared norm `l2Sq01`, and
exponentially weighted squared norm `weightedL2Sq01` (eq. 227, eq. 995) with Cauchy–Schwarz,
Minkowski triangle, Young convolution, and adjoint convolution estimates used throughout the
Lyapunov and passive-identifier stability analyses of Lamarque–Bhan–Shi–Krstic
(`arXiv:2401.07862v1`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter intervalIntegral

section MeasurabilityHelpers

private lemma ae_eq_sub_left_Icc' {g₁ g₂ : ℝ → ℝ}
    (hg : g₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (fun y ↦ g₁ (x - y)) =ᵐ[volume.restrict (Icc (0 : ℝ) x)] (fun y ↦ g₂ (x - y)) := by
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left x).restrict_preimage
    measurableSet_Icc (s := Icc (0 : ℝ) x)
  have hpre : (fun y : ℝ ↦ x - y) ⁻¹' Icc (0 : ℝ) x = Icc (0 : ℝ) x := by
    ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  rw [hpre] at hmp
  exact hmp.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2) hg)

private lemma ae_eq_sub_right_Ioc' {k₁ k₂ : ℝ → ℝ}
    (hk : k₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] k₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (fun y ↦ k₁ (y - x)) =ᵐ[volume.restrict (Ioc x 1)] (fun y ↦ k₂ (y - x)) := by
  have hmp := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) x).restrict_preimage
    measurableSet_Ioc (s := Ioc (0 : ℝ) (1 - x))
  have hpre : (fun y : ℝ ↦ y - x) ⁻¹' Ioc (0 : ℝ) (1 - x) = Ioc x 1 := by
    ext y; simp only [mem_preimage, mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith
  rw [hpre] at hmp
  have hsub : Ioc (0 : ℝ) (1 - x) ⊆ Icc (0 : ℝ) 1 :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (sub_le_self 1 hx.1))
  exact hmp.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae_restrict_of_subset hsub hk)

private lemma aesm_sub_left_Icc' {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1))) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (fun y ↦ g (x - y)) (volume.restrict (Icc (0 : ℝ) x)) :=
  ⟨fun y ↦ hg.mk g (x - y),
    hg.stronglyMeasurable_mk.comp_measurable (measurable_const.sub measurable_id),
    ae_eq_sub_left_Icc' hg.ae_eq_mk hx⟩

end MeasurabilityHelpers

section L2NormsAndBounds

/-- Squared $L^2([0, 1])$ norm $\int_0^1 f(x)^2\,dx$. -/
noncomputable def l2Sq01 (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (f x) ^ 2

/-- Definitional equation for `l2Sq01`. -/
theorem l2Sq01_def (f : ℝ → ℝ) : l2Sq01 f = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by rfl

/-- Pointwise evaluation equation for `l2Sq01`. -/
@[simp] theorem l2Sq01_apply (f : ℝ → ℝ) : l2Sq01 f = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by rfl

/-- $L^2([0, 1])$ norm $\sqrt{\int_0^1 f(x)^2\,dx}$ (eq. 128). -/
noncomputable def l2Norm01 (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (l2Sq01 f)

/-- Definitional equation for `l2Norm01`. -/
theorem l2Norm01_def (f : ℝ → ℝ) : l2Norm01 f = Real.sqrt (l2Sq01 f) := by rfl

/-- Pointwise evaluation equation for `l2Norm01`. -/
@[simp] theorem l2Norm01_apply (f : ℝ → ℝ) :
    l2Norm01 f = Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) := by rfl

/-- Exponentially weighted squared $L^2_c([0, 1])$ norm $\int_0^1 e^{c x} w(x)^2\,dx$
(eq. 227, eq. 995). -/
noncomputable def weightedL2Sq01 (c : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (w x) ^ 2

/-- Definitional equation for `weightedL2Sq01`. -/
theorem weightedL2Sq01_def (c : ℝ) (w : ℝ → ℝ) :
    weightedL2Sq01 c w = ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (w x) ^ 2 := by rfl

/-- Pointwise evaluation equation for `weightedL2Sq01`. -/
@[simp] theorem weightedL2Sq01_apply (c : ℝ) (w : ℝ → ℝ) :
    weightedL2Sq01 c w = ∫ x in (0 : ℝ)..1, Real.exp (c * x) * (w x) ^ 2 := by rfl

/-- Nonnegativity of `l2Sq01`. -/
theorem l2Sq01_nonneg (f : ℝ → ℝ) : 0 ≤ l2Sq01 f :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg (f x)

/-- Nonnegativity of `l2Norm01`. -/
theorem l2Norm01_nonneg (f : ℝ → ℝ) : 0 ≤ l2Norm01 f :=
  Real.sqrt_nonneg _

/-- Squaring `l2Norm01` recovers `l2Sq01`. -/
theorem l2Norm01_sq (f : ℝ → ℝ) : (l2Norm01 f) ^ 2 = l2Sq01 f :=
  Real.sq_sqrt (l2Sq01_nonneg f)

/-- Nonnegativity of `weightedL2Sq01`. -/
theorem weightedL2Sq01_nonneg (c : ℝ) (w : ℝ → ℝ) : 0 ≤ weightedL2Sq01 c w :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
    mul_nonneg (Real.exp_pos _).le (sq_nonneg (w x))

/-- Congruence of `l2Sq01` on `[0, 1]`. -/
theorem l2Sq01_congr_Icc {f₁ f₂ : ℝ → ℝ} (hf : EqOn f₁ f₂ (Icc (0 : ℝ) 1)) :
    l2Sq01 f₁ = l2Sq01 f₂ := by
  simp only [l2Sq01_apply]
  exact intervalIntegral.integral_congr fun x hx ↦ by rw [uIcc_of_le zero_le_one] at hx; rw [hf hx]

/-- Congruence of `l2Norm01` on `[0, 1]`. -/
theorem l2Norm01_congr_Icc {f₁ f₂ : ℝ → ℝ} (hf : EqOn f₁ f₂ (Icc (0 : ℝ) 1)) :
    l2Norm01 f₁ = l2Norm01 f₂ := by
  rw [l2Norm01_def, l2Norm01_def, l2Sq01_congr_Icc hf]

/-- Congruence of `weightedL2Sq01` on `[0, 1]`. -/
theorem weightedL2Sq01_congr_Icc (c : ℝ) {w₁ w₂ : ℝ → ℝ} (hw : EqOn w₁ w₂ (Icc (0 : ℝ) 1)) :
    weightedL2Sq01 c w₁ = weightedL2Sq01 c w₂ := by
  simp only [weightedL2Sq01_apply]
  exact intervalIntegral.integral_congr fun x hx ↦ by rw [uIcc_of_le zero_le_one] at hx; rw [hw hx]

/-- `IntervalIntegrable` on `[0, 1]` from `AEStronglyMeasurable` and boundedness. -/
theorem intervalIntegrable_of_aestronglyMeasurable_bdd {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    {C : ℝ} (hb : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hfin : volume (Ioc (0 : ℝ) 1) ≠ ⊤ :=
    (measure_mono Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
  refine Integrable.mono' (integrableOn_const (C := max C 0) (hs := hfin))
    (hf.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with x hx
  rw [Real.norm_eq_abs]
  exact (hb x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _)

/-- `IntervalIntegrable` of `f^2` on `[0, 1]` from `AEStronglyMeasurable` and boundedness. -/
theorem intervalIntegrable_sq_of_aestronglyMeasurable_bdd {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    {C : ℝ} (hb : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) :
    IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1 := by
  refine intervalIntegrable_of_aestronglyMeasurable_bdd (hf.pow 2) (C := (max C 0) ^ 2)
    fun x hx ↦ ?_
  rw [abs_of_nonneg (sq_nonneg (f x)), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hb x hx).trans (le_max_left _ _)) 2

private lemma intervalIntegrable_mul_of_sq_on {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hf_sq : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b)
    (hg_sq : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b) :
    IntervalIntegrable (fun x ↦ f x * g x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf_sq hg_sq ⊢
  have hmeas := (hf_m.mul hg_m).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  refine Integrable.mono' (hf_sq.add hg_sq) hmeas ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul]
  have h2 := two_mul_le_add_sq |f x| |g x|
  have hnn : 0 ≤ |f x| * |g x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  simp only [Pi.add_apply, sq_abs] at h2 ⊢
  linarith

/-- `IntervalIntegrable` of `f * g` on `[0, 1]` when `f, g` are `AEStronglyMeasurable` and
square-integrable on `[0, 1]`. -/
theorem intervalIntegrable_mul_of_sq {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hf_sq : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1)
    (hg_sq : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume 0 1) :
    IntervalIntegrable (fun x ↦ f x * g x) volume 0 1 :=
  intervalIntegrable_mul_of_sq_on zero_le_one hf_m hg_m hf_sq hg_sq

private lemma intervalIntegrable_exp_mul_sq {c : ℝ} (hc : 0 ≤ c) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun x ↦ (w x) ^ 2) volume 0 1) :
    IntervalIntegrable (fun x ↦ Real.exp (c * x) * (w x) ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hw ⊢
  have hexp_m : AEStronglyMeasurable (fun x ↦ Real.exp (c * x)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous fun x ↦ Real.exp (c * x)).aestronglyMeasurable
  refine Integrable.mono' (hw.const_mul (Real.exp c)) (hexp_m.mul hw.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg (w x)))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (sq_nonneg (w x))

/-- Lower bound `l2Sq01 w ≤ weightedL2Sq01 c w` for `c ≥ 0`. -/
theorem l2Sq01_le_weightedL2Sq01 {c : ℝ} (hc : 0 ≤ c) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun x ↦ (w x) ^ 2) volume 0 1) :
    l2Sq01 w ≤ weightedL2Sq01 c w := by
  simp only [l2Sq01_apply, weightedL2Sq01_apply]
  refine intervalIntegral.integral_mono_on zero_le_one hw (intervalIntegrable_exp_mul_sq hc hw) ?_
  intro x hx
  simpa using mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hc hx.1)) (sq_nonneg (w x))

/-- Continuous specialization of `l2Sq01_le_weightedL2Sq01`. -/
theorem l2Sq01_le_weightedL2Sq01_of_continuousOn {c : ℝ} (hc : 0 ≤ c) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) : l2Sq01 w ≤ weightedL2Sq01 c w :=
  l2Sq01_le_weightedL2Sq01 hc ((hw.pow 2).intervalIntegrable_of_Icc zero_le_one)

/-- Upper bound `weightedL2Sq01 c w ≤ exp c * l2Sq01 w` for `c ≥ 0`. -/
theorem weightedL2Sq01_le_exp_mul_l2Sq01 {c : ℝ} (hc : 0 ≤ c) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun x ↦ (w x) ^ 2) volume 0 1) :
    weightedL2Sq01 c w ≤ Real.exp c * l2Sq01 w := by
  simp only [weightedL2Sq01_apply, l2Sq01_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_exp_mul_sq hc hw)
    (hw.const_mul (Real.exp c)) ?_
  intro x hx
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (sq_nonneg (w x))

/-- Continuous specialization of `weightedL2Sq01_le_exp_mul_l2Sq01`. -/
theorem weightedL2Sq01_le_exp_mul_l2Sq01_of_continuousOn {c : ℝ} (hc : 0 ≤ c) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) : weightedL2Sq01 c w ≤ Real.exp c * l2Sq01 w :=
  weightedL2Sq01_le_exp_mul_l2Sq01 hc ((hw.pow 2).intervalIntegrable_of_Icc zero_le_one)

private lemma sq_integral_mul_le_integral_sq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  set A := ∫ x in a..b, (f x) ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, (g x) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hab
      fun x _ ↦ sq_nonneg (t * f x + g x)
    have hexp : (fun x ↦ (t * f x + g x) ^ 2) =
        fun x ↦ t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x) + (g x) ^ 2 := funext fun _ ↦ by ring
    rwa [hexp, intervalIntegral.integral_add ((hf.const_mul _).add (hfg.const_mul _)) hg,
      intervalIntegral.integral_add (hf.const_mul _) (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  by_cases hA : A = 0
  · by_cases hB : B = 0
    · simp [hB, hA]
    · exfalso
      have hbad := hquad (-(C + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have hcalc : (-(C + 1) / (2 * B)) ^ 2 * A + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        rw [hA]; field_simp [h2B]; ring
      linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hmin := hquad (-B / A)
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA]; ring
    rw [hcalc] at hmin
    exact ((div_le_iff₀ hApos).mp (sub_nonneg.mp hmin)).trans_eq (mul_comm C A)

private lemma abs_integral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b)
    (hg : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    |∫ x in a..b, f x * g x| ≤
      Real.sqrt (∫ x in a..b, (f x) ^ 2) * Real.sqrt (∫ x in a..b, (g x) ^ 2) := by
  have hnn1 : 0 ≤ ∫ x in a..b, (f x) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∫ x in a..b, (g x) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
  exact sq_integral_mul_le_integral_sq hab hf hg hfg

/-- Cauchy–Schwarz inequality on `[0, 1]` in squared form. -/
theorem sq_integral_mul_le_l2Sq01 {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1)
    (hg : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume 0 1)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume 0 1) :
    (∫ x in (0 : ℝ)..1, f x * g x) ^ 2 ≤ l2Sq01 f * l2Sq01 g :=
  sq_integral_mul_le_integral_sq zero_le_one hf hg hfg

/-- Cauchy–Schwarz inequality on `[0, 1]` for `l2Norm01`. -/
theorem abs_integral_mul_le_l2Norm01 {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1)
    (hg : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume 0 1)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume 0 1) :
    |∫ x in (0 : ℝ)..1, f x * g x| ≤ l2Norm01 f * l2Norm01 g :=
  abs_integral_mul_le_sqrt_mul_sqrt zero_le_one hf hg hfg

/-- Triangle inequality (Minkowski) for `l2Norm01`. -/
theorem l2Norm01_add_le {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1)
    (hg : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume 0 1)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume 0 1) :
    l2Norm01 (f + g) ≤ l2Norm01 f + l2Norm01 g := by
  have hsum : l2Sq01 (f + g) =
      l2Sq01 f + 2 * (∫ x in (0 : ℝ)..1, f x * g x) + l2Sq01 g := by
    simp only [l2Sq01_apply, Pi.add_apply]
    have hexp : (fun x ↦ (f x + g x) ^ 2) =
        fun x ↦ (f x) ^ 2 + 2 * (f x * g x) + (g x) ^ 2 := funext fun _ ↦ by ring
    rw [hexp, intervalIntegral.integral_add (hf.add (hfg.const_mul 2)) hg,
      intervalIntegral.integral_add hf (hfg.const_mul 2), intervalIntegral.integral_const_mul]
  have hcs := le_trans (le_abs_self _) (abs_integral_mul_le_l2Norm01 hf hg hfg)
  have hsq : l2Sq01 (f + g) ≤ (l2Norm01 f + l2Norm01 g) ^ 2 := by
    rw [hsum, ← l2Norm01_sq f, ← l2Norm01_sq g]; nlinarith
  calc l2Norm01 (f + g) = Real.sqrt (l2Sq01 (f + g)) := rfl
    _ ≤ Real.sqrt ((l2Norm01 f + l2Norm01 g) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = l2Norm01 f + l2Norm01 g :=
        Real.sqrt_sq (add_nonneg (l2Norm01_nonneg f) (l2Norm01_nonneg g))

/-- Triangle inequality for `l2Norm01` assuming `AEStronglyMeasurable` and square integrability. -/
theorem l2Norm01_add_le_of_sq {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1)
    (hg : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume 0 1) :
    l2Norm01 (f + g) ≤ l2Norm01 f + l2Norm01 g :=
  l2Norm01_add_le hf hg (intervalIntegrable_mul_of_sq hf_m hg_m hf hg)

/-- Triangle inequality for `l2Norm01` on continuous functions. -/
theorem l2Norm01_add_le_of_continuousOn {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    l2Norm01 (f + g) ≤ l2Norm01 f + l2Norm01 g :=
  l2Norm01_add_le ((hf.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((hg.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((hf.mul hg).intervalIntegrable_of_Icc zero_le_one)

private lemma integral_sq_subinterval_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {f : ℝ → ℝ} (hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1) :
    ∫ x in a..b, (f x) ^ 2 ≤ l2Sq01 f := by
  have hi1 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 a :=
    hf.mono_set (by
      rw [uIcc_of_le ha0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (hab.trans hb1))
  have hi2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b :=
    hf.mono_set (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha0 hb1)
  have hi3 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume b 1 :=
    hf.mono_set (by
      rw [uIcc_of_le hb1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left (ha0.trans hab))
  rw [l2Sq01_apply, ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h1 := intervalIntegral.integral_nonneg (μ := volume) ha0 fun x _ ↦ sq_nonneg (f x)
  have h3 := intervalIntegral.integral_nonneg (μ := volume) hb1 fun x _ ↦ sq_nonneg (f x)
  linarith

/-- Pointwise bound `|halfLineConv f g x| ≤ l2Norm01 f * l2Norm01 g` for `x ∈ [0, 1]`. -/
theorem abs_halfLineConv_le_l2Norm01_mul_l2Norm01 {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hf_sq : IntervalIntegrable (fun y ↦ (f y) ^ 2) volume 0 1)
    (hg_sq : IntervalIntegrable (fun y ↦ (g y) ^ 2) volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |halfLineConv f g x| ≤ l2Norm01 f * l2Norm01 g := by
  have hf_0x : IntervalIntegrable (fun y ↦ (f y) ^ 2) volume 0 x :=
    hf_sq.mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
  have hg_0x : IntervalIntegrable (fun z ↦ (g z) ^ 2) volume 0 x :=
    hg_sq.mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
  have hg_sub : IntervalIntegrable (fun y ↦ (g (x - y)) ^ 2) volume 0 x := by
    simpa [sub_self, sub_zero] using (hg_0x.comp_sub_left x).symm
  have hfg_0x := intervalIntegrable_mul_of_sq_on hx.1
    (hf_m.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl))
    (aesm_sub_left_Icc' hg_m hx) hf_0x hg_sub
  rw [halfLineConv_eq_intervalIntegral f g hx.1]
  refine (abs_integral_mul_le_sqrt_mul_sqrt hx.1 hf_0x hg_sub hfg_0x).trans ?_
  have hsub_eq : ∫ y in (0 : ℝ)..x, (g (x - y)) ^ 2 = ∫ z in (0 : ℝ)..x, (g z) ^ 2 := by
    simpa [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun z ↦ (g z) ^ 2) x (a := 0) (b := x)
  rw [hsub_eq]
  exact mul_le_mul (Real.sqrt_le_sqrt (integral_sq_subinterval_le le_rfl hx.1 hx.2 hf_sq))
    (Real.sqrt_le_sqrt (integral_sq_subinterval_le le_rfl hx.1 hx.2 hg_sq))
    (Real.sqrt_nonneg _) (l2Norm01_nonneg f)

/-- Continuous specialization of `abs_halfLineConv_le_l2Norm01_mul_l2Norm01`. -/
theorem abs_halfLineConv_le_l2Norm01_mul_l2Norm01_of_continuousOn {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |halfLineConv f g x| ≤ l2Norm01 f * l2Norm01 g :=
  abs_halfLineConv_le_l2Norm01_mul_l2Norm01
    (hf.aestronglyMeasurable measurableSet_Icc) (hg.aestronglyMeasurable measurableSet_Icc)
    ((hf.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((hg.pow 2).intervalIntegrable_of_Icc zero_le_one) hx

/-- $L^2([0, 1])$ convolution inequality `l2Norm01 (halfLineConv f g) ≤ l2Norm01 f * l2Norm01 g`. -/
theorem l2Norm01_halfLineConv_le_l2Norm01_mul_l2Norm01 {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hf_sq : IntervalIntegrable (fun y ↦ (f y) ^ 2) volume 0 1)
    (hg_sq : IntervalIntegrable (fun y ↦ (g y) ^ 2) volume 0 1) :
    l2Norm01 (halfLineConv f g) ≤ l2Norm01 f * l2Norm01 g := by
  have hbdd : ∀ x ∈ Icc (0 : ℝ) 1, |halfLineConv f g x| ≤ l2Norm01 f * l2Norm01 g :=
    fun x hx ↦ abs_halfLineConv_le_l2Norm01_mul_l2Norm01 hf_m hg_m hf_sq hg_sq hx
  have hsq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd
    (aestronglyMeasurable_halfLineConv_of_aestronglyMeasurable hf_m hg_m) hbdd
  have hle : l2Sq01 (halfLineConv f g) ≤ (l2Norm01 f * l2Norm01 g) ^ 2 := by
    rw [l2Sq01_apply, show (l2Norm01 f * l2Norm01 g) ^ 2 =
        ∫ _ in (0 : ℝ)..1, (l2Norm01 f * l2Norm01 g) ^ 2 by simp]
    refine intervalIntegral.integral_mono_on zero_le_one hsq intervalIntegrable_const fun x hx ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbdd x hx) 2
  calc l2Norm01 (halfLineConv f g) = Real.sqrt (l2Sq01 (halfLineConv f g)) := rfl
    _ ≤ Real.sqrt ((l2Norm01 f * l2Norm01 g) ^ 2) := Real.sqrt_le_sqrt hle
    _ = l2Norm01 f * l2Norm01 g :=
        Real.sqrt_sq (mul_nonneg (l2Norm01_nonneg f) (l2Norm01_nonneg g))

/-- Continuous specialization of `l2Norm01_halfLineConv_le_l2Norm01_mul_l2Norm01`. -/
theorem l2Norm01_halfLineConv_le_l2Norm01_mul_l2Norm01_of_continuousOn {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    l2Norm01 (halfLineConv f g) ≤ l2Norm01 f * l2Norm01 g :=
  l2Norm01_halfLineConv_le_l2Norm01_mul_l2Norm01
    (hf.aestronglyMeasurable measurableSet_Icc) (hg.aestronglyMeasurable measurableSet_Icc)
    ((hf.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((hg.pow 2).intervalIntegrable_of_Icc zero_le_one)

/-- Bound `l2Norm01 f ≤ M` when `|f x| ≤ M` on `[0, 1]`. -/
theorem l2Norm01_le_of_bdd {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hfb : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) : l2Norm01 f ≤ M := by
  have hsq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd hf_m hfb
  have hle : l2Sq01 f ≤ M ^ 2 := by
    rw [l2Sq01_apply, show M ^ 2 = ∫ _ in (0 : ℝ)..1, M ^ 2 by simp]
    refine intervalIntegral.integral_mono_on zero_le_one hsq intervalIntegrable_const fun x hx ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hfb x hx) 2
  calc l2Norm01 f = Real.sqrt (l2Sq01 f) := rfl
    _ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hle
    _ = M := Real.sqrt_sq hM

/-- $L^2([0, 1])$ Young bound `l2Norm01 (halfLineConv f g) ≤ M * l2Norm01 g` when `|f| ≤ M`
on `[0, 1]`. -/
theorem l2Norm01_halfLineConv_le_mul_l2Norm01_of_bdd {f g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hfb : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M)
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hg_sq : IntervalIntegrable (fun y ↦ (g y) ^ 2) volume 0 1) :
    l2Norm01 (halfLineConv f g) ≤ M * l2Norm01 g :=
  (l2Norm01_halfLineConv_le_l2Norm01_mul_l2Norm01 hf_m hg_m
    (intervalIntegrable_sq_of_aestronglyMeasurable_bdd hf_m hfb) hg_sq).trans
    (mul_le_mul_of_nonneg_right (l2Norm01_le_of_bdd hM hf_m hfb) (l2Norm01_nonneg g))

/-- $L^2([0, 1])$ Young bound with supremum norm `‖f * g‖_{L2} ≤ (sup_{[0,1]} |f|) * ‖g‖_{L2}`. -/
theorem l2Norm01_halfLineConv_le_sup_mul_l2Norm01 {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    l2Norm01 (halfLineConv f g) ≤ sSup ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1) * l2Norm01 g := by
  have hbdd : BddAbove ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
  have hM : 0 ≤ sSup ((fun x ↦ |f x|) '' Icc (0 : ℝ) 1) :=
    (abs_nonneg (f 0)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  exact l2Norm01_halfLineConv_le_mul_l2Norm01_of_bdd hM
    (hf.aestronglyMeasurable measurableSet_Icc) (fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩)
    (hg.aestronglyMeasurable measurableSet_Icc) ((hg.pow 2).intervalIntegrable_of_Icc zero_le_one)

/-- Pointwise bound `|adjConv01 k f x| ≤ l2Norm01 k * l2Norm01 f` for `x ∈ [0, 1]`. -/
theorem abs_adjConv01_le_l2Norm01_mul_l2Norm01 {k f : ℝ → ℝ}
    (hk_m : AEStronglyMeasurable k (volume.restrict (Icc (0 : ℝ) 1)))
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hk_sq : IntervalIntegrable (fun y ↦ (k y) ^ 2) volume 0 1)
    (hf_sq : IntervalIntegrable (fun y ↦ (f y) ^ 2) volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |adjConv01 k f x| ≤ l2Norm01 k * l2Norm01 f := by
  have hk_01x : IntervalIntegrable (fun z ↦ (k z) ^ 2) volume 0 (1 - x) :=
    hk_sq.mono_set (by
      rw [uIcc_of_le (sub_nonneg.mpr hx.2), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (sub_le_self 1 hx.1))
  have hk_sub : IntervalIntegrable (fun y ↦ (k (y - x)) ^ 2) volume x 1 := by
    simpa [sub_self] using hk_01x.comp_sub_right x
  have hf_x1 : IntervalIntegrable (fun y ↦ (f y) ^ 2) volume x 1 :=
    hf_sq.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hx.1)
  have hk_sub_m : AEStronglyMeasurable (fun y ↦ k (y - x)) (volume.restrict (Icc x 1)) := by
    refine ⟨fun y ↦ hk_m.mk k (y - x),
      hk_m.stronglyMeasurable_mk.comp_measurable (measurable_id.sub measurable_const), ?_⟩
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ae_eq_sub_right_Ioc' hk_m.ae_eq_mk hx
  have hkf_x1 := intervalIntegrable_mul_of_sq_on hx.2 hk_sub_m
    (hf_m.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left hx.1) le_rfl)) hk_sub hf_x1
  rw [adjConv01_apply]
  refine (abs_integral_mul_le_sqrt_mul_sqrt hx.2 hk_sub hf_x1 hkf_x1).trans ?_
  have hsub_eq : ∫ y in x..1, (k (y - x)) ^ 2 = ∫ z in (0 : ℝ)..(1 - x), (k z) ^ 2 := by
    simpa [sub_self] using
      intervalIntegral.integral_comp_sub_right (fun z ↦ (k z) ^ 2) x (a := x) (b := 1)
  rw [hsub_eq]
  exact mul_le_mul
    (Real.sqrt_le_sqrt (integral_sq_subinterval_le le_rfl (sub_nonneg.mpr hx.2)
      (sub_le_self 1 hx.1) hk_sq))
    (Real.sqrt_le_sqrt (integral_sq_subinterval_le hx.1 hx.2 le_rfl hf_sq))
    (Real.sqrt_nonneg _) (l2Norm01_nonneg k)

/-- $L^2([0, 1])$ bound `l2Norm01 (adjConv01 k f) ≤ l2Norm01 k * l2Norm01 f`. -/
theorem l2Norm01_adjConv01_le_l2Norm01_mul_l2Norm01 {k f : ℝ → ℝ}
    (hk_m : AEStronglyMeasurable k (volume.restrict (Icc (0 : ℝ) 1)))
    (hf_m : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hk_sq : IntervalIntegrable (fun y ↦ (k y) ^ 2) volume 0 1)
    (hf_sq : IntervalIntegrable (fun y ↦ (f y) ^ 2) volume 0 1) :
    l2Norm01 (adjConv01 k f) ≤ l2Norm01 k * l2Norm01 f := by
  have hbdd : ∀ x ∈ Icc (0 : ℝ) 1, |adjConv01 k f x| ≤ l2Norm01 k * l2Norm01 f :=
    fun x hx ↦ abs_adjConv01_le_l2Norm01_mul_l2Norm01 hk_m hf_m hk_sq hf_sq hx
  have hsq := intervalIntegrable_sq_of_aestronglyMeasurable_bdd
    (aestronglyMeasurable_adjConv01_of_aestronglyMeasurable hk_m hf_m) hbdd
  have hle : l2Sq01 (adjConv01 k f) ≤ (l2Norm01 k * l2Norm01 f) ^ 2 := by
    rw [l2Sq01_apply, show (l2Norm01 k * l2Norm01 f) ^ 2 =
        ∫ _ in (0 : ℝ)..1, (l2Norm01 k * l2Norm01 f) ^ 2 by simp]
    refine intervalIntegral.integral_mono_on zero_le_one hsq intervalIntegrable_const fun x hx ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbdd x hx) 2
  calc l2Norm01 (adjConv01 k f) = Real.sqrt (l2Sq01 (adjConv01 k f)) := rfl
    _ ≤ Real.sqrt ((l2Norm01 k * l2Norm01 f) ^ 2) := Real.sqrt_le_sqrt hle
    _ = l2Norm01 k * l2Norm01 f :=
        Real.sqrt_sq (mul_nonneg (l2Norm01_nonneg k) (l2Norm01_nonneg f))

/-- Continuous specialization of `l2Norm01_adjConv01_le_l2Norm01_mul_l2Norm01`. -/
theorem l2Norm01_adjConv01_le_l2Norm01_mul_l2Norm01_of_continuousOn {k f : ℝ → ℝ}
    (hk : ContinuousOn k (Icc (0 : ℝ) 1)) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    l2Norm01 (adjConv01 k f) ≤ l2Norm01 k * l2Norm01 f :=
  l2Norm01_adjConv01_le_l2Norm01_mul_l2Norm01
    (hk.aestronglyMeasurable measurableSet_Icc) (hf.aestronglyMeasurable measurableSet_Icc)
    ((hk.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((hf.pow 2).intervalIntegrable_of_Icc zero_le_one)

end L2NormsAndBounds

end Papers.arxiv_2401_07862
