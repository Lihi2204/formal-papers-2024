module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwassi Anani, Mensah Folly-Gbetoula, "Exact
   solution to a class of problems for the Burgers' equation on bounded intervals",
   arXiv:2409.19240, https://arxiv.org/abs/2409.19240, DOI:
   https://doi.org/10.1016/j.padiff.2024.100977. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19240/README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2409_19240.Defs
public import Papers.arxiv_2409_19240.Example2ColeIBVP
public import Papers.arxiv_2409_19240.Example2ColeLaplace
public import Papers.arxiv_2409_19240.Example2ColeSeries

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.PDE.ViscousBurgers
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Example 2 (Part 4): Two-Point BVP Uniqueness and Lerch Laplace Recovery (§3.2)

Formalizes the completion of Section 3.2 (`Anani_Folly_elsarticle-template-num_R1.tex`, L490–524)
of Anani and Folly-Gbetoula (`arXiv:2409.19240`), proving uniqueness of the homogeneous Robin
two-point BVP for `p > 0`, exact `realLaplaceTransform` agreement between `coleHeatSeries` and
`coleLaplaceSol` / `coleLaplaceSolDeriv`, time-domain recovery `(eq27)` via Lerch's uniqueness
theorem, and an end-to-end joint instantiation on `coleHeatSeries`.

## Main declarations

* `Papers.arxiv_2409_19240.eqOn_of_isHeatLaplaceTwoPointBVP`: uniqueness on `[0, 1]` for `p > 0`.
* `Papers.arxiv_2409_19240.realLaplaceTransform_coleHeatSeries`,
  `Papers.arxiv_2409_19240.realLaplaceTransform_deriv_coleHeatSeries`: exact Laplace transforms
  matching `(eq34)–(eq35)`.
* `Papers.arxiv_2409_19240.hopfColeLaplaceRatio_eq_coleBurgersSol_of_realLaplaceTransform_eq`:
  time-domain recovery `(eq27)` via Lerch's theorem.
* `Papers.arxiv_2409_19240.hopfColeLaplaceRatio_coleHeatSeries_eq_coleBurgersSol`:
  unconditional instantiation of the recovery pipeline on `coleHeatSeries`.
-/

noncomputable section

public section

namespace Papers.arxiv_2409_19240

open Filter LaplaceTransform MeasureTheory Set
open scoped Real Topology

private lemma hasDerivAt_lin_mul''' (c x : ℝ) : HasDerivAt (fun z : ℝ ↦ c * z) c x := by
  simpa using (hasDerivAt_id x).const_mul c

private lemma exp_cole_le_one' {a t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- Uniqueness for the homogeneous Neumann heat two-point BVP `-a^2 U'' + p U = φ` on `[0, 1]`
when `p > 0`. -/
theorem eqOn_of_isHeatLaplaceTwoPointBVP {a p : ℝ} (hp : 0 < p) {φ U₁ U₂ : ℝ → ℝ}
    (h1 : IsHeatLaplaceTwoPointBVP a p 0 1 0 0 φ U₁)
    (h2 : IsHeatLaplaceTwoPointBVP a p 0 1 0 0 φ U₂) :
    Set.EqOn U₁ U₂ (Set.Icc 0 1) := by
  rw [isHeatLaplaceTwoPointBVP_iff, isLaplaceTwoPointBVP_iff] at h1 h2
  obtain ⟨ha, _, _, _, hcU1, hcUx1, hdU1, hode1, hb1_0, hb1_1⟩ := h1
  obtain ⟨_, _, _, _, hcU2, hcUx2, hdU2, hode2, hb2_0, hb2_1⟩ := h2
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  set V : ℝ → ℝ := fun x ↦ U₁ x - U₂ x
  set V' : ℝ → ℝ := fun x ↦ deriv U₁ x - deriv U₂ x
  set V'' : ℝ → ℝ := fun x ↦ deriv (deriv U₁) x - deriv (deriv U₂) x
  have hV_cont : ContinuousOn V (Set.Icc 0 1) := hcU1.sub hcU2
  have hV'_cont : ContinuousOn V' (Set.Icc 0 1) := hcUx1.sub hcUx2
  have hodeV : ∀ x ∈ Set.Ioo (0 : ℝ) 1, V'' x = (p / a ^ 2) * V x := fun x hx ↦ by
    have h1x := (hode1 x hx).2
    have h2x := (hode2 x hx).2
    simp only [zero_add] at h1x h2x
    dsimp [V, V'']
    field_simp [ha2.ne']
    linarith
  have hF_cont : ContinuousOn (fun x ↦ V x * V' x) (Set.Icc 0 1) := hV_cont.mul hV'_cont
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ V y * V' y) (V' x ^ 2 + (p / a ^ 2) * V x ^ 2) x := fun x hx ↦ by
    have hV := (hdU1 x (Set.Ioo_subset_Icc_self hx)).hasDerivAt.sub
      (hdU2 x (Set.Ioo_subset_Icc_self hx)).hasDerivAt
    have hV' := (hode1 x hx).1.hasDerivAt.sub (hode2 x hx).1.hasDerivAt
    refine (hV.mul hV').congr_deriv ?_
    change V' x * V' x + V x * V'' x = _
    rw [hodeV x hx]
    ring
  have hcont_en : ContinuousOn (fun x ↦ V' x ^ 2 + (p / a ^ 2) * V x ^ 2) (Set.Icc 0 1) :=
    (hV'_cont.pow 2).add (continuousOn_const.mul (hV_cont.pow 2))
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv
    (hcont_en.intervalIntegrable_of_Icc zero_le_one)
  have h2a : 2 * a ^ 2 ≠ 0 := by positivity
  simp only [zero_mul, zero_add] at hb1_0 hb2_0 hb1_1 hb2_1
  have hV'0 : V' 0 = 0 := by
    dsimp [V']
    rw [(mul_eq_zero.mp hb1_0).resolve_left h2a,
      (mul_eq_zero.mp hb2_0).resolve_left h2a, sub_self]
  have hV'1 : V' 1 = 0 := by
    dsimp [V']
    rw [(mul_eq_zero.mp hb1_1).resolve_left h2a,
      (mul_eq_zero.mp hb2_1).resolve_left h2a, sub_self]
  rw [hV'0, hV'1, mul_zero, mul_zero, sub_self] at hibp
  intro x hx
  by_contra hne
  have hpos_V : 0 < V' x ^ 2 + (p / a ^ 2) * V x ^ 2 := by
    have hV_sq : 0 < V x ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hpa_pos : 0 < p / a ^ 2 := div_pos hp ha2
    nlinarith [sq_nonneg (V' x)]
  have hint_pos : 0 < ∫ y in (0 : ℝ)..1, V' y ^ 2 + (p / a ^ 2) * V y ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one hcont_en
      (fun y _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg (div_pos hp ha2).le (sq_nonneg _)))
      ⟨x, hx, hpos_V⟩
  linarith

private lemma continuous_coleHeatNormalized_time (a x : ℝ) :
    Continuous (fun t ↦ coleHeatNormalized a x (max t 0)) :=
  (coleHeatNormalized_continuous_strip a).comp (continuous_const.prodMk continuous_id)

private lemma continuous_coleHeatSeries_space_deriv (a u₀ x : ℝ) :
    Continuous (fun t ↦ -Real.pi * u₀ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * max t 0)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) := by
  refine continuous_const.mul (continuous_tsum (fun n ↦ by fun_prop)
    (summable_pow_mul_abs_coleCosCoeff a (k := 1) (by omega)) fun n t ↦ ?_)
  rw [pow_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_pos (Real.exp_pos _)]
  calc ((n + 1 : ℕ) : ℝ) * |coleCosCoeff a (n + 1)| *
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * max t 0)) *
        |Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)|
      ≤ ((n + 1 : ℕ) : ℝ) * |coleCosCoeff a (n + 1)| * 1 * 1 := by
        gcongr; exacts [exp_cole_le_one' (le_max_right t 0) n, Real.abs_sin_le_one _]
    _ = ((n + 1 : ℕ) : ℝ) * |coleCosCoeff a (n + 1)| := by ring

private lemma deriv_coleHeatSeries_space_eq {a u₀ y t : ℝ} (ht : 0 ≤ t) :
    deriv (fun z ↦ coleHeatSeries a u₀ z t) y =
      u₀ * deriv (fun z ↦ coleHeatNormalized a z t) y := by
  rw [coleHeatSeries_def]
  exact ((hasDerivAt_coleHeatNormalized_space ht).const_mul u₀).deriv.trans
    (by rw [deriv_coleHeatNormalized_space ht])

private lemma deriv2_coleHeatSeries_space_eq {a u₀ y t : ℝ} (ht : 0 ≤ t) :
    deriv (deriv (fun z ↦ coleHeatSeries a u₀ z t)) y =
      u₀ * deriv (deriv (fun z ↦ coleHeatNormalized a z t)) y := by
  have heq : deriv (fun z ↦ coleHeatSeries a u₀ z t) =
      fun z ↦ u₀ * deriv (fun w ↦ coleHeatNormalized a w t) z :=
    funext fun z ↦ deriv_coleHeatSeries_space_eq ht
  rw [heq]
  exact ((hasDerivAt_deriv_coleHeatNormalized_space ht).const_mul u₀).deriv.trans
    (by rw [(hasDerivAt_deriv_coleHeatNormalized_space ht).deriv])

private lemma aestronglyMeasurable_cole_d1 (a p u₀ y : ℝ) :
    AEStronglyMeasurable (fun t ↦ Real.exp (-p * t) * deriv (fun z ↦ coleHeatSeries a u₀ z t) y)
      (volume.restrict (Set.Ioi 0)) := by
  have hc : Continuous (fun t ↦ Real.exp (-p * t) * (-Real.pi * u₀ * ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) * coleCosCoeff a (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 *
        Real.pi ^ 2 * a ^ 2 * max t 0)) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y))) :=
    (by fun_prop : Continuous fun t ↦ Real.exp (-p * t)).mul
      (continuous_coleHeatSeries_space_deriv a u₀ y)
  refine (hc.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [deriv_coleHeatSeries_space_eq (Set.mem_Ioi.mp ht).le,
    deriv_coleHeatNormalized_space (Set.mem_Ioi.mp ht).le, max_eq_left (Set.mem_Ioi.mp ht).le]
  ring

private lemma aestronglyMeasurable_cole_d2 (a p u₀ x : ℝ) :
    AEStronglyMeasurable (fun t ↦ Real.exp (-p * t) *
      deriv (deriv (fun z ↦ coleHeatSeries a u₀ z t)) x) (volume.restrict (Set.Ioi 0)) := by
  have hc2 : Continuous (fun t ↦ -(Real.pi ^ 2) * u₀ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
      coleCosCoeff a (n + 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 *
        max t 0)) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) := by
    refine continuous_const.mul (continuous_tsum (fun n ↦ by fun_prop)
      (summable_pow_mul_abs_coleCosCoeff a (k := 2) le_rfl) fun n t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.exp_pos _)]
    calc ((n + 1 : ℕ) : ℝ) ^ 2 * |coleCosCoeff a (n + 1)| *
          Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * max t 0)) *
          |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)|
        ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * |coleCosCoeff a (n + 1)| * 1 * 1 := by
          gcongr; exacts [exp_cole_le_one' (le_max_right t 0) n, Real.abs_cos_le_one _]
      _ = ((n + 1 : ℕ) : ℝ) ^ 2 * |coleCosCoeff a (n + 1)| := by ring
  refine (((by fun_prop : Continuous fun t ↦ Real.exp (-p * t)).mul
      hc2).aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Pi.mul_apply, deriv2_coleHeatSeries_space_eq (Set.mem_Ioi.mp ht).le,
    (hasDerivAt_deriv_coleHeatNormalized_space (Set.mem_Ioi.mp ht).le).deriv,
    max_eq_left (Set.mem_Ioi.mp ht).le]
  ring

private lemma integrableOn_exp_coleHeatNormalized {a p : ℝ} (hp : 0 < p) (x : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * coleHeatNormalized a x t) (Set.Ioi 0) := by
  have hint := (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hp) 0).const_mul
    (|coleCosZero a| + ∑' n : ℕ, |coleCosCoeff a (n + 1)|)
  have hm : AEStronglyMeasurable (fun t ↦ Real.exp (-p * t) * coleHeatNormalized a x t)
      (volume.restrict (Set.Ioi 0)) :=
    (((by fun_prop : Continuous fun t ↦ Real.exp (-p * t)).mul
      (continuous_coleHeatNormalized_time a x)).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Pi.mul_apply, max_eq_left (Set.mem_Ioi.mp ht).le])
  refine hint.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_coleHeatNormalized_le a x (Set.mem_Ioi.mp ht).le)
    (Real.exp_pos _).le

private lemma integrableOn_exp_deriv_coleHeatSeries {a p u₀ : ℝ} (hp : 0 < p) (x : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * deriv (fun z ↦ coleHeatSeries a u₀ z t) x)
      (Set.Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hp) 0).const_mul (|u₀| *
    (Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * |coleCosCoeff a (n + 1)|))).mono'
      (aestronglyMeasurable_cole_d1 a p u₀ x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    deriv_coleHeatSeries_space_eq (Set.mem_Ioi.mp ht).le, abs_mul, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_deriv_coleHeatNormalized_le a x (Set.mem_Ioi.mp ht).le) (abs_nonneg _)) (Real.exp_pos _).le

private lemma integrableOn_exp_deriv2_coleHeatSeries {a p u₀ : ℝ} (hp : 0 < p) (x : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) *
      deriv (deriv (fun z ↦ coleHeatSeries a u₀ z t)) x) (Set.Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hp) 0).const_mul (|u₀| *
    (Real.pi ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * |coleCosCoeff a (n + 1)|))).mono'
      (aestronglyMeasurable_cole_d2 a p u₀ x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    deriv2_coleHeatSeries_space_eq (Set.mem_Ioi.mp ht).le, abs_mul, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_second_deriv_coleHeatNormalized_le a x (Set.mem_Ioi.mp ht).le) (abs_nonneg _))
    (Real.exp_pos _).le

private lemma hasDerivAt_realLaplaceTransform_coleHeatSeries {a p u₀ : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (fun y ↦ realLaplaceTransform (coleHeatSeries a u₀ y) p)
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-p * t) * deriv (fun y ↦ coleHeatSeries a u₀ y t) x) x ∧
    HasDerivAt (fun y ↦ ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-p * t) * deriv (fun z ↦ coleHeatSeries a u₀ z t) y)
      (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-p * t) * deriv (deriv (fun z ↦ coleHeatSeries a u₀ z t)) x) x := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  set C₁ : ℝ := |u₀| * (Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * |coleCosCoeff a (n + 1)|)
  set C₂ : ℝ := |u₀| * (Real.pi ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * |coleCosCoeff a (n + 1)|)
  have hint_exp : Integrable (fun t ↦ Real.exp (-p * t)) μ :=
    integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hp) 0
  have hm_F : ∀ y, AEStronglyMeasurable (fun t ↦ Real.exp (-p * t) * coleHeatSeries a u₀ y t) μ :=
    fun y ↦ (((by fun_prop : Continuous fun t ↦ Real.exp (-p * t)).mul
      (continuous_const.mul
        (continuous_coleHeatNormalized_time a y))).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change Real.exp (-p * t) * (u₀ * coleHeatNormalized a y (max t 0)) =
        Real.exp (-p * t) * coleHeatSeries a u₀ y t
      rw [coleHeatSeries_apply, max_eq_left (Set.mem_Ioi.mp ht).le])
  have hint_F : Integrable (fun t ↦ Real.exp (-p * t) * coleHeatSeries a u₀ x t) μ :=
    IntegrableOn.congr_fun ((integrableOn_exp_coleHeatNormalized hp x).const_mul u₀)
      (fun t _ ↦ by rw [coleHeatSeries_apply]; ring) measurableSet_Ioi
  have hd1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t ↦ Real.exp (-p * t) * coleHeatSeries a u₀ y t)
    (F' := fun y t ↦ Real.exp (-p * t) * deriv (fun z ↦ coleHeatSeries a u₀ z t) y)
    (s := Set.univ) (μ := μ) Filter.univ_mem (Eventually.of_forall hm_F) hint_F
    (aestronglyMeasurable_cole_d1 a p u₀ x) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        deriv_coleHeatSeries_space_eq (Set.mem_Ioi.mp ht).le, abs_mul, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_deriv_coleHeatNormalized_le a y (Set.mem_Ioi.mp ht).le) (abs_nonneg _))
        (Real.exp_pos _).le)
    (hint_exp.const_mul C₁) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
      have hdy : HasDerivAt (fun z ↦ coleHeatSeries a u₀ z t)
          (deriv (fun z ↦ coleHeatSeries a u₀ z t) y) y := by
        rw [deriv_coleHeatSeries_space_eq (Set.mem_Ioi.mp ht).le, coleHeatSeries_def]
        exact ((hasDerivAt_coleHeatNormalized_space
          (Set.mem_Ioi.mp ht).le).const_mul u₀).congr_deriv
          (by rw [deriv_coleHeatNormalized_space (Set.mem_Ioi.mp ht).le])
      exact hdy.const_mul (Real.exp (-p * t)))
  have hd2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t ↦ Real.exp (-p * t) * deriv (fun z ↦ coleHeatSeries a u₀ z t) y)
    (F' := fun y t ↦ Real.exp (-p * t) * deriv (deriv (fun z ↦ coleHeatSeries a u₀ z t)) y)
    (s := Set.univ) (μ := μ) Filter.univ_mem
    (Eventually.of_forall (aestronglyMeasurable_cole_d1 a p u₀))
    (integrableOn_exp_deriv_coleHeatSeries hp x) (aestronglyMeasurable_cole_d2 a p u₀ x) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        deriv2_coleHeatSeries_space_eq (Set.mem_Ioi.mp ht).le, abs_mul, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_second_deriv_coleHeatNormalized_le a y (Set.mem_Ioi.mp ht).le) (abs_nonneg _))
        (Real.exp_pos _).le)
    (hint_exp.const_mul C₂) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
      have hdyy : HasDerivAt (fun z ↦ deriv (fun w ↦ coleHeatSeries a u₀ w t) z)
          (deriv (deriv (fun w ↦ coleHeatSeries a u₀ w t)) y) y := by
        have heq : (fun z ↦ deriv (fun w ↦ coleHeatSeries a u₀ w t) z) =
            fun z ↦ u₀ * deriv (fun w ↦ coleHeatNormalized a w t) z :=
          funext fun z ↦ deriv_coleHeatSeries_space_eq (Set.mem_Ioi.mp ht).le
        rw [deriv2_coleHeatSeries_space_eq (Set.mem_Ioi.mp ht).le, heq]
        exact ((hasDerivAt_deriv_coleHeatNormalized_space (Set.mem_Ioi.mp ht).le).const_mul
          u₀).congr_deriv
          (by rw [(hasDerivAt_deriv_coleHeatNormalized_space (Set.mem_Ioi.mp ht).le).deriv])
      exact hdyy.const_mul (Real.exp (-p * t)))
  refine ⟨?_, hd2.2⟩
  simpa [realLaplaceTransform_def, coleHeatSeries_apply, mul_left_comm, mul_assoc] using hd1.2

private lemma realLaplaceTransform_coleHeatSeries_bvp {a p : ℝ} (ha : a ≠ 0) (hp : 0 < p) (u₀ : ℝ) :
    IsHeatLaplaceTwoPointBVP a p 0 1 0 0 (coleInitPotential a u₀)
      (fun x ↦ realLaplaceTransform (coleHeatSeries a u₀ x) p) := by
  have hheat := isHomRobinHeatIBVP_coleHeatSeries ha u₀
  rw [isHomRobinHeatIBVP_iff, isReactionDiffusionIBVP_iff] at hheat
  set U : ℝ → ℝ := fun x ↦ realLaplaceTransform (coleHeatSeries a u₀ x) p
  set Ux : ℝ → ℝ := fun x ↦
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-p * t) * deriv (fun z ↦ coleHeatSeries a u₀ z t) x
  have hderiv1 : ∀ x, HasDerivAt U (Ux x) x := fun x ↦
    (hasDerivAt_realLaplaceTransform_coleHeatSeries hp x).1
  have hderiv2 : ∀ x, HasDerivAt (deriv U)
      (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-p * t) * deriv (deriv (fun z ↦ coleHeatSeries a u₀ z t)) x) x := fun x ↦
    (hasDerivAt_realLaplaceTransform_coleHeatSeries hp x).2.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hderiv1 y).deriv)
  have hbc : ∀ {b : ℝ}, (∀ t ∈ Set.Ioi (0 : ℝ), deriv (fun z ↦ coleHeatSeries a u₀ z t) b = 0) →
      0 * U b + 2 * a ^ 2 * deriv U b = 0 := fun {b} hb ↦ by
    rw [zero_mul, zero_add, (hderiv1 b).deriv]
    have hzero : Set.EqOn (fun t ↦ Real.exp (-p * t) * deriv (fun z ↦ coleHeatSeries a u₀ z t) b)
        (fun _ ↦ 0) (Set.Ioi 0) := fun t ht ↦ by simp only; rw [hb t ht, mul_zero]
    have hz : Ux b = 0 := by
      change (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-p * t) * deriv (fun z ↦ coleHeatSeries a u₀ z t) b) = 0
      rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
    rw [hz, mul_zero]
  refine isHeatLaplaceTwoPointBVP_iff.mpr (isLaplaceTwoPointBVP_iff.mpr
    ⟨ha, zero_lt_one, by positivity, by positivity,
      fun x _ ↦ (hderiv1 x).continuousAt.continuousWithinAt,
      fun x _ ↦ (hderiv2 x).continuousAt.continuousWithinAt,
      fun x _ ↦ (hderiv1 x).differentiableAt, ?_,
      hbc fun t ht ↦ by
        have h0 := (hheat.2.2.2.2.2.1 t (Or.inr ht)).2.2.2.1
        simp only [zero_mul, zero_add] at h0
        exact (mul_eq_zero.mp h0).resolve_left (by positivity),
      hbc fun t ht ↦ by
        have h1 := (hheat.2.2.2.2.2.1 t (Or.inr ht)).2.2.2.2
        simp only [zero_mul, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by positivity)⟩)
  intro x hx
  refine ⟨(hderiv2 x).differentiableAt, ?_⟩
  rw [(hderiv2 x).deriv, zero_add]
  have hpde_eq : Set.EqOn
      (fun t ↦ a ^ 2 * (Real.exp (-p * t) * deriv (deriv (fun y ↦ coleHeatSeries a u₀ y t)) x))
      (fun t ↦ Real.exp (-p * t) * deriv (fun s ↦ coleHeatSeries a u₀ x s) t) (Set.Ioi 0) :=
    fun t ht ↦ by
      have hpde := (hheat.2.2.2.2.1 x hx t ht).2.2.2
      simp only [zero_mul, add_zero, sub_eq_zero] at hpde
      change a ^ 2 * (Real.exp (-p * t) * deriv (deriv (fun y ↦ coleHeatSeries a u₀ y t)) x) =
        Real.exp (-p * t) * deriv (fun s ↦ coleHeatSeries a u₀ x s) t
      rw [hpde]; ring
  have hdt_int : IntegrableOn
      (fun t ↦ Real.exp (-p * t) * deriv (fun s ↦ coleHeatSeries a u₀ x s) t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_deriv2_coleHeatSeries hp x).const_mul (a ^ 2))
      hpde_eq measurableSet_Ioi
  have hu'v : IntegrableOn (fun t ↦ (-p * Real.exp (-p * t)) * coleHeatSeries a u₀ x t)
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_coleHeatNormalized hp x).const_mul (-p * u₀))
      (fun t _ ↦ by rw [coleHeatSeries_apply]; ring) measurableSet_Ioi
  have hlim0 : Tendsto (fun t ↦ Real.exp (-p * t) * coleHeatSeries a u₀ x t)
      (𝓝[>] (0 : ℝ)) (𝓝 (coleInitPotential a u₀ x)) := by
    have hc : Continuous (fun t ↦ Real.exp (-p * t) * (u₀ * coleHeatNormalized a x (max t 0))) :=
      (by fun_prop : Continuous fun t ↦ Real.exp (-p * t)).mul
        (continuous_const.mul (continuous_coleHeatNormalized_time a x))
    have h0_eq : Real.exp (-p * 0) * (u₀ * coleHeatNormalized a x (max (0 : ℝ) 0)) =
        coleInitPotential a u₀ x := by
      rw [mul_zero, Real.exp_zero, one_mul, max_eq_right le_rfl, coleHeatNormalized_at_zero,
        coleInitPotential_apply]
    rw [← h0_eq]
    refine (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [coleHeatSeries_apply, max_eq_left (Set.mem_Ioi.mp ht).le]
  have hlim_inf : Tendsto (fun t ↦ Real.exp (-p * t) * coleHeatSeries a u₀ x t) atTop (𝓝 0) := by
    set M : ℝ := |u₀| * (|coleCosZero a| + ∑' n : ℕ, |coleCosCoeff a (n + 1)|)
    have hbd : Tendsto (fun t ↦ M * Real.exp (-p * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))).const_mul M
    have hle_bd : ∀ t ≥ (0 : ℝ), |Real.exp (-p * t) * coleHeatSeries a u₀ x t| ≤
        M * Real.exp (-p * t) := fun t ht ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), coleHeatSeries_apply, abs_mul,
        mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_coleHeatNormalized_le a x ht) (abs_nonneg _))
        (Real.exp_pos _).le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbd.neg) hbd ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa [neg_mul] using (abs_le.mp (hle_bd t ht)).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (abs_le.mp (hle_bd t ht)).2
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun t ↦ Real.exp (-p * t)) (u' := fun t ↦ -p * Real.exp (-p * t))
    (v := fun t ↦ coleHeatSeries a u₀ x t)
    (v' := fun t ↦ deriv (fun s ↦ coleHeatSeries a u₀ x s) t)
    (fun t _ ↦ ((hasDerivAt_lin_mul''' (-p) t).exp).congr_deriv (by ring))
    (fun t ht ↦ (hheat.2.2.2.2.1 x hx t ht).2.2.1.hasDerivAt)
    hdt_int hu'v hlim0 hlim_inf
  have hpde_int : (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-p * t) * deriv (fun s ↦ coleHeatSeries a u₀ x s) t) =
      a ^ 2 * ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-p * t) * deriv (deriv (fun y ↦ coleHeatSeries a u₀ y t)) x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hpde_eq ht).symm
  have hu'v_eq : (∫ t in Set.Ioi (0 : ℝ), (-p * Real.exp (-p * t)) * coleHeatSeries a u₀ x t) =
      -p * U x := by
    rw [show (fun t ↦ (-p * Real.exp (-p * t)) * coleHeatSeries a u₀ x t) =
      fun t ↦ -p * (Real.exp (-p * t) * coleHeatSeries a u₀ x t) from funext fun _ ↦ by ring,
      integral_const_mul]
    rfl
  rw [hpde_int, hu'v_eq] at hibp
  linarith

/-- For `a ≠ 0`, `0 < p`, and `x ∈ [0, 1]`, the real Laplace transform of `coleHeatSeries a u₀ x`
equals `coleLaplaceSol a p u₀ x` (`(eq34)`). -/
theorem realLaplaceTransform_coleHeatSeries {a p : ℝ} (ha : a ≠ 0) (hp : 0 < p) (u₀ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    realLaplaceTransform (coleHeatSeries a u₀ x) p = coleLaplaceSol a p u₀ x :=
  eqOn_of_isHeatLaplaceTwoPointBVP hp (realLaplaceTransform_coleHeatSeries_bvp ha hp u₀)
    (isHeatLaplaceTwoPointBVP_coleLaplaceSol ha hp u₀) hx

/-- For `a ≠ 0`, `0 < p`, and `x ∈ [0, 1]`, the real Laplace transform of
`t ↦ ∂_x coleHeatSeries a u₀ x t` equals `coleLaplaceSolDeriv a p u₀ x` (`(eq35)`). -/
theorem realLaplaceTransform_deriv_coleHeatSeries {a p : ℝ} (ha : a ≠ 0) (hp : 0 < p) (u₀ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    realLaplaceTransform (fun t ↦ deriv (fun y ↦ coleHeatSeries a u₀ y t) x) p =
      coleLaplaceSolDeriv a p u₀ x := by
  have heq : Set.EqOn (coleLaplaceSol a p u₀)
      (fun y ↦ realLaplaceTransform (coleHeatSeries a u₀ y) p) (Set.Icc 0 1) := fun y hy ↦
    (realLaplaceTransform_coleHeatSeries ha hp u₀ hy).symm
  have h1 : HasDerivWithinAt (fun y ↦ realLaplaceTransform (coleHeatSeries a u₀ y) p)
      (realLaplaceTransform (fun t ↦ deriv (fun y ↦ coleHeatSeries a u₀ y t) x) p)
      (Set.Icc 0 1) x := by
    simpa [realLaplaceTransform_def] using
      (hasDerivAt_realLaplaceTransform_coleHeatSeries hp x (u₀ := u₀) (a := a)).1.hasDerivWithinAt
  have h2 : HasDerivWithinAt (coleLaplaceSol a p u₀) (coleLaplaceSolDeriv a p u₀ x)
      (Set.Icc 0 1) x :=
    (hasDerivAt_coleLaplaceSol ha hp u₀ hx).hasDerivWithinAt
  exact ((uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv (Set.Icc 0 1) h2
    (h1.congr heq (heq hx))).symm

/-- Time-domain recovery `(eq27)` (`L516`) for Example 2 via Lerch's uniqueness theorem:
for any functions `u, ux` continuous in `t > 0` with `s₀`-exponential Laplace integrability whose
`realLaplaceTransform` matches `coleLaplaceSol` (`(eq34)`) and `coleLaplaceSolDeriv` (`(eq35)`) for
all `p ≥ p₀` (`p₀ > 0`), the Hopf–Cole Laplace ratio `-2 a^2 * ux(x, t) / u(x, t)` equals Cole's
infinite-series Burgers solution `(eq33)` for all `t > 0`. -/
theorem hopfColeLaplaceRatio_eq_coleBurgersSol_of_realLaplaceTransform_eq
    {a u₀ x s₀ p₀ : ℝ} (ha : a ≠ 0) (hu₀ : u₀ ≠ 0) (hp₀ : 0 < p₀)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {u ux : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun t ↦ u x t) (Set.Ioi 0))
    (hux_cont : ContinuousOn (fun t ↦ ux x t) (Set.Ioi 0))
    (hu_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * u x t) (Set.Ioi 0))
    (hux_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ux x t) (Set.Ioi 0))
    (hu_lap : ∀ p ≥ p₀, realLaplaceTransform (u x) p = coleLaplaceSol a p u₀ x)
    (hux_lap : ∀ p ≥ p₀, realLaplaceTransform (ux x) p = coleLaplaceSolDeriv a p u₀ x)
    {t : ℝ} (ht : 0 < t) :
    hopfColeLaplaceRatio a u ux x t = coleBurgersSol a x t := by
  set q₀ := max p₀ (max s₀ 1)
  have hq₀_p : p₀ ≤ q₀ := le_max_left _ _
  have hq₀_s : s₀ ≤ q₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le hp₀ hq₀_p
  have hw_cont : ContinuousOn (fun s ↦ coleHeatSeries a u₀ x s) (Set.Ioi 0) :=
    ContinuousOn.congr (f := fun s ↦ u₀ * coleHeatNormalized a x (max s 0))
      (continuous_const.mul (continuous_coleHeatNormalized_time a x)).continuousOn fun s hs ↦ by
      dsimp only; rw [coleHeatSeries_apply, max_eq_left (Set.mem_Ioi.mp hs).le]
  have hwx_cont : ContinuousOn (fun s ↦ deriv (fun y ↦ coleHeatSeries a u₀ y s) x) (Set.Ioi 0) :=
    ContinuousOn.congr (continuous_coleHeatSeries_space_deriv a u₀ x).continuousOn fun s hs ↦ by
      rw [deriv_coleHeatSeries_space_eq (Set.mem_Ioi.mp hs).le,
        deriv_coleHeatNormalized_space (Set.mem_Ioi.mp hs).le,
        max_eq_left (Set.mem_Ioi.mp hs).le]; ring
  have hw_int : IntegrableOn (fun s ↦ Real.exp (-(q₀ * s)) * coleHeatSeries a u₀ x s)
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_coleHeatNormalized hq₀_pos x).const_mul u₀)
      (fun s _ ↦ by rw [coleHeatSeries_apply, neg_mul]; ring) measurableSet_Ioi
  have hwx_int : IntegrableOn (fun s ↦ Real.exp (-(q₀ * s)) *
      deriv (fun y ↦ coleHeatSeries a u₀ y s) x) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_exp_deriv_coleHeatSeries hq₀_pos x)
      (fun s _ ↦ by rw [neg_mul]) measurableSet_Ioi
  have hu_eq : u x t = coleHeatSeries a u₀ x t :=
    eq_of_laplace_eq_of_continuousOn hu_cont hw_cont
      (integrableOn_exp_neg_mul_of_le hu_int hq₀_s) hw_int (fun p hp ↦ by
        have h1 := hu_lap p (hq₀_p.trans hp)
        have h2 := realLaplaceTransform_coleHeatSeries ha (lt_of_lt_of_le hq₀_pos hp) u₀ hx
        rw [realLaplaceTransform_def] at h1 h2
        simpa only [← neg_mul] using h1.trans h2.symm) ht
  have hux_eq : ux x t = deriv (fun y ↦ coleHeatSeries a u₀ y t) x :=
    eq_of_laplace_eq_of_continuousOn hux_cont hwx_cont
      (integrableOn_exp_neg_mul_of_le hux_int hq₀_s) hwx_int (fun p hp ↦ by
        have h1 := hux_lap p (hq₀_p.trans hp)
        have h2 := realLaplaceTransform_deriv_coleHeatSeries ha (lt_of_lt_of_le hq₀_pos hp) u₀ hx
        rw [realLaplaceTransform_def] at h1 h2
        simpa only [← neg_mul] using h1.trans h2.symm) ht
  rw [hopfColeLaplaceRatio_apply, hu_eq, hux_eq]
  have hch := coleBurgersSol_eq_coleHopfTransform (a := a) hu₀ ht.le (x := x)
  rw [TauCeti.PDE.coleHopfTransform_apply] at hch
  rw [← hch]

/-- Non-vacuous end-to-end instantiation of Cole's solution `(eq33)` through the operational
Laplace pipeline: for any `a ≠ 0`, `u₀ ≠ 0`, `x ∈ [0, 1]`, and `t > 0`, `coleHeatSeries a u₀` and
its spatial derivative jointly satisfy all hypotheses of
`hopfColeLaplaceRatio_eq_coleBurgersSol_of_realLaplaceTransform_eq`. -/
theorem hopfColeLaplaceRatio_coleHeatSeries_eq_coleBurgersSol
    {a u₀ x t : ℝ} (ha : a ≠ 0) (hu₀ : u₀ ≠ 0) (hx : x ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < t) :
    hopfColeLaplaceRatio a (coleHeatSeries a u₀)
      (fun y s ↦ deriv (fun z ↦ coleHeatSeries a u₀ z s) y) x t = coleBurgersSol a x t := by
  have hu_cont : ContinuousOn (fun s ↦ coleHeatSeries a u₀ x s) (Set.Ioi 0) :=
    ContinuousOn.congr (f := fun s ↦ u₀ * coleHeatNormalized a x (max s 0))
      (continuous_const.mul (continuous_coleHeatNormalized_time a x)).continuousOn fun s hs ↦ by
      dsimp only; rw [coleHeatSeries_apply, max_eq_left (Set.mem_Ioi.mp hs).le]
  have hux_cont : ContinuousOn (fun s ↦ deriv (fun z ↦ coleHeatSeries a u₀ z s) x) (Set.Ioi 0) :=
    ContinuousOn.congr (continuous_coleHeatSeries_space_deriv a u₀ x).continuousOn fun s hs ↦ by
      rw [deriv_coleHeatSeries_space_eq (Set.mem_Ioi.mp hs).le,
        deriv_coleHeatNormalized_space (Set.mem_Ioi.mp hs).le,
        max_eq_left (Set.mem_Ioi.mp hs).le]; ring
  have hu_int : IntegrableOn (fun s ↦ Real.exp (-(1 * s)) * coleHeatSeries a u₀ x s)
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_coleHeatNormalized one_pos x).const_mul u₀)
      (fun s _ ↦ by rw [coleHeatSeries_apply, neg_mul]; ring) measurableSet_Ioi
  have hux_int : IntegrableOn (fun s ↦ Real.exp (-(1 * s)) *
      deriv (fun z ↦ coleHeatSeries a u₀ z s) x) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_exp_deriv_coleHeatSeries one_pos x)
      (fun s _ ↦ by rw [neg_mul]) measurableSet_Ioi
  exact hopfColeLaplaceRatio_eq_coleBurgersSol_of_realLaplaceTransform_eq ha hu₀ one_pos hx
    hu_cont hux_cont hu_int hux_int
    (fun p hp ↦ realLaplaceTransform_coleHeatSeries ha (lt_of_lt_of_le one_pos hp) u₀ hx)
    (fun p hp ↦ realLaplaceTransform_deriv_coleHeatSeries ha (lt_of_lt_of_le one_pos hp) u₀ hx) ht

end Papers.arxiv_2409_19240
