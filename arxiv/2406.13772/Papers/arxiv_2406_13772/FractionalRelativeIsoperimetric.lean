module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Hoang, Kabe Moen, Carlos Pérez, "A new
   look at subrepresentation formulas", arXiv:2406.13772 (v1), https://arxiv.org/abs/2406.13772.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13772.FractionalPoincare

import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Relative Isoperimetric Inequality for Open Convex Doubling Domains

This module formalizes the geometric ball-intersection lower bounds and the fractional relative
isoperimetric inequality (`fractional_relative_isoperimetric`) on bounded open convex domains
satisfying a uniform lower volume doubling condition (`arXiv:2406.13772v1`, Section 2,
Myyryläinen–Pérez–Weigt relative fractional isoperimetric step).

## Main declarations

* `Papers.arxiv_2406_13772.ball_geometric_bounds`
* `Papers.arxiv_2406_13772.openCube_geometric_bounds`
* `Papers.arxiv_2406_13772.fractional_relative_isoperimetric`

## Source correspondence

Corresponds to `main.tex`, Section 2 (relative fractional
isoperimetric inequality underlying `\eqref{PS-BBM-Lorentz}`, lines 560–570).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2406_13772

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Domain Ball-Intersection Lower Bounds and Continuity of Ball Ratios -/

section DomainGeometry

private lemma ball_z_subset_inter_ball {n : ℕ} (x₀ : Euc n) {R : ℝ} (hR : 0 < R)
    {x : Euc n} (hx : x ∈ Metric.ball x₀ R) {r : ℝ} (hr2 : r ≤ 2 * R) :
    Metric.ball (x + (r / (2 * R)) • (x₀ - x)) (r / 2) ⊆ Metric.ball x r ∩ Metric.ball x₀ R := by
  intro y hy
  set z := x + (r / (2 * R)) • (x₀ - x)
  have hyz : ‖y - z‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hy
  have hr0 : 0 < r := by linarith [norm_nonneg (y - z)]
  have hx0 : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  have h1 : 0 ≤ 1 - r / (2 * R) := sub_nonneg.2 ((div_le_one (by positivity)).2 hr2)
  refine ⟨mem_ball.2 ?_, mem_ball.2 ?_⟩
  · rw [dist_eq_norm]
    calc ‖y - x‖ = ‖(y - z) + (r / (2 * R)) • (x₀ - x)‖ := by dsimp [z]; congr 1; module
      _ ≤ ‖y - z‖ + ‖(r / (2 * R)) • (x₀ - x)‖ := norm_add_le _ _
      _ = ‖y - z‖ + (r / (2 * R)) * ‖x₀ - x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ < r / 2 + (r / (2 * R)) * R := by
          have := mul_lt_mul_of_pos_left (by simpa [norm_sub_rev] using hx0)
            (by positivity : 0 < r / (2 * R))
          linarith
      _ = r := by field_simp [hR.ne']; ring
  · rw [dist_eq_norm]
    calc ‖y - x₀‖ = ‖(y - z) + (1 - r / (2 * R)) • (x - x₀)‖ := by
          dsimp [z]; congr 1; module
      _ ≤ ‖y - z‖ + ‖(1 - r / (2 * R)) • (x - x₀)‖ := norm_add_le _ _
      _ = ‖y - z‖ + (1 - r / (2 * R)) * ‖x - x₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg h1]
      _ < r / 2 + (1 - r / (2 * R)) * R := by
          have := mul_le_mul_of_nonneg_left hx0.le h1; linarith
      _ = R := by field_simp [hR.ne']; ring

private lemma openCube_z_subset_inter {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    {x : Euc n} (hx : x ∈ (MeasureTheory.openCube c R : Set (Euc n)))
    {r : ℝ} (hrD : r ≤ 2 * Real.sqrt n * R) :
    let D := 2 * Real.sqrt n * R
    let c₀ : Euc n := WithLp.toLp 2 c
    Metric.ball (x + (r / D) • (c₀ - x)) (r / (2 * Real.sqrt n)) ⊆
      Metric.ball x r ∩ (MeasureTheory.openCube c R : Set (Euc n)) := by
  intro D c₀ y hy
  set z := x + (r / D) • (c₀ - x)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hyz : ‖y - z‖ < r / (2 * Real.sqrt n) := by simpa [mem_ball, dist_eq_norm] using hy
  have hr0 : 0 < r := by
    by_contra h
    rw [not_lt] at h
    exact ((norm_nonneg (y - z)).trans_lt hyz).not_ge
      (div_nonpos_of_nonpos_of_nonneg h (by positivity))
  have h1 : 0 ≤ 1 - r / D := sub_nonneg.2 ((div_le_one hD_pos).2 hrD)
  refine ⟨mem_ball.2 ?_, ?_⟩
  · have hx_norm : ‖c₀ - x‖ < Real.sqrt n * R := by
      have : NeZero n := ⟨by omega⟩
      simpa [c₀, mem_ball, dist_eq_norm, norm_sub_rev] using
        MeasureTheory.openCube_subset_ball c R hx
    have hsn_ge : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hr_div : r / (2 * Real.sqrt n) ≤ r / 2 := by
      have : 2 ≤ 2 * Real.sqrt n := by linarith
      exact div_le_div_of_nonneg_left hr0.le two_pos this
    have hr_eq : (r / D) * (Real.sqrt n * R) = r / 2 := by
      dsimp [D]
      have hsn_ne : Real.sqrt n ≠ 0 := hsn_pos.ne'
      field_simp [hsn_ne, hR.ne']
    rw [dist_eq_norm]
    calc ‖y - x‖ = ‖(y - z) + (r / D) • (c₀ - x)‖ := by dsimp [z]; congr 1; module
      _ ≤ ‖y - z‖ + ‖(r / D) • (c₀ - x)‖ := norm_add_le _ _
      _ = ‖y - z‖ + (r / D) * ‖c₀ - x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hD_pos.le)]
      _ < r / (2 * Real.sqrt n) + (r / D) * (Real.sqrt n * R) := by
          have := mul_lt_mul_of_pos_left hx_norm (div_pos hr0 hD_pos)
          linarith
      _ = r / (2 * Real.sqrt n) + r / 2 := by rw [hr_eq]
      _ ≤ r / 2 + r / 2 := add_le_add hr_div le_rfl
      _ = r := add_halves r
  · rw [MeasureTheory.mem_openCube_iff_forall hR] at hx ⊢
    intro i
    have hcomp_bound : |y i - z i| < r / (2 * Real.sqrt n) :=
      (PiLp.norm_apply_le (y - z) i).trans_lt hyz
    have hcomp_R : |y i - z i| < (r / D) * R := by
      refine hcomp_bound.trans_le (le_of_eq ?_)
      dsimp [D]
      have hsn_ne : Real.sqrt n ≠ 0 := hsn_pos.ne'
      field_simp [hsn_ne, hR.ne']
    have hxi : |x i - c i| < R := hx i
    have hdiff : y i - c i = (y i - z i) + (1 - r / D) * (x i - c i) := by
      change y i - c i = (y i - (x i + (r / D) * (c i - x i))) + (1 - r / D) * (x i - c i)
      ring
    rw [hdiff]
    calc |(y i - z i) + (1 - r / D) * (x i - c i)|
        ≤ |y i - z i| + |(1 - r / D) * (x i - c i)| := abs_add_le _ _
      _ = |y i - z i| + (1 - r / D) * |x i - c i| := by
          rw [abs_mul, abs_of_nonneg h1]
      _ < (r / D) * R + (1 - r / D) * R := by
          have := mul_le_mul_of_nonneg_left hxi.le h1
          linarith
      _ = R := by ring

private lemma continuousOn_volume_real_inter_ball {n : ℕ} (hn : 1 ≤ n) {A : Set (Euc n)}
    (hAm : MeasurableSet A) (x : Euc n) :
    ContinuousOn (fun r : ℝ ↦ volume.real (A ∩ Metric.ball x r)) (Ioi 0) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Euc n) := (Module.finrank_pos_iff (R := ℝ) (M := Euc n)).1
    (by rw [finrank_euclideanSpace_fin]; omega)
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun ⟨r, hr⟩ ↦ ?_)
  have hr_pos : 0 < r := hr
  have htop : volume (A ∩ Metric.ball x r) < ∞ :=
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hlim_enn : Tendsto (fun s : Ioi (0 : ℝ) ↦ volume (A ∩ Metric.ball x s.1))
      (𝓝 ⟨r, hr⟩) (𝓝 (volume (A ∩ Metric.ball x r))) := by
    refine tendsto_iff_seq_tendsto.2 fun s hs ↦ ?_
    have hlim_s : Tendsto (fun k ↦ (s k).1) atTop (𝓝 r) :=
      (continuous_subtype_val.continuousAt.tendsto).comp hs
    have h_ind : ∀ᵐ y ∂volume,
        Tendsto (fun k ↦ (A ∩ Metric.ball x (s k).1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y)
          atTop (𝓝 ((A ∩ Metric.ball x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) y)) := by
      have hsph : volume (Metric.sphere x r) = 0 := Measure.addHaar_sphere volume x r
      filter_upwards [compl_mem_ae_iff.2 hsph] with y hy
      change y ∉ Metric.sphere x r at hy
      rw [mem_sphere_iff_norm] at hy
      rcases lt_or_gt_of_ne hy with hy_lt | hy_gt
      · by_cases hyA : y ∈ A
        · have hy_lt' : dist y x < r := by simpa [dist_eq_norm] using hy_lt
          have hev : ∀ᶠ k in atTop, y ∈ A ∩ Metric.ball x (s k).1 := by
            filter_upwards [hlim_s.eventually (Ioi_mem_nhds hy_lt')] with k hk
            exact ⟨hyA, mem_ball.2 hk⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with k hk
          simp [hk, hyA, mem_ball.2 hy_lt']
        · simp [hyA]
      · by_cases hyA : y ∈ A
        · have hy_gt' : r < dist y x := by simpa [dist_eq_norm] using hy_gt
          have hev : ∀ᶠ k in atTop, y ∉ A ∩ Metric.ball x (s k).1 := by
            filter_upwards [hlim_s.eventually (Iio_mem_nhds hy_gt')] with k hk
            intro hmem; exact hk.not_ge (mem_ball.1 hmem.2).le
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with k hk
          have hnot : y ∉ A ∩ Metric.ball x r := fun hmem ↦ hy_gt'.not_gt (mem_ball.1 hmem.2)
          simp [hk, hnot]
        · simp [hyA]
    have h_meas : ∀ k, Measurable
        ((A ∩ Metric.ball x (s k).1).indicator (fun _ ↦ (1 : ℝ≥0∞))) := fun k ↦
      measurable_const.indicator (hAm.inter measurableSet_ball)
    have hev_le : ∀ᶠ k in atTop, (s k).1 < r + 1 :=
      hlim_s.eventually (Iio_mem_nhds (by linarith))
    have h_bound : ∃ bound : Euc n → ℝ≥0∞,
        (∀ᶠ k in atTop, ∀ᵐ y ∂volume,
          (A ∩ Metric.ball x (s k).1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ≤ bound y) ∧
        ∫⁻ y, bound y ∂volume ≠ ∞ := by
      refine ⟨(Metric.ball x (r + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)), ?_, ?_⟩
      · filter_upwards [hev_le] with k hk
        filter_upwards with y
        by_cases hy : y ∈ A ∩ Metric.ball x (s k).1
        · have hyb : y ∈ Metric.ball x (r + 1) := mem_ball.2 ((mem_ball.1 hy.2).trans hk)
          simp [hy, hyb]
        · simp [hy]
      · rw [lintegral_indicator measurableSet_ball, lintegral_const,
          Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
        exact measure_ball_lt_top.ne
    rcases h_bound with ⟨bound, hbound_le, hbound_fin⟩
    have h_lint := tendsto_lintegral_filter_of_dominated_convergence bound
      (Eventually.of_forall h_meas) hbound_le hbound_fin h_ind
    have h_eq : (fun k : ℕ ↦ ∫⁻ y, (A ∩ Metric.ball x (s k).1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) =
        fun k ↦ volume (A ∩ Metric.ball x (s k).1) :=
      funext fun k ↦ lintegral_indicator_one (hAm.inter measurableSet_ball)
    have h_eq2 : ∫⁻ y, (A ∩ Metric.ball x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) y =
        volume (A ∩ Metric.ball x r) := lintegral_indicator_one (hAm.inter measurableSet_ball)
    rw [h_eq, h_eq2] at h_lint
    exact h_lint
  exact (ENNReal.continuousAt_toReal htop.ne).tendsto.comp hlim_enn

private lemma continuousOn_ball_ratio {n : ℕ} (hn : 1 ≤ n) {E U : Set (Euc n)}
    (hEm : MeasurableSet E) (hUm : MeasurableSet U)
    (hEU : E ⊆ U) (x : Euc n) {r₀ D : ℝ} (hr₀ : 0 < r₀) {κ : ℝ} (hκ : 0 < κ)
    (hlb : ∀ r ∈ Icc r₀ D, ENNReal.ofReal (κ * r ^ n) ≤ volume (Metric.ball x r ∩ U)) :
    ContinuousOn
      (fun r : ℝ ↦ volume.real (E ∩ (Metric.ball x r ∩ U)) / volume.real (Metric.ball x r ∩ U))
      (Icc r₀ D) := by
  have hIcc : Icc r₀ D ⊆ Ioi 0 := fun _ hr ↦ hr₀.trans_le hr.1
  have hnum : ContinuousOn (fun r ↦ volume.real (E ∩ Metric.ball x r)) (Icc r₀ D) :=
    (continuousOn_volume_real_inter_ball hn hEm x).mono hIcc
  have hnum' : ContinuousOn (fun r ↦ volume.real (E ∩ (Metric.ball x r ∩ U))) (Icc r₀ D) := by
    refine hnum.congr fun r _ ↦ ?_
    have hset : E ∩ (Metric.ball x r ∩ U) = E ∩ Metric.ball x r := by
      ext y; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hEU h1⟩⟩
    rw [hset]
  have hden : ContinuousOn (fun r ↦ volume.real (U ∩ Metric.ball x r)) (Icc r₀ D) :=
    (continuousOn_volume_real_inter_ball hn hUm x).mono hIcc
  have hden' : ContinuousOn (fun r ↦ volume.real (Metric.ball x r ∩ U)) (Icc r₀ D) := by
    refine hden.congr fun r _ ↦ ?_
    rw [inter_comm]
  refine hnum'.div hden' fun r hr ↦ ?_
  have hr_pos : 0 < r := hr₀.trans_le hr.1
  have hfin : volume (Metric.ball x r ∩ U) ≠ ∞ :=
    (measure_mono inter_subset_left |>.trans_lt measure_ball_lt_top).ne
  have hlb' := ENNReal.toReal_mono hfin (hlb r hr)
  rw [ENNReal.toReal_ofReal (by positivity)] at hlb'
  exact ((by positivity : 0 < κ * r ^ n).trans_le hlb').ne'

/-- Uniform ball-intersection lower bounds for Euclidean balls `Metric.ball x₀ R`. -/
lemma ball_geometric_bounds {n : ℕ} (hn : 1 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) :
    let U := Metric.ball x₀ R
    let D := 2 * R
    let κ := (2 : ℝ)⁻¹ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    0 < D ∧ 0 < κ ∧ 0 < volume U ∧ volume U < ∞ ∧
    (∀ x ∈ U, U ⊆ Metric.ball x D) ∧
    (∀ x ∈ U, ∀ r ∈ Ioc 0 D, ENNReal.ofReal (κ * r ^ n) ≤ volume (Metric.ball x r ∩ U)) := by
  intro U D κ
  have : Nontrivial (Euc n) := (Module.finrank_pos_iff (R := ℝ) (M := Euc n)).1
    (by rw [finrank_euclideanSpace_fin]; omega)
  have hω_pos : 0 < volume.real (Metric.ball (0 : Euc n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨by positivity, by positivity, measure_ball_pos volume x₀ hR, measure_ball_lt_top,
    fun x hx y hy ↦ mem_ball.2 ?_, fun x hx r hr ↦ ?_⟩
  · calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
      _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
      _ < R + R := add_lt_add (mem_ball.1 hy) (mem_ball.1 hx)
      _ = D := by dsimp [D]; ring
  · refine le_trans ?_ (measure_mono (ball_z_subset_inter_ball x₀ hR hx hr.2))
    have hr_pos : 0 < r := hr.1
    rw [Measure.addHaar_ball volume _ (half_pos hr_pos).le, finrank_euclideanSpace_fin,
      show volume (Metric.ball (0 : Euc n) 1) =
        ENNReal.ofReal (volume.real (Metric.ball (0 : Euc n) 1)) from
        (ofReal_measureReal measure_ball_lt_top.ne).symm,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp [κ]; rw [div_eq_inv_mul, mul_pow, mul_comm _ (r ^ n)]; ring

/-- Uniform ball-intersection lower bounds for Euclidean open cubes `MeasureTheory.openCube c R`. -/
lemma openCube_geometric_bounds {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ) {R : ℝ}
    (hR : 0 < R) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := MeasureTheory.openCube c R
    let D := 2 * Real.sqrt n * R
    let κ := (2 * Real.sqrt n)⁻¹ ^ n *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    0 < D ∧ 0 < κ ∧ 0 < volume U ∧ volume U < ∞ ∧
    (∀ x ∈ U, U ⊆ Metric.ball x D) ∧
    (∀ x ∈ U, ∀ r ∈ Ioc 0 D, ENNReal.ofReal (κ * r ^ n) ≤ volume (Metric.ball x r ∩ U)) := by
  intro U D κ
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Euc n) := (Module.finrank_pos_iff (R := ℝ) (M := Euc n)).1
    (by rw [finrank_euclideanSpace_fin]; omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hω_pos : 0 < volume.real (Metric.ball (0 : Euc n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hU0 : 0 < volume U := by
    dsimp [U]; rw [MeasureTheory.volume_openCube c hR]; exact ENNReal.ofReal_pos.2 (by positivity)
  have hUtop : volume U < ∞ := by
    dsimp [U]; rw [MeasureTheory.volume_openCube c hR]; exact ENNReal.ofReal_lt_top
  refine ⟨by positivity, by positivity, hU0, hUtop, fun x hx y hy ↦ mem_ball.2 ?_,
    fun x hx r hr ↦ ?_⟩
  · exact MeasureTheory.dist_lt_of_mem_openCube hy hx
  · refine le_trans ?_ (measure_mono (openCube_z_subset_inter hn c hR hx hr.2))
    have hr_pos : 0 < r := hr.1
    rw [Measure.addHaar_ball volume _ (div_pos hr_pos (by positivity)).le,
      finrank_euclideanSpace_fin,
      show volume (Metric.ball (0 : Euc n) 1) =
        ENNReal.ofReal (volume.real (Metric.ball (0 : Euc n) 1)) from
        (ofReal_measureReal measure_ball_lt_top.ne).symm,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp [κ]; rw [div_eq_inv_mul, mul_pow, mul_comm _ (r ^ n)]; ring

end DomainGeometry

/-! ### 2. Relative Fractional Isoperimetric Inequality via Vitali Covering -/

section RelativeIsoperimetric

private lemma lintegral_prod_indicator_eq {n : ℕ} {A E : Set (Euc n)}
    (hAm : MeasurableSet A) (hEm : MeasurableSet E) :
    ∫⁻ x in A, ∫⁻ y in A, ‖E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y‖ₑ ∂volume ∂volume =
      2 * volume (E ∩ A) * volume (A \ E) := by
  classical
  have h_inner : ∀ x ∈ A,
      ∫⁻ y in A, ‖E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y‖ₑ ∂volume =
        if x ∈ E then volume (A \ E) else volume (E ∩ A) := by
    intro x _
    by_cases hx : x ∈ E
    · have hcongr : ∫⁻ y in A, ‖E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y‖ₑ ∂volume =
          ∫⁻ y in A, (A \ E).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := by
        refine setLIntegral_congr_fun hAm fun y hyA ↦ ?_
        by_cases hy : y ∈ E
        · have hynot : y ∉ A \ E := fun h ↦ h.2 hy
          simp [hx, hy, hynot]
        · have hyin : y ∈ A \ E := ⟨hyA, hy⟩
          simp [hx, hy, hyin]
      rw [hcongr, setLIntegral_indicator (hAm.diff hEm), setLIntegral_const,
        inter_eq_left.2 sdiff_subset, one_mul, ite_eq_left_iff.2 (fun h ↦ absurd hx h)]
    · have hcongr : ∫⁻ y in A, ‖E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y‖ₑ ∂volume =
          ∫⁻ y in A, (E ∩ A).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := by
        refine setLIntegral_congr_fun hAm fun y hyA ↦ ?_
        by_cases hy : y ∈ E
        · have hyin : y ∈ E ∩ A := ⟨hy, hyA⟩
          simp [hx, hy, hyin]
        · have hynot : y ∉ E ∩ A := fun h ↦ hy h.1
          simp [hx, hy, hynot]
      rw [hcongr, setLIntegral_indicator (hEm.inter hAm), setLIntegral_const,
        inter_eq_left.2 inter_subset_right, one_mul, ite_eq_right_iff.2 (fun h ↦ absurd h hx)]
  rw [setLIntegral_congr_fun hAm h_inner]
  have h_split : ∫⁻ x in A, (if x ∈ E then volume (A \ E) else volume (E ∩ A)) ∂volume =
      ∫⁻ x in A ∩ E, volume (A \ E) ∂volume + ∫⁻ x in A \ E, volume (E ∩ A) ∂volume := by
    have heq_sum : ∀ x ∈ A,
        (if x ∈ E then volume (A \ E) else volume (E ∩ A)) =
          (A ∩ E).indicator (fun _ ↦ volume (A \ E)) x +
            (A \ E).indicator (fun _ ↦ volume (E ∩ A)) x := fun x hxA ↦ by
      by_cases hx : x ∈ E
      · have h1 : x ∈ A ∩ E := ⟨hxA, hx⟩
        have h2 : x ∉ A \ E := fun h ↦ h.2 hx
        simp [hx, h1, h2]
      · have h1 : x ∉ A ∩ E := fun h ↦ hx h.2
        have h2 : x ∈ A \ E := ⟨hxA, hx⟩
        simp [hx, h1, h2]
    rw [setLIntegral_congr_fun hAm heq_sum, lintegral_add_left
      (measurable_const.indicator (hAm.inter hEm))]
    congr 1
    · rw [setLIntegral_indicator (hAm.inter hEm), inter_eq_left.2 inter_subset_left]
    · rw [setLIntegral_indicator (hAm.diff hEm), inter_eq_left.2 sdiff_subset]
  rw [h_split, setLIntegral_const, setLIntegral_const, inter_comm A E]
  ring

private lemma rpow_sub_alpha_tsum_ge {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {u : Set (Euc n)} {rad : Euc n → ℝ}
    (hrad_pos : ∀ b : u, 0 < rad b.1) {M : ℝ≥0∞} (hM0 : 0 < M)
    (hvol : M ≤ ∑' b : u, ENNReal.ofReal (rad b.1 ^ n)) :
    M ^ (((n : ℝ) - α) / n) ≤ ∑' b : u, ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ_pos : 0 < ((n : ℝ) - α) / n := div_pos (by linarith) hn_pos
  have hθ_le1 : ((n : ℝ) - α) / n ≤ 1 := (div_le_one hn_pos).2 (by linarith)
  by_cases hsum_top : ∑' b : u, ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) = ∞
  · rw [hsum_top]; exact le_top
  have hle_term : ∀ b : u,
      ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) ≤
        ∑' c : u, ENNReal.ofReal (rad c.1 ^ ((n : ℝ) - α)) := fun b ↦
    le_tsum (fun c : u ↦ ENNReal.ofReal (rad c.1 ^ ((n : ℝ) - α))) b
  set S : ℝ≥0∞ := ∑' b : u, ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α))
  have hS0 : S ≠ 0 := by
    intro h0
    have hzero : ∀ b : u, ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) = 0 := fun b ↦
      le_antisymm ((hle_term b).trans_eq h0) zero_le
    have hzero_n : ∀ b : u, ENNReal.ofReal (rad b.1 ^ n) = 0 := fun b ↦ by
      have hle : rad b.1 ^ ((n : ℝ) - α) ≤ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using hzero b
      exact absurd (Real.rpow_pos_of_pos (hrad_pos b) _) hle.not_gt
    simp only [hzero_n, tsum_zero] at hvol
    exact hM0.not_ge hvol
  have hS_pos : 0 < S := pos_iff_ne_zero.2 hS0
  have hterm_le : ∀ b : u,
      ENNReal.ofReal (rad b.1 ^ n) ≤
        S ^ (α / ((n : ℝ) - α)) * ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) := fun b ↦ by
    have hrp : ENNReal.ofReal (rad b.1 ^ n) =
        ENNReal.ofReal (rad b.1 ^ α) * ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hrad_pos b).le _),
        ← Real.rpow_add (hrad_pos b), add_sub_cancel, Real.rpow_natCast]
    rw [hrp]
    refine mul_le_mul_left ?_ _
    have hbase : ENNReal.ofReal (rad b.1 ^ α) =
        ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) ^ (α / ((n : ℝ) - α)) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hrad_pos b) _),
        ← Real.rpow_mul (hrad_pos b).le, mul_div_cancel₀ _ (by linarith : (n : ℝ) - α ≠ 0)]
    rw [hbase]
    exact ENNReal.rpow_le_rpow (hle_term b) (div_nonneg hα0.le (by linarith))
  have hsum_le : ∑' b : u, ENNReal.ofReal (rad b.1 ^ n) ≤ S ^ (α / ((n : ℝ) - α)) * S := by
    calc ∑' b : u, ENNReal.ofReal (rad b.1 ^ n)
        ≤ ∑' b : u, (S ^ (α / ((n : ℝ) - α)) * ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α))) :=
          tsum_le_tsum hterm_le
      _ = S ^ (α / ((n : ℝ) - α)) * S := ENNReal.tsum_mul_left
  have hprod_eq : S ^ (α / ((n : ℝ) - α)) * S = S ^ ((n : ℝ) / ((n : ℝ) - α)) := by
    nth_rw 2 [← ENNReal.rpow_one S]
    rw [← ENNReal.rpow_add _ _ hS0 hsum_top]
    congr 1; field_simp [(by linarith : (n : ℝ) - α ≠ 0)]; ring
  rw [hprod_eq] at hsum_le
  have hM_le : M ≤ S ^ ((n : ℝ) / ((n : ℝ) - α)) := hvol.trans hsum_le
  have hrpow := ENNReal.rpow_le_rpow hM_le hθ_pos.le
  refine hrpow.trans_eq ?_
  rw [← ENNReal.rpow_mul, show ((n : ℝ) / ((n : ℝ) - α)) * (((n : ℝ) - α) / n) = 1 by
    field_simp [hn_pos.ne', (by linarith : (n : ℝ) - α ≠ 0)], ENNReal.rpow_one]

/-- **Relative fractional isoperimetric inequality** on bounded open convex domains with uniform
ball-intersection lower volume density (`arXiv:2406.13772v1`, Section 2, `[MPW]`). -/
theorem fractional_relative_isoperimetric {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {U E : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUconv : Convex ℝ U)
    (hU0 : 0 < volume U) (hUtop : volume U < ∞) (hEm : MeasurableSet E)
    (hEU : E ⊆ U) (hEhalf : volume E ≤ volume U / 2) {D κ : ℝ} (hD : 0 < D) (hκ : 0 < κ)
    (hdiam : ∀ x ∈ U, U ⊆ Metric.ball x D)
    (hlb : ∀ x ∈ U, ∀ r ∈ Ioc 0 D, ENNReal.ofReal (κ * r ^ n) ≤ volume (Metric.ball x r ∩ U)) :
    let ω_n : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let C_iso : ℝ := 5 ^ (n + 1) * 2 ^ (n + 3) * (ω_n + 1) * max (κ⁻¹) 1 / κ ^ 2
    volume E ^ (((n : ℝ) - α) / n) ≤
      ENNReal.ofReal (C_iso * (1 - α)) *
        ∫⁻ x in U, ∫⁻ y in U,
          ENNReal.ofReal (|E.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - E.indicator 1 y| /
            ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Euc n) := (Module.finrank_pos_iff (R := ℝ) (M := Euc n)).1
    (by rw [finrank_euclideanSpace_fin]; omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hna_pos : 0 < (n : ℝ) - α := by linarith
  have hθ_pos : 0 < ((n : ℝ) - α) / n := div_pos hna_pos hn_pos
  have hθ_le1 : ((n : ℝ) - α) / n ≤ 1 := (div_le_one hn_pos).2 (by linarith)
  by_cases hE0 : volume E = 0
  · rw [hE0, ENNReal.zero_rpow_of_pos hθ_pos]; exact bot_le
  have hE_pos : 0 < volume E := pos_iff_ne_zero.2 hE0
  have hE_top : volume E < ∞ := (measure_mono hEU).trans_lt hUtop
  let ω_n : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  have hdens : ∀ᵐ x ∂volume.restrict E, ∃ r ∈ Ioc 0 D,
      volume.real (E ∩ (Metric.ball x r ∩ U)) =
        (1 / 2 : ℝ) * volume.real (Metric.ball x r ∩ U) := by
    have h_ae := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
      (volume : Measure (Euc n)) E 1
    filter_upwards [h_ae, ae_restrict_mem hEm] with x hx_tend hxE
    have hxU : x ∈ U := hEU hxE
    have h_ball_tend : Tendsto (fun r : ℝ ↦ volume (E ∩ Metric.closedBall x r) /
        volume (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
      refine hx_tend (fun _ ↦ x) id tendsto_id ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp [mem_closedBall, dist_self, hr.le]
    have h_gt : ∀ᶠ r in 𝓝[>] 0,
        (1 / 2 : ℝ≥0∞) < volume (E ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) :=
      h_ball_tend.eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter hUo) x
      ⟨mem_ball_self hD, hxU⟩
    have h_small : ∀ᶠ r in 𝓝[>] 0, r ∈ Ioo 0 (min δ D / 2) :=
      Ioo_mem_nhdsGT (by positivity)
    obtain ⟨r₀, hr₀_gt, hr₀_mem⟩ := (h_gt.and h_small).exists
    have hr₀_pos : 0 < r₀ := hr₀_mem.1
    have hr₀_D : r₀ ≤ D := by
      have : r₀ < min δ D / 2 := hr₀_mem.2
      linarith [min_le_right δ D]
    have hr₀_sub : Metric.closedBall x r₀ ⊆ Metric.ball x D ∩ U := fun y hy ↦ hδ_sub (by
      rw [mem_ball]
      have : r₀ < min δ D / 2 := hr₀_mem.2
      have h1 : dist y x ≤ r₀ := mem_closedBall.1 hy
      linarith [min_le_left δ D])
    have hBr₀_inter : Metric.ball x r₀ ∩ U = Metric.ball x r₀ :=
      inter_eq_left.2 (ball_subset_closedBall.trans (hr₀_sub.trans inter_subset_right))
    have hED_inter : E ∩ (Metric.ball x D ∩ U) = E := by
      ext y; exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, hdiam x hxU (hEU hy), hEU hy⟩⟩
    have hBD_inter : Metric.ball x D ∩ U = U := inter_eq_right.2 (hdiam x hxU)
    have hnum_eq : volume (E ∩ Metric.ball x r₀) = volume (E ∩ Metric.closedBall x r₀) := by
      have hdiff_sub : (E ∩ Metric.closedBall x r₀) \ (E ∩ Metric.ball x r₀) ⊆
          Metric.sphere x r₀ := fun y ⟨⟨_, hy1⟩, hy2⟩ ↦ by
        rw [mem_sphere]
        exact le_antisymm (mem_closedBall.1 hy1) (not_lt.1 fun h ↦ hy2 ⟨‹_›, mem_ball.2 h⟩)
      have hnull : volume ((E ∩ Metric.closedBall x r₀) \ (E ∩ Metric.ball x r₀)) = 0 :=
        measure_mono_null hdiff_sub (Measure.addHaar_sphere volume x r₀)
      have hsub : E ∩ Metric.ball x r₀ ⊆ E ∩ Metric.closedBall x r₀ :=
        inter_subset_inter_right E ball_subset_closedBall
      have hdiff_fin : volume (E ∩ Metric.ball x r₀) ≠ ∞ :=
        ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
      have h_eq := measure_sdiff hsub (hEm.inter measurableSet_ball).nullMeasurableSet hdiff_fin
      rw [hnull, eq_comm, tsub_eq_zero_iff_le] at h_eq
      exact le_antisymm (measure_mono hsub) h_eq
    have hden_eq : volume (Metric.ball x r₀) = volume (Metric.closedBall x r₀) := by
      rw [Measure.addHaar_ball volume x hr₀_pos.le,
        Measure.addHaar_closedBall volume x hr₀_pos.le]
    have hratio_gt : (1 / 2 : ℝ) ≤ volume.real (E ∩ (Metric.ball x r₀ ∩ U)) /
        volume.real (Metric.ball x r₀ ∩ U) := by
      rw [hBr₀_inter, measureReal_def, measureReal_def, ← ENNReal.toReal_div]
      rw [← hnum_eq, ← hden_eq] at hr₀_gt
      have htop : volume (E ∩ Metric.ball x r₀) / volume (Metric.ball x r₀) ≠ ∞ :=
        ENNReal.div_ne_top (measure_mono (μ := volume) inter_subset_right |>.trans_lt
          measure_ball_lt_top).ne (measure_ball_pos volume x hr₀_pos).ne'
      have h12 : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
      rw [← h12]
      exact ENNReal.toReal_mono htop hr₀_gt.le
    have hratio_D : volume.real (E ∩ (Metric.ball x D ∩ U)) /
        volume.real (Metric.ball x D ∩ U) ≤ 1 / 2 := by
      rw [hED_inter, hBD_inter, measureReal_def, measureReal_def,
        div_le_iff₀ (ENNReal.toReal_pos hU0.ne' hUtop.ne)]
      have hhalf_r := ENNReal.toReal_mono (ENNReal.div_ne_top hUtop.ne (by norm_num)) hEhalf
      rw [ENNReal.toReal_div, show ((2 : ℝ≥0∞)).toReal = 2 by norm_num] at hhalf_r
      linarith
    let Φ : ℝ → ℝ := fun r ↦
      volume.real (E ∩ (Metric.ball x r ∩ U)) / volume.real (Metric.ball x r ∩ U)
    have hcont : ContinuousOn Φ (Icc r₀ D) :=
      continuousOn_ball_ratio hn1 hEm hUo.measurableSet hEU x hr₀_pos hκ
        fun r hr ↦ hlb x hxU r ⟨hr₀_pos.trans_le hr.1, hr.2⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hr₀_D hcont ⟨hratio_D, hratio_gt⟩
    refine ⟨r, ⟨hr₀_pos.trans_le hr_mem.1, hr_mem.2⟩, ?_⟩
    have hr_pos : 0 < r := hr₀_pos.trans_le hr_mem.1
    have hden_pos : 0 < volume.real (Metric.ball x r ∩ U) := by
      have hfin : volume (Metric.ball x r ∩ U) ≠ ∞ :=
        (measure_mono inter_subset_left |>.trans_lt measure_ball_lt_top).ne
      have hlb' := ENNReal.toReal_mono hfin (hlb x hxU r ⟨hr_pos, hr_mem.2⟩)
      rw [ENNReal.toReal_ofReal (by positivity)] at hlb'
      exact (by positivity : 0 < κ * r ^ n).trans_le hlb'
    exact (div_eq_iff hden_pos.ne').1 hr_eq
  let E' : Set (Euc n) := {x ∈ E | ∃ r ∈ Ioc 0 D,
    volume.real (E ∩ (Metric.ball x r ∩ U)) = (1 / 2 : ℝ) * volume.real (Metric.ball x r ∩ U)}
  have hE'sub : E' ⊆ E := fun _ hx ↦ hx.1
  have hE_diff : volume (E \ E') = 0 := by
    rw [ae_restrict_iff' hEm] at hdens
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hdens)
    intro h; exact hx.2 ⟨hx.1, h hx.1⟩
  have hvol_E : volume E = volume E' := by
    have hle1 : volume E' ≤ volume E := measure_mono hE'sub
    have hle2 : volume E ≤ volume E' + volume (E \ E') := by
      calc volume E ≤ volume (E' ∪ (E \ E')) := measure_mono (fun x hx ↦ by
            by_cases hx' : x ∈ E' <;> [exact Or.inl hx'; exact Or.inr ⟨hx, hx'⟩])
        _ ≤ volume E' + volume (E \ E') := measure_union_le _ _
    rw [hE_diff, add_zero] at hle2
    exact le_antisymm hle2 hle1
  choose! rad hrad_mem hrad_eq using fun (x : Euc n) (hx : x ∈ E') ↦ hx.2
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement (fun x ↦ Metric.ball x (rad x)) E' rad 2
      one_lt_two (fun x hx ↦ (hrad_mem x hx).1.le) D (fun x hx ↦ (hrad_mem x hx).2)
      (fun x hx ↦ nonempty_ball.2 (hrad_mem x hx).1)
  have hu_count : u.Countable := hu_disj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun b hb ↦ nonempty_ball.2 (hrad_mem b (hu_sub hb)).1)
  have : Countable u := hu_count.to_subtype
  have hE'_cov : E' ⊆ ⋃ b ∈ u, Metric.ball b (5 * rad b) := fun x hx ↦ by
    obtain ⟨b, hb, ⟨y, hyx, hyb⟩, hle⟩ := hu_cov x hx
    refine mem_biUnion hb (mem_ball.2 ?_)
    rw [mem_ball] at hyx hyb
    calc dist x b ≤ dist x y + dist y b := dist_triangle x y b
      _ = dist y x + dist y b := by rw [dist_comm]
      _ < rad x + rad b := add_lt_add hyx hyb
      _ ≤ 2 * rad b + rad b := by gcongr
      _ ≤ 5 * rad b := by linarith [(hrad_mem b (hu_sub hb)).1]
  have hball_vol : ∀ b ∈ u, volume (Metric.ball b (5 * rad b)) =
      ENNReal.ofReal (5 ^ n * ω_n * rad b ^ n) := fun b hb ↦ by
    have hr_pos : 0 < rad b := (hrad_mem b (hu_sub hb)).1
    rw [Measure.addHaar_ball volume b (by positivity), finrank_euclideanSpace_fin,
      show volume (Metric.ball (0 : Euc n) 1) = ENNReal.ofReal ω_n from
        (ofReal_measureReal measure_ball_lt_top.ne).symm,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow]; ring
  have h_sub_sum : volume E ^ (((n : ℝ) - α) / n) ≤
      ENNReal.ofReal ((ω_n + 1) * 5 ^ n) * ∑' b : u, ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) := by
    have hvol_cov : volume E ≤
        ENNReal.ofReal (5 ^ n * ω_n) * ∑' b : u, ENNReal.ofReal (rad b.1 ^ n) := by
      calc volume E = volume E' := hvol_E
        _ ≤ volume (⋃ b ∈ u, Metric.ball b (5 * rad b)) := measure_mono hE'_cov
        _ ≤ ∑' b : u, volume (Metric.ball b.1 (5 * rad b.1)) :=
            measure_biUnion_le volume hu_count _
        _ = ∑' b : u, ENNReal.ofReal (5 ^ n * ω_n) * ENNReal.ofReal (rad b.1 ^ n) := by
            refine tsum_congr fun b ↦ ?_
            rw [hball_vol b.1 b.2, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ = ENNReal.ofReal (5 ^ n * ω_n) * ∑' b : u, ENNReal.ofReal (rad b.1 ^ n) :=
            ENNReal.tsum_mul_left
    have hc_pos : 0 < 5 ^ n * ω_n := by positivity
    have hdiv : volume E / ENNReal.ofReal (5 ^ n * ω_n) ≤
        ∑' b : u, ENNReal.ofReal (rad b.1 ^ n) :=
      (ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.2 hc_pos).ne')
        (.inl ENNReal.ofReal_ne_top)).2 (by rw [mul_comm]; exact hvol_cov)
    have hM0 : 0 < volume E / ENNReal.ofReal (5 ^ n * ω_n) :=
      ENNReal.div_pos hE_pos.ne' ENNReal.ofReal_ne_top
    have hrad_pos : ∀ b : u, 0 < rad b.1 := fun b ↦ (hrad_mem b.1 (hu_sub b.2)).1
    have hrpow := rpow_sub_alpha_tsum_ge hn hα0 hα1 hrad_pos hM0 hdiv
    rw [ENNReal.div_rpow_of_nonneg _ _ hθ_pos.le] at hrpow
    have hc_pow_pos : 0 < ENNReal.ofReal (5 ^ n * ω_n) ^ (((n : ℝ) - α) / n) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc_pos) ENNReal.ofReal_ne_top
    have hc_pow_top : ENNReal.ofReal (5 ^ n * ω_n) ^ (((n : ℝ) - α) / n) ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg hθ_pos.le ENNReal.ofReal_ne_top).ne
    have hmul := (ENNReal.div_le_iff_le_mul (.inl hc_pow_pos.ne') (.inl hc_pow_top)).1 hrpow
    refine hmul.trans ?_
    rw [mul_comm]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.ofReal_rpow_of_pos hc_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (by positivity) hω_pos.le, ← Real.rpow_natCast (5 : ℝ) n,
      ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hn_pos.ne']
    have h5_le : (5 : ℝ) ^ ((n : ℝ) - α) ≤ (5 : ℝ) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hω_le : ω_n ^ (((n : ℝ) - α) / n) ≤ ω_n + 1 := by
      rcases le_or_gt ω_n 1 with hle | hgt
      · exact (Real.rpow_le_one hω_pos.le hle hθ_pos.le).trans (by linarith)
      · exact (Real.rpow_le_self_of_one_le hgt.le hθ_le1).trans (by linarith)
    calc (5 : ℝ) ^ ((n : ℝ) - α) * ω_n ^ (((n : ℝ) - α) / n)
        ≤ (5 : ℝ) ^ (n : ℝ) * (ω_n + 1) := mul_le_mul h5_le hω_le (by positivity) (by positivity)
      _ = (ω_n + 1) * (5 : ℝ) ^ (n : ℝ) := mul_comm _ _
      _ = (ω_n + 1) * 5 ^ n := by rw [Real.rpow_natCast]
      _ ≤ (ω_n + 1) * (5 : ℝ) ^ (n : ℝ) := by rw [Real.rpow_natCast]
  have hdisj_prod : u.PairwiseDisjoint
      (fun b ↦ (Metric.ball b (rad b) ∩ U) ×ˢ (Metric.ball b (rad b) ∩ U)) := by
    intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint ((Metric.ball b₁ (rad b₁) ∩ U) ×ˢ (Metric.ball b₁ (rad b₁) ∩ U))
      ((Metric.ball b₂ (rad b₂) ∩ U) ×ˢ (Metric.ball b₂ (rad b₂) ∩ U))
    rw [Set.disjoint_left]
    intro ⟨x, _⟩ ⟨⟨hx1, _⟩, _⟩ ⟨⟨hx2, _⟩, _⟩
    exact (Set.disjoint_left.1 (hu_disj hb₁ hb₂ hne)) hx1 hx2
  have hprod_le : ∑' b : u, ∫⁻ x in Metric.ball b.1 (rad b.1) ∩ U,
        ∫⁻ y in Metric.ball b.1 (rad b.1) ∩ U,
          ENNReal.ofReal (|E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y| /
            ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume ≤
      ∫⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (|E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y| /
          ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
    let K : Euc n × Euc n → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (|E.indicator (1 : Euc n → ℝ) p.1 - E.indicator 1 p.2| /
        ‖p.1 - p.2‖ ^ ((n : ℝ) + α))
    have hE1_m : Measurable (E.indicator (1 : Euc n → ℝ)) := measurable_const.indicator hEm
    have hK_m : Measurable K := ENNReal.measurable_ofReal.comp
      (((measurable_norm).comp ((hE1_m.comp measurable_fst).sub (hE1_m.comp measurable_snd))).div
        (((measurable_fst.sub measurable_snd).norm).pow_const _))
    have h_rew : ∀ b : u,
        ∫⁻ x in Metric.ball b.1 (rad b.1) ∩ U, ∫⁻ y in Metric.ball b.1 (rad b.1) ∩ U,
            K (x, y) ∂volume ∂volume =
          ∫⁻ p in (Metric.ball b.1 (rad b.1) ∩ U) ×ˢ (Metric.ball b.1 (rad b.1) ∩ U),
            K p ∂(volume.prod volume) := fun b ↦
      (setLIntegral_prod K hK_m.aemeasurable).symm
    have h_rew' : (∑' b : u, ∫⁻ x in Metric.ball b.1 (rad b.1) ∩ U,
          ∫⁻ y in Metric.ball b.1 (rad b.1) ∩ U, K (x, y) ∂volume ∂volume) =
        ∑' b : u, ∫⁻ p in (Metric.ball b.1 (rad b.1) ∩ U) ×ˢ (Metric.ball b.1 (rad b.1) ∩ U),
          K p ∂(volume.prod volume) := tsum_congr h_rew
    rw [h_rew']
    have h_union :
        (⋃ b ∈ u, (Metric.ball b (rad b) ∩ U) ×ˢ (Metric.ball b (rad b) ∩ U)) ⊆ U ×ˢ U := by
      refine iUnion₂_subset fun b _ ↦ prod_mono inter_subset_right inter_subset_right
    have h_disj_m : ∀ b ∈ u,
        MeasurableSet ((Metric.ball b (rad b) ∩ U) ×ˢ (Metric.ball b (rad b) ∩ U)) := fun b _ ↦
      (measurableSet_ball.inter hUo.measurableSet).prod
        (measurableSet_ball.inter hUo.measurableSet)
    have h_bi : ∫⁻ p in ⋃ b ∈ u, (Metric.ball b (rad b) ∩ U) ×ˢ (Metric.ball b (rad b) ∩ U),
          K p ∂(volume.prod volume) =
        ∑' b : u, ∫⁻ p in (Metric.ball b.1 (rad b.1) ∩ U) ×ˢ (Metric.ball b.1 (rad b.1) ∩ U),
          K p ∂(volume.prod volume) := by
      exact lintegral_biUnion hu_count h_disj_m hdisj_prod K
    rw [← h_bi]
    calc ∫⁻ p in ⋃ b ∈ u, (Metric.ball b (rad b) ∩ U) ×ˢ (Metric.ball b (rad b) ∩ U),
            K p ∂(volume.prod volume)
        ≤ ∫⁻ p in U ×ˢ U, K p ∂(volume.prod volume) := lintegral_mono_set h_union
      _ = ∫⁻ x in U, ∫⁻ y in U, K (x, y) ∂volume ∂volume := setLIntegral_prod K hK_m.aemeasurable
  have hball_step : ∀ b : u, ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) ≤
      ENNReal.ofReal (5 * 2 ^ (n + 3) / κ ^ 2 * (1 - α)) *
        ∫⁻ x in Metric.ball b.1 (rad b.1) ∩ U, ∫⁻ y in Metric.ball b.1 (rad b.1) ∩ U,
          ENNReal.ofReal (|E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y| /
            ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
    intro b
    set r_b : ℝ := rad b.1
    set U_b : Set (Euc n) := Metric.ball b.1 r_b ∩ U
    have hrb_mem : r_b ∈ Ioc 0 D := hrad_mem b.1 (hu_sub b.2)
    have hrb_pos : 0 < r_b := hrb_mem.1
    have hUb_m : MeasurableSet U_b := measurableSet_ball.inter hUo.measurableSet
    have hUb_conv : Convex ℝ U_b := (convex_ball b.1 r_b).inter hUconv
    have hUb_diam : ∀ x ∈ U_b, ∀ y ∈ U_b, ‖x - y‖ < 2 * r_b := fun x hx y hy ↦ by
      have hx' : dist x b.1 < r_b := mem_ball.1 hx.1
      have hy' : dist y b.1 < r_b := mem_ball.1 hy.1
      rw [← dist_eq_norm]
      calc dist x y ≤ dist x b.1 + dist b.1 y := dist_triangle x b.1 y
        _ = dist x b.1 + dist y b.1 := by rw [dist_comm b.1 y]
        _ < r_b + r_b := add_lt_add hx' hy'
        _ = 2 * r_b := by ring
    have hE1_m : Measurable (E.indicator (1 : Euc n → ℝ)) := measurable_const.indicator hEm
    have hbbm := setLIntegral_convex_prod_enorm_sub_le_bbm hn1 hα0 hα1 hUb_m hUb_conv
      (R := r_b) hrb_pos hUb_diam hE1_m
    have hUb_fin : volume U_b ≠ ∞ :=
      (measure_mono inter_subset_left |>.trans_lt measure_ball_lt_top).ne
    have hEUb_fin : volume (E ∩ U_b) ≠ ∞ :=
      (measure_mono inter_subset_right |>.trans_lt hUb_fin.lt_top).ne
    have hsplit_Ub : volume (E ∩ U_b) + volume (U_b \ E) = volume U_b := by
      have := measure_inter_add_sdiff (μ := volume) U_b hEm
      rwa [inter_comm] at this
    have hhalf_eq : volume (E ∩ U_b) = (1 / 2 : ℝ≥0∞) * volume U_b := by
      have hr := hrad_eq b.1 (hu_sub b.2)
      have hreal_eq : volume.real (E ∩ U_b) = (1 / 2 : ℝ) * volume.real U_b := hr
      have hto : ENNReal.ofReal (volume.real (E ∩ U_b)) =
          ENNReal.ofReal ((1 / 2 : ℝ) * volume.real U_b) := congrArg ENNReal.ofReal hreal_eq
      rwa [ofReal_measureReal hEUb_fin, ENNReal.ofReal_mul (by norm_num),
        ofReal_measureReal hUb_fin, show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, one_div]] at hto
    have hdiff_eq : volume (U_b \ E) = (1 / 2 : ℝ≥0∞) * volume U_b := by
      have h2 := ENNReal.add_halves (volume U_b)
      rw [one_div, ← ENNReal.div_eq_inv_mul]
      rw [one_div, ← ENNReal.div_eq_inv_mul] at hhalf_eq
      rw [hhalf_eq] at hsplit_Ub
      have hne_top : volume U_b / 2 ≠ ∞ := ENNReal.div_ne_top hUb_fin (by norm_num)
      exact (ENNReal.add_right_inj hne_top).1 (hsplit_Ub.trans h2.symm)
    have hprod_lb : ENNReal.ofReal (κ ^ 2 / 2 * r_b ^ (2 * n)) ≤
        2 * volume (E ∩ U_b) * volume (U_b \ E) := by
      have hlb_b := hlb b.1 (hEU (hE'sub (hu_sub b.2))) r_b hrb_mem
      have htwo : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
          mul_assoc, mul_comm (2⁻¹ : ℝ≥0∞) 2⁻¹, ← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      calc ENNReal.ofReal (κ ^ 2 / 2 * r_b ^ (2 * n))
          = ENNReal.ofReal (1 / 2 : ℝ) *
              (ENNReal.ofReal (κ * r_b ^ n) * ENNReal.ofReal (κ * r_b ^ n)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [two_mul, pow_add]; ring
        _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * (volume U_b * volume U_b) := by gcongr
        _ = (2 * (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * (volume U_b * volume U_b) := by rw [← htwo]
        _ = 2 * ((1 / 2 : ℝ≥0∞) * volume U_b) * ((1 / 2 : ℝ≥0∞) * volume U_b) := by ring
        _ = 2 * (volume (E ∩ U_b)) * (volume (U_b \ E)) := by
            congr 1
            · rw [← hhalf_eq]
            · exact hdiff_eq.symm
    rw [lintegral_prod_indicator_eq hUb_m hEm] at hbbm
    have hcombined := hprod_lb.trans hbbm
    have hpow_le : ENNReal.ofReal (r_b ^ ((n : ℝ) - α)) *
        ENNReal.ofReal (κ ^ 2 / 2 * r_b ^ ((n : ℝ) + α)) ≤
        ENNReal.ofReal (κ ^ 2 / 2 * r_b ^ (2 * n)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hrp : r_b ^ ((n : ℝ) - α) * r_b ^ ((n : ℝ) + α) = r_b ^ (2 * n) := by
        rw [← Real.rpow_add hrb_pos, show ((n : ℝ) - α) + ((n : ℝ) + α) = (2 * n : ℕ) by
          push_cast; ring, Real.rpow_natCast]
      calc r_b ^ ((n : ℝ) - α) * (κ ^ 2 / 2 * r_b ^ ((n : ℝ) + α))
          = κ ^ 2 / 2 * (r_b ^ ((n : ℝ) - α) * r_b ^ ((n : ℝ) + α)) := by ring
        _ = κ ^ 2 / 2 * r_b ^ (2 * n) := by rw [hrp]
    have hc_pos : (0 : ℝ) < κ ^ 2 / 2 * r_b ^ ((n : ℝ) + α) := by positivity
    have hle_mul := hpow_le.trans hcombined
    have hdiv : ENNReal.ofReal (r_b ^ ((n : ℝ) - α)) ≤
        (ENNReal.ofReal (5 * 2 ^ (n + 1) * (1 - α) * r_b ^ ((n : ℝ) + α)) *
          ∫⁻ x in U_b, ∫⁻ y in U_b,
            ENNReal.ofReal (|E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y| /
              ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume) /
          ENNReal.ofReal (κ ^ 2 / 2 * r_b ^ ((n : ℝ) + α)) :=
      (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hc_pos).ne')
        (.inl ENNReal.ofReal_ne_top)).2 hle_mul
    refine le_trans hdiv ?_
    have h1a : 0 < 1 - α := by linarith
    have hrna : r_b ^ ((n : ℝ) + α) ≠ 0 := (Real.rpow_pos_of_pos hrb_pos _).ne'
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hc_pos, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    calc (κ ^ 2 / 2 * r_b ^ ((n : ℝ) + α))⁻¹ * (5 * 2 ^ (n + 1) * (1 - α) * r_b ^ ((n : ℝ) + α))
        = (2 / κ ^ 2) * (5 * 2 ^ (n + 1) * (1 - α)) *
            ((r_b ^ ((n : ℝ) + α))⁻¹ * r_b ^ ((n : ℝ) + α)) := by ring
      _ = (2 / κ ^ 2) * (5 * 2 ^ (n + 1) * (1 - α)) := by rw [inv_mul_cancel₀ hrna, mul_one]
      _ = 5 * 2 ^ (n + 2) / κ ^ 2 * (1 - α) := by
          rw [show n + 2 = (n + 1) + 1 by ring, pow_add]; ring
      _ ≤ 5 * 2 ^ (n + 3) / κ ^ 2 * (1 - α) := by
          have hpow2 : (2 : ℝ) ^ (n + 2) ≤ 2 ^ (n + 3) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          gcongr
  have hsum_step : ∑' b : u, ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) ≤
      ENNReal.ofReal (5 * 2 ^ (n + 3) / κ ^ 2 * (1 - α)) *
        ∑' b : u, ∫⁻ x in Metric.ball b.1 (rad b.1) ∩ U, ∫⁻ y in Metric.ball b.1 (rad b.1) ∩ U,
          ENNReal.ofReal (|E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y| /
            ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume :=
    (tsum_le_tsum hball_step).trans_eq ENNReal.tsum_mul_left
  calc volume E ^ (((n : ℝ) - α) / n)
      ≤ ENNReal.ofReal ((ω_n + 1) * 5 ^ n) *
          ∑' b : u, ENNReal.ofReal (rad b.1 ^ ((n : ℝ) - α)) := h_sub_sum
    _ ≤ ENNReal.ofReal ((ω_n + 1) * 5 ^ n) *
          (ENNReal.ofReal (5 * 2 ^ (n + 3) / κ ^ 2 * (1 - α)) *
            ∑' b : u, ∫⁻ x in Metric.ball b.1 (rad b.1) ∩ U,
              ∫⁻ y in Metric.ball b.1 (rad b.1) ∩ U,
                ENNReal.ofReal (|E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y| /
                  ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume) := mul_le_mul_right hsum_step _
    _ = (ENNReal.ofReal ((ω_n + 1) * 5 ^ n) * ENNReal.ofReal (5 * 2 ^ (n + 3) / κ ^ 2 * (1 - α))) *
          ∑' b : u, ∫⁻ x in Metric.ball b.1 (rad b.1) ∩ U,
            ∫⁻ y in Metric.ball b.1 (rad b.1) ∩ U,
              ENNReal.ofReal (|E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y| /
                ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by ring
    _ ≤ ENNReal.ofReal (5 ^ (n + 1) * 2 ^ (n + 3) * (ω_n + 1) * max (κ⁻¹) 1 / κ ^ 2 * (1 - α)) *
          ∫⁻ x in U, ∫⁻ y in U,
            ENNReal.ofReal (|E.indicator (1 : Euc n → ℝ) x - E.indicator 1 y| /
              ‖x - y‖ ^ ((n : ℝ) + α)) ∂volume ∂volume := by
        have h1_le : (1 : ℝ) ≤ max (κ⁻¹) 1 := le_max_right _ _
        have h1a : 0 < 1 - α := by linarith
        refine mul_le_mul ?_ hprod_le zero_le zero_le
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((ω_n + 1) * 5 ^ n) * (5 * 2 ^ (n + 3) / κ ^ 2 * (1 - α))
            = 5 ^ (n + 1) * 2 ^ (n + 3) * (ω_n + 1) * 1 / κ ^ 2 * (1 - α) := by
              rw [pow_succ]; ring
          _ ≤ 5 ^ (n + 1) * 2 ^ (n + 3) * (ω_n + 1) * max (κ⁻¹) 1 / κ ^ 2 * (1 - α) := by
              gcongr

end RelativeIsoperimetric

end Papers.arxiv_2406_13772
