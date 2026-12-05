module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Peraza, Martin Reiris, "Static
   vacuum 3+1 black holes that cannot be put into stationary rotation", arXiv:2407.16960 (v1),
   https://arxiv.org/abs/2407.16960. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2407_16960.WeylBochnerIdentities
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# 1D Euler--Lagrange ODEs and 2D Isothermal Normal Variation Calculus

This module establishes the 2D isothermal coordinate variation identities along a unit-speed
conformal distance-minimizing geodesic $\sigma : [0, r_0] \to \mathbb{R} \times (0, \infty)$:

1. **Euler--Lagrange ODEs** (`eulerLagrange_of_minimizing_unit_speed`):
   $(e^{2\gamma} z')' = \gamma_z$ and $(e^{2\gamma} \rho')' = \gamma_\rho$ on $[0, r_0]$.
2. **Second variation of conformal energy along the normal parabola variation**
   (`normal_variation_energy_bound`): for
   $c_v(s) = \sigma(s) + v\phi(s)N(s) + \frac{1}{2}v^2\phi(s)B_0$ ($\phi(s) = s/r_0$,
   $N = (-\rho', z')$, $B_0 = (-z''(r_0), -\rho''(r_0))$), combining the exact 1D boundary-vanishing
   second-variation identity with the Bakry--\'Emery Ricci identity (`bakryEmeryRicci_coord_eq`)
   gives $E'(0) = 0$ and $E''(0) + \rho'(r_0)/\rho(r_0) \le 2 / r_0$.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2407_16960

open Filter MeasureTheory Real Set Topology
open scoped ContDiff Topology

section IsothermalVariation

theorem contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

/-- Fundamental lemma of 1D calculus of variations on $(0, r_0)$: if a continuous function
$F : \mathbb{R} \to \mathbb{R}$ has $\int_0^{r_0} F(s) \chi(s)\,ds = 0$ for every nonnegative
$C^\infty$ bump $\chi$ compactly supported inside $(0, r_0)$, then $F = 0$ on $[0, r_0]$. -/
private theorem eq_zero_on_Icc_of_integral_bump_eq_zero {r₀ : ℝ} (hr₀ : 0 < r₀)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 r₀))
    (hvanish : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ s, 0 ≤ χ s) → (∀ s, χ s ≤ 1) →
      (∃ a b : ℝ, 0 < a ∧ a < b ∧ b < r₀ ∧ ∀ s, s ∉ Ioo a b → χ s = 0) →
      (∫ s in (0 : ℝ)..r₀, F s * χ s) = 0) :
    ∀ s ∈ Icc (0 : ℝ) r₀, F s = 0 := by
  have hIoo : ∀ s₀ ∈ Ioo (0 : ℝ) r₀, F s₀ = 0 := fun s₀ hs₀ ↦ by
    by_contra hne
    have h_abs_pos : 0 < |F s₀| := abs_pos.mpr hne
    have hcont_at : ContinuousAt F s₀ := hF.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)
    obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.continuousAt_iff.mp hcont_at (|F s₀| / 2)
      (half_pos h_abs_pos)
    set δ := min (δ₀ / 2) (min (s₀ / 2) ((r₀ - s₀) / 2))
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos)
      (lt_min (half_pos hs₀.1) (half_pos (sub_pos.mpr hs₀.2)))
    have h_a_pos : 0 < s₀ - δ := by
      have : δ ≤ s₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hs₀.1]
    have h_b_lt : s₀ + δ < r₀ := by
      have : δ ≤ (r₀ - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hs₀.2]
    let χ : ℝ → ℝ := fun s ↦
      Real.smoothTransition ((s - (s₀ - δ)) / (δ / 2)) *
        Real.smoothTransition (((s₀ + δ) - s) / (δ / 2))
    have hχ_cd : ContDiff ℝ ∞ χ :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))
    have hχ_nn : ∀ s, 0 ≤ χ s := fun s ↦
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hχ_le1 : ∀ s, χ s ≤ 1 := fun s ↦ by
      dsimp only [χ]
      nlinarith [Real.smoothTransition.nonneg ((s - (s₀ - δ)) / (δ / 2)),
        Real.smoothTransition.le_one ((s - (s₀ - δ)) / (δ / 2)),
        Real.smoothTransition.nonneg (((s₀ + δ) - s) / (δ / 2)),
        Real.smoothTransition.le_one (((s₀ + δ) - s) / (δ / 2))]
    have hχ_supp : ∀ s, s ∉ Ioo (s₀ - δ) (s₀ + δ) → χ s = 0 := fun s hs ↦ by
      by_cases h1 : s ≤ s₀ - δ
      · have hnp : (s - (s₀ - δ)) / (δ / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        simp only [χ, Real.smoothTransition.zero_of_nonpos hnp, zero_mul]
      · have h2 : s₀ + δ ≤ s := by
          by_contra hlt; exact hs ⟨by linarith, by linarith⟩
        have hnp : ((s₀ + δ) - s) / (δ / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        simp only [χ, Real.smoothTransition.zero_of_nonpos hnp, mul_zero]
    have hχ_mid : ∀ s ∈ Icc (s₀ - δ / 2) (s₀ + δ / 2), χ s = 1 := fun s hs ↦ by
      dsimp only [χ]
      have h1 : 1 ≤ (s - (s₀ - δ)) / (δ / 2) :=
        (le_div_iff₀ (half_pos hδ_pos)).mpr (by linarith [hs.1])
      have h2 : 1 ≤ ((s₀ + δ) - s) / (δ / 2) :=
        (le_div_iff₀ (half_pos hδ_pos)).mpr (by linarith [hs.2])
      rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
    have hint_zero := hvanish χ hχ_cd hχ_nn hχ_le1
      ⟨s₀ - δ, s₀ + δ, h_a_pos, by linarith, h_b_lt, hχ_supp⟩
    have h_sign : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), |F s - F s₀| < |F s₀| / 2 := fun s hs ↦ by
      have hlt_δ₀ : |s - s₀| < δ₀ := by
        have : δ ≤ δ₀ / 2 := min_le_left _ _
        rw [abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact hball hlt_δ₀
    rcases lt_or_gt_of_ne hne with hneg | hpos_F
    · have hF_le : ∀ s ∈ Icc (0 : ℝ) r₀, F s * χ s ≤ 0 := fun s _ ↦ by
        by_cases hs_in : s ∈ Ioo (s₀ - δ) (s₀ + δ)
        · have hlt := (abs_lt.mp (h_sign s (Ioo_subset_Icc_self hs_in))).2
          rw [abs_of_neg hneg] at hlt
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hχ_nn s)
        · rw [hχ_supp s hs_in, mul_zero]
      have hF_strict : ∀ s ∈ Icc (s₀ - δ / 2) (s₀ + δ / 2), F s * χ s ≤ F s₀ / 2 := fun s hs ↦ by
        have hs_big : s ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hlt := (abs_lt.mp (h_sign s hs_big)).2
        rw [abs_of_neg hneg] at hlt
        rw [hχ_mid s hs, mul_one]; linarith
      have hint_all : ContinuousOn (fun s ↦ F s * χ s) (Icc 0 r₀) :=
        hF.mul hχ_cd.continuous.continuousOn
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        ((hint_all.mono (Icc_subset_Icc_right (by linarith)))
          |>.intervalIntegrable_of_Icc (μ := volume)
          (by linarith))
        ((hint_all.mono (Icc_subset_Icc_left (by linarith)))
          |>.intervalIntegrable_of_Icc (μ := volume)
          (by linarith)) (b := s₀ - δ / 2)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        ((hint_all.mono (Icc_subset_Icc (by linarith) (by linarith)))
          |>.intervalIntegrable_of_Icc (μ := volume)
          (by linarith))
        ((hint_all.mono (Icc_subset_Icc (by linarith) le_rfl))
          |>.intervalIntegrable_of_Icc (μ := volume)
          (by linarith)) (a := s₀ - δ / 2) (b := s₀ + δ / 2) (c := r₀)
      have hi1 : (∫ s in (0 : ℝ)..(s₀ - δ / 2), F s * χ s) ≤ 0 := by
        simpa using intervalIntegral.integral_mono_on (by linarith)
          ((hint_all.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
            (μ := volume) (by linarith))
          intervalIntegrable_const fun s hs ↦ hF_le s ⟨hs.1, by linarith [hs.2]⟩
      have hi3 : (∫ s in (s₀ + δ / 2)..r₀, F s * χ s) ≤ 0 := by
        simpa using intervalIntegral.integral_mono_on (by linarith)
          ((hint_all.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
            (μ := volume) (by linarith))
          intervalIntegrable_const fun s hs ↦ hF_le s ⟨by linarith [hs.1], hs.2⟩
      have hi2 : (∫ s in (s₀ - δ / 2)..(s₀ + δ / 2), F s * χ s) ≤ δ * (F s₀ / 2) := by
        calc (∫ s in (s₀ - δ / 2)..(s₀ + δ / 2), F s * χ s)
            ≤ ∫ _ in (s₀ - δ / 2)..(s₀ + δ / 2), F s₀ / 2 :=
              intervalIntegral.integral_mono_on (by linarith)
                ((hint_all.mono (Icc_subset_Icc (by linarith)
                  (by linarith)))
          |>.intervalIntegrable_of_Icc (μ := volume) (by linarith))
                intervalIntegrable_const hF_strict
          _ = δ * (F s₀ / 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hneg_prod : δ * (F s₀ / 2) < 0 := mul_neg_of_pos_of_neg hδ_pos (by linarith)
      linarith
    · have hF_ge : ∀ s ∈ Icc (0 : ℝ) r₀, 0 ≤ F s * χ s := fun s _ ↦ by
        by_cases hs_in : s ∈ Ioo (s₀ - δ) (s₀ + δ)
        · have hlt := (abs_lt.mp (h_sign s (Ioo_subset_Icc_self hs_in))).1
          rw [abs_of_pos hpos_F] at hlt
          exact mul_nonneg (by linarith) (hχ_nn s)
        · rw [hχ_supp s hs_in, mul_zero]
      have hF_strict : ∀ s ∈ Icc (s₀ - δ / 2) (s₀ + δ / 2), F s₀ / 2 ≤ F s * χ s := fun s hs ↦ by
        have hs_big : s ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hlt := (abs_lt.mp (h_sign s hs_big)).1
        rw [abs_of_pos hpos_F] at hlt
        rw [hχ_mid s hs, mul_one]; linarith
      have hint_all : ContinuousOn (fun s ↦ F s * χ s) (Icc 0 r₀) :=
        hF.mul hχ_cd.continuous.continuousOn
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        ((hint_all.mono (Icc_subset_Icc_right (by linarith)))
          |>.intervalIntegrable_of_Icc (μ := volume)
          (by linarith))
        ((hint_all.mono (Icc_subset_Icc_left (by linarith)))
          |>.intervalIntegrable_of_Icc (μ := volume)
          (by linarith)) (b := s₀ - δ / 2)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        ((hint_all.mono (Icc_subset_Icc (by linarith) (by linarith)))
          |>.intervalIntegrable_of_Icc (μ := volume)
          (by linarith))
        ((hint_all.mono (Icc_subset_Icc (by linarith) le_rfl))
          |>.intervalIntegrable_of_Icc (μ := volume)
          (by linarith)) (a := s₀ - δ / 2) (b := s₀ + δ / 2) (c := r₀)
      have hi1 : 0 ≤ ∫ s in (0 : ℝ)..(s₀ - δ / 2), F s * χ s :=
        intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
          hF_ge s ⟨hs.1, by linarith [hs.2]⟩
      have hi3 : 0 ≤ ∫ s in (s₀ + δ / 2)..r₀, F s * χ s :=
        intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
          hF_ge s ⟨by linarith [hs.1], hs.2⟩
      have hi2 : δ * (F s₀ / 2) ≤ ∫ s in (s₀ - δ / 2)..(s₀ + δ / 2), F s * χ s := by
        calc δ * (F s₀ / 2)
            = ∫ _ in (s₀ - δ / 2)..(s₀ + δ / 2), F s₀ / 2 := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ s in (s₀ - δ / 2)..(s₀ + δ / 2), F s * χ s :=
              intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                ((hint_all.mono (Icc_subset_Icc (by linarith)
                  (by linarith)))
          |>.intervalIntegrable_of_Icc (μ := volume) (by linarith)) hF_strict
      have hpos_prod : 0 < δ * (F s₀ / 2) := mul_pos hδ_pos (half_pos hpos_F)
      linarith
  -- Extend from `Ioo 0 r₀` to `Icc 0 r₀` by continuity
  have hclosed : IsClosed {s ∈ Icc (0 : ℝ) r₀ | F s = 0} :=
    hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub : closure (Ioo (0 : ℝ) r₀) ⊆ {s ∈ Icc (0 : ℝ) r₀ | F s = 0} :=
    closure_minimal (fun s hs ↦ ⟨Ioo_subset_Icc_self hs, hIoo s hs⟩) hclosed
  rw [closure_Ioo hr₀.ne] at hsub
  exact fun s hs ↦ (hsub hs).2

/-- 1D Cauchy--Schwarz for conformal arc length vs conformal energy on $[0, r_0]$:
$$\left(\int_0^{r_0} e^{g(s)} \sqrt{a(s)^2 + b(s)^2}\,ds\right)^2 \le
  r_0 \int_0^{r_0} e^{2 g(s)} (a(s)^2 + b(s)^2)\,ds.$$ -/
theorem sq_integral_le_mul_integral_sq {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 r₀)) :
    (∫ s in (0 : ℝ)..r₀, h s) ^ 2 ≤ r₀ * ∫ s in (0 : ℝ)..r₀, h s ^ 2 := by
  set M := ∫ s in (0 : ℝ)..r₀, h s
  rcases hr₀.eq_or_lt with rfl | hr₀_pos
  · simp [M]
  · have hnn : 0 ≤ ∫ s in (0 : ℝ)..r₀, (h s - M / r₀) ^ 2 :=
      intervalIntegral.integral_nonneg hr₀ fun _ _ ↦ sq_nonneg _
    have hexp : (∫ s in (0 : ℝ)..r₀, (h s - M / r₀) ^ 2) =
        (∫ s in (0 : ℝ)..r₀, h s ^ 2) - 2 * (M / r₀) * M + r₀ * (M / r₀) ^ 2 := by
      have hi_sq : IntervalIntegrable (fun s ↦ h s ^ 2) volume 0 r₀ :=
        (hh.pow 2).intervalIntegrable_of_Icc hr₀
      have hi_lin : IntervalIntegrable (fun s ↦ 2 * (M / r₀) * h s) volume 0 r₀ :=
        (continuousOn_const.mul hh).intervalIntegrable_of_Icc hr₀
      have h1 : (∫ s in (0 : ℝ)..r₀, (h s - M / r₀) ^ 2) =
          ∫ s in (0 : ℝ)..r₀, ((h s ^ 2 - 2 * (M / r₀) * h s) + (M / r₀) ^ 2) :=
        intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [h1, intervalIntegral.integral_add (hi_sq.sub hi_lin) intervalIntegrable_const,
        intervalIntegral.integral_sub hi_sq hi_lin,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [M]; ring
    have hmul : 0 ≤ r₀ * ((∫ s in (0 : ℝ)..r₀, h s ^ 2) -
        2 * (M / r₀) * M + r₀ * (M / r₀) ^ 2) := mul_nonneg hr₀ (hexp ▸ hnn)
    have hid : r₀ * ((∫ s in (0 : ℝ)..r₀, h s ^ 2) - 2 * (M / r₀) * M + r₀ * (M / r₀) ^ 2) =
        r₀ * (∫ s in (0 : ℝ)..r₀, h s ^ 2) - M ^ 2 := by
      field_simp [hr₀_pos.ne']; ring
    linarith

/-- Second-derivative test at $t = 0$: if $g : \mathbb{R} \to \mathbb{R}$ has a local maximum at
$0$, `HasDerivAt g g' 0`, and `HasDerivAt (deriv g) g'' 0`, then $g' = 0$ and $g'' \le 0$. -/
theorem first_and_second_deriv_of_isLocalMax_zero {g : ℝ → ℝ} {g' g'' : ℝ}
    (hmax : IsLocalMax g 0) (hd1 : HasDerivAt g g' 0) (hd2 : HasDerivAt (deriv g) g'' 0) :
    g' = 0 ∧ g'' ≤ 0 := by
  have hg' : g' = 0 := hmax.hasDerivAt_eq_zero hd1
  refine ⟨hg', ?_⟩
  by_contra hpos
  push Not at hpos
  have hd_zero : deriv g 0 = 0 := hd1.deriv.trans hg'
  obtain ⟨δ₁, hδ₁, hmax_ball⟩ := Metric.eventually_nhds_iff.mp hmax
  have hslope := Metric.tendsto_nhds.mp hd2.tendsto_slope_zero (g'' / 2) (half_pos hpos)
  obtain ⟨δ₂, hδ₂, hsl⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslope)
  set δ := min (δ₁ / 2) (δ₂ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hderiv_pos : ∀ t ∈ Ioo (0 : ℝ) δ, 0 < deriv g t := fun t ht ↦ by
    have ht_ne : t ∈ ({0} : Set ℝ)ᶜ := by simp [ht.1.ne']
    have ht_dist : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_right _ _).trans (half_le_self hδ₂.le))
    have h1 := hsl ht_dist ht_ne
    rw [zero_add, hd_zero, sub_zero, smul_eq_mul, inv_mul_eq_div, Real.dist_eq] at h1
    have h2 := (abs_lt.mp h1).1
    have h3 : g'' / 2 < deriv g t / t := by linarith
    exact (div_pos_iff_of_pos_right ht.1).mp (lt_trans (half_pos hpos) h3)
  have hdiff_on : DifferentiableOn ℝ g (Icc 0 (δ / 2)) := by
    intro t ht
    have hmem : t ∈ Metric.ball (0 : ℝ) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have : δ ≤ δ₂ / 2 := min_le_right _ _
      linarith [ht.2]
    by_cases ht0 : t = 0
    · subst ht0; exact hd1.differentiableAt.differentiableWithinAt
    · have hne : deriv g t ≠ 0 := (hderiv_pos t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
        by linarith [ht.2]⟩).ne'
      exact (differentiableAt_of_deriv_ne_zero hne).differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g (half_pos hδ) hdiff_on.continuousOn
    (hdiff_on.mono Ioo_subset_Icc_self)
  have hc_pos := hderiv_pos c ⟨hc.1, by linarith [hc.2]⟩
  rw [hmv, sub_zero] at hc_pos
  have hgt : g 0 < g (δ / 2) := by
    have := (div_pos_iff_of_pos_right (half_pos hδ)).mp hc_pos
    linarith
  have hle : g (δ / 2) ≤ g 0 := hmax_ball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    have : δ ≤ δ₁ / 2 := min_le_left _ _
    linarith)
  linarith

/-- **Euler--Lagrange ODEs for a smooth unit-speed distance-minimizing curve** on $[0, r_0]$:
$(e^{2\gamma(\sigma(s))} z'(s))' = \gamma_z(\sigma(s))$ and
$(e^{2\gamma(\sigma(s))} \rho'(s))' = \gamma_\rho(\sigma(s))$. -/
theorem eulerLagrange_of_minimizing_unit_speed
    (bh : PeriodicStationaryAxisymmetricBlackHole)
    {γ_hat : ℝ × ℝ → ℝ} (hγ_smooth : ContDiff ℝ ∞ γ_hat)
    {U₁ : Set (ℝ × ℝ)} (hU₁_open : IsOpen U₁) (hU₁_pos : ∀ p ∈ U₁, 0 < p.2)
    (hγ_eq : ∀ p ∈ U₁, γ_hat p = bh.gamma p.1 p.2)
    {d : ℝ × ℝ → ℝ}
    (hd_len : ∀ (c : ℝ → ℝ × ℝ), ContDiff ℝ 1 c →
      ∀ {r₀ : ℝ}, 0 ≤ r₀ → d (c 0) = 0 →
        d (c r₀) ≤ ∫ s in (0 : ℝ)..r₀, exp (γ_hat (c s)) *
          Real.sqrt (deriv (Prod.fst ∘ c) s ^ 2 + deriv (Prod.snd ∘ c) s ^ 2))
    {r₀ : ℝ} (hr₀ : 0 < r₀) {σ : ℝ → ℝ × ℝ} (hσ_smooth : ContDiff ℝ ∞ σ)
    (hσ_in : ∀ s ∈ Icc (0 : ℝ) r₀, σ s ∈ U₁)
    (hσ_d0 : d (σ 0) = 0) (hσ_dr0 : d (σ r₀) = r₀)
    (hσ_unit : ∀ s, exp (2 * γ_hat (σ s)) *
      (deriv (Prod.fst ∘ σ) s ^ 2 + deriv (Prod.snd ∘ σ) s ^ 2) = 1) :
    ∀ s ∈ Icc (0 : ℝ) r₀,
      deriv (deriv (Prod.fst ∘ σ)) s =
        exp (-2 * bh.gamma (σ s).1 (σ s).2) * partialZ bh.gamma (σ s).1 (σ s).2 -
          2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv (Prod.fst ∘ σ) s +
            partialR bh.gamma (σ s).1 (σ s).2 * deriv (Prod.snd ∘ σ) s) *
              deriv (Prod.fst ∘ σ) s ∧
      deriv (deriv (Prod.snd ∘ σ)) s =
        exp (-2 * bh.gamma (σ s).1 (σ s).2) * partialR bh.gamma (σ s).1 (σ s).2 -
          2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv (Prod.fst ∘ σ) s +
            partialR bh.gamma (σ s).1 (σ s).2 * deriv (Prod.snd ∘ σ) s) *
              deriv (Prod.snd ∘ σ) s := by
  let zf := Prod.fst ∘ σ
  let rf := Prod.snd ∘ σ
  have hzf_cd : ContDiff ℝ ∞ zf := contDiff_fst.comp hσ_smooth
  have hrf_cd : ContDiff ℝ ∞ rf := contDiff_snd.comp hσ_smooth
  -- Prove `(exp (2 * γ_hat (σ s)) * zf' s)' = fderiv ℝ γ_hat (σ s) (1, 0)` on `[0, r₀]`
  have hEL_vec : ∀ (w : ℝ × ℝ), ∀ s ∈ Icc (0 : ℝ) r₀,
      deriv (fun t ↦ exp (2 * γ_hat (σ t)) *
        (deriv zf t * w.1 + deriv rf t * w.2)) s -
      fderiv ℝ γ_hat (σ s) w = 0 := fun w ↦ by
    let P : ℝ → ℝ := fun t ↦ exp (2 * γ_hat (σ t)) * (deriv zf t * w.1 + deriv rf t * w.2)
    have hP_cd : ContDiff ℝ ∞ P :=
      (Real.contDiff_exp.comp (contDiff_const.mul (hγ_smooth.comp hσ_smooth))).mul
        (((contDiff_deriv_infty hzf_cd).mul contDiff_const).add
          ((contDiff_deriv_infty hrf_cd).mul contDiff_const))
    have hF_cont : ContinuousOn (fun s ↦ deriv P s - fderiv ℝ γ_hat (σ s) w) (Icc 0 r₀) := by
      have hc1 : ContinuousOn (deriv P) (Icc 0 r₀) :=
        (hP_cd.continuous_deriv (by simp)).continuousOn
      have hc2 : ContinuousOn (fun s ↦ fderiv ℝ γ_hat (σ s) w) (Icc 0 r₀) :=
        (((hγ_smooth.contDiff_fderiv_apply (m := ∞) (by simp)).comp
          (hσ_smooth.prodMk contDiff_const)).continuous).continuousOn
      exact hc1.sub hc2
    refine eq_zero_on_Icc_of_integral_bump_eq_zero hr₀ hF_cont fun χ hχ_cd _ _ hsupp ↦ ?_
    obtain ⟨a, b, ha_pos, hab, hb_lt, hχ_zero⟩ := hsupp
    have hχ0 : χ 0 = 0 := hχ_zero 0 (fun h ↦ by linarith [h.1])
    have hχr0 : χ r₀ = 0 := hχ_zero r₀ (fun h ↦ by linarith [h.2])
    let c_eps : ℝ → ℝ → ℝ × ℝ := fun ε s ↦ (zf s + ε * χ s * w.1, rf s + ε * χ s * w.2)
    let E_eps : ℝ → ℝ := fun ε ↦
      ∫ s in (0 : ℝ)..r₀, (1 / 2 : ℝ) * exp (2 * γ_hat (c_eps ε s)) *
        ((deriv zf s + ε * deriv χ s * w.1) ^ 2 + (deriv rf s + ε * deriv χ s * w.2) ^ 2)
    have hE0 : E_eps 0 = r₀ / 2 := by
      dsimp only [E_eps, c_eps]
      simp only [zero_mul, add_zero]
      have hcongr : (∫ s in (0 : ℝ)..r₀, (1 / 2 : ℝ) * exp (2 * γ_hat (zf s, rf s)) *
          (deriv zf s ^ 2 + deriv rf s ^ 2)) = ∫ _ in (0 : ℝ)..r₀, (1 / 2 : ℝ) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hu := hσ_unit s
        have hpair : (zf s, rf s) = σ s := Prod.ext rfl rfl
        rw [hpair]; linarith
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hE_ge : ∀ ε : ℝ, E_eps 0 ≤ E_eps ε := fun ε ↦ by
      have hc_cd : ContDiff ℝ 1 (c_eps ε) :=
        (((hzf_cd.add ((contDiff_const.mul hχ_cd).mul contDiff_const)).prodMk
          (hrf_cd.add ((contDiff_const.mul hχ_cd).mul contDiff_const)))).of_le (by simp)
      have hc0 : c_eps ε 0 = σ 0 := by simp [c_eps, hχ0, zf, rf]
      have hcr0 : c_eps ε r₀ = σ r₀ := by simp [c_eps, hχr0, zf, rf]
      have hd1 : ∀ s, deriv (Prod.fst ∘ c_eps ε) s = deriv zf s + ε * deriv χ s * w.1 := fun s ↦ by
        have hd : HasDerivAt (fun t ↦ zf t + ε * χ t * w.1)
            (deriv zf s + ε * deriv χ s * w.1) s :=
          ((hzf_cd.differentiable (by simp) s).hasDerivAt.fun_add
            (((hχ_cd.differentiable (by simp) s).hasDerivAt.const_mul ε).mul_const
              w.1)).congr_deriv (by ring)
        exact hd.deriv
      have hd2 : ∀ s, deriv (Prod.snd ∘ c_eps ε) s = deriv rf s + ε * deriv χ s * w.2 := fun s ↦ by
        have hd : HasDerivAt (fun t ↦ rf t + ε * χ t * w.2)
            (deriv rf s + ε * deriv χ s * w.2) s :=
          ((hrf_cd.differentiable (by simp) s).hasDerivAt.fun_add
            (((hχ_cd.differentiable (by simp) s).hasDerivAt.const_mul ε).mul_const
              w.2)).congr_deriv (by ring)
        exact hd.deriv
      have hlen_le := hd_len (c_eps ε) hc_cd hr₀.le (by rw [hc0, hσ_d0])
      rw [hcr0, hσ_dr0] at hlen_le
      have hcs := sq_integral_le_mul_integral_sq hr₀.le (h := fun s ↦ exp (γ_hat (c_eps ε s)) *
        Real.sqrt (deriv (Prod.fst ∘ c_eps ε) s ^ 2 + deriv (Prod.snd ∘ c_eps ε) s ^ 2)) (by
          refine (Real.continuous_exp.comp
            (hγ_smooth.continuous.comp hc_cd.continuous)).continuousOn.mul ?_
          exact (Real.continuous_sqrt.comp
            ((((contDiff_fst.comp hc_cd).continuous_deriv le_rfl).pow 2).add
              (((contDiff_snd.comp hc_cd).continuous_deriv le_rfl).pow 2))).continuousOn)
      have hr0_sq : r₀ ^ 2 ≤ (∫ s in (0 : ℝ)..r₀, exp (γ_hat (c_eps ε s)) *
          Real.sqrt (deriv (Prod.fst ∘ c_eps ε) s ^ 2 + deriv (Prod.snd ∘ c_eps ε) s ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hr₀.le hlen_le 2
      have hsq_int : (∫ s in (0 : ℝ)..r₀, (exp (γ_hat (c_eps ε s)) *
          Real.sqrt (deriv (Prod.fst ∘ c_eps ε) s ^ 2 + deriv (Prod.snd ∘ c_eps ε) s ^ 2)) ^ 2) =
          2 * E_eps ε := by
        dsimp only [E_eps]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat, hd1, hd2]
        ring
      rw [hsq_int] at hcs
      rw [hE0]
      have : r₀ ^ 2 ≤ r₀ * (2 * E_eps ε) := hr0_sq.trans hcs
      nlinarith
    -- Differentiate `E_eps` at `ε = 0` using `hasDerivAt_intervalIntegral_of_dominated`
    let G : ℝ → ℝ → ℝ := fun ε s ↦ (1 / 2 : ℝ) * exp (2 * γ_hat (c_eps ε s)) *
      ((deriv zf s + ε * deriv χ s * w.1) ^ 2 + (deriv rf s + ε * deriv χ s * w.2) ^ 2)
    let G' : ℝ → ℝ → ℝ := fun ε s ↦
      exp (2 * γ_hat (c_eps ε s)) *
        (fderiv ℝ γ_hat (c_eps ε s) (χ s * w.1, χ s * w.2) *
          ((deriv zf s + ε * deriv χ s * w.1) ^ 2 + (deriv rf s + ε * deriv χ s * w.2) ^ 2) +
        ((deriv zf s + ε * deriv χ s * w.1) * (deriv χ s * w.1) +
          (deriv rf s + ε * deriv χ s * w.2) * (deriv χ s * w.2)))
    have hG_smooth : ContDiff ℝ ∞ (Function.uncurry G) := by
      have hc_u : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ c_eps p.1 p.2) :=
        ((hzf_cd.comp contDiff_snd).add
          ((contDiff_fst.mul (hχ_cd.comp contDiff_snd)).mul contDiff_const)).prodMk
        ((hrf_cd.comp contDiff_snd).add
          ((contDiff_fst.mul (hχ_cd.comp contDiff_snd)).mul contDiff_const))
      have hd_zf : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv zf p.2) :=
        (contDiff_deriv_infty hzf_cd).comp contDiff_snd
      have hd_rf : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv rf p.2) :=
        (contDiff_deriv_infty hrf_cd).comp contDiff_snd
      have hd_χ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv χ p.2) :=
        (contDiff_deriv_infty hχ_cd).comp contDiff_snd
      exact (contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul (hγ_smooth.comp hc_u)))).mul
        (((hd_zf.add ((contDiff_fst.mul hd_χ).mul contDiff_const)).pow 2).add
          ((hd_rf.add ((contDiff_fst.mul hd_χ).mul contDiff_const)).pow 2))
    have hG'_cont : Continuous (Function.uncurry G') := by
      have hc_u : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ c_eps p.1 p.2) :=
        ((hzf_cd.comp contDiff_snd).add
          ((contDiff_fst.mul (hχ_cd.comp contDiff_snd)).mul contDiff_const)).prodMk
        ((hrf_cd.comp contDiff_snd).add
          ((contDiff_fst.mul (hχ_cd.comp contDiff_snd)).mul contDiff_const))
      have hd_zf : Continuous (fun p : ℝ × ℝ ↦ deriv zf p.2) :=
        (hzf_cd.continuous_deriv (by simp)).comp continuous_snd
      have hd_rf : Continuous (fun p : ℝ × ℝ ↦ deriv rf p.2) :=
        (hrf_cd.continuous_deriv (by simp)).comp continuous_snd
      have hd_χ : Continuous (fun p : ℝ × ℝ ↦ deriv χ p.2) :=
        (hχ_cd.continuous_deriv (by simp)).comp continuous_snd
      have hfd : Continuous (fun p : ℝ × ℝ ↦
          fderiv ℝ γ_hat (c_eps p.1 p.2) (χ p.2 * w.1, χ p.2 * w.2)) :=
        ((hγ_smooth.contDiff_fderiv_apply (m := ∞) (by simp)).comp
          (hc_u.prodMk (((hχ_cd.comp contDiff_snd).mul contDiff_const).prodMk
            ((hχ_cd.comp contDiff_snd).mul contDiff_const)))).continuous
      exact (Real.continuous_exp.comp (continuous_const.mul
        (hγ_smooth.continuous.comp hc_u.continuous))).mul
        ((hfd.mul (((hd_zf.add ((continuous_fst.mul hd_χ).mul continuous_const)).pow 2).add
          ((hd_rf.add ((continuous_fst.mul hd_χ).mul continuous_const)).pow 2))).add
        (((hd_zf.add ((continuous_fst.mul hd_χ).mul continuous_const)).mul
            (hd_χ.mul continuous_const)).add
          ((hd_rf.add ((continuous_fst.mul hd_χ).mul continuous_const)).mul
            (hd_χ.mul continuous_const))))
    obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := 0) (b := r₀)) |>.exists_isMaxOn
        (nonempty_Icc.mpr (by norm_num) |>.prod (nonempty_Icc.mpr hr₀.le))
        hG'_cont.norm.continuousOn
    let C_bd := ‖Function.uncurry G' p_max‖
    have hG_diff : ∀ s ∈ Ioc (0 : ℝ) r₀, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt (fun x ↦ G x s) (G' ε s) ε := fun s _ ε _ ↦ by
      have hc_d : HasDerivAt (fun x ↦ c_eps x s) (χ s * w.1, χ s * w.2) ε :=
        HasDerivAt.prodMk
          (((hasDerivAt_const ε (zf s)).fun_add
            (((hasDerivAt_id ε).mul_const (χ s)).mul_const w.1)).congr_deriv (by ring))
          (((hasDerivAt_const ε (rf s)).fun_add
            (((hasDerivAt_id ε).mul_const (χ s)).mul_const w.2)).congr_deriv (by ring))
      have hg_d : HasDerivAt (fun x ↦ 2 * γ_hat (c_eps x s))
          (2 * fderiv ℝ γ_hat (c_eps ε s) (χ s * w.1, χ s * w.2)) ε :=
        ((hγ_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt ε hc_d).const_mul 2
      have hexp_d := hg_d.exp
      have hq1 : HasDerivAt (fun x ↦ (deriv zf s + x * deriv χ s * w.1) ^ 2)
          (2 * (deriv zf s + ε * deriv χ s * w.1) * (deriv χ s * w.1)) ε := by
        have hlin : HasDerivAt (fun x ↦ deriv zf s + x * deriv χ s * w.1) (deriv χ s * w.1) ε :=
          ((hasDerivAt_const ε (deriv zf s)).fun_add
            (((hasDerivAt_id ε).mul_const (deriv χ s)).mul_const w.1)).congr_deriv (by ring)
        exact (hlin.pow 2).congr_deriv (by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
      have hq2 : HasDerivAt (fun x ↦ (deriv rf s + x * deriv χ s * w.2) ^ 2)
          (2 * (deriv rf s + ε * deriv χ s * w.2) * (deriv χ s * w.2)) ε := by
        have hlin : HasDerivAt (fun x ↦ deriv rf s + x * deriv χ s * w.2) (deriv χ s * w.2) ε :=
          ((hasDerivAt_const ε (deriv rf s)).fun_add
            (((hasDerivAt_id ε).mul_const (deriv χ s)).mul_const w.2)).congr_deriv (by ring)
        exact (hlin.pow 2).congr_deriv (by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
      exact ((hexp_d.const_mul (1 / 2 : ℝ)).fun_mul (hq1.fun_add hq2)).congr_deriv (by
        dsimp only [G']; ring)
    have hd_E : HasDerivAt E_eps (∫ s in (0 : ℝ)..r₀, G' 0 s) 0 := by
      have heq : (fun ε ↦ ∫ s in (0 : ℝ)..r₀, G ε s) =
          fun ε ↦ ∫ s, G ε s ∂(volume.restrict (Ioc 0 r₀)) :=
        funext fun _ ↦ intervalIntegral.integral_of_le hr₀.le
      change HasDerivAt (fun ε ↦ ∫ s in (0 : ℝ)..r₀, G ε s) _ 0
      rw [heq, intervalIntegral.integral_of_le hr₀.le]
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C_bd)
        (Metric.ball_mem_nhds 0 zero_lt_one)
        (Eventually.of_forall fun ε ↦
          (hG_smooth.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (((hG_smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
          |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (by
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Eventually.of_forall fun s hs ε hε ↦ ?_
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
          exact hp_max (show (ε, s) ∈ Icc (-1) 1 ×ˢ Icc 0 r₀ from
            ⟨⟨hε.1.le, hε.2.le⟩, hs.1.le, hs.2⟩))
        (integrableOn_const measure_Ioc_lt_top.ne)
        (by
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall hG_diff)).2
    have hmin_loc : IsLocalMin E_eps 0 := Eventually.of_forall hE_ge
    have hzero_int : (∫ s in (0 : ℝ)..r₀, G' 0 s) = 0 := hmin_loc.hasDerivAt_eq_zero hd_E
    -- Integrate `P * χ'` by parts: `(P * χ)' = P' * χ + P * χ'`
    have hG'0_eq : ∀ s, G' 0 s = fderiv ℝ γ_hat (σ s) w * χ s + P s * deriv χ s := fun s ↦ by
      dsimp only [G', P, c_eps]
      simp only [zero_mul, add_zero]
      have hpair : (zf s, rf s) = σ s := Prod.ext rfl rfl
      rw [hpair]
      have hsmul : (χ s * w.1, χ s * w.2) = χ s • w := rfl
      rw [hsmul, ContinuousLinearMap.map_smul, smul_eq_mul]
      have hu := hσ_unit s
      have hexp_ne : exp (2 * γ_hat (σ s)) ≠ 0 := (exp_pos _).ne'
      have hsq_eq : deriv zf s ^ 2 + deriv rf s ^ 2 = (exp (2 * γ_hat (σ s)))⁻¹ := by
        field_simp [hexp_ne]; linarith
      rw [hsq_eq]
      field_simp [hexp_ne]
    have hftc_Pχ : (∫ s in (0 : ℝ)..r₀, (deriv P s * χ s + P s * deriv χ s)) = 0 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) r₀,
          HasDerivAt (fun t ↦ P t * χ t) (deriv P s * χ s + P s * deriv χ s) s := fun s _ ↦
        (hP_cd.differentiable (by simp) s).hasDerivAt.mul
          (hχ_cd.differentiable (by simp) s).hasDerivAt
      have hint : IntervalIntegrable (fun s ↦ deriv P s * χ s + P s * deriv χ s) volume 0 r₀ :=
        (((hP_cd.continuous_deriv (by simp)).mul hχ_cd.continuous).add
          (hP_cd.continuous.mul (hχ_cd.continuous_deriv (by simp)))).continuousOn
            |>.intervalIntegrable_of_Icc hr₀.le
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hχ0, hχr0, mul_zero, mul_zero,
        sub_self]
    have hdiff : (∫ s in (0 : ℝ)..r₀, (deriv P s - fderiv ℝ γ_hat (σ s) w) * χ s) =
        (∫ s in (0 : ℝ)..r₀, (deriv P s * χ s + P s * deriv χ s)) -
          (∫ s in (0 : ℝ)..r₀, G' 0 s) := by
      have hi1 : IntervalIntegrable (fun s ↦ deriv P s * χ s + P s * deriv χ s) volume 0 r₀ :=
        (((hP_cd.continuous_deriv (by simp)).mul hχ_cd.continuous).add
          (hP_cd.continuous.mul (hχ_cd.continuous_deriv (by simp)))).continuousOn
            |>.intervalIntegrable_of_Icc hr₀.le
      have hi2 : IntervalIntegrable (fun s ↦ G' 0 s) volume 0 r₀ :=
        ((hG'_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
          |>.intervalIntegrable_of_Icc hr₀.le
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hG'0_eq s]; ring
    rw [hdiff, hftc_Pχ, hzero_int, sub_zero]
  -- Evaluate `hEL_vec` at `w = (1, 0)` and `w = (0, 1)` on `s ∈ [0, r₀]`
  intro s hs
  have hs_U₁ : σ s ∈ U₁ := hσ_in s hs
  have hs_ρ : 0 < (σ s).2 := hU₁_pos (σ s) hs_U₁
  have hγ_ev : γ_hat =ᶠ[𝓝 (σ s)] Function.uncurry bh.gamma := by
    filter_upwards [hU₁_open.mem_nhds hs_U₁] with p hp
    exact hγ_eq p hp
  have hfd_eq : fderiv ℝ γ_hat (σ s) = fderiv ℝ (Function.uncurry bh.gamma) (σ s) :=
    hγ_ev.fderiv_eq
  have hfd_10 : fderiv ℝ γ_hat (σ s) (1, 0) = partialZ bh.gamma (σ s).1 (σ s).2 := by
    rw [hfd_eq, ← partialZ_eq_fderiv_of_contDiffOn bh.gamma_smooth hs_ρ]
  have hfd_01 : fderiv ℝ γ_hat (σ s) (0, 1) = partialR bh.gamma (σ s).1 (σ s).2 := by
    rw [hfd_eq, ← partialR_eq_fderiv_of_contDiffOn bh.gamma_smooth hs_ρ]
  have hγ_s : γ_hat (σ s) = bh.gamma (σ s).1 (σ s).2 := hγ_eq (σ s) hs_U₁
  have hd_g_σ : HasDerivAt (fun t ↦ 2 * γ_hat (σ t))
      (2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv zf s +
        partialR bh.gamma (σ s).1 (σ s).2 * deriv rf s)) s := by
    have hd_σ : HasDerivAt σ (deriv zf s, deriv rf s) s :=
      HasDerivAt.prodMk ((hzf_cd.differentiable (by simp) s).hasDerivAt)
        ((hrf_cd.differentiable (by simp) s).hasDerivAt)
    have h1 := ((hγ_smooth.differentiable (by simp) (σ s)).hasFDerivAt.comp_hasDerivAt s
      hd_σ).const_mul 2
    refine h1.congr_deriv ?_
    have hdecomp : (deriv zf s, deriv rf s) =
        deriv zf s • ((1, 0) : ℝ × ℝ) + deriv rf s • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfd_10, hfd_01]
    ring
  have hexp_ne : exp (2 * bh.gamma (σ s).1 (σ s).2) ≠ 0 := (exp_pos _).ne'
  constructor
  · have h1 := sub_eq_zero.mp (hEL_vec (1, 0) s hs)
    simp only [mul_one, mul_zero, add_zero] at h1
    have hd_prod := (hd_g_σ.exp.fun_mul
      ((contDiff_deriv_infty hzf_cd).differentiable (by simp) s).hasDerivAt).deriv
    rw [hd_prod, hfd_10, hγ_s] at h1
    have h2 : exp (2 * bh.gamma (σ s).1 (σ s).2) * deriv (deriv zf) s =
        partialZ bh.gamma (σ s).1 (σ s).2 -
          exp (2 * bh.gamma (σ s).1 (σ s).2) *
            (2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv zf s +
              partialR bh.gamma (σ s).1 (σ s).2 * deriv rf s)) * deriv zf s := by linarith
    calc deriv (deriv zf) s
        = (exp (2 * bh.gamma (σ s).1 (σ s).2))⁻¹ *
            (exp (2 * bh.gamma (σ s).1 (σ s).2) * deriv (deriv zf) s) := by
            field_simp [hexp_ne]
      _ = exp (-2 * bh.gamma (σ s).1 (σ s).2) * partialZ bh.gamma (σ s).1 (σ s).2 -
            2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv zf s +
              partialR bh.gamma (σ s).1 (σ s).2 * deriv rf s) * deriv zf s := by
            rw [h2]; field_simp [hexp_ne]; rw [Real.exp_neg]; field_simp [hexp_ne]
  · have h1 := sub_eq_zero.mp (hEL_vec (0, 1) s hs)
    simp only [mul_zero, zero_add, mul_one] at h1
    have hd_prod := (hd_g_σ.exp.fun_mul
      ((contDiff_deriv_infty hrf_cd).differentiable (by simp) s).hasDerivAt).deriv
    rw [hd_prod, hfd_01, hγ_s] at h1
    have h2 : exp (2 * bh.gamma (σ s).1 (σ s).2) * deriv (deriv rf) s =
        partialR bh.gamma (σ s).1 (σ s).2 -
          exp (2 * bh.gamma (σ s).1 (σ s).2) *
            (2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv zf s +
              partialR bh.gamma (σ s).1 (σ s).2 * deriv rf s)) * deriv rf s := by linarith
    calc deriv (deriv rf) s
        = (exp (2 * bh.gamma (σ s).1 (σ s).2))⁻¹ *
            (exp (2 * bh.gamma (σ s).1 (σ s).2) * deriv (deriv rf) s) := by
            field_simp [hexp_ne]
      _ = exp (-2 * bh.gamma (σ s).1 (σ s).2) * partialR bh.gamma (σ s).1 (σ s).2 -
            2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv zf s +
              partialR bh.gamma (σ s).1 (σ s).2 * deriv rf s) * deriv rf s := by
            rw [h2]; field_simp [hexp_ne]; rw [Real.exp_neg]; field_simp [hexp_ne]

/-- Second derivative along a $C^2$ plane curve $\gamma : \mathbb{R} \to \mathbb{R}^2$
at $t = 0$ for a function $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ smooth on
$\mathbb{R} \times (0, \infty)$. -/
theorem hasDerivAt_first_and_second_along_curve
    {ψ : ℝ → ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (univ ×ˢ Ioi 0))
    {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 2 γ) (hρ0 : 0 < (γ 0).2) :
    let x₀ := (γ 0).1
    let y₀ := (γ 0).2
    let vx := deriv (Prod.fst ∘ γ) 0
    let vy := deriv (Prod.snd ∘ γ) 0
    let ax := deriv (deriv (Prod.fst ∘ γ)) 0
    let ay := deriv (deriv (Prod.snd ∘ γ)) 0
    HasDerivAt (fun t ↦ ψ (γ t).1 (γ t).2)
      (partialZ ψ x₀ y₀ * vx + partialR ψ x₀ y₀ * vy) 0 ∧
    HasDerivAt (deriv (fun t ↦ ψ (γ t).1 (γ t).2))
      (partialZZ ψ x₀ y₀ * vx ^ 2 + 2 * partialZR ψ x₀ y₀ * vx * vy +
        partialRR ψ x₀ y₀ * vy ^ 2 + partialZ ψ x₀ y₀ * ax + partialR ψ x₀ y₀ * ay) 0 := by
  intro x₀ y₀ vx vy ax ay
  have hopen_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (γ t).2 :=
    (contDiff_snd.comp hγ).continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hρ0)
  have h1_cd : ContDiff ℝ 2 (Prod.fst ∘ γ) := contDiff_fst.comp hγ
  have h2_cd : ContDiff ℝ 2 (Prod.snd ∘ γ) := contDiff_snd.comp hγ
  have hd_t : ∀ t, 0 < (γ t).2 →
      HasDerivAt (fun s ↦ ψ (γ s).1 (γ s).2)
        (partialZ ψ (γ t).1 (γ t).2 * deriv (Prod.fst ∘ γ) t +
          partialR ψ (γ t).1 (γ t).2 * deriv (Prod.snd ∘ γ) t) t := fun t ht ↦ by
    have hca : ContDiffAt ℝ ∞ (Function.uncurry ψ) (γ t) :=
      hψ.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht⟩)
    have hd_γ : HasDerivAt γ (deriv (Prod.fst ∘ γ) t, deriv (Prod.snd ∘ γ) t) t :=
      HasDerivAt.prodMk ((h1_cd.differentiable (by norm_num) t).hasDerivAt)
        ((h2_cd.differentiable (by norm_num) t).hasDerivAt)
    have hcomp := (hca.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd_γ
    refine hcomp.congr_deriv ?_
    have hdecomp : (deriv (Prod.fst ∘ γ) t, deriv (Prod.snd ∘ γ) t) =
        deriv (Prod.fst ∘ γ) t • ((1, 0) : ℝ × ℝ) +
          deriv (Prod.snd ∘ γ) t • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← partialZ_eq_fderiv_of_contDiffOn hψ ht, ← partialR_eq_fderiv_of_contDiffOn hψ ht]
    ring
  refine ⟨hd_t 0 hρ0, ?_⟩
  have hev_d1 : deriv (fun s ↦ ψ (γ s).1 (γ s).2) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ partialZ ψ (γ t).1 (γ t).2 * deriv (Prod.fst ∘ γ) t +
        partialR ψ (γ t).1 (γ t).2 * deriv (Prod.snd ∘ γ) t := by
    filter_upwards [hopen_pos] with t ht
    exact (hd_t t ht).deriv
  have hd_γ0 : HasDerivAt γ (vx, vy) 0 :=
    HasDerivAt.prodMk ((h1_cd.differentiable (by norm_num) 0).hasDerivAt)
      ((h2_cd.differentiable (by norm_num) 0).hasDerivAt)
  have hd_pz : HasDerivAt (fun t ↦ partialZ ψ (γ t).1 (γ t).2)
      (partialZZ ψ x₀ y₀ * vx + partialZR ψ x₀ y₀ * vy) 0 := by
    have hpz_s := contDiffOn_partialZ hψ
    have hca : ContDiffAt ℝ ∞ (Function.uncurry (partialZ ψ)) (γ 0) :=
      hpz_s.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hρ0⟩)
    have hcomp := (hca.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd_γ0
    refine hcomp.congr_deriv ?_
    have hdecomp : (vx, vy) = vx • ((1, 0) : ℝ × ℝ) + vy • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← partialZ_eq_fderiv_of_contDiffOn hpz_s hρ0, ← partialR_eq_fderiv_of_contDiffOn hpz_s hρ0]
    have h1 : partialZ (partialZ ψ) x₀ y₀ = partialZZ ψ x₀ y₀ := rfl
    have h2 : partialR (partialZ ψ) x₀ y₀ = partialZR ψ x₀ y₀ := rfl
    dsimp only [x₀, y₀] at h1 h2 ⊢
    rw [h1, h2]; ring
  have hd_pr : HasDerivAt (fun t ↦ partialR ψ (γ t).1 (γ t).2)
      (partialZR ψ x₀ y₀ * vx + partialRR ψ x₀ y₀ * vy) 0 := by
    have hpr_s := contDiffOn_partialR hψ
    have hca : ContDiffAt ℝ ∞ (Function.uncurry (partialR ψ)) (γ 0) :=
      hpr_s.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hρ0⟩)
    have hcomp := (hca.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd_γ0
    refine hcomp.congr_deriv ?_
    have hdecomp : (vx, vy) = vx • ((1, 0) : ℝ × ℝ) + vy • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← partialZ_eq_fderiv_of_contDiffOn hpr_s hρ0, ← partialR_eq_fderiv_of_contDiffOn hpr_s hρ0]
    have h1 : partialZ (partialR ψ) x₀ y₀ = partialZR ψ x₀ y₀ :=
      (partialZR_eq_partialRZ_of_contDiffOn hψ hρ0).symm
    have h2 : partialR (partialR ψ) x₀ y₀ = partialRR ψ x₀ y₀ := rfl
    dsimp only [x₀, y₀] at h1 h2 ⊢
    rw [h1, h2]; ring
  have hd_vx : HasDerivAt (deriv (Prod.fst ∘ γ)) ax 0 :=
    (h1_cd.differentiable_deriv_two 0).hasDerivAt
  have hd_vy : HasDerivAt (deriv (Prod.snd ∘ γ)) ay 0 :=
    (h2_cd.differentiable_deriv_two 0).hasDerivAt
  have hd_sum := (hd_pz.fun_mul hd_vx).fun_add (hd_pr.fun_mul hd_vy)
  refine (hd_sum.congr_of_eventuallyEq hev_d1).congr_deriv ?_
  dsimp only [vx, vy, ax, ay, x₀, y₀]; ring

private theorem normal_variation_pointwise_L1_L2
    (bh : PeriodicStationaryAxisymmetricBlackHole)
    {γ_hat : ℝ × ℝ → ℝ} (hγ_smooth : ContDiff ℝ ∞ γ_hat)
    {U₁ : Set (ℝ × ℝ)} (hU₁_open : IsOpen U₁) (hU₁_pos : ∀ p ∈ U₁, 0 < p.2)
    (hγ_eq : ∀ p ∈ U₁, γ_hat p = bh.gamma p.1 p.2)
    {r₀ : ℝ} {σ : ℝ → ℝ × ℝ} (hσ_smooth : ContDiff ℝ ∞ σ)
    (hσ_in : ∀ s ∈ Icc (0 : ℝ) r₀, σ s ∈ U₁)
    (hσ_unit : ∀ s, exp (2 * γ_hat (σ s)) *
      (deriv (Prod.fst ∘ σ) s ^ 2 + deriv (Prod.snd ∘ σ) s ^ 2) = 1)
    (hσ_ode : ∀ s ∈ Icc (0 : ℝ) r₀,
      deriv (deriv (Prod.fst ∘ σ)) s =
        exp (-2 * bh.gamma (σ s).1 (σ s).2) * partialZ bh.gamma (σ s).1 (σ s).2 -
          2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv (Prod.fst ∘ σ) s +
            partialR bh.gamma (σ s).1 (σ s).2 * deriv (Prod.snd ∘ σ) s) *
              deriv (Prod.fst ∘ σ) s ∧
      deriv (deriv (Prod.snd ∘ σ)) s =
        exp (-2 * bh.gamma (σ s).1 (σ s).2) * partialR bh.gamma (σ s).1 (σ s).2 -
          2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv (Prod.fst ∘ σ) s +
            partialR bh.gamma (σ s).1 (σ s).2 * deriv (Prod.snd ∘ σ) s) *
              deriv (Prod.snd ∘ σ) s)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) r₀) :
    let zf := Prod.fst ∘ σ
    let rf := Prod.snd ∘ σ
    let φ : ℝ → ℝ := fun t ↦ t / r₀
    let B0x := -deriv (deriv zf) r₀
    let B0y := -deriv (deriv rf) r₀
    let Nx : ℝ → ℝ := fun t ↦ -deriv rf t
    let Ny : ℝ → ℝ := fun t ↦ deriv zf t
    let c_v : ℝ → ℝ → ℝ × ℝ := fun v t ↦
      (zf t + v * φ t * (-deriv rf t) + (1 / 2 : ℝ) * v ^ 2 * φ t * B0x,
       rf t + v * φ t * deriv zf t + (1 / 2 : ℝ) * v ^ 2 * φ t * B0y)
    let L_int : ℝ → ℝ → ℝ := fun v t ↦ (1 / 2 : ℝ) * exp (2 * γ_hat (c_v v t)) *
      ((deriv zf t + v * (r₀⁻¹ * Nx t + φ t * deriv Nx t) + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0x) ^ 2 +
       (deriv rf t + v * (r₀⁻¹ * Ny t + φ t * deriv Ny t) + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0y) ^ 2)
    let L1 : ℝ → ℝ → ℝ := fun v t ↦ deriv (fun w ↦ L_int w t) v
    let L2 : ℝ → ℝ → ℝ := fun v t ↦ deriv (fun w ↦ L1 w t) v
    L1 0 s = 0 ∧
      L2 0 s = r₀⁻¹ ^ 2 + φ s ^ 2 * exp (-2 * bh.gamma (σ s).1 (σ s).2) *
        (partialZZ bh.gamma (σ s).1 (σ s).2 + partialRR bh.gamma (σ s).1 (σ s).2) +
        deriv (fun t ↦ φ t * exp (2 * bh.gamma (σ t).1 (σ t).2) *
            (deriv zf t * B0x + deriv rf t * B0y) -
          φ t ^ 2 * (partialZ bh.gamma (σ t).1 (σ t).2 * deriv zf t +
            partialR bh.gamma (σ t).1 (σ t).2 * deriv rf t)) s := by
  intro zf rf φ B0x B0y Nx Ny c_v L_int L1 L2
  have hzf_cd : ContDiff ℝ ∞ zf := contDiff_fst.comp hσ_smooth
  have hrf_cd : ContDiff ℝ ∞ rf := contDiff_snd.comp hσ_smooth
  have hs_U₁ : σ s ∈ U₁ := hσ_in s hs
  have hs_ρ : 0 < (σ s).2 := hU₁_pos (σ s) hs_U₁
  have hc_v0 : c_v 0 s = σ s := by
    dsimp only [c_v]; simp only [zero_mul, zero_pow two_ne_zero, mul_zero, add_zero]; rfl
  have h_in_U1 : ∀ᶠ v in 𝓝 (0 : ℝ), c_v v s ∈ U₁ := by
    have hcont : Continuous (fun v ↦ c_v v s) := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds (hU₁_open.mem_nhds (hc_v0.symm ▸ hs_U₁))
  -- Compute 1st and 2nd v-derivatives of `γ_hat (c_v v s)` at `v = 0`
  have hc_c2 : ContDiff ℝ 2 (fun v ↦ c_v v s) := by fun_prop
  have hd_cv_v1 : ∀ v, HasDerivAt
      (fun w ↦ zf s + w * φ s * Nx s + (1 / 2 : ℝ) * w ^ 2 * φ s * B0x)
      (φ s * Nx s + v * φ s * B0x) v := fun v ↦
    (((hasDerivAt_const v (zf s)).fun_add
      (((hasDerivAt_id v).mul_const (φ s)).mul_const (Nx s))).fun_add
      ((((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).mul_const (φ s)).mul_const
        B0x)).congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hd_cv_v2 : ∀ v, HasDerivAt
      (fun w ↦ rf s + w * φ s * Ny s + (1 / 2 : ℝ) * w ^ 2 * φ s * B0y)
      (φ s * Ny s + v * φ s * B0y) v := fun v ↦
    (((hasDerivAt_const v (rf s)).fun_add
      (((hasDerivAt_id v).mul_const (φ s)).mul_const (Ny s))).fun_add
      ((((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).mul_const (φ s)).mul_const
        B0y)).congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hd_cv_1 : deriv (Prod.fst ∘ fun v ↦ c_v v s) 0 = φ s * Nx s :=
    (hd_cv_v1 0).deriv.trans (by ring)
  have hd_cv_2 : deriv (Prod.snd ∘ fun v ↦ c_v v s) 0 = φ s * Ny s :=
    (hd_cv_v2 0).deriv.trans (by ring)
  have hdd_cv_1 : deriv (deriv (Prod.fst ∘ fun v ↦ c_v v s)) 0 = φ s * B0x := by
    rw [show deriv (Prod.fst ∘ fun v ↦ c_v v s) = fun v ↦ φ s * Nx s + v * φ s * B0x from
      funext fun v ↦ (hd_cv_v1 v).deriv]
    have hd2 : HasDerivAt (fun v ↦ φ s * Nx s + v * φ s * B0x) (φ s * B0x) 0 :=
      ((hasDerivAt_const (0 : ℝ) (φ s * Nx s)).fun_add
        (((hasDerivAt_id (0 : ℝ)).mul_const (φ s)).mul_const B0x)).congr_deriv (by ring)
    exact hd2.deriv
  have hdd_cv_2 : deriv (deriv (Prod.snd ∘ fun v ↦ c_v v s)) 0 = φ s * B0y := by
    rw [show deriv (Prod.snd ∘ fun v ↦ c_v v s) = fun v ↦ φ s * Ny s + v * φ s * B0y from
      funext fun v ↦ (hd_cv_v2 v).deriv]
    have hd2 : HasDerivAt (fun v ↦ φ s * Ny s + v * φ s * B0y) (φ s * B0y) 0 :=
      ((hasDerivAt_const (0 : ℝ) (φ s * Ny s)).fun_add
        (((hasDerivAt_id (0 : ℝ)).mul_const (φ s)).mul_const B0y)).congr_deriv (by ring)
    exact hd2.deriv
  obtain ⟨hd_g1_raw, hd_g2_raw⟩ :=
    hasDerivAt_first_and_second_along_curve bh.gamma_smooth hc_c2 (hc_v0.symm ▸ hs_ρ)
  rw [hc_v0, hd_cv_1, hd_cv_2] at hd_g1_raw hd_g2_raw
  rw [hdd_cv_1, hdd_cv_2] at hd_g2_raw
  have hev_ghat : (fun v ↦ γ_hat (c_v v s)) =ᶠ[𝓝 (0 : ℝ)]
      fun v ↦ bh.gamma (c_v v s).1 (c_v v s).2 :=
    h_in_U1.mono fun v hv ↦ hγ_eq _ hv
  set g0 := bh.gamma (σ s).1 (σ s).2
  set gz := partialZ bh.gamma (σ s).1 (σ s).2
  set gr := partialR bh.gamma (σ s).1 (σ s).2
  set gzz := partialZZ bh.gamma (σ s).1 (σ s).2
  set gzr := partialZR bh.gamma (σ s).1 (σ s).2
  set grr := partialRR bh.gamma (σ s).1 (σ s).2
  set gp := gz * (φ s * Nx s) + gr * (φ s * Ny s)
  set gpp := gzz * (φ s * Nx s) ^ 2 + 2 * gzr * (φ s * Nx s) * (φ s * Ny s) +
    grr * (φ s * Ny s) ^ 2 + gz * (φ s * B0x) + gr * (φ s * B0y)
  set Wx' := r₀⁻¹ * Nx s + φ s * deriv Nx s
  set Wy' := r₀⁻¹ * Ny s + φ s * deriv Ny s
  -- Compute `L1 0 s` and `L2 0 s` via `HasDerivAt` of `v ↦ L_int v s`
  let Qv : ℝ → ℝ := fun v ↦
    (deriv zf s + v * Wx' + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0x) ^ 2 +
    (deriv rf s + v * Wy' + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0y) ^ 2
  have hQv_d : ∀ v, HasDerivAt Qv
      (2 * (deriv zf s + v * Wx' + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0x) * (Wx' + v * r₀⁻¹ * B0x) +
       2 * (deriv rf s + v * Wy' + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0y) * (Wy' + v * r₀⁻¹ * B0y))
      v := fun v ↦ by
    have h1 : HasDerivAt (fun w ↦ deriv zf s + w * Wx' + (1 / 2 : ℝ) * w ^ 2 * r₀⁻¹ * B0x)
        (Wx' + v * r₀⁻¹ * B0x) v :=
      (((hasDerivAt_const v (deriv zf s)).fun_add
        ((hasDerivAt_id v).mul_const Wx')).fun_add
        ((((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).mul_const r₀⁻¹).mul_const
          B0x)).congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    have h2 : HasDerivAt (fun w ↦ deriv rf s + w * Wy' + (1 / 2 : ℝ) * w ^ 2 * r₀⁻¹ * B0y)
        (Wy' + v * r₀⁻¹ * B0y) v :=
      (((hasDerivAt_const v (deriv rf s)).fun_add
        ((hasDerivAt_id v).mul_const Wy')).fun_add
        ((((hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)).mul_const r₀⁻¹).mul_const
          B0y)).congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    exact ((h1.pow 2).fun_add (h2.pow 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have hQv0 : Qv 0 = exp (-2 * g0) := by
    dsimp only [Qv]
    simp only [zero_mul, zero_pow two_ne_zero, mul_zero, add_zero]
    have hu := hσ_unit s
    rw [hγ_eq (σ s) hs_U₁] at hu
    have : exp (2 * g0) * exp (-2 * g0) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith
  have hQv'_0 : HasDerivAt Qv (2 * (deriv zf s * Wx' + deriv rf s * Wy')) 0 :=
    (hQv_d 0).congr_deriv (by ring)
  have hQv''_0 : HasDerivAt (deriv Qv)
      (2 * (Wx' ^ 2 + Wy' ^ 2) + 2 * r₀⁻¹ * (deriv zf s * B0x + deriv rf s * B0y)) 0 := by
    have hdeq : deriv Qv = fun v ↦
        2 * (deriv zf s + v * Wx' + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0x) * (Wx' + v * r₀⁻¹ * B0x) +
        2 * (deriv rf s + v * Wy' + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0y) * (Wy' + v * r₀⁻¹ * B0y) :=
      funext fun v ↦ (hQv_d v).deriv
    rw [hdeq]
    have ha1 : HasDerivAt (fun v ↦ 2 * (deriv zf s + v * Wx' + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0x))
        (2 * Wx') 0 :=
      ((((hasDerivAt_const (0 : ℝ) (deriv zf s)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const Wx')).fun_add
        ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const r₀⁻¹).mul_const
          B0x)).const_mul 2).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    have hb1 : HasDerivAt (fun v ↦ Wx' + v * r₀⁻¹ * B0x) (r₀⁻¹ * B0x) 0 :=
      ((hasDerivAt_const (0 : ℝ) Wx').fun_add
        (((hasDerivAt_id (0 : ℝ)).mul_const r₀⁻¹).mul_const B0x)).congr_deriv (by ring)
    have ha2 : HasDerivAt (fun v ↦ 2 * (deriv rf s + v * Wy' + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0y))
        (2 * Wy') 0 :=
      ((((hasDerivAt_const (0 : ℝ) (deriv rf s)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const Wy')).fun_add
        ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const r₀⁻¹).mul_const
          B0y)).const_mul 2).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    have hb2 : HasDerivAt (fun v ↦ Wy' + v * r₀⁻¹ * B0y) (r₀⁻¹ * B0y) 0 :=
      ((hasDerivAt_const (0 : ℝ) Wy').fun_add
        (((hasDerivAt_id (0 : ℝ)).mul_const r₀⁻¹).mul_const B0y)).congr_deriv (by ring)
    exact ((ha1.fun_mul hb1).fun_add (ha2.fun_mul hb2)).congr_deriv (by ring)
  -- Exponential factor `Ev v := (1 / 2) * exp (2 * γ_hat (c_v v s))`
  let Ev : ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) * exp (2 * γ_hat (c_v v s))
  have hEv0 : Ev 0 = (1 / 2 : ℝ) * exp (2 * g0) := by
    dsimp only [Ev, g0]; rw [hc_v0, hγ_eq (σ s) hs_U₁]
  have hd_ghat_1 : HasDerivAt (fun v ↦ γ_hat (c_v v s)) gp 0 :=
    hd_g1_raw.congr_of_eventuallyEq hev_ghat
  have hd_ghat_2 : HasDerivAt (deriv (fun v ↦ γ_hat (c_v v s))) gpp 0 :=
    hd_g2_raw.congr_of_eventuallyEq hev_ghat.deriv
  have hEv_d1 : HasDerivAt Ev (exp (2 * g0) * gp) 0 := by
    have h := ((hd_ghat_1.const_mul 2).exp).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    rw [hc_v0, hγ_eq (σ s) hs_U₁]; ring
  have hEv_d2 : HasDerivAt (deriv Ev) (exp (2 * g0) * (gpp + 2 * gp ^ 2)) 0 := by
    have hev_dEv : deriv Ev =ᶠ[𝓝 (0 : ℝ)]
        fun v ↦ exp (2 * γ_hat (c_v v s)) * deriv (fun w ↦ γ_hat (c_v w s)) v := by
      refine Eventually.of_forall fun v ↦ ?_
      have hv : HasDerivAt (fun w ↦ γ_hat (c_v w s)) (deriv (fun w ↦ γ_hat (c_v w s)) v) v :=
        ((hγ_smooth.comp (by fun_prop : ContDiff ℝ ∞ fun w ↦ c_v w s)).differentiable
          (by simp) v).hasDerivAt
      exact ((((hv.const_mul 2).exp).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
    have hd_prod := ((hd_ghat_1.const_mul 2).exp).fun_mul hd_ghat_2
    refine (hd_prod.congr_of_eventuallyEq hev_dEv).congr_deriv ?_
    rw [hc_v0, hγ_eq (σ s) hs_U₁, hd_ghat_1.deriv]; ring
  -- Combine `L_int v s = Ev v * Qv v`!
  have hL1_val : L1 0 s = gp + exp (2 * g0) * (deriv zf s * Wx' + deriv rf s * Wy') := by
    have hd := (hEv_d1.mul hQv'_0).deriv
    change L1 0 s = _ at hd
    rw [hd, hQv0, hEv0]
    have hexp_mul : exp (2 * g0) * exp (-2 * g0) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination gp * hexp_mul
  have hL2_val : L2 0 s = gpp + 2 * gp ^ 2 +
      4 * exp (2 * g0) * gp * (deriv zf s * Wx' + deriv rf s * Wy') +
      exp (2 * g0) * (Wx' ^ 2 + Wy' ^ 2 + r₀⁻¹ * (deriv zf s * B0x + deriv rf s * B0y)) := by
    have hev_L1 : (fun v ↦ L1 v s) =ᶠ[𝓝 (0 : ℝ)]
        fun v ↦ deriv Ev v * Qv v + Ev v * deriv Qv v := by
      refine Eventually.of_forall fun v ↦ ?_
      have h1 : DifferentiableAt ℝ Ev v :=
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
          (hγ_smooth.comp (by fun_prop : ContDiff ℝ ∞ fun w ↦ c_v w s)))))
          |>.differentiable (by simp) v
      exact (h1.hasDerivAt.fun_mul (hQv_d v).differentiableAt.hasDerivAt).deriv
    have hd := ((hEv_d2.fun_mul hQv'_0).fun_add
      (hEv_d1.fun_mul hQv''_0)).congr_of_eventuallyEq hev_L1
    change HasDerivAt (fun v ↦ L1 v s) _ 0 at hd
    rw [show L2 0 s = deriv (fun v ↦ L1 v s) 0 from rfl, hd.deriv, hQv0, hEv0,
      hEv_d1.deriv, hQv'_0.deriv]
    have hexp_mul : exp (2 * g0) * exp (-2 * g0) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination (gpp + 2 * gp ^ 2) * hexp_mul
  -- Substitute the geodesic ODEs for `deriv Nx s = -rf'' s` and `deriv Ny s = zf'' s`!
  obtain ⟨hzf'', hrf''⟩ := hσ_ode s hs
  have hNx' : deriv Nx s = -deriv (deriv rf) s := by
    dsimp only [Nx]; exact deriv.neg
  have hNy' : deriv Ny s = deriv (deriv zf) s := rfl
  have hL1_zero : L1 0 s = 0 := by
    rw [hL1_val]
    dsimp only [gp, Wx', Wy', Nx, Ny]
    rw [hNx', hNy', hzf'', hrf'']
    have hu := hσ_unit s
    rw [hγ_eq (σ s) hs_U₁] at hu
    have hexp_mul : exp (2 * g0) * exp (-2 * g0) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    -- Notice `deriv zf * Wx' + deriv rf * Wy' = -φ * exp(-2*g0) * (-gz * rf' + gr * zf')`!
    calc gz * (φ s * -deriv rf s) + gr * (φ s * deriv zf s) +
          exp (2 * g0) * (deriv zf s * (r₀⁻¹ * -deriv rf s +
            φ s * -(exp (-2 * g0) * gr - 2 * (gz * deriv zf s + gr * deriv rf s) * deriv rf s)) +
          deriv rf s * (r₀⁻¹ * deriv zf s +
            φ s * (exp (-2 * g0) * gz - 2 * (gz * deriv zf s + gr * deriv rf s) * deriv zf s)))
        = φ s * (gz * -deriv rf s + gr * deriv zf s) *
            (1 - exp (2 * g0) * exp (-2 * g0)) := by ring
      _ = 0 := by rw [hexp_mul, sub_self, mul_zero]
  -- Compute derivative of the boundary antiderivative `H(s)`
  let H_ant : ℝ → ℝ := fun t ↦
    φ t * exp (2 * bh.gamma (σ t).1 (σ t).2) * (deriv zf t * B0x + deriv rf t * B0y) -
      φ t ^ 2 * (partialZ bh.gamma (σ t).1 (σ t).2 * deriv zf t +
        partialR bh.gamma (σ t).1 (σ t).2 * deriv rf t)
  have hd_H : deriv H_ant s =
      r₀⁻¹ * exp (2 * g0) * (deriv zf s * B0x + deriv rf s * B0y) +
      φ s * (gz * B0x + gr * B0y) -
      2 * φ s * r₀⁻¹ * (gz * deriv zf s + gr * deriv rf s) -
      φ s ^ 2 * ((gzz * deriv zf s ^ 2 + 2 * gzr * deriv zf s * deriv rf s +
          grr * deriv rf s ^ 2) +
        (gz * deriv (deriv zf) s + gr * deriv (deriv rf) s)) := by
    have hd_φ : HasDerivAt φ r₀⁻¹ s := by
      simpa [φ, div_eq_mul_inv] using (hasDerivAt_id s).div_const r₀
    have hd_σ : HasDerivAt σ (deriv zf s, deriv rf s) s :=
      HasDerivAt.prodMk ((hzf_cd.differentiable (by simp) s).hasDerivAt)
        ((hrf_cd.differentiable (by simp) s).hasDerivAt)
    have hd_g : HasDerivAt (fun t ↦ 2 * bh.gamma (σ t).1 (σ t).2)
        (2 * (gz * deriv zf s + gr * deriv rf s)) s := by
      have hca : ContDiffAt ℝ ∞ (Function.uncurry bh.gamma) (σ s) :=
        bh.gamma_smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hs_ρ⟩)
      have hc := ((hca.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hd_σ).const_mul 2
      refine hc.congr_deriv ?_
      have hdec : (deriv zf s, deriv rf s) =
          deriv zf s • ((1, 0) : ℝ × ℝ) + deriv rf s • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← partialZ_eq_fderiv_of_contDiffOn bh.gamma_smooth hs_ρ,
        ← partialR_eq_fderiv_of_contDiffOn bh.gamma_smooth hs_ρ]; ring
    have hd_zf' : HasDerivAt (deriv zf) (deriv (deriv zf) s) s :=
      ((contDiff_deriv_infty hzf_cd).differentiable (by simp) s).hasDerivAt
    have hd_rf' : HasDerivAt (deriv rf) (deriv (deriv rf) s) s :=
      ((contDiff_deriv_infty hrf_cd).differentiable (by simp) s).hasDerivAt
    have hd_term1 : HasDerivAt
        (fun t ↦ φ t * exp (2 * bh.gamma (σ t).1 (σ t).2) * (deriv zf t * B0x + deriv rf t * B0y))
        (r₀⁻¹ * exp (2 * g0) * (deriv zf s * B0x + deriv rf s * B0y) +
          φ s * (gz * B0x + gr * B0y)) s := by
      have hprod := (hd_φ.fun_mul hd_g.exp).fun_mul
        ((hd_zf'.mul_const B0x).fun_add (hd_rf'.mul_const B0y))
      refine hprod.congr_deriv ?_
      rw [hzf'', hrf'']
      have hexp_mul : exp (2 * g0) * exp (-2 * g0) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      dsimp only [g0]; linear_combination φ s * (gz * B0x + gr * B0y) * hexp_mul
    have hd_pz : HasDerivAt (fun t ↦ partialZ bh.gamma (σ t).1 (σ t).2)
        (gzz * deriv zf s + gzr * deriv rf s) s := by
      have hpz_s := contDiffOn_partialZ bh.gamma_smooth
      have hca := hpz_s.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hs_ρ⟩)
      refine ((hca.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hd_σ).congr_deriv ?_
      have hdec : (deriv zf s, deriv rf s) =
          deriv zf s • ((1, 0) : ℝ × ℝ) + deriv rf s • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← partialZ_eq_fderiv_of_contDiffOn hpz_s hs_ρ,
        ← partialR_eq_fderiv_of_contDiffOn hpz_s hs_ρ]
      have h1 : partialZ (partialZ bh.gamma) (σ s).1 (σ s).2 = gzz := rfl
      have h2 : partialR (partialZ bh.gamma) (σ s).1 (σ s).2 = gzr := rfl
      rw [h1, h2]; ring
    have hd_pr : HasDerivAt (fun t ↦ partialR bh.gamma (σ t).1 (σ t).2)
        (gzr * deriv zf s + grr * deriv rf s) s := by
      have hpr_s := contDiffOn_partialR bh.gamma_smooth
      have hca := hpr_s.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hs_ρ⟩)
      refine ((hca.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hd_σ).congr_deriv ?_
      have hdec : (deriv zf s, deriv rf s) =
          deriv zf s • ((1, 0) : ℝ × ℝ) + deriv rf s • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← partialZ_eq_fderiv_of_contDiffOn hpr_s hs_ρ,
        ← partialR_eq_fderiv_of_contDiffOn hpr_s hs_ρ]
      have h1 : partialZ (partialR bh.gamma) (σ s).1 (σ s).2 = gzr :=
        (partialZR_eq_partialRZ_of_contDiffOn bh.gamma_smooth hs_ρ).symm
      have h2 : partialR (partialR bh.gamma) (σ s).1 (σ s).2 = grr := rfl
      rw [h1, h2]; ring
    have hd_term2 : HasDerivAt
        (fun t ↦ φ t ^ 2 * (partialZ bh.gamma (σ t).1 (σ t).2 * deriv zf t +
          partialR bh.gamma (σ t).1 (σ t).2 * deriv rf t))
        (2 * φ s * r₀⁻¹ * (gz * deriv zf s + gr * deriv rf s) +
          φ s ^ 2 * ((gzz * deriv zf s ^ 2 + 2 * gzr * deriv zf s * deriv rf s +
              grr * deriv rf s ^ 2) +
            (gz * deriv (deriv zf) s + gr * deriv (deriv rf) s))) s :=
      ((hd_φ.fun_pow 2).fun_mul
        ((hd_pz.fun_mul hd_zf').fun_add (hd_pr.fun_mul hd_rf'))).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; dsimp only [gz, gr]; ring)
    exact (hd_term1.fun_sub hd_term2).deriv.trans (by ring)
  refine ⟨hL1_zero, ?_⟩
  rw [hL2_val]
  change _ = _ + _ + deriv H_ant s
  rw [hd_H]
  dsimp only [gpp, gp, Wx', Wy', Nx, Ny]
  rw [hNx', hNy', hzf'', hrf'']
  have hu := hσ_unit s
  rw [hγ_eq (σ s) hs_U₁] at hu
  have hexp_mul : exp (2 * g0) * exp (-2 * g0) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hsq_u : deriv zf s ^ 2 + deriv rf s ^ 2 = exp (-2 * g0) := by
    calc deriv zf s ^ 2 + deriv rf s ^ 2
        = (exp (2 * g0) * (deriv zf s ^ 2 + deriv rf s ^ 2)) * exp (-2 * g0) := by
            linear_combination -(deriv zf s ^ 2 + deriv rf s ^ 2) * hexp_mul
      _ = exp (-2 * g0) := by rw [hu, one_mul]
  -- Algebraic cancellation to exact identity!
  set dz := deriv zf s
  set dr := deriv rf s
  set em2 := exp (-2 * g0)
  set e2 := exp (2 * g0)
  have h_alg : gzz * (φ s * -dr) ^ 2 + 2 * gzr * (φ s * -dr) * (φ s * dz) +
      grr * (φ s * dz) ^ 2 + gz * (φ s * B0x) + gr * (φ s * B0y) +
      2 * (gz * (φ s * -dr) + gr * (φ s * dz)) ^ 2 +
      4 * e2 * (gz * (φ s * -dr) + gr * (φ s * dz)) *
        (dz * (r₀⁻¹ * -dr + φ s * -(em2 * gr - 2 * (gz * dz + gr * dr) * dr)) +
         dr * (r₀⁻¹ * dz + φ s * (em2 * gz - 2 * (gz * dz + gr * dr) * dz))) +
      e2 * ((r₀⁻¹ * -dr + φ s * -(em2 * gr - 2 * (gz * dz + gr * dr) * dr)) ^ 2 +
        (r₀⁻¹ * dz + φ s * (em2 * gz - 2 * (gz * dz + gr * dr) * dz)) ^ 2 +
        r₀⁻¹ * (dz * B0x + dr * B0y)) -
      (r₀⁻¹ ^ 2 + φ s ^ 2 * em2 * (gzz + grr) +
        (r₀⁻¹ * e2 * (dz * B0x + dr * B0y) + φ s * (gz * B0x + gr * B0y) -
          2 * φ s * r₀⁻¹ * (gz * dz + gr * dr) -
          φ s ^ 2 * (gzz * dz ^ 2 + 2 * gzr * dz * dr + grr * dr ^ 2 +
            (gz * (em2 * gz - 2 * (gz * dz + gr * dr) * dz) +
              gr * (em2 * gr - 2 * (gz * dz + gr * dr) * dr))))) = 0 := by
    have hnz : dz ^ 2 + dr ^ 2 ≠ 0 := by rw [hsq_u]; exact (exp_pos _).ne'
    rw [← hsq_u, eq_inv_of_mul_eq_one_left hu]
    field_simp [hnz]; ring
  linarith [h_alg]

/-- **Second variation of conformal energy along the normal parabola variation**
$c_v(s) = \sigma(s) + v \phi(s) N(s) + \frac{1}{2} v^2 \phi(s) B_0$ ($\phi(s) = s / r_0$,
$N(s) = (-\rho'(s), z'(s))$, $B_0 = (-z''(r_0), -\rho''(r_0))$), combined with the
Bakry--\'Emery Ricci identity (`bakryEmeryRicci_coord_eq`):
$E'(0) = 0$ and $E''(0) + \frac{\rho'(r_0)}{\rho(r_0)} \le \frac{2}{r_0}$. -/
theorem normal_variation_energy_bound
    (bh : PeriodicStationaryAxisymmetricBlackHole)
    {γ_hat : ℝ × ℝ → ℝ} (hγ_smooth : ContDiff ℝ ∞ γ_hat)
    {U₁ : Set (ℝ × ℝ)} (hU₁_open : IsOpen U₁) (hU₁_pos : ∀ p ∈ U₁, 0 < p.2)
    (hγ_eq : ∀ p ∈ U₁, γ_hat p = bh.gamma p.1 p.2)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {σ : ℝ → ℝ × ℝ} (hσ_smooth : ContDiff ℝ ∞ σ)
    (hσ_in : ∀ s ∈ Icc (0 : ℝ) r₀, σ s ∈ U₁)
    (hσ_unit : ∀ s, exp (2 * γ_hat (σ s)) *
      (deriv (Prod.fst ∘ σ) s ^ 2 + deriv (Prod.snd ∘ σ) s ^ 2) = 1)
    (hσ_ode : ∀ s ∈ Icc (0 : ℝ) r₀,
      deriv (deriv (Prod.fst ∘ σ)) s =
        exp (-2 * bh.gamma (σ s).1 (σ s).2) * partialZ bh.gamma (σ s).1 (σ s).2 -
          2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv (Prod.fst ∘ σ) s +
            partialR bh.gamma (σ s).1 (σ s).2 * deriv (Prod.snd ∘ σ) s) *
              deriv (Prod.fst ∘ σ) s ∧
      deriv (deriv (Prod.snd ∘ σ)) s =
        exp (-2 * bh.gamma (σ s).1 (σ s).2) * partialR bh.gamma (σ s).1 (σ s).2 -
          2 * (partialZ bh.gamma (σ s).1 (σ s).2 * deriv (Prod.fst ∘ σ) s +
            partialR bh.gamma (σ s).1 (σ s).2 * deriv (Prod.snd ∘ σ) s) *
              deriv (Prod.snd ∘ σ) s) :
    let zf := Prod.fst ∘ σ
    let rf := Prod.snd ∘ σ
    let φ : ℝ → ℝ := fun s ↦ s / r₀
    let B0x := -deriv (deriv zf) r₀
    let B0y := -deriv (deriv rf) r₀
    let c_v : ℝ → ℝ → ℝ × ℝ := fun v s ↦
      (zf s + v * φ s * (-deriv rf s) + (1 / 2 : ℝ) * v ^ 2 * φ s * B0x,
       rf s + v * φ s * deriv zf s + (1 / 2 : ℝ) * v ^ 2 * φ s * B0y)
    let E : ℝ → ℝ := fun v ↦
      ∫ s in (0 : ℝ)..r₀, (1 / 2 : ℝ) * exp (2 * γ_hat (c_v v s)) *
        (deriv (Prod.fst ∘ c_v v) s ^ 2 + deriv (Prod.snd ∘ c_v v) s ^ 2)
    ∃ E'' : ℝ,
      E 0 = r₀ / 2 ∧
      HasDerivAt E 0 0 ∧
      HasDerivAt (deriv E) E'' 0 ∧
      E'' + deriv rf r₀ / rf r₀ ≤ 2 / r₀ := by
  intro zf rf φ B0x B0y c_v E
  have hzf_cd : ContDiff ℝ ∞ zf := contDiff_fst.comp hσ_smooth
  have hrf_cd : ContDiff ℝ ∞ rf := contDiff_snd.comp hσ_smooth
  let Nx : ℝ → ℝ := fun s ↦ -deriv rf s
  let Ny : ℝ → ℝ := fun s ↦ deriv zf s
  have hNx_cd : ContDiff ℝ ∞ Nx := (contDiff_deriv_infty hrf_cd).neg
  have hNy_cd : ContDiff ℝ ∞ Ny := (contDiff_deriv_infty hzf_cd)
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_id.div_const r₀
  have hd_cv1 : ∀ v s, deriv (Prod.fst ∘ c_v v) s =
      deriv zf s + v * (r₀⁻¹ * Nx s + φ s * deriv Nx s) + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0x :=
    fun v s ↦ by
      have hd_φ : HasDerivAt φ r₀⁻¹ s := by
        simpa [φ, div_eq_mul_inv] using (hasDerivAt_id s).div_const r₀
      have hd : HasDerivAt (fun t ↦ zf t + v * φ t * Nx t + (1 / 2 : ℝ) * v ^ 2 * φ t * B0x)
          (deriv zf s + v * (r₀⁻¹ * Nx s + φ s * deriv Nx s) +
            (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0x) s :=
        (((hzf_cd.differentiable (by simp) s).hasDerivAt.fun_add
          ((hd_φ.const_mul v).fun_mul (hNx_cd.differentiable (by simp) s).hasDerivAt)).fun_add
          ((hd_φ.const_mul ((1 / 2 : ℝ) * v ^ 2)).mul_const B0x)).congr_deriv (by ring)
      exact hd.deriv
  have hd_cv2 : ∀ v s, deriv (Prod.snd ∘ c_v v) s =
      deriv rf s + v * (r₀⁻¹ * Ny s + φ s * deriv Ny s) + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0y :=
    fun v s ↦ by
      have hd_φ : HasDerivAt φ r₀⁻¹ s := by
        simpa [φ, div_eq_mul_inv] using (hasDerivAt_id s).div_const r₀
      have hd : HasDerivAt (fun t ↦ rf t + v * φ t * Ny t + (1 / 2 : ℝ) * v ^ 2 * φ t * B0y)
          (deriv rf s + v * (r₀⁻¹ * Ny s + φ s * deriv Ny s) +
            (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0y) s :=
        (((hrf_cd.differentiable (by simp) s).hasDerivAt.fun_add
          ((hd_φ.const_mul v).fun_mul (hNy_cd.differentiable (by simp) s).hasDerivAt)).fun_add
          ((hd_φ.const_mul ((1 / 2 : ℝ) * v ^ 2)).mul_const B0y)).congr_deriv (by ring)
      exact hd.deriv
  -- Smoothness of integrand `L(v, s)` on `ℝ × ℝ`
  let L_int : ℝ → ℝ → ℝ := fun v s ↦ (1 / 2 : ℝ) * exp (2 * γ_hat (c_v v s)) *
    ((deriv zf s + v * (r₀⁻¹ * Nx s + φ s * deriv Nx s) + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0x) ^ 2 +
     (deriv rf s + v * (r₀⁻¹ * Ny s + φ s * deriv Ny s) + (1 / 2 : ℝ) * v ^ 2 * r₀⁻¹ * B0y) ^ 2)
  have hE_eq : ∀ v, E v = ∫ s in (0 : ℝ)..r₀, L_int v s := fun v ↦
    intervalIntegral.integral_congr fun s _ ↦ by dsimp only [L_int]; rw [hd_cv1, hd_cv2]
  have hL_smooth : ContDiff ℝ ∞ (Function.uncurry L_int) := by
    have hcv_u : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ c_v p.1 p.2) := by
      refine ContDiff.prodMk ?_ ?_
      · exact ((hzf_cd.comp contDiff_snd).add
          ((contDiff_fst.mul (hφ_cd.comp contDiff_snd)).mul (hNx_cd.comp contDiff_snd))).add
          (((contDiff_const.mul (contDiff_fst.pow 2)).mul (hφ_cd.comp contDiff_snd)).mul
            contDiff_const)
      · exact ((hrf_cd.comp contDiff_snd).add
          ((contDiff_fst.mul (hφ_cd.comp contDiff_snd)).mul (hNy_cd.comp contDiff_snd))).add
          (((contDiff_const.mul (contDiff_fst.pow 2)).mul (hφ_cd.comp contDiff_snd)).mul
            contDiff_const)
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        deriv zf p.2 + p.1 * (r₀⁻¹ * Nx p.2 + φ p.2 * deriv Nx p.2) +
          (1 / 2 : ℝ) * p.1 ^ 2 * r₀⁻¹ * B0x) :=
      (((contDiff_deriv_infty hzf_cd).comp contDiff_snd).add
        (contDiff_fst.mul ((contDiff_const.mul (hNx_cd.comp contDiff_snd)).add
          ((hφ_cd.comp contDiff_snd).mul ((contDiff_deriv_infty hNx_cd).comp contDiff_snd))))).add
        (((contDiff_const.mul (contDiff_fst.pow 2)).mul contDiff_const).mul contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        deriv rf p.2 + p.1 * (r₀⁻¹ * Ny p.2 + φ p.2 * deriv Ny p.2) +
          (1 / 2 : ℝ) * p.1 ^ 2 * r₀⁻¹ * B0y) :=
      (((contDiff_deriv_infty hrf_cd).comp contDiff_snd).add
        (contDiff_fst.mul ((contDiff_const.mul (hNy_cd.comp contDiff_snd)).add
          ((hφ_cd.comp contDiff_snd).mul ((contDiff_deriv_infty hNy_cd).comp contDiff_snd))))).add
        (((contDiff_const.mul (contDiff_fst.pow 2)).mul contDiff_const).mul contDiff_const)
    exact (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (hγ_smooth.comp hcv_u)))).mul ((h1.pow 2).add (h2.pow 2))
  -- Differentiate parametric integral twice using `hL_smooth`
  let L1 : ℝ → ℝ → ℝ := fun v s ↦ deriv (fun w ↦ L_int w s) v
  let L2 : ℝ → ℝ → ℝ := fun v s ↦ deriv (fun w ↦ L1 w s) v
  have hL1_eq : Function.uncurry L1 =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry L_int) p (1, 0) := by
    ext ⟨v, s⟩
    have hc : HasDerivAt (fun w : ℝ ↦ (w, s)) (1, 0) v :=
      (hasDerivAt_id v).prodMk (hasDerivAt_const v s)
    exact ((hL_smooth.differentiable (by simp) (v, s)).hasFDerivAt.comp_hasDerivAt v hc).deriv
  have hL1_smooth : ContDiff ℝ ∞ (Function.uncurry L1) := by
    rw [hL1_eq]
    exact (hL_smooth.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)
  have hL2_eq : Function.uncurry L2 =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry L1) p (1, 0) := by
    ext ⟨v, s⟩
    have hc : HasDerivAt (fun w : ℝ ↦ (w, s)) (1, 0) v :=
      (hasDerivAt_id v).prodMk (hasDerivAt_const v s)
    exact ((hL1_smooth.differentiable (by simp) (v, s)).hasFDerivAt.comp_hasDerivAt v hc).deriv
  have hL2_cont : Continuous (Function.uncurry L2) := by
    rw [hL2_eq]
    exact ((hL1_smooth.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).continuous
  -- Helper for differentiating `v ↦ ∫ s in 0..r₀, K v s` from `ContDiff ℝ 1 (uncurry K)`
  have h_param_deriv : ∀ (K K' : ℝ → ℝ → ℝ),
      Continuous (Function.uncurry K) → Continuous (Function.uncurry K') →
      (∀ v s, HasDerivAt (fun w ↦ K w s) (K' v s) v) →
      ∀ v₀ : ℝ, HasDerivAt (fun v ↦ ∫ s in (0 : ℝ)..r₀, K v s)
        (∫ s in (0 : ℝ)..r₀, K' v₀ s) v₀ := fun K K' hKc hK'c hKd v₀ ↦ by
    obtain ⟨pm, _, hpm⟩ := (isCompact_Icc (a := v₀ - 1) (b := v₀ + 1)).prod
      (isCompact_Icc (a := 0) (b := r₀)) |>.exists_isMaxOn
        (nonempty_Icc.mpr (by linarith) |>.prod (nonempty_Icc.mpr hr₀.le))
        hK'c.norm.continuousOn
    have heq : (fun v ↦ ∫ s in (0 : ℝ)..r₀, K v s) =
        fun v ↦ ∫ s, K v s ∂(volume.restrict (Ioc 0 r₀)) :=
      funext fun _ ↦ intervalIntegral.integral_of_le hr₀.le
    rw [heq, intervalIntegral.integral_of_le hr₀.le]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ ‖Function.uncurry K' pm‖)
      (Metric.ball_mem_nhds v₀ zero_lt_one)
      (Eventually.of_forall fun v ↦
        (hKc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (((hKc.comp (continuous_const.prodMk continuous_id)).continuousOn)
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hK'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun s hs v hv ↦ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
        exact hpm (show (v, s) ∈ Icc (v₀ - 1) (v₀ + 1) ×ˢ Icc 0 r₀ from
          ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hs.1.le, hs.2⟩))
      (integrableOn_const measure_Ioc_lt_top.ne)
      (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun s _ v _ ↦ hKd v s)).2
  have hdE_all : ∀ v, HasDerivAt E (∫ s in (0 : ℝ)..r₀, L1 v s) v := fun v ↦ by
    rw [funext hE_eq]
    refine h_param_deriv L_int L1 hL_smooth.continuous hL1_smooth.continuous (fun w s ↦ ?_) v
    have hc : HasDerivAt (fun u : ℝ ↦ (u, s)) (1, 0) w :=
      (hasDerivAt_id w).prodMk (hasDerivAt_const w s)
    exact ((hL_smooth.differentiable (by simp) (w, s)).hasFDerivAt.comp_hasDerivAt w
      hc).congr_deriv (congrFun hL1_eq.symm (w, s))
  have hd2E_0 : HasDerivAt (deriv E) (∫ s in (0 : ℝ)..r₀, L2 0 s) 0 := by
    have hderiv_eq : deriv E = fun v ↦ ∫ s in (0 : ℝ)..r₀, L1 v s :=
      funext fun v ↦ (hdE_all v).deriv
    rw [hderiv_eq]
    refine h_param_deriv L1 L2 hL1_smooth.continuous hL2_cont (fun w s ↦ ?_) 0
    have hc : HasDerivAt (fun u : ℝ ↦ (u, s)) (1, 0) w :=
      (hasDerivAt_id w).prodMk (hasDerivAt_const w s)
    exact ((hL1_smooth.differentiable (by simp) (w, s)).hasFDerivAt.comp_hasDerivAt w
      hc).congr_deriv (congrFun hL2_eq.symm (w, s))
  -- Compute `E 0 = r₀ / 2`
  have hE0 : E 0 = r₀ / 2 := by
    rw [hE_eq 0]
    have hcongr : (∫ s in (0 : ℝ)..r₀, L_int 0 s) = ∫ _ in (0 : ℝ)..r₀, (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [L_int, c_v]
      simp only [zero_mul, zero_pow two_ne_zero, mul_zero, add_zero]
      have hpair : (zf s, rf s) = σ s := Prod.ext rfl rfl
      rw [hpair]; linarith [hσ_unit s]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hL1_L2_pt := fun s (hs : s ∈ Icc (0 : ℝ) r₀) ↦
    normal_variation_pointwise_L1_L2 bh hγ_smooth hU₁_open hU₁_pos hγ_eq hσ_smooth hσ_in
      hσ_unit hσ_ode hs
  -- Integrate `L1 0 s = 0` and `L2 0 s` over `[0, r₀]`!
  have hdE_0 : HasDerivAt E 0 0 := by
    refine (hdE_all 0).congr_deriv ?_
    rw [intervalIntegral.integral_congr fun s hs ↦
      (hL1_L2_pt s (by rwa [uIcc_of_le hr₀.le] at hs)).1, intervalIntegral.integral_zero]
  -- Boundary values of `H_ant` at `s = 0` and `s = r₀`: BOTH VANISH!
  let H_ant : ℝ → ℝ := fun t ↦
    φ t * exp (2 * bh.gamma (σ t).1 (σ t).2) * (deriv zf t * B0x + deriv rf t * B0y) -
      φ t ^ 2 * (partialZ bh.gamma (σ t).1 (σ t).2 * deriv zf t +
        partialR bh.gamma (σ t).1 (σ t).2 * deriv rf t)
  have hH_0 : H_ant 0 = 0 := by
    dsimp only [H_ant, φ]; simp [zero_div]
  have hH_r0 : H_ant r₀ = 0 := by
    dsimp only [H_ant, φ, B0x, B0y]
    rw [div_self hr₀.ne', one_pow, one_mul, one_mul]
    obtain ⟨hzf''_r0, hrf''_r0⟩ := hσ_ode r₀ ⟨hr₀.le, le_rfl⟩
    rw [hzf''_r0, hrf''_r0]
    have hu := hσ_unit r₀
    rw [hγ_eq (σ r₀) (hσ_in r₀ ⟨hr₀.le, le_rfl⟩)] at hu
    have hm : exp (2 * bh.gamma (σ r₀).1 (σ r₀).2) *
        exp (-2 * bh.gamma (σ r₀).1 (σ r₀).2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    set gz1 := partialZ bh.gamma (σ r₀).1 (σ r₀).2
    set gr1 := partialR bh.gamma (σ r₀).1 (σ r₀).2
    linear_combination
      -(gz1 * deriv zf r₀ + gr1 * deriv rf r₀) * hm +
      2 * (gz1 * deriv zf r₀ + gr1 * deriv rf r₀) * hu
  -- Combine `L2 0 s` with `(f ∘ σ)''` via `bakryEmeryRicci_coord_eq`!
  let flog_d1 : ℝ → ℝ := fun s ↦ deriv rf s / rf s
  have hflog_deriv : ∀ s ∈ Icc (0 : ℝ) r₀,
      HasDerivAt (fun t ↦ φ t ^ 2 * flog_d1 t)
        (2 * φ s * r₀⁻¹ * flog_d1 s +
          φ s ^ 2 * (deriv (deriv rf) s / rf s - flog_d1 s ^ 2)) s := fun s hs ↦ by
    have hs_ρ : 0 < rf s := hU₁_pos (σ s) (hσ_in s hs)
    have hd_φ : HasDerivAt φ r₀⁻¹ s := by
      simpa [φ, div_eq_mul_inv] using (hasDerivAt_id s).div_const r₀
    have hd_rf : HasDerivAt rf (deriv rf s) s := (hrf_cd.differentiable (by simp) s).hasDerivAt
    have hd_rf' : HasDerivAt (deriv rf) (deriv (deriv rf) s) s :=
      ((contDiff_deriv_infty hrf_cd).differentiable (by simp) s).hasDerivAt
    have hd_q : HasDerivAt flog_d1 (deriv (deriv rf) s / rf s - flog_d1 s ^ 2) s :=
      (hd_rf'.div hd_rf hs_ρ.ne').congr_deriv (by dsimp only [flog_d1]; field_simp [hs_ρ.ne'])
    exact ((hd_φ.fun_pow 2).fun_mul hd_q).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  -- Pointwise bound: `L2 0 s + (φ^2 * flog_d1)'(s) - (H_ant)'(s) ≤ 2 * r₀⁻¹ ^ 2`!
  have hpt_bound : ∀ s ∈ Icc (0 : ℝ) r₀,
      L2 0 s + (2 * φ s * r₀⁻¹ * flog_d1 s +
          φ s ^ 2 * (deriv (deriv rf) s / rf s - flog_d1 s ^ 2)) -
        deriv H_ant s ≤ 2 * r₀⁻¹ ^ 2 := fun s hs ↦ by
    have hL2_s : L2 0 s = r₀⁻¹ ^ 2 + φ s ^ 2 * exp (-2 * bh.gamma (σ s).1 (σ s).2) *
        (partialZZ bh.gamma (σ s).1 (σ s).2 + partialRR bh.gamma (σ s).1 (σ s).2) +
        deriv H_ant s := (hL1_L2_pt s hs).2
    have hs_ρ : 0 < rf s := hU₁_pos (σ s) (hσ_in s hs)
    obtain ⟨_, hrf''⟩ := hσ_ode s hs
    have hu := hσ_unit s
    rw [hγ_eq (σ s) (hσ_in s hs)] at hu
    have hm : exp (2 * bh.gamma (σ s).1 (σ s).2) *
        exp (-2 * bh.gamma (σ s).1 (σ s).2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hdsq : deriv zf s ^ 2 + deriv rf s ^ 2 = exp (-2 * bh.gamma (σ s).1 (σ s).2) := by
      calc deriv zf s ^ 2 + deriv rf s ^ 2
          = (exp (2 * bh.gamma (σ s).1 (σ s).2) *
              (deriv zf s ^ 2 + deriv rf s ^ 2)) * exp (-2 * bh.gamma (σ s).1 (σ s).2) := by
              linear_combination -(deriv zf s ^ 2 + deriv rf s ^ 2) * hm
        _ = exp (-2 * bh.gamma (σ s).1 (σ s).2) := by rw [hu, one_mul]
    have hbe := bh.bakryEmeryRicci_coord_eq (z := (σ s).1) hs_ρ (deriv zf s) (deriv rf s)
    have hhess_f : deriv (deriv rf) s / rf s - flog_d1 s ^ 2 =
        (partialR bh.gamma (σ s).1 (σ s).2 / rf s) * deriv zf s ^ 2 -
          (2 * partialZ bh.gamma (σ s).1 (σ s).2 / rf s) * deriv zf s * deriv rf s +
          (-1 / rf s ^ 2 - partialR bh.gamma (σ s).1 (σ s).2 / rf s) * deriv rf s ^ 2 := by
      change deriv (deriv rf) s = _ at hrf''
      rw [hrf'', ← hdsq]
      dsimp only [flog_d1, rf]
      field_simp [hs_ρ.ne']; ring
    have hcurv_le : exp (-2 * bh.gamma (σ s).1 (σ s).2) *
        (partialZZ bh.gamma (σ s).1 (σ s).2 + partialRR bh.gamma (σ s).1 (σ s).2) +
        (deriv (deriv rf) s / rf s - flog_d1 s ^ 2) ≤ -(flog_d1 s ^ 2) := by
      rw [← hdsq, hhess_f]
      have hnn : 0 ≤ (1 / 2 : ℝ) *
          ((deriv zf s * bh.logEtaZ (σ s).1 (σ s).2 +
              deriv rf s * bh.logEtaR (σ s).1 (σ s).2) ^ 2 +
            (deriv zf s * bh.normOmegaZ (σ s).1 (σ s).2 +
              deriv rf s * bh.normOmegaR (σ s).1 (σ s).2) ^ 2) := by positivity
      have hcomm : (deriv zf s ^ 2 + deriv rf s ^ 2) *
          (partialZZ bh.gamma (σ s).1 (σ s).2 + partialRR bh.gamma (σ s).1 (σ s).2) =
          -((-(partialZZ bh.gamma (σ s).1 (σ s).2 + partialRR bh.gamma (σ s).1 (σ s).2)) *
            (deriv zf s ^ 2 + deriv rf s ^ 2)) := by ring
      rw [hcomm]
      dsimp only [flog_d1, rf, Function.comp_apply] at hbe hnn ⊢
      linarith [hbe, hnn]
    have hmul_phi := mul_le_mul_of_nonneg_left hcurv_le (sq_nonneg (φ s))
    rw [hL2_s]
    have hid : (r₀⁻¹ ^ 2 + φ s ^ 2 * exp (-2 * bh.gamma (σ s).1 (σ s).2) *
          (partialZZ bh.gamma (σ s).1 (σ s).2 + partialRR bh.gamma (σ s).1 (σ s).2) +
        deriv H_ant s +
        (2 * φ s * r₀⁻¹ * flog_d1 s + φ s ^ 2 * (deriv (deriv rf) s / rf s - flog_d1 s ^ 2)) -
        deriv H_ant s) -
        φ s ^ 2 * (exp (-2 * bh.gamma (σ s).1 (σ s).2) *
          (partialZZ bh.gamma (σ s).1 (σ s).2 + partialRR bh.gamma (σ s).1 (σ s).2) +
          (deriv (deriv rf) s / rf s - flog_d1 s ^ 2)) =
        2 * r₀⁻¹ ^ 2 - (r₀⁻¹ - φ s * flog_d1 s) ^ 2 - φ s ^ 2 * -(flog_d1 s ^ 2) := by ring
    nlinarith [hmul_phi, sq_nonneg (r₀⁻¹ - φ s * flog_d1 s), hid]
  -- Integrate `hpt_bound` from `0` to `r₀` (`H_ant` is C² on `{t | 0 < (σ t).2} ⊇ [0, r₀]`)
  have h_open_pre : IsOpen {t : ℝ | 0 < (σ t).2} :=
    isOpen_Ioi.preimage hrf_cd.continuous
  have h_sub_pre : Icc (0 : ℝ) r₀ ⊆ {t : ℝ | 0 < (σ t).2} :=
    fun t ht ↦ hU₁_pos _ (hσ_in t ht)
  have hH_cd_open : ContDiffOn ℝ 2 H_ant {t : ℝ | 0 < (σ t).2} := by
    have hg_o : ContDiffOn ℝ ∞ (fun t ↦ bh.gamma (σ t).1 (σ t).2) {t | 0 < (σ t).2} :=
      bh.gamma_smooth.comp hσ_smooth.contDiffOn fun t ht ↦ ⟨trivial, ht⟩
    have hpz_o : ContDiffOn ℝ ∞ (fun t ↦ partialZ bh.gamma (σ t).1 (σ t).2) {t | 0 < (σ t).2} :=
      (contDiffOn_partialZ bh.gamma_smooth).comp hσ_smooth.contDiffOn fun t ht ↦ ⟨trivial, ht⟩
    have hpr_o : ContDiffOn ℝ ∞ (fun t ↦ partialR bh.gamma (σ t).1 (σ t).2) {t | 0 < (σ t).2} :=
      (contDiffOn_partialR bh.gamma_smooth).comp hσ_smooth.contDiffOn fun t ht ↦ ⟨trivial, ht⟩
    exact (((hφ_cd.contDiffOn.mul (Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul hg_o))).mul
      ((((contDiff_deriv_infty hzf_cd).contDiffOn).mul contDiffOn_const).add
        (((contDiff_deriv_infty hrf_cd).contDiffOn).mul contDiffOn_const))).sub
      ((hφ_cd.contDiffOn.pow 2).mul
        ((hpz_o.mul ((contDiff_deriv_infty hzf_cd).contDiffOn)).add
          (hpr_o.mul ((contDiff_deriv_infty hrf_cd).contDiffOn))))).of_le (by norm_num)
  have hint_dH : IntervalIntegrable (deriv H_ant) volume 0 r₀ :=
    ((hH_cd_open.continuousOn_deriv_of_isOpen h_open_pre (by norm_num)).mono
      h_sub_pre).intervalIntegrable_of_Icc hr₀.le
  have hftc_H : (∫ s in (0 : ℝ)..r₀, deriv H_ant s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ ((hH_cd_open.differentiableOn (by norm_num) s
        (h_sub_pre (by rwa [uIcc_of_le hr₀.le] at hs))).differentiableAt
        (h_open_pre.mem_nhds (h_sub_pre (by rwa [uIcc_of_le hr₀.le] at hs)))).hasDerivAt)
      hint_dH, hH_r0, hH_0, sub_self]
  have hint_dflog : IntervalIntegrable
      (fun s ↦ 2 * φ s * r₀⁻¹ * flog_d1 s +
        φ s ^ 2 * (deriv (deriv rf) s / rf s - flog_d1 s ^ 2)) volume 0 r₀ := by
    have hrf_pos_on : ∀ s ∈ Icc (0 : ℝ) r₀, rf s ≠ 0 := fun s hs ↦ (hU₁_pos _ (hσ_in s hs)).ne'
    have hflog_c : ContinuousOn flog_d1 (Icc 0 r₀) :=
      ((hrf_cd.continuous_deriv (by simp)).continuousOn).div
        hrf_cd.continuous.continuousOn hrf_pos_on
    have hrf''_c : ContinuousOn (fun s ↦ deriv (deriv rf) s / rf s) (Icc 0 r₀) :=
      (((contDiff_deriv_infty hrf_cd).continuous_deriv (by simp)).continuousOn).div
        hrf_cd.continuous.continuousOn hrf_pos_on
    exact ((((continuousOn_const.mul hφ_cd.continuous.continuousOn).mul continuousOn_const).mul
      hflog_c).add ((hφ_cd.continuous.continuousOn.pow 2).mul
        (hrf''_c.sub (hflog_c.pow 2)))).intervalIntegrable_of_Icc hr₀.le
  have hftc_flog : (∫ s in (0 : ℝ)..r₀,
      (2 * φ s * r₀⁻¹ * flog_d1 s +
        φ s ^ 2 * (deriv (deriv rf) s / rf s - flog_d1 s ^ 2))) = deriv rf r₀ / rf r₀ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hflog_deriv s (by rwa [uIcc_of_le hr₀.le] at hs)) hint_dflog]
    dsimp only [φ, flog_d1]
    rw [div_self hr₀.ne', one_pow, one_mul, zero_div, zero_pow two_ne_zero, zero_mul, sub_zero]
  have hint_L2 : IntervalIntegrable (L2 0) volume 0 r₀ :=
    ((hL2_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
      |>.intervalIntegrable_of_Icc hr₀.le
  refine ⟨∫ s in (0 : ℝ)..r₀, L2 0 s, hE0, hdE_0, hd2E_0, ?_⟩
  have hint_mono := intervalIntegral.integral_mono_on hr₀.le
    ((hint_L2.add hint_dflog).sub hint_dH) intervalIntegrable_const hpt_bound
  rw [intervalIntegral.integral_sub (hint_L2.add hint_dflog) hint_dH,
    intervalIntegral.integral_add hint_L2 hint_dflog, hftc_flog, hftc_H, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul] at hint_mono
  have hrhs : r₀ * (2 * r₀⁻¹ ^ 2) = 2 / r₀ := by field_simp [hr₀.ne']
  linarith [hint_mono, hrhs]

end IsothermalVariation

end Papers.arxiv_2407_16960
