module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09077.CounterexampleRampODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Barrier, Grönwall Decay, and Phase-Oscillation Bounds for Counterexample

This module establishes the initial damping bound `ceU 10 ≤ Real.exp (-20)` (`ceU_ten_le`) and
the inductive unit-interval step estimate `ce_step_n` for the 1D counterexample to literal
Theorem 2 (`\label{thm:oecontinuousrate}` in `arXiv:2412.09077v1`, Section 2, lines 290–313).

## Main declarations

* `Papers.arxiv_2412_09077.ceU_ten_le`: initial Grönwall suppression $u(10) \le e^{-20}$ over
  $[0, 10]$.
* `Papers.arxiv_2412_09077.ce_step_n`: inductive bound on $[n, n + 1]$ ($n \ge 10$) yielding
  $u(n + 1) \le e^{-2(n+1)}$, a phase peak $u(t_n) = 1$ in $[n, n + \delta_n]$, and an integrable
  bound on $\int_n^{n+1} \kappa(t) u(t)\,dt$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2412_09077

private lemma ce_image_sub_le {a b C : ℝ} {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hg_bound : ∀ t ∈ Ioo a b, g' t ≤ C)
    (hab : a ≤ b) :
    g b - g a ≤ C * (b - a) := by
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hg_cont ?_ ?_
    a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  · rw [interior_Icc]
    exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hg_deriv t ht).deriv]
    exact hg_bound t ht

private lemma ceU_sub_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ceU b - ceU a ≤ 2 * Real.exp (b / 2) * (b - a) := by
  refine ce_image_sub_le (continuousOn_ceU.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha)))
    (fun t ht ↦ hasDerivAt_ceU_of_pos (lt_of_le_of_lt ha ht.1)) (fun t ht ↦ ?_) hab
  have hκ : 0 ≤ ceKappa t / 2 := by linarith [two_le_ceKappa t]
  have h1 : 2 * Real.exp (t / 2) * Real.sin (2 * ceTheta t) ≤ 2 * Real.exp (t / 2) * 1 :=
    mul_le_mul_of_nonneg_left (Real.sin_le_one _) (by positivity)
  have h2 : 0 ≤ (ceKappa t / 2) * Real.sin (2 * ceTheta t) ^ 2 := mul_nonneg hκ (sq_nonneg _)
  have h3 : Real.exp (t / 2) ≤ Real.exp (b / 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right ht.2.le two_pos.le)
  linarith

private lemma ceU_deriv_quad_le {t K b : ℝ} (hK : 0 < K) (htb : t ≤ b)
    (hκ : ceKappa t = K) (hu : ceU t ≤ 1 / 2) :
    2 * Real.exp (t / 2) * Real.sin (2 * ceTheta t) -
        (ceKappa t / 2) * Real.sin (2 * ceTheta t) ^ 2 ≤
      -(K / 2) * ceU t + 8 * Real.exp b / K := by
  have hsin_sq : Real.sin (2 * ceTheta t) ^ 2 = 4 * ceU t * (1 - ceU t) := by
    rw [Real.sin_two_mul, ceU_apply]
    have hcs := Real.sin_sq_add_cos_sq (ceTheta t)
    nlinarith
  have hterm2 : K * ceU t ≤ (ceKappa t / 2) * Real.sin (2 * ceTheta t) ^ 2 := by
    rw [hκ, hsin_sq]
    have h12 : 2 * ceU t ≤ 4 * ceU t * (1 - ceU t) := by nlinarith [ceU_nonneg t]
    nlinarith [hK.le]
  have hsin_abs : |Real.sin (2 * ceTheta t)| ≤ 2 * Real.sqrt (ceU t) := by
    have hsq : Real.sin (2 * ceTheta t) ^ 2 ≤ (2 * Real.sqrt (ceU t)) ^ 2 := by
      rw [hsin_sq, mul_pow, Real.sq_sqrt (ceU_nonneg t)]
      nlinarith [ceU_nonneg t]
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq (by positivity))
  have hterm1 : 2 * Real.exp (t / 2) * Real.sin (2 * ceTheta t) ≤
      4 * Real.exp (b / 2) * Real.sqrt (ceU t) := by
    have hexp : Real.exp (t / 2) ≤ Real.exp (b / 2) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right htb two_pos.le)
    calc 2 * Real.exp (t / 2) * Real.sin (2 * ceTheta t)
        ≤ 2 * Real.exp (t / 2) * |Real.sin (2 * ceTheta t)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ 2 * Real.exp (b / 2) * (2 * Real.sqrt (ceU t)) :=
          mul_le_mul (by linarith) hsin_abs (abs_nonneg _) (by positivity)
      _ = 4 * Real.exp (b / 2) * Real.sqrt (ceU t) := by ring
  have hamgm : 4 * Real.exp (b / 2) * Real.sqrt (ceU t) ≤
      (K / 2) * ceU t + 8 * Real.exp b / K := by
    have hsq : 0 ≤ (K * Real.sqrt (ceU t) - 4 * Real.exp (b / 2)) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt (ceU t) ^ 2 = ceU t := Real.sq_sqrt (ceU_nonneg t)
    have hexp2 : Real.exp (b / 2) ^ 2 = Real.exp b := by rw [← Real.exp_nat_mul]; ring_nf
    have h1 : K ^ 2 * Real.sqrt (ceU t) ^ 2 + 16 * Real.exp (b / 2) ^ 2 -
        2 * K * (4 * Real.exp (b / 2) * Real.sqrt (ceU t)) =
        (K * Real.sqrt (ceU t) - 4 * Real.exp (b / 2)) ^ 2 := by ring
    rw [hsqrt, hexp2] at h1
    have hmul : K * (4 * Real.exp (b / 2) * Real.sqrt (ceU t)) ≤
        K * ((K / 2) * ceU t + 8 * Real.exp b / K) := by
      rw [mul_add, mul_div_cancel₀ _ hK.ne']
      linarith [hsq, h1]
    exact le_of_mul_le_mul_left hmul hK
  linarith

private lemma ce_barrier {a b K : ℝ} (ha : 0 ≤ a)
    (hua : ceU a < 1 / 2) (hκ : ∀ t ∈ Icc a b, ceKappa t = K)
    (hK : 4 * Real.exp (b / 2) < K) :
    ∀ t ∈ Icc a b, ceU t < 1 / 2 := by
  by_contra hnot
  push Not at hnot
  set S : Set ℝ := {t ∈ Icc a b | 1 / 2 ≤ ceU t}
  have hsub_Ici : Icc a b ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha)
  have hcont_ab : ContinuousOn ceU (Icc a b) := continuousOn_ceU.mono hsub_Ici
  have hSclosed : IsClosed S :=
    hcont_ab.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hScomp : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed fun _ ht ↦ ht.1
  obtain ⟨t₀, ht₀, ht₀_min⟩ := hScomp.exists_isMinOn hnot continuousOn_id
  have ht₀_gt : a < t₀ := by
    rcases eq_or_lt_of_le ht₀.1.1 with rfl | hgt
    · linarith [ht₀.2]
    · exact hgt
  have hlt_left : ∀ t ∈ Ico a t₀, ceU t < 1 / 2 := fun t ht ↦ by
    by_contra hge; push Not at hge
    have hmin : t₀ ≤ t := ht₀_min ⟨⟨ht.1, ht.2.le.trans ht₀.1.2⟩, hge⟩
    linarith [ht.2]
  have ht₀_eq : ceU t₀ = 1 / 2 := by
    refine le_antisymm ?_ ht₀.2
    have htend : Tendsto ceU (𝓝[<] t₀) (𝓝 (ceU t₀)) := by
      rw [← nhdsWithin_Ico_eq_nhdsLT ht₀_gt]
      exact (hcont_ab t₀ ht₀.1).mono_left
        (nhdsWithin_mono _ (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₀.1.2)))
    refine le_of_tendsto htend ?_
    filter_upwards [Ico_mem_nhdsLT ht₀_gt] with t ht
    exact (hlt_left t ht).le
  have hderiv := hasDerivAt_ceU_of_pos (lt_of_le_of_lt ha ht₀_gt)
  have hderiv_neg : 2 * Real.exp (t₀ / 2) * Real.sin (2 * ceTheta t₀) -
      (ceKappa t₀ / 2) * Real.sin (2 * ceTheta t₀) ^ 2 < 0 := by
    have hsin_sq : Real.sin (2 * ceTheta t₀) ^ 2 = 1 := by
      rw [Real.sin_two_mul]
      have hcs := Real.sin_sq_add_cos_sq (ceTheta t₀)
      have hc : Real.cos (ceTheta t₀) ^ 2 = 1 / 2 := ceU_apply t₀ ▸ ht₀_eq
      nlinarith
    have hexp : Real.exp (t₀ / 2) ≤ Real.exp (b / 2) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right ht₀.1.2 two_pos.le)
    have hsin_le : 2 * Real.exp (t₀ / 2) * Real.sin (2 * ceTheta t₀) ≤ 2 * Real.exp (b / 2) := by
      calc 2 * Real.exp (t₀ / 2) * Real.sin (2 * ceTheta t₀)
          ≤ 2 * Real.exp (t₀ / 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.sin_le_one _) (by positivity)
        _ ≤ 2 * Real.exp (b / 2) := by linarith
    rw [hκ t₀ ht₀.1, hsin_sq]
    linarith
  have hev_pos : ∀ᶠ t in 𝓝[<] t₀, (ceU t - ceU t₀) / (t - t₀) < 0 := by
    have hs : Tendsto (fun t ↦ (ceU t - ceU t₀) / (t - t₀)) (𝓝[≠] t₀)
        (𝓝 (2 * Real.exp (t₀ / 2) * Real.sin (2 * ceTheta t₀) -
          (ceKappa t₀ / 2) * Real.sin (2 * ceTheta t₀) ^ 2)) := by
      have hts : Tendsto (fun t ↦ slope ceU t₀ t) (𝓝[≠] t₀) _ := hderiv.tendsto_slope
      simpa only [slope_def_field] using hts
    exact (hs.mono_left (nhdsWithin_mono _ fun t ht ↦ ne_of_lt ht)).eventually
      (Iio_mem_nhds hderiv_neg)
  obtain ⟨t, ht_neg, ht_Ico⟩ := (hev_pos.and (Ico_mem_nhdsLT ht₀_gt)).exists
  have hnum_pos : 0 < ceU t - ceU t₀ := by
    by_contra hle; push Not at hle
    have := div_nonneg_of_nonpos hle (sub_neg.2 ht_Ico.2).le
    linarith
  linarith [hlt_left t ht_Ico]

private lemma ce_gronwall {a b K : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hK : 0 < K)
    (hκ : ∀ t ∈ Icc a b, ceKappa t = K) (hu : ∀ t ∈ Icc a b, ceU t ≤ 1 / 2) :
    ceU b ≤ Real.exp (-(K / 2) * (b - a)) * ceU a + 16 * Real.exp b / K ^ 2 ∧
      ∫ t in a..b, K * ceU t ≤ 2 * ceU a + 16 * (b - a) * Real.exp b / K := by
  set C : ℝ := 8 * Real.exp b / K
  set g : ℝ → ℝ := fun t ↦ Real.exp ((K / 2) * t) * ceU t - (2 * C / K) * Real.exp ((K / 2) * t)
  have hg_cont : ContinuousOn g (Icc a b) := by
    have hcont : ContinuousOn ceU (Icc a b) :=
      continuousOn_ceU.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))
    have hexp : Continuous (fun t : ℝ ↦ Real.exp ((K / 2) * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact (hexp.continuousOn.mul hcont).sub (continuousOn_const.mul hexp.continuousOn)
  have hg_le : g b ≤ g a := by
    have hsub := ce_image_sub_le (C := 0) hg_cont (g' := fun t ↦ Real.exp ((K / 2) * t) *
        (2 * Real.exp (t / 2) * Real.sin (2 * ceTheta t) -
          (ceKappa t / 2) * Real.sin (2 * ceTheta t) ^ 2 + (K / 2) * ceU t - C))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) hab
    · linarith
    · have he : HasDerivAt (fun s : ℝ ↦ Real.exp ((K / 2) * s))
          (Real.exp ((K / 2) * t) * (K / 2)) t := by
        simpa using ((hasDerivAt_id t).const_mul (K / 2)).exp
      have hd := (he.mul (hasDerivAt_ceU_of_pos (lt_of_le_of_lt ha ht.1))).sub
        (he.const_mul (2 * C / K))
      convert hd using 1
      field_simp [hK.ne']
      ring
    · have hquad := ceU_deriv_quad_le hK ht.2.le (hκ t (Ioo_subset_Icc_self ht))
        (hu t (Ioo_subset_Icc_self ht))
      have hnonpos : 2 * Real.exp (t / 2) * Real.sin (2 * ceTheta t) -
          (ceKappa t / 2) * Real.sin (2 * ceTheta t) ^ 2 + (K / 2) * ceU t - C ≤ 0 := by
        dsimp [C]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnonpos
  have hbound1 : ceU b ≤ Real.exp (-(K / 2) * (b - a)) * ceU a + 16 * Real.exp b / K ^ 2 := by
    have h1 : Real.exp ((K / 2) * b) * ceU b ≤
        Real.exp ((K / 2) * a) * ceU a + (2 * C / K) * Real.exp ((K / 2) * b) := by
      have h0 : 0 ≤ (2 * C / K) * Real.exp ((K / 2) * a) := by positivity
      dsimp [g] at hg_le
      linarith
    have hpos_b : 0 < Real.exp ((K / 2) * b) := Real.exp_pos _
    have hdiv : ceU b ≤ (Real.exp ((K / 2) * a) * ceU a + (2 * C / K) * Real.exp ((K / 2) * b)) /
        Real.exp ((K / 2) * b) := by
      rw [le_div_iff₀ hpos_b]
      linarith
    calc ceU b ≤ (Real.exp ((K / 2) * a) * ceU a + (2 * C / K) * Real.exp ((K / 2) * b)) /
          Real.exp ((K / 2) * b) := hdiv
      _ = Real.exp (-(K / 2) * (b - a)) * ceU a + 16 * Real.exp b / K ^ 2 := by
          have hexp_div : Real.exp ((K / 2) * a) / Real.exp ((K / 2) * b) =
              Real.exp (-(K / 2) * (b - a)) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [add_div, mul_div_right_comm, hexp_div, mul_div_cancel_right₀ _ hpos_b.ne']
          dsimp [C]; ring
  set u' : ℝ → ℝ := fun t ↦
    2 * Real.exp (t / 2) * Real.sin (2 * ceTheta t) -
      (ceKappa t / 2) * Real.sin (2 * ceTheta t) ^ 2
  have hu'_cont : ContinuousOn u' (Icc a b) := by
    have hth : ContinuousOn ceTheta (Icc a b) :=
      continuousOn_ceTheta.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))
    exact ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.div_const 2))).continuousOn.mul
        (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hth))).sub
      ((continuous_ceKappa.continuousOn.div_const 2).mul
        ((Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hth)).pow 2))
  have hu'_int : IntervalIntegrable u' volume a b :=
    (uIcc_of_le hab ▸ hu'_cont).intervalIntegrable
  have hu'_int_val : ∫ t in a..b, u' t = ceU b - ceU a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (continuousOn_ceU.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha)))
      (fun t ht ↦ hasDerivAt_ceU_of_pos (lt_of_le_of_lt ha ht.1)) hu'_int
  have hint_u : IntervalIntegrable (fun t ↦ K * ceU t) volume a b :=
    (uIcc_of_le hab ▸ (continuousOn_const.mul (continuousOn_ceU.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))))).intervalIntegrable
  have hmono : ∫ t in a..b, K * ceU t ≤ ∫ t in a..b, (2 * C - 2 * u' t) := by
    refine intervalIntegral.integral_mono_on hab hint_u
      (intervalIntegrable_const.sub (hu'_int.const_mul 2)) fun t ht ↦ ?_
    have hquad := ceU_deriv_quad_le hK ht.2 (hκ t ht) (hu t ht)
    dsimp [u', C] at hquad ⊢
    linarith
  have hbound2 : ∫ t in a..b, K * ceU t ≤ 2 * ceU a + 16 * (b - a) * Real.exp b / K := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hu'_int.const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hu'_int_val, smul_eq_mul] at hmono
    rw [intervalIntegral.integral_const_mul]
    have hub_nn : 0 ≤ ceU b := ceU_nonneg b
    have harith : (b - a) * (2 * (8 * Real.exp b / K)) = 16 * (b - a) * Real.exp b / K := by ring
    dsimp [C] at hmono
    linarith
  exact ⟨hbound1, hbound2⟩

/-- Initial Grönwall decay bound $u(10) \le e^{-20}$ over $[0, 10]$. -/
theorem ceU_ten_le : ceU 10 ≤ Real.exp (-20) := by
  set T₀ : ℝ := 10 - ceEta0
  have hT₀_pos : 0 < T₀ := by linarith [ceEta0_lt_one]
  have hκ0 : ∀ t ∈ Icc (0 : ℝ) T₀, ceKappa t = ceK0 := fun t ht ↦ by
    rw [ceKappa_eq_ceKappa0_of_lt (by linarith [ht.2, ceEta0_pos]), ceKappa0_apply]
    exact ceRamp_of_le ht.2
  have hderiv0 : HasDerivWithinAt ceU (2 - ceK0 / 2) (Ici 0) 0 := by
    have h := hasDerivWithinAt_ceU le_rfl
    have hk : ceKappa 0 = ceK0 := hκ0 0 ⟨le_rfl, hT₀_pos.le⟩
    have hsin : Real.sin (2 * ceTheta 0) = 1 := by
      rw [ceTheta_zero, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [zero_div, Real.exp_zero, hk, hsin] at h
    simpa using h
  have hslope0 : Tendsto (fun t ↦ (ceU t - 1 / 2) / (t - 0)) (𝓝[>] 0) (𝓝 (2 - ceK0 / 2)) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.1 hderiv0
    have hsub : Ioi (0 : ℝ) ⊆ Ici 0 \ {0} := fun t ht ↦ ⟨ht.le, ne_of_gt ht⟩
    have hfun : (fun t ↦ (ceU t - 1 / 2) / (t - 0)) = slope ceU 0 := funext fun t ↦ by
      rw [slope_def_field, ceU_zero]
    rw [hfun]
    exact hs.mono_left (nhdsWithin_mono _ hsub)
  have hev_lt : ∀ᶠ t in 𝓝[>] 0, (ceU t - 1 / 2) / (t - 0) < 0 :=
    hslope0.eventually (Iio_mem_nhds (by rw [ceK0_def]; norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_lt
  obtain ⟨ε, hε, hmem⟩ := hev_lt
  set s₀ : ℝ := min (ε / 2) (T₀ / 2)
  have hs₀_gt : 0 < s₀ := by positivity
  have hs₀_lt : ∀ {t : ℝ}, 0 < t → t ≤ s₀ → (ceU t - 1 / 2) / (t - 0) < 0 := fun {t} ht0 hts ↦ by
    have hdist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith [hts, min_le_left (ε / 2) (T₀ / 2)]
    exact hmem hdist ht0
  have hu_le_s₀ : ∀ t ∈ Icc (0 : ℝ) s₀, ceU t ≤ 1 / 2 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [ceU_zero]
    · have hdiv_neg := hs₀_lt hpos ht.2
      by_contra hge; push Not at hge
      have := div_nonneg (by linarith : 0 ≤ ceU t - 1 / 2) hpos.le
      rw [sub_zero] at hdiv_neg; linarith
  have hus₀_lt : ceU s₀ < 1 / 2 := by
    have hdiv_neg := hs₀_lt hs₀_gt le_rfl
    by_contra hge; push Not at hge
    have := div_nonneg (by linarith : 0 ≤ ceU s₀ - 1 / 2) hs₀_gt.le
    rw [sub_zero] at hdiv_neg; linarith
  have hK_gt : 4 * Real.exp (T₀ / 2) < ceK0 := by
    have hexp : Real.exp (T₀ / 2) ≤ Real.exp 5 := Real.exp_le_exp.2 (by linarith [ceEta0_pos])
    rw [ceK0_def]
    linarith [exp_five_lt_150, show 4 * (150 : ℝ) < 10 ^ 8 by norm_num]
  have hbar := ce_barrier hs₀_gt.le hus₀_lt (fun t ht ↦ hκ0 t ⟨hs₀_gt.le.trans ht.1, ht.2⟩) hK_gt
  have hu_T₀ : ∀ t ∈ Icc (0 : ℝ) T₀, ceU t ≤ 1 / 2 := fun t ht ↦ by
    rcases le_or_gt t s₀ with h | h
    · exact hu_le_s₀ t ⟨ht.1, h⟩
    · exact (hbar t ⟨h.le, ht.2⟩).le
  have hgron := (ce_gronwall le_rfl hT₀_pos.le (by rw [ceK0_def]; norm_num) hκ0 hu_T₀).1
  rw [ceU_zero] at hgron
  have hexp10 : Real.exp T₀ ≤ 22500 := by
    have h1 : Real.exp T₀ ≤ Real.exp 10 := Real.exp_le_exp.2 (by linarith [ceEta0_pos])
    have h2 : Real.exp 10 = Real.exp 5 ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp 5 ^ 2 < 150 ^ 2 :=
      pow_lt_pow_left₀ exp_five_lt_150 (Real.exp_pos 5).le (by norm_num)
    linarith [show (150 : ℝ) ^ 2 = 22500 by norm_num]
  have hexp20_lb : (1 / 3 : ℝ) * (1 / 10 ^ 9) ≤ (1 / 3 : ℝ) * Real.exp (-20) := by
    have h20 : Real.exp 20 = Real.exp 5 ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
    have h20_lt : Real.exp 20 < 150 ^ 4 :=
      h20 ▸ pow_lt_pow_left₀ exp_five_lt_150 (Real.exp_pos 5).le (by norm_num)
    have hneg20 : (1 / 150 ^ 4 : ℝ) < Real.exp (-20) := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (by positivity) (by positivity)]; exact h20_lt
    linarith [show (1 / 10 ^ 9 : ℝ) ≤ (1 / 150 ^ 4 : ℝ) by norm_num]
  have hterm1 : Real.exp (-(ceK0 / 2) * (T₀ - 0)) * (1 / 2) ≤ (1 / 3 : ℝ) * Real.exp (-20) := by
    rw [ceK0_def]
    have hx : (4 * 10 ^ 8 : ℝ) ≤ ((10 ^ 8 : ℝ) / 2) * (T₀ - 0) := by
      have : 9 < T₀ := by linarith [ceEta0_lt_one]
      nlinarith
    have hexp_ge : 1 + (((10 ^ 8 : ℝ) / 2) * (T₀ - 0)) ^ 2 / 2 ≤
        Real.exp (((10 ^ 8 : ℝ) / 2) * (T₀ - 0)) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := ((10 ^ 8 : ℝ) / 2) * (T₀ - 0)) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at hsum
      linarith
    have hinv : Real.exp (-((10 ^ 8 : ℝ) / 2) * (T₀ - 0)) ≤ (1 / 3 : ℝ) * (1 / 10 ^ 9) := by
      rw [show -((10 ^ 8 : ℝ) / 2) * (T₀ - 0) = -(((10 ^ 8 : ℝ) / 2) * (T₀ - 0)) by ring,
        Real.exp_neg]
      have hsq : (10 ^ 16 : ℝ) ≤ (((10 ^ 8 : ℝ) / 2) * (T₀ - 0)) ^ 2 / 2 := by nlinarith
      have hden : 3 * (10 ^ 9 : ℝ) ≤ Real.exp (((10 ^ 8 : ℝ) / 2) * (T₀ - 0)) := by linarith
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hden (by positivity : 0 ≤ (1 / 3 : ℝ) * (1 / 10 ^ 9)),
        show (1 : ℝ) ≤ (3 * 10 ^ 9 : ℝ) * ((1 / 3 : ℝ) * (1 / 10 ^ 9)) by norm_num]
    nlinarith [Real.exp_pos (-((10 ^ 8 : ℝ) / 2) * (T₀ - 0))]
  have hterm2 : 16 * Real.exp T₀ / ceK0 ^ 2 ≤ (1 / 3 : ℝ) * Real.exp (-20) := by
    rw [ceK0_def]
    have h1 : 16 * Real.exp T₀ / (10 ^ 8 : ℝ) ^ 2 ≤ 16 * 22500 / (10 ^ 8) ^ 2 := by gcongr
    linarith [show (16 * 22500 / (10 ^ 8) ^ 2 : ℝ) ≤ (1 / 3 : ℝ) * (1 / 10 ^ 9) by norm_num]
  have hterm3 : 2 * Real.exp (10 / 2) * (10 - T₀) ≤ (1 / 3 : ℝ) * Real.exp (-20) := by
    rw [show 10 - T₀ = ceEta0 by ring, show (10 : ℝ) / 2 = 5 by norm_num]
    have h30 : Real.exp (-30 : ℝ) = Real.exp (-10) * Real.exp (-20) := by
      rw [← Real.exp_add]; ring_nf
    have h510 : 2 * Real.exp 5 * Real.exp (-10) ≤ 1 / 3 := by
      have hnum : 2 * 150 * ((1 / 143 : ℝ) ^ 2) ≤ 1 / 3 := by norm_num
      nlinarith [exp_five_lt_150, exp_neg_ten_lt, Real.exp_pos 5, Real.exp_pos (-10 : ℝ)]
    rw [ceEta0_def, h30, ← mul_assoc]; nlinarith [Real.exp_pos (-20 : ℝ)]
  have hramp := ceU_sub_le_of_le hT₀_pos.le (by linarith [ceEta0_pos] : T₀ ≤ 10)
  linarith

private lemma ce_step_n_phase {n : ℕ} (hn : 10 ≤ n) (hun : ceU n ≤ Real.exp (-2 * (n : ℝ))) :
    (∃ t ∈ Icc (n : ℝ) (n + ceDelta n), ceU t = 1) ∧
      ceU (n + ceDelta n) ≤ 729 * Real.exp (-(n : ℝ)) ∧
      ∫ t in (n : ℝ)..(n + ceDelta n), ceKappa t * ceU t ≤ 2 * ceDelta n := by
  set d : ℝ := ceDelta n
  have hd_pos : 0 < d := ceDelta_pos n
  have hη_pos : 0 < ceEta n := ceEta_pos n
  have hdη_lt : d + 2 * ceEta n < 1 / 10 := ceDelta_add_two_eta_lt hn
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hκ1 : ∀ t ∈ Icc (n : ℝ) (n + d), ceKappa t = 2 := fun t ht ↦ by
    rw [ceKappa_eq_ceKappaStep hn ht.1 (by linarith [ht.2, hη_pos, hdη_lt]), ceKappaStep_apply]
    split_ifs with h
    · exact ceRamp_of_le (by linarith [ht.2])
    · exact absurd (by linarith [ht.2, hη_pos] : t - n ≤ d + ceEta n) h
  have hθ_diff : ContinuousOn ceTheta (Icc (n : ℝ) (n + d)) :=
    continuousOn_ceTheta.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hn_nn))
  have hθ_deriv_cont : ContinuousOn (fun t ↦ ceVec t (ceTheta t)) (Icc (n : ℝ) (n + d)) := by
    simp only [ceVec_apply]
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.div_const 2))).continuousOn.add
      ((continuous_ceKappa.continuousOn.div_const 2).mul
        (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hθ_diff))))
  have hθ_int_able : IntervalIntegrable (fun t ↦ ceVec t (ceTheta t)) volume n (n + d) := by
    have hcont' : ContinuousOn (fun t ↦ ceVec t (ceTheta t)) (uIcc (n : ℝ) (n + d)) := by
      rwa [uIcc_of_le (by linarith)]
    exact hcont'.intervalIntegrable
  have hθ_int : ∫ t in (n : ℝ)..(n + d), ceVec t (ceTheta t) = ceTheta (n + d) - ceTheta n :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hθ_diff
      (fun t ht ↦ hasDerivAt_ceTheta_of_pos (lt_of_le_of_lt hn_nn ht.1)) hθ_int_able
  have hθ_drop : ceTheta (n + d) - ceTheta n ≤ -((3 / 2 : ℝ) * Real.pi) := by
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp ((n : ℝ) / 2) :=
      le_trans (by linarith [exp_five_gt_143] : (2 : ℝ) ≤ Real.exp 5)
        (Real.exp_le_exp.2 (by have : (10 : ℝ) ≤ n := Nat.cast_le.2 hn; linarith))
    have hle : ∀ t ∈ Icc (n : ℝ) (n + d),
        ceVec t (ceTheta t) ≤ -(3 / 2 : ℝ) * Real.exp ((n : ℝ) / 2) := fun t ht ↦ by
      rw [ceVec_apply, hκ1 t ht]
      have hexp_t : Real.exp ((n : ℝ) / 2) ≤ Real.exp (t / 2) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right ht.1 two_pos.le)
      linarith [Real.sin_le_one (2 * ceTheta t)]
    have hm := intervalIntegral.integral_mono_on (by linarith) hθ_int_able
      (intervalIntegrable_const (μ := volume)) hle
    rw [hθ_int, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hm
    have hprod : d * Real.exp ((n : ℝ) / 2) = Real.pi := by
      dsimp [d]; rw [ceDelta_apply]
      rw [mul_assoc, ← Real.exp_add, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring,
        Real.exp_zero, mul_one]
    nlinarith
  have hexists_one : ∃ t ∈ Icc (n : ℝ) (n + d), ceU t = 1 := by
    set k : ℤ := Int.floor (ceTheta n / Real.pi)
    have hk_le : (k : ℝ) * Real.pi ≤ ceTheta n :=
      (le_div_iff₀ Real.pi_pos).1 (Int.floor_le (ceTheta n / Real.pi))
    have hk_gt : ceTheta (n + d) ≤ (k : ℝ) * Real.pi := by
      have h1 : ceTheta n - Real.pi < (k : ℝ) * Real.pi := by
        have := (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one (ceTheta n / Real.pi))
        linarith
      linarith [Real.pi_pos]
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' (by linarith) hθ_diff ⟨hk_gt, hk_le⟩
    refine ⟨t, ht, ?_⟩
    rw [ceU_apply, hteq, Real.cos_int_mul_pi, sq, ← mul_zpow]
    norm_num
  have hphase_err : |ceTheta n - ceTheta (n + d) - 2 * Real.pi| ≤ 26 * Real.exp (-(n : ℝ) / 2) := by
    have hconst : ∫ _ in (n : ℝ)..(n + d), (2 * Real.exp ((n : ℝ) / 2)) = 2 * Real.pi := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
      dsimp [d]; rw [ceDelta_apply]
      rw [show Real.pi * Real.exp (-(n : ℝ) / 2) * (2 * Real.exp ((n : ℝ) / 2)) =
          2 * Real.pi * (Real.exp (-(n : ℝ) / 2) * Real.exp ((n : ℝ) / 2)) by ring,
        ← Real.exp_add, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.exp_zero, mul_one]
    have hdiff_int : ceTheta (n + d) - ceTheta n + 2 * Real.pi =
        ∫ t in (n : ℝ)..(n + d), (ceVec t (ceTheta t) + 2 * Real.exp ((n : ℝ) / 2)) := by
      rw [intervalIntegral.integral_add hθ_int_able intervalIntegrable_const, hθ_int, hconst]
    have hpt_bound : ∀ t ∈ Icc (n : ℝ) (n + d),
        |ceVec t (ceTheta t) + 2 * Real.exp ((n : ℝ) / 2)| ≤ 8 := fun t ht ↦ by
      rw [ceVec_apply, hκ1 t ht]
      have hexp_bound : Real.exp ((t - n) / 2) - 1 ≤ t - n := by
        have h := Real.exp_bound' (n := 1) (by linarith [ht.1] : 0 ≤ (t - n) / 2)
          (by linarith [ht.2, ceDelta_lt_40th hn] : (t - n) / 2 ≤ 1) one_pos
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          pow_one, Nat.factorial_one, mul_one] at h
        linarith
      have hexp_diff : 0 ≤ Real.exp (t / 2) - Real.exp ((n : ℝ) / 2) :=
        sub_nonneg.2 (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ht.1 two_pos.le))
      have hexp_up : Real.exp (t / 2) - Real.exp ((n : ℝ) / 2) ≤ Real.pi := by
        have hmul : Real.exp (t / 2) - Real.exp ((n : ℝ) / 2) =
            Real.exp ((n : ℝ) / 2) * (Real.exp ((t - n) / 2) - 1) := by
          rw [mul_sub, ← Real.exp_add, mul_one]; congr 1; ring_nf
        rw [hmul]
        calc Real.exp ((n : ℝ) / 2) * (Real.exp ((t - n) / 2) - 1)
            ≤ Real.exp ((n : ℝ) / 2) * (t - n) :=
              mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos _).le
          _ ≤ Real.exp ((n : ℝ) / 2) * d :=
              mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.exp_pos _).le
          _ = Real.pi := by
              dsimp [d]; rw [ceDelta_apply]
              rw [mul_comm Real.pi _, ← mul_assoc, ← Real.exp_add,
                show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.exp_zero, one_mul]
      rw [show -2 * Real.exp (t / 2) + (2 / 2 : ℝ) * Real.sin (2 * ceTheta t) +
          2 * Real.exp ((n : ℝ) / 2) =
          -2 * (Real.exp (t / 2) - Real.exp ((n : ℝ) / 2)) + Real.sin (2 * ceTheta t) by ring]
      have h1 : |-2 * (Real.exp (t / 2) - Real.exp ((n : ℝ) / 2)) + Real.sin (2 * ceTheta t)| ≤
          2 * Real.pi + 1 :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_nonneg hexp_diff]
          linarith [Real.abs_sin_le_one (2 * ceTheta t)])
      linarith [Real.pi_lt_d4]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ)) (b := n + d)
      (C := 8) (f := fun t ↦ ceVec t (ceTheta t) + 2 * Real.exp ((n : ℝ) / 2)) fun t ht ↦ by
        rw [uIoc_of_le (by linarith)] at ht
        rw [Real.norm_eq_abs]
        exact hpt_bound t (Ioc_subset_Icc_self ht)
    rw [← hdiff_int, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hd_pos] at hnorm
    rw [show |ceTheta n - ceTheta (n + d) - 2 * Real.pi| =
        |ceTheta (n + d) - ceTheta n + 2 * Real.pi| by rw [← abs_neg]; congr 1; ring]
    calc |ceTheta (n + d) - ceTheta n + 2 * Real.pi| ≤ 8 * d := hnorm
      _ = 8 * Real.pi * Real.exp (-(n : ℝ) / 2) := by dsimp [d]; rw [ceDelta_apply]; ring
      _ ≤ 26 * Real.exp (-(n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) (Real.exp_pos _).le
  have hcos_n : |Real.cos (ceTheta n)| ≤ Real.exp (-(n : ℝ) / 2) := by
    have hsq : Real.cos (ceTheta n) ^ 2 ≤ Real.exp (-(n : ℝ) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring]
      exact (ceU_apply n ▸ hun).trans (Real.exp_le_exp.2 (by linarith))
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq (Real.exp_pos _).le)
  have hcos_nd : |Real.cos (ceTheta (n + d))| ≤ 27 * Real.exp (-(n : ℝ) / 2) := by
    have hlip := Real.abs_cos_sub_cos_le (ceTheta (n + d)) (ceTheta n - 2 * Real.pi)
    rw [Real.cos_sub_two_pi, show |ceTheta (n + d) - (ceTheta n - 2 * Real.pi)| =
        |ceTheta n - ceTheta (n + d) - 2 * Real.pi| by rw [← abs_neg]; congr 1; ring] at hlip
    calc |Real.cos (ceTheta (n + d))|
        ≤ |Real.cos (ceTheta (n + d)) - Real.cos (ceTheta n)| + |Real.cos (ceTheta n)| := by
          simpa using abs_add_le
            (Real.cos (ceTheta (n + d)) - Real.cos (ceTheta n)) (Real.cos (ceTheta n))
      _ ≤ 26 * Real.exp (-(n : ℝ) / 2) + Real.exp (-(n : ℝ) / 2) :=
          add_le_add (hlip.trans hphase_err) hcos_n
      _ = 27 * Real.exp (-(n : ℝ) / 2) := by ring
  have hu_nd : ceU (n + d) ≤ 729 * Real.exp (-(n : ℝ)) := by
    have hsq : Real.cos (ceTheta (n + d)) ^ 2 ≤ (27 * Real.exp (-(n : ℝ) / 2)) ^ 2 :=
      sq_le_sq' (abs_le.1 hcos_nd).1 (abs_le.1 hcos_nd).2
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring] at hsq
    simpa [ceU_apply, show (27 : ℝ) ^ 2 = 729 by norm_num] using hsq
  have hI1 : ∫ t in (n : ℝ)..(n + d), ceKappa t * ceU t ≤ 2 * d := by
    have hcont : ContinuousOn (fun t ↦ ceKappa t * ceU t) (uIcc (n : ℝ) (n + d)) := by
      rw [uIcc_of_le (by linarith)]
      exact continuous_ceKappa.continuousOn.mul
        (continuousOn_ceU.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hn_nn)))
    have hm := intervalIntegral.integral_mono_on (by linarith) hcont.intervalIntegrable
      (intervalIntegrable_const (μ := volume) (c := (2 : ℝ))) fun t ht ↦ by
        rw [hκ1 t ht]; linarith [ceU_le_one t]
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hm
    linarith
  exact ⟨hexists_one, hu_nd, hI1⟩

private lemma ce_step_n_gronwall {n : ℕ} (hn : 10 ≤ n)
    (hu_nd : ceU (n + ceDelta n) ≤ 729 * Real.exp (-(n : ℝ))) :
    ceU (n + 1) ≤ Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) ∧
      ∫ t in (n + ceDelta n + ceEta n)..(n + 1 - ceEta n), ceKappa t * ceU t ≤
        1460 * Real.exp (-(n : ℝ)) + 16 * Real.exp ((n : ℝ) + 1) / ceKn n := by
  set d : ℝ := ceDelta n; set η : ℝ := ceEta n; set K : ℝ := ceKn n
  set a_n : ℝ := n + d + η; set b_n : ℝ := n + 1 - η
  have hη_pos : 0 < η := ceEta_pos n
  have hdη_lt : d + 2 * η < 1 / 10 := ceDelta_add_two_eta_lt hn
  have hn10 : (10 : ℝ) ≤ n := Nat.cast_le.2 hn
  have hK_pos : 0 < K := by dsimp [K]; rw [ceKn_apply]; positivity
  have hab : a_n ≤ b_n := by dsimp [a_n, b_n]; linarith [ceDelta_pos n]
  have hb_nn : 0 ≤ b_n := by dsimp [b_n]; linarith [ceEta_lt_1000th hn]
  have hu_a : ceU a_n ≤ 730 * Real.exp (-(n : ℝ)) := by
    have hr := ceU_sub_le_of_le (a := (n : ℝ) + d) (b := a_n)
      (by linarith [ceDelta_pos n]) (by dsimp [a_n]; linarith)
    rw [show a_n - ((n : ℝ) + d) = η by dsimp [a_n]; ring] at hr
    have hexp_ramp : 2 * Real.exp (a_n / 2) * η ≤ Real.exp (-(n : ℝ)) := by
      have hexp1 : Real.exp (a_n / 2) ≤ Real.exp ((n + 1) / 2) :=
        Real.exp_le_exp.2 (by dsimp [a_n]; linarith)
      have hexp_p : Real.exp ((n + 1) / 2) * η = Real.exp (-3.5 * (n : ℝ) - 19.5) := by
        dsimp [η]; rw [ceEta_apply, ← Real.exp_add]; congr 1; ring
      have hlt : Real.exp (-3.5 * (n : ℝ) - 19.5) ≤ Real.exp (-2 * (n : ℝ) - 19.5) :=
        Real.exp_le_exp.2 (by linarith)
      have h2 : 2 * Real.exp (-2 * (n : ℝ) - 19.5) ≤ Real.exp (-(n : ℝ)) := by
        have hsp : Real.exp (-2 * (n : ℝ) - 19.5) =
            Real.exp (-(n : ℝ) - 19.5) * Real.exp (-(n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hlt5 : Real.exp (-(n : ℝ) - 19.5) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
        rw [hsp]; nlinarith [exp_neg_five_lt, Real.exp_pos (-(n : ℝ))]
      nlinarith [hη_pos]
    linarith
  have hua_lt : ceU a_n < 1 / 2 := by
    have hexp10 : Real.exp (-(n : ℝ)) ≤ Real.exp (-10) := Real.exp_le_exp.2 (by linarith)
    nlinarith [exp_neg_ten_lt]
  have hκ3 : ∀ t ∈ Icc a_n b_n, ceKappa t = K := fun t ht ↦ by
    rw [ceKappa_eq_ceKappaStep hn (by linarith [ht.1, ceDelta_pos n]) (by linarith [ht.2]),
      ceKappaStep_apply]
    split_ifs with h
    · exact ceRamp_of_ge (lt_add_of_pos_right _ hη_pos) (by dsimp [a_n] at ht; linarith [ht.1])
    · exact ceRamp_of_le (by dsimp [b_n] at ht; linarith [ht.2])
  have hK_gt : 4 * Real.exp (b_n / 2) < K := by
    have hbn : Real.exp (b_n / 2) ≤ Real.exp (((n : ℝ) + 1) / 2) :=
      Real.exp_le_exp.2 (by dsimp [b_n]; linarith)
    have hexp1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have h := lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hsplit : Real.exp (((n : ℝ) + 1) / 2) = Real.exp ((n : ℝ) / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3n : 8 * Real.exp ((n : ℝ) / 2) < Real.exp (3 * (n : ℝ)) := by
      have h1 : Real.exp ((n : ℝ) / 2) * 8 ≤ Real.exp ((n : ℝ) / 2) * Real.exp 5 :=
        mul_le_mul_of_nonneg_left (by linarith [exp_five_gt_143]) (Real.exp_pos _).le
      have h2 : Real.exp ((n : ℝ) / 2) * Real.exp 5 =
          Real.exp ((n : ℝ) / 2 + 5) := (Real.exp_add _ _).symm
      have h3 := Real.exp_lt_exp.2 (by linarith : (n : ℝ) / 2 + 5 < 3 * (n : ℝ))
      linarith
    dsimp [K]; rw [ceKn_apply]; nlinarith [Real.exp_pos ((n : ℝ) / 2)]
  have hu3_le : ∀ t ∈ Icc a_n b_n, ceU t ≤ 1 / 2 := fun t ht ↦
    (ce_barrier (by dsimp [a_n]; linarith [ceDelta_pos n]) hua_lt hκ3 hK_gt t ht).le
  have hgron3 := ce_gronwall (by dsimp [a_n]; linarith [ceDelta_pos n]) hab hK_pos hκ3 hu3_le
  have h_succ_le : ceU (n + 1) ≤ Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) := by
    have hK3n : Real.exp (3 * (n : ℝ)) ≤ K := by dsimp [K]; rw [ceKn_apply]; linarith
    have hexp_len :
        Real.exp (-(K / 2) * (b_n - a_n)) ≤ Real.exp (-(Real.exp (3 * (n : ℝ)) / 4)) :=
      Real.exp_le_exp.2 (by dsimp [a_n, b_n]; nlinarith)
    have hrec1 : Real.exp (-(Real.exp (3 * (n : ℝ)) / 4)) ≤ 4 * Real.exp (-3 * (n : ℝ)) := by
      rw [Real.exp_neg, show -3 * (n : ℝ) = -(3 * (n : ℝ)) by ring, Real.exp_neg]
      have h1 : Real.exp (3 * (n : ℝ)) / 4 ≤ Real.exp (Real.exp (3 * (n : ℝ)) / 4) := by
        linarith [Real.add_one_le_exp (Real.exp (3 * (n : ℝ)) / 4)]
      rw [show (4 : ℝ) * (Real.exp (3 * (n : ℝ)))⁻¹ = (Real.exp (3 * (n : ℝ)) / 4)⁻¹ by ring]
      exact inv_anti₀ (by positivity) h1
    have hrec2 : 16 * Real.exp b_n / K ^ 2 ≤ 16 * Real.exp 1 * Real.exp (-5 * (n : ℝ)) := by
      have hbn : Real.exp b_n ≤ Real.exp ((n : ℝ) + 1) :=
        Real.exp_le_exp.2 (by dsimp [b_n]; linarith)
      have hK2 : Real.exp (6 * (n : ℝ)) ≤ K ^ 2 := by
        have h2 := pow_le_pow_left₀ (Real.exp_pos _).le hK3n 2
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 * (n : ℝ)) = 6 * (n : ℝ) by ring] at h2
        exact h2
      have hdiv : 16 * Real.exp b_n / K ^ 2 ≤
          16 * Real.exp ((n : ℝ) + 1) / Real.exp (6 * (n : ℝ)) :=
        div_le_div₀ (by positivity) (by linarith) (Real.exp_pos _) hK2
      have heq : 16 * Real.exp ((n : ℝ) + 1) / Real.exp (6 * (n : ℝ)) =
          16 * Real.exp 1 * Real.exp (-5 * (n : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc 16 _ _, ← Real.exp_add,
          show (n : ℝ) + 1 + -(6 * (n : ℝ)) = 1 + -5 * (n : ℝ) by ring, Real.exp_add]; ring
      linarith
    have hramp4 := ceU_sub_le_of_le hb_nn (by dsimp [b_n]; linarith : b_n ≤ n + 1)
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hramp4_bound :
        2 * Real.exp (((n : ℝ) + 1) / 2) * η ≤ 6 * Real.exp (-3 * (n : ℝ) - 20) := by
      have hexp_half : Real.exp (((n : ℝ) + 1) / 2) ≤ Real.exp ((n : ℝ) + 1) :=
        Real.exp_le_exp.2 (by linarith)
      have hmul : Real.exp ((n : ℝ) + 1) * η = Real.exp 1 * Real.exp (-3 * (n : ℝ) - 20) := by
        dsimp [η]; rw [ceEta_apply, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      nlinarith [hη_pos, Real.exp_pos (-3 * (n : ℝ) - 20)]
    have hub_le :
        ceU b_n ≤ 4 * Real.exp (-3 * (n : ℝ)) + 16 * Real.exp 1 * Real.exp (-5 * (n : ℝ)) := by
      have hua1 : ceU a_n ≤ 1 := ceU_le_one _
      nlinarith [hgron3.1, Real.exp_pos (-(K / 2) * (b_n - a_n))]
    have htot : ceU (n + 1) ≤ (4 + 48 + 6) * Real.exp (-3 * (n : ℝ)) := by
      have h2 : Real.exp (-5 * (n : ℝ)) ≤ Real.exp (-3 * (n : ℝ)) := Real.exp_le_exp.2 (by linarith)
      have h3 : Real.exp (-3 * (n : ℝ) - 20) ≤ Real.exp (-3 * (n : ℝ)) :=
        Real.exp_le_exp.2 (by linarith)
      dsimp [b_n] at hramp4; nlinarith [Real.exp_pos (-5 * (n : ℝ)), Real.exp_pos (-3 * (n : ℝ))]
    norm_num at htot
    have hexp_n10 : Real.exp (-(n : ℝ)) < 1 / 20000 := by
      have hle : Real.exp (-(n : ℝ)) ≤ Real.exp (-10) := Real.exp_le_exp.2 (by linarith)
      linarith [exp_neg_ten_lt, show (1 / 143 : ℝ) ^ 2 < 1 / 20000 by norm_num]
    have hexp_m2 : (1 / 8 : ℝ) < Real.exp (-2) := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 < 8 := by
        have hsq := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 2 ≠ 0)
        rw [← Real.exp_nat_mul] at hsq; linarith [show (2.72 : ℝ) ^ 2 < 8 by norm_num]
      rw [Real.exp_neg, one_div]; exact inv_lt_inv₀ (by positivity) (by positivity) |>.2 h2
    have hsplit_3n : (58 : ℝ) * Real.exp (-(3 * (n : ℝ))) =
        (58 * Real.exp (-(n : ℝ))) * Real.exp (-2 * (n : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add, show -(n : ℝ) + -2 * (n : ℝ) = -(3 * (n : ℝ)) by ring]
    have hfinal_exp :
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) = Real.exp (-2) * Real.exp (-2 * (n : ℝ)) := by
      rw [← Real.exp_add]; push_cast; congr 1; ring
    rw [hfinal_exp, ceU_apply]; rw [hsplit_3n] at htot; nlinarith [Real.exp_pos (-2 * (n : ℝ))]
  have hI3 : ∫ t in a_n..b_n, ceKappa t * ceU t ≤
      1460 * Real.exp (-(n : ℝ)) + 16 * Real.exp ((n : ℝ) + 1) / K := by
    have heq : ∫ t in a_n..b_n, ceKappa t * ceU t = ∫ t in a_n..b_n, K * ceU t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hab] at ht; rw [hκ3 t ht]
    rw [heq]
    have hba1 : b_n - a_n ≤ 1 := by dsimp [a_n, b_n]; linarith [ceDelta_pos n]
    have hexp_bn : Real.exp b_n ≤ Real.exp ((n : ℝ) + 1) :=
      Real.exp_le_exp.2 (by dsimp [b_n]; linarith)
    have h1 : 16 * (b_n - a_n) * Real.exp b_n / K ≤ 16 * Real.exp ((n : ℝ) + 1) / K :=
      div_le_div_of_nonneg_right (by nlinarith [Real.exp_pos b_n]) hK_pos.le
    linarith [hgron3.2]
  exact ⟨h_succ_le, hI3⟩

/-- Inductive unit-interval step on $[n, n + 1]$ ($n \ge 10$): propagates
$u(n) \le e^{-2 n}$ to $u(n + 1) \le e^{-2 (n + 1)}$, produces a point $t_n \in [n, n + \delta_n]$
with $u(t_n) = 1$, and bounds $\int_n^{n + 1} \kappa(t) u(t)\,dt$. -/
theorem ce_step_n {n : ℕ} (hn : 10 ≤ n) (hun : ceU n ≤ Real.exp (-2 * (n : ℝ))) :
    ceU (n + 1) ≤ Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) ∧
      (∃ t ∈ Icc (n : ℝ) (n + ceDelta n), ceU t = 1) ∧
      ∫ t in (n : ℝ)..(n + 1), ceKappa t * ceU t ≤
        2 * ceDelta n + 6 * Real.exp (-(n : ℝ) - 20) +
          1460 * Real.exp (-(n : ℝ)) + 16 * Real.exp ((n : ℝ) + 1) / ceKn n := by
  obtain ⟨hexists_one, hu_nd, hI1⟩ := ce_step_n_phase hn hun
  obtain ⟨h_succ_le, hI3⟩ := ce_step_n_gronwall hn hu_nd
  set d : ℝ := ceDelta n; set η : ℝ := ceEta n; set K : ℝ := ceKn n
  set a_n : ℝ := n + d + η; set b_n : ℝ := n + 1 - η
  have hd_pos : 0 < d := ceDelta_pos n
  have hη_pos : 0 < η := ceEta_pos n
  have hdη_lt : d + 2 * η < 1 / 10 := ceDelta_add_two_eta_lt hn
  have hn10 : (10 : ℝ) ≤ n := Nat.cast_le.2 hn
  have hn_nn : (0 : ℝ) ≤ n := by linarith
  have hK_pos : 0 < K := by dsimp [K]; rw [ceKn_apply]; positivity
  have hcont_int' : ContinuousOn (fun t ↦ ceKappa t * ceU t) (uIcc (n : ℝ) (n + 1)) := by
    rw [uIcc_of_le (by linarith)]
    exact continuous_ceKappa.continuousOn.mul
      (continuousOn_ceU.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hn_nn)))
  have hint_full : IntervalIntegrable (fun t ↦ ceKappa t * ceU t) volume n (n + 1) :=
    hcont_int'.intervalIntegrable
  have hm1 : n + d ∈ uIcc (n : ℝ) (n + 1) := by
    rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hint_right1 := hint_full.mono_set (uIcc_subset_uIcc_right hm1)
  have hm2 : a_n ∈ uIcc (n + d) (n + 1) := by
    rw [uIcc_of_le (by linarith)]; dsimp [a_n]; exact ⟨by linarith, by linarith⟩
  have hint_right2 := hint_right1.mono_set (uIcc_subset_uIcc_right hm2)
  have hm3 : b_n ∈ uIcc a_n (n + 1) := by
    rw [uIcc_of_le (by dsimp [a_n]; linarith)]; dsimp [a_n, b_n]; exact ⟨by linarith, by linarith⟩
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_full.mono_set (uIcc_subset_uIcc_left hm1)) hint_right1
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_right1.mono_set (uIcc_subset_uIcc_left hm2)) hint_right2
  have hsp3 := intervalIntegral.integral_add_adjacent_intervals
    (hint_right2.mono_set (uIcc_subset_uIcc_left hm3))
    (hint_right2.mono_set (uIcc_subset_uIcc_right hm3))
  have hκ_le_step : ∀ t ∈ Icc (n : ℝ) (n + 1), ceKappa t ≤ K := fun t ht ↦ by
    rw [ceKappa_eq_ceKappaStep hn ht.1 ht.2, ceKappaStep_apply]; split_ifs
    · exact (ceRamp_mem_Icc_of_le (lt_add_of_pos_right _ (ceEta_pos n))
        (by rw [ceKn_apply]; linarith [(Real.exp_pos (3 * (n : ℝ))).le])).2
    · exact (ceRamp_mem_Icc_of_ge (sub_lt_self _ (ceEta_pos n))
        (by rw [ceKn_apply]; linarith [(Real.exp_pos (3 * (n : ℝ))).le])).2
  have hKη_le : K * η ≤ 3 * Real.exp (-(n : ℝ) - 20) := by
    dsimp [K, η]; rw [ceKn_apply, ceEta_apply]
    have h1 : (2 : ℝ) ≤ Real.exp (3 * (n : ℝ)) :=
      le_trans (by linarith [exp_five_gt_143] : (2 : ℝ) ≤ Real.exp 5)
        (Real.exp_le_exp.2 (by linarith))
    have hmul : 2 * Real.exp (3 * (n : ℝ)) * Real.exp (-4 * (n : ℝ) - 20) =
        2 * Real.exp (-(n : ℝ) - 20) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hle1 : (2 + Real.exp (3 * (n : ℝ))) * Real.exp (-4 * (n : ℝ) - 20) ≤
        2 * Real.exp (3 * (n : ℝ)) * Real.exp (-4 * (n : ℝ) - 20) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    linarith [Real.exp_pos (-(n : ℝ) - 20)]
  have hI2 : ∫ t in (n + d)..a_n, ceKappa t * ceU t ≤ 3 * Real.exp (-(n : ℝ) - 20) := by
    have hm := intervalIntegral.integral_mono_on (by dsimp [a_n]; linarith)
      (hint_right1.mono_set (uIcc_subset_uIcc_left hm2))
      intervalIntegrable_const fun t ht ↦ by
        have ht1 : t ∈ Icc (n : ℝ) (n + 1) :=
          ⟨by linarith [ht.1], by dsimp [a_n] at ht; linarith [ht.2]⟩
        calc ceKappa t * ceU t ≤ K * 1 :=
              mul_le_mul (hκ_le_step t ht1) (ceU_le_one t) (ceU_nonneg t) hK_pos.le
          _ = K := mul_one K
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show a_n - (n + d) = η by dsimp [a_n]; ring] at hm
    nlinarith
  have hI4 : ∫ t in b_n..(n + 1 : ℝ), ceKappa t * ceU t ≤ 3 * Real.exp (-(n : ℝ) - 20) := by
    have hm := intervalIntegral.integral_mono_on (by dsimp [b_n]; linarith)
      (hint_right2.mono_set (uIcc_subset_uIcc_right hm3))
      intervalIntegrable_const fun t ht ↦ by
        have ht1 : t ∈ Icc (n : ℝ) (n + 1) :=
          ⟨by dsimp [b_n] at ht; linarith [ht.1], ht.2⟩
        calc ceKappa t * ceU t ≤ K * 1 :=
              mul_le_mul (hκ_le_step t ht1) (ceU_le_one t) (ceU_nonneg t) hK_pos.le
          _ = K := mul_one K
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (n : ℝ) + 1 - b_n = η by dsimp [b_n]; ring] at hm
    nlinarith
  exact ⟨h_succ_le, hexists_one, by linarith⟩

end Papers.arxiv_2412_09077
