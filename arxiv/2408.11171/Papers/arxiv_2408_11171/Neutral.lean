module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v2), https://arxiv.org/abs/2408.11171v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11171.WaveDefs
public import Papers.arxiv_2408_11171.LaplaceBVP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neutral Delay PDE Waveform Relaxation Convergence (`arXiv:2408.11171v2`, Section 4)

Formalizes Section 4 and Section 5.3 of `arXiv:2408.11171v2` under standard Lean axioms:
unconditional barrier uniqueness on `[0, b] × [-τ, T)` and `[-a, 0] × [-τ, T)`, equal-subdomain
DNWR (`(1 - 2θ)^k`) and NNWR (`(1 - 4θ)^k`) linear and two-iteration convergence, inhomogeneous
error reduction, Laplace-domain amplification, Bromwich classical existence, benchmark
instantiations, and stationarity counterexamples for literal printed NNWR variants.

## Main declarations

* `neutral_dirichlet_right_unique`, `neutral_neumann_right_unique`,
  `neutral_dirichlet_left_unique`, `neutral_neumann_left_unique`, `neutral_model_unique`
* `neutral_dnwr_step`, `neutral_dnwr_interface_eq`, `neutral_dnwr_linear_convergence`,
  `neutral_dnwr_two_iter_convergence`, `neutral_dnwr_error_reduction`
* `neutral_nnwr_step`, `neutral_nnwr_interface_eq`, `neutral_nnwr_linear_convergence`,
  `neutral_nnwr_two_iter_convergence`, `neutral_nnwr_error_reduction`
* `laplace_neutral_dnwr_iter`, `laplace_neutral_nnwr_iter`
* `exists_nontrivial_neutral_dnwr_seq`, `exists_nontrivial_neutral_nnwr_seq`,
  `neutral_benchmark_dnwr_exists`, `neutral_benchmark_nnwr_exists`
* `neutral_nnwr_literal_eq24_stationary`, `neutral_nnwr_unoriented_stationary`,
  `neutral_nnwr_literal_eq24_not_convergent`, `neutral_nnwr_unoriented_not_convergent`

## Source correspondence

* `templateArxiv.tex`: `\label{eq:neut}`,
  `\label{eq_20}`–`\label{eq_25}`, Section 4.1 (`\label{thm:thmnnwr}`, line 536), Section 4.2
  (`\label{thm:thmnnwr}`, line 609), and Section 5.3 (line 784).

## Formalization notes

* In Section 4.2, the printed Neumann condition writes
  `∂_x φ_i^k = ∂_x e_1^k - ∂_x e_1^k` and omits the outward-normal minus sign on `Ω_2` used on
  lines 635 and 643; we prove convergence for `IsNeutralNNWRSeq` and stationarity (`h_k = h_0`) for
  both literal variants (`IsNeutralNNWRLiteralEq24Seq`, `IsNeutralNNWRUnorientedSeq`). See
  `Papers/arxiv_2408_11171/README.md` (`## Formalization Notes`). -/

public section

namespace Papers.arxiv_2408_11171

open Complex Filter MeasureTheory Set Topology

/-! ### 1. Unconditional Bounded-Interval Neutral Uniqueness -/

private lemma slope_right_nonpos_of_max {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hmax : ∀ x ∈ Icc a b, f x ≤ f a) (hd : HasDerivWithinAt f d (Icc a b) a) : d ≤ 0 := by
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp (hd.mono_of_mem_nhdsWithin (s := Ioi a) (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab)] with x hx1 hx2
    exact ⟨(mem_Ioi.mp hx1).le, (mem_Iio.mp hx2).le⟩))
  rw [sdiff_singleton_eq_self (by simp)] at htend
  refine le_of_tendsto htend ?_
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hab))] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax x ⟨(mem_Ioi.mp hx.1).le, (mem_Iio.mp hx.2).le⟩))
    (sub_nonneg.mpr (mem_Ioi.mp hx.1).le)

private lemma deriv_left_nonneg_of_max {f : ℝ → ℝ} {t₀ t₁ d : ℝ} (ht₀ : t₀ < t₁)
    (hmax : ∀ t ∈ Icc t₀ t₁, f t ≤ f t₁) (hd : HasDerivAt f d t₁) : 0 ≤ d := by
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Iio t₁))
  rw [sdiff_singleton_eq_self (by simp)] at htend
  refine ge_of_tendsto htend ?_
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds ht₀))] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax t ⟨(mem_Ioi.mp ht.2).le, (mem_Iio.mp ht.1).le⟩))
    (sub_nonpos.mpr (mem_Iio.mp ht.1).le)

private lemma second_deriv_nonpos_of_isMaxOn {f : ℝ → ℝ} {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (hmax : ∀ x ∈ Icc a b, f x ≤ f x₀) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hdiff2 : DifferentiableAt ℝ (deriv f) x₀) : deriv (deriv f) x₀ ≤ 0 := by
  have hd1 : deriv f x₀ = 0 := IsLocalMax.deriv_eq_zero
    (Filter.Eventually.mono (Icc_mem_nhds hx₀.1 hx₀.2) fun x hx ↦ hmax x hx)
  by_contra hpos; push Not at hpos
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp
    (hdiff2.hasDerivAt.hasDerivWithinAt (s := Ioi x₀))
  rw [sdiff_singleton_eq_self (by simp)] at htend
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp ((htend.eventually (Ioi_mem_nhds hpos)).and
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hx₀.2))))
  set x₁ := x₀ + min (δ / 2) ((b - x₀) / 2)
  have hstep_pos : 0 < min (δ / 2) ((b - x₀) / 2) :=
    lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hx₀.2))
  have hx₁_gt : x₀ < x₁ := by dsimp [x₁]; linarith
  have hx₁_lt_b : x₁ < b := by dsimp [x₁]; linarith [min_le_right (δ / 2) ((b - x₀) / 2)]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hx₁_gt
    (hdiff.continuousOn.mono fun u hu ↦ ⟨hx₀.1.trans_le hu.1, hu.2.trans_lt hx₁_lt_b⟩)
    (hdiff.mono fun u hu ↦ ⟨hx₀.1.trans hu.1, hu.2.trans hx₁_lt_b⟩)
  have hc_ball : c ∈ Metric.ball x₀ δ ∩ Ioi x₀ := ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    linarith [hc_mem.2, min_le_left (δ / 2) ((b - x₀) / 2)], hc_mem.1⟩
  have hslope_pos : 0 < slope (deriv f) x₀ c := (hδ hc_ball).1
  rw [slope_def_field, hd1, sub_zero] at hslope_pos
  have hderiv_pos := (div_pos_iff_of_pos_right (sub_pos.mpr hc_mem.1)).mp hslope_pos
  rw [hc_eq] at hderiv_pos
  have hpos_num := (div_pos_iff_of_pos_right (sub_pos.mpr hx₁_gt)).mp hderiv_pos
  exact absurd (hmax x₁ ⟨(hx₀.1.trans hx₁_gt).le, hx₁_lt_b.le⟩) (by linarith)

private lemma hasDerivAt_barrier_quad (ε b c_t y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ ε * ((b + 1 - z) ^ 2 + c_t)) (-2 * ε * (b + 1 - y)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ b + 1 - z) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (b + 1)
  exact ((((h1.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).add_const
    c_t).const_mul ε).congr_deriv (by ring)

private lemma neutral_right_step_nonpos {b μ c r d τ T t₀ t₁ : ℝ} {w : ℝ → ℝ → ℝ}
    (hb : 0 < b) (hτ : 0 < τ) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁T : t₁ < T)
    (ht₁_step : t₁ ≤ t₀ + τ) (hc : ContinuousOn (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T))
    (ht : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ w x s) t)
    (hx : ∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ w y t) (Ioo 0 b))
    (hxx : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x)
    (hpde : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ w x t = 0)
    (hprev : ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, t ≤ t₀ → w x t = 0)
    (hout : ∀ t ∈ Ioo 0 T, w b t = 0)
    (hleft : ∀ t ∈ Ioo 0 T, w 0 t = 0 ∨ (DifferentiableWithinAt ℝ (fun y ↦ w y t) (Icc 0 b) 0 ∧
      boundarySpatialDeriv w (Icc 0 b) 0 t = 0)) : ∀ x ∈ Icc 0 b, w x t₁ ≤ 0 := by
  intro x₀ hx₀; set K : ℝ := |r| + 1
  set v : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-K * (t - t₀)) * w x t
  suffices hv_le : v x₀ t₁ ≤ 0 by
    by_contra hw_pos; push Not at hw_pos
    linarith [mul_pos (Real.exp_pos (-K * (t₁ - t₀))) hw_pos]
  by_contra hv_pos; push Not at hv_pos
  set B : ℝ := (b + 1 - x₀) ^ 2 + (2 * μ ^ 2 + 1) * (t₁ - t₀)
  have hB_pos : 0 < B := by dsimp [B]; nlinarith [sq_nonneg μ, sq_nonneg (b + 1 - x₀)]
  set ε : ℝ := v x₀ t₁ / (2 * B); have hε_pos : 0 < ε := div_pos hv_pos (by linarith)
  set Ψ : ℝ → ℝ → ℝ := fun x t ↦ v x t - ε * ((b + 1 - x) ^ 2 + (2 * μ ^ 2 + 1) * (t - t₀))
  have hΨ_x₀ : 0 < Ψ x₀ t₁ := by
    have hmul : ε * B = v x₀ t₁ / 2 := by dsimp [ε]; field_simp [hB_pos.ne']
    change v x₀ t₁ - ε * B > 0; linarith
  have hS_sub : Icc 0 b ×ˢ Icc t₀ t₁ ⊆ Icc 0 b ×ˢ Ico (-τ) T :=
    fun _ hp ↦ ⟨hp.1, ⟨by linarith [hp.2.1], lt_of_le_of_lt hp.2.2 ht₁T⟩⟩
  have hΨ_cont : ContinuousOn (Function.uncurry Ψ) (Icc 0 b ×ˢ Icc t₀ t₁) :=
    (((Real.continuous_exp.comp (continuous_const.mul
      (continuous_snd.sub continuous_const))).continuousOn).mul (hc.mono hS_sub)).sub (by fun_prop)
  obtain ⟨⟨xs, ts⟩, hmem_s, hmax_s⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(x₀, t₁), hx₀, ⟨ht₀₁.le, le_rfl⟩⟩ hΨ_cont
  have hxs_mem : xs ∈ Icc 0 b := hmem_s.1; have hts_mem : ts ∈ Icc t₀ t₁ := hmem_s.2
  have hmax_pt : ∀ x ∈ Icc 0 b, ∀ t ∈ Icc t₀ t₁, Ψ x t ≤ Ψ xs ts := fun x hx' t ht' ↦
    hmax_s (show (x, t) ∈ Icc 0 b ×ˢ Icc t₀ t₁ from ⟨hx', ht'⟩)
  have hΨ_xs_pos : 0 < Ψ xs ts := lt_of_lt_of_le hΨ_x₀ (hmax_pt x₀ hx₀ t₁ ⟨ht₀₁.le, le_rfl⟩)
  rcases hts_mem.1.eq_or_lt with hts_eq | hts_gt
  · subst ts
    have hΨ_le : Ψ xs t₀ ≤ 0 := by
      dsimp [Ψ, v]; rw [hprev xs hxs_mem t₀ ⟨by linarith, by linarith⟩ le_rfl, mul_zero, sub_self,
        mul_zero, add_zero, zero_sub, neg_nonpos]; exact mul_nonneg hε_pos.le (sq_nonneg _)
    linarith
  have hts_ioo : ts ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht₀ hts_gt, lt_of_le_of_lt hts_mem.2 ht₁T⟩
  rcases hxs_mem.2.eq_or_lt with hxs_eq | hxs_lt
  · subst xs
    have hΨ_le : Ψ b ts ≤ 0 := by
      dsimp [Ψ, v]; rw [hout ts hts_ioo, mul_zero, zero_sub, neg_nonpos]
      exact mul_nonneg hε_pos.le (by nlinarith [sq_nonneg μ, sq_nonneg (b + 1 - b)])
    linarith
  rcases hxs_mem.1.eq_or_lt with h0_eq | hxs_gt
  · subst xs; rcases hleft ts hts_ioo with hw0 | ⟨hdw0, hbd0⟩
    · have hΨ_le : Ψ 0 ts ≤ 0 := by
        dsimp [Ψ, v]; rw [hw0, mul_zero, zero_sub, neg_nonpos]
        exact mul_nonneg hε_pos.le (by nlinarith [sq_nonneg μ, sq_nonneg (b + 1 - (0 : ℝ))])
      linarith
    · rw [boundarySpatialDeriv_apply] at hbd0
      have hdΨ : HasDerivWithinAt (fun y ↦ Ψ y ts) (2 * ε * (b + 1)) (Icc 0 b) 0 :=
        ((((by simpa [hbd0] using hdw0.hasDerivWithinAt :
          HasDerivWithinAt (fun y ↦ w y ts) 0 (Icc 0 b) 0).const_mul
          (Real.exp (-K * (ts - t₀)))).congr_deriv (mul_zero _)).sub
          (hasDerivAt_barrier_quad ε b ((2 * μ ^ 2 + 1) * (ts - t₀)) 0).hasDerivWithinAt
          ).congr_deriv (by ring)
      nlinarith [slope_right_nonpos_of_max hb (fun x hx' ↦ hmax_pt x hx' ts hts_mem) hdΨ]
  · have hxs_ioo : xs ∈ Ioo 0 b := ⟨hxs_gt, hxs_lt⟩
    have hdelay_zero : ∀ y ∈ Icc 0 b, w y (ts - τ) = 0 := fun y hy ↦
      hprev y hy (ts - τ) ⟨by linarith [hts_ioo.1], by linarith [hts_ioo.2]⟩
        (by linarith [hts_mem.2])
    have hd2_delay : spatialDeriv2 w xs (ts - τ) = 0 := by
      rw [spatialDeriv2_apply]
      have h1 : (fun y ↦ deriv (fun z ↦ w z (ts - τ)) y) =ᶠ[𝓝 xs] 0 := by
        filter_upwards [Ioo_mem_nhds hxs_ioo.1 hxs_ioo.2] with y hy
        have h0 : (fun z ↦ w z (ts - τ)) =ᶠ[𝓝 y] 0 := by
          filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz using hdelay_zero z hz
        rw [h0.deriv_eq]; simp
      rw [h1.deriv_eq]; simp
    have hpde_red : timeDeriv w xs ts - μ ^ 2 * spatialDeriv2 w xs ts - r * w xs ts = 0 := by
      have hp := hpde xs hxs_ioo ts hts_ioo
      rw [neutralDelayOp_apply, hd2_delay, hdelay_zero xs hxs_mem] at hp; linarith
    set E : ℝ := Real.exp (-K * (ts - t₀))
    have hv_pos_xs : 0 < v xs ts := by
      have hbar_pos : 0 < ε * ((b + 1 - xs) ^ 2 + (2 * μ ^ 2 + 1) * (ts - t₀)) :=
        mul_pos hε_pos (by nlinarith [sq_nonneg μ, sq_nonneg (b + 1 - xs)])
      dsimp [Ψ] at hΨ_xs_pos; linarith
    have hdt_Ψ : HasDerivAt (fun t ↦ Ψ xs t)
        (-K * v xs ts + E * timeDeriv w xs ts - ε * (2 * μ ^ 2 + 1)) ts := by
      have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-K * (t - t₀))) (-K * E) ts := by
        simpa [E, mul_comm] using (((hasDerivAt_id ts).sub_const t₀).const_mul (-K)).exp
      have hw_d : HasDerivAt (fun t ↦ w xs t) (timeDeriv w xs ts) ts := by
        rw [timeDeriv_apply]; exact (ht xs hxs_ioo ts hts_ioo).hasDerivAt
      exact ((hexp_d.mul hw_d).congr_deriv (by dsimp [v, E]; ring)).sub
        (((((hasDerivAt_id ts).sub_const t₀).const_mul (2 * μ ^ 2 + 1)).const_add
          ((b + 1 - xs) ^ 2) |>.const_mul ε).congr_deriv (by ring))
    have hdt_nonneg := deriv_left_nonneg_of_max hts_gt
      (fun t ht' ↦ hmax_pt xs hxs_mem t ⟨ht'.1, ht'.2.trans hts_mem.2⟩) hdt_Ψ
    have hderiv_ev : deriv (fun z ↦ Ψ z ts) =ᶠ[𝓝 xs]
        fun y ↦ E * deriv (fun z ↦ w z ts) y + 2 * ε * (b + 1 - y) := by
      filter_upwards [Ioo_mem_nhds hxs_ioo.1 hxs_ioo.2] with y hy
      exact (((((hx ts hts_ioo).differentiableAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt).const_mul
        E).sub (hasDerivAt_barrier_quad ε b ((2 * μ ^ 2 + 1) * (ts - t₀)) y)
        |>.congr_deriv (by ring)).deriv
    have hd2_Ψ_at : HasDerivAt (deriv (fun z ↦ Ψ z ts))
        (E * spatialDeriv2 w xs ts - 2 * ε) xs := by
      rw [spatialDeriv2_apply]
      have h2 : HasDerivAt (fun y : ℝ ↦ 2 * ε * (b + 1 - y)) (-2 * ε) xs := by
        simpa using ((hasDerivAt_id xs).const_sub (b + 1)).const_mul (2 * ε)
      exact ((((hxx xs hxs_ioo ts hts_ioo).hasDerivAt).const_mul E).add h2).congr_of_eventuallyEq
        hderiv_ev |>.congr_deriv (by ring)
    have hd2_nonpos : E * spatialDeriv2 w xs ts - 2 * ε ≤ 0 := by
      simpa [hd2_Ψ_at.deriv] using second_deriv_nonpos_of_isMaxOn hxs_ioo
        (fun x hx' ↦ hmax_pt x hx' ts hts_mem) (((hx ts hts_ioo).const_mul E).sub (by fun_prop))
        hd2_Ψ_at.differentiableAt
    have hEt : E * timeDeriv w xs ts = μ ^ 2 * (E * spatialDeriv2 w xs ts) + r * v xs ts := by
      dsimp [v]; linear_combination E * hpde_red
    have hKr : 1 ≤ K - r := by dsimp [K]; linarith [le_abs_self r]
    nlinarith [sq_nonneg μ]

private lemma neutral_right_zero_of_homog {b μ c r d τ T : ℝ} {w : ℝ → ℝ → ℝ} (hb : 0 < b)
    (hτ : 0 < τ) (hc : ContinuousOn (Function.uncurry w) (Icc 0 b ×ˢ Ico (-τ) T))
    (ht : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ w x s) t)
    (hx : ∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ w y t) (Ioo 0 b))
    (hxx : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x)
    (hpde : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ w x t = 0)
    (hhist : ∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, w x t = 0) (hout : ∀ t ∈ Ioo 0 T, w b t = 0)
    (hleft : ∀ t ∈ Ioo 0 T, w 0 t = 0 ∨ (DifferentiableWithinAt ℝ (fun y ↦ w y t) (Icc 0 b) 0 ∧
      boundarySpatialDeriv w (Icc 0 b) 0 t = 0)) : ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, w x t = 0 := by
  have hind : ∀ n : ℕ, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, t ≤ (n : ℝ) * τ → w x t = 0 := by
    intro n; induction n with
    | zero => exact fun x hx_m t ht_m ht_le ↦ hhist x hx_m t ⟨ht_m.1, by simpa using ht_le⟩
    | succ n ih =>
      intro x hx_m t ht_m ht_le
      rcases le_or_gt t ((n : ℝ) * τ) with hle | hgt
      · exact ih x hx_m t ht_m hle
      · have ht₀ : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ.le
        have ht_step : t ≤ (n : ℝ) * τ + τ := by push_cast at ht_le; linarith
        have hle_pos := neutral_right_step_nonpos hb hτ ht₀ hgt ht_m.2 ht_step
          hc ht hx hxx hpde ih hout hleft x hx_m
        have hneg_xx : ∀ x' ∈ Ioo 0 b, ∀ t' ∈ Ioo 0 T,
            DifferentiableAt ℝ (deriv (fun y ↦ -w y t')) x' := fun x' hx' t' ht' ↦ by
          rw [show deriv (fun y ↦ -w y t') = fun y ↦ -deriv (fun z ↦ w z t') y from
            funext fun _ ↦ deriv.neg]; exact (hxx x' hx' t' ht').neg
        have hneg_left : ∀ t' ∈ Ioo 0 T, -w 0 t' = 0 ∨
            (DifferentiableWithinAt ℝ (fun y ↦ -w y t') (Icc 0 b) 0 ∧
              boundarySpatialDeriv (fun x' t'' ↦ -w x' t'') (Icc 0 b) 0 t' = 0) :=
          fun t' ht' ↦ (hleft t' ht').imp (fun h0 ↦ by simp [h0]) fun ⟨hdw, hbd⟩ ↦
            ⟨hdw.neg, by rw [boundarySpatialDeriv_neg, hbd, neg_zero]⟩
        have hle_neg := neutral_right_step_nonpos (w := fun x' t' ↦ -w x' t')
          hb hτ ht₀ hgt ht_m.2 ht_step hc.neg (fun x' hx' t' ht' ↦ (ht x' hx' t' ht').neg)
          (fun t' ht' ↦ (hx t' ht').neg) hneg_xx
          (fun x' hx' t' ht' ↦ by rw [neutralDelayOp_neg, hpde x' hx' t' ht', neg_zero])
          (fun x' hx' t' ht' hle' ↦ by simp [ih x' hx' t' ht' hle'])
          (fun t' ht' ↦ by simp [hout t' ht']) hneg_left x hx_m
        linarith
  intro x hx_m t ht_m; obtain ⟨n, hn⟩ := exists_nat_ge (t / τ)
  exact hind n x hx_m t ht_m ((div_le_iff₀ hτ).mp hn)

private lemma neutral_right_diff_spatial_delay {b τ T : ℝ} {u : ℝ → ℝ → ℝ} (hτ : 0 < τ)
    (hx : ∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ u y t) (Ioo 0 b))
    (hxx : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hhist : ∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, u x t = 0)
    {x t : ℝ} (hx_mem : x ∈ Ioo 0 b) (ht_mem : t ∈ Ioo 0 T) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z (t - τ)) y) ∧
      DifferentiableAt ℝ (deriv (fun z ↦ u z (t - τ))) x := by
  rcases le_or_gt (t - τ) 0 with hle | hgt
  · have htd : t - τ ∈ Icc (-τ) 0 := ⟨by linarith [ht_mem.1], hle⟩
    have hev_y : ∀ y ∈ Ioo 0 b, (fun z ↦ u z (t - τ)) =ᶠ[𝓝 y] 0 := fun y hy ↦ by
      filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz using hhist z hz (t - τ) htd
    refine ⟨Filter.Eventually.mono (Ioo_mem_nhds hx_mem.1 hx_mem.2) fun y hy ↦
      (hev_y y hy).differentiableAt_iff.mpr (differentiableAt_const 0), ?_⟩
    have hev_d : deriv (fun z ↦ u z (t - τ)) =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (Ioo_mem_nhds hx_mem.1 hx_mem.2) fun y hy ↦ by
        rw [(hev_y y hy).deriv_eq]; simp
    exact hev_d.differentiableAt_iff.mpr (differentiableAt_const 0)
  · have htd : t - τ ∈ Ioo 0 T := ⟨hgt, by linarith [ht_mem.2]⟩
    exact ⟨Filter.Eventually.mono (Ioo_mem_nhds hx_mem.1 hx_mem.2) fun y hy ↦
      (hx (t - τ) htd).differentiableAt (Ioo_mem_nhds hy.1 hy.2), hxx x hx_mem (t - τ) htd⟩

private lemma neutral_right_sub_eq {b μ c r d τ T : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (hc₁ : ContinuousOn (Function.uncurry u₁) (Icc 0 b ×ˢ Ico (-τ) T))
    (hc₂ : ContinuousOn (Function.uncurry u₂) (Icc 0 b ×ˢ Ico (-τ) T))
    (ht₁ : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u₁ x s) t)
    (ht₂ : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u₂ x s) t)
    (hx₁ : ∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ u₁ y t) (Ioo 0 b))
    (hx₂ : ∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ u₂ y t) (Ioo 0 b))
    (hxx₁ : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ u₁ y t)) x)
    (hxx₂ : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ u₂ y t)) x)
    (hpde₁ : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ u₁ x t = 0)
    (hpde₂ : ∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ u₂ x t = 0)
    (hhist₁ : ∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, u₁ x t = 0)
    (hhist₂ : ∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, u₂ x t = 0)
    (hout₁ : ∀ t ∈ Ioo 0 T, u₁ b t = 0) (hout₂ : ∀ t ∈ Ioo 0 T, u₂ b t = 0)
    (hleft : ∀ t ∈ Ioo 0 T, u₁ 0 t - u₂ 0 t = 0 ∨
      (DifferentiableWithinAt ℝ (fun y ↦ u₁ y t - u₂ y t) (Icc 0 b) 0 ∧
        boundarySpatialDeriv (fun x s ↦ u₁ x s - u₂ x s) (Icc 0 b) 0 t = 0)) :
    ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  have hzero := neutral_right_zero_of_homog (w := fun x t ↦ u₁ x t - u₂ x t) hb hτ
    (hc₁.sub hc₂) (fun x hx t ht ↦ (ht₁ x hx t ht).sub (ht₂ x hx t ht))
    (fun t ht ↦ (hx₁ t ht).sub (hx₂ t ht))
    (fun x hx t ht ↦ ((hxx₁ x hx t ht).sub (hxx₂ x hx t ht)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        (((hx₁ t ht).differentiableAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt.sub
          ((hx₂ t ht).differentiableAt (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt).deriv))
    (fun x hx t ht ↦ by
      obtain ⟨hud₁, hud₂⟩ := neutral_right_diff_spatial_delay hτ hx₁ hxx₁ hhist₁ hx ht
      obtain ⟨hvd₁, hvd₂⟩ := neutral_right_diff_spatial_delay hτ hx₂ hxx₂ hhist₂ hx ht
      rw [neutralDelayOp_sub (ht₁ x hx t ht) (ht₂ x hx t ht)
        (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
          (hx₁ t ht).differentiableAt (Ioo_mem_nhds hy.1 hy.2))
        (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
          (hx₂ t ht).differentiableAt (Ioo_mem_nhds hy.1 hy.2))
        (hxx₁ x hx t ht) (hxx₂ x hx t ht) hud₁ hvd₁ hud₂ hvd₂,
        hpde₁ x hx t ht, hpde₂ x hx t ht, sub_self])
    (fun x hx t ht ↦ by simp [hhist₁ x hx t ht, hhist₂ x hx t ht])
    (fun t ht ↦ by simp [hout₁ t ht, hout₂ t ht]) hleft
  exact fun x hx t ht ↦ sub_eq_zero.mp (hzero x hx t ht)

/-- Unconditional classical uniqueness on `[0, b] × [-τ, T)` (`0 < b`, `0 < τ`) for the right
Dirichlet subdomain problem of the neutral PDE with time delay. -/
theorem neutral_dirichlet_right_unique {b μ c r d τ T : ℝ} {h_int : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hb : 0 < b) (hτ : 0 < τ) (hu₁ : IsNeutralDirichletRightSol b μ c r d τ T h_int u₁)
    (hu₂ : IsNeutralDirichletRightSol b μ c r d τ T h_int u₂) :
    ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  rw [isNeutralDirichletRightSol_iff] at hu₁ hu₂
  rcases hu₁ with ⟨hc₁, ht₁, hx₁, hxx₁, _, hpde₁, hhist₁, hout₁, hint₁⟩
  rcases hu₂ with ⟨hc₂, ht₂, hx₂, hxx₂, _, hpde₂, hhist₂, hout₂, hint₂⟩
  exact neutral_right_sub_eq hb hτ hc₁ hc₂ ht₁ ht₂ hx₁ hx₂ hxx₁ hxx₂ hpde₁ hpde₂
    hhist₁ hhist₂ hout₁ hout₂ (fun t ht ↦ Or.inl (by simp [hint₁ t ht, hint₂ t ht]))

/-- Unconditional classical uniqueness on `[0, b] × [-τ, T)` (`0 < b`, `0 < τ`) for the right
Neumann subdomain problem of the neutral PDE with time delay. -/
theorem neutral_neumann_right_unique {b μ c r d τ T : ℝ} {flux : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hb : 0 < b) (hτ : 0 < τ) (hu₁ : IsNeutralNeumannRightSol b μ c r d τ T flux u₁)
    (hu₂ : IsNeutralNeumannRightSol b μ c r d τ T flux u₂) :
    ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  rw [isNeutralNeumannRightSol_iff] at hu₁ hu₂
  rcases hu₁ with ⟨hc₁, ht₁, hx₁, hxx₁, hbd₁, hpde₁, hhist₁, hout₁, hflux₁⟩
  rcases hu₂ with ⟨hc₂, ht₂, hx₂, hxx₂, hbd₂, hpde₂, hhist₂, hout₂, hflux₂⟩
  exact neutral_right_sub_eq hb hτ hc₁ hc₂ ht₁ ht₂ hx₁ hx₂ hxx₁ hxx₂ hpde₁ hpde₂
    hhist₁ hhist₂ hout₁ hout₂ (fun t ht ↦ Or.inr ⟨(hbd₁ t ht).sub (hbd₂ t ht), by
      rw [boundarySpatialDeriv_sub (uniqueDiffOn_Icc hb 0 (left_mem_Icc.mpr hb.le))
        (hbd₁ t ht) (hbd₂ t ht), hflux₁ t ht, hflux₂ t ht, sub_self]⟩)

/-- Unconditional classical uniqueness on `[-a, 0] × [-τ, T)` (`0 < a`, `0 < τ`) for the left
Dirichlet subdomain problem of the neutral PDE with time delay. -/
theorem neutral_dirichlet_left_unique {a μ c r d τ T : ℝ} {h_int : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hτ : 0 < τ) (hu₁ : IsNeutralDirichletLeftSol a μ c r d τ T h_int u₁)
    (hu₂ : IsNeutralDirichletLeftSol a μ c r d τ T h_int u₂) :
    ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := fun x hx t ht ↦ by
  simpa [reflectOrigin_apply] using neutral_dirichlet_right_unique ha hτ
    (isNeutralDirichletRightSol_reflectOrigin hu₁) (isNeutralDirichletRightSol_reflectOrigin hu₂)
    (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht

/-- Unconditional classical uniqueness on `[-a, 0] × [-τ, T)` (`0 < a`, `0 < τ`) for the left
Neumann subdomain problem of the neutral PDE with time delay. -/
theorem neutral_neumann_left_unique {a μ c r d τ T : ℝ} {flux : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hτ : 0 < τ) (hu₁ : IsNeutralNeumannLeftSol a μ c r d τ T flux u₁)
    (hu₂ : IsNeutralNeumannLeftSol a μ c r d τ T flux u₂) :
    ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := fun x hx t ht ↦ by
  simpa [reflectOrigin_apply] using neutral_neumann_right_unique ha hτ
    (isNeutralNeumannRightSol_reflectOrigin hu₁) (isNeutralNeumannRightSol_reflectOrigin hu₂)
    (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht

/-! ### 2. Equal-Subdomain DNWR and NNWR Convergence and Laplace-Domain Bridge -/

private lemma isNeutralDirichletLeftSol_congr_interface {a μ c r d τ T : ℝ} {h₁ h₂ : ℝ → ℝ}
    {e₁ : ℝ → ℝ → ℝ} (he : IsNeutralDirichletLeftSol a μ c r d τ T h₁ e₁)
    (hh : ∀ t ∈ Ioo 0 T, h₁ t = h₂ t) : IsNeutralDirichletLeftSol a μ c r d τ T h₂ e₁ := by
  rw [isNeutralDirichletLeftSol_iff] at he ⊢; exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1,
    he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1,
    fun t ht ↦ (he.2.2.2.2.2.2.2.2 t ht).trans (hh t ht)⟩

private lemma isNeutralDirichletRightSol_congr_interface {b μ c r d τ T : ℝ} {h₁ h₂ : ℝ → ℝ}
    {e₂ : ℝ → ℝ → ℝ} (he : IsNeutralDirichletRightSol b μ c r d τ T h₁ e₂)
    (hh : ∀ t ∈ Ioo 0 T, h₁ t = h₂ t) : IsNeutralDirichletRightSol b μ c r d τ T h₂ e₂ := by
  rw [isNeutralDirichletRightSol_iff] at he ⊢; exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1,
    he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1,
    fun t ht ↦ (he.2.2.2.2.2.2.2.2 t ht).trans (hh t ht)⟩

private lemma isNeutralNeumannLeftSol_congr_flux {a μ c r d τ T : ℝ} {f₁ f₂ : ℝ → ℝ}
    {φ₁ : ℝ → ℝ → ℝ} (hφ : IsNeutralNeumannLeftSol a μ c r d τ T f₁ φ₁)
    (hf : ∀ t ∈ Ioo 0 T, f₁ t = f₂ t) : IsNeutralNeumannLeftSol a μ c r d τ T f₂ φ₁ := by
  rw [isNeutralNeumannLeftSol_iff] at hφ ⊢; exact ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1,
    hφ.2.2.2.2.1, hφ.2.2.2.2.2.1, hφ.2.2.2.2.2.2.1, hφ.2.2.2.2.2.2.2.1,
    fun t ht ↦ (hφ.2.2.2.2.2.2.2.2 t ht).trans (hf t ht)⟩

private lemma isNeutralNeumannRightSol_congr_flux {b μ c r d τ T : ℝ} {f₁ f₂ : ℝ → ℝ}
    {φ₂ : ℝ → ℝ → ℝ} (hφ : IsNeutralNeumannRightSol b μ c r d τ T f₁ φ₂)
    (hf : ∀ t ∈ Ioo 0 T, f₁ t = f₂ t) : IsNeutralNeumannRightSol b μ c r d τ T f₂ φ₂ := by
  rw [isNeutralNeumannRightSol_iff] at hφ ⊢; exact ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1,
    hφ.2.2.2.2.1, hφ.2.2.2.2.2.1, hφ.2.2.2.2.2.2.1, hφ.2.2.2.2.2.2.2.1,
    fun t ht ↦ (hφ.2.2.2.2.2.2.2.2 t ht).trans (hf t ht)⟩

private lemma isNeutralNeumannLeftSol_two_mul_of_dirichletLeft {a μ c r d τ T : ℝ}
    {h_int : ℝ → ℝ} {e₁ e₂ : ℝ → ℝ → ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (he₁ : IsNeutralDirichletLeftSol a μ c r d τ T h_int e₁)
    (he₂_eq : ∀ x ∈ Icc 0 a, ∀ t ∈ Ico (-τ) T, e₂ x t = reflectOrigin e₁ x t) :
    IsNeutralNeumannLeftSol a μ c r d τ T
      (fun t ↦ boundarySpatialDeriv e₁ (Icc (-a) 0) 0 t - boundarySpatialDeriv e₂ (Icc 0 a) 0 t)
      (fun x t ↦ 2 * e₁ x t) := by
  have he₁_neu : IsNeutralNeumannLeftSol a μ c r d τ T
      (fun t ↦ boundarySpatialDeriv e₁ (Icc (-a) 0) 0 t) e₁ := by
    rw [isNeutralDirichletLeftSol_iff] at he₁; rw [isNeutralNeumannLeftSol_iff]
    exact ⟨he₁.1, he₁.2.1, he₁.2.2.1, he₁.2.2.2.1, he₁.2.2.2.2.1, he₁.2.2.2.2.2.1,
      he₁.2.2.2.2.2.2.1, he₁.2.2.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
  refine isNeutralNeumannLeftSol_congr_flux (isNeutralNeumannLeftSol_const_mul 2 he₁_neu)
    fun t ht ↦ ?_
  have ht_m : t ∈ Ico (-τ) T := ⟨by linarith [ht.1], ht.2⟩
  have hbd : boundarySpatialDeriv e₂ (Icc 0 a) 0 t =
      boundarySpatialDeriv (reflectOrigin e₁) (Icc 0 a) 0 t := by
    simp only [boundarySpatialDeriv_apply]
    exact derivWithin_congr (fun y hy ↦ he₂_eq y hy t ht_m)
      (he₂_eq 0 (left_mem_Icc.mpr ha.le) t ht_m)
  rw [hbd, boundarySpatialDeriv_Icc_right_reflectOrigin]; ring

/-- Single-step equal-subdomain DNWR trace negation and interface contraction for the neutral
delay PDE (`e₂^{k+1}(0, t) = -h_k(t)` and `h_{k+1}(t) = (1 - 2θ) h_k(t)` on `(0, T)`). -/
theorem neutral_dnwr_step {a b μ c r d τ T θ : ℝ} {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hτ : 0 < τ) (hseq : IsNeutralDNWRSeq a b μ c r d τ T θ h e₁ e₂)
    (k : ℕ) : (∀ t ∈ Ioo 0 T, e₂ (k + 1) 0 t = -h k t) ∧
      (∀ t ∈ Ioo 0 T, h (k + 1) t = (1 - 2 * θ) * h k t) := by
  subst b; rw [isNeutralDNWRSeq_iff] at hseq; obtain ⟨he₁, he₂, hupd⟩ := hseq k
  obtain ⟨hodd_sol, hodd_trace⟩ := isNeutralNeumannRightSol_neg_reflectOrigin_of_dirichletLeft he₁
  have he₂_eq : ∀ t ∈ Ioo 0 T, e₂ (k + 1) 0 t = -h k t := fun t ht ↦
    (neutral_neumann_right_unique ha hτ he₂ hodd_sol 0 (left_mem_Icc.mpr ha.le)
      t ⟨by linarith [ht.1], ht.2⟩).trans (hodd_trace t ht)
  exact ⟨he₂_eq, fun t ht ↦ (hupd t ht).trans (dnwrUpdate_of_neg θ (h k) _ (he₂_eq t ht))⟩

/-- Closed-form interface error formula `h_k(t) = (1 - 2θ)^k h_0(t)` on `(0, T)` for equal-subdomain
DNWR on the neutral PDE with time delay. -/
theorem neutral_dnwr_interface_eq {a b μ c r d τ T θ : ℝ} {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hτ : 0 < τ) (hseq : IsNeutralDNWRSeq a b μ c r d τ T θ h e₁ e₂) :
    ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = (1 - 2 * θ) ^ k * h 0 t :=
  iter_eq_pow_mul (fun k ↦ (neutral_dnwr_step ha hab hτ hseq k).2)

private lemma neutral_dnwr_subdomain_scale {a b μ c r d τ T θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsNeutralDNWRSeq a b μ c r d τ T θ h e₁ e₂) (k : ℕ) :
    (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, e₁ (k + 1) x t = (1 - 2 * θ) ^ k * e₁ 1 x t) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, e₂ (k + 1) x t = (1 - 2 * θ) ^ k * e₂ 1 x t) := by
  have hb : 0 < b := hab ▸ ha; have hpow := neutral_dnwr_interface_eq ha hab hτ hseq k
  rw [isNeutralDNWRSeq_iff] at hseq
  obtain ⟨he₁_0, he₂_0, _⟩ := hseq 0; obtain ⟨he₁_k, he₂_k, _⟩ := hseq k
  have he₁_eq := neutral_dirichlet_left_unique ha hτ he₁_k
    (isNeutralDirichletLeftSol_congr_interface
      (isNeutralDirichletLeftSol_const_mul ((1 - 2 * θ) ^ k) he₁_0) (fun t ht ↦ (hpow t ht).symm))
  have hflux_eq : ∀ t ∈ Ioo 0 T,
      (1 - 2 * θ) ^ k * boundarySpatialDeriv (e₁ 1) (Icc (-a) 0) 0 t =
        boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t := fun t ht ↦ by
    rw [← boundarySpatialDeriv_const_mul]; simp only [boundarySpatialDeriv_apply]
    exact derivWithin_congr (fun y hy ↦ (he₁_eq y hy t ⟨by linarith [ht.1], ht.2⟩).symm)
      (he₁_eq 0 (right_mem_Icc.mpr (by linarith)) t ⟨by linarith [ht.1], ht.2⟩).symm
  exact ⟨he₁_eq, neutral_neumann_right_unique hb hτ he₂_k (isNeutralNeumannRightSol_congr_flux
    (isNeutralNeumannRightSol_const_mul ((1 - 2 * θ) ^ k) he₂_0) hflux_eq)⟩

/-- Equal-subdomain linear convergence of DNWR for the neutral PDE with time delay when
`θ ∈ (0, 1)` and `θ ≠ 1 / 2`, irrespective of the time horizon `T`. -/
theorem neutral_dnwr_linear_convergence {a b μ c r d τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hθ_half : θ ≠ 1 / 2) (hseq : IsNeutralDNWRSeq a b μ c r d τ T θ h e₁ e₂) :
    0 < |1 - 2 * θ| ∧ |1 - 2 * θ| < 1 ∧
      (∀ k : ℕ, ∀ t ∈ Ioo 0 T, |h k t| = |1 - 2 * θ| ^ k * |h 0 t|) ∧
      (∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ h k t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₁ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₂ k x t) atTop (𝓝 0)) := by
  have hlt := abs_one_sub_two_mul_lt_one hθ₀ hθ₁
  have hstep := fun k ↦ (neutral_dnwr_step ha hab hτ hseq k).2
  have hlim {g : ℕ → ℝ} (hg : ∀ k, g (k + 1) = (1 - 2 * θ) ^ k * g 1) :
      Tendsto g atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, funext hg]
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (g 1)
  exact ⟨abs_one_sub_two_mul_pos hθ_half, hlt,
    fun k _ ht ↦ abs_succ_of_geometric_iter hstep k ht,
    fun _ ht ↦ tendsto_geometric_of_iter hlt hstep ht,
    fun x hx t ht ↦ hlim fun k ↦ (neutral_dnwr_subdomain_scale ha hab hτ hseq k).1 x hx t ht,
    fun x hx t ht ↦ hlim fun k ↦ (neutral_dnwr_subdomain_scale ha hab hτ hseq k).2 x hx t ht⟩

/-- Equal-subdomain two-iteration exact convergence of DNWR for the neutral PDE with time delay at
`θ = 1 / 2`, irrespective of the time horizon `T`. -/
theorem neutral_dnwr_two_iter_convergence {a b μ c r d τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ) (hθ : θ = 1 / 2)
    (hseq : IsNeutralDNWRSeq a b μ c r d τ T θ h e₁ e₂) :
    (∀ k ≥ 1, ∀ t ∈ Ioo 0 T, h k t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, e₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, e₂ k x t = 0) := by
  have hz2 (g : ℕ → ℝ) (hg : ∀ k, g (k + 1) = (1 - 2 * θ) ^ k * g 1) {k : ℕ} (hk : k ≥ 2) :
      g k = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    rw [hg (m + 1), hθ, one_sub_two_mul_half, zero_pow (by omega), zero_mul]
  let sc := neutral_dnwr_subdomain_scale ha hab hτ hseq
  exact ⟨fun k hk t ht ↦ by
      rw [neutral_dnwr_interface_eq ha hab hτ hseq k t ht, hθ, one_sub_two_mul_half,
        zero_pow (by omega), zero_mul],
    fun k hk x hx t ht ↦ hz2 (fun m ↦ e₁ m x t) (fun m ↦ (sc m).1 x hx t ht) hk,
    fun k hk x hx t ht ↦ hz2 (fun m ↦ e₂ m x t) (fun m ↦ (sc m).2 x hx t ht) hk⟩

/-- Global uniqueness on `[-a, b] × [-τ, T)` (`0 < a`, `0 < b`, `0 < τ`) for classical solutions of
the inhomogeneous neutral PDE model problem `IsNeutralDelayModelSol`. -/
theorem neutral_model_unique {a b μ c r d τ T : ℝ} {f H : ℝ → ℝ → ℝ} {g_left h_right : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ)
    (hu₁ : IsNeutralDelayModelSol a b μ c r d τ T f H g_left h_right u₁)
    (hu₂ : IsNeutralDelayModelSol a b μ c r d τ T f H g_left h_right u₂) :
    ∀ x ∈ Icc (-a) b, ∀ t ∈ Ico (-τ) T, u₁ x t = u₂ x t := by
  have herr := isNeutralDelayModelSol_sub hτ.le hu₁ hu₂
  rw [isNeutralDelayModelSol_iff] at herr
  rcases herr with ⟨hc, ht, hx, hxx, hpde, hhist, hleft, hright⟩
  set e : ℝ → ℝ → ℝ := fun x t ↦ u₁ x t - u₂ x t
  set w : ℝ → ℝ → ℝ := fun x t ↦ e (x - a) t
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 (a + b) ×ˢ Ico (-τ) T) := by
    have hcomp : Function.uncurry w =
        Function.uncurry e ∘ fun p : ℝ × ℝ ↦ (p.1 - a, p.2) := rfl
    rw [hcomp]
    exact hc.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨⟨by change -a ≤ p.1 - a; linarith [hp.1.1],
        by change p.1 - a ≤ b; linarith [hp.1.2]⟩, hp.2⟩
  have hw_zero := neutral_right_zero_of_homog (w := w) (add_pos ha hb) hτ hw_cont
    (fun x hx' t ht' ↦ ht (x - a) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ t ht')
    (fun t ht' ↦ (hx t ⟨by linarith [ht'.1], ht'.2⟩).comp
      (differentiable_id.sub_const a).differentiableOn
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun x hx' t ht' ↦ by
      rw [show deriv (fun y ↦ w y t) = fun y ↦ deriv (fun z ↦ e z t) (y - a) from
        funext fun y ↦ deriv_comp_sub_const (fun z ↦ e z t) a y]
      exact (hxx (x - a) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ t
        ⟨by linarith [ht'.1], ht'.2⟩).comp x (differentiableAt_id.sub_const a))
    (fun x hx' t ht' ↦ by
      have hd_sp : ∀ s : ℝ, spatialDeriv2 w x s = spatialDeriv2 e (x - a) s := fun s ↦ by
        rw [spatialDeriv2_apply, spatialDeriv2_apply,
          show (fun y ↦ deriv (fun z ↦ w z s) y) = fun y ↦ deriv (fun z ↦ e z s) (y - a) from
            funext fun y ↦ deriv_comp_sub_const (fun z ↦ e z s) a y,
          deriv_comp_sub_const (fun z ↦ deriv (fun u ↦ e u s) z) a x]
      have hp := hpde (x - a) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ t ht'
      rw [neutralDelayOp_apply, timeDeriv_apply, hd_sp t, hd_sp (t - τ)]
      rw [neutralDelayOp_apply, timeDeriv_apply, Pi.zero_apply, Pi.zero_apply] at hp; exact hp)
    (fun x hx' t ht' ↦ hhist (x - a) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ t ht')
    (fun t ht' ↦ by change e (a + b - a) t = 0; rw [add_sub_cancel_left]; exact hright t ht')
    (fun t ht' ↦ Or.inl (by change e (0 - a) t = 0; rw [zero_sub]; exact hleft t ht'))
  intro x hx' t ht'
  have hval := hw_zero (x + a) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ t ht'
  change e (x + a - a) t = 0 at hval; rw [add_sub_cancel_right] at hval
  exact sub_eq_zero.mp hval

private lemma error_conv_of_zero {a b τ T : ℝ} {u u_ref : ℝ → ℝ → ℝ} {u₁ u₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu_eq : ∀ x ∈ Icc (-a) b, ∀ t ∈ Ico (-τ) T, u x t = u_ref x t) :
    (((∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₁ k x t - u_ref x t) atTop (𝓝 0)) →
      (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₂ k x t - u_ref x t) atTop (𝓝 0)) →
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₁ k x t) atTop (𝓝 (u x t))) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₂ k x t) atTop (𝓝 (u x t))))) ∧
    (((∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ k x t - u_ref x t = 0) →
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₂ k x t - u_ref x t = 0) →
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t))) :=
  ⟨fun he₁ he₂ ↦ ⟨fun x hx t ht ↦ by rw [hu_eq x ⟨hx.1, hx.2.trans hb.le⟩ t ht]; simpa
      [sub_add_cancel] using (he₁ x hx t ht).add_const (u_ref x t),
    fun x hx t ht ↦ by rw [hu_eq x ⟨(neg_nonpos.mpr ha.le).trans hx.1, hx.2⟩ t ht]; simpa
      [sub_add_cancel] using (he₂ x hx t ht).add_const (u_ref x t)⟩,
   fun hz₁ hz₂ ↦ ⟨fun k hk x hx t ht ↦ by
      rw [hu_eq x ⟨hx.1, hx.2.trans hb.le⟩ t ht]; exact sub_eq_zero.mp (hz₁ k hk x hx t ht),
    fun k hk x hx t ht ↦ by
      rw [hu_eq x ⟨(neg_nonpos.mpr ha.le).trans hx.1, hx.2⟩ t ht]
      exact sub_eq_zero.mp (hz₂ k hk x hx t ht)⟩⟩

/-- Inhomogeneous error-reduction corollary for equal-subdomain neutral DNWR. -/
theorem neutral_dnwr_error_reduction {a b μ c r d τ T θ : ℝ}
    {f H : ℝ → ℝ → ℝ} {g_left h_right : ℝ → ℝ} {u u_ref : ℝ → ℝ → ℝ}
    {h : ℕ → ℝ → ℝ} {u₁ u₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hu : IsNeutralDelayModelSol a b μ c r d τ T f H g_left h_right u)
    (hu_ref : IsNeutralDelayModelSol a b μ c r d τ T f H g_left h_right u_ref)
    (hseq : IsNeutralDNWRSeq a b μ c r d τ T θ h
      (fun k x t ↦ u₁ k x t - u_ref x t) (fun k x t ↦ u₂ k x t - u_ref x t)) :
    IsNeutralDelayModelSol a b μ c r d τ T 0 0 0 0 (fun x t ↦ u x t - u_ref x t) ∧
      (0 < θ → θ < 1 → θ ≠ 1 / 2 →
        (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₁ k x t) atTop (𝓝 (u x t))) ∧
        (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₂ k x t) atTop (𝓝 (u x t)))) ∧
      (θ = 1 / 2 →
        (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
        (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t)) := by
  have hb : 0 < b := hab ▸ ha
  obtain ⟨hlim, hz2⟩ := error_conv_of_zero (u₁ := u₁) (u₂ := u₂) ha hb
    (neutral_model_unique ha hb hτ hu hu_ref)
  refine ⟨isNeutralDelayModelSol_sub hτ.le hu hu_ref, fun hθ₀ hθ₁ hθ_half ↦ ?_, fun hθ ↦ ?_⟩
  · obtain ⟨_, _, _, _, he₁, he₂⟩ := neutral_dnwr_linear_convergence ha hab hτ hθ₀ hθ₁ hθ_half hseq
    exact hlim he₁ he₂
  · obtain ⟨_, he₁, he₂⟩ := neutral_dnwr_two_iter_convergence ha hab hτ hθ hseq
    exact hz2 he₁ he₂

/-- Single-step equal-subdomain NNWR Neumann trace doubling (`φ₁ = 2 h_k`, `φ₂ = 2 h_k`) and
interface contraction `h_{k+1}(t) = (1 - 4θ) h_k(t)` on `(0, T)` for the neutral delay PDE. -/
theorem neutral_nnwr_step {a b μ c r d τ T θ : ℝ} {h : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsNeutralNNWRSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂) (k : ℕ) :
    (∀ t ∈ Ioo 0 T, φ₁ (k + 1) 0 t = 2 * h k t) ∧
      (∀ t ∈ Ioo 0 T, φ₂ (k + 1) 0 t = 2 * h k t) ∧
      (∀ t ∈ Ioo 0 T, h (k + 1) t = (1 - 4 * θ) * h k t) := by
  subst b; rw [isNeutralNNWRSeq_iff] at hseq; obtain ⟨he₁, he₂, hφ₁, hφ₂, hupd⟩ := hseq k
  have he₂_eq := neutral_dirichlet_right_unique ha hτ he₂
    (isNeutralDirichletRightSol_reflectOrigin he₁)
  have hφ₁_eq := neutral_neumann_left_unique ha hτ hφ₁
    (isNeutralNeumannLeftSol_two_mul_of_dirichletLeft ha hτ he₁ he₂_eq)
  have hφ₂_eq := neutral_neumann_right_unique ha hτ hφ₂
    (isNeutralNeumannRightSol_reflectOrigin hφ₁)
  have he₁_tr : ∀ t ∈ Ioo 0 T, e₁ (k + 1) 0 t = h k t := by
    rw [isNeutralDirichletLeftSol_iff] at he₁; exact he₁.2.2.2.2.2.2.2.2
  have hφ₁_0 : ∀ t ∈ Ioo 0 T, φ₁ (k + 1) 0 t = 2 * h k t := fun t ht ↦
    (hφ₁_eq 0 (right_mem_Icc.mpr (by linarith)) t ⟨by linarith [ht.1], ht.2⟩).trans
      (by rw [he₁_tr t ht])
  have hφ₂_0 : ∀ t ∈ Ioo 0 T, φ₂ (k + 1) 0 t = 2 * h k t := fun t ht ↦
    (hφ₂_eq 0 (left_mem_Icc.mpr ha.le) t ⟨by linarith [ht.1], ht.2⟩).trans
      (by simp [reflectOrigin_apply, hφ₁_0 t ht])
  exact ⟨hφ₁_0, hφ₂_0, fun t ht ↦
    (hupd t ht).trans (nnwrUpdate_of_two_add_two θ (h k) _ _ (hφ₁_0 t ht) (hφ₂_0 t ht))⟩

/-- Closed-form interface error formula `h_k(t) = (1 - 4θ)^k h_0(t)` on `(0, T)` for equal-subdomain
NNWR on the neutral PDE with time delay. -/
theorem neutral_nnwr_interface_eq {a b μ c r d τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsNeutralNNWRSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂) :
    ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = (1 - 4 * θ) ^ k * h 0 t :=
  iter_eq_pow_mul (fun k ↦ (neutral_nnwr_step ha hab hτ hseq k).2.2)

private lemma neutral_nnwr_subdomain_scale {a b μ c r d τ T θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsNeutralNNWRSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂) (k : ℕ) :
    (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, e₁ (k + 1) x t = (1 - 4 * θ) ^ k * e₁ 1 x t) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, e₂ (k + 1) x t = (1 - 4 * θ) ^ k * e₂ 1 x t) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, φ₁ (k + 1) x t = (1 - 4 * θ) ^ k * φ₁ 1 x t) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, φ₂ (k + 1) x t = (1 - 4 * θ) ^ k * φ₂ 1 x t) := by
  have hb : 0 < b := hab ▸ ha; have hpow := neutral_nnwr_interface_eq ha hab hτ hseq k
  rw [isNeutralNNWRSeq_iff] at hseq
  obtain ⟨he₁_0, he₂_0, hφ₁_0, hφ₂_0, _⟩ := hseq 0
  obtain ⟨he₁_k, he₂_k, hφ₁_k, hφ₂_k, _⟩ := hseq k
  set ρ : ℝ := (1 - 4 * θ) ^ k
  have he₁_eq := neutral_dirichlet_left_unique ha hτ he₁_k
    (isNeutralDirichletLeftSol_congr_interface (isNeutralDirichletLeftSol_const_mul ρ he₁_0)
      (fun t ht ↦ (hpow t ht).symm))
  have he₂_eq := neutral_dirichlet_right_unique hb hτ he₂_k
    (isNeutralDirichletRightSol_congr_interface (isNeutralDirichletRightSol_const_mul ρ he₂_0)
      (fun t ht ↦ (hpow t ht).symm))
  have hflux_eq : ∀ t ∈ Ioo 0 T,
      ρ * (boundarySpatialDeriv (e₁ 1) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ 1) (Icc 0 b) 0 t) =
        boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t := fun t ht ↦ by
    have ht_m : t ∈ Ico (-τ) T := ⟨by linarith [ht.1], ht.2⟩
    have hd₁ : boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t =
        ρ * boundarySpatialDeriv (e₁ 1) (Icc (-a) 0) 0 t := by
      rw [← boundarySpatialDeriv_const_mul]; simp only [boundarySpatialDeriv_apply]
      exact derivWithin_congr (fun y hy ↦ he₁_eq y hy t ht_m)
        (he₁_eq 0 (right_mem_Icc.mpr (by linarith)) t ht_m)
    have hd₂ : boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
        ρ * boundarySpatialDeriv (e₂ 1) (Icc 0 b) 0 t := by
      rw [← boundarySpatialDeriv_const_mul]; simp only [boundarySpatialDeriv_apply]
      exact derivWithin_congr (fun y hy ↦ he₂_eq y hy t ht_m)
        (he₂_eq 0 (left_mem_Icc.mpr hb.le) t ht_m)
    rw [hd₁, hd₂]; ring
  exact ⟨he₁_eq, he₂_eq, neutral_neumann_left_unique ha hτ hφ₁_k
    (isNeutralNeumannLeftSol_congr_flux (isNeutralNeumannLeftSol_const_mul ρ hφ₁_0) hflux_eq),
    neutral_neumann_right_unique hb hτ hφ₂_k (isNeutralNeumannRightSol_congr_flux
      (isNeutralNeumannRightSol_const_mul ρ hφ₂_0) fun t ht ↦ by
        change ρ * -(boundarySpatialDeriv (e₁ 1) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ 1) (Icc 0 b) 0 t) = _; linarith [hflux_eq t ht])⟩

/-- Equal-subdomain linear convergence of NNWR for the neutral PDE with time delay when
`θ ∈ (0, 1 / 2)` and `θ ≠ 1 / 4`, irrespective of the time horizon `T`. -/
theorem neutral_nnwr_linear_convergence {a b μ c r d τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1 / 2) (hθ_quarter : θ ≠ 1 / 4)
    (hseq : IsNeutralNNWRSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂) :
    0 < |1 - 4 * θ| ∧ |1 - 4 * θ| < 1 ∧
      (∀ k : ℕ, ∀ t ∈ Ioo 0 T, |h k t| = |1 - 4 * θ| ^ k * |h 0 t|) ∧
      (∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ h k t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₁ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₂ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ φ₁ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ φ₂ k x t) atTop (𝓝 0)) := by
  have hlt := abs_one_sub_four_mul_lt_one hθ₀ hθ₁
  have hstep := fun k ↦ (neutral_nnwr_step ha hab hτ hseq k).2.2
  have hlim {g : ℕ → ℝ} (hg : ∀ k, g (k + 1) = (1 - 4 * θ) ^ k * g 1) :
      Tendsto g atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, funext hg]
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (g 1)
  let sc := neutral_nnwr_subdomain_scale ha hab hτ hseq
  exact ⟨abs_one_sub_four_mul_pos hθ_quarter, hlt,
    fun k _ ht ↦ abs_succ_of_geometric_iter hstep k ht,
    fun _ ht ↦ tendsto_geometric_of_iter hlt hstep ht,
    fun x hx t ht ↦ hlim fun k ↦ (sc k).1 x hx t ht,
    fun x hx t ht ↦ hlim fun k ↦ (sc k).2.1 x hx t ht,
    fun x hx t ht ↦ hlim fun k ↦ (sc k).2.2.1 x hx t ht,
    fun x hx t ht ↦ hlim fun k ↦ (sc k).2.2.2 x hx t ht⟩

/-- Equal-subdomain two-iteration exact convergence of NNWR for the neutral PDE with time delay at
`θ = 1 / 4`, irrespective of the time horizon `T`. -/
theorem neutral_nnwr_two_iter_convergence {a b μ c r d τ T θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hθ : θ = 1 / 4) (hseq : IsNeutralNNWRSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂) :
    (∀ k ≥ 1, ∀ t ∈ Ioo 0 T, h k t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, e₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, e₂ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, φ₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, φ₂ k x t = 0) := by
  have hz2 (g : ℕ → ℝ) (hg : ∀ k, g (k + 1) = (1 - 4 * θ) ^ k * g 1) {k : ℕ} (hk : k ≥ 2) :
      g k = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    rw [hg (m + 1), hθ, one_sub_four_mul_quarter, zero_pow (by omega), zero_mul]
  let sc := neutral_nnwr_subdomain_scale ha hab hτ hseq
  exact ⟨fun k hk t ht ↦ by
      rw [neutral_nnwr_interface_eq ha hab hτ hseq k t ht, hθ, one_sub_four_mul_quarter,
        zero_pow (by omega), zero_mul],
    fun k hk x hx t ht ↦ hz2 (fun m ↦ e₁ m x t) (fun m ↦ (sc m).1 x hx t ht) hk,
    fun k hk x hx t ht ↦ hz2 (fun m ↦ e₂ m x t) (fun m ↦ (sc m).2.1 x hx t ht) hk,
    fun k hk x hx t ht ↦ hz2 (fun m ↦ φ₁ m x t) (fun m ↦ (sc m).2.2.1 x hx t ht) hk,
    fun k hk x hx t ht ↦ hz2 (fun m ↦ φ₂ m x t) (fun m ↦ (sc m).2.2.2 x hx t ht) hk⟩

/-- Inhomogeneous error-reduction corollary for equal-subdomain neutral NNWR. -/
theorem neutral_nnwr_error_reduction {a b μ c r d τ T θ : ℝ}
    {f H : ℝ → ℝ → ℝ} {g_left h_right : ℝ → ℝ} {u u_ref : ℝ → ℝ → ℝ}
    {h : ℕ → ℝ → ℝ} {u₁ u₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hu : IsNeutralDelayModelSol a b μ c r d τ T f H g_left h_right u)
    (hu_ref : IsNeutralDelayModelSol a b μ c r d τ T f H g_left h_right u_ref)
    (hseq : IsNeutralNNWRSeq a b μ c r d τ T θ h
      (fun k x t ↦ u₁ k x t - u_ref x t) (fun k x t ↦ u₂ k x t - u_ref x t) φ₁ φ₂) :
    IsNeutralDelayModelSol a b μ c r d τ T 0 0 0 0 (fun x t ↦ u x t - u_ref x t) ∧
      (0 < θ → θ < 1 / 2 → θ ≠ 1 / 4 →
        (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₁ k x t) atTop (𝓝 (u x t))) ∧
        (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ u₂ k x t) atTop (𝓝 (u x t)))) ∧
      (θ = 1 / 4 →
        (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, u₁ k x t = u x t) ∧
        (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, u₂ k x t = u x t)) := by
  have hb : 0 < b := hab ▸ ha
  obtain ⟨hlim, hz2⟩ := error_conv_of_zero (u₁ := u₁) (u₂ := u₂) ha hb
    (neutral_model_unique ha hb hτ hu hu_ref)
  refine ⟨isNeutralDelayModelSol_sub hτ.le hu hu_ref, fun hθ₀ hθ₁ hθ_q ↦ ?_, fun hθ ↦ ?_⟩
  · obtain ⟨_, _, _, _, he₁, he₂, _, _⟩ := neutral_nnwr_linear_convergence ha hab hτ hθ₀ hθ₁ hθ_q
      hseq
    exact hlim he₁ he₂
  · obtain ⟨_, he₁, he₂, _, _⟩ := neutral_nnwr_two_iter_convergence ha hab hτ hθ hseq
    exact hz2 he₁ he₂

private lemma csinh_ccosh_neutralDispersion_ne_zero {L μ c r d τ : ℝ} {z : ℂ}
    (hL : 0 < L) (hμ : 0 < μ)
    (hslit : (z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
      (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)) ∈ Complex.slitPlane) :
    Complex.sinh (neutralDispersion μ c r d τ z * L) ≠ 0 ∧
      Complex.cosh (neutralDispersion μ c r d τ z * L) ≠ 0 := by
  have hmul : 0 < (neutralDispersion μ c r d τ z * (L : ℂ)).re := by
    rw [Complex.re_mul_ofReal]; exact mul_pos (re_neutralDispersion_pos hμ hslit) hL
  exact ⟨Complex.sinh_ne_zero_of_re_pos hmul, Complex.cosh_ne_zero_of_re_pos hmul⟩

/-- Unequal-subdomain (`a, b > 0`) Laplace-domain DNWR iteration for `neutralDispersion`. -/
theorem laplace_neutral_dnwr_iter (θ : ℂ) {a b μ c r d τ : ℝ} {z : ℂ} (hb : 0 < b) (hμ : 0 < μ)
    (hslit : (z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
      (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)) ∈ Complex.slitPlane) (h_hat : ℕ → ℂ)
    (hrec : ∀ k : ℕ, h_hat (k + 1) =
      θ * intervalDNWRNeumannRight a b (neutralDispersion μ c r d τ z) (h_hat k) 0 +
        (1 - θ) * h_hat k) (k : ℕ) :
    h_hat k = (1 - θ - θ * (Complex.coth (neutralDispersion μ c r d τ z * a) /
      Complex.coth (neutralDispersion μ c r d τ z * b))) ^ k * h_hat 0 := by
  obtain ⟨hsb, hcb⟩ := csinh_ccosh_neutralDispersion_ne_zero hb hμ hslit
  rw [laplace_interval_dnwr_iter θ a b (neutralDispersion μ c r d τ z) h_hat hrec k,
    intervalDNWRFactor_eq_coth_div θ a hsb hcb]

/-- Unequal-subdomain (`a, b > 0`) Laplace-domain NNWR iteration for `neutralDispersion`. -/
theorem laplace_neutral_nnwr_iter (θ : ℂ) {a b μ c r d τ : ℝ} {z : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ)
    (hslit : (z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
      (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)) ∈ Complex.slitPlane) (g_hat : ℕ → ℂ)
    (hrec : ∀ k : ℕ, g_hat (k + 1) = g_hat k - θ *
      (intervalNNWRNeumannLeft a b (neutralDispersion μ c r d τ z) (g_hat k) 0 +
        intervalNNWRNeumannRight a b (neutralDispersion μ c r d τ z) (g_hat k) 0)) (k : ℕ) :
    g_hat k = (1 - θ * (2 + Complex.coth (neutralDispersion μ c r d τ z * a) /
        Complex.coth (neutralDispersion μ c r d τ z * b) +
      Complex.coth (neutralDispersion μ c r d τ z * b) /
        Complex.coth (neutralDispersion μ c r d τ z * a))) ^ k * g_hat 0 := by
  obtain ⟨hsa, hca⟩ := csinh_ccosh_neutralDispersion_ne_zero ha hμ hslit
  obtain ⟨hsb, hcb⟩ := csinh_ccosh_neutralDispersion_ne_zero hb hμ hslit
  rw [laplace_interval_nnwr_iter θ hsa hca hsb hcb g_hat hrec k,
    intervalNNWRFactor_eq_coth_div θ hsa hca hsb hcb]

/-- Stationarity of the literal printed neutral NNWR iteration `IsNeutralNNWRLiteralEq24Seq`
(`∂_x φ_i^k = ∂_x e_1^k - ∂_x e_1^k`): every trajectory satisfies `h_k(t) = h_0(t)` on `(0, T)`. -/
theorem neutral_nnwr_literal_eq24_stationary {a b μ c r d τ T θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsNeutralNNWRLiteralEq24Seq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂) :
    ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = h 0 t := by
  have hb : 0 < b := hab ▸ ha; rw [isNeutralNNWRLiteralEq24Seq_iff] at hseq
  have hstep : ∀ m : ℕ, ∀ s ∈ Ioo 0 T, h (m + 1) s = 1 * h m s := fun m s hs ↦ by
    obtain ⟨_, _, hφ₁, hφ₂, hupd⟩ := hseq m
    have hs_m : s ∈ Ico (-τ) T := ⟨by linarith [hs.1], hs.2⟩
    have hφ₁_0 := neutral_neumann_left_unique ha hτ
      (isNeutralNeumannLeftSol_congr_flux hφ₁ fun _ _ ↦ sub_self _)
      (isNeutralNeumannLeftSol_zero a μ c r d τ T) 0 (right_mem_Icc.mpr (by linarith)) s hs_m
    have hφ₂_0 := neutral_neumann_right_unique hb hτ
      (isNeutralNeumannRightSol_congr_flux hφ₂ fun _ _ ↦ sub_self _)
      (isNeutralNeumannRightSol_zero b μ c r d τ T) 0 (left_mem_Icc.mpr hb.le) s hs_m
    simp only [Pi.zero_apply] at hφ₁_0 hφ₂_0
    rw [hupd s hs, nnwrUpdate_apply, hφ₁_0, hφ₂_0]; ring
  exact fun k t ht ↦ by simpa using iter_eq_pow_mul hstep k t ht

/-- Stationarity of the unoriented neutral NNWR iteration `IsNeutralNNWRUnorientedSeq`
(`∂_x φ_i^k = ∂_x e_1^k - ∂_x e_2^k` without outward-normal sign on `Ω_2`): on equal subdomains,
`φ₂^{k+1}(0, t) = -φ₁^{k+1}(0, t)` and `h_k(t) = h_0(t)` for all `k` and `t ∈ (0, T)`. -/
theorem neutral_nnwr_unoriented_stationary {a b μ c r d τ T θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsNeutralNNWRUnorientedSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂) :
    ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = h 0 t := by
  subst b; rw [isNeutralNNWRUnorientedSeq_iff] at hseq
  have hstep : ∀ m : ℕ, ∀ s ∈ Ioo 0 T, h (m + 1) s = 1 * h m s := fun m s hs ↦ by
    obtain ⟨_, _, hφ₁, hφ₂, hupd⟩ := hseq m
    have hcancel : φ₂ (m + 1) 0 s = -φ₁ (m + 1) 0 s := by
      simpa [reflectOrigin_apply] using neutral_neumann_right_unique ha hτ hφ₂
        (isNeutralNeumannRightSol_neg_reflectOrigin hφ₁) 0 (left_mem_Icc.mpr ha.le)
        s ⟨by linarith [hs.1], hs.2⟩
    rw [hupd s hs, nnwrUpdate_of_neg_cancel θ (h m) _ _ hcancel, one_mul]
  exact fun k t ht ↦ by simpa using iter_eq_pow_mul hstep k t ht

/-! ### 3. Bromwich Existence, Benchmark Instantiation, and Literal NNWR Counterexamples -/

private noncomputable def neutralSigma0 (c r d τ : ℝ) : ℝ :=
  max (|r| + |d| + 2) (4 * c ^ 2 / τ + 1)

private lemma two_le_neutralSigma0 (c r d τ : ℝ) : 2 ≤ neutralSigma0 c r d τ :=
  le_trans (by linarith [abs_nonneg r, abs_nonneg d]) (le_max_left _ _)

private lemma neutralDispersion_halfPlane_estimates {μ c r d τ : ℝ} {z : ℂ}
    (hμ : 0 < μ) (hτ : 0 < τ) (hz : neutralSigma0 c r d τ ≤ z.re) :
    1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z) ≠ 0 ∧
      (z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
        (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)) ∈ Complex.slitPlane ∧
      1 / (2 * μ) ≤ (neutralDispersion μ c r d τ z).re ∧
      ‖neutralDispersion μ c r d τ z‖ ≤
        ((1 + (4 / 3) * (1 + |r| + |d|)) / μ) * (1 + ‖z‖) := by
  have hz_rd : |r| + |d| + 2 ≤ z.re := (le_max_left _ _).trans hz
  have hz_c : 4 * c ^ 2 / τ + 1 ≤ z.re := (le_max_right _ _).trans hz
  have hz_re_pos : 0 ≤ z.re := by linarith [abs_nonneg r, abs_nonneg d]
  have hexp_le_one : Real.exp (-(τ * z.re)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hc_exp : c ^ 2 * Real.exp (-(τ * z.re)) ≤ 1 / 4 := by
    have hm := mul_le_mul_of_nonneg_right hz_c hτ.le
    have hdiv : (4 * c ^ 2 / τ + 1) * τ = 4 * c ^ 2 + τ := by field_simp [hτ.ne']
    have h2 : 4 * c ^ 2 ≤ Real.exp (τ * z.re) := by linarith [Real.add_one_le_exp (τ * z.re)]
    have h3 : 4 * c ^ 2 * Real.exp (-(τ * z.re)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)
    linarith
  set u : ℂ := (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)
  set B : ℂ := 1 + u; set A : ℂ := z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)
  set W : ℂ := A / B
  have hu_norm : ‖u‖ ≤ 1 / 4 := by
    have hnorm_eq : ‖u‖ = c ^ 2 * Real.exp (-(τ * z.re)) := by
      dsimp [u]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Complex.norm_exp, _root_.neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    linarith
  have hB_re : 3 / 4 ≤ B.re := by
    change 3 / 4 ≤ (1 + u).re; rw [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le u.re, Complex.abs_re_le_norm u]
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    have h := congrArg Complex.re h0; simp only [Complex.zero_re] at h; linarith
  have hB_lb : 3 / 4 ≤ ‖B‖ := hB_re.trans ((le_abs_self B.re).trans (Complex.abs_re_le_norm B))
  have hB_ub : ‖B‖ ≤ 5 / 4 := (norm_add_le (1 : ℂ) u).trans (by norm_num; linarith)
  have hd_norm : ‖(d : ℂ) * Complex.exp (-(τ : ℂ) * z)‖ ≤ |d| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, _root_.neg_mul,
      Complex.neg_re, Complex.re_ofReal_mul]
    exact mul_le_of_le_one_right (abs_nonneg d) hexp_le_one
  have hA_re : 2 ≤ A.re := by
    have hd_le := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hd_norm)
    change 2 ≤ (z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)).re
    rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re]; linarith [le_abs_self r]
  have hA_lb : 2 ≤ ‖A‖ := hA_re.trans ((le_abs_self A.re).trans (Complex.abs_re_le_norm A))
  have hA_ub : ‖A‖ ≤ (1 + |r| + |d|) * (1 + ‖z‖) := by
    have hzr : ‖z - (r : ℂ)‖ ≤ ‖z‖ + |r| := by simpa [Complex.norm_real] using norm_sub_le z (r : ℂ)
    have h1 := norm_sub_le (z - (r : ℂ)) ((d : ℂ) * Complex.exp (-(τ : ℂ) * z))
    nlinarith [norm_nonneg z, abs_nonneg r, abs_nonneg d]
  have hW_slit : W ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; by_contra hnot; push Not at hnot
    have hW_eq : W = (W.re : ℂ) := by apply Complex.ext <;> simp [hnot.2]
    have hAB : A = (W.re : ℂ) * B := by rw [← hW_eq]; exact (div_mul_cancel₀ A hB_ne).symm
    have hAre_eq : A.re = W.re * B.re := by rw [hAB, Complex.re_ofReal_mul]
    nlinarith
  have hre_lb : 1 / (2 * μ) ≤ (neutralDispersion μ c r d τ z).re := by
    set Bc : ℂ := (starRingEnd ℂ) B
    have hBc_ne : Bc ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hB_ne
    have hBB : B * Bc = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · dsimp [Bc]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
          sub_neg_eq_add]; simpa [sq, Complex.normSq_apply] using Complex.normSq_eq_norm_sq B
      · dsimp [Bc]; simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have hW_conj : W = (A * Bc) / ((‖B‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [W]; rw [← hBB, mul_div_mul_right A B hBc_ne]
    have hAB_norm : (3 / 4) * ‖A‖ ≤ ‖A * Bc‖ := by
      dsimp [Bc]; rw [norm_mul, Complex.norm_conj]; nlinarith
    have hAu_re : -(1 / 4) * ‖A‖ ≤ (A * (starRingEnd ℂ) u).re := by
      have h1 : |(A * (starRingEnd ℂ) u).re| ≤ (1 / 4) * ‖A‖ :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj]; nlinarith)
      linarith [neg_abs_le (A * (starRingEnd ℂ) u).re]
    have hre_add : (A * Bc).re = A.re + (A * (starRingEnd ℂ) u).re := by
      dsimp [Bc, B]; rw [map_add, map_one, mul_add, mul_one, Complex.add_re]
    have hW_sum : 1 / 2 ≤ ‖W‖ + W.re := by
      rw [hW_conj, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        Complex.div_ofReal_re, ← add_div, le_div_iff₀ (by positivity : 0 < ‖B‖ ^ 2)]
      nlinarith
    rw [neutralDispersion_apply, Complex.div_ofReal_re]
    change 1 / (2 * μ) ≤ (W ^ ((1 : ℂ) / 2)).re / μ
    rw [show (1 : ℝ) / (2 * μ) = (1 / 2) / μ by ring]
    exact div_le_div_of_nonneg_right
      (by nlinarith [Complex.sq_re_cpow_half hW_slit, Complex.re_cpow_half_pos hW_slit]) hμ.le
  have hnorm_ub : ‖neutralDispersion μ c r d τ z‖ ≤
      ((1 + (4 / 3) * (1 + |r| + |d|)) / μ) * (1 + ‖z‖) := by
    have hW_norm : ‖W‖ ≤ (4 / 3) * (1 + |r| + |d|) * (1 + ‖z‖) := by
      dsimp [W]; rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖B‖)]
      linarith [mul_le_mul_of_nonneg_right hB_lb
        (by positivity : 0 ≤ (4 / 3) * (1 + |r| + |d|) * (1 + ‖z‖))]
    have hcpow_le : ‖W ^ ((1 : ℂ) / 2)‖ ≤ (1 + (4 / 3) * (1 + |r| + |d|)) * (1 + ‖z‖) := by
      rw [Complex.norm_cpow_half]
      nlinarith [Real.sqrt_nonneg ‖W‖, Real.sq_sqrt (norm_nonneg W), norm_nonneg W, norm_nonneg z]
    rw [neutralDispersion_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hμ.le,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcpow_le hμ.le
  exact ⟨hB_ne, hW_slit, hre_lb, hnorm_ub⟩

private noncomputable def neutralBromwichKernel (a μ c r d τ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  intervalDirichletLeft a (neutralDispersion μ c r d τ z) (bromwichOrder7Hat 0 z) x

private lemma norm_bromwichOrder7Hat_zero_le {z : ℂ} (hz : 2 ≤ z.re) :
    ‖bromwichOrder7Hat 0 z‖ ≤ 128 / (1 + ‖z‖) ^ 7 := by
  have hz1_re : 3 ≤ ‖z + 1‖ := (show 3 ≤ (z + 1).re by simp; linarith).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hz_sub : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_sub_le (z + 1) (1 : ℂ)
  have h1z : 1 + ‖z‖ ≤ 2 * ‖z + 1‖ := by linarith
  change ‖1 / (z + ((0 : ℝ) : ℂ) + 1) ^ 7‖ ≤ 128 / (1 + ‖z‖) ^ 7
  rw [Complex.ofReal_zero, add_zero, one_div, norm_inv, norm_pow]
  calc (‖z + 1‖ ^ 7)⁻¹ = 128 * ((2 * ‖z + 1‖) ^ 7)⁻¹ := by rw [mul_pow, mul_inv]; ring
    _ ≤ 128 * ((1 + ‖z‖) ^ 7)⁻¹ := by gcongr
    _ = 128 / (1 + ‖z‖) ^ 7 := div_eq_mul_inv _ _

private lemma one_add_sq_le_vertical (σ y : ℝ) :
    1 + y ^ 2 ≤ (1 + ‖(σ : ℂ) + (y : ℂ) * Complex.I‖) ^ 2 := by
  set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have him : |y| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  calc 1 + y ^ 2 = 1 + |y| ^ 2 := by rw [sq_abs]
    _ ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
    _ ≤ (1 + ‖z‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2

private lemma neutralBromwichKernel_iteratedDeriv_bounds {a μ : ℝ} (c r d : ℝ) {τ : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (hτ : 0 < τ) (k : ℕ) (hk : k ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, neutralSigma0 c r d τ ≤ z.re → ∀ x ∈ Icc (-a) 0,
      ‖iteratedDeriv k (neutralBromwichKernel a μ c r d τ z) x‖ ≤
        C / (1 + ‖z‖) ^ (5 - k + 2) := by
  set δ : ℝ := a / (2 * μ); have hδ : 0 < δ := by positivity
  set M_hyp : ℝ := 2 / (1 - Real.exp (-2 * δ))
  have hM_pos : 0 < M_hyp := div_pos two_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  set C_α : ℝ := (1 + (4 / 3) * (1 + |r| + |d|)) / μ; have hC_α : 0 < C_α := by positivity
  refine ⟨128 * M_hyp * C_α ^ k, by positivity, fun z hz x hx ↦ ?_⟩
  obtain ⟨_, _, hre_lb, hnorm_ub⟩ := neutralDispersion_halfPlane_estimates hμ hτ hz
  have hα1 : ‖neutralDispersion μ c r d τ z‖ ≤ C_α * (1 + ‖z‖) := hnorm_ub
  have hhat := norm_bromwichOrder7Hat_zero_le ((two_le_neutralSigma0 c r d τ).trans hz)
  set α : ℂ := neutralDispersion μ c r d τ z
  have hx_add_nn : 0 ≤ x + a := by linarith [hx.1]
  have hx_add_le : x + a ≤ a := by linarith [hx.2]
  have hα_re_nn : 0 ≤ α.re := le_trans (by positivity) hre_lb
  have hαa : δ ≤ α.re * a :=
    (show δ = (1 / (2 * μ)) * a by dsimp [δ]; ring).trans_le
      (mul_le_mul_of_nonneg_right hre_lb ha.le)
  have hexp_le : Real.exp (-(α.re * (a - (x + a)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα_re_nn (by linarith [hx.2])))
  have hsinh_bd : ‖Complex.sinh (α * (x + a)) / Complex.sinh (α * a)‖ ≤ M_hyp := by
    rw [← Complex.ofReal_add]
    exact (Complex.norm_sinh_div_sinh_le_of_re_ge hδ hx_add_nn hx_add_le hαa).trans
      (mul_le_of_le_one_right hM_pos.le hexp_le)
  have hcosh_bd : ‖Complex.cosh (α * (x + a)) / Complex.sinh (α * a)‖ ≤ M_hyp := by
    rw [← Complex.ofReal_add]
    exact (Complex.norm_cosh_div_sinh_le_of_re_ge hδ hx_add_nn hx_add_le hαa).trans
      (mul_le_of_le_one_right hM_pos.le hexp_le)
  have h1z_pos : 0 < 1 + ‖z‖ := by positivity
  rcases k with _ | _ | k
  · simp only [iteratedDeriv_zero, neutralBromwichKernel, intervalDirichletLeft_apply, pow_zero,
      mul_one, Nat.sub_zero]
    rw [mul_div_assoc, norm_mul]
    exact (mul_le_mul hhat hsinh_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [Nat.zero_add, iteratedDeriv_one, pow_one, show 5 - 1 + 2 = 6 by omega]
    unfold neutralBromwichKernel
    rw [deriv_intervalDirichletLeft, mul_div_assoc, norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul hhat hα1 (norm_nonneg _) (by positivity))
      hcosh_bd (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show (1 + ‖z‖) ^ 7 = (1 + ‖z‖) * (1 + ‖z‖) ^ 6 by ring]; field_simp [h1z_pos.ne']
  · obtain rfl : k = 0 := by omega
    rw [show 0 + 1 + 1 = 2 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show 5 - 2 + 2 = 5 by omega]
    unfold neutralBromwichKernel
    rw [deriv_deriv_intervalDirichletLeft, intervalDirichletLeft_apply, mul_div_assoc,
      norm_mul, norm_pow, norm_mul]
    have hα2 : ‖α‖ ^ 2 ≤ C_α ^ 2 * (1 + ‖z‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hα1 2).trans_eq (by ring)
    refine (mul_le_mul hα2 (mul_le_mul hhat hsinh_bd (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    rw [show (1 + ‖z‖) ^ 7 = (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 5 by ring]; field_simp [h1z_pos.ne']

private lemma differentiableOn_neutralBromwichKernel {a μ : ℝ} (c r d : ℝ) {τ : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (hτ : 0 < τ) (x : ℝ) :
    DifferentiableOn ℂ (fun z ↦ neutralBromwichKernel a μ c r d τ z x)
      {z : ℂ | neutralSigma0 c r d τ < z.re} ∧
    DifferentiableOn ℂ (fun z ↦ deriv (neutralBromwichKernel a μ c r d τ z) x)
      {z : ℂ | neutralSigma0 c r d τ < z.re} := by
  have hstep : ∀ z ∈ {z : ℂ | neutralSigma0 c r d τ < z.re},
      DifferentiableAt ℂ (bromwichOrder7Hat 0) z ∧
      DifferentiableAt ℂ (neutralDispersion μ c r d τ) z ∧
      Complex.sinh (neutralDispersion μ c r d τ z * a) ≠ 0 := fun z hz ↦ by
    have hz_gt : neutralSigma0 c r d τ < z.re := Set.mem_ofPred_eq.mp hz
    obtain ⟨hden, hslit, _, _⟩ := neutralDispersion_halfPlane_estimates hμ hτ hz_gt.le
    refine ⟨(hasHalfPlaneDecay_bromwichOrder7Hat 0).1.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (Set.mem_ofPred_eq.mpr (by linarith [two_le_neutralSigma0 c r d τ]))),
      differentiableAt_neutralDispersion μ c r d τ hden hslit,
      (csinh_ccosh_neutralDispersion_ne_zero ha hμ hslit).1⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨hhat, hα, hsa⟩ := hstep z hz
    unfold neutralBromwichKernel; simp only [intervalDirichletLeft_apply]
    exact ((hhat.mul ((hα.mul_const ((x : ℂ) + (a : ℂ))).csinh)).div
      ((hα.mul_const (a : ℂ)).csinh) hsa).differentiableWithinAt
  · obtain ⟨hhat, hα, hsa⟩ := hstep z hz
    rw [show (fun w ↦ deriv (neutralBromwichKernel a μ c r d τ w) x) =
      fun w ↦ bromwichOrder7Hat 0 w * neutralDispersion μ c r d τ w *
        Complex.cosh (neutralDispersion μ c r d τ w * (x + a)) /
        Complex.sinh (neutralDispersion μ c r d τ w * a) from
      funext fun _ ↦ deriv_intervalDirichletLeft a _ _ x]
    exact (((hhat.mul hα).mul ((hα.mul_const ((x : ℂ) + (a : ℂ))).ccosh)).div
      ((hα.mul_const (a : ℂ)).csinh) hsa).differentiableWithinAt

private lemma hasHalfPlaneDecay_neutralBromwichKernel {a μ : ℝ} (c r d : ℝ) {τ : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (hτ : 0 < τ) {x : ℝ} (hx : x ∈ Icc (-a) 0) :
    HasHalfPlaneDecay (neutralSigma0 c r d τ) 5
      (fun z ↦ neutralBromwichKernel a μ c r d τ z x) ∧
    HasHalfPlaneDecay (neutralSigma0 c r d τ) 3
      (fun z ↦ neutralDispersion μ c r d τ z ^ 2 * neutralBromwichKernel a μ c r d τ z x) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := neutralBromwichKernel_iteratedDeriv_bounds c r d ha hμ hτ 0 (by omega)
  obtain ⟨C₂, hC₂, hb₂⟩ := neutralBromwichKernel_iteratedDeriv_bounds c r d ha hμ hτ 2 (by omega)
  have hdK := (differentiableOn_neutralBromwichKernel c r d ha hμ hτ x).1
  have hdα : DifferentiableOn ℂ (neutralDispersion μ c r d τ)
      {z : ℂ | neutralSigma0 c r d τ < z.re} := fun z hz ↦ by
    obtain ⟨hden, hslit, _, _⟩ :=
      neutralDispersion_halfPlane_estimates hμ hτ (Set.mem_ofPred_eq.mp hz).le
    exact (differentiableAt_neutralDispersion μ c r d τ hden hslit).differentiableWithinAt
  refine ⟨?_, ?_⟩
  · rw [hasHalfPlaneDecay_iff]
    exact ⟨hdK, fun σ₁ hσ₁ ↦ ⟨C₀, hC₀, fun z hz ↦ by simpa using hb₀ z (hσ₁.le.trans hz) x hx⟩⟩
  · rw [hasHalfPlaneDecay_iff]
    refine ⟨(hdα.pow 2).mul hdK, fun σ₁ hσ₁ ↦ ⟨C₂, hC₂, fun z hz ↦ ?_⟩⟩
    have hbd := hb₂ z (hσ₁.le.trans hz) x hx
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hbd
    unfold neutralBromwichKernel at hbd ⊢; rwa [deriv_deriv_intervalDirichletLeft] at hbd

private lemma hasParamVerticalDecay_neutralBromwichKernel {a μ : ℝ} (c r d : ℝ) {τ : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (hτ : 0 < τ) :
    HasParamVerticalDecay (neutralSigma0 c r d τ + 1) (Ioo (-a) 0) 2
      (neutralBromwichKernel a μ c r d τ) := by
  set σ : ℝ := neutralSigma0 c r d τ + 1
  rw [hasParamVerticalDecay_iff]
  refine ⟨fun y ↦ ?_, fun x _ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · unfold neutralBromwichKernel; rw [intervalDirichletLeft_def]; simp only [Complex.sinh]
    have hlin : ContDiff ℝ 2 (fun x : ℝ ↦
        neutralDispersion μ c r d τ ((σ : ℂ) + (y : ℂ) * Complex.I) * ((x : ℂ) + (a : ℂ))) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.add contDiff_const)
    exact ((contDiff_const.mul
      (((Complex.contDiff_exp.comp hlin).sub (Complex.contDiff_exp.comp hlin.neg)).div_const 2)
      ).div_const _).contDiffOn
  · exact ((differentiableOn_neutralBromwichKernel c r d ha hμ hτ x).1.continuousOn.comp_continuous
      (by fun_prop) (fun y ↦ by simp [σ])).aestronglyMeasurable
  · refine ⟨Ioo (-a) 0, isOpen_Ioo.mem_nhds hx₀, Subset.rfl, fun j k hjk ↦ ?_⟩
    obtain ⟨C, hC, hb⟩ := neutralBromwichKernel_iteratedDeriv_bounds c r d ha hμ hτ k (by omega)
    refine ⟨C, hC, fun y x hx ↦ ?_⟩
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hbd := hb z (by simp [z, σ]) x ⟨hx.1.le, hx.2.le⟩
    have h1z_pos : 0 < 1 + ‖z‖ := by positivity
    have hzj : ‖z ^ j‖ ≤ (1 + ‖z‖) ^ j := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) (by linarith) j
    have hy_le : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ (5 - k - j + 2) :=
      (one_add_sq_le_vertical σ y).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega))
    rw [norm_mul]
    refine ((mul_le_mul hzj hbd (norm_nonneg _) (by positivity)).trans_eq ?_).trans
      (div_le_div_of_nonneg_left hC (by positivity) hy_le)
    rw [show 5 - k + 2 = j + (5 - k - j + 2) by omega, pow_add]; field_simp [h1z_pos.ne']

private lemma isNeutralDirichletLeftSol_bromwich {a μ : ℝ} (c r d : ℝ) {τ : ℝ} (T : ℝ)
    (ha : 0 < a) (hμ : 0 < μ) (hτ : 0 < τ) :
    IsNeutralDirichletLeftSol a μ c r d τ T
      (bromwichOrder7Waveform 0 (neutralSigma0 c r d τ + 1))
      (fun x t ↦ bromwichHalfPlaneReal (neutralSigma0 c r d τ + 1)
        (fun z ↦ neutralBromwichKernel a μ c r d τ z x) t) := by
  set σ₀ : ℝ := neutralSigma0 c r d τ; set σ : ℝ := σ₀ + 1
  have hσ : σ₀ < σ := by dsimp [σ]; linarith
  set F : ℂ → ℝ → ℂ := neutralBromwichKernel a μ c r d τ
  set E₁ : ℝ → ℝ → ℝ := fun x t ↦ bromwichHalfPlaneReal σ (fun z ↦ F z x) t
  have hparam := hasParamVerticalDecay_neutralBromwichKernel c r d ha hμ hτ
  obtain ⟨C₀, hC₀, hb₀⟩ := neutralBromwichKernel_iteratedDeriv_bounds c r d ha hμ hτ 0 (by omega)
  obtain ⟨C₁, hC₁, hb₁⟩ := neutralBromwichKernel_iteratedDeriv_bounds c r d ha hμ hτ 1 (by omega)
  have hcont_all : ContinuousOn (Function.uncurry E₁) (Icc (-a) 0 ×ˢ univ) := by
    rintro ⟨x₀, t₀⟩ _
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    simp only [bromwichHalfPlane_def, verticalLineIntegral_def]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ (Real.exp (|σ| * (|t₀| + 1)) * C₀) * (1 + y ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul _) ?_).const_mul (1 / (2 * (Real.pi : ℂ)))
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (((hasHalfPlaneDecay_neutralBromwichKernel c r d ha hμ hτ hp.1).1.mono_order
        (Nat.zero_le 5)).verticalIntegrable_cexp_mul hσ p.2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (prod_mem_nhds univ_mem (Metric.ball_mem_nhds t₀ one_pos))]
        with p hp1 hp2
      refine Eventually.of_forall fun y ↦ ?_
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have htb : |p.2| ≤ |t₀| + 1 := by
        have hd : |p.2 - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hp2.2
        linarith [abs_sub_abs_le_abs_sub p.2 t₀]
      have hexp : ‖Complex.exp (z * p.2)‖ ≤ Real.exp (|σ| * (|t₀| + 1)) := by
        rw [Complex.norm_exp, Complex.re_mul_ofReal, show z.re = σ by simp [z]]
        exact Real.exp_le_exp.mpr ((le_abs_self (σ * p.2)).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left htb (abs_nonneg σ)))
      have hb := hb₀ z (by simp [z, σ, σ₀]) p.1 hp1.1
      simp only [iteratedDeriv_zero] at hb
      have hy7 : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ 7 := (one_add_sq_le_vertical σ y).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega))
      rw [norm_mul, mul_assoc]
      exact mul_le_mul hexp
        (hb.trans ((div_le_div_of_nonneg_left hC₀ (by positivity) hy7).trans_eq
          (div_eq_mul_inv _ _))) (norm_nonneg _) (Real.exp_pos _).le
    · refine Eventually.of_forall fun y ↦ ?_
      have hc : Continuous (fun p : ℝ × ℝ ↦
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * p.2) *
            F ((σ : ℂ) + (y : ℂ) * Complex.I) p.1) := by
        dsimp [F]; unfold neutralBromwichKernel; rw [intervalDirichletLeft_def]
        simp only [Complex.sinh]; fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcd_x : ∀ t : ℝ, ContDiffOn ℝ 2 (fun y ↦ E₁ y t) (Ioo (-a) 0) := fun t ↦
    (contDiffOn_bromwichHalfPlaneReal_param isOpen_Ioo hparam).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨mem_univ t, hy⟩)
  rw [isNeutralDirichletLeftSol_iff]
  refine ⟨hcont_all.mono (Set.prod_mono_right (subset_univ _)),
    fun x hx t _ ↦ (contDiff_bromwichHalfPlaneReal
      ((hasHalfPlaneDecay_neutralBromwichKernel c r d ha hμ hτ ⟨hx.1.le, hx.2.le⟩).1.mono_order
        (by omega : 1 ≤ 5)) hσ).differentiable (by norm_num) t,
    fun t _ ↦ (hcd_x t).differentiableOn (by norm_num),
    fun x hx t _ ↦ (((hcd_x t x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).derivWithin
      (m := 1) (by norm_num)).differentiableAt (by simp),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have hcont_t : ContinuousWithinAt (fun y ↦ E₁ y t) (Icc (-a) 0) 0 :=
      (hcont_all.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ ⟨hy, mem_univ t⟩)) 0 (right_mem_Icc.mpr (by linarith))
    have hioo_mem : ∀ᶠ x in 𝓝[<] (0 : ℝ), x ∈ Ioo (-a) 0 :=
      Filter.mem_of_superset
        (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr ha))) self_mem_nhdsWithin)
        fun _ hx ↦ ⟨hx.1, hx.2⟩
    have hdiff_ev : ∀ᶠ x in 𝓝[<] (0 : ℝ), DifferentiableAt ℝ (fun y ↦ E₁ y t) x :=
      hioo_mem.mono fun x hx ↦
        ((hcd_x t).differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
    have hderiv_ev : deriv (fun y ↦ E₁ y t) =ᶠ[𝓝[<] (0 : ℝ)]
        fun x ↦ bromwichHalfPlaneReal σ (fun z ↦ deriv (F z) x) t :=
      hioo_mem.mono fun x hx ↦ by
        simpa only [iteratedDeriv_one] using iteratedDeriv_bromwichHalfPlaneReal_param
          isOpen_Ioo hparam (k := 1) (by norm_num) (t := t) hx
    refine (hasDerivWithinAt_Icc_right_of_tendsto_deriv (neg_lt_zero.mpr ha) hcont_t hdiff_ev
      (Tendsto.congr' hderiv_ev.symm ((Complex.continuous_re.continuousAt
        (x := bromwichHalfPlane σ (fun z ↦ deriv (F z) 0) t)).tendsto.comp ?_))
      ).differentiableWithinAt
    simp only [bromwichHalfPlane_def, verticalLineIntegral_def]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ (Real.exp (σ * t) * C₁) * (1 + y ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul _) ?_).const_mul (1 / (2 * (Real.pi : ℂ)))
    · refine hioo_mem.mono fun x _ ↦ (((by fun_prop : Continuous fun y : ℝ ↦
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * t)).mul
        ((differentiableOn_neutralBromwichKernel c r d ha hμ hτ x).2.continuousOn.comp_continuous
          (by fun_prop) (fun y ↦ by simp [σ, σ₀]))).aestronglyMeasurable)
    · refine hioo_mem.mono fun x hx ↦ Eventually.of_forall fun y ↦ ?_
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hexp : ‖Complex.exp (z * t)‖ = Real.exp (σ * t) := by rw [Complex.norm_exp]; simp [z]
      have hb := hb₁ z (by simp [z, σ, σ₀]) x ⟨hx.1.le, hx.2.le⟩
      simp only [iteratedDeriv_one] at hb
      have hy6 : 1 + y ^ 2 ≤ (1 + ‖z‖) ^ 6 := (one_add_sq_le_vertical σ y).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega))
      rw [norm_mul, hexp, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hb.trans ((div_le_div_of_nonneg_left hC₁ (by positivity) hy6).trans_eq
          (div_eq_mul_inv _ _))) (Real.exp_pos _).le
    · refine Eventually.of_forall fun y ↦ ?_
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hc : Continuous (deriv (F z)) := by
        rw [show deriv (F z) = fun x : ℝ ↦ bromwichOrder7Hat 0 z *
          neutralDispersion μ c r d τ z * Complex.cosh (neutralDispersion μ c r d τ z * (x + a)) /
          Complex.sinh (neutralDispersion μ c r d τ z * a) from
          funext fun _ ↦ deriv_intervalDirichletLeft a _ _ _]
        simp only [Complex.cosh]; fun_prop
      exact (continuous_const.mul hc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · intro x hx t _
    obtain ⟨hG5, hα2G3⟩ :=
      hasHalfPlaneDecay_neutralBromwichKernel c r d ha hμ hτ ⟨hx.1.le, hx.2.le⟩
    set G : ℂ → ℂ := fun z ↦ F z x; set α : ℂ → ℂ := neutralDispersion μ c r d τ
    have hG0 : HasHalfPlaneDecay σ₀ 0 G := hG5.mono_order (Nat.zero_le 5)
    have hzG0 : HasHalfPlaneDecay σ₀ 0 (fun z ↦ z * G z) :=
      (hG5.mono_order (by omega : 1 ≤ 5)).mul_id
    have hα2G0 : HasHalfPlaneDecay σ₀ 0 (fun z ↦ α z ^ 2 * G z) := hα2G3.mono_order (Nat.zero_le 3)
    have hd_α2G0 := hα2G0.cexp_neg_mul hτ.le
    have hd_G0 := hG0.cexp_neg_mul hτ.le
    have ht_eq : timeDeriv E₁ x t = bromwichHalfPlaneReal σ (fun z ↦ z * G z) t := by
      rw [timeDeriv_apply]
      simpa only [iteratedDeriv_one, pow_one] using
        iteratedDeriv_bromwichHalfPlaneReal (hG5.mono_order (by omega : 1 ≤ 5)) hσ le_rfl t
    have hxx_eq : ∀ s : ℝ, spatialDeriv2 E₁ x s =
        bromwichHalfPlaneReal σ (fun z ↦ α z ^ 2 * G z) s := fun s ↦ by
      rw [spatialDeriv2_apply]
      have hit := iteratedDeriv_bromwichHalfPlaneReal_param isOpen_Ioo hparam
        (k := 2) (by norm_num) (t := s) hx
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hit
      have hdd : (fun z ↦ iteratedDeriv 2 (F z) x) = fun z ↦ α z ^ 2 * G z := funext fun z ↦ by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        exact deriv_deriv_intervalDirichletLeft a (α z) (bromwichOrder7Hat 0 z) x
      exact hit.trans (by rw [hdd])
    rw [neutralDelayOp_apply, ht_eq, hxx_eq t, hxx_eq (t - τ),
      show bromwichHalfPlaneReal σ (fun z ↦ α z ^ 2 * G z) (t - τ) = bromwichHalfPlaneReal σ
        (fun z ↦ Complex.exp (-z * (τ : ℂ)) * (α z ^ 2 * G z)) t from
        (bromwichHalfPlaneReal_sub_delay hα2G0 hσ hτ.le t).symm,
      show E₁ x (t - τ) = bromwichHalfPlaneReal σ (fun z ↦ Complex.exp (-z * (τ : ℂ)) * G z) t from
        (bromwichHalfPlaneReal_sub_delay hG0 hσ hτ.le t).symm,
      ← bromwichHalfPlaneReal_ofReal_mul, ← bromwichHalfPlaneReal_ofReal_mul,
      ← bromwichHalfPlaneReal_ofReal_mul, ← bromwichHalfPlaneReal_ofReal_mul,
      ← bromwichHalfPlaneReal_sub t hzG0 (hα2G0.const_mul _),
      ← bromwichHalfPlaneReal_sub t (hzG0.sub (hα2G0.const_mul _)) (hd_α2G0.const_mul _) hσ,
      ← bromwichHalfPlaneReal_sub t
        ((hzG0.sub (hα2G0.const_mul _)).sub (hd_α2G0.const_mul _)) (hG0.const_mul _) hσ,
      ← bromwichHalfPlaneReal_sub t
        (((hzG0.sub (hα2G0.const_mul _)).sub (hd_α2G0.const_mul _)).sub (hG0.const_mul _))
        (hd_G0.const_mul _) hσ]
    · rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_congr t (G := fun _ ↦ 0) (fun y ↦ ?_),
        bromwichHalfPlane_zero, Complex.zero_re]
      set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hsq := neutralDispersion_sq hμ.ne' c r d τ
        (neutralDispersion_halfPlane_estimates (r := r) (d := d) (z := z) hμ hτ
          (by simp [z, σ, σ₀])).1
      change z * G z - ↑(μ ^ 2) * (α z ^ 2 * G z) -
          ↑(μ ^ 2 * c ^ 2) * (Complex.exp (-z * ↑τ) * (α z ^ 2 * G z)) -
          ↑r * G z - ↑d * (Complex.exp (-z * ↑τ) * G z) = 0
      rw [show Complex.exp (-z * (τ : ℂ)) = Complex.exp (-(τ : ℂ) * z) from
        congrArg Complex.exp (by ring)]
      push_cast; linear_combination -G z * hsq
    · exact hσ
  · exact fun x hx t ht ↦ bromwichHalfPlaneReal_eq_zero_of_nonpos
      ((hasHalfPlaneDecay_neutralBromwichKernel c r d ha hμ hτ hx).1.mono_order (Nat.zero_le 5))
      hσ ht.2
  · intro t _
    have h0 : ∀ z : ℂ, F z (-a) = 0 := fun z ↦ intervalDirichletLeft_eval_outer a _ _
    simp only [E₁, h0, bromwichHalfPlaneReal_zero]
  · intro t _
    change bromwichHalfPlaneReal σ (fun z ↦ F z 0) t =
      bromwichHalfPlaneReal σ (bromwichOrder7Hat 0) t
    simp only [bromwichHalfPlaneReal_def]
    congr 1; refine bromwichHalfPlane_congr t fun y ↦ ?_
    set z : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    exact intervalDirichletLeft_eval_interface (bromwichOrder7Hat 0 z)
      (csinh_ccosh_neutralDispersion_ne_zero ha hμ
        (neutralDispersion_halfPlane_estimates hμ hτ (by simp [z, σ, σ₀])).2.1).1

/-- Classical non-vacuity for equal-subdomain neutral DNWR (`0 < a`, `a = b`, `0 < μ, τ, T`). -/
theorem exists_nontrivial_neutral_dnwr_seq {a b μ c r d τ T : ℝ} (θ : ℝ)
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ),
      IsNeutralDNWRSeq a b μ c r d τ T θ h e₁ e₂ ∧ T / 2 ∈ Ioo 0 T ∧ 0 < h 0 (T / 2) := by
  subst b; set σ : ℝ := neutralSigma0 c r d τ + 1
  have hσ_gt : -(0 + 1 / 2 : ℝ) < σ := by dsimp [σ]; linarith [two_le_neutralSigma0 c r d τ]
  set h₀ : ℝ → ℝ := bromwichOrder7Waveform 0 σ; set ρ : ℝ := 1 - 2 * θ
  set E₁ : ℝ → ℝ → ℝ := fun x t ↦
    bromwichHalfPlaneReal σ (fun z ↦ neutralBromwichKernel a μ c r d τ z x) t
  have hE₁ := isNeutralDirichletLeftSol_bromwich c r d T ha hμ hτ
  let h : ℕ → ℝ → ℝ := fun k t ↦ ρ ^ k * h₀ t
  let e₁ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m x t ↦ ρ ^ m * E₁ x t
  let e₂ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m x t ↦ -reflectOrigin (e₁ (m + 1)) x t
  refine ⟨h, e₁, e₂, (isNeutralDNWRSeq_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr fun k ↦ ?_,
    ⟨half_pos hT, half_lt_self hT⟩,
    by simpa [h, h₀] using bromwichOrder7Waveform_pos hσ_gt (half_pos hT)⟩
  have he₁_k := isNeutralDirichletLeftSol_const_mul (ρ ^ k) hE₁
  obtain ⟨hodd, htrace⟩ := isNeutralNeumannRightSol_neg_reflectOrigin_of_dirichletLeft he₁_k
  exact ⟨he₁_k, hodd, fun t ht ↦ by
    rw [dnwrUpdate_of_neg θ (h k) (fun s ↦ e₂ (k + 1) 0 s) (htrace t ht)]; dsimp [h, ρ]; ring⟩

/-- Classical non-vacuity for equal-subdomain neutral NNWR (`0 < a`, `a = b`, `0 < μ, τ, T`). -/
theorem exists_nontrivial_neutral_nnwr_seq {a b μ c r d τ T : ℝ} (θ : ℝ)
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 < τ) (hT : 0 < T) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsNeutralNNWRSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂ ∧ T / 2 ∈ Ioo 0 T ∧ 0 < h 0 (T / 2) := by
  subst b; set σ : ℝ := neutralSigma0 c r d τ + 1
  have hσ_gt : -(0 + 1 / 2 : ℝ) < σ := by dsimp [σ]; linarith [two_le_neutralSigma0 c r d τ]
  set h₀ : ℝ → ℝ := bromwichOrder7Waveform 0 σ; set ρ : ℝ := 1 - 4 * θ
  set E₁ : ℝ → ℝ → ℝ := fun x t ↦
    bromwichHalfPlaneReal σ (fun z ↦ neutralBromwichKernel a μ c r d τ z x) t
  have hE₁ := isNeutralDirichletLeftSol_bromwich c r d T ha hμ hτ
  let h : ℕ → ℝ → ℝ := fun k t ↦ ρ ^ k * h₀ t
  let e₁ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m x t ↦ ρ ^ m * E₁ x t
  let e₂ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m ↦ reflectOrigin (e₁ (m + 1))
  let φ₁ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m x t ↦ 2 * e₁ (m + 1) x t
  let φ₂ : ℕ → ℝ → ℝ → ℝ := fun k ↦ Nat.casesOn k 0 fun m ↦ reflectOrigin (φ₁ (m + 1))
  refine ⟨h, e₁, e₂, φ₁, φ₂, (isNeutralNNWRSeq_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr fun k ↦ ?_,
    ⟨half_pos hT, half_lt_self hT⟩,
    by simpa [h, h₀] using bromwichOrder7Waveform_pos hσ_gt (half_pos hT)⟩
  have he₁_k : IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) :=
    isNeutralDirichletLeftSol_const_mul (ρ ^ k) hE₁
  have hφ₁_k := isNeutralNeumannLeftSol_two_mul_of_dirichletLeft ha hτ he₁_k
    (e₂ := e₂ (k + 1)) (fun _ _ _ _ ↦ rfl)
  refine ⟨he₁_k, isNeutralDirichletRightSol_reflectOrigin he₁_k, hφ₁_k,
    isNeutralNeumannRightSol_reflectOrigin hφ₁_k, fun t ht ↦ ?_⟩
  have h₁ : φ₁ (k + 1) 0 t = 2 * h k t := by
    change 2 * e₁ (k + 1) 0 t = _
    rw [((isNeutralDirichletLeftSol_iff _ _ _ _ _ _ _ _ _).mp he₁_k).2.2.2.2.2.2.2.2 t ht]
  have h₂ : φ₂ (k + 1) 0 t = 2 * h k t := by
    change reflectOrigin (φ₁ (k + 1)) 0 t = _; simp [reflectOrigin_apply, h₁]
  rw [nnwrUpdate_of_two_add_two θ (h k) _ _ h₁ h₂]; dsimp [h, ρ]; ring

/-- Benchmark instantiation for neutral DNWR (`a = b = 3, μ = 1, c = 1/10, r = 1/20, d = 1/400,
τ = 1, T = 5`): `0 < h 0 (5/2)`, linear convergence on `(0, 1) \ {1/2}`, and 2-step at `1/2`. -/
theorem neutral_benchmark_dnwr_exists (θ : ℝ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ),
      IsNeutralDNWRSeq 3 3 1 (1 / 10) (1 / 20) (1 / 400) 1 5 θ h e₁ e₂ ∧ 0 < h 0 (5 / 2) ∧
        (0 < θ → θ < 1 → θ ≠ 1 / 2 → Tendsto (fun k ↦ h k (5 / 2)) atTop (𝓝 0)) ∧
        (θ = 1 / 2 → ∀ k ≥ 2, ∀ x ∈ Icc (-3 : ℝ) 0, ∀ t ∈ Ico (-1 : ℝ) 5, e₁ k x t = 0) := by
  obtain ⟨h, e₁, e₂, hseq, hmid, hpos⟩ := exists_nontrivial_neutral_dnwr_seq θ
    (a := 3) (b := 3) (μ := 1) (c := 1 / 10) (r := 1 / 20) (d := 1 / 400) (τ := 1) (T := 5)
    (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h, e₁, e₂, hseq, hpos, fun hθ₀ hθ₁ hθ_half ↦ (neutral_dnwr_linear_convergence (by norm_num)
    rfl (by norm_num) hθ₀ hθ₁ hθ_half hseq).2.2.2.1 (5 / 2) hmid,
    fun hθ ↦ (neutral_dnwr_two_iter_convergence (by norm_num) rfl (by norm_num) hθ hseq).2.1⟩

/-- Benchmark instantiation for neutral NNWR (`a = b = 3, μ = 1, c = 1/10, r = 1/20, d = 1/400,
τ = 1, T = 5`): `0 < h 0 (5/2)`, linear convergence on `(0, 1/2) \ {1/4}`, and 2-step at `1/4`. -/
theorem neutral_benchmark_nnwr_exists (θ : ℝ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsNeutralNNWRSeq 3 3 1 (1 / 10) (1 / 20) (1 / 400) 1 5 θ h e₁ e₂ φ₁ φ₂ ∧ 0 < h 0 (5 / 2) ∧
        (0 < θ → θ < 1 / 2 → θ ≠ 1 / 4 → Tendsto (fun k ↦ h k (5 / 2)) atTop (𝓝 0)) ∧
        (θ = 1 / 4 → ∀ k ≥ 2, ∀ x ∈ Icc (-3 : ℝ) 0, ∀ t ∈ Ico (-1 : ℝ) 5, e₁ k x t = 0) := by
  obtain ⟨h, e₁, e₂, φ₁, φ₂, hseq, hmid, hpos⟩ := exists_nontrivial_neutral_nnwr_seq θ
    (a := 3) (b := 3) (μ := 1) (c := 1 / 10) (r := 1 / 20) (d := 1 / 400) (τ := 1) (T := 5)
    (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h, e₁, e₂, φ₁, φ₂, hseq, hpos, fun hθ₀ hθ₁ hθ_q ↦ (neutral_nnwr_linear_convergence
    (by norm_num) rfl (by norm_num) hθ₀ hθ₁ hθ_q hseq).2.2.2.1 (5 / 2) hmid,
    fun hθ ↦ (neutral_nnwr_two_iter_convergence (by norm_num) rfl (by norm_num) hθ hseq).2.1⟩

private lemma bench_left_sol : ∃ (h₀ : ℝ → ℝ) (E₁ : ℝ → ℝ → ℝ),
    IsNeutralDirichletLeftSol 3 1 (1 / 10) (1 / 20) (1 / 400) 1 5 h₀ E₁ ∧
      (5 : ℝ) / 2 ∈ Ioo 0 5 ∧ 0 < h₀ (5 / 2) := by
  obtain ⟨h, e₁, _, hseq, hmid, hpos⟩ := exists_nontrivial_neutral_dnwr_seq 0
    (a := 3) (b := 3) (μ := 1) (c := 1 / 10) (r := 1 / 20) (d := 1 / 400) (τ := 1) (T := 5)
    (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num)
  rw [isNeutralDNWRSeq_iff] at hseq; exact ⟨h 0, e₁ 1, (hseq 0).1, hmid, hpos⟩

/-- Benchmark counterexample showing `IsNeutralNNWRLiteralEq24Seq` (`∂_x φ_i^k = ∂_x e_1^k -
∂_x e_1^k`) fails to converge to `0` for every relaxation parameter `θ : ℝ`. -/
theorem neutral_nnwr_literal_eq24_not_convergent (θ : ℝ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsNeutralNNWRLiteralEq24Seq 3 3 1 (1 / 10) (1 / 20) (1 / 400) 1 5 θ h e₁ e₂ φ₁ φ₂ ∧
        0 < h 0 (5 / 2) ∧ (∀ k : ℕ, h k (5 / 2) = h 0 (5 / 2)) ∧
        ¬ Tendsto (fun k ↦ h k (5 / 2)) atTop (𝓝 0) := by
  obtain ⟨h₀, E₁, hE₁, hmid, hpos⟩ := bench_left_sol
  have hzL := isNeutralNeumannLeftSol_zero 3 1 (1 / 10) (1 / 20) (1 / 400) 1 5
  have hzR := isNeutralNeumannRightSol_zero 3 1 (1 / 10) (1 / 20) (1 / 400) 1 5
  have hseq : IsNeutralNNWRLiteralEq24Seq 3 3 1 (1 / 10) (1 / 20) (1 / 400) 1 5 θ
      (fun _ ↦ h₀) (fun _ ↦ E₁) (fun _ ↦ reflectOrigin E₁) (fun _ ↦ 0) (fun _ ↦ 0) :=
    (isNeutralNNWRLiteralEq24Seq_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr fun _ ↦
      ⟨hE₁, isNeutralDirichletRightSol_reflectOrigin hE₁,
        isNeutralNeumannLeftSol_congr_flux hzL fun _ _ ↦ (sub_self _).symm,
        isNeutralNeumannRightSol_congr_flux hzR fun _ _ ↦ (sub_self _).symm,
        fun _ _ ↦ by simp [nnwrUpdate_apply]⟩
  refine ⟨_, _, _, _, _, hseq, hpos, fun k ↦
    neutral_nnwr_literal_eq24_stationary (by norm_num) rfl (by norm_num) hseq k (5 / 2) hmid,
    fun htend ↦ by linarith [tendsto_nhds_unique tendsto_const_nhds htend]⟩

/-- Benchmark counterexample showing `IsNeutralNNWRUnorientedSeq` (`∂_x φ_i^k = ∂_x e_1^k -
∂_x e_2^k` on both subdomains) fails to converge to `0` for every relaxation parameter `θ : ℝ`. -/
theorem neutral_nnwr_unoriented_not_convergent (θ : ℝ) :
    ∃ (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ),
      IsNeutralNNWRUnorientedSeq 3 3 1 (1 / 10) (1 / 20) (1 / 400) 1 5 θ h e₁ e₂ φ₁ φ₂ ∧
        0 < h 0 (5 / 2) ∧ (∀ k : ℕ, h k (5 / 2) = h 0 (5 / 2)) ∧
        ¬ Tendsto (fun k ↦ h k (5 / 2)) atTop (𝓝 0) := by
  obtain ⟨h₀, E₁, hE₁, hmid, hpos⟩ := bench_left_sol
  have hφ₁ := isNeutralNeumannLeftSol_two_mul_of_dirichletLeft (a := 3) (τ := 1)
    (by norm_num) (by norm_num) hE₁ (e₂ := reflectOrigin E₁) (fun _ _ _ _ ↦ rfl)
  have hseq : IsNeutralNNWRUnorientedSeq 3 3 1 (1 / 10) (1 / 20) (1 / 400) 1 5 θ
      (fun _ ↦ h₀) (fun _ ↦ E₁) (fun _ ↦ reflectOrigin E₁)
      (fun _ x t ↦ 2 * E₁ x t) (fun _ x t ↦ -reflectOrigin (fun x' t' ↦ 2 * E₁ x' t') x t) :=
    (isNeutralNNWRUnorientedSeq_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr fun _ ↦
      ⟨hE₁, isNeutralDirichletRightSol_reflectOrigin hE₁, hφ₁,
        isNeutralNeumannRightSol_neg_reflectOrigin hφ₁, fun t _ ↦
          (nnwrUpdate_of_neg_cancel θ h₀ (fun s ↦ 2 * E₁ 0 s)
            (fun s ↦ -reflectOrigin (fun x' t' ↦ 2 * E₁ x' t') 0 s)
            (by simp [reflectOrigin_apply])).symm⟩
  refine ⟨_, _, _, _, _, hseq, hpos, fun k ↦
    neutral_nnwr_unoriented_stationary (by norm_num) rfl (by norm_num) hseq k (5 / 2) hmid,
    fun htend ↦ by linarith [tendsto_nhds_unique tendsto_const_nhds htend]⟩

end Papers.arxiv_2408_11171
