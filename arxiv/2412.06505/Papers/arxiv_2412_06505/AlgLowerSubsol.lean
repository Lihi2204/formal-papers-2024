module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2412_06505.AlgLowerDispersal

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Algebraic-Acceleration Lower-Bound Subsolutions and Flattening Barrier

This module formalizes the large-time PDE subsolution inequality for `subsolV` under both
sub-exponential kernels (Section 3.2.3, Proposition `\ref{aplbps}`) and general integrable-tail
kernels (for Theorem `\ref{net}`), together with the linear flattening barrier `\eqref{aplbfll}`
and its regularity, upper semicontinuity, convexity, differential inequality, and tail limit
(Section 3.2.4, Proposition `\ref{aplbf}`) in Bouin, Coville, and Zhang (`arXiv:2412.06505v1`).

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505».AlgLower`:

- `subsolV_pde_le`, `subsolV_pde_le_of_le_epsLower`, `subsolV_pde_le_of_K_pos`:
  Proposition `\ref{aplbps}` (guarding `K = 0` via both `K * ε ≤ 1 / 2` and `0 < K` versions).
- `subsolV_pde_le_general_kernel`, `subsolV_pde_le_general_kernel_of_le_epsLower`:
  large-time subsolution PDE inequality for arbitrary `IsDecayKernelHyp J Z J₀ J₁ R₀` with no
  upper tail rate on `Z` (used for Theorem `\ref{net}`).
- `flatBarrier`, `flatBarrier_nonneg`, `flatBarrier_le_half`, `antitone_flatBarrier_x`,
  `monotoneOn_flatBarrier_t`, `measurable_flatBarrier_x`, `continuousOn_flatBarrier`,
  `upperSemicontinuousOn_flatBarrier`, `upperSemicontinuousOn_flatBarrier_Icc`,
  `contDiffOn_flatBarrier_x`, `hasDerivAt_flatBarrier_t`, `hasDerivAt_flatBarrier_x`,
  `hasDerivAt_deriv_flatBarrier_x`, `convexOn_flatBarrier_x`, `flatBarrier_pde_le`,
  `tendsto_exp_rpow_mul_flatBarrier_shift`: linear flattening barrier `\eqref{aplbfll}` and its
  full analytic API for arbitrary `IsDecayKernelHyp J Z J₀ J₁ R₀` with `exp(-z^β) ≤ Z z`.

## Source correspondence

- Section 3.2.3 (Proposition `\ref{aplbps}`, `\eqref{alprop}`):
  `subsolV_pde_le`, `subsolV_pde_le_of_le_epsLower`, `subsolV_pde_le_of_K_pos`.
- Theorem `\ref{net}` subsolution verification:
  `subsolV_pde_le_general_kernel`, `subsolV_pde_le_general_kernel_of_le_epsLower`.
- Section 3.2.4 (Proposition `\ref{aplbf}` barrier `\eqref{aplbfll}`):
  `flatBarrier`, `upperSemicontinuousOn_flatBarrier`, `convexOn_flatBarrier_x`,
  `flatBarrier_pde_le`, `tendsto_exp_rpow_mul_flatBarrier_shift`.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set Topology
open Papers.arxiv_2412_06505

namespace Papers.arxiv_2412_06505.AlgLower

/-! ### Auxiliary asymptotic and reaction estimates -/

private lemma exists_subexp_le_inv {β : ℝ} (hβ : 0 < β) :
    ∃ B₀ > 1, ∀ z ≥ B₀, z ^ (1 - β) * Real.exp (-z ^ β) ≤ z⁻¹ := by
  have htend : Tendsto (fun z : ℝ ↦ z ^ (2 - β) * Real.exp (-z ^ β)) atTop (nhds 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 - β) / β) 1 zero_lt_one).comp
      (tendsto_rpow_atTop hβ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [Function.comp_apply, ← Real.rpow_mul hz.le, mul_div_cancel₀ (2 - β) hβ.ne', neg_one_mul]
  rcases eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one)) with ⟨R, hR⟩
  refine ⟨max R 2, by linarith [le_max_right R (2 : ℝ)], fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := by linarith [le_max_right R (2 : ℝ)]
  have h1 : z ^ (2 - β) * Real.exp (-z ^ β) ≤ 1 := (hR z ((le_max_left R 2).trans hz)).le
  have hmul : z * (z ^ (1 - β) * Real.exp (-z ^ β)) = z ^ (2 - β) * Real.exp (-z ^ β) := by
    have hz1 : z * z ^ (1 - β) = z ^ (2 - β) := by
      calc z * z ^ (1 - β) = z ^ (1 : ℝ) * z ^ (1 - β) := by rw [Real.rpow_one]
        _ = z ^ ((1 : ℝ) + (1 - β)) := (Real.rpow_add hz_pos 1 (1 - β)).symm
        _ = z ^ (2 - β) := by congr 1; ring
    rw [← mul_assoc, hz1]
  have hle : z * (z ^ (1 - β) * Real.exp (-z ^ β)) ≤ 1 := hmul ▸ h1
  exact (le_inv_mul_iff₀ hz_pos).mpr (by linarith) |>.trans_eq (mul_one _)

private lemma tendsto_one_add_rpow_mul_deriv_rpow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) :
    Tendsto (fun x : ℝ ↦ (1 + x ^ β) ^ α * (β * x ^ (β - 1))) atTop (nhds 0) := by
  have hexp_neg : α * β + β - 1 < 0 := by
    have := (lt_div_iff₀ (show 0 < α + 1 by linarith)).mp hβα; linarith
  have hdom : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ α * β * x ^ (α * β + β - 1)) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < -(α * β + β - 1) by linarith)).const_mul
      ((2 : ℝ) ^ α * β)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h1x_le : 1 + x ^ β ≤ 2 * x ^ β := by
      have : 1 ≤ x ^ β := Real.one_le_rpow hx hβ.le; linarith
    have hpow : (1 + x ^ β) ^ α ≤ (2 : ℝ) ^ α * x ^ (α * β) := calc
      (1 + x ^ β) ^ α ≤ (2 * x ^ β) ^ α := Real.rpow_le_rpow (by positivity) h1x_le hα.le
      _ = (2 : ℝ) ^ α * (x ^ β) ^ α := Real.mul_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ α * x ^ (α * β) := by rw [← Real.rpow_mul hx_pos.le, mul_comm β α]
    calc
      (1 + x ^ β) ^ α * (β * x ^ (β - 1))
          ≤ ((2 : ℝ) ^ α * x ^ (α * β)) * (β * x ^ (β - 1)) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2 : ℝ) ^ α * β * (x ^ (α * β) * x ^ (β - 1)) := by ring
      _ = (2 : ℝ) ^ α * β * x ^ (α * β + β - 1) := by
            rw [← Real.rpow_add hx_pos]; congr 2; ring

private lemma reaction_lower_subsolV_lt {f : ℝ → ℝ} {α r K ξ₀ β ρ ε t x : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀) (hε0 : 0 < ε) (hεξ : ε ≤ ξ₀)
    (hx : x < xLevel α β ρ ε t) :
    r * (1 - K * ε) * ε / (1 - Real.log ε) ^ α ≤ f (subsolV α β ρ ε t x) := by
  rw [subsolV_of_lt hx]
  have hlb := hf.lower_bound_one_sub_log ⟨hε0, hεξ⟩
  convert hlb using 1; ring

private lemma reaction_lower_subsolV_ge {f : ℝ → ℝ} {α r K ξ₀ β ρ ε t x : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε0 : 0 < ε) (hKε : K * ε ≤ 1 / 2) (hεξ : ε ≤ ξ₀) (ht : 0 ≤ t)
    (hx : xLevel α β ρ ε t ≤ x) :
    r * (1 - K * ε) * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) ≤
      f (subsolV α β ρ ε t x) := by
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε0, hεξ.trans_lt hf.ξ₀_lt_one⟩
  have hv_mem := subsolV_mem_Ioc_of_lt_one hf.α_pos hβ hρ hε_ioo ht (x := x)
  have hw_pos := w_pos α β ρ t x
  have hw_le_v := w_le_subsolV_of_lt_one hf.α_pos hβ hρ hε_ioo ht hx
  have hv_le_ξ : subsolV α β ρ ε t x ≤ ξ₀ := hv_mem.2.trans hεξ
  have hv_le_1 : subsolV α β ρ ε t x ≤ 1 := hv_le_ξ.trans hf.ξ₀_lt_one.le
  have hw_le_1 : w α β ρ t x ≤ 1 := hw_le_v.trans hv_le_1
  have hlb := hf.lower_bound_one_sub_log ⟨hv_mem.1, hv_le_ξ⟩
  have hK_le : 1 - K * ε ≤ 1 - K * subsolV α β ρ ε t x := by
    have := mul_le_mul_of_nonneg_left hv_mem.2 hf.K_nonneg; linarith
  have hmono : w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α ≤
      subsolV α β ρ ε t x / (1 - Real.log (subsolV α β ρ ε t x)) ^ α :=
    (strictMonoOn_div_one_sub_log_rpow hf.α_pos).monotoneOn
      ⟨hw_pos, hw_le_1⟩ ⟨hv_mem.1, hv_le_1⟩ hw_le_v
  have hLw_pos : 0 < (1 - Real.log (w α β ρ t x)) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hw_pos hw_le_1) α
  have hLv_pos : 0 < (1 - Real.log (subsolV α β ρ ε t x)) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hv_mem.1 hv_le_1) α
  have hstep1 : r * (1 - K * ε) * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) ≤
      r * (1 - K * ε) * (subsolV α β ρ ε t x / (1 - Real.log (subsolV α β ρ ε t x)) ^ α) :=
    mul_le_mul_of_nonneg_left hmono (mul_nonneg hf.r_pos.le (by linarith))
  have hstep2 :
      r * (1 - K * ε) * (subsolV α β ρ ε t x / (1 - Real.log (subsolV α β ρ ε t x)) ^ α) ≤
        r * subsolV α β ρ ε t x * (1 - K * subsolV α β ρ ε t x) /
          (1 - Real.log (subsolV α β ρ ε t x)) ^ α := by
    have h1 := mul_le_mul_of_nonneg_left hK_le
      (mul_nonneg hf.r_pos.le (div_nonneg hv_mem.1.le hLv_pos.le))
    have hrew1 : r * (subsolV α β ρ ε t x / (1 - Real.log (subsolV α β ρ ε t x)) ^ α) *
        (1 - K * ε) =
        r * (1 - K * ε) * (subsolV α β ρ ε t x / (1 - Real.log (subsolV α β ρ ε t x)) ^ α) := by
      ring
    have hrew2 : r * (subsolV α β ρ ε t x / (1 - Real.log (subsolV α β ρ ε t x)) ^ α) *
        (1 - K * subsolV α β ρ ε t x) =
        r * subsolV α β ρ ε t x * (1 - K * subsolV α β ρ ε t x) /
          (1 - Real.log (subsolV α β ρ ε t x)) ^ α := by
      ring
    linarith
  exact hstep1.trans (hstep2.trans hlb)

/-! ### Proposition `\ref{aplbps}`: subsolution PDE inequality for sub-exponential kernels -/

/-- Proposition `\ref{aplbps}` (`0 ≤ K` version guarding `K = 0` via `K * ε ≤ 1 / 2`): for
sub-exponential decay `Z(z) = exp(-z^β)` with `0 < β < 1 / (α + 1)`, `0 < ε ≤ eps0 ξ₀`,
`K * ε ≤ 1 / 2`, and `0 < ρ ≤ r / 12`, there exists `tTilde > 0` such that `subsolV α β ρ ε` is a
classical subsolution for all `t ≥ tTilde` and `x ∈ ℝ`. -/
theorem subsolV_pde_le {f J : ℝ → ℝ} {α r K ξ₀ β J₀ J₁ R₀ ε ρ : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hβ : 0 < β) (hβα : β < 1 / (α + 1))
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hε0 : 0 < ε) (hKε : K * ε ≤ 1 / 2) (hε_le : ε ≤ eps0 ξ₀)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ r / 12) :
    ∃ tTilde > 0, ∀ t ≥ tTilde, ∀ x : ℝ,
      deriv (fun s ↦ subsolV α β ρ ε s x) t -
        nonlocalPVOp J (subsolV α β ρ ε t) x - f (subsolV α β ρ ε t x) ≤ 0 := by
  have hα := hf.α_pos
  have hr := hf.r_pos
  have hε_lt1 : ε < 1 := hε_le.trans_lt (eps0_lt_one ξ₀)
  have hεξ : ε ≤ ξ₀ := hε_le.trans (by rw [eps0_def]; exact min_le_right _ _)
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε0, hε_lt1⟩
  have h1Kε_pos : 0 < 1 - K * ε := by linarith
  have hC2_pos := c2Const_pos (β := β) hK.J₀_pos hK.J₁_pos
  obtain ⟨C₁, hC₁, hdisp_subexp⟩ := nonlocalPVOp_subsolV_ge_subexp_of_lt_one hα hβ hβα hρ0 hK
  obtain ⟨B₀, hB₀_gt1, hB₀⟩ := exists_subexp_le_inv hβ
  -- Zone 1: x < x_ε(t)
  have hLε_pos : 0 < (1 - Real.log ε) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hε0 hε_lt1.le) α
  let B₁ : ℝ := 2 * C₁ / r * ((1 - Real.log ε) ^ α / (1 - K * ε)) + B₀
  have hB₁_ge_B₀ : B₀ ≤ B₁ := by
    have : 0 ≤ 2 * C₁ / r * ((1 - Real.log ε) ^ α / (1 - K * ε)) := by positivity
    dsimp only [B₁]; linarith
  have hB₁_gt1 : 1 < B₁ := hB₀_gt1.trans_le hB₁_ge_B₀
  have hB₁_pos : 0 < B₁ := zero_lt_one.trans hB₁_gt1
  let η₁ : ℝ := Real.sqrt (r / (2 * c2Const β J₀ J₁) * ((1 - K * ε) * ε ^ 2 / (1 - Real.log ε) ^ α))
  have hη₁_pos : 0 < η₁ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨t₁, ht₁_pos, ht₁⟩ := exists_abs_deriv_w_xLevel_lt hα hβ hβα hρ0 hη₁_pos
  -- Zone 2: x_ε(t) ≤ x ≤ x_{ε/3}(t) + 1
  have hε6_ioo : ε / 6 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hε3_ioo : ε / 3 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hsep63 := tendsto_xLevel_sub_xLevel hα hβ hβα hρ0 hε6_ioo.1 (by linarith : ε / 6 < ε / 3)
    hε3_ioo.2
  rcases eventually_atTop.mp (hsep63.eventually (eventually_gt_atTop (1 : ℝ))) with ⟨t_sep, ht_sep⟩
  have hLε6_pos : 0 < (1 - Real.log (ε / 6)) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hε6_ioo.1 hε6_ioo.2.le) α
  let B₂ : ℝ := 3 * C₁ / ρ * (1 - Real.log (ε / 6)) ^ α + B₀
  have hB₂_ge_B₀ : B₀ ≤ B₂ := by
    have : 0 ≤ 3 * C₁ / ρ * (1 - Real.log (ε / 6)) ^ α := by positivity
    dsimp only [B₂]; linarith
  have hB₂_gt1 : 1 < B₂ := hB₀_gt1.trans_le hB₂_ge_B₀
  have hB₂_pos : 0 < B₂ := zero_lt_one.trans hB₂_gt1
  let η₂ : ℝ := Real.sqrt (ρ * (ε / 6) / (1 - Real.log (ε / 6)) ^ α * (ε / c2Const β J₀ J₁))
  have hη₂_pos : 0 < η₂ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨t₂_dw, ht₂_dw_pos, ht₂_dw⟩ := exists_abs_deriv_w_xLevel_lt hα hβ hβα hρ0 hη₂_pos
  -- Zone 3: x > x_{ε/3}(t) + 1
  have hC4_nn : 0 ≤ c4Const J := c4Const_nonneg hK.nonneg_J
  have hphi_tend := tendsto_one_add_rpow_mul_deriv_rpow hα hβ hβα
  have hphi_lt : ∀ᶠ x in atTop, c4Const J * ((1 + x ^ β) ^ α * (β * x ^ (β - 1))) ≤ ρ := by
    have hmul : Tendsto (fun x : ℝ ↦ c4Const J * ((1 + x ^ β) ^ α * (β * x ^ (β - 1))))
        atTop (nhds 0) := by simpa using hphi_tend.const_mul (c4Const J)
    filter_upwards [hmul.eventually (gt_mem_nhds hρ0)] with x hx; exact hx.le
  rcases eventually_atTop.mp hphi_lt with ⟨X₃, hX₃⟩
  obtain ⟨t₃_grow, ht₃_grow_pos, ht₃_grow⟩ := exists_rpow_le_xLevel hα hβ hρ0 hε3_ioo
  have hx_tend : Tendsto (fun t : ℝ ↦ ((ρ * (α + 1) / 2) * t) ^ (1 / (β * (α + 1))))
      atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1 / (β * (α + 1)) by positivity)).comp
      (tendsto_id.const_mul_atTop (show 0 < ρ * (α + 1) / 2 by positivity))
  rcases eventually_atTop.mp (hx_tend.eventually (eventually_ge_atTop X₃)) with ⟨t₃_big, ht₃_big⟩
  let tTilde : ℝ := max (max t₁ (max t_sep t₂_dw)) (max t₃_grow t₃_big)
  have htTilde_pos : 0 < tTilde :=
    lt_of_lt_of_le ht₁_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨tTilde, htTilde_pos, fun t ht x ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le htTilde_pos ht
  have ht_t₁ : t₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht_sep' : t_sep ≤ t :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ht
  have ht_t₂ : t₂_dw ≤ t :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ht
  have ht_t₃g : t₃_grow ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht_t₃b : t₃_big ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  by_cases hx1 : x < xLevel α β ρ ε t
  · -- Zone 1
    have hdt := deriv_subsolV_t_of_lt_of_lt_one hα hβ hρ0 hε_ioo ht_pos hx1
    have hfv := reaction_lower_subsolV_lt hf hε0 hεξ hx1
    have hD := hdisp_subexp ε hε_ioo t ht_pos x B₁ hB₁_gt1
    have hB₁_tail : ε * C₁ * B₁ ^ (1 - β) * Real.exp (-B₁ ^ β) ≤
        r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α := by
      have hinv := hB₀ B₁ hB₁_ge_B₀
      have h1 : ε * C₁ * B₁ ^ (1 - β) * Real.exp (-B₁ ^ β) ≤ ε * C₁ * B₁⁻¹ := by
        rw [mul_assoc (ε * C₁)]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      have hB₁_ge : 2 * C₁ / r * ((1 - Real.log ε) ^ α / (1 - K * ε)) ≤ B₁ := by
        dsimp only [B₁]; linarith [zero_lt_one.trans hB₀_gt1]
      have hpos_lhs : 0 < 2 * C₁ / r * ((1 - Real.log ε) ^ α / (1 - K * ε)) := by positivity
      have hinv_le : B₁⁻¹ ≤ (2 * C₁ / r * ((1 - Real.log ε) ^ α / (1 - K * ε)))⁻¹ :=
        inv_anti₀ hpos_lhs hB₁_ge
      have h2 := mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ ε * C₁ by positivity)
      have hsimp : ε * C₁ * (2 * C₁ / r * ((1 - Real.log ε) ^ α / (1 - K * ε)))⁻¹ =
          r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α := by
        field_simp [hC₁.ne', hr.ne', h1Kε_pos.ne', hLε_pos.ne']
      linarith
    have hdw_sq : c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 ≤
        r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α := by
      have habs := ht₁ t ht_t₁ ε hε_ioo
      have hsq : (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 ≤ η₁ ^ 2 :=
        sq_le_sq.mpr (habs.le.trans_eq (abs_of_pos hη₁_pos).symm)
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ c2Const β J₀ J₁ / ε by positivity)
      have hsimp : c2Const β J₀ J₁ / ε *
          (r / (2 * c2Const β J₀ J₁) * ((1 - K * ε) * ε ^ 2 / (1 - Real.log ε) ^ α)) =
          r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α := by
        field_simp [hC2_pos.ne', hε0.ne', hLε_pos.ne']
      linarith
    have hsum_eq : r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α +
        r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α =
        r * (1 - K * ε) * ε / (1 - Real.log ε) ^ α := by ring
    linarith
  · have hx1_ge : xLevel α β ρ ε t ≤ x := not_lt.mp hx1
    have hdt := deriv_subsolV_t_le_of_lt_one hα hβ hρ0 hε_ioo ht_pos hx1_ge
    have hfv := reaction_lower_subsolV_ge hf hβ hρ0 hε0 hKε hεξ ht_pos.le hx1_ge
    have hw_pos := w_pos α β ρ t x
    have hw_le_ε := w_le_eps_of_lt_one hα hβ hρ0 hε_ioo ht_pos.le hx1_ge
    have hLw_pos : 0 < (1 - Real.log (w α β ρ t x)) ^ α :=
      Real.rpow_pos_of_pos (one_sub_log_pos hw_pos (hw_le_ε.trans hε_lt1.le)) α
    have hcoef_le : 3 * ρ + 3 * ρ - r * (1 - K * ε) ≤ 0 := by nlinarith
    by_cases hx2 : x ≤ xLevel α β ρ (ε / 3) t + 1
    · -- Zone 2
      have hD := hdisp_subexp ε hε_ioo t ht_pos x B₂ hB₂_gt1
      have hx_le_xε6 : x ≤ xLevel α β ρ (ε / 6) t := by linarith [ht_sep t ht_sep']
      have hw_ge_ε6 : ε / 6 ≤ w α β ρ t x := by
        have hx1_lt_xε := strictAntiOn_xLevel_level hα hβ hρ0 ht_pos.le
          ⟨hε_ioo.1, hε_ioo.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hε_ioo.2
        have hx1_lt_xε6 := strictAntiOn_xLevel_level hα hβ hρ0 ht_pos.le
          ⟨hε6_ioo.1, hε6_ioo.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hε6_ioo.2
        have hanti := (strictAntiOn_w_x_Ici_one hα hβ hρ0 ht_pos.le).antitoneOn
          (hx1_lt_xε.le.trans hx1_ge) hx1_lt_xε6.le hx_le_xε6
        rwa [w_xLevel hα hβ hρ0 hε6_ioo.1 hε6_ioo.2.le ht_pos.le] at hanti
      have hdiv_ge : (ε / 6) / (1 - Real.log (ε / 6)) ^ α ≤
          w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α :=
        (strictMonoOn_div_one_sub_log_rpow hα).monotoneOn
          ⟨hε6_ioo.1, hε6_ioo.2.le⟩ ⟨hw_pos, hw_le_ε.trans hε_lt1.le⟩ hw_ge_ε6
      have hB₂_tail : ε * C₁ * B₂ ^ (1 - β) * Real.exp (-B₂ ^ β) ≤
          2 * ρ * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) := by
        have hinv := hB₀ B₂ hB₂_ge_B₀
        have h1 : ε * C₁ * B₂ ^ (1 - β) * Real.exp (-B₂ ^ β) ≤ ε * C₁ * B₂⁻¹ := by
          rw [mul_assoc (ε * C₁)]
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
        have hB₂_ge : 3 * C₁ / ρ * (1 - Real.log (ε / 6)) ^ α ≤ B₂ := by
          dsimp only [B₂]; linarith [zero_lt_one.trans hB₀_gt1]
        have hinv_le : B₂⁻¹ ≤ (3 * C₁ / ρ * (1 - Real.log (ε / 6)) ^ α)⁻¹ :=
          inv_anti₀ (by positivity) hB₂_ge
        have h2 := mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ ε * C₁ by positivity)
        have hsimp : ε * C₁ * (3 * C₁ / ρ * (1 - Real.log (ε / 6)) ^ α)⁻¹ =
            2 * ρ * ((ε / 6) / (1 - Real.log (ε / 6)) ^ α) := by
          field_simp [hC₁.ne', hρ0.ne', hLε6_pos.ne']; ring
        have h3 := mul_le_mul_of_nonneg_left hdiv_ge (show 0 ≤ 2 * ρ by positivity)
        linarith
      have hdw_sq : c2Const β J₀ J₁ / ε * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 ≤
          ρ * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) := by
        have habs := ht₂_dw t ht_t₂ ε hε_ioo
        have hsq : (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 ≤ η₂ ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hη₂_pos]; exact habs.le)
        rw [Real.sq_sqrt (by positivity)] at hsq
        have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ c2Const β J₀ J₁ / ε by positivity)
        have hsimp : c2Const β J₀ J₁ / ε *
            (ρ * (ε / 6) / (1 - Real.log (ε / 6)) ^ α * (ε / c2Const β J₀ J₁)) =
            ρ * ((ε / 6) / (1 - Real.log (ε / 6)) ^ α) := by
          field_simp [hC2_pos.ne', hε0.ne', hLε6_pos.ne']
        have h3 := mul_le_mul_of_nonneg_left hdiv_ge hρ0.le
        linarith
      have hcomb :
          3 * ρ * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α +
            3 * ρ * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) -
            r * (1 - K * ε) * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) =
          (3 * ρ + 3 * ρ - r * (1 - K * ε)) *
            (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) := by ring
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg hcoef_le (div_nonneg hw_pos.le hLw_pos.le)
      linarith
    · -- Zone 3
      have hx3 : xLevel α β ρ (ε / 3) t + 1 < x := not_le.mp hx2
      have hD3 := dispersal_subsolV_zone3_of_lt_one hα hβ hβα hρ0 hK hε_ioo ht_pos.le hx3
      have hdv := deriv_subsolV_x_ge_of_lt_one hα hβ hρ0 hε_ioo ht_pos.le hx1_ge
      have hx_ge_X₃ : X₃ ≤ x := by
        have h1 := ht₃_big t ht_t₃b
        have h2 := ht₃_grow t ht_t₃g
        linarith
      have hC4_phi : c4Const J * ((1 + x ^ β) ^ α * (β * x ^ (β - 1))) ≤ ρ := hX₃ x hx_ge_X₃
      have hD_ge : -3 * ρ * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) ≤
          nonlocalPVOp J (subsolV α β ρ ε t) x := by
        have h1 := mul_le_mul_of_nonneg_left hdv hC4_nn
        have h2 := mul_le_mul_of_nonneg_left hC4_phi
          (show 0 ≤ 3 * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) by positivity)
        have hrew : c4Const J *
            (-3 * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) *
              (1 + x ^ β) ^ α * (β * x ^ (β - 1))) =
            -(3 * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) *
              (c4Const J * ((1 + x ^ β) ^ α * (β * x ^ (β - 1))))) := by ring
        linarith
      have hcomb :
          3 * ρ * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α +
            3 * ρ * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) -
            r * (1 - K * ε) * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) =
          (3 * ρ + 3 * ρ - r * (1 - K * ε)) *
            (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) := by ring
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg hcoef_le (div_nonneg hw_pos.le hLw_pos.le)
      linarith

/-- Proposition `\ref{aplbps}` expressed with the guarded cutoff `epsLower K ξ₀` (valid for all
`0 ≤ K`, including `K = 0`). -/
theorem subsolV_pde_le_of_le_epsLower {f J : ℝ → ℝ} {α r K ξ₀ β J₀ J₁ R₀ ε ρ : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hβ : 0 < β) (hβα : β < 1 / (α + 1))
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hε0 : 0 < ε) (hε_le : ε ≤ epsLower K ξ₀)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ r / 12) :
    ∃ tTilde > 0, ∀ t ≥ tTilde, ∀ x : ℝ,
      deriv (fun s ↦ subsolV α β ρ ε s x) t -
        nonlocalPVOp J (subsolV α β ρ ε t) x - f (subsolV α β ρ ε t x) ≤ 0 :=
  subsolV_pde_le hf hβ hβα hK hε0 (mul_le_half_of_le_epsLower hf.K_nonneg hε_le)
    (hε_le.trans epsLower_le_eps0) hρ0 hρ

/-- Proposition `\ref{aplbps}` (`0 < K` version with `min (1 / (2 * K)) (min (exp (-1)) ξ₀)`). -/
theorem subsolV_pde_le_of_K_pos {f J : ℝ → ℝ} {α r K ξ₀ β J₀ J₁ R₀ ε ρ : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀) (hK_pos : 0 < K)
    (hβ : 0 < β) (hβα : β < 1 / (α + 1))
    (hK : IsDecayKernelHyp J (fun z ↦ Real.exp (-z ^ β)) J₀ J₁ R₀)
    (hε0 : 0 < ε) (hε_le : ε ≤ min (1 / (2 * K)) (min (Real.exp (-1)) ξ₀))
    (hρ0 : 0 < ρ) (hρ : ρ ≤ r / 12) :
    ∃ tTilde > 0, ∀ t ≥ tTilde, ∀ x : ℝ,
      deriv (fun s ↦ subsolV α β ρ ε s x) t -
        nonlocalPVOp J (subsolV α β ρ ε t) x - f (subsolV α β ρ ε t x) ≤ 0 := by
  refine subsolV_pde_le_of_le_epsLower hf hβ hβα hK hε0 ?_ hρ0 hρ
  rwa [epsLower_of_pos hK_pos, eps0_def]

/-! ### General-kernel subsolution PDE inequality (for Theorem `\ref{net}`) -/

private lemma exists_tail_integral_J_le {J Z : ℝ → ℝ} {J₀ J₁ R₀ δ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) (hδ : 0 < δ) :
    ∃ B > 1, ∫ y in Set.Ioi B, J y ≤ δ := by
  let S : ℕ → Set ℝ := fun n ↦ Set.Ioi (2 + (n : ℝ))
  have hmeasS : ∀ n, MeasurableSet (S n) := fun _ ↦ measurableSet_Ioi
  have hsub : ∀ n, S n ⊆ Set.Ici (1 : ℝ) := fun n y (hy : 2 + (n : ℝ) < y) ↦ by
    change (1 : ℝ) ≤ y; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htend : Tendsto (fun n : ℕ ↦ ∫ y in S n, J y) atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ ∫ y in S n, J y) =
        fun n : ℕ ↦ ∫ y in Set.Ici (1 : ℝ), (S n).indicator J y := by
      ext n; rw [setIntegral_indicator (hmeasS n), Set.inter_eq_right.mpr (hsub n)]
    rw [heq, show (0 : ℝ) = ∫ _ in Set.Ici (1 : ℝ), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ J y)
      (fun n ↦ hK.measurable_J.aestronglyMeasurable.restrict.indicator (hmeasS n))
      hK.integrableOn_Ici_one (fun n ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hy : y ∈ S n <;> simp [hy, abs_of_nonneg (hK.nonneg_J y), hK.nonneg_J y]
    · obtain ⟨n₀, hn₀⟩ := exists_nat_gt (y - 2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hnot : y ∉ S n := by
        simp only [S, Set.mem_Ioi, not_lt]
        linarith [show (n₀ : ℝ) ≤ n from Nat.cast_le.mpr hn]
      simp [hnot]
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend δ hδ
  refine ⟨2 + (n : ℝ), by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], ?_⟩
  have hn0 := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
    fun y _ ↦ hK.nonneg_J y)] at hn0
  exact hn0.le

/-- General-kernel large-time subsolution PDE inequality (for Theorem `\ref{net}`): for ANY
`IsDecayKernelHyp J Z J₀ J₁ R₀` (with NO upper decay rate on `Z`), `0 < β < 1 / (α + 1)`,
`0 < ε ≤ eps0 ξ₀`, `K * ε ≤ 1 / 2`, and `0 < ρ ≤ r / 12`, there exists `tTilde > 0` such that
`subsolV α β ρ ε` is a classical subsolution for all `t ≥ tTilde` and `x ∈ ℝ`. -/
theorem subsolV_pde_le_general_kernel {f J Z : ℝ → ℝ} {α r K ξ₀ β J₀ J₁ R₀ ε ρ : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hβ : 0 < β) (hβα : β < 1 / (α + 1))
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hε0 : 0 < ε) (hKε : K * ε ≤ 1 / 2) (hε_le : ε ≤ eps0 ξ₀)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ r / 12) :
    ∃ tTilde > 0, ∀ t ≥ tTilde, ∀ x : ℝ,
      deriv (fun s ↦ subsolV α β ρ ε s x) t -
        nonlocalPVOp J (subsolV α β ρ ε t) x - f (subsolV α β ρ ε t x) ≤ 0 := by
  have hα := hf.α_pos
  have hr := hf.r_pos
  have hε_lt1 : ε < 1 := hε_le.trans_lt (eps0_lt_one ξ₀)
  have hεξ : ε ≤ ξ₀ := hε_le.trans (by rw [eps0_def]; exact min_le_right _ _)
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε0, hε_lt1⟩
  have h1Kε_pos : 0 < 1 - K * ε := by linarith
  -- Zone 1: x < x_ε(t)
  have hLε_pos : 0 < (1 - Real.log ε) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hε0 hε_lt1.le) α
  let δ₁ : ℝ := r * (1 - K * ε) / (2 * (1 - Real.log ε) ^ α)
  obtain ⟨B₁, hB₁_gt1, hB₁⟩ := exists_tail_integral_J_le hK (show 0 < δ₁ by positivity)
  let M₁ : ℝ := ∫ y in Set.Ioo (-B₁) B₁, y ^ 2 * J y
  have hM₁_nn : 0 ≤ M₁ :=
    setIntegral_nonneg measurableSet_Ioo fun y _ ↦ mul_nonneg (sq_nonneg y) (hK.nonneg_J y)
  let η₁ : ℝ := Real.sqrt (ε / (3 * (M₁ + 1)) * (r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α))
  have hη₁_pos : 0 < η₁ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨t₁, ht₁_pos, ht₁⟩ := exists_abs_deriv_w_xLevel_lt hα hβ hβα hρ0 hη₁_pos
  -- Zone 2: x_ε(t) ≤ x ≤ x_{ε/18}(t)
  have hε18_ioo : ε / 18 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hε3_ioo : ε / 3 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hLε18_pos : 0 < (1 - Real.log (ε / 18)) ^ α :=
    Real.rpow_pos_of_pos (one_sub_log_pos hε18_ioo.1 hε18_ioo.2.le) α
  let c₂ : ℝ := (ε / 18) / (1 - Real.log (ε / 18)) ^ α
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  obtain ⟨B₂, hB₂_gt1, hB₂⟩ := exists_tail_integral_J_le hK (show 0 < 2 * ρ * c₂ / ε by positivity)
  let M₂ : ℝ := ∫ y in Set.Ioo (-B₂) B₂, y ^ 2 * J y
  have hM₂_nn : 0 ≤ M₂ :=
    setIntegral_nonneg measurableSet_Ioo fun y _ ↦ mul_nonneg (sq_nonneg y) (hK.nonneg_J y)
  let η₂ : ℝ := Real.sqrt (ε / (3 * (M₂ + 1)) * (ρ * c₂))
  have hη₂_pos : 0 < η₂ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨t₂, ht₂_pos, ht₂⟩ := exists_abs_deriv_w_xLevel_lt hα hβ hβα hρ0 hη₂_pos
  -- Zone 3: x > x_{ε/18}(t)
  have hsep := tendsto_xLevel_sub_xLevel hα hβ hβα hρ0 hε18_ioo.1
    (by linarith : ε / 18 < ε / 3) hε3_ioo.2
  rcases eventually_atTop.mp (hsep.eventually (eventually_ge_atTop (1 : ℝ))) with ⟨t₃, ht₃⟩
  let tTilde : ℝ := max (max t₁ t₂) t₃
  have htTilde_pos : 0 < tTilde :=
    lt_of_lt_of_le ht₁_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨tTilde, htTilde_pos, fun t ht x ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le htTilde_pos ht
  have ht_t₁ : t₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht_t₂ : t₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht_t₃ : t₃ ≤ t := (le_max_right _ _).trans ht
  by_cases hx1 : x < xLevel α β ρ ε t
  · -- Zone 1
    have hdt := deriv_subsolV_t_of_lt_of_lt_one hα hβ hρ0 hε_ioo ht_pos hx1
    have hfv := reaction_lower_subsolV_lt hf hε0 hεξ hx1
    have hD := nonlocalPVOp_subsolV_ge_of_gt_one (x := x)
      hα hβ hβα hρ0 hK hε_ioo ht_pos.le hB₁_gt1
    have htail_bd : ε * ∫ y in Set.Ioi B₁, J y ≤
        r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α := by
      have hmul := mul_le_mul_of_nonneg_left hB₁ hε0.le
      have hrew : ε * δ₁ = r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α := by
        dsimp only [δ₁]; ring
      linarith
    have hdw_sq : (3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 * M₁ ≤
        r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α := by
      have habs := ht₁ t ht_t₁ ε hε_ioo
      have hsq : (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 ≤ η₁ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hη₁_pos]; exact habs.le)
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hM_le : M₁ ≤ M₁ + 1 := by linarith
      have h1 : (3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 * M₁ ≤
          (3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 * (M₁ + 1) :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ 3 / ε by positivity)) (show 0 ≤ M₁ + 1 by positivity)
      have hsimp : 3 / ε *
          (ε / (3 * (M₁ + 1)) * (r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α)) * (M₁ + 1) =
          r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α := by
        have hM1_ne : M₁ + 1 ≠ 0 := by positivity
        field_simp [hε0.ne', hM1_ne]
      linarith
    have hsum_eq : r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α +
        r / 2 * (1 - K * ε) * ε / (1 - Real.log ε) ^ α =
        r * (1 - K * ε) * ε / (1 - Real.log ε) ^ α := by ring
    dsimp only [M₁] at hdw_sq
    linarith
  · have hx1_ge : xLevel α β ρ ε t ≤ x := not_lt.mp hx1
    have hdt := deriv_subsolV_t_le_of_lt_one hα hβ hρ0 hε_ioo ht_pos hx1_ge
    have hfv := reaction_lower_subsolV_ge hf hβ hρ0 hε0 hKε hεξ ht_pos.le hx1_ge
    have hw_pos := w_pos α β ρ t x
    have hw_le_ε := w_le_eps_of_lt_one hα hβ hρ0 hε_ioo ht_pos.le hx1_ge
    have hLw_pos : 0 < (1 - Real.log (w α β ρ t x)) ^ α :=
      Real.rpow_pos_of_pos (one_sub_log_pos hw_pos (hw_le_ε.trans hε_lt1.le)) α
    have hcoef_le : 3 * ρ + 3 * ρ - r * (1 - K * ε) ≤ 0 := by nlinarith
    by_cases hx2 : x ≤ xLevel α β ρ (ε / 18) t
    · -- Zone 2
      have hD := nonlocalPVOp_subsolV_ge_of_gt_one (x := x)
        hα hβ hβα hρ0 hK hε_ioo ht_pos.le hB₂_gt1
      have hw_ge_ε18 : ε / 18 ≤ w α β ρ t x := by
        have hx1_lt_xε := strictAntiOn_xLevel_level hα hβ hρ0 ht_pos.le
          ⟨hε_ioo.1, hε_ioo.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hε_ioo.2
        have hx1_lt_xε18 := strictAntiOn_xLevel_level hα hβ hρ0 ht_pos.le
          ⟨hε18_ioo.1, hε18_ioo.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hε18_ioo.2
        have hanti := (strictAntiOn_w_x_Ici_one hα hβ hρ0 ht_pos.le).antitoneOn
          (hx1_lt_xε.le.trans hx1_ge) hx1_lt_xε18.le hx2
        rwa [w_xLevel hα hβ hρ0 hε18_ioo.1 hε18_ioo.2.le ht_pos.le] at hanti
      have hc₂_le : c₂ ≤ w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α :=
        (strictMonoOn_div_one_sub_log_rpow hα).monotoneOn
          ⟨hε18_ioo.1, hε18_ioo.2.le⟩ ⟨hw_pos, hw_le_ε.trans hε_lt1.le⟩ hw_ge_ε18
      have htail_bd : ε * ∫ y in Set.Ioi B₂, J y ≤
          2 * ρ * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) := by
        have h1 := mul_le_mul_of_nonneg_left hB₂ hε0.le
        have hsimp : ε * (2 * ρ * c₂ / ε) = 2 * ρ * c₂ := by field_simp [hε0.ne']
        have h2 := mul_le_mul_of_nonneg_left hc₂_le (show 0 ≤ 2 * ρ by positivity)
        linarith
      have hdw_sq : (3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 * M₂ ≤
          ρ * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) := by
        have habs := ht₂ t ht_t₂ ε hε_ioo
        have hsq : (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 ≤ η₂ ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hη₂_pos]; exact habs.le)
        rw [Real.sq_sqrt (by positivity)] at hsq
        have hM_le : M₂ ≤ M₂ + 1 := by linarith
        have h1 : (3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 * M₂ ≤
            (3 / ε) * (deriv (w α β ρ t) (xLevel α β ρ ε t)) ^ 2 * (M₂ + 1) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
          (show 0 ≤ 3 / ε by positivity)) (show 0 ≤ M₂ + 1 by positivity)
        have hsimp : 3 / ε * (ε / (3 * (M₂ + 1)) * (ρ * c₂)) * (M₂ + 1) = ρ * c₂ := by
          have hM2_ne : M₂ + 1 ≠ 0 := by positivity
          field_simp [hε0.ne', hM2_ne]
        have h3 := mul_le_mul_of_nonneg_left hc₂_le hρ0.le
        linarith
      have hcomb :
          3 * ρ * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α +
            3 * ρ * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) -
            r * (1 - K * ε) * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) =
          (3 * ρ + 3 * ρ - r * (1 - K * ε)) *
            (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) := by ring
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg hcoef_le (div_nonneg hw_pos.le hLw_pos.le)
      dsimp only [M₂] at hdw_sq
      linarith
    · -- Zone 3
      have hx3 : xLevel α β ρ (ε / 18) t < x := not_le.mp hx2
      have hD3 := nonlocalPVOp_subsolV_nonneg_tail hα hβ hβα hρ0 hK hε_ioo ht_pos.le
        (ht₃ t ht_t₃) hx3
      have hcoef3 : 3 * ρ - r * (1 - K * ε) ≤ 0 := by nlinarith
      have hcomb :
          3 * ρ * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α -
            r * (1 - K * ε) * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) =
          (3 * ρ - r * (1 - K * ε)) *
            (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) := by ring
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg hcoef3 (div_nonneg hw_pos.le hLw_pos.le)
      linarith

/-- General-kernel subsolution PDE inequality with the guarded threshold `epsLower K ξ₀`. -/
theorem subsolV_pde_le_general_kernel_of_le_epsLower {f J Z : ℝ → ℝ}
    {α r K ξ₀ β J₀ J₁ R₀ ε ρ : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hβ : 0 < β) (hβα : β < 1 / (α + 1))
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hε0 : 0 < ε) (hε_le : ε ≤ epsLower K ξ₀)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ r / 12) :
    ∃ tTilde > 0, ∀ t ≥ tTilde, ∀ x : ℝ,
      deriv (fun s ↦ subsolV α β ρ ε s x) t -
        nonlocalPVOp J (subsolV α β ρ ε t) x - f (subsolV α β ρ ε t x) ≤ 0 :=
  subsolV_pde_le_general_kernel hf hβ hβα hK hε0 (mul_le_half_of_le_epsLower hf.K_nonneg hε_le)
    (hε_le.trans epsLower_le_eps0) hρ0 hρ

/-! ### Linear flattening barrier `\eqref{aplbfll}` -/

/-- Linear flattening barrier `w(t, x) = 1/2` for `x ≤ 0` and `κ t / (exp(x^β) + 2 κ t)` for
`x > 0` from Proposition `\ref{aplbf}` (`\eqref{aplbfll}`). -/
def flatBarrier (β κ t x : ℝ) : ℝ :=
  if x ≤ 0 then 1 / 2 else κ * t / (Real.exp (x ^ β) + 2 * κ * t)

theorem flatBarrier_def (β κ t x : ℝ) :
    flatBarrier β κ t x =
      if x ≤ 0 then 1 / 2 else κ * t / (Real.exp (x ^ β) + 2 * κ * t) := by
  unfold flatBarrier; rfl

theorem flatBarrier_of_nonpos {β κ t x : ℝ} (hx : x ≤ 0) :
    flatBarrier β κ t x = 1 / 2 := by
  rw [flatBarrier_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem flatBarrier_of_pos {β κ t x : ℝ} (hx : 0 < x) :
    flatBarrier β κ t x = κ * t / (Real.exp (x ^ β) + 2 * κ * t) := by
  rw [flatBarrier_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

@[simp, grind =]
theorem flatBarrier_zero_t (β κ x : ℝ) :
    flatBarrier β κ 0 x = if x ≤ 0 then 1 / 2 else 0 := by
  rw [flatBarrier_def]; split_ifs <;> simp

theorem flatBarrier_zero_t_of_pos {β κ x : ℝ} (hx : 0 < x) :
    flatBarrier β κ 0 x = 0 := by
  rw [flatBarrier_zero_t, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

theorem flatBarrier_nonneg {β κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    0 ≤ flatBarrier β κ t x := by
  by_cases hx : x ≤ 0
  · rw [flatBarrier_of_nonpos hx]; norm_num
  · rw [flatBarrier_of_pos (not_le.mp hx)]
    have hden : 0 < Real.exp (x ^ β) + 2 * κ * t := by positivity
    positivity

theorem flatBarrier_le_half {β κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    flatBarrier β κ t x ≤ 1 / 2 := by
  by_cases hx : x ≤ 0
  · rw [flatBarrier_of_nonpos hx]
  · rw [flatBarrier_of_pos (not_le.mp hx)]
    have hden : 0 < Real.exp (x ^ β) + 2 * κ * t := by positivity
    rw [div_le_div_iff₀ hden zero_lt_two]
    linarith [Real.exp_pos (x ^ β)]

theorem flatBarrier_lt_half_of_pos {β κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (hx : 0 < x) :
    flatBarrier β κ t x < 1 / 2 := by
  rw [flatBarrier_of_pos hx]
  have hden : 0 < Real.exp (x ^ β) + 2 * κ * t := by positivity
  rw [div_lt_div_iff₀ hden zero_lt_two]
  linarith [Real.exp_pos (x ^ β)]

theorem abs_flatBarrier_le_half {β κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    |flatBarrier β κ t x| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [flatBarrier_nonneg (β := β) (x := x) hκ ht],
    flatBarrier_le_half hκ ht⟩

/-- Spatial antitonicity of `flatBarrier β κ t` on `ℝ` for `β > 0`, `κ > 0`, `t ≥ 0`. -/
theorem antitone_flatBarrier_x {β κ t : ℝ} (hβ : 0 < β) (hκ : 0 < κ) (ht : 0 ≤ t) :
    Antitone (flatBarrier β κ t) := fun x₁ x₂ h12 ↦ by
  by_cases hx₂ : x₂ ≤ 0
  · rw [flatBarrier_of_nonpos (h12.trans hx₂), flatBarrier_of_nonpos hx₂]
  · by_cases hx₁ : x₁ ≤ 0
    · rw [flatBarrier_of_nonpos hx₁]; exact flatBarrier_le_half hκ ht
    · have hx₁_pos : 0 < x₁ := not_le.mp hx₁
      have hx₂_pos : 0 < x₂ := not_le.mp hx₂
      rw [flatBarrier_of_pos hx₁_pos, flatBarrier_of_pos hx₂_pos]
      have hden₁ : 0 < Real.exp (x₁ ^ β) + 2 * κ * t := by positivity
      have hexp : Real.exp (x₁ ^ β) ≤ Real.exp (x₂ ^ β) :=
        Real.exp_le_exp.mpr (Real.rpow_le_rpow hx₁_pos.le h12 hβ.le)
      exact div_le_div_of_nonneg_left (by positivity) hden₁ (by linarith)

/-- Time monotonicity of `t ↦ flatBarrier β κ t x` on `[0, ∞)` for `κ > 0`. -/
theorem monotoneOn_flatBarrier_t {β κ x : ℝ} (hκ : 0 < κ) :
    MonotoneOn (fun t ↦ flatBarrier β κ t x) (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
  dsimp only
  by_cases hx : x ≤ 0
  · rw [flatBarrier_of_nonpos hx, flatBarrier_of_nonpos hx]
  · rw [flatBarrier_of_pos (not_le.mp hx), flatBarrier_of_pos (not_le.mp hx)]
    have hden₁ : 0 < Real.exp (x ^ β) + 2 * κ * t₁ := by
      have : 0 ≤ t₁ := ht₁; positivity
    have hden₂ : 0 < Real.exp (x ^ β) + 2 * κ * t₂ := by
      have : 0 ≤ t₂ := ht₂; positivity
    rw [div_le_div_iff₀ hden₁ hden₂]
    have hexp : 0 < Real.exp (x ^ β) := Real.exp_pos _
    have hmul : 0 < κ * Real.exp (x ^ β) := mul_pos hκ hexp
    nlinarith

/-- Borel measurability of `x ↦ flatBarrier β κ t x`. -/
theorem measurable_flatBarrier_x (β κ t : ℝ) : Measurable (flatBarrier β κ t) := by
  have heq : flatBarrier β κ t =
      fun x ↦ if x ≤ 0 then 1 / 2 else κ * t / (Real.exp (x ^ β) + 2 * κ * t) :=
    funext fun x ↦ flatBarrier_def β κ t x
  rw [heq]
  exact Measurable.ite measurableSet_Iic measurable_const
    (measurable_const.div ((Real.continuous_exp.measurable.comp
      (measurable_id.pow_const β)).add measurable_const))

/-- Joint continuity of `(t, x) ↦ flatBarrier β κ t x` on `[0, ∞) × (0, ∞)` for `β > 0`, `κ > 0`. -/
theorem continuousOn_flatBarrier {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    ContinuousOn (Function.uncurry (flatBarrier β κ)) (Set.Ici 0 ×ˢ Set.Ioi 0) := by
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
      κ * p.1 / (Real.exp (p.2 ^ β) + 2 * κ * p.1)) ?_ (fun p hp ↦ flatBarrier_of_pos hp.2)
  refine (continuousOn_const.mul continuousOn_fst).div ?_ fun p hp ↦ ?_
  · exact (Real.continuous_exp.comp_continuousOn
      ((Real.continuous_rpow_const hβ.le).comp continuous_snd).continuousOn).add
      (continuousOn_const.mul continuousOn_fst)
  · have : 0 ≤ p.1 := hp.1
    have : 0 < Real.exp (p.2 ^ β) + 2 * κ * p.1 := by positivity
    exact this.ne'

/-- Upper semicontinuity of `(t, x) ↦ flatBarrier β κ t x` on `[0, ∞) × ℝ` for `β > 0`, `κ > 0`. -/
theorem upperSemicontinuousOn_flatBarrier {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    UpperSemicontinuousOn (Function.uncurry (flatBarrier β κ)) (Set.Ici 0 ×ˢ Set.univ) := by
  intro p hp y hlt
  rcases le_or_gt p.2 0 with hx | hx
  · rw [Function.uncurry_apply_pair, flatBarrier_of_nonpos hx] at hlt
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (flatBarrier_le_half hκ hq.1).trans_lt hlt
  · have hopen : Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ici 0 ×ˢ Set.univ] p := by
      have hnbd : Set.univ ×ˢ Set.Ioi (0 : ℝ) ∈ 𝓝 p :=
        (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hx⟩
      refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds hnbd) self_mem_nhdsWithin)
        fun q hq ↦ ⟨hq.2.1, hq.1.2⟩
    have hc := ((continuousOn_flatBarrier hβ hκ) p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin hopen
    exact hc.upperSemicontinuousWithinAt y hlt

/-- Upper semicontinuity of `(t, x) ↦ flatBarrier β κ t x` on `[0, T] × ℝ` for `β > 0`, `κ > 0`. -/
theorem upperSemicontinuousOn_flatBarrier_Icc {β κ T : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    UpperSemicontinuousOn (Function.uncurry (flatBarrier β κ)) (Set.Icc 0 T ×ˢ Set.univ) :=
  (upperSemicontinuousOn_flatBarrier hβ hκ).mono (Set.prod_mono Set.Icc_subset_Ici_self subset_rfl)

/-- Spatial smoothness (`C^n`, in particular `C²`) of `flatBarrier β κ t` on `(0, ∞)`. -/
theorem contDiffOn_flatBarrier_x {β κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (flatBarrier β κ t) (Set.Ioi 0) := by
  refine ContDiffOn.congr (f := fun x ↦ κ * t / (Real.exp (x ^ β) + 2 * κ * t)) ?_
    (fun _ hx ↦ flatBarrier_of_pos hx)
  intro x hx
  have hx_pos : 0 < x := hx
  have hden : 0 < Real.exp (x ^ β) + 2 * κ * t := by positivity
  have hc_exp : ContDiffAt ℝ n (fun y : ℝ ↦ Real.exp (y ^ β)) x :=
    Real.contDiff_exp.contDiffAt.comp x (contDiffAt_id.rpow_const_of_ne hx_pos.ne')
  exact (contDiffAt_const.div (hc_exp.add contDiffAt_const) hden.ne').contDiffWithinAt

/-- Time derivative of `flatBarrier β κ · x` at `(t, x)` with `κ > 0`, `t ≥ 0`, `x > 0`. -/
theorem hasDerivAt_flatBarrier_t {β κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (hx : 0 < x) :
    HasDerivAt (fun s ↦ flatBarrier β κ s x)
      (κ * Real.exp (x ^ β) / (Real.exp (x ^ β) + 2 * κ * t) ^ 2) t := by
  rw [show (fun s ↦ flatBarrier β κ s x) =
      fun s ↦ κ * s / (Real.exp (x ^ β) + 2 * κ * s) from funext fun _ ↦ flatBarrier_of_pos hx]
  have hden : 0 < Real.exp (x ^ β) + 2 * κ * t := by positivity
  have hd1 : HasDerivAt (fun s ↦ κ * s) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  have hd2 : HasDerivAt (fun s ↦ Real.exp (x ^ β) + 2 * κ * s) (2 * κ) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * κ)).const_add (Real.exp (x ^ β))
  refine (hd1.div hd2 hden.ne').congr_deriv ?_
  ring

/-- First spatial derivative of `flatBarrier β κ t` at `x > 0` for `κ > 0`, `t ≥ 0`. -/
theorem hasDerivAt_flatBarrier_x {β κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (hx : 0 < x) :
    HasDerivAt (flatBarrier β κ t)
      (-(β * κ * t * x ^ (β - 1) * Real.exp (x ^ β)) / (Real.exp (x ^ β) + 2 * κ * t) ^ 2) x := by
  have hden : 0 < Real.exp (x ^ β) + 2 * κ * t := by positivity
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ β))
      (Real.exp (x ^ β) * (β * x ^ (β - 1))) x :=
    (Real.hasDerivAt_rpow_const (p := β) (Or.inl hx.ne')).exp
  have hd_div := (hasDerivAt_const x (κ * t)).div (hd_exp.add_const (2 * κ * t)) hden.ne'
  have h_ev : flatBarrier β κ t =ᶠ[nhds x] fun y ↦ κ * t / (Real.exp (y ^ β) + 2 * κ * t) := by
    filter_upwards [lt_mem_nhds hx] with y hy; exact flatBarrier_of_pos hy
  refine (hd_div.congr_of_eventuallyEq h_ev).congr_deriv ?_
  ring

/-- Second spatial derivative of `flatBarrier β κ t` at `x > 0` for `κ > 0`, `t ≥ 0`. -/
theorem hasDerivAt_deriv_flatBarrier_x {β κ t x : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (hx : 0 < x) :
    HasDerivAt (deriv (flatBarrier β κ t))
      (β * κ * t * x ^ (2 * β - 2) * Real.exp (x ^ β) / (Real.exp (x ^ β) + 2 * κ * t) ^ 2 *
        (β - 4 * β * κ * t / (Real.exp (x ^ β) + 2 * κ * t) + (1 - β) * x ^ (-β))) x := by
  have hden : 0 < Real.exp (x ^ β) + 2 * κ * t := by positivity
  have h_ev : deriv (flatBarrier β κ t) =ᶠ[nhds x] fun y ↦
      -(β * κ * t) * (y ^ (β - 1) * Real.exp (y ^ β)) / (Real.exp (y ^ β) + 2 * κ * t) ^ 2 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [(hasDerivAt_flatBarrier_x hκ ht hy).deriv]; ring
  have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ (β - 1)) ((β - 1) * x ^ (β - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ β))
      (Real.exp (x ^ β) * (β * x ^ (β - 1))) x :=
    (Real.hasDerivAt_rpow_const (p := β) (Or.inl hx.ne')).exp
  have hd_num := (hd_pow.fun_mul hd_exp).const_mul (-(β * κ * t))
  have hd_den : HasDerivAt (fun y : ℝ ↦ (Real.exp (y ^ β) + 2 * κ * t) ^ 2)
      (2 * (Real.exp (x ^ β) + 2 * κ * t) ^ (2 - 1) *
        (Real.exp (x ^ β) * (β * x ^ (β - 1)))) x :=
    (hd_exp.add_const (2 * κ * t)).fun_pow 2
  refine ((hd_num.div hd_den (pow_ne_zero 2 hden.ne')).congr_of_eventuallyEq h_ev).congr_deriv ?_
  have h2β2 : x ^ (2 * β - 2) = x ^ (β - 1) * x ^ (β - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hβ2 : x ^ (β - 1 - 1) = x ^ (2 * β - 2) * x ^ (-β) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [hβ2, h2β2]
  field_simp [hden.ne']
  ring

/-- Spatial convexity of `flatBarrier β κ t` on `[L, ∞)` whenever `L = (log (2 κ t + 1)) ^ (1 / β)`
for `0 < β < 1`, `κ > 0`, and `t > 0`. -/
theorem convexOn_flatBarrier_x {β κ t : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hκ : 0 < κ) (ht : 0 < t) :
    ConvexOn ℝ (Set.Ici ((Real.log (2 * κ * t + 1)) ^ (1 / β))) (flatBarrier β κ t) := by
  have hlog_pos : 0 < Real.log (2 * κ * t + 1) := Real.log_pos (by nlinarith)
  have hL_pos : 0 < (Real.log (2 * κ * t + 1)) ^ (1 / β) := Real.rpow_pos_of_pos hlog_pos _
  have hsub : Set.Ici ((Real.log (2 * κ * t + 1)) ^ (1 / β)) ⊆ Set.Ioi 0 :=
    fun _ hx ↦ hL_pos.trans_le hx
  refine convexOn_of_deriv2_nonneg (convex_Ici _)
    ((contDiffOn_flatBarrier_x hκ ht.le 2).continuousOn.mono hsub)
    (fun x hx ↦ (hasDerivAt_flatBarrier_x hκ ht.le
      (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hasDerivAt_deriv_flatBarrier_x hκ ht.le
      (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]; intro x hx
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hx_pos : 0 < x := hL_pos.trans hx
  rw [(hasDerivAt_deriv_flatBarrier_x hκ ht.le hx_pos).deriv]
  have hden : 0 < Real.exp (x ^ β) + 2 * κ * t := by positivity
  have hxβ_ge : Real.log (2 * κ * t + 1) ≤ x ^ β := calc
    Real.log (2 * κ * t + 1) = ((Real.log (2 * κ * t + 1)) ^ (1 / β)) ^ β := by
      rw [← Real.rpow_mul hlog_pos.le, one_div_mul_cancel hβ₀.ne', Real.rpow_one]
    _ ≤ x ^ β := Real.rpow_le_rpow hL_pos.le hx.le hβ₀.le
  have hexp_ge : 2 * κ * t + 1 ≤ Real.exp (x ^ β) := by
    have := Real.exp_le_exp.mpr hxβ_ge
    rwa [Real.exp_log (by nlinarith)] at this
  have hbr1 : 0 ≤ β - 4 * β * κ * t / (Real.exp (x ^ β) + 2 * κ * t) := by
    have heq : β - 4 * β * κ * t / (Real.exp (x ^ β) + 2 * κ * t) =
        β * (Real.exp (x ^ β) - 2 * κ * t) / (Real.exp (x ^ β) + 2 * κ * t) := by
      field_simp [hden.ne']; ring
    rw [heq]
    exact div_nonneg (mul_nonneg hβ₀.le (by linarith)) hden.le
  have hbr2 : 0 ≤ (1 - β) * x ^ (-β) :=
    mul_nonneg (sub_nonneg.mpr hβ₁.le) (Real.rpow_nonneg hx_pos.le _)
  exact mul_nonneg (by positivity) (add_nonneg hbr1 hbr2)

private lemma setIntegral_Iio_neg_eq_Ioi_subsol (g : ℝ → ℝ) (r : ℝ) :
    ∫ y in Set.Iio (-r), g y = ∫ z in Set.Ioi r, g (-z) := by
  have hpre : Neg.neg ⁻¹' Set.Ioi r = Set.Iio (-r) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← hpre]
  simpa using (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun z ↦ g (-z)) (Set.Ioi r)

/-- Linear flattening barrier differential inequality `\eqref{aplbfll}`: for ANY
`IsDecayKernelHyp J Z J₀ J₁ R₀` with lower tail bound `∀ z ≥ 1, exp(-z^β) ≤ Z z` (`0 < β < 1`,
no upper tail rate on `Z`), and any `κ > 0`, `C > 0`, there exists `Bc > 0` such that
`∂_t (flatBarrier β κ) - D[flatBarrier β κ] ≤ 0` on `(0, 2 C / κ) × [R₀ + Bc, ∞)`. -/
theorem flatBarrier_pde_le {J Z : ℝ → ℝ} {J₀ J₁ R₀ β κ C : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → Real.exp (-z ^ β) ≤ Z z)
    (hκ : 0 < κ) (hC : 0 < C) :
    ∃ Bc > 0, ∀ t ∈ Set.Ioo 0 (2 * C / κ), ∀ x ≥ R₀ + Bc,
      deriv (fun s ↦ flatBarrier β κ s x) t - nonlocalPVOp J (flatBarrier β κ t) x ≤ 0 := by
  have hJ := isSymmetricLevyKernel_of_decayKernelHyp hK
  obtain ⟨c₁, hc₁_pos, _, _, htail_bd⟩ := exists_subexp_tail_bounds hβ₀ hβ₁
  let M₁ : ℝ := ∫ z in Set.Ioi (1 : ℝ), J z
  have hM₁_nn : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioi fun z _ ↦ hK.nonneg_J z
  let Lc : ℝ := (Real.log (4 * C + 1)) ^ (1 / β)
  have hlogC_pos : 0 < Real.log (4 * C + 1) := Real.log_pos (by linarith)
  have hLc_pos : 0 < Lc := Real.rpow_pos_of_pos hlogC_pos _
  let c_low : ℝ := J₀⁻¹ * c₁ / 2
  have hc_low_pos : 0 < c_low := div_pos (mul_pos (inv_pos.mpr hK.J₀_pos) hc₁_pos) zero_lt_two
  let Bc : ℝ := max (Lc + 1) (((κ + 2 * C * M₁) / c_low) ^ (1 / (1 - β)) + 1)
  have hBc_pos : 0 < Bc := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨Bc, hBc_pos, fun t ht x hx ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have hκt_lt : κ * t < 2 * C := by
    have := mul_lt_mul_of_pos_left ht.2 hκ
    rwa [mul_div_cancel₀ _ hκ.ne'] at this
  have hx_ge_R0 : R₀ ≤ x := by linarith [hBc_pos]
  have hx_gt1 : 1 < x := hK.one_lt_R₀.trans_le hx_ge_R0
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
  have hden_pos : 0 < Real.exp (x ^ β) + 2 * κ * t := by positivity
  -- 1. Time derivative upper bound
  have hdt_le : deriv (fun s ↦ flatBarrier β κ s x) t ≤ κ / (Real.exp (x ^ β) + 2 * κ * t) := by
    rw [(hasDerivAt_flatBarrier_t hκ ht_pos.le hx_pos).deriv]
    have hexp_le : Real.exp (x ^ β) ≤ Real.exp (x ^ β) + 2 * κ * t := by
      have : 0 ≤ 2 * κ * t := by positivity
      linarith
    have h1 : κ * Real.exp (x ^ β) ≤ κ * (Real.exp (x ^ β) + 2 * κ * t) :=
      mul_le_mul_of_nonneg_left hexp_le hκ.le
    calc
      κ * Real.exp (x ^ β) / (Real.exp (x ^ β) + 2 * κ * t) ^ 2
          ≤ κ * (Real.exp (x ^ β) + 2 * κ * t) / (Real.exp (x ^ β) + 2 * κ * t) ^ 2 :=
            div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ = κ / (Real.exp (x ^ β) + 2 * κ * t) := by field_simp [hden_pos.ne']
  -- 2. Inner dispersal nonnegativity (convexity on (x - 1, x + 1))
  have hL_le_Lc : (Real.log (2 * κ * t + 1)) ^ (1 / β) ≤ Lc :=
    Real.rpow_le_rpow (Real.log_nonneg (by nlinarith))
      (Real.log_le_log (by nlinarith) (by linarith)) (by positivity)
  have h_in : 0 ≤ nonlocalInnerOp J 1 (flatBarrier β κ t) x := by
    have hconv := convexOn_flatBarrier_x hβ₀ hβ₁ hκ ht_pos
    refine nonlocalInnerOp_nonneg_of_convexOn hK.nonneg_J
      (hconv.subset (fun y hy ↦ ?_) (convex_Ioo _ _))
    change (Real.log (2 * κ * t + 1)) ^ (1 / β) ≤ y
    have h1 : Lc + 1 ≤ Bc := le_max_left _ _
    linarith [hy.1, hK.one_lt_R₀]
  -- 3. Outer dispersal lower bound
  have hmeas : AEStronglyMeasurable (flatBarrier β κ t) volume :=
    (measurable_flatBarrier_x β κ t).aestronglyMeasurable
  have hbdd : ∃ M, ∀ y, |flatBarrier β κ t y| ≤ M :=
    ⟨1 / 2, fun _ ↦ abs_flatBarrier_le_half hκ ht_pos.le⟩
  have hout_int := hJ.integrableOn_outer_diff x zero_lt_one hmeas hbdd
  have h_out : -(2 * C * M₁) / (Real.exp (x ^ β) + 2 * κ * t) +
      c_low * x ^ (1 - β) / (Real.exp (x ^ β) + 2 * κ * t) ≤
      nonlocalOuterOp J 1 (flatBarrier β κ t) x := by
    rw [nonlocalOuterOp_eq_Iio_add_Ioi zero_lt_one hout_int]
    -- Left outer integral Iio (-1)
    have hleft_ge : -(2 * C * M₁) / (Real.exp (x ^ β) + 2 * κ * t) ≤
        ∫ y in Set.Iio (-1 : ℝ), (flatBarrier β κ t (x - y) - flatBarrier β κ t x) * J y := by
      have hint_left : IntegrableOn
          (fun y ↦ (flatBarrier β κ t (x - y) - flatBarrier β κ t x) * J y)
          (Set.Iio (-1)) volume :=
        hout_int.mono_set fun y (hy : y < -1) ↦ by
          change 1 ≤ |y|; rw [abs_of_neg (by linarith)]; linarith
      have hint_J_left : IntegrableOn J (Set.Iio (-1)) volume :=
        (hJ.integrableOn_Iic_neg_of_pos zero_lt_one).mono_set Set.Iio_subset_Iic_self
      have hmono : ∫ y in Set.Iio (-1 : ℝ), (-flatBarrier β κ t x) * J y ≤
          ∫ y in Set.Iio (-1 : ℝ), (flatBarrier β κ t (x - y) - flatBarrier β κ t x) * J y :=
        setIntegral_mono_on (hint_J_left.const_mul (-flatBarrier β κ t x)) hint_left
          measurableSet_Iio fun y _ ↦
            mul_le_mul_of_nonneg_right
              (by linarith [flatBarrier_nonneg (β := β) (x := x - y) hκ ht_pos.le]) (hK.nonneg_J y)
      rw [integral_const_mul, setIntegral_Iio_neg_eq_Ioi_subsol] at hmono
      have hsym : ∫ z in Set.Ioi (1 : ℝ), J (-z) = M₁ :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ hK.symm_J z
      rw [hsym] at hmono
      have hbd : -(2 * C * M₁) / (Real.exp (x ^ β) + 2 * κ * t) ≤
          (-flatBarrier β κ t x) * M₁ := by
        rw [flatBarrier_of_pos hx_pos]
        have h1 : κ * t * M₁ ≤ 2 * C * M₁ := mul_le_mul_of_nonneg_right hκt_lt.le hM₁_nn
        have h2 := div_le_div_of_nonneg_right h1 hden_pos.le
        have hrew : -(κ * t / (Real.exp (x ^ β) + 2 * κ * t)) * M₁ =
            -(κ * t * M₁ / (Real.exp (x ^ β) + 2 * κ * t)) := by ring
        rw [hrew, neg_div]
        linarith
      exact hbd.trans hmono
    -- Right outer integral Ioi 1 (restrict to Ioi x)
    have hright_ge : c_low * x ^ (1 - β) / (Real.exp (x ^ β) + 2 * κ * t) ≤
        ∫ y in Set.Ioi (1 : ℝ), (flatBarrier β κ t (x - y) - flatBarrier β κ t x) * J y := by
      have hint_right : IntegrableOn
          (fun y ↦ (flatBarrier β κ t (x - y) - flatBarrier β κ t x) * J y)
          (Set.Ioi 1) volume :=
        hout_int.mono_set fun y (hy : 1 < y) ↦ by
          change 1 ≤ |y|; rw [abs_of_pos (zero_lt_one.trans hy)]; exact hy.le
      have hnonneg_right : ∀ y ∈ Set.Ioi (1 : ℝ),
          0 ≤ (flatBarrier β κ t (x - y) - flatBarrier β κ t x) * J y := fun y hy ↦ by
        have hxy : x - y ≤ x := by linarith [zero_lt_one.trans hy]
        exact mul_nonneg (sub_nonneg.mpr (antitone_flatBarrier_x hβ₀ hκ ht_pos.le hxy))
          (hK.nonneg_J y)
      have hsub_x : Set.Ioi x ⊆ Set.Ioi (1 : ℝ) := fun _ hy ↦ hx_gt1.trans hy
      have hmono1 :
          ∫ y in Set.Ioi x, (flatBarrier β κ t (x - y) - flatBarrier β κ t x) * J y ≤
            ∫ y in Set.Ioi (1 : ℝ), (flatBarrier β κ t (x - y) - flatBarrier β κ t x) * J y := by
        refine setIntegral_mono_set hint_right ?_ (Eventually.of_forall hsub_x)
        change ∀ᵐ y ∂volume.restrict (Set.Ioi (1 : ℝ)),
          0 ≤ (flatBarrier β κ t (x - y) - flatBarrier β κ t x) * J y
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact Eventually.of_forall hnonneg_right
      have hint_exp_x : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ β)) (Set.Ioi x) volume := by
        have hsub1 : Set.Ioi x ⊆ Set.Ici (1 : ℝ) := fun _ hy ↦ hx_gt1.le.trans hy.le
        simpa using (integrableOn_rpow_mul_exp_neg_rpow hβ₀ 0).mono_set hsub1
      have hhalf_sub_nn : 0 ≤ 1 / 2 - flatBarrier β κ t x :=
        sub_nonneg.mpr (flatBarrier_le_half hκ ht_pos.le)
      have hmono2 :
          (1 / 2 - flatBarrier β κ t x) * J₀⁻¹ * ∫ y in Set.Ioi x, Real.exp (-y ^ β) ≤
            ∫ y in Set.Ioi x, (flatBarrier β κ t (x - y) - flatBarrier β κ t x) * J y := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hint_exp_x.const_mul _) (hint_right.mono_set hsub_x)
          measurableSet_Ioi fun y hy ↦ ?_
        have hy_gt : x < y := hy
        have hflat_eq : flatBarrier β κ t (x - y) = 1 / 2 :=
          flatBarrier_of_nonpos (by linarith)
        rw [hflat_eq]
        have hJ_ge : J₀⁻¹ * Real.exp (-y ^ β) ≤ J y :=
          (mul_le_mul_of_nonneg_left (hZ_ge y (hx_gt1.le.trans hy_gt.le))
            (inv_pos.mpr hK.J₀_pos).le).trans (hK.inv_mul_Z_le (hx_ge_R0.trans hy_gt.le))
        calc
          (1 / 2 - flatBarrier β κ t x) * J₀⁻¹ * Real.exp (-y ^ β)
              = (1 / 2 - flatBarrier β κ t x) * (J₀⁻¹ * Real.exp (-y ^ β)) := by ring
          _ ≤ (1 / 2 - flatBarrier β κ t x) * J y :=
              mul_le_mul_of_nonneg_left hJ_ge hhalf_sub_nn
      have htail_ge := (htail_bd x hx_gt1.le).1
      have hmono3 :
          (1 / 2 - flatBarrier β κ t x) * J₀⁻¹ * (c₁ * x ^ (1 - β) * Real.exp (-x ^ β)) ≤
            (1 / 2 - flatBarrier β κ t x) * J₀⁻¹ * ∫ y in Set.Ioi x, Real.exp (-y ^ β) :=
        mul_le_mul_of_nonneg_left htail_ge (mul_nonneg hhalf_sub_nn (inv_pos.mpr hK.J₀_pos).le)
      have hcancel :
          (1 / 2 - flatBarrier β κ t x) * J₀⁻¹ * (c₁ * x ^ (1 - β) * Real.exp (-x ^ β)) =
            c_low * x ^ (1 - β) / (Real.exp (x ^ β) + 2 * κ * t) := by
        rw [flatBarrier_of_pos hx_pos]
        have hhalf_eq : 1 / 2 - κ * t / (Real.exp (x ^ β) + 2 * κ * t) =
            Real.exp (x ^ β) / (2 * (Real.exp (x ^ β) + 2 * κ * t)) := by
          field_simp [hden_pos.ne']; ring
        rw [hhalf_eq]
        have hexp_cancel : Real.exp (x ^ β) * Real.exp (-x ^ β) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        dsimp only [c_low]
        calc
          Real.exp (x ^ β) / (2 * (Real.exp (x ^ β) + 2 * κ * t)) * J₀⁻¹ *
              (c₁ * x ^ (1 - β) * Real.exp (-x ^ β))
              = (Real.exp (x ^ β) * Real.exp (-x ^ β)) *
                  (J₀⁻¹ * c₁ / 2 * x ^ (1 - β) / (Real.exp (x ^ β) + 2 * κ * t)) := by
                field_simp [hden_pos.ne']
          _ = J₀⁻¹ * c₁ / 2 * x ^ (1 - β) / (Real.exp (x ^ β) + 2 * κ * t) := by
                rw [hexp_cancel, one_mul]
      linarith
    linarith
  -- 4. Combine time derivative and dispersal bounds
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ₁
  have hx_ge_thresh : ((κ + 2 * C * M₁) / c_low) ^ (1 / (1 - β)) ≤ x := by
    have h1 : ((κ + 2 * C * M₁) / c_low) ^ (1 / (1 - β)) + 1 ≤ Bc := le_max_right _ _
    linarith [hK.one_lt_R₀]
  have hx_pow_ge : (κ + 2 * C * M₁) / c_low ≤ x ^ (1 - β) := calc
    (κ + 2 * C * M₁) / c_low
        = (((κ + 2 * C * M₁) / c_low) ^ (1 / (1 - β))) ^ (1 - β) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1β_pos.ne', Real.rpow_one]
    _ ≤ x ^ (1 - β) := Real.rpow_le_rpow (by positivity) hx_ge_thresh h1β_pos.le
  have hnum_le : κ + 2 * C * M₁ ≤ c_low * x ^ (1 - β) :=
    (div_le_iff₀ hc_low_pos).mp hx_pow_ge |>.trans_eq (mul_comm _ _)
  have hfrac_le :
      κ / (Real.exp (x ^ β) + 2 * κ * t) + 2 * C * M₁ / (Real.exp (x ^ β) + 2 * κ * t) -
        c_low * x ^ (1 - β) / (Real.exp (x ^ β) + 2 * κ * t) ≤ 0 := by
    rw [← add_div, ← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
  rw [neg_div] at h_out
  rw [nonlocalPVOp_def]
  linarith

/-- Spatial tail limit `lim_{x → +∞} exp(x^β) * flatBarrier β κ (C / κ) (x + h) = C` for
`0 < β < 1`, `κ > 0`, `C > 0`, and any shift `h : ℝ` (used in Proposition `\ref{aplbf}`). -/
theorem tendsto_exp_rpow_mul_flatBarrier_shift {β κ C : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hκ : 0 < κ) (hC : 0 < C) (h : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (x ^ β) * flatBarrier β κ (C / κ) (x + h)) atTop (nhds C) := by
  have hdiff_tend : Tendsto (fun x : ℝ ↦ (x + h) ^ β - x ^ β) atTop (nhds 0) := by
    have hdom : Tendsto (fun x : ℝ ↦ |h| * β * (x - |h|) ^ (β - 1)) atTop (nhds 0) := by
      have hsub_top : Tendsto (fun x : ℝ ↦ x - |h|) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have hrp := (tendsto_rpow_neg_atTop (show 0 < -(β - 1) by linarith)).comp hsub_top
      have hrew : (fun x : ℝ ↦ (x - |h|) ^ (β - 1)) =
          (fun y : ℝ ↦ y ^ (-(-(β - 1)))) ∘ (fun x : ℝ ↦ x - |h|) := by
        ext x; simp only [Function.comp_apply, neg_neg]
      rw [← hrew] at hrp
      simpa using hrp.const_mul (|h| * β)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom)
    filter_upwards [eventually_gt_atTop (|h| + 1)] with x hx
    rw [Real.norm_eq_abs]
    have hx_pos : 0 < x := by linarith [abs_nonneg h]
    have hxh_pos : 0 < x + h := by linarith [neg_abs_le h]
    have hx_sub_pos : 0 < x - |h| := by linarith
    rcases eq_or_ne h 0 with rfl | hh_ne
    · simp
    · let a := min x (x + h)
      let b := max x (x + h)
      have ha_pos : 0 < a := lt_min hx_pos hxh_pos
      have hab : a < b := by
        rcases lt_or_gt_of_ne hh_ne with hneg | hpos
        · simp [a, b, min_eq_right (by linarith : x + h ≤ x),
            max_eq_left (by linarith : x + h ≤ x), hneg]
        · simp [a, b, min_eq_left (by linarith : x ≤ x + h),
            max_eq_right (by linarith : x ≤ x + h), hpos]
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ β)
        (fun y : ℝ ↦ β * y ^ (β - 1)) hab
        (fun y hy ↦ (Real.continuousAt_rpow_const y β
          (Or.inl (ha_pos.trans_le hy.1).ne')).continuousWithinAt)
        (fun y hy ↦ Real.hasDerivAt_rpow_const (p := β) (Or.inl (ha_pos.trans hy.1).ne'))
      have hba_eq : b - a = |h| := by
        rcases le_total h 0 with hle | hge
        · rw [abs_of_nonpos hle]
          simp only [a, b, min_eq_right (by linarith : x + h ≤ x),
            max_eq_left (by linarith : x + h ≤ x)]
          ring
        · rw [abs_of_nonneg hge]
          simp only [a, b, min_eq_left (by linarith : x ≤ x + h),
            max_eq_right (by linarith : x ≤ x + h)]
          ring
      have hdiff_abs : |(x + h) ^ β - x ^ β| = b ^ β - a ^ β := by
        rcases le_total h 0 with hle | hge
        · have hle_p : (x + h) ^ β ≤ x ^ β := Real.rpow_le_rpow hxh_pos.le (by linarith) hβ₀.le
          rw [abs_of_nonpos (sub_nonpos.mpr hle_p)]
          simp only [a, b, min_eq_right (by linarith : x + h ≤ x),
            max_eq_left (by linarith : x + h ≤ x)]
          ring
        · have hle_p : x ^ β ≤ (x + h) ^ β := Real.rpow_le_rpow hx_pos.le (by linarith) hβ₀.le
          rw [abs_of_nonneg (sub_nonneg.mpr hle_p)]
          simp only [a, b, min_eq_left (by linarith : x ≤ x + h),
            max_eq_right (by linarith : x ≤ x + h)]
      have hslope : b ^ β - a ^ β = |h| * (β * ξ ^ (β - 1)) := by
        have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
        rw [eq_div_iff hba_ne] at hmvt
        rw [← hmvt, hba_eq]; ring
      have hx_sub_le_ξ : x - |h| ≤ ξ := by
        have h1 : x - |h| ≤ a := le_min (by linarith [abs_nonneg h]) (by linarith [neg_abs_le h])
        exact h1.trans hξ.1.le
      have hξ_pow : ξ ^ (β - 1) ≤ (x - |h|) ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos hx_sub_pos hx_sub_le_ξ (by linarith)
      rw [hdiff_abs, hslope, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ_pow hβ₀.le) (abs_nonneg h)
  have hexp_diff : Tendsto (fun x : ℝ ↦ Real.exp ((x + h) ^ β - x ^ β)) atTop (nhds 1) := by
    have hcomp := (Real.continuous_exp.tendsto 0).comp hdiff_tend
    simpa [Function.comp_def] using hcomp
  have hexp_neg : Tendsto (fun x : ℝ ↦ 2 * C * Real.exp (-x ^ β)) atTop (nhds 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_rpow_atTop hβ₀))).const_mul (2 * C)
    simpa using h1
  have hden_tend :
      Tendsto (fun x : ℝ ↦ Real.exp ((x + h) ^ β - x ^ β) + 2 * C * Real.exp (-x ^ β))
        atTop (nhds 1) := by
    simpa using hexp_diff.add hexp_neg
  have hquot :
      Tendsto (fun x : ℝ ↦ C / (Real.exp ((x + h) ^ β - x ^ β) + 2 * C * Real.exp (-x ^ β)))
        atTop (nhds C) := by
    have h1 := ((tendsto_const_nhds (x := C)).div hden_tend one_ne_zero)
    rw [div_one] at h1
    exact h1
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (-h)] with x hx
  have hxh_pos : 0 < x + h := by linarith
  rw [flatBarrier_of_pos hxh_pos, mul_div_cancel₀ C hκ.ne',
    show 2 * κ * (C / κ) = 2 * C by field_simp [hκ.ne']]
  have hexp_pos : Real.exp (x ^ β) ≠ 0 := (Real.exp_pos _).ne'
  have hden1 : Real.exp ((x + h) ^ β) + 2 * C ≠ 0 := by positivity
  have hden2 : Real.exp ((x + h) ^ β - x ^ β) + 2 * C * Real.exp (-x ^ β) ≠ 0 := by positivity
  rw [Real.exp_sub, Real.exp_neg]
  field_simp [hexp_pos, hden1, hden2]

end Papers.arxiv_2412_06505.AlgLower
end
