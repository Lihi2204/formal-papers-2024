module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.Model
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Papers.arxiv_2406_10319.AsymptoticHelpers
import Papers.arxiv_2406_10319.ExpectedCountBounds
import Papers.arxiv_2406_10319.MatchingBounds
import Papers.arxiv_2406_10319.UniformSpacings
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Partial Stable Matching Lower-Tail Bound (Theorem 2)

Formalizes the super-polynomial lower size-threshold theorem for the stable partial matching size
`L_n = partialStableSize` (`\label{thm2}`, `arXiv:2406.10319`, Section 1.3, lines 565–605):

1. `partialStableSize_lowerTail_asymptotic`: for `p(n) ≫ 1/n` and `γ > 2`,
   `P(L_n ≥ n - γ log(np) / p) ≥ 1 - n^{-(1 + o(1))(γ^2 - 2γ) log(np)}`.
2. `partialStableSize_lowerTail_superPoly`, `partialStableSize_lowerTail_tendsto_one`:
   `n^K * P(L_n ≤ n - γ log(np) / p) → 0` for every `K : ℝ` and `P(L_n ≥ n - γ log(np) / p) → 1`.
3. `partialStableSize_unmatched_littleO`: `(γ log(np) / p) / n → 0` (`o(n)` unmatched agents).
4. `HasConstrainedModelLaw` distribution transfers to arbitrary probability spaces.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal

/-! ### 1. Elementary Helpers -/

private lemma tendsto_log_div_id :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hbound : ∀ᶠ x : ℝ in atTop,
      0 ≤ Real.log x / x ∧ Real.log x / x ≤ 2 / Real.sqrt x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    refine ⟨div_nonneg (Real.log_nonneg hx) hx_pos.le, ?_⟩
    have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      nth_rw 1 [← Real.sq_sqrt hx_pos.le, Real.log_pow]
      ring
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      rw [hlog_eq]
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    calc Real.log x / x
        ≤ (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by
          rw [Real.mul_self_sqrt hx_pos.le]
          exact div_le_div_of_nonneg_right hlog_le hx_pos.le
      _ = 2 / Real.sqrt x := by field_simp [hs_pos.ne']
  have htop : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma log_div_antitoneOn_Ici :
    AntitoneOn (fun x : ℝ ↦ Real.log x / x) (Set.Ici (Real.exp 1)) := by
  have hderiv : ∀ x : ℝ, Real.exp 1 < x →
      HasDerivAt (fun t : ℝ ↦ Real.log t / t) ((1 - Real.log x) / x ^ 2) x := by
    intro x hx
    have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
    refine ((Real.hasDerivAt_log hx_pos.ne').div (hasDerivAt_id' x) hx_pos.ne').congr_deriv ?_
    field_simp [hx_pos.ne']
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log x / x) (Set.Ici (Real.exp 1)) := by
    intro x hx
    have hx_ne : x ≠ 0 := ((Real.exp_pos 1).trans_le hx).ne'
    exact (Real.continuousAt_log hx_ne).div continuousAt_id hx_ne |>.continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) hcont (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ici] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    rw [(hderiv x hx).deriv]
    have h1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx.le
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)

private lemma expectedCompleteStableCount_zero_le (p : unitInterval) :
    expectedCompleteStableCount 0 p ≤ 1 := by
  rw [expectedCompleteStableCount_def]
  calc ∫ z, (completeStableCount (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ) ∂(constrainedModelLaw 0 p)
      ≤ ∫ _z, (1 : ℝ) ∂(constrainedModelLaw 0 p) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ Nat.cast_nonneg _)
          (integrable_const _) (.of_forall fun z ↦ ?_)
        have hcard : completeStableCount (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) ≤ 1 := by
          rw [completeStableCount_def]
          refine (Finset.card_le_card (t := {∅}) fun M _ ↦ ?_).trans_eq (Finset.card_singleton _)
          rw [Finset.mem_singleton]
          ext e
          exact Fin.elim0 e.1
        dsimp only
        exact_mod_cast hcard
    _ = 1 := by simp

/-! ### 2. Theorem 2: High-Probability Lower Bound on `partialStableSize` -/

private theorem partialStableSize_lowerTail_core {γ : ℝ} (hγ : 2 < γ) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop,
      (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ) ≤
          (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)} ≤
        ((n : ℝ) + 1) * Real.exp 2 * (n : ℝ) * (1 + Real.log n) *
          (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) := by
  let jStar : ℕ → ℝ := fun n ↦ γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)
  have hlog_np_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) * (p n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hp
  have hγlog_top : Tendsto (fun n : ℕ ↦ γ * Real.log ((n : ℝ) * (p n : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) hlog_np_top
  filter_upwards [eventually_ge_atTop 2, hp.eventually_ge_atTop (Real.exp 1),
    hγlog_top.eventually_ge_atTop (Real.exp 1)] with n hn2 hnp_e hγlog_e
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnp_pos : 0 < (n : ℝ) * (p n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hnp_e
  have hp_pos : 0 < (p n : ℝ) := by
    by_contra hp0
    have : (n : ℝ) * (p n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le (not_lt.mp hp0)
    linarith
  have hjStar_pos : 0 < jStar n :=
    div_pos (lt_of_lt_of_le (Real.exp_pos 1) hγlog_e) hp_pos
  have hlog_np_ge1 : 1 ≤ Real.log ((n : ℝ) * (p n : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hnp_e
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun ℓ ↦ (ℓ : ℝ) ≤ (n : ℝ) - jStar n
  have hsub : {z : ModelSpace n |
      (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) : ℝ) ≤ (n : ℝ) - jStar n} ⊆
      ⋃ ℓ ∈ S, {z : ModelSpace n |
        partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) = ℓ} := by
    intro z hz
    have hle_n : partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) ≤ n := partialStableSize_le _ _ _
    exact Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_n), hz⟩) rfl
  have hsum_le : (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) : ℝ) ≤ (n : ℝ) - jStar n} ≤
      ∑ ℓ ∈ S, (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) = ℓ} :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le S _)
  have hlog_sq_ge : Real.log n * Real.log ((n : ℝ) * (p n : ℝ)) ≤
      (Real.log ((n : ℝ) * (p n : ℝ))) ^ 2 / (p n : ℝ) := by
    have hnp_le_n : (n : ℝ) * (p n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_right hn_pos.le (p n).2.2
    have hanti := log_div_antitoneOn_Ici hnp_e (hnp_e.trans hnp_le_n) hnp_le_n
    have hmul := mul_le_mul_of_nonneg_right hanti
      (mul_nonneg hn_pos.le (by linarith : 0 ≤ Real.log ((n : ℝ) * (p n : ℝ))))
    have hlhs : Real.log n / (n : ℝ) * ((n : ℝ) * Real.log ((n : ℝ) * (p n : ℝ))) =
        Real.log n * Real.log ((n : ℝ) * (p n : ℝ)) := by field_simp [hn_pos.ne']
    have hrhs : Real.log ((n : ℝ) * (p n : ℝ)) / ((n : ℝ) * (p n : ℝ)) *
        ((n : ℝ) * Real.log ((n : ℝ) * (p n : ℝ))) =
        (Real.log ((n : ℝ) * (p n : ℝ))) ^ 2 / (p n : ℝ) := by
      field_simp [hn_pos.ne', hp_pos.ne']
    linarith
  have hterm_le : ∀ ℓ ∈ S,
      (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) = ℓ} ≤
        Real.exp 2 * (n : ℝ) * (1 + Real.log n) *
          (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) := by
    intro ℓ hℓS
    have hℓ_mem := Finset.mem_filter.mp hℓS
    have hℓn : ℓ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ_mem.1)
    have hℓ_ub : (ℓ : ℝ) ≤ (n : ℝ) - jStar n := hℓ_mem.2
    set j : ℕ := n - ℓ
    have hj_eq : (j : ℝ) = (n : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓn
    have hj_ge_star : jStar n ≤ (j : ℝ) := by linarith
    have hj1 : 1 ≤ j := by
      have : (0 : ℝ) < (j : ℝ) := hjStar_pos.trans_le hj_ge_star
      exact_mod_cast this
    have hj_le_n : j ≤ n := Nat.sub_le n ℓ
    have hbound := prob_partialStableSize_eq_le_expectedComplete hℓn (p n)
    have hexp_E : expectedCompleteStableCount ℓ (p n) ≤
        Real.exp 2 * (n : ℝ) * (1 + Real.log n) := by
      have hmono := expectedCompleteStableCount_mono ℓ (show p n ≤ 1 from unitInterval.le_one _)
      rcases eq_or_lt_of_le (Nat.zero_le ℓ) with rfl | hℓ_pos
      · refine hmono.trans ((expectedCompleteStableCount_zero_le 1).trans ?_)
        have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h3 : 0 ≤ Real.log n := Real.log_nonneg h2
        calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
          _ ≤ Real.exp 2 * (n : ℝ) * (1 + Real.log n) := by gcongr; linarith
      · refine hmono.trans ((expectedCompleteStableCount_one_le hℓ_pos).trans ?_)
        have hℓ_r : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓn
        have hlog_le : Real.log ℓ ≤ Real.log n := Real.log_le_log (by positivity) hℓ_r
        have h1 : 0 ≤ 1 + Real.log ℓ := by
          have : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hℓ_pos)
          linarith
        gcongr
    have hpow_1p : (1 - (p n : ℝ)) ^ ((n - ℓ) ^ 2) ≤
        Real.exp (-((j : ℝ) ^ 2 * (p n : ℝ))) := by
      have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
      calc (1 - (p n : ℝ)) ^ (j ^ 2)
          ≤ (Real.exp (-(p n : ℝ))) ^ (j ^ 2) :=
            pow_le_pow_left₀ h1p_nn (Real.one_sub_le_exp_neg _) _
        _ = Real.exp (-((j : ℝ) ^ 2 * (p n : ℝ))) := by
            rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have hch_le : (n.choose ℓ : ℝ) ^ 2 ≤
        Real.exp (2 * (j : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (j : ℝ))) := by
      rw [← Nat.choose_symm hℓn]
      have hch := choose_le_exp_mul_log hj1 hj_le_n
      calc ((n.choose j : ℝ)) ^ 2
          ≤ (Real.exp ((j : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (j : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hch 2
        _ = Real.exp (2 * (j : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (j : ℝ))) := by
            rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    let g : ℝ → ℝ := fun x ↦ -(x ^ 2 * (p n : ℝ)) + 2 * x * (1 + Real.log n - Real.log x)
    have hf_eq_g : ∀ x : ℝ, 0 < x →
        -(x ^ 2 * (p n : ℝ)) + 2 * x * Real.log (Real.exp 1 * (n : ℝ) / x) = g x := by
      intro x hx
      rw [Real.log_div (mul_pos (Real.exp_pos 1) hn_pos).ne' hx.ne',
        Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp]
    have hg_anti : AntitoneOn g (Set.Icc (jStar n) (n : ℝ)) := by
      have hderiv : ∀ x : ℝ, 0 < x →
          HasDerivAt g (-2 * x * (p n : ℝ) + 2 * (Real.log n - Real.log x)) x := by
        intro x hx
        have hd1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 * (p n : ℝ))) (-2 * x * (p n : ℝ)) x := by
          convert ((hasDerivAt_pow 2 x).mul_const (p n : ℝ)).neg using 1; ring
        have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + Real.log n - Real.log t) (-x⁻¹) x := by
          simpa using (hasDerivAt_const x (1 + Real.log n)).fun_sub (Real.hasDerivAt_log hx.ne')
        have hd3 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
          simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
        have hd23 := hd3.mul hd2
        refine (hd1.add hd23).congr_deriv ?_
        have hmul_inv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
        calc -2 * x * (p n : ℝ) + (2 * (1 + Real.log n - Real.log x) + 2 * x * -x⁻¹)
            = -2 * x * (p n : ℝ) + 2 * (1 + Real.log n - Real.log x) - 2 * (x * x⁻¹) := by ring
          _ = -2 * x * (p n : ℝ) + 2 * (Real.log n - Real.log x) := by rw [hmul_inv]; ring
      have hcont : ContinuousOn g (Set.Icc (jStar n) (n : ℝ)) := fun x hx ↦
        (hderiv x (hjStar_pos.trans_le hx.1)).continuousAt.continuousWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        exact (hderiv x (hjStar_pos.trans hx.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hx_pos : 0 < x := hjStar_pos.trans hx.1
        rw [(hderiv x hx_pos).deriv]
        have h1 : -2 * x * (p n : ℝ) ≤ -2 * γ * Real.log ((n : ℝ) * (p n : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hx.1.le (p n).2.1
          have hxp : jStar n * (p n : ℝ) = γ * Real.log ((n : ℝ) * (p n : ℝ)) := by
            dsimp only [jStar]; field_simp [hp_pos.ne']
          linarith
        have h2 : Real.log n - Real.log x ≤ Real.log ((n : ℝ) * (p n : ℝ)) := by
          rw [← Real.log_div hn_pos.ne' hx_pos.ne']
          refine Real.log_le_log (div_pos hn_pos hx_pos) ?_
          have hdiv1 : (n : ℝ) / x ≤ (n : ℝ) / jStar n :=
            div_le_div_of_nonneg_left hn_pos.le hjStar_pos hx.1.le
          have hdiv2 : (n : ℝ) / jStar n ≤ (n : ℝ) * (p n : ℝ) := by
            dsimp only [jStar]
            rw [div_div_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos 1) hγlog_e)]
            have h1e : (1 : ℝ) ≤ γ * Real.log ((n : ℝ) * (p n : ℝ)) :=
              (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ Real.exp 1).trans hγlog_e
            exact le_mul_of_one_le_right (mul_nonneg hn_pos.le hp_pos.le) h1e
          exact hdiv1.trans hdiv2
        have hγ_ge0 : 0 ≤ Real.log ((n : ℝ) * (p n : ℝ)) := by linarith
        have h2γ : 2 * Real.log ((n : ℝ) * (p n : ℝ)) ≤ γ * Real.log ((n : ℝ) * (p n : ℝ)) := by
          nlinarith
        linarith
    have hj_mem : (j : ℝ) ∈ Set.Icc (jStar n) (n : ℝ) := ⟨hj_ge_star, by exact_mod_cast hj_le_n⟩
    have hjStar_mem : jStar n ∈ Set.Icc (jStar n) (n : ℝ) := ⟨le_rfl, hj_ge_star.trans hj_mem.2⟩
    have hg_le_star : g (j : ℝ) ≤ g (jStar n) := hg_anti hjStar_mem hj_mem hj_ge_star
    have hg_star_le : g (jStar n) ≤
        -((γ ^ 2 - 2 * γ) * ((Real.log ((n : ℝ) * (p n : ℝ))) ^ 2 / (p n : ℝ))) := by
      rw [← hf_eq_g (jStar n) hjStar_pos]
      have harg_le : Real.exp 1 * (n : ℝ) / jStar n ≤ (n : ℝ) * (p n : ℝ) := by
        dsimp only [jStar]
        rw [div_div_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos 1) hγlog_e)]
        calc Real.exp 1 * (n : ℝ) * (p n : ℝ) = ((n : ℝ) * (p n : ℝ)) * Real.exp 1 := by ring
          _ ≤ (n : ℝ) * (p n : ℝ) * (γ * Real.log ((n : ℝ) * (p n : ℝ))) :=
              mul_le_mul_of_nonneg_left hγlog_e (mul_nonneg hn_pos.le hp_pos.le)
      have hlog_le : Real.log (Real.exp 1 * (n : ℝ) / jStar n) ≤
          Real.log ((n : ℝ) * (p n : ℝ)) :=
        Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) hn_pos) hjStar_pos) harg_le
      have hmul : 2 * jStar n * Real.log (Real.exp 1 * (n : ℝ) / jStar n) ≤
          2 * jStar n * Real.log ((n : ℝ) * (p n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have heq_rhs : -(jStar n ^ 2 * (p n : ℝ)) + 2 * jStar n * Real.log ((n : ℝ) * (p n : ℝ)) =
          -((γ ^ 2 - 2 * γ) * ((Real.log ((n : ℝ) * (p n : ℝ))) ^ 2 / (p n : ℝ))) := by
        dsimp only [jStar]; field_simp [hp_pos.ne']; ring
      linarith
    have hcomb_exp :
        -((j : ℝ) ^ 2 * (p n : ℝ)) + 2 * (j : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (j : ℝ)) ≤
          -((γ ^ 2 - 2 * γ) * Real.log n * Real.log ((n : ℝ) * (p n : ℝ))) := by
      rw [hf_eq_g (j : ℝ) (by positivity)]
      have hγ2_pos : 0 ≤ γ ^ 2 - 2 * γ := by nlinarith
      have hmul_div :
          (γ ^ 2 - 2 * γ) * Real.log n * Real.log ((n : ℝ) * (p n : ℝ)) ≤
            (γ ^ 2 - 2 * γ) * ((Real.log ((n : ℝ) * (p n : ℝ))) ^ 2 / (p n : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hlog_sq_ge hγ2_pos
      linarith [hg_le_star, hg_star_le]
    have hexp_le_rpow :
        (1 - (p n : ℝ)) ^ ((n - ℓ) ^ 2) * (n.choose ℓ : ℝ) ^ 2 ≤
          (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) := by
      have hexp_bd := (mul_le_mul hpow_1p hch_le (sq_nonneg _) (Real.exp_pos _).le).trans_eq
        (Real.exp_add _ _).symm
      rw [Real.rpow_def_of_pos hn_pos]
      refine hexp_bd.trans (Real.exp_le_exp.mpr ?_)
      linarith [show Real.log n * -((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ))) =
        -((γ ^ 2 - 2 * γ) * Real.log n * Real.log ((n : ℝ) * (p n : ℝ))) by ring]
    calc (constrainedModelLaw n (p n)).real {z : ModelSpace n |
          partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) = ℓ}
        ≤ (1 - (p n : ℝ)) ^ ((n - ℓ) ^ 2) * (n.choose ℓ : ℝ) ^ 2 *
            expectedCompleteStableCount ℓ (p n) := hbound
      _ ≤ (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) *
            (Real.exp 2 * (n : ℝ) * (1 + Real.log n)) :=
          mul_le_mul hexp_le_rpow hexp_E (expectedCompleteStableCount_nonneg _ _)
            (Real.rpow_nonneg hn_pos.le _)
      _ = Real.exp 2 * (n : ℝ) * (1 + Real.log n) *
            (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) := by ring
  calc (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ) ≤ (n : ℝ) - jStar n}
      ≤ ∑ ℓ ∈ S, (constrainedModelLaw n (p n)).real {z : ModelSpace n |
          partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) = ℓ} := hsum_le
    _ ≤ ∑ _ℓ ∈ S, Real.exp 2 * (n : ℝ) * (1 + Real.log n) *
          (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) :=
        Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) * (Real.exp 2 * (n : ℝ) * (1 + Real.log n) *
          (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * (Real.exp 2 * (n : ℝ) * (1 + Real.log n) *
          (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ))))) := by
        have hSc : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
        exact mul_le_mul_of_nonneg_right hSc (by positivity)
    _ = ((n : ℝ) + 1) * Real.exp 2 * (n : ℝ) * (1 + Real.log n) *
          (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) := by ring

/-- **Theorem 2** (`\label{thm2}`, asymptotic form): for `p(n) ≫ 1/n` and `γ > 2`,
`P(L_n ≥ n - γ log(np) / p) ≥ 1 - n^{-(1 + o(1))(γ^2 - 2γ) log(np)}`. -/
theorem partialStableSize_lowerTail_asymptotic {γ : ℝ} (hγ : 2 < γ) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        1 - (n : ℝ) ^ (-((1 + o n) * (γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) ≤
          (constrainedModelLaw n (p n)).real {z : ModelSpace n |
            (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
              (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
                (Function.curry z.2.2) : ℝ)} := by
  let M : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * Real.exp 2 * (n : ℝ) * (1 + Real.log n)
  let o : ℕ → ℝ := fun n ↦
    -(Real.log (M n) / ((γ ^ 2 - 2 * γ) * Real.log n * Real.log ((n : ℝ) * (p n : ℝ))))
  have hlog_n_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_np_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) * (p n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hp
  have hγ2_pos : 0 < γ ^ 2 - 2 * γ := by nlinarith
  have ho_tend : Tendsto o atTop (𝓝 0) := by
    have hbd : ∀ᶠ n : ℕ in atTop,
        0 ≤ -o n ∧ -o n ≤ (3 * Real.log n + 4) /
          ((γ ^ 2 - 2 * γ) * Real.log n * Real.log ((n : ℝ) * (p n : ℝ))) := by
      filter_upwards [eventually_ge_atTop 3, hlog_n_top.eventually_ge_atTop 1,
        hlog_np_top.eventually_ge_atTop 1] with n hn3 hln1 hlnp1
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hM_ge1 : 1 ≤ M n := by
        dsimp only [M]
        have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        have hl1 : (1 : ℝ) ≤ 1 + Real.log n := by linarith
        have hn2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
          _ ≤ ((n : ℝ) + 1) * Real.exp 2 * (n : ℝ) * (1 + Real.log n) := by gcongr
      have hden_pos : 0 < (γ ^ 2 - 2 * γ) * Real.log n * Real.log ((n : ℝ) * (p n : ℝ)) := by
        positivity
      have hM_le : M n ≤ Real.exp (3 * Real.log n + 4) := by
        dsimp only [M]
        have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
        have h1l_le : 1 + Real.log n ≤ 2 * (n : ℝ) := by
          have hll := Real.log_le_sub_one_of_pos hn_pos
          linarith
        have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
          have he1 := Real.exp_one_gt_d9
          have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith
        have hexp_eq : Real.exp (3 * Real.log n + 4) = Real.exp 4 * (n : ℝ) ^ 3 := by
          rw [Real.exp_add, show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num,
            Real.exp_nat_mul, Real.exp_log hn_pos, mul_comm]
        have he4_eq : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
          rw [← Real.exp_add]; norm_num
        rw [hexp_eq, he4_eq]
        calc ((n : ℝ) + 1) * Real.exp 2 * (n : ℝ) * (1 + Real.log n)
            ≤ (2 * (n : ℝ)) * Real.exp 2 * (n : ℝ) * (2 * (n : ℝ)) := by gcongr
          _ = 4 * Real.exp 2 * (n : ℝ) ^ 3 := by ring
          _ ≤ Real.exp 2 * Real.exp 2 * (n : ℝ) ^ 3 := by
              gcongr
      refine ⟨?_, ?_⟩
      · dsimp only [o]; rw [neg_neg]
        exact div_nonneg (Real.log_nonneg hM_ge1) hden_pos.le
      · dsimp only [o]; rw [neg_neg]
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        calc Real.log (M n) ≤ Real.log (Real.exp (3 * Real.log n + 4)) :=
              Real.log_le_log (by linarith) hM_le
          _ = 3 * Real.log n + 4 := Real.log_exp _
    have htop : Tendsto (fun n : ℕ ↦ (3 * Real.log n + 4) /
        ((γ ^ 2 - 2 * γ) * Real.log n * Real.log ((n : ℝ) * (p n : ℝ)))) atTop (𝓝 0) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          (3 * Real.log n + 4) /
            ((γ ^ 2 - 2 * γ) * Real.log n * Real.log ((n : ℝ) * (p n : ℝ))) =
          ((3 + 4 * (Real.log n)⁻¹) / (γ ^ 2 - 2 * γ)) *
            (Real.log ((n : ℝ) * (p n : ℝ)))⁻¹ := by
        filter_upwards [hlog_n_top.eventually_ge_atTop 1] with n hln
        field_simp [(by linarith : Real.log n ≠ 0)]
      have h1 : Tendsto (fun n : ℕ ↦ (3 + 4 * (Real.log n)⁻¹) / (γ ^ 2 - 2 * γ)) atTop
          (𝓝 ((3 + 4 * 0) / (γ ^ 2 - 2 * γ))) :=
        (((tendsto_inv_atTop_zero.comp hlog_n_top).const_mul 4).const_add 3).div_const _
      have h2 : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) * (p n : ℝ)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hlog_np_top
      have h12 : Tendsto (fun n : ℕ ↦ ((3 + 4 * (Real.log n)⁻¹) / (γ ^ 2 - 2 * γ)) *
          (Real.log ((n : ℝ) * (p n : ℝ)))⁻¹) atTop (𝓝 0) := by
        simpa using h1.mul h2
      exact h12.congr' (EventuallyEq.symm heq)
    have hneg : Tendsto (fun n ↦ -o n) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
    simpa using hneg.neg
  refine ⟨o, ho_tend, ?_⟩
  filter_upwards [eventually_ge_atTop 3, hlog_n_top.eventually_ge_atTop 1,
    hlog_np_top.eventually_ge_atTop 1, partialStableSize_lowerTail_core hγ hp] with
    n hn3 hln1 hlnp1 hcore
  have _ := isProbabilityMeasure_constrainedModelLaw n (p n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hM_pos : 0 < M n := by
    dsimp only [M]
    have : 0 ≤ Real.log n := by linarith
    positivity
  have hmeas : MeasurableSet {z : ModelSpace n |
      (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)} :=
    measurableSet_le measurable_const
      ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_partialStableSize n))
  have hcompl_sub : {z : ModelSpace n |
      (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)}ᶜ ⊆
      {z : ModelSpace n |
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ) ≤
          (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)} := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz ⊢
    exact hz.le
  have hexp_eq : M n * (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) =
      (n : ℝ) ^ (-((1 + o n) * (γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) := by
    rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos, ← Real.exp_log hM_pos,
      ← Real.exp_add]
    congr 1
    dsimp only [o]
    field_simp [(by linarith : Real.log n ≠ 0), hγ2_pos.ne', (by linarith :
      Real.log ((n : ℝ) * (p n : ℝ)) ≠ 0)]
    ring
  have hcompl_le := (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans hcore
  change _ ≤ M n * _ at hcompl_le
  rw [hexp_eq] at hcompl_le
  have hcompl_eq : 1 - (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)} =
      (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
          (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ)}ᶜ := by
    rw [measureReal_compl hmeas, probReal_univ]
  linarith

/-- Transfer of `partialStableSize_lowerTail_asymptotic` to any sequence of probability spaces
satisfying `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_lowerTail_asymptotic {γ : ℝ} (hγ : 2 < γ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        1 - (n : ℝ) ^ (-((1 + o n) * (γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) ≤
          (P n).real {ω |
            (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
              (partialStableSize (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
                (fun i j ↦ A n i j ω) : ℝ)} := by
  obtain ⟨o, ho, hev⟩ := Papers.arxiv_2406_10319.partialStableSize_lowerTail_asymptotic hγ hp
  refine ⟨o, ho, hev.mono fun n hn ↦ ?_⟩
  have htr := (hmodel n).measureReal_partialStableSize_eq
    {k : ℕ | (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤ (k : ℝ)}
  exact htr.symm ▸ hn

/-- **Theorem 2** (`\label{thm2}`, super-polynomial decay): for `p(n) ≫ 1/n`, `γ > 2`, and every
`K : ℝ`, `n^K * P(L_n ≤ n - γ log(np) / p) → 0`. -/
theorem partialStableSize_lowerTail_superPoly {γ : ℝ} (hγ : 2 < γ) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ K * (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) : ℝ) ≤
        (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)}) atTop (𝓝 0) := by
  have hlog_n_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_np_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) * (p n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hp
  have hγ2_pos : 0 < γ ^ 2 - 2 * γ := by nlinarith
  have hbd : ∀ᶠ n : ℕ in atTop,
      0 ≤ (n : ℝ) ^ K * (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ) ≤
          (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)} ∧
      (n : ℝ) ^ K * (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ) ≤
          (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)} ≤
        (n : ℝ) ^ (-1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, hlog_n_top.eventually_ge_atTop 1,
      hlog_np_top.eventually_ge_atTop ((K + 8) / (γ ^ 2 - 2 * γ)),
      partialStableSize_lowerTail_core hγ hp] with n hn3 hln1 hlnp hcore
    have hn_pos : (0 : ℝ) < n := by positivity
    refine ⟨mul_nonneg (Real.rpow_nonneg hn_pos.le K) measureReal_nonneg, ?_⟩
    have hM_le : ((n : ℝ) + 1) * Real.exp 2 * (n : ℝ) * (1 + Real.log n) ≤
        Real.exp 4 * (n : ℝ) ^ 3 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have h1l_le : 1 + Real.log n ≤ 2 * (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hn_pos]
      have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
        have he1 := Real.exp_one_gt_d9
        have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      have he4_eq : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      rw [he4_eq]
      calc ((n : ℝ) + 1) * Real.exp 2 * (n : ℝ) * (1 + Real.log n)
          ≤ (2 * (n : ℝ)) * Real.exp 2 * (n : ℝ) * (2 * (n : ℝ)) := by gcongr
        _ = 4 * Real.exp 2 * (n : ℝ) ^ 3 := by ring
        _ ≤ Real.exp 2 * Real.exp 2 * (n : ℝ) ^ 3 := by gcongr
    have hexp4_le : Real.exp 4 ≤ (n : ℝ) ^ 4 := by
      calc Real.exp 4 ≤ Real.exp (4 * Real.log n) := Real.exp_le_exp.mpr (by linarith)
        _ = (n : ℝ) ^ 4 := by
            rw [show (4 : ℝ) * Real.log n = ((4 : ℕ) : ℝ) * Real.log n by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos]
    have hM_n7 : ((n : ℝ) + 1) * Real.exp 2 * (n : ℝ) * (1 + Real.log n) ≤ (n : ℝ) ^ (7 : ℝ) := by
      calc ((n : ℝ) + 1) * Real.exp 2 * (n : ℝ) * (1 + Real.log n)
          ≤ Real.exp 4 * (n : ℝ) ^ 3 := hM_le
        _ ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hexp4_le (by positivity)
        _ = (n : ℝ) ^ (7 : ℕ) := by ring
        _ = (n : ℝ) ^ (7 : ℝ) := by norm_cast
    have hE_ge : K + 8 ≤ (γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)) :=
      (div_le_iff₀' hγ2_pos).mp hlnp
    have hn1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc (n : ℝ) ^ K * (constrainedModelLaw n (p n)).real {z : ModelSpace n |
          (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ) ≤
            (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)}
        ≤ (n : ℝ) ^ K * (((n : ℝ) + 1) * Real.exp 2 * (n : ℝ) * (1 + Real.log n) *
            (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ))))) :=
          mul_le_mul_of_nonneg_left hcore (Real.rpow_nonneg hn_pos.le K)
      _ ≤ (n : ℝ) ^ K * ((n : ℝ) ^ (7 : ℝ) *
            (n : ℝ) ^ (-((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ))))) := by
          gcongr
      _ = (n : ℝ) ^ (K + 7 + -((γ ^ 2 - 2 * γ) * Real.log ((n : ℝ) * (p n : ℝ)))) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
      _ ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1_le (by linarith)
  have hinv_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)

/-- Transfer of `partialStableSize_lowerTail_superPoly` to any sequence of probability spaces
satisfying `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_lowerTail_superPoly {γ : ℝ} (hγ : 2 < γ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ K * (P n).real {ω |
      (partialStableSize (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
        (fun i j ↦ A n i j ω) : ℝ) ≤
        (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)}) atTop (𝓝 0) := by
  refine (Papers.arxiv_2406_10319.partialStableSize_lowerTail_superPoly hγ hp K).congr
    fun n ↦ ?_
  have htr := (hmodel n).measureReal_partialStableSize_eq
    {k : ℕ | (k : ℝ) ≤ (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)}
  exact congrArg ((n : ℝ) ^ K * ·) htr.symm

/-- **Theorem 2** (`\label{thm2}`, high-probability corollary): for `p(n) ≫ 1/n` and `γ > 2`,
`P(L_n ≥ n - γ log(np) / p) → 1`. -/
theorem partialStableSize_lowerTail_tendsto_one {γ : ℝ} (hγ : 2 < γ) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)}) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) : ℝ) ≤
        (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)}) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using partialStableSize_lowerTail_superPoly hγ hp 0
  have hbound : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) - (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ) ≤
          (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)} ≤
      (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
          (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ)} ∧
      (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
          (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ)} ≤ 1 := by
    refine .of_forall fun n ↦ ?_
    have _ := isProbabilityMeasure_constrainedModelLaw n (p n)
    have hmeas : MeasurableSet {z : ModelSpace n |
        (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
          (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ)} :=
      measurableSet_le measurable_const
        ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
          (measurable_partialStableSize n))
    refine ⟨?_, measureReal_le_one⟩
    have hcompl_sub : {z : ModelSpace n |
        (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
          (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ)}ᶜ ⊆
        {z : ModelSpace n |
          (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ) ≤
            (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)} := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz ⊢
      exact hz.le
    have h1 := measureReal_mono (μ := constrainedModelLaw n (p n)) hcompl_sub
    rw [measureReal_compl (μ := constrainedModelLaw n (p n)) hmeas, probReal_univ] at h1
    linarith
  have h1m : Tendsto (fun n ↦ (1 : ℝ) - (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) : ℝ) ≤
        (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)}) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1m tendsto_const_nhds
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Transfer of `partialStableSize_lowerTail_tendsto_one` to any sequence of probability spaces
satisfying `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_lowerTail_tendsto_one {γ : ℝ} (hγ : 2 < γ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ (P n).real {ω |
      (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤
        (partialStableSize (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
          (fun i j ↦ A n i j ω) : ℝ)}) atTop (𝓝 1) := by
  refine (Papers.arxiv_2406_10319.partialStableSize_lowerTail_tendsto_one hγ hp).congr
    fun n ↦ ?_
  have htr := (hmodel n).measureReal_partialStableSize_eq
    {k : ℕ | (n : ℝ) - γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) ≤ (k : ℝ)}
  exact htr.symm

/-- **Theorem 2** (`\label{thm2}`, `o(n)` unmatched bound): for `p(n) ≫ 1/n` and any `γ : ℝ`,
the deficit `(γ log(np) / p) / n → 0`. -/
theorem partialStableSize_unmatched_littleO (γ : ℝ) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (γ * Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ)) / (n : ℝ) =
        γ * (Real.log ((n : ℝ) * (p n : ℝ)) / ((n : ℝ) * (p n : ℝ))) := by
    filter_upwards [hp.eventually_ge_atTop 1] with n hnp
    have hnp_ne : (n : ℝ) * (p n : ℝ) ≠ 0 := by linarith
    have hp_ne : (p n : ℝ) ≠ 0 := fun h ↦ hnp_ne (by rw [h, mul_zero])
    have hn_ne : (n : ℝ) ≠ 0 := fun h ↦ hnp_ne (by rw [h, zero_mul])
    field_simp [hp_ne, hn_ne]
  have h12 : Tendsto (fun n : ℕ ↦
      γ * (Real.log ((n : ℝ) * (p n : ℝ)) / ((n : ℝ) * (p n : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_log_div_id.comp hp).const_mul γ
  exact h12.congr' (EventuallyEq.symm heq)

end Papers.arxiv_2406_10319
