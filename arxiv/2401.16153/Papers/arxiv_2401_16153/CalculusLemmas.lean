module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Karagulyan, "On the best constants
   in Khintchine type inequalities for martingales", arXiv:2401.16153,
   https://arxiv.org/abs/2401.16153, DOI: https://doi.org/10.1090/proc/17420. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Calculus and Convexity Lemmas for Shifted `L^p` Moments

This file proves the four calculus and convexity lemmas used to establish the sharp Khintchine
upper bound for martingales and Rademacher sums (`p > 3` and `p ≥ 1`):

1. Komorowski's monotonicity lemma (`lemma_L3_strictMonoOn`, `lemma_L3_monoOn`) for the signed
   power quotient `komorowskiU`.
2. Whittle's two-variable extremization lemma (`lemma_L4_le`, `lemma_L4_eq_iff`,
   `lemma_L4_le_of_three_le`) for the four-term Rademacher sum `whittleSum`.
3. The discrete-cube Rademacher extremization lemma (`lemma_L6_cube_le`, `lemma_L6_cube_eq_iff`,
   `lemma_L6_cube_le_of_three_le`) for `rademacherCubeMomentPow`.
4. Monotonicity of shifted `L^p` moments of centered random variables (`lemma_L8_lintegral_monoOn`,
   `lemma_L8_integral_monoOn`, `lemma_L8_integral_strictMonoOn`, and specializations to `(0, 1)`).

All results rely only on standard Lean axioms.

References: Karagulyan, *On the best constants in Khintchine type inequalities for martingales*,
arXiv:2401.16153, Section 3.
-/

namespace Papers.arxiv_2401_16153

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

/-! ### Private calculus helpers for `|s| ^ q` and `|s| ^ q * Real.sign s` -/

private lemma abs_rpow_eq_rpow_sub_one_mul_sign_mul {q : ℝ} (hq : 1 < q) (s : ℝ) :
    |s| ^ q = |s| ^ (q - 1) * Real.sign s * s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, abs_of_neg hs]
    have hpos : 0 < -s := neg_pos.mpr hs
    have hmul : (-s) ^ (q - 1) * (-s) = (-s) ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add hpos, Real.rpow_one]
    linarith
  · rw [abs_zero, Real.zero_rpow (by linarith : q ≠ 0)]
    simp
  · rw [Real.sign_of_pos hs, abs_of_pos hs, mul_one]
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [Real.rpow_add hs, Real.rpow_one]

private lemma abs_rpow_mul_sign_eq_rpow_sub_one_mul {q : ℝ} (hq : 1 < q) (s : ℝ) :
    |s| ^ q * Real.sign s = |s| ^ (q - 1) * s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, abs_of_neg hs]
    have hpos : 0 < -s := neg_pos.mpr hs
    have hmul : (-s) ^ (q - 1) * (-s) = (-s) ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add hpos, Real.rpow_one]
    linarith
  · simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · rw [Real.sign_of_pos hs, abs_of_pos hs, mul_one]
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [Real.rpow_add hs, Real.rpow_one]

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * |x| ^ (q - 1) * Real.sign x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ q) (q * (-x) ^ (q - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (x := -x) (p := q) (Or.inl (neg_ne_zero.mpr hx.ne))).comp x
        (hasDerivAt_neg x)
    have heq : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 x] (fun s : ℝ ↦ (-s) ^ q) := by
      filter_upwards [Iio_mem_nhds hx] with s hs
      rw [abs_of_neg hs]
    rw [abs_of_neg hx, Real.sign_of_neg hx]
    exact h1.congr_of_eventuallyEq heq
  · rw [Real.sign_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| ^ (q - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      have h0 : |(0 : ℝ)| ^ (q - 1) = 0 := by rw [abs_zero, Real.zero_rpow (by linarith)]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by rw [h0])
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have habs : 0 < |t| := abs_pos.mpr ht
    rw [zero_add, abs_zero, Real.zero_rpow (by linarith), sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg habs.le _)]
    have hpow : |t| ^ q = |t| * |t| ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add habs, Real.rpow_one]
    rw [hpow, inv_mul_cancel_left₀ habs.ne']
  · have h1 : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * x ^ (q - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have heq : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 x] (fun s : ℝ ↦ s ^ q) := by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      rw [abs_of_pos hs]
    rw [abs_of_pos hx, Real.sign_of_pos hx, mul_one]
    exact h1.congr_of_eventuallyEq heq

private lemma hasDerivAt_abs_rpow_mul_sign {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q * Real.sign s) (q * |x| ^ (q - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcomp : HasDerivAt (fun s : ℝ ↦ -((-s) ^ q)) (-(q * (-x) ^ (q - 1) * (-1))) x :=
      ((Real.hasDerivAt_rpow_const (x := -x) (p := q) (Or.inl (neg_ne_zero.mpr hx.ne))).comp x
        (hasDerivAt_neg x)).neg
    have h1 : HasDerivAt (fun s : ℝ ↦ -((-s) ^ q)) (q * (-x) ^ (q - 1)) x :=
      hcomp.congr_deriv (by ring)
    have heq : (fun s : ℝ ↦ |s| ^ q * Real.sign s) =ᶠ[𝓝 x] (fun s : ℝ ↦ -((-s) ^ q)) := by
      filter_upwards [Iio_mem_nhds hx] with s hs
      rw [abs_of_neg hs, Real.sign_of_neg hs, mul_neg_one]
    rw [abs_of_neg hx]
    exact h1.congr_of_eventuallyEq heq
  · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| ^ (q - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      have h0 : |(0 : ℝ)| ^ (q - 1) = 0 := by rw [abs_zero, Real.zero_rpow (by linarith)]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by rw [h0])
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have habs : 0 < |t| := abs_pos.mpr ht
    have hsign_abs : |Real.sign t| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero t ht with h | h <;> simp [h]
    rw [zero_add, Real.sign_zero, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_mul, abs_of_nonneg (Real.rpow_nonneg habs.le _), hsign_abs, mul_one]
    have hpow : |t| ^ q = |t| * |t| ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add habs, Real.rpow_one]
    rw [hpow, inv_mul_cancel_left₀ habs.ne']
  · have h1 : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * x ^ (q - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have heq : (fun s : ℝ ↦ |s| ^ q * Real.sign s) =ᶠ[𝓝 x] (fun s : ℝ ↦ s ^ q) := by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      rw [abs_of_pos hs, Real.sign_of_pos hs, mul_one]
    rw [abs_of_pos hx]
    exact h1.congr_of_eventuallyEq heq

private lemma strictMono_abs_rpow_mul_sign {r : ℝ} (hr : 0 < r) :
    StrictMono (fun s : ℝ ↦ |s| ^ r * Real.sign s) := by
  intro a b hab
  dsimp only
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [abs_of_neg ha, Real.sign_of_neg ha, abs_of_neg hb, Real.sign_of_neg hb]
      have hlt : (-b) ^ r < (-a) ^ r := Real.rpow_lt_rpow (by linarith) (by linarith) hr
      linarith
    · rw [abs_of_neg ha, Real.sign_of_neg ha, Real.sign_zero, mul_zero]
      have hpos : 0 < (-a) ^ r := Real.rpow_pos_of_pos (by linarith) r
      linarith
    · rw [abs_of_neg ha, Real.sign_of_neg ha, abs_of_pos hb, Real.sign_of_pos hb]
      have h1 : 0 < (-a) ^ r := Real.rpow_pos_of_pos (by linarith) r
      have h2 : 0 < b ^ r := Real.rpow_pos_of_pos hb r
      linarith
  · rw [Real.sign_zero, mul_zero, abs_of_pos hab, Real.sign_of_pos hab, mul_one]
    exact Real.rpow_pos_of_pos hab r
  · have hb : 0 < b := lt_trans ha hab
    rw [abs_of_pos ha, Real.sign_of_pos ha, abs_of_pos hb, Real.sign_of_pos hb, mul_one, mul_one]
    exact Real.rpow_lt_rpow ha.le hab hr

private lemma continuous_finset_sum' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

public section

/-! ### Komorowski's monotonicity lemma -/

/-- The signed power quotient function appearing in Komorowski's monotonicity lemma:
`u(t) = (|t + ξ|^(p - 1) * sign(t + ξ) + |t - ξ|^(p - 1) * sign(t - ξ)) / t`. -/
noncomputable def komorowskiU (p ξ t : ℝ) : ℝ :=
  (|t + ξ| ^ (p - 1) * Real.sign (t + ξ) + |t - ξ| ^ (p - 1) * Real.sign (t - ξ)) / t

/-- Unfolding identity for `komorowskiU`. -/
lemma komorowskiU_def (p ξ t : ℝ) :
    komorowskiU p ξ t =
      (|t + ξ| ^ (p - 1) * Real.sign (t + ξ) + |t - ξ| ^ (p - 1) * Real.sign (t - ξ)) / t := by
  rfl

private noncomputable def komorowskiNum (p ξ t : ℝ) : ℝ :=
  |t + ξ| ^ (p - 2) * ((p - 2) * t - ξ) + |t - ξ| ^ (p - 2) * ((p - 2) * t + ξ)

private lemma hasDerivAt_komorowskiNum {p ξ : ℝ} (hp : 3 < p) (t : ℝ) :
    HasDerivAt (komorowskiNum p ξ)
      (t * (p - 1) * (p - 2) *
        (|t + ξ| ^ (p - 3) * Real.sign (t + ξ) + |t - ξ| ^ (p - 3) * Real.sign (t - ξ))) t := by
  have hp2 : 1 < p - 2 := by linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ |s + ξ| ^ (p - 2))
      ((p - 2) * |t + ξ| ^ (p - 3) * Real.sign (t + ξ)) t := by
    have hd := (hasDerivAt_abs_rpow hp2 (t + ξ)).comp t ((hasDerivAt_id' t).add_const ξ)
    exact hd.congr_deriv (by rw [mul_one, show p - 2 - 1 = p - 3 by ring])
  have h2 : HasDerivAt (fun s : ℝ ↦ (p - 2) * s - ξ) (p - 2) t :=
    (((hasDerivAt_id' t).const_mul (p - 2)).sub_const ξ).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ ↦ |s - ξ| ^ (p - 2))
      ((p - 2) * |t - ξ| ^ (p - 3) * Real.sign (t - ξ)) t := by
    have hd := (hasDerivAt_abs_rpow hp2 (t - ξ)).comp t ((hasDerivAt_id' t).sub_const ξ)
    exact hd.congr_deriv (by rw [mul_one, show p - 2 - 1 = p - 3 by ring])
  have h4 : HasDerivAt (fun s : ℝ ↦ (p - 2) * s + ξ) (p - 2) t :=
    (((hasDerivAt_id' t).const_mul (p - 2)).add_const ξ).congr_deriv (by ring)
  have hsum : HasDerivAt (komorowskiNum p ξ) _ t := (h1.mul h2).add (h3.mul h4)
  refine hsum.congr_deriv ?_
  have hab1 : |t + ξ| ^ (p - 2) = |t + ξ| ^ (p - 3) * Real.sign (t + ξ) * (t + ξ) := by
    simpa [show p - 2 - 1 = p - 3 by ring] using
      abs_rpow_eq_rpow_sub_one_mul_sign_mul hp2 (t + ξ)
  have hab2 : |t - ξ| ^ (p - 2) = |t - ξ| ^ (p - 3) * Real.sign (t - ξ) * (t - ξ) := by
    simpa [show p - 2 - 1 = p - 3 by ring] using
      abs_rpow_eq_rpow_sub_one_mul_sign_mul hp2 (t - ξ)
  rw [hab1, hab2]
  ring

private lemma komorowskiNum_pos {p ξ t : ℝ} (hp : 3 < p) (hξ : 0 ≤ ξ) (ht : 0 < t) :
    0 < komorowskiNum p ξ t := by
  have hcont : ContinuousOn (komorowskiNum p ξ) (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_komorowskiNum hp s).continuousAt)
      |>.continuousOn
  have hmono : StrictMonoOn (komorowskiNum p ξ) (Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s ↦
        s * (p - 1) * (p - 2) *
          (|s + ξ| ^ (p - 3) * Real.sign (s + ξ) + |s - ξ| ^ (p - 3) * Real.sign (s - ξ)))
      (convex_Ici 0) hcont ?_ ?_
    · intro s _
      exact (hasDerivAt_komorowskiNum hp s).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 < s := hs
      have h1 : 0 < s * (p - 1) * (p - 2) :=
        mul_pos (mul_pos hs0 (by linarith)) (by linarith)
      have hsξ : 0 < s + ξ := add_pos_of_pos_of_nonneg hs0 hξ
      have h2 : 0 < |s + ξ| ^ (p - 3) * Real.sign (s + ξ) +
          |s - ξ| ^ (p - 3) * Real.sign (s - ξ) := by
        rw [abs_of_pos hsξ, Real.sign_of_pos hsξ, mul_one]
        rcases le_or_gt 0 (s - ξ) with hsm | hsm
        · have hnn : 0 ≤ |s - ξ| ^ (p - 3) * Real.sign (s - ξ) := by
            rcases hsm.eq_or_lt with heq | hpos
            · simp [← heq]
            · exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                (by rw [Real.sign_of_pos hpos]; norm_num)
          linarith [Real.rpow_pos_of_pos hsξ (p - 3)]
        · rw [abs_of_neg hsm, Real.sign_of_neg hsm, mul_neg_one]
          have hlt : -(s - ξ) < s + ξ := by linarith
          have hrp := Real.rpow_lt_rpow (by linarith) hlt (show 0 < p - 3 by linarith)
          linarith
      exact mul_pos h1 h2
  have h0 : komorowskiNum p ξ 0 = 0 := by
    unfold komorowskiNum
    simp [abs_neg]
  simpa [h0] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht

private lemma hasDerivAt_komorowskiU {p ξ t : ℝ} (hp : 3 < p) (ht : t ≠ 0) :
    HasDerivAt (komorowskiU p ξ) (komorowskiNum p ξ t / t ^ 2) t := by
  have hp1 : 1 < p - 1 := by linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ |s + ξ| ^ (p - 1) * Real.sign (s + ξ))
      ((p - 1) * |t + ξ| ^ (p - 2)) t := by
    have hd := (hasDerivAt_abs_rpow_mul_sign hp1 (t + ξ)).comp t ((hasDerivAt_id' t).add_const ξ)
    exact hd.congr_deriv (by rw [mul_one, show p - 1 - 1 = p - 2 by ring])
  have h2 : HasDerivAt (fun s : ℝ ↦ |s - ξ| ^ (p - 1) * Real.sign (s - ξ))
      ((p - 1) * |t - ξ| ^ (p - 2)) t := by
    have hd := (hasDerivAt_abs_rpow_mul_sign hp1 (t - ξ)).comp t ((hasDerivAt_id' t).sub_const ξ)
    exact hd.congr_deriv (by rw [mul_one, show p - 1 - 1 = p - 2 by ring])
  have hq : HasDerivAt (komorowskiU p ξ) _ t := (h1.add h2).div (hasDerivAt_id' t) ht
  refine hq.congr_deriv ?_
  unfold komorowskiNum
  simp only [Pi.add_apply]
  have hab1 : |t + ξ| ^ (p - 1) * Real.sign (t + ξ) = |t + ξ| ^ (p - 2) * (t + ξ) := by
    simpa [show p - 1 - 1 = p - 2 by ring] using
      abs_rpow_mul_sign_eq_rpow_sub_one_mul hp1 (t + ξ)
  have hab2 : |t - ξ| ^ (p - 1) * Real.sign (t - ξ) = |t - ξ| ^ (p - 2) * (t - ξ) := by
    simpa [show p - 1 - 1 = p - 2 by ring] using
      abs_rpow_mul_sign_eq_rpow_sub_one_mul hp1 (t - ξ)
  rw [hab1, hab2]
  ring

/-- Komorowski's strict monotonicity lemma: for `p > 3` and `ξ ≥ 0`, the function
`t ↦ komorowskiU p ξ t` is strictly increasing on `(0, ∞)`. -/
theorem lemma_L3_strictMonoOn {p ξ : ℝ} (hp : 3 < p) (hξ : 0 ≤ ξ) :
    StrictMonoOn (komorowskiU p ξ) (Set.Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦ komorowskiNum p ξ t / t ^ 2)
    (convex_Ioi 0) ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_komorowskiU hp (ne_of_gt ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact (hasDerivAt_komorowskiU hp (ne_of_gt ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact div_pos (komorowskiNum_pos hp hξ ht) (sq_pos_of_pos ht)

/-- Komorowski's monotonicity lemma: for `p > 3` and `ξ > 0`, the function
`t ↦ komorowskiU p ξ t` is monotone increasing on `(0, ∞)`. -/
theorem lemma_L3_monoOn {p ξ : ℝ} (hp : 3 < p) (hξ : 0 < ξ) :
    MonotoneOn (komorowskiU p ξ) (Set.Ioi 0) :=
  (lemma_L3_strictMonoOn hp hξ.le).monotoneOn

/-! ### Whittle's two-variable extremization lemma -/

/-- The four-term symmetric power sum in Whittle's lemma:
`|x + y + ξ|^p + |x + y - ξ|^p + |y - x + ξ|^p + |y - x - ξ|^p`. -/
noncomputable def whittleSum (p ξ x y : ℝ) : ℝ :=
  |x + y + ξ| ^ p + |x + y - ξ| ^ p + |y - x + ξ| ^ p + |y - x - ξ| ^ p

/-- Unfolding identity for `whittleSum`. -/
lemma whittleSum_def (p ξ x y : ℝ) :
    whittleSum p ξ x y =
      |x + y + ξ| ^ p + |x + y - ξ| ^ p + |y - x + ξ| ^ p + |y - x - ξ| ^ p := by
  rfl

private lemma whittleSum_neg_xi (p ξ x y : ℝ) :
    whittleSum p (-ξ) x y = whittleSum p ξ x y := by
  simp only [whittleSum, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

private lemma whittleSum_neg_x (p ξ x y : ℝ) :
    whittleSum p ξ (-x) y = whittleSum p ξ x y := by
  have h1 : -x + y + ξ = y - x + ξ := by ring
  have h2 : -x + y - ξ = y - x - ξ := by ring
  have h3 : y - -x + ξ = x + y + ξ := by ring
  have h4 : y - -x - ξ = x + y - ξ := by ring
  simp only [whittleSum, h1, h2, h3, h4]
  ring

private lemma whittleSum_neg_y (p ξ x y : ℝ) :
    whittleSum p ξ x (-y) = whittleSum p ξ x y := by
  have h1 : |x + -y + ξ| = |y - x - ξ| := by rw [← abs_neg]; congr 1; ring
  have h2 : |x + -y - ξ| = |y - x + ξ| := by rw [← abs_neg]; congr 1; ring
  have h3 : |-y - x + ξ| = |x + y - ξ| := by rw [← abs_neg]; congr 1; ring
  have h4 : |-y - x - ξ| = |x + y + ξ| := by rw [← abs_neg]; congr 1; ring
  simp only [whittleSum, h1, h2, h3, h4]
  ring

private lemma whittleSum_swap (p ξ x y : ℝ) :
    whittleSum p ξ y x = whittleSum p ξ x y := by
  have h1 : y + x + ξ = x + y + ξ := by ring
  have h2 : y + x - ξ = x + y - ξ := by ring
  have h3 : |x - y + ξ| = |y - x - ξ| := by rw [← abs_neg]; congr 1; ring
  have h4 : |x - y - ξ| = |y - x + ξ| := by rw [← abs_neg]; congr 1; ring
  simp only [whittleSum, h1, h2, h3, h4]
  ring

private lemma whittleSum_abs (p ξ x y : ℝ) :
    whittleSum p ξ x y = whittleSum p |ξ| |x| |y| := by
  have hξ : whittleSum p |ξ| |x| |y| = whittleSum p ξ |x| |y| := by
    rcases le_total 0 ξ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, whittleSum_neg_xi]
  have hx : whittleSum p ξ |x| |y| = whittleSum p ξ x |y| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, whittleSum_neg_x]
  have hy : whittleSum p ξ x |y| = whittleSum p ξ x y := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, whittleSum_neg_y]
  rw [hξ, hx, hy]

private lemma whittleSum_scale {p c : ℝ} (hc : 0 ≤ c) (ξ x y : ℝ) :
    whittleSum p (c * ξ) (c * x) (c * y) = c ^ p * whittleSum p ξ x y := by
  have hmul : ∀ z : ℝ, |c * z| ^ p = c ^ p * |z| ^ p := fun z ↦ by
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg z)]
  have h1 : c * x + c * y + c * ξ = c * (x + y + ξ) := by ring
  have h2 : c * x + c * y - c * ξ = c * (x + y - ξ) := by ring
  have h3 : c * y - c * x + c * ξ = c * (y - x + ξ) := by ring
  have h4 : c * y - c * x - c * ξ = c * (y - x - ξ) := by ring
  simp only [whittleSum, h1, h2, h3, h4, hmul]
  ring

private lemma strictMonoOn_whittleProfile {p ξ : ℝ} (hp : 3 < p) (hξ : 0 ≤ ξ) :
    StrictMonoOn (fun x : ℝ ↦ whittleSum p ξ x (Real.sqrt (1 - x ^ 2)))
      (Set.Icc 0 (1 / Real.sqrt 2)) := by
  have hinv_sq : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let f : ℝ → ℝ := fun x ↦ whittleSum p ξ x (Real.sqrt (1 - x ^ 2))
  let f' : ℝ → ℝ := fun x ↦
    let y := Real.sqrt (1 - x ^ 2)
    (p * (y - x) * (y + x) / y) * (komorowskiU p ξ (y + x) - komorowskiU p ξ (y - x))
  have hcont : ContinuousOn f (Set.Icc 0 (1 / Real.sqrt 2)) := by
    have hsqrt : Continuous (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
    have hrpow : ∀ g : ℝ → ℝ, Continuous g → Continuous (fun x : ℝ ↦ |g x| ^ p) := fun g hg ↦
      (continuous_abs.comp hg).rpow_const fun _ ↦ Or.inr (by linarith)
    have hAll : Continuous f := by
      unfold f whittleSum
      refine (((hrpow _ ((continuous_id.add hsqrt).add continuous_const)).add
        (hrpow _ ((continuous_id.add hsqrt).sub continuous_const))).add
        (hrpow _ ((hsqrt.sub continuous_id).add continuous_const))).add
        (hrpow _ ((hsqrt.sub continuous_id).sub continuous_const))
    exact hAll.continuousOn
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Icc _ _) hcont ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hx.1
    have hx_hi : x < 1 / Real.sqrt 2 := hx.2
    have hx_sq : x ^ 2 < 1 / 2 := by
      have := sq_lt_sq' (by linarith) hx_hi
      rwa [hinv_sq] at this
    have h1mx : 0 < 1 - x ^ 2 := by linarith
    set y : ℝ := Real.sqrt (1 - x ^ 2)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr h1mx
    have hy_sq : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx.le
    have hxy_lt : x < y := by nlinarith
    have hymx_pos : 0 < y - x := sub_pos.mpr hxy_lt
    have hd_y : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) (-x / y) x := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * x) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) (-2 * x / (2 * y)) x :=
        hd1.sqrt h1mx.ne'
      exact hd2.congr_deriv (by field_simp [hy_pos.ne'])
    have hd_add : HasDerivAt (fun s : ℝ ↦ s + Real.sqrt (1 - s ^ 2)) (1 + -x / y) x :=
      (hasDerivAt_id x).add hd_y
    have hd_sub : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2) - s) (-x / y - 1) x :=
      hd_y.sub (hasDerivAt_id x)
    have hp1 : 1 < p := by linarith
    have hd_t1 := (hasDerivAt_abs_rpow hp1 (x + y + ξ)).comp x (hd_add.add_const ξ)
    have hd_t2 := (hasDerivAt_abs_rpow hp1 (x + y - ξ)).comp x (hd_add.sub_const ξ)
    have hd_t3 := (hasDerivAt_abs_rpow hp1 (y - x + ξ)).comp x (hd_sub.add_const ξ)
    have hd_t4 := (hasDerivAt_abs_rpow hp1 (y - x - ξ)).comp x (hd_sub.sub_const ξ)
    have hd_all : HasDerivAt f _ x := ((hd_t1.add hd_t2).add hd_t3).add hd_t4
    refine (hd_all.congr_deriv ?_).hasDerivWithinAt
    dsimp only [f']
    rw [show Real.sqrt (1 - x ^ 2) = y from rfl]
    simp only [komorowskiU_def]
    have hcomm : y + x = x + y := add_comm y x
    rw [hcomm]
    field_simp [hy_pos.ne', hymx_pos.ne', (show x + y ≠ 0 by linarith)]
    ring
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hx.1
    have hx_hi : x < 1 / Real.sqrt 2 := hx.2
    have hx_sq : x ^ 2 < 1 / 2 := by
      have := sq_lt_sq' (by linarith) hx_hi
      rwa [hinv_sq] at this
    have h1mx : 0 < 1 - x ^ 2 := by linarith
    set y : ℝ := Real.sqrt (1 - x ^ 2)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr h1mx
    have hy_sq : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx.le
    have hxy_lt : x < y := by nlinarith
    have hymx_pos : 0 < y - x := sub_pos.mpr hxy_lt
    have hypx_pos : 0 < y + x := add_pos hy_pos hx0
    have hcoeff : 0 < p * (y - x) * (y + x) / y := by positivity
    have hdiff : 0 < komorowskiU p ξ (y + x) - komorowskiU p ξ (y - x) :=
      sub_pos.mpr (lemma_L3_strictMonoOn hp hξ hymx_pos hypx_pos (by linarith))
    exact mul_pos hcoeff hdiff

private lemma whittleSum_reduce {p ξ r x y : ℝ} (hr : 0 < r) (hxy : x ^ 2 + y ^ 2 = r ^ 2) :
    let x' := min |x| |y| / r
    let ξ' := |ξ| / r
    0 ≤ x' ∧ x' ≤ 1 / Real.sqrt 2 ∧ 0 ≤ ξ' ∧
      whittleSum p ξ x y = r ^ p * whittleSum p ξ' x' (Real.sqrt (1 - x' ^ 2)) ∧
      whittleSum p ξ (r / Real.sqrt 2) (r / Real.sqrt 2) =
        r ^ p * whittleSum p ξ' (1 / Real.sqrt 2) (Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2)) := by
  set a := min |x| |y|
  set b := max |x| |y|
  have hab_eq : whittleSum p |ξ| |x| |y| = whittleSum p |ξ| a b := by
    rcases le_total |x| |y| with h | h
    · simp [a, b, min_eq_left h, max_eq_right h]
    · simp [a, b, min_eq_right h, max_eq_left h, whittleSum_swap]
  have ha_nn : 0 ≤ a := le_min (abs_nonneg _) (abs_nonneg _)
  have hab_le : a ≤ b := min_le_max
  have hab_sq : a ^ 2 + b ^ 2 = r ^ 2 := by
    rcases le_total |x| |y| with h | h
    · simp only [a, b, min_eq_left h, max_eq_right h, sq_abs]; exact hxy
    · simp only [a, b, min_eq_right h, max_eq_left h, sq_abs]; linarith
  set x' := a / r
  set y' := b / r
  set ξ' := |ξ| / r
  have hx'_nn : 0 ≤ x' := div_nonneg ha_nn hr.le
  have hy'_nn : 0 ≤ y' := div_nonneg (ha_nn.trans hab_le) hr.le
  have hξ'_nn : 0 ≤ ξ' := div_nonneg (abs_nonneg _) hr.le
  have hxy'_sq : x' ^ 2 + y' ^ 2 = 1 := by
    dsimp [x', y']; field_simp [hr.ne']; linarith
  have hx'_le : x' ≤ 1 / Real.sqrt 2 := by
    have hsq : x' ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      conv_rhs => rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hle : x' ≤ y' := div_le_div_of_nonneg_right hab_le hr.le
      nlinarith
    nlinarith [sq_nonneg (1 / Real.sqrt 2 - x'), show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
  have hy'_eq : y' = Real.sqrt (1 - x' ^ 2) := by
    rw [show 1 - x' ^ 2 = y' ^ 2 by linarith, Real.sqrt_sq hy'_nn]
  have hsqrt_half : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
    have h1 : (1 : ℝ) - (1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [h1, Real.sqrt_sq (by positivity)]
  refine ⟨hx'_nn, hx'_le, hξ'_nn, ?_, ?_⟩
  · rw [whittleSum_abs p ξ x y, hab_eq, ← hy'_eq]
    have hsc := whittleSum_scale (p := p) hr.le ξ' x' y'
    simpa [ξ', x', y', mul_div_cancel₀ _ hr.ne'] using hsc
  · rw [whittleSum_abs p ξ (r / Real.sqrt 2) (r / Real.sqrt 2),
      abs_of_nonneg (by positivity : 0 ≤ r / Real.sqrt 2), hsqrt_half]
    have hsc := whittleSum_scale (p := p) hr.le ξ' (1 / Real.sqrt 2) (1 / Real.sqrt 2)
    have hmul : r * (1 / Real.sqrt 2) = r / Real.sqrt 2 := by ring
    have hxi : r * ξ' = |ξ| := mul_div_cancel₀ |ξ| hr.ne'
    rw [hxi, hmul] at hsc
    exact hsc

/-- Whittle's inequality: for `p > 3`, `ξ ∈ ℝ`, and `x² + y² = r²` (`r ≥ 0`), the symmetric
four-term sum `whittleSum p ξ x y` is maximized at `x = y = r / √2`. -/
theorem lemma_L4_le {p ξ r x y : ℝ} (hp : 3 < p) (hr : 0 ≤ r) (hxy : x ^ 2 + y ^ 2 = r ^ 2) :
    whittleSum p ξ x y ≤ whittleSum p ξ (r / Real.sqrt 2) (r / Real.sqrt 2) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [hx0, hy0]
  · obtain ⟨hx'_nn, hx'_le, hξ'_nn, hlhs, hrhs⟩ := whittleSum_reduce (p := p) (ξ := ξ) hr_pos hxy
    rw [hlhs, hrhs]
    have hmono := (strictMonoOn_whittleProfile hp hξ'_nn).monotoneOn
    have hstep := hmono ⟨hx'_nn, hx'_le⟩ ⟨by positivity, le_rfl⟩ hx'_le
    exact mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hr_pos.le p)

/-- Equality characterization in Whittle's lemma: for `p > 3`, `ξ ∈ ℝ`, and `x² + y² = r²`
(`r ≥ 0`), `whittleSum p ξ x y` attains its maximum iff `|x| = r / √2` and `|y| = r / √2`. -/
theorem lemma_L4_eq_iff {p ξ r x y : ℝ} (hp : 3 < p) (hr : 0 ≤ r) (hxy : x ^ 2 + y ^ 2 = r ^ 2) :
    whittleSum p ξ x y = whittleSum p ξ (r / Real.sqrt 2) (r / Real.sqrt 2) ↔
      |x| = r / Real.sqrt 2 ∧ |y| = r / Real.sqrt 2 := by
  constructor
  · intro heq
    rcases hr.eq_or_lt with rfl | hr_pos
    · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      simp [hx0, hy0]
    · obtain ⟨hx'_nn, hx'_le, hξ'_nn, hlhs, hrhs⟩ :=
        whittleSum_reduce (p := p) (ξ := ξ) hr_pos hxy
      rw [hlhs, hrhs] at heq
      have hprof_eq := mul_left_cancel₀ (Real.rpow_pos_of_pos hr_pos p).ne' heq
      have hx'_eq : min |x| |y| / r = 1 / Real.sqrt 2 := by
        by_contra hne
        have hlt : min |x| |y| / r < 1 / Real.sqrt 2 := lt_of_le_of_ne hx'_le hne
        have hstrict := strictMonoOn_whittleProfile hp hξ'_nn
          ⟨hx'_nn, hx'_le⟩ ⟨by positivity, le_rfl⟩ hlt
        exact hstrict.ne hprof_eq
      have ha_eq : min |x| |y| = r / Real.sqrt 2 := by
        calc min |x| |y| = (min |x| |y| / r) * r := by field_simp [hr_pos.ne']
          _ = (1 / Real.sqrt 2) * r := by rw [hx'_eq]
          _ = r / Real.sqrt 2 := by ring
      have hab_sq : min |x| |y| ^ 2 + max |x| |y| ^ 2 = r ^ 2 := by
        rcases le_total |x| |y| with h | h
        · simp only [min_eq_left h, max_eq_right h, sq_abs]; exact hxy
        · simp only [min_eq_right h, max_eq_left h, sq_abs]; linarith
      have hb_sq : max |x| |y| ^ 2 = (r / Real.sqrt 2) ^ 2 := by
        rw [ha_eq] at hab_sq
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hab_sq ⊢
        linarith
      have hb_eq : max |x| |y| = r / Real.sqrt 2 := by
        have hnn : 0 ≤ r / Real.sqrt 2 := by positivity
        have hmax_nn : 0 ≤ max |x| |y| := le_trans (abs_nonneg x) (le_max_left _ _)
        nlinarith [sq_nonneg (max |x| |y| - r / Real.sqrt 2)]
      rcases le_total |x| |y| with h | h
      · exact ⟨by simpa [min_eq_left h] using ha_eq, by simpa [max_eq_right h] using hb_eq⟩
      · exact ⟨by simpa [max_eq_left h] using hb_eq, by simpa [min_eq_right h] using ha_eq⟩
  · rintro ⟨hx, hy⟩
    rw [whittleSum_abs p ξ x y, whittleSum_abs p ξ (r / Real.sqrt 2) (r / Real.sqrt 2),
      hx, hy, abs_of_nonneg (by positivity : 0 ≤ r / Real.sqrt 2)]

private lemma tendsto_abs_rpow_right (z : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    Tendsto (fun q : ℝ ↦ |z| ^ q) (𝓝[>] p₀) (𝓝 (|z| ^ p₀)) := by
  by_cases hz : z = 0
  · subst hz
    rw [abs_zero, Real.zero_rpow hp₀.ne']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [Real.zero_rpow (lt_trans hp₀ hq).ne']
  · exact (Real.continuousAt_const_rpow (abs_ne_zero.mpr hz)).tendsto.mono_left
      nhdsWithin_le_nhds

/-- Endpoint version of Whittle's inequality for `p ≥ 3`, obtained by continuity as `p' ↓ 3`. -/
theorem lemma_L4_le_of_three_le {p ξ r x y : ℝ} (hp : 3 ≤ p) (hr : 0 ≤ r)
    (hxy : x ^ 2 + y ^ 2 = r ^ 2) :
    whittleSum p ξ x y ≤ whittleSum p ξ (r / Real.sqrt 2) (r / Real.sqrt 2) := by
  rcases hp.eq_or_lt with rfl | hp_lt
  · have h_ev : ∀ᶠ q : ℝ in 𝓝[>] (3 : ℝ),
        whittleSum q ξ x y ≤ whittleSum q ξ (r / Real.sqrt 2) (r / Real.sqrt 2) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact lemma_L4_le hq hr hxy
    have ht : ∀ u v : ℝ, Tendsto (fun q : ℝ ↦ whittleSum q ξ u v)
        (𝓝[>] (3 : ℝ)) (𝓝 (whittleSum 3 ξ u v)) := fun u v ↦ by
      unfold whittleSum
      exact (((tendsto_abs_rpow_right (u + v + ξ) (by norm_num)).add
        (tendsto_abs_rpow_right (u + v - ξ) (by norm_num))).add
        (tendsto_abs_rpow_right (v - u + ξ) (by norm_num))).add
        (tendsto_abs_rpow_right (v - u - ξ) (by norm_num))
    exact le_of_tendsto_of_tendsto (ht x y) (ht (r / Real.sqrt 2) (r / Real.sqrt 2)) h_ev
  · exact lemma_L4_le hp_lt hr hxy

/-! ### Discrete-cube Rademacher extremization lemma -/

/-- Sign map `Bool → ℝ` sending `true` to `1` and `false` to `-1`. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Value of `boolSign` at `true`. -/
@[simp] lemma boolSign_true : boolSign true = 1 := by rfl

/-- Value of `boolSign` at `false`. -/
@[simp] lemma boolSign_false : boolSign false = -1 := by rfl

/-- Negating a Boolean negates its sign. -/
@[simp] lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp

/-- Every `boolSign` has absolute value `1`. -/
@[simp] lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp

/-- Every `boolSign` squares to `1`. -/
@[simp] lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> simp

/-- The shifted `p`-th moment average over the discrete Boolean cube `{±1}^n`. -/
noncomputable def rademacherCubeMomentPow (p ξ : ℝ) {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, |ξ + ∑ k : Fin n, a k * boolSign (ε k)| ^ p

/-- Unfolding identity for `rademacherCubeMomentPow`. -/
lemma rademacherCubeMomentPow_def (p ξ : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    rademacherCubeMomentPow p ξ a =
      ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, |ξ + ∑ k : Fin n, a k * boolSign (ε k)| ^ p := by
  rfl

private lemma rademacherCubeMomentPow_abs (p ξ : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    rademacherCubeMomentPow p ξ a = rademacherCubeMomentPow p ξ (fun k ↦ |a k|) := by
  classical
  simp only [rademacherCubeMomentPow_def]
  congr 1
  let σ : (Fin n → Bool) → (Fin n → Bool) := fun ε k ↦ if a k < 0 then !ε k else ε k
  have hinv : Function.Involutive σ := by
    intro ε
    funext k
    dsimp [σ]
    split_ifs <;> simp
  let e : Equiv.Perm (Fin n → Bool) := hinv.toPerm σ
  rw [← Equiv.sum_comp e (fun ε ↦ |ξ + ∑ k : Fin n, a k * boolSign (ε k)| ^ p)]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change a k * boolSign (if a k < 0 then !ε k else ε k) = |a k| * boolSign (ε k)
  split_ifs with hk
  · rw [boolSign_not, abs_of_neg hk]; ring
  · rw [abs_of_nonneg (not_lt.mp hk)]

private lemma sum_four_eq_whittle {p ξ : ℝ} {n : ℕ} (a : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    4 * ∑ ε : Fin n → Bool, |ξ + ∑ k : Fin n, a k * boolSign (ε k)| ^ p =
      ∑ ε : Fin n → Bool,
        whittleSum p
          (ξ + ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (ε k))
          (a i * boolSign (ε i)) (a j * boolSign (ε j)) := by
  let flip (m : Fin n) (ε : Fin n → Bool) : Fin n → Bool := Function.update ε m (!ε m)
  have hflip_inv : ∀ m : Fin n, Function.Involutive (flip m) := fun m ε ↦ by
    funext k
    by_cases hk : k = m
    · subst hk; simp [flip]
    · simp [flip, hk]
  have hsum_flip : ∀ (m : Fin n) (G : (Fin n → Bool) → ℝ),
      ∑ ε : Fin n → Bool, G (flip m ε) = ∑ ε : Fin n → Bool, G ε := fun m G ↦
    Equiv.sum_comp (hflip_inv m).toPerm G
  let G : (Fin n → Bool) → ℝ := fun ε ↦ |ξ + ∑ k : Fin n, a k * boolSign (ε k)| ^ p
  have h1 : ∑ ε, G (flip i ε) = ∑ ε, G ε := hsum_flip i G
  have h2 : ∑ ε, G (flip j ε) = ∑ ε, G ε := hsum_flip j G
  have h3 : ∑ ε, G (flip i (flip j ε)) = ∑ ε, G ε := by
    rw [hsum_flip j (fun ε ↦ G (flip i ε)), hsum_flip i G]
  have h4 : 4 * ∑ ε, G ε =
      ∑ ε, (G ε + G (flip i (flip j ε)) + G (flip i ε) + G (flip j ε)) := by
    simp only [Finset.sum_add_distrib, h1, h2, h3]
    ring
  rw [h4]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit : ∀ δ : Fin n → Bool,
      ∑ k : Fin n, a k * boolSign (δ k) =
        a i * boolSign (δ i) + a j * boolSign (δ j) +
          ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (δ k) := fun δ ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem]
    ring
  have hrest_i : ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (flip i ε k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (ε k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [flip, hki]
  have hrest_j : ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (flip j ε k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (ε k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [flip, hkj]
  have hrest_ij : ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (flip i (flip j ε) k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (ε k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [flip, hki, hkj]
  set S : ℝ := ξ + ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (ε k)
  set x : ℝ := a i * boolSign (ε i)
  set y : ℝ := a j * boolSign (ε j)
  have ht1 : G ε = |x + y + S| ^ p := by
    dsimp [G]; rw [hsplit ε]; congr 2; dsimp [S, x, y]; ring
  have ht2 : G (flip i (flip j ε)) = |x + y - S| ^ p := by
    dsimp [G]; rw [hsplit (flip i (flip j ε)), hrest_ij]
    have hfi : flip i (flip j ε) i = !ε i := by simp [flip, hij]
    have hfj : flip i (flip j ε) j = !ε j := by simp [flip, hij.symm]
    rw [hfi, hfj, boolSign_not, boolSign_not]
    congr 1; rw [← abs_neg]; congr 1; dsimp [S, x, y]; ring
  have ht3 : G (flip i ε) = |y - x + S| ^ p := by
    dsimp [G]; rw [hsplit (flip i ε), hrest_i]
    have hfi : flip i ε i = !ε i := by simp [flip]
    have hfj : flip i ε j = ε j := by simp [flip, hij.symm]
    rw [hfi, hfj, boolSign_not]
    congr 2; dsimp [S, x, y]; ring
  have ht4 : G (flip j ε) = |y - x - S| ^ p := by
    dsimp [G]; rw [hsplit (flip j ε), hrest_j]
    have hfi : flip j ε i = ε i := by simp [flip, hij]
    have hfj : flip j ε j = !ε j := by simp [flip]
    rw [hfi, hfj, boolSign_not]
    congr 1; rw [← abs_neg]; congr 1; dsimp [S, x, y]; ring
  rw [ht1, ht2, ht3, ht4, whittleSum_def]

private lemma rademacherCubeMomentPow_strict_pair_step {p ξ : ℝ} (hp : 3 < p)
    {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (hne : |a i| ≠ |a j|) :
    let r_ij := Real.sqrt (a i ^ 2 + a j ^ 2)
    let s := r_ij / Real.sqrt 2
    let a' := Function.update (Function.update a i s) j s
    (∑ k : Fin n, a' k ^ 2 = ∑ k : Fin n, a k ^ 2) ∧
      rademacherCubeMomentPow p ξ a < rademacherCubeMomentPow p ξ a' := by
  intro r_ij s a'
  have hr_nn : 0 ≤ r_ij := Real.sqrt_nonneg _
  have hr_sq : r_ij ^ 2 = a i ^ 2 + a j ^ 2 := Real.sq_sqrt (by positivity)
  have hs_sq : s ^ 2 + s ^ 2 = a i ^ 2 + a j ^ 2 := by
    dsimp [s]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hr_sq]
    ring
  have ha'_i : a' i = s := by simp [a', hij]
  have ha'_j : a' j = s := by simp [a']
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsum_sq : ∑ k : Fin n, a' k ^ 2 = ∑ k : Fin n, a k ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj_mem]
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, a' k ^ 2 =
        ∑ k ∈ (Finset.univ.erase i).erase j, a k ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [a', hki, hkj]
    rw [ha'_i, ha'_j, hrest]
    linarith
  refine ⟨hsum_sq, ?_⟩
  simp only [rademacherCubeMomentPow_def]
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  refine mul_lt_mul_of_pos_left ?_ h2pos
  have h4lt : 4 * ∑ ε : Fin n → Bool, |ξ + ∑ k : Fin n, a k * boolSign (ε k)| ^ p <
      4 * ∑ ε : Fin n → Bool, |ξ + ∑ k : Fin n, a' k * boolSign (ε k)| ^ p := by
    rw [sum_four_eq_whittle a hij, sum_four_eq_whittle a' hij]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ε _ ↦ ?_
    have hrest_eq : ∑ k ∈ (Finset.univ.erase i).erase j, a' k * boolSign (ε k) =
        ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (ε k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [a', hki, hkj]
    rw [hrest_eq, ha'_i, ha'_j]
    have hrhs : whittleSum p
        (ξ + ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (ε k))
        (s * boolSign (ε i)) (s * boolSign (ε j)) =
        whittleSum p
        (ξ + ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (ε k)) s s := by
      rw [whittleSum_abs, whittleSum_abs p _ s s]
      simp only [abs_mul, abs_boolSign, mul_one]
    rw [hrhs]
    have hxy : (a i * boolSign (ε i)) ^ 2 + (a j * boolSign (ε j)) ^ 2 = r_ij ^ 2 := by
      rw [mul_pow, mul_pow, boolSign_sq, boolSign_sq, mul_one, mul_one, hr_sq]
    have hle := lemma_L4_le
      (ξ := ξ + ∑ k ∈ (Finset.univ.erase i).erase j, a k * boolSign (ε k)) hp hr_nn hxy
    refine lt_of_le_of_ne hle ?_
    intro heq
    have ⟨hxi, hxj⟩ := (lemma_L4_eq_iff hp hr_nn hxy).mp heq
    rw [abs_mul, abs_boolSign, mul_one] at hxi hxj
    exact hne (hxi.trans hxj.symm)
  linarith

private lemma abs_eq_div_sqrt_of_all_abs_eq {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    {a : Fin n → ℝ} (ha : ∑ k : Fin n, a k ^ 2 = r ^ 2)
    (heq : ∀ i j : Fin n, |a i| = |a j|) :
    ∀ k : Fin n, |a k| = r / Real.sqrt n := by
  intro k
  have hsum : ∑ j : Fin n, a j ^ 2 = (n : ℝ) * |a k| ^ 2 := by
    calc ∑ j : Fin n, a j ^ 2 = ∑ j : Fin n, |a j| ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ (sq_abs (a j)).symm
      _ = ∑ _ : Fin n, |a k| ^ 2 := Finset.sum_congr rfl fun j _ ↦ by rw [heq j k]
      _ = (n : ℝ) * |a k| ^ 2 := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : |a k| ^ 2 = (r / Real.sqrt n) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    have : (n : ℝ) * |a k| ^ 2 = r ^ 2 := by linarith
    field_simp [hn_pos.ne']
    linarith
  have hnn : 0 ≤ r / Real.sqrt n := by positivity
  nlinarith [sq_nonneg (|a k| - r / Real.sqrt n), abs_nonneg (a k)]

/-- Discrete-cube Rademacher extremization inequality: for `p > 3`, `ξ ∈ ℝ`, `r ≥ 0`, and
`∑ k, (a k)² = r²`, the shifted `p`-th moment average over `{±1}^n` is maximized when all
coefficients have equal magnitude `r / √n`. -/
theorem lemma_L6_cube_le {p ξ r : ℝ} (hp : 3 < p) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ k : Fin n, a k ^ 2 = r ^ 2) :
    rademacherCubeMomentPow p ξ a ≤
      rademacherCubeMomentPow p ξ (fun _ : Fin n ↦ r / Real.sqrt n) := by
  let S : Set (Fin n → ℝ) := {b | ∑ k : Fin n, b k ^ 2 = r ^ 2}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finset_sum' Finset.univ (fun k (b : Fin n → ℝ) ↦ b k ^ 2)
      fun k _ ↦ (continuous_apply k).pow 2) continuous_const
  have hS_bounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
    refine ⟨r, fun b hb ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
    intro k
    have hk_le : b k ^ 2 ≤ r ^ 2 := by
      have hle := Finset.single_le_sum (f := fun j : Fin n ↦ b j ^ 2)
        (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ k)
      linarith [show ∑ j : Fin n, b j ^ 2 = r ^ 2 from hb]
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (r - |b k|), sq_abs (b k), abs_nonneg (b k)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bounded
  have hS_nonempty : S.Nonempty := ⟨a, ha⟩
  have hcont : Continuous (rademacherCubeMomentPow p ξ (n := n)) := by
    have hrpow : ∀ ε : Fin n → Bool, Continuous (fun b : Fin n → ℝ ↦
        |ξ + ∑ k : Fin n, b k * boolSign (ε k)| ^ p) := fun ε ↦
      (continuous_abs.comp (continuous_const.add
        (continuous_finset_sum' Finset.univ (fun k (b : Fin n → ℝ) ↦ b k * boolSign (ε k))
          fun k _ ↦ (continuous_apply k).mul continuous_const))).rpow_const
        fun _ ↦ Or.inr (by linarith)
    change Continuous (fun b : Fin n → ℝ ↦
      ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, |ξ + ∑ k : Fin n, b k * boolSign (ε k)| ^ p)
    exact continuous_const.mul (continuous_finset_sum' Finset.univ _ fun ε _ ↦ hrpow ε)
  obtain ⟨a_max, ha_max_mem, ha_max⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont.continuousOn
  have hall_eq : ∀ i j : Fin n, |a_max i| = |a_max j| := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · by_contra hne
      obtain ⟨hsum', hlt⟩ := rademacherCubeMomentPow_strict_pair_step (ξ := ξ) hp a_max hij hne
      have hmem' : Function.update (Function.update a_max i
          (Real.sqrt (a_max i ^ 2 + a_max j ^ 2) / Real.sqrt 2)) j
          (Real.sqrt (a_max i ^ 2 + a_max j ^ 2) / Real.sqrt 2) ∈ S :=
        hsum'.trans ha_max_mem
      exact not_lt_of_ge (ha_max hmem') hlt
  have hmag : ∀ k : Fin n, |a_max k| = r / Real.sqrt n :=
    abs_eq_div_sqrt_of_all_abs_eq hn hr ha_max_mem hall_eq
  have hmax_eq : rademacherCubeMomentPow p ξ a_max =
      rademacherCubeMomentPow p ξ (fun _ : Fin n ↦ r / Real.sqrt n) := by
    rw [rademacherCubeMomentPow_abs p ξ a_max,
      rademacherCubeMomentPow_abs p ξ (fun _ : Fin n ↦ r / Real.sqrt n)]
    congr 1
    funext k
    rw [hmag k, abs_of_nonneg (by positivity : 0 ≤ r / Real.sqrt n)]
  rw [← hmax_eq]
  exact ha_max ha

/-- Equality characterization in the discrete-cube Rademacher extremization lemma: for `p > 3`,
`ξ ∈ ℝ`, `r ≥ 0`, `n > 0`, and `∑ k, (a k)² = r²`, the maximum is attained iff `|a k| = r / √n`
for every `k`. -/
theorem lemma_L6_cube_eq_iff {p ξ r : ℝ} (hp : 3 < p) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ k : Fin n, a k ^ 2 = r ^ 2) :
    rademacherCubeMomentPow p ξ a =
        rademacherCubeMomentPow p ξ (fun _ : Fin n ↦ r / Real.sqrt n) ↔
      ∀ k : Fin n, |a k| = r / Real.sqrt n := by
  constructor
  · intro heq
    have hall_eq : ∀ i j : Fin n, |a i| = |a j| := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · by_contra hne
        obtain ⟨hsum', hlt⟩ := rademacherCubeMomentPow_strict_pair_step (ξ := ξ) hp a hij hne
        have hle := lemma_L6_cube_le (ξ := ξ) hp hr hn _ (hsum'.trans ha)
        linarith
    exact abs_eq_div_sqrt_of_all_abs_eq hn hr ha hall_eq
  · intro hall
    rw [rademacherCubeMomentPow_abs p ξ a,
      rademacherCubeMomentPow_abs p ξ (fun _ : Fin n ↦ r / Real.sqrt n)]
    congr 1
    funext k
    rw [hall k, abs_of_nonneg (by positivity : 0 ≤ r / Real.sqrt n)]

/-- Endpoint version of the discrete-cube Rademacher extremization inequality for `p ≥ 3`. -/
theorem lemma_L6_cube_le_of_three_le {p ξ r : ℝ} (hp : 3 ≤ p) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ k : Fin n, a k ^ 2 = r ^ 2) :
    rademacherCubeMomentPow p ξ a ≤
      rademacherCubeMomentPow p ξ (fun _ : Fin n ↦ r / Real.sqrt n) := by
  rcases hp.eq_or_lt with rfl | hp_lt
  · have h_ev : ∀ᶠ q : ℝ in 𝓝[>] (3 : ℝ),
        rademacherCubeMomentPow q ξ a ≤
          rademacherCubeMomentPow q ξ (fun _ : Fin n ↦ r / Real.sqrt n) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact lemma_L6_cube_le hq hr hn a ha
    have ht : ∀ b : Fin n → ℝ, Tendsto (fun q : ℝ ↦ rademacherCubeMomentPow q ξ b)
        (𝓝[>] (3 : ℝ)) (𝓝 (rademacherCubeMomentPow 3 ξ b)) := fun b ↦ by
      unfold rademacherCubeMomentPow
      exact tendsto_const_nhds.mul
        (tendsto_finset_sum' Finset.univ _ _ fun ε _ ↦ tendsto_abs_rpow_right _ (by norm_num))
    exact le_of_tendsto_of_tendsto (ht a) (ht (fun _ : Fin n ↦ r / Real.sqrt n)) h_ev
  · exact lemma_L6_cube_le hp_lt hr hn a ha

/-! ### Monotonicity of shifted `L^p` moments of centered random variables -/

private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ |u| ^ p) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  calc |a * u + b * v| ^ p
      ≤ (a * |u| + b * |v|) ^ p := by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
        calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
          _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * |u| ^ p + b * |v| ^ p :=
        (convexOn_rpow hp).2 (abs_nonneg u) (abs_nonneg v) ha hb hab

private lemma abs_rpow_sub_tangent_pos {p : ℝ} (hp : 1 < p) (ξ u : ℝ) (hu : u ≠ ξ) :
    0 < |u| ^ p - |ξ| ^ p - p * |ξ| ^ (p - 1) * Real.sign ξ * (u - ξ) := by
  let c : ℝ := p * |ξ| ^ (p - 1) * Real.sign ξ
  let ψ : ℝ → ℝ := fun s ↦ |s| ^ p - |ξ| ^ p - c * (s - ξ)
  have hd : ∀ s : ℝ, HasDerivAt ψ (p * |s| ^ (p - 1) * Real.sign s - c) s := fun s ↦ by
    have h1 := (hasDerivAt_abs_rpow hp s).sub_const (|ξ| ^ p)
    have h2 : HasDerivAt (fun t : ℝ ↦ c * (t - ξ)) c s :=
      (((hasDerivAt_id s).sub_const ξ).const_mul c).congr_deriv (by ring)
    exact h1.sub h2
  have hcont : Continuous ψ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
  have hψξ : ψ ξ = 0 := by simp [ψ]
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hanti : StrictAntiOn ψ (Set.Iic ξ) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg
        (f' := fun s ↦ p * |s| ^ (p - 1) * Real.sign s - c)
        (convex_Iic ξ) hcont.continuousOn (fun s _ ↦ (hd s).hasDerivWithinAt) fun s hs ↦ ?_
      rw [interior_Iic] at hs
      have hst := strictMono_abs_rpow_mul_sign (show 0 < p - 1 by linarith) hs
      have hmul : p * (|s| ^ (p - 1) * Real.sign s) < p * (|ξ| ^ (p - 1) * Real.sign ξ) :=
        mul_lt_mul_of_pos_left hst (by linarith)
      dsimp [c]
      linarith
    have hpos : 0 < ψ u := by simpa [hψξ] using hanti hlt.le (le_rfl : ξ ∈ Iic ξ) hlt
    exact hpos
  · have hmono : StrictMonoOn ψ (Set.Ici ξ) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos
        (f' := fun s ↦ p * |s| ^ (p - 1) * Real.sign s - c)
        (convex_Ici ξ) hcont.continuousOn (fun s _ ↦ (hd s).hasDerivWithinAt) fun s hs ↦ ?_
      rw [interior_Ici] at hs
      have hst := strictMono_abs_rpow_mul_sign (show 0 < p - 1 by linarith) hs
      have hmul : p * (|ξ| ^ (p - 1) * Real.sign ξ) < p * (|s| ^ (p - 1) * Real.sign s) :=
        mul_lt_mul_of_pos_left hst (by linarith)
      dsimp [c]
      linarith
    have hpos : 0 < ψ u := by simpa [hψξ] using hmono (le_rfl : ξ ∈ Ici ξ) hgt.le hgt
    exact hpos

private lemma integrable_abs_add_mul_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) (ξ x : ℝ) {g : X → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun t ↦ |ξ + x * g t| ^ p) μ := by
  have hmem : MemLp (fun t ↦ ξ + x * g t) (ENNReal.ofReal p) μ :=
    (memLp_const ξ).add (hg.const_mul x)
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero]; linarith
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hint := hmem.integrable_norm_rpow hp0 hpt
  simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), Real.norm_eq_abs] using hint

private lemma jensen_abs_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) (ξ y : ℝ) {g : X → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μ) (hmean : ∫ t, g t ∂μ = 0) :
    |ξ| ^ p ≤ ∫ t, |ξ + y * g t| ^ p ∂μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hg_int : Integrable g μ := hg.integrable hp1
  have hfi : Integrable (fun t ↦ ξ + y * g t) μ := (integrable_const ξ).add (hg_int.const_mul y)
  have hgi : Integrable (fun t ↦ |ξ + y * g t| ^ p) μ := integrable_abs_add_mul_rpow hp ξ y hg
  have hcont : ContinuousOn (fun u : ℝ ↦ |u| ^ p) Set.univ :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
  have hj := (convexOn_abs_rpow hp).map_integral_le hcont isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hfi hgi
  have hmean_shift : ∫ t, (ξ + y * g t) ∂μ = ξ := by
    rw [integral_add (integrable_const ξ) (hg_int.const_mul y), integral_const,
      integral_const_mul, hmean, mul_zero, add_zero]
    simp
  simpa [hmean_shift] using hj

private lemma jensen_abs_rpow_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 < p) (ξ : ℝ) {y : ℝ} (hy : 0 < y) {g : X → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μ) (hmean : ∫ t, g t ∂μ = 0) (hne : ¬ g =ᵐ[μ] 0) :
    |ξ| ^ p < ∫ t, |ξ + y * g t| ^ p ∂μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hg_int : Integrable g μ := hg.integrable hp1
  have hgi : Integrable (fun t ↦ |ξ + y * g t| ^ p) μ := integrable_abs_add_mul_rpow hp.le ξ y hg
  let c : ℝ := p * |ξ| ^ (p - 1) * Real.sign ξ
  let F : X → ℝ := fun t ↦ |ξ + y * g t| ^ p - |ξ| ^ p - c * (y * g t)
  have hF_nn : ∀ t, 0 ≤ F t := fun t ↦ by
    by_cases h0 : g t = 0
    · simp [F, h0]
    · have hne' : ξ + y * g t ≠ ξ := by
        intro h
        have : y * g t = 0 := by linarith
        exact h0 ((mul_eq_zero.mp this).resolve_left hy.ne')
      have hpos := abs_rpow_sub_tangent_pos hp ξ (ξ + y * g t) hne'
      have hsub : ξ + y * g t - ξ = y * g t := by ring
      simpa [F, c, hsub] using hpos.le
  have hF_int : Integrable F μ :=
    (hgi.sub (integrable_const _)).sub ((hg_int.const_mul y).const_mul c)
  have hF_integral : ∫ t, F t ∂μ = (∫ t, |ξ + y * g t| ^ p ∂μ) - |ξ| ^ p := by
    have h1 : Integrable (fun t ↦ |ξ + y * g t| ^ p - |ξ| ^ p) μ := hgi.sub (integrable_const _)
    have h2 : Integrable (fun t ↦ c * (y * g t)) μ := (hg_int.const_mul y).const_mul c
    dsimp only [F]
    rw [integral_sub h1 h2, integral_sub hgi (integrable_const _), integral_const,
      integral_const_mul, integral_const_mul, hmean]
    simp
  have hle := jensen_abs_rpow_le hp.le ξ y hg hmean
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hF_zero : ∫ t, F t ∂μ = 0 := by linarith
  have hF_ae : F =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hF_nn) hF_int).mp hF_zero
  apply hne
  filter_upwards [hF_ae] with t ht
  by_contra hgt
  have hne' : ξ + y * g t ≠ ξ := by
    intro h
    have : y * g t = 0 := by linarith
    exact hgt ((mul_eq_zero.mp this).resolve_left hy.ne')
  have hpos := abs_rpow_sub_tangent_pos hp ξ (ξ + y * g t) hne'
  have hsub : ξ + y * g t - ξ = y * g t := by ring
  have : 0 < F t := by simpa [F, c, hsub] using hpos
  exact this.ne' ht

/-- Monotonicity of shifted `L^p` moments of centered random variables on any probability space
(`1 ≤ p`). -/
theorem lemma_L8_integral_monoOn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) (ξ : ℝ) {g : X → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μ) (hmean : ∫ t, g t ∂μ = 0) :
    MonotoneOn (fun x : ℝ ↦ ∫ t, |ξ + x * g t| ^ p ∂μ) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hy_pos : 0 < y := lt_of_le_of_lt hx hlt
    set θ : ℝ := x / y
    have hθ_nn : 0 ≤ θ := div_nonneg hx hy_pos.le
    have hθ_lt : θ < 1 := (div_lt_one hy_pos).mpr hlt
    have h1mθ_nn : 0 ≤ 1 - θ := by linarith
    have hpt : ∀ t : X, |ξ + x * g t| ^ p ≤ (1 - θ) * |ξ| ^ p + θ * |ξ + y * g t| ^ p := by
      intro t
      have hcomb : ξ + x * g t = (1 - θ) * ξ + θ * (ξ + y * g t) := by
        dsimp [θ]; field_simp [hy_pos.ne']; ring
      rw [hcomb]
      simpa [smul_eq_mul] using (convexOn_abs_rpow hp).2 (Set.mem_univ ξ)
        (Set.mem_univ (ξ + y * g t)) h1mθ_nn hθ_nn (by ring)
    have hix := integrable_abs_add_mul_rpow hp ξ x hg
    have hiy := integrable_abs_add_mul_rpow hp ξ y hg
    have hint_rhs : Integrable (fun t ↦ (1 - θ) * |ξ| ^ p + θ * |ξ + y * g t| ^ p) μ :=
      (integrable_const _).add (hiy.const_mul θ)
    have hmono := integral_mono hix hint_rhs hpt
    rw [integral_add (integrable_const _) (hiy.const_mul θ), integral_const,
      integral_const_mul] at hmono
    simp at hmono
    have hj := jensen_abs_rpow_le hp ξ y hg hmean
    nlinarith

/-- Strict monotonicity of shifted `L^p` moments of nontrivial centered random variables on any
probability space (`1 < p`). -/
theorem lemma_L8_integral_strictMonoOn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 < p) (ξ : ℝ) {g : X → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μ) (hmean : ∫ t, g t ∂μ = 0) (hne : ¬ g =ᵐ[μ] 0) :
    StrictMonoOn (fun x : ℝ ↦ ∫ t, |ξ + x * g t| ^ p ∂μ) (Set.Ici 0) := by
  intro x hx y hy hlt
  dsimp only
  have hy_pos : 0 < y := lt_of_le_of_lt hx hlt
  set θ : ℝ := x / y
  have hθ_nn : 0 ≤ θ := div_nonneg hx hy_pos.le
  have hθ_lt : θ < 1 := (div_lt_one hy_pos).mpr hlt
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have hpt : ∀ t : X, |ξ + x * g t| ^ p ≤ (1 - θ) * |ξ| ^ p + θ * |ξ + y * g t| ^ p := by
    intro t
    have hcomb : ξ + x * g t = (1 - θ) * ξ + θ * (ξ + y * g t) := by
      dsimp [θ]; field_simp [hy_pos.ne']; ring
    rw [hcomb]
    simpa [smul_eq_mul] using (convexOn_abs_rpow hp.le).2 (Set.mem_univ ξ)
      (Set.mem_univ (ξ + y * g t)) h1mθ_pos.le hθ_nn (by ring)
  have hix := integrable_abs_add_mul_rpow hp.le ξ x hg
  have hiy := integrable_abs_add_mul_rpow hp.le ξ y hg
  have hint_rhs : Integrable (fun t ↦ (1 - θ) * |ξ| ^ p + θ * |ξ + y * g t| ^ p) μ :=
    (integrable_const _).add (hiy.const_mul θ)
  have hmono := integral_mono hix hint_rhs hpt
  rw [integral_add (integrable_const _) (hiy.const_mul θ), integral_const,
    integral_const_mul] at hmono
  simp at hmono
  have hj := jensen_abs_rpow_lt hp ξ hy_pos hg hmean hne
  nlinarith

/-- Extended-real (`lintegral`) monotonicity of shifted `L^p` moments for any integrable centered
random variable on a probability space (`1 ≤ p`), without assuming `g ∈ L^p`. -/
theorem lemma_L8_lintegral_monoOn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) (ξ : ℝ) {g : X → ℝ}
    (hg : Integrable g μ) (hmean : ∫ t, g t ∂μ = 0) :
    MonotoneOn (fun x : ℝ ↦ ∫⁻ t, ENNReal.ofReal (|ξ + x * g t| ^ p) ∂μ) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hy_pos : 0 < y := lt_of_le_of_lt hx hlt
    by_cases htop : ∫⁻ t, ENNReal.ofReal (|ξ + y * g t| ^ p) ∂μ = ⊤
    · rw [htop]; exact le_top
    · have hmeas_shift : AEStronglyMeasurable (fun t ↦ ξ + y * g t) μ :=
        aestronglyMeasurable_const.add (hg.aestronglyMeasurable.const_mul y)
      have hp0 : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero]; linarith
      have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
      have hmem_shift : MemLp (fun t ↦ ξ + y * g t) (ENNReal.ofReal p) μ := by
        rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hpt hmeas_shift,
          ENNReal.toReal_ofReal (by linarith)]
        have heq_int : ∫⁻ t, ‖ξ + y * g t‖ₑ ^ p ∂μ =
            ∫⁻ t, ENNReal.ofReal (|ξ + y * g t| ^ p) ∂μ := by
          refine lintegral_congr fun t ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
        rw [heq_int]
        exact lt_top_iff_ne_top.mpr htop
      have hmem_yg : MemLp (fun t ↦ y * g t) (ENNReal.ofReal p) μ :=
        (hmem_shift.sub (memLp_const ξ)).ae_eq (Filter.Eventually.of_forall fun t ↦ by simp)
      have hmem_g : MemLp g (ENNReal.ofReal p) μ :=
        (hmem_yg.const_mul y⁻¹).ae_eq
          (Filter.Eventually.of_forall fun t ↦ by simp [inv_mul_cancel_left₀ hy_pos.ne'])
      have hle := lemma_L8_integral_monoOn hp ξ hmem_g hmean hx hy hlt.le
      have hix := integrable_abs_add_mul_rpow hp ξ x hmem_g
      have hiy := integrable_abs_add_mul_rpow hp ξ y hmem_g
      have heq_x := ofReal_integral_eq_lintegral_ofReal hix
        (Filter.Eventually.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg _) p)
      have heq_y := ofReal_integral_eq_lintegral_ofReal hiy
        (Filter.Eventually.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg _) p)
      rw [← heq_x, ← heq_y]
      exact ENNReal.ofReal_le_ofReal hle

private lemma isProbabilityMeasure_volume_Ioo :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- Specialization of shifted `L^p`-moment monotonicity to Lebesgue measure on `(0, 1)`. -/
theorem lemma_L8_Ioo_monoOn {p : ℝ} (hp : 1 ≤ p) (ξ : ℝ) {g : ℝ → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hmean : ∫ t in Set.Ioo (0 : ℝ) 1, g t = 0) :
    MonotoneOn (fun x : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, |ξ + x * g t| ^ p) (Set.Ici 0) :=
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Ioo
  lemma_L8_integral_monoOn hp ξ hg hmean

/-- Specialization of strict shifted `L^p`-moment monotonicity to Lebesgue measure on `(0, 1)`. -/
theorem lemma_L8_Ioo_strictMonoOn {p : ℝ} (hp : 1 < p) (ξ : ℝ) {g : ℝ → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hmean : ∫ t in Set.Ioo (0 : ℝ) 1, g t = 0)
    (hne : ¬ g =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0) :
    StrictMonoOn (fun x : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, |ξ + x * g t| ^ p) (Set.Ici 0) :=
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Ioo
  lemma_L8_integral_strictMonoOn hp ξ hg hmean hne

/-- Extended-real (`lintegral`) monotonicity on `(0, 1)` for any integrable centered function. -/
theorem lemma_L8_Ioo_lintegral_monoOn {p : ℝ} (hp : 1 ≤ p) (ξ : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume)
    (hmean : ∫ t in Set.Ioo (0 : ℝ) 1, g t = 0) :
    MonotoneOn (fun x : ℝ ↦ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|ξ + x * g t| ^ p))
      (Set.Ici 0) :=
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Ioo
  lemma_L8_lintegral_monoOn hp ξ hg hmean

end

end Papers.arxiv_2401_16153
