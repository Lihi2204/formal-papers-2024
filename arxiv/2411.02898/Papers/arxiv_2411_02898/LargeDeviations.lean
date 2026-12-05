module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2411_02898.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Exponential Ratio Optimization and Large Deviations for Binomial-Mixture Walks

This module formalizes the analytic, ratio-optimization, and binomial-mixture large deviation
results used across the subcritical, supercritical, and connectivity-threshold analyses of
finite-type inhomogeneous random graphs:

1. **Chord convexity of `exp` on `[0, 1]`**: `exp_mul_sub_one_le_mul_exp_sub_one`
   (`exp (a * θ) - 1 ≤ a * (exp θ - 1)` for `a ∈ [0, 1]` and `θ : ℝ`), derived from
   `ProbabilityTheory.exp_mul_le_one_add_mul_exp_sub_one`, with exponential and logarithmic
   remainder inequalities.
2. **Maximum of the exponential combination ratio**: `ratioExp a b p`, `ratioExpOptP a b`, proof
   that `ratioExpOptP a b ∈ (0, 1) ⊆ [0, 1]` for `a ≠ b`, closed-form `ratioExp_opt_eq`, and
   global maximization `ratioExp_le_ratioExp_opt`.
3. **Large deviation bounds for binomial-mixture walks**: `gammaRate`, `largeDeviationRate`,
   `weightedBinomialStep`, the fixed-rate large deviation theorem `lemma_large_deviation` (and
   two-sided-rate generalization `lemma_large_deviation_of_bounds`), and the Chernoff-style
   exponential bounds `lemma_second_easy_dev` (with one-sided rate variants).
4. **Non-vacuity witnesses**: checks on `ratioExp 0 1` and a product-space instantiation of
   `lemma_large_deviation` on `sampleTwoTypeParams`.

## Main declarations

* `exp_mul_sub_one_le_mul_exp_sub_one`.
* `ratioExp`, `ratioExpOptP`, `ratioExpOptP_mem_Ioo`, `ratioExpOptP_mem_Icc`, `ratioExp_opt_eq`,
  `ratioExp_le_ratioExp_opt`, `isMaxOn_ratioExp_Icc`, `sSup_ratioExp_Icc_eq`.
* `gammaRate`, `largeDeviationRate`, `weightedBinomialStep`, `lemma_large_deviation_of_bounds`,
  `lemma_large_deviation`, `lemma_second_easy_dev_lower_of_le`,
  `lemma_second_easy_dev_upper_of_le`, `lemma_second_easy_dev`.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`):
* Equation `\label{prop 3.1}`: `exp_mul_sub_one_le_mul_exp_sub_one`.
* Lemma `\label{lemma: ratio of exponential}`: `ratioExp`, `ratioExpOptP`, `ratioExp_opt_eq`,
  `ratioExp_le_ratioExp_opt`, `isMaxOn_ratioExp_Icc`.
* Lemma `\label{lemma: large deviation}`: `gammaRate`, `largeDeviationRate`,
  `weightedBinomialStep`, `lemma_large_deviation_of_bounds`, `lemma_large_deviation`.
* Lemma `\label{lemma: 2nd easy dev}`: `lemma_second_easy_dev_lower_of_le`,
  `lemma_second_easy_dev_upper_of_le`, `lemma_second_easy_dev`.

## Formalization Notes

* In the proof of `\label{lemma: large deviation}`, the Taylor expansion of `g(x)` around `x = 1`
  has third derivative `g'''(1) = -(A - B)^3 / 4` rather than `-(A - B)^3`, so the source's
  ratio `G(x)` can exceed `1` near `x = 1` when `(A - B)^2 > 4 B`. The lemma statement itself
  remains true and is proved directly here via quadratic-tilt exponential MGF bounds
  (`largeDeviationRate`), giving `G x < 1` for all `x ∈ (0, 1)` and all `y > 1`.
* In the proof of `\label{lemma: 2nd easy dev}`, the upper-tail display omits the minus sign in
  the exponent (`exp(γ(y) ...)` instead of `exp(-γ(y) ...)`), whereas the lemma statement has
  the correct negative exponent.
-/

@[expose] public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Chord convexity of `exp` and elementary Taylor remainder bounds -/

section ElementaryBounds

/-- **Equation (`prop 3.1`)**: for every `0 ≤ a ≤ 1` and `θ : ℝ`,
`exp (a * θ) - 1 ≤ a * (exp θ - 1)`. -/
theorem exp_mul_sub_one_le_mul_exp_sub_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (θ : ℝ) :
    Real.exp (a * θ) - 1 ≤ a * (Real.exp θ - 1) := by
  have h := ProbabilityTheory.exp_mul_le_one_add_mul_exp_sub_one ⟨ha0, ha1⟩ θ
  rw [mul_comm θ a] at h; linarith

private lemma exp_le_one_add_add_sq_div_two_of_nonpos {w : ℝ} (hw : w ≤ 0) :
    Real.exp w ≤ 1 + w + w ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 - Real.exp t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 + t - Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    convert (h1.add h2).sub (Real.hasDerivAt_exp t) using 1
  have hanti : Antitone f := antitone_of_deriv_nonpos
    (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp t])
  have hle := hanti hw
  dsimp only [f] at hle
  norm_num at hle; linarith

private lemma exp_le_one_add_add_sq_of_mem_Icc {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    Real.exp w ≤ 1 + w + w ^ 2 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  let g : ℝ → ℝ := fun t ↦ 1 + 2 * t - Real.exp t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (2 - Real.exp t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
    exact hlin.sub (Real.hasDerivAt_exp t)
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      ((continuous_const.add (continuous_const.mul continuous_id)).sub
        Real.continuous_exp |>.continuousOn)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hg_deriv t).deriv]
    linarith [Real.exp_le_exp.mpr ht.2.le]
  let f : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 - Real.exp t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (h1.add h2).sub (Real.hasDerivAt_exp t) using 1
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (((continuous_const.add continuous_id).add (continuous_id.pow 2)).sub
        Real.continuous_exp |>.continuousOn)
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hf_deriv t).deriv]
    have hle := hg_mono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
    rw [show g 0 = 0 by simp [g]] at hle; exact hle
  have hle := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hw0, hw1⟩ hw0
  dsimp only [f] at hle; norm_num at hle; linarith

private lemma sub_sq_div_two_le_log_one_add {z : ℝ} (hz : 0 ≤ z) :
    z - z ^ 2 / 2 ≤ Real.log (1 + z) := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt h (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have ht1 : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using h1.log ht1.ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := (hasDerivAt_id t).sub h2
    convert hlog.sub hpoly using 1
    field_simp [ht1.ne']; ring
  have hcont : ContinuousOn h (Set.Ici (0 : ℝ)) := fun t ht ↦ by
    have ht1 : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    exact (((continuousAt_const.add continuousAt_id).log ht1).sub
      (continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2))).continuousWithinAt
  have hmono : MonotoneOn h (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ (hderiv t (Set.mem_Ici.mpr ht.le)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht; rw [(hderiv t (Set.mem_Ici.mpr ht.le)).deriv]
      have ht1 : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      positivity
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  dsimp only [h] at hle; norm_num at hle; linarith


end ElementaryBounds

/-! ### 2. Lemma 3.3: Maximum of the exponential combination ratio -/

section RatioOfExponential

/-- The exponential ratio `f_{a,b}(p) = (p e^a + (1 - p) e^b) / exp (p a + (1 - p) b)`. -/
noncomputable def ratioExp (a b p : ℝ) : ℝ :=
  (p * Real.exp a + (1 - p) * Real.exp b) / Real.exp (p * a + (1 - p) * b)

/-- Definitional unfolding of `ratioExp`. -/
theorem ratioExp_def (a b p : ℝ) :
    ratioExp a b p = (p * Real.exp a + (1 - p) * Real.exp b) / Real.exp (p * a + (1 - p) * b) :=
  rfl

/-- The maximizing convex-combination parameter `p₀ = (1 - exp (-(b - a)))⁻¹ - (b - a)⁻¹`. -/
noncomputable def ratioExpOptP (a b : ℝ) : ℝ :=
  (1 - Real.exp (-(b - a)))⁻¹ - (b - a)⁻¹

/-- Definitional unfolding of `ratioExpOptP`. -/
theorem ratioExpOptP_def (a b : ℝ) :
    ratioExpOptP a b = (1 - Real.exp (-(b - a)))⁻¹ - (b - a)⁻¹ := rfl

private lemma one_sub_exp_neg_ne_zero {d : ℝ} (hd : d ≠ 0) : 1 - Real.exp (-d) ≠ 0 := by
  intro h0; rw [sub_eq_zero] at h0
  exact hd (neg_eq_zero.mp (Real.exp_injective (h0.symm.trans Real.exp_zero.symm)))

private lemma ratioExpOptP_pos_aux {d : ℝ} (hd : d ≠ 0) :
    0 < (1 - Real.exp (-d))⁻¹ - d⁻¹ := by
  have hexp_gt : 1 - d < Real.exp (-d) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hd)]
  have h1 := one_sub_exp_neg_ne_zero hd
  have hid : (1 - Real.exp (-d))⁻¹ - d⁻¹ =
      (d - (1 - Real.exp (-d))) / (d * (1 - Real.exp (-d))) := by
    field_simp [hd, h1]
  rw [hid]
  refine div_pos (by linarith) ?_
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hneg)))
  · exact mul_pos hpos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos)))

private lemma one_sub_ratioExpOptP_eq {d : ℝ} (hd : d ≠ 0) :
    1 - ((1 - Real.exp (-d))⁻¹ - d⁻¹) = (1 - Real.exp d)⁻¹ - (-d)⁻¹ := by
  have h1 : 1 - Real.exp (-d) ≠ 0 := one_sub_exp_neg_ne_zero hd
  have h2 : 1 - Real.exp d ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0
    exact hd (Real.exp_injective (h0.symm.trans Real.exp_zero.symm))
  have h1' : Real.exp d - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ h2 (by linarith)
  have hmul : (1 - Real.exp (-d))⁻¹ = Real.exp d / (Real.exp d - 1) := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos d).ne', h1']
  have h2' : (1 - Real.exp d)⁻¹ = -(Real.exp d - 1)⁻¹ := by
    field_simp [h2, h1']; ring
  rw [hmul, h2']
  field_simp [hd, h1']
  ring

private lemma ratioExpOptP_linear_comb {d : ℝ} (hd : d ≠ 0) :
    ((1 - Real.exp (-d))⁻¹ - d⁻¹) + (1 - ((1 - Real.exp (-d))⁻¹ - d⁻¹)) * Real.exp d =
      (Real.exp d - 1) / d := by
  have h1' : Real.exp d - 1 ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0
    exact hd (Real.exp_injective (h0.trans Real.exp_zero.symm))
  have hmul : (1 - Real.exp (-d))⁻¹ = Real.exp d / (Real.exp d - 1) := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos d).ne', h1']
  rw [hmul]
  field_simp [hd, h1']
  ring

/-- For `a ≠ b`, the optimizer `ratioExpOptP a b` lies strictly in `(0, 1)`. -/
theorem ratioExpOptP_mem_Ioo {a b : ℝ} (hab : a ≠ b) : ratioExpOptP a b ∈ Set.Ioo (0 : ℝ) 1 := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨ratioExpOptP_pos_aux hd, ?_⟩
  rw [← sub_pos, ratioExpOptP_def, one_sub_ratioExpOptP_eq hd]
  simpa using ratioExpOptP_pos_aux (neg_ne_zero.mpr hd)

/-- For `a ≠ b`, the optimizer `ratioExpOptP a b` lies in `[0, 1]`. -/
theorem ratioExpOptP_mem_Icc {a b : ℝ} (hab : a ≠ b) : ratioExpOptP a b ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (ratioExpOptP_mem_Ioo hab)

/-- **Closed form at `p₀` (Lemma 3.3)**: for `a ≠ b`,
`ratioExp a b (ratioExpOptP a b) =
  ((exp (b - a) - 1) / (b - a)) / exp ((b - a) + 1 - (b - a) / (1 - exp (-(b - a))))`. -/
theorem ratioExp_opt_eq {a b : ℝ} (hab : a ≠ b) :
    ratioExp a b (ratioExpOptP a b) =
      ((Real.exp (b - a) - 1) / (b - a)) /
        Real.exp ((b - a) + 1 - (b - a) / (1 - Real.exp (-(b - a)))) := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1n := one_sub_exp_neg_ne_zero hd
  have hmul : Real.exp a * Real.exp (b - a) = Real.exp b := by rw [← Real.exp_add]; congr 1; ring
  have hnum : ratioExpOptP a b * Real.exp a + (1 - ratioExpOptP a b) * Real.exp b =
      Real.exp a * ((Real.exp (b - a) - 1) / (b - a)) := by
    rw [← hmul, ← ratioExpOptP_linear_comb hd, ratioExpOptP_def]; ring
  have hexp_arg : ratioExpOptP a b * a + (1 - ratioExpOptP a b) * b =
      a + ((b - a) + 1 - (b - a) / (1 - Real.exp (-(b - a)))) := by
    rw [ratioExpOptP_def]; field_simp [hd, h1n]; ring
  rw [ratioExp_def, hnum, hexp_arg, Real.exp_add]
  field_simp [(Real.exp_pos a).ne', (Real.exp_pos _).ne']

/-- **Global maximization of `ratioExp` (Lemma 3.3)**: for `a ≠ b` and every `p : ℝ`,
`ratioExp a b p ≤ ratioExp a b (ratioExpOptP a b)`. -/
theorem ratioExp_le_ratioExp_opt {a b : ℝ} (hab : a ≠ b) (p : ℝ) :
    ratioExp a b p ≤ ratioExp a b (ratioExpOptP a b) := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1n := one_sub_exp_neg_ne_zero hd
  set p₀ : ℝ := ratioExpOptP a b
  have hL_pos : 0 < (Real.exp (b - a) - 1) / (b - a) := by
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg)) hneg
    · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)) hpos
  have hmul : Real.exp a * Real.exp (b - a) = Real.exp b := by rw [← Real.exp_add]; congr 1; ring
  have hp0_val : p₀ + (1 - p₀) * Real.exp (b - a) = (Real.exp (b - a) - 1) / (b - a) :=
    ratioExpOptP_linear_comb hd
  have hnum_p : p * Real.exp a + (1 - p) * Real.exp b =
      Real.exp a * ((Real.exp (b - a) - 1) / (b - a)) * (1 - (p - p₀) * (b - a)) := by
    have hp_val : p + (1 - p) * Real.exp (b - a) =
        ((Real.exp (b - a) - 1) / (b - a)) * (1 - (p - p₀) * (b - a)) := by
      calc p + (1 - p) * Real.exp (b - a)
          = (p₀ + (1 - p₀) * Real.exp (b - a)) - (p - p₀) * (Real.exp (b - a) - 1) := by ring
        _ = (Real.exp (b - a) - 1) / (b - a) - (p - p₀) * (Real.exp (b - a) - 1) := by rw [hp0_val]
        _ = ((Real.exp (b - a) - 1) / (b - a)) * (1 - (p - p₀) * (b - a)) := by field_simp [hd]
    calc p * Real.exp a + (1 - p) * Real.exp b
        = Real.exp a * (p + (1 - p) * Real.exp (b - a)) := by rw [← hmul]; ring
      _ = Real.exp a * ((Real.exp (b - a) - 1) / (b - a)) * (1 - (p - p₀) * (b - a)) := by
          rw [hp_val]; ring
  have hexp_p : p * a + (1 - p) * b =
      (a + ((b - a) + 1 - (b - a) / (1 - Real.exp (-(b - a))))) - (p - p₀) * (b - a) := by
    dsimp only [p₀, ratioExpOptP]; field_simp [hd, h1n]; ring
  have hratio : ratioExp a b p =
      ratioExp a b p₀ * ((1 - (p - p₀) * (b - a)) * Real.exp ((p - p₀) * (b - a))) := by
    rw [ratioExp_def, hnum_p, hexp_p,
      Real.exp_sub (a + ((b - a) + 1 - (b - a) / (1 - Real.exp (-(b - a))))) ((p - p₀) * (b - a)),
      Real.exp_add, ratioExp_opt_eq hab]
    field_simp [(Real.exp_pos a).ne', (Real.exp_pos _).ne']
  have hcore : (1 - (p - p₀) * (b - a)) * Real.exp ((p - p₀) * (b - a)) ≤ 1 := by
    have h2 : 1 - (p - p₀) * (b - a) ≤ Real.exp (-((p - p₀) * (b - a))) := by
      linarith [Real.add_one_le_exp (-((p - p₀) * (b - a)))]
    calc (1 - (p - p₀) * (b - a)) * Real.exp ((p - p₀) * (b - a))
        ≤ Real.exp (-((p - p₀) * (b - a))) * Real.exp ((p - p₀) * (b - a)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hopt_nn : 0 ≤ ratioExp a b p₀ := by
    rw [ratioExp_opt_eq hab]; exact div_nonneg hL_pos.le (Real.exp_pos _).le
  rw [hratio]
  exact (mul_le_mul_of_nonneg_left hcore hopt_nn).trans_eq (mul_one _)

/-- On `[0, 1]`, `ratioExp a b` attains its maximum at `ratioExpOptP a b`. -/
theorem isMaxOn_ratioExp_Icc {a b : ℝ} (hab : a ≠ b) :
    IsMaxOn (ratioExp a b) (Set.Icc (0 : ℝ) 1) (ratioExpOptP a b) :=
  fun p _ ↦ ratioExp_le_ratioExp_opt hab p

/-- Exact value of the supremum `sSup (ratioExp a b '' Set.Icc 0 1)` for `a ≠ b`. -/
theorem sSup_ratioExp_Icc_eq {a b : ℝ} (hab : a ≠ b) :
    sSup (ratioExp a b '' Set.Icc (0 : ℝ) 1) =
      ((Real.exp (b - a) - 1) / (b - a)) /
        Real.exp ((b - a) + 1 - (b - a) / (1 - Real.exp (-(b - a)))) := by
  have hmem : ratioExp a b (ratioExpOptP a b) ∈ ratioExp a b '' Set.Icc (0 : ℝ) 1 :=
    ⟨ratioExpOptP a b, ratioExpOptP_mem_Icc hab, rfl⟩
  have hmax : ∀ y ∈ ratioExp a b '' Set.Icc (0 : ℝ) 1, y ≤ ratioExp a b (ratioExpOptP a b) := by
    rintro y ⟨p, _, rfl⟩; exact ratioExp_le_ratioExp_opt hab p
  rw [csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, hmem⟩ hmax
    fun w hw ↦ ⟨_, hmem, hw⟩, ratioExp_opt_eq hab]

/-- By convexity of `Real.exp`, `1 ≤ ratioExp a b p` for all `p ∈ [0, 1]`. -/
theorem one_le_ratioExp_of_mem_Icc (a b : ℝ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ ratioExp a b p := by
  rw [ratioExp_def, one_le_div (Real.exp_pos _)]
  simpa [smul_eq_mul] using
    convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) hp.1 (sub_nonneg.mpr hp.2) (add_sub_cancel p 1)

end RatioOfExponential

/-! ### 3. Lemmas 3.4 and 4.1: Large deviations for binomial-mixture walks -/

section LargeDeviationWalk

/-- Large deviation rate function `γ(x) = x * log x - x + 1` (equal to `bennettRate (x - 1)`). -/
noncomputable def gammaRate (x : ℝ) : ℝ := x * Real.log x - x + 1

/-- Definitional unfolding of `gammaRate`. -/
theorem gammaRate_def (x : ℝ) : gammaRate x = x * Real.log x - x + 1 := rfl

@[simp, grind =] theorem gammaRate_one : gammaRate 1 = 0 := by simp [gammaRate_def]
@[simp, grind =] theorem gammaRate_zero : gammaRate 0 = 1 := by simp [gammaRate_def]

/-- Relationship between `gammaRate` and `ProbabilityTheory.bennettRate`. -/
theorem gammaRate_eq_bennettRate (x : ℝ) :
    gammaRate x = ProbabilityTheory.bennettRate (x - 1) := by
  rw [gammaRate_def, ProbabilityTheory.bennettRate_def]
  ring_nf

/-- `gammaRate x ≥ 0` for all `x ≥ 0`. -/
theorem gammaRate_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gammaRate x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [gammaRate_eq_bennettRate]
    exact ProbabilityTheory.bennettRate_nonneg_of_gt_neg_one (by linarith)

/-- `gammaRate x > 0` for all `x > 0` with `x ≠ 1`. -/
theorem gammaRate_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) : 0 < gammaRate x := by
  have hlog : Real.log x⁻¹ < x⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr hx0) fun hinv ↦
      hx1 (inv_injective (by simpa using hinv))
  rw [Real.log_inv] at hlog
  have hmul : -(x * Real.log x) < 1 - x := by
    have hstep := mul_lt_mul_of_pos_left hlog hx0
    have hcancel : x * (x⁻¹ - 1) = 1 - x := by field_simp [hx0.ne']
    linarith
  rw [gammaRate_def]; linarith

/-- Explicit rate base function `G(x)` for Lemma 3.4 parameterized by lower and upper step-mean
bounds `0 < B₀ ≤ A₀`:
* for `x < 1`: `exp (-B₀ * (1 - x) ^ 2 / (2 * (1 + A₀)))`,
* for `x = 1`: `1`,
* for `x > 1`: `exp (-B₀ * z(x) * (x - 1) / 2)` where
  `z(x) = min (1 / (2 * (A₀ + 1))) ((x - 1) / (2 * (A₀ + x / 2)))`. -/
noncomputable def largeDeviationRate (B₀ A₀ x : ℝ) : ℝ :=
  if x < 1 then
    Real.exp (-B₀ * (1 - x) ^ 2 / (2 * (1 + A₀)))
  else if 1 < x then
    let z := min (1 / (2 * (A₀ + 1))) ((x - 1) / (2 * (A₀ + x / 2)))
    Real.exp (-B₀ * z * (x - 1) / 2)
  else
    1

/-- Formula for `largeDeviationRate` when `x < 1`. -/
theorem largeDeviationRate_of_lt_one {B₀ A₀ x : ℝ} (hx : x < 1) :
    largeDeviationRate B₀ A₀ x = Real.exp (-B₀ * (1 - x) ^ 2 / (2 * (1 + A₀))) := by
  simp [largeDeviationRate, hx]

/-- Formula for `largeDeviationRate` when `1 < x`. -/
theorem largeDeviationRate_of_one_lt {B₀ A₀ x : ℝ} (hx : 1 < x) :
    largeDeviationRate B₀ A₀ x =
      Real.exp (-B₀ * min (1 / (2 * (A₀ + 1))) ((x - 1) / (2 * (A₀ + x / 2))) * (x - 1) / 2) := by
  simp [largeDeviationRate, not_lt.mpr hx.le, hx]

/-- `largeDeviationRate B₀ A₀ x` is strictly positive everywhere. -/
theorem largeDeviationRate_pos (B₀ A₀ x : ℝ) : 0 < largeDeviationRate B₀ A₀ x := by
  unfold largeDeviationRate; split_ifs <;> positivity

/-- For `0 < B₀`, `0 ≤ A₀`, and `x < 1`, `largeDeviationRate B₀ A₀ x < 1`. -/
theorem largeDeviationRate_lt_one_of_lt_one {B₀ A₀ x : ℝ} (hB : 0 < B₀) (hA : 0 ≤ A₀)
    (hx : x < 1) : largeDeviationRate B₀ A₀ x < 1 := by
  rw [largeDeviationRate_of_lt_one hx, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hB) (sq_pos_of_pos (sub_pos.mpr hx))) (by linarith)

/-- For `0 < B₀`, `0 ≤ A₀`, and `1 < y`, `largeDeviationRate B₀ A₀ y < 1`. -/
theorem largeDeviationRate_lt_one_of_one_lt {B₀ A₀ y : ℝ} (hB : 0 < B₀) (hA : 0 ≤ A₀)
    (hy : 1 < y) : largeDeviationRate B₀ A₀ y < 1 := by
  rw [largeDeviationRate_of_one_lt hy, Real.exp_lt_one_iff]
  have hz : 0 < min (1 / (2 * (A₀ + 1))) ((y - 1) / (2 * (A₀ + y / 2))) :=
    lt_min (by positivity) (div_pos (sub_pos.mpr hy) (by linarith))
  have hnum_neg : -B₀ * min (1 / (2 * (A₀ + 1))) ((y - 1) / (2 * (A₀ + y / 2))) * (y - 1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hB) hz) (sub_pos.mpr hy)
  linarith

/-- As `y → ∞`, `largeDeviationRate B₀ A₀ y → 0`. -/
theorem tendsto_largeDeviationRate_atTop {B₀ A₀ : ℝ} (hB : 0 < B₀) (hA : 0 ≤ A₀) :
    Tendsto (largeDeviationRate B₀ A₀) atTop (𝓝 0) := by
  set c₀ : ℝ := 1 / (2 * (A₀ + 1))
  have hratio : Tendsto (fun y : ℝ ↦ (y - 1) / (2 * (A₀ + y / 2))) atTop (𝓝 1) := by
    have hrew : (fun y : ℝ ↦ (y - 1) / (2 * (A₀ + y / 2))) =ᶠ[atTop]
        fun y : ℝ ↦ (1 - 1 / y) / (2 * (A₀ / y + 1 / 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      field_simp [hy.ne']
    refine Tendsto.congr' hrew.symm ?_
    have hinv : Tendsto (fun y : ℝ ↦ 1 / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hAinv : Tendsto (fun y : ℝ ↦ A₀ / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hnum : Tendsto (fun y : ℝ ↦ 1 - 1 / y) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hden : Tendsto (fun y : ℝ ↦ 2 * (A₀ / y + 1 / 2)) atTop (𝓝 (2 * (0 + 1 / 2))) :=
      (hAinv.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))).const_mul 2
    simpa [Pi.div_def] using hnum.div hden (by norm_num)
  have hc₀_lt : c₀ < 1 := by dsimp only [c₀]; rw [div_lt_one (by linarith)]; linarith
  have hmin : ∀ᶠ y : ℝ in atTop, min c₀ ((y - 1) / (2 * (A₀ + y / 2))) = c₀ := by
    filter_upwards [hratio.eventually (Ioi_mem_nhds hc₀_lt)] with y hy
    exact min_eq_left (Set.mem_Ioi.mp hy).le
  have hexp_lim : Tendsto (fun y : ℝ ↦ Real.exp (-B₀ * c₀ * (y - 1) / 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hmul : Tendsto (fun y : ℝ ↦ (B₀ * c₀ / 2) * (y - 1)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
    exact (Filter.tendsto_neg_atTop_atBot.comp hmul).congr fun y ↦ by dsimp; ring
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hmin] with y hy1 hymin
  rw [largeDeviationRate_of_one_lt hy1]
  change _ = Real.exp (-B₀ * min c₀ ((y - 1) / (2 * (A₀ + y / 2))) * (y - 1) / 2)
  rw [hymin]

/-- Single-step weighted binomial mixture variable: given a type assignment `B : Ω → Fin m`,
type weights `u : Fin m → ℝ`, and edge-count variables `Y : Fin m → Fin m → Ω → ℕ`, returns
`∑ k, 1_{B = k} * ∑ l, u l * Y k l`. -/
noncomputable def weightedBinomialStep {Ω : Type*} {m : ℕ} (u : Fin m → ℝ) (B : Ω → Fin m)
    (Y : Fin m → Fin m → Ω → ℕ) (ω : Ω) : ℝ :=
  ∑ k : Fin m, ({ω' | B ω' = k}).indicator (fun ω' ↦ ∑ l : Fin m, u l * (Y k l ω' : ℝ)) ω

/-- Definitional unfolding of `weightedBinomialStep`. -/
theorem weightedBinomialStep_def {Ω : Type*} {m : ℕ} (u : Fin m → ℝ) (B : Ω → Fin m)
    (Y : Fin m → Fin m → Ω → ℕ) (ω : Ω) :
    weightedBinomialStep u B Y ω =
      ∑ k : Fin m, ({ω' | B ω' = k}).indicator (fun ω' ↦ ∑ l : Fin m, u l * (Y k l ω' : ℝ)) ω :=
  rfl

/-- Pointwise evaluation of `weightedBinomialStep` at `k = B ω`. -/
@[simp, grind =]
theorem weightedBinomialStep_eq_apply {Ω : Type*} {m : ℕ} (u : Fin m → ℝ) (B : Ω → Fin m)
    (Y : Fin m → Fin m → Ω → ℕ) (ω : Ω) :
    weightedBinomialStep u B Y ω = ∑ l : Fin m, u l * (Y (B ω) l ω : ℝ) := by
  rw [weightedBinomialStep_def, Finset.sum_eq_single (B ω)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

section WeightedStepProperties

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma aemeasurable_real_of_hasLaw_binomial {Y : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hY : HasLaw Y Bin(n, p) μ) : AEMeasurable (fun ω ↦ (Y ω : ℝ)) μ :=
  Nat.mono_cast.measurable.comp_aemeasurable hY.aemeasurable

private lemma integrable_real_of_hasLaw_binomial [IsProbabilityMeasure μ] {Y : Ω → ℕ} {n : ℕ}
    {p : unitInterval} (hY : HasLaw Y Bin(n, p) μ) : Integrable (fun ω ↦ (Y ω : ℝ)) μ := by
  refine Integrable.of_mem_Icc 0 (n : ℝ) (aemeasurable_real_of_hasLaw_binomial hY) ?_
  filter_upwards [ae_le_of_hasLaw_binomial hY] with ω hω
  exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hω⟩

private lemma hasLaw_real_of_hasLaw_binomial {Y : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hY : HasLaw Y Bin(n, p) μ) : HasLaw (fun ω ↦ (Y ω : ℝ)) Bin(ℝ, n, p) μ :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).fun_comp hY

private lemma integrable_weightedSum [IsProbabilityMeasure μ] {m : ℕ} {u : Fin m → ℝ}
    {N : Fin m → ℕ} {p : Fin m → Fin m → unitInterval} {Y : Fin m → Fin m → Ω → ℕ}
    (hY_law : ∀ k l, HasLaw (Y k l) Bin(N l, p k l) μ) (k : Fin m) :
    Integrable (fun ω ↦ ∑ l : Fin m, u l * (Y k l ω : ℝ)) μ :=
  integrable_finsetSum _ fun l _ ↦ (integrable_real_of_hasLaw_binomial (hY_law k l)).const_mul _

private lemma integrable_exp_mul_weightedSum [IsProbabilityMeasure μ] {m : ℕ} {u : Fin m → ℝ}
    {N : Fin m → ℕ} {p : Fin m → Fin m → unitInterval} {Y : Fin m → Fin m → Ω → ℕ}
    (hY_law : ∀ k l, HasLaw (Y k l) Bin(N l, p k l) μ)
    (hY_indep : ∀ k, iIndepFun (fun l ω ↦ Y k l ω) μ) (k : Fin m) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * ∑ l : Fin m, u l * (Y k l ω : ℝ))) μ := by
  have hcast_indep : iIndepFun (fun l ω ↦ u l * (Y k l ω : ℝ)) μ := by
    simpa [Function.comp_def] using
      (hY_indep k).comp (fun l (n : ℕ) ↦ u l * (n : ℝ)) (fun _ ↦ Measurable.of_discrete)
  simpa [Finset.sum_apply] using
    hcast_indep.integrable_exp_mul_sum_of_aemeasurable
      (fun l _ ↦ (aemeasurable_real_of_hasLaw_binomial (hY_law k l)).const_mul _)
      fun l _ ↦ by
        simpa [mul_assoc] using integrable_exp_mul_of_hasLaw_map_cast_binomial
          (hasLaw_real_of_hasLaw_binomial (hY_law k l)) (θ * u l)

private lemma sum_measureReal_eq_one [IsProbabilityMeasure μ] {m : ℕ} {B : Ω → Fin m}
    (hB : Measurable B) : ∑ k : Fin m, μ.real {ω | B ω = k} = 1 := by
  have huniv : (⋃ k ∈ (Finset.univ : Finset (Fin m)), {ω | B ω = k}) = Set.univ := by ext ω; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) fun k ↦ {ω | B ω = k} := by
    intro k _ l _ hkl
    rw [Function.onFun, Set.disjoint_left]
    intro ω hk hl; exact hkl (hk.symm.trans hl)
  have hm := measureReal_biUnion_finset (μ := μ) hdisj
    (fun k _ ↦ hB (measurableSet_singleton k)) (fun _ _ ↦ measure_ne_top _ _)
  rw [huniv, probReal_univ] at hm; exact hm.symm

/-- Expectation of a single weighted binomial step `weightedBinomialStep u B Y`. -/
theorem integral_weightedBinomialStep [IsProbabilityMeasure μ] {m : ℕ} (u : Fin m → ℝ)
    {N : Fin m → ℕ} {p : Fin m → Fin m → unitInterval} {B : Ω → Fin m}
    {Y : Fin m → Fin m → Ω → ℕ} (hB : Measurable B)
    (hY_law : ∀ k l, HasLaw (Y k l) Bin(N l, p k l) μ)
    (hBY_indep : ∀ k, IndepFun B (fun ω l ↦ Y k l ω) μ) :
    ∫ ω, weightedBinomialStep u B Y ω ∂μ =
      ∑ k : Fin m, μ.real {ω | B ω = k} * ∑ l : Fin m, (N l : ℝ) * (p k l : ℝ) * u l := by
  let F : Fin m → Ω → ℝ := fun k ω ↦
    ({ω' | B ω' = k}).indicator (fun ω' ↦ ∑ l : Fin m, u l * (Y k l ω' : ℝ)) ω
  have hrew : (fun ω ↦ weightedBinomialStep u B Y ω) = fun ω ↦ ∑ k : Fin m, F k ω := by
    ext ω; rw [weightedBinomialStep_def]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin m)), Integrable (F k) μ :=
    fun k _ ↦ (integrable_weightedSum hY_law k).indicator (hB (measurableSet_singleton k))
  have hsum := integral_finsetSum (Finset.univ : Finset (Fin m)) hint
  rw [hrew, hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let f : Fin m → ℝ := fun j ↦ if j = k then 1 else 0
  let g : (Fin m → ℕ) → ℝ := fun v ↦ ∑ l : Fin m, u l * (v l : ℝ)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hg_meas : Measurable g := Measurable.of_discrete
  have hY_aem : AEMeasurable (fun ω l ↦ Y k l ω) μ :=
    aemeasurable_pi_iff.mpr fun l ↦ (hY_law k l).aemeasurable
  have hind_eq : F k = fun ω ↦ (f ∘ B) ω * (g ∘ fun ω l ↦ Y k l ω) ω := by
    ext ω; by_cases hk : B ω = k <;> simp [F, f, g, hk]
  have hcomp_indep : (f ∘ B) ⟂ᵢ[μ] (g ∘ fun ω l ↦ Y k l ω) :=
    ProbabilityTheory.IndepFun.comp (hBY_indep k) hf_meas hg_meas
  rw [hind_eq, ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hcomp_indep
    (hf_meas.comp hB).aestronglyMeasurable
    (hg_meas.comp_aemeasurable hY_aem).aestronglyMeasurable]
  have hEf : ∫ ω, (f ∘ B) ω ∂μ = μ.real {ω | B ω = k} := by
    have hf_ind : (f ∘ B) = ({ω | B ω = k}).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hk : B ω = k <;> simp [f, hk]
    rw [hf_ind]
    exact integral_indicator_one (hB (measurableSet_singleton k))
  have hEg : ∫ ω, (g ∘ fun ω l ↦ Y k l ω) ω ∂μ =
      ∑ l : Fin m, (N l : ℝ) * (p k l : ℝ) * u l := by
    dsimp only [Function.comp_def, g]
    rw [integral_finsetSum _ fun l _ ↦
      (integrable_real_of_hasLaw_binomial (hY_law k l)).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul,
      integral_of_hasLaw_binomial (hasLaw_real_of_hasLaw_binomial (hY_law k l))]
    ring
  rw [hEf, hEg]

/-- Exponential integrability of `weightedBinomialStep u B Y` across all `θ : ℝ`. -/
theorem integrable_exp_mul_weightedBinomialStep [IsProbabilityMeasure μ] {m : ℕ} (u : Fin m → ℝ)
    {N : Fin m → ℕ} {p : Fin m → Fin m → unitInterval} {B : Ω → Fin m}
    {Y : Fin m → Fin m → Ω → ℕ} (hB : Measurable B)
    (hY_law : ∀ k l, HasLaw (Y k l) Bin(N l, p k l) μ)
    (hY_indep : ∀ k, iIndepFun (fun l ω ↦ Y k l ω) μ) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * weightedBinomialStep u B Y ω)) μ := by
  have hrew : (fun ω ↦ Real.exp (θ * weightedBinomialStep u B Y ω)) =
      fun ω ↦ ∑ k : Fin m, ({ω' | B ω' = k}).indicator
        (fun ω' ↦ Real.exp (θ * ∑ l : Fin m, u l * (Y k l ω' : ℝ))) ω := by
    ext ω; symm
    rw [Finset.sum_eq_single (B ω)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hrew]
  exact integrable_finsetSum _ fun k _ ↦
    (integrable_exp_mul_weightedSum hY_law hY_indep k θ).indicator (hB (measurableSet_singleton k))

/-- **Single-step MGF bound (Equation `ineq: moment 2`)**: for `0 ≤ u l ≤ 1`,
`mgf (weightedBinomialStep u B Y) μ θ ≤ ∑ k, μ.real {B = k} * exp (U k * (exp θ - 1))`
where `U k = ∑ l, N l * p k l * u l`, for every `θ : ℝ`. -/
theorem mgf_weightedBinomialStep_le [IsProbabilityMeasure μ] {m : ℕ} {u : Fin m → ℝ}
    (hu0 : ∀ l, 0 ≤ u l) (hu1 : ∀ l, u l ≤ 1) {N : Fin m → ℕ}
    {p : Fin m → Fin m → unitInterval} {B : Ω → Fin m} {Y : Fin m → Fin m → Ω → ℕ}
    (hB : Measurable B) (hY_law : ∀ k l, HasLaw (Y k l) Bin(N l, p k l) μ)
    (hY_indep : ∀ k, iIndepFun (fun l ω ↦ Y k l ω) μ)
    (hBY_indep : ∀ k, IndepFun B (fun ω l ↦ Y k l ω) μ) (θ : ℝ) :
    mgf (weightedBinomialStep u B Y) μ θ ≤
      ∑ k : Fin m, μ.real {ω | B ω = k} *
        Real.exp ((∑ l : Fin m, (N l : ℝ) * (p k l : ℝ) * u l) * (Real.exp θ - 1)) := by
  let F : Fin m → Ω → ℝ := fun k ω ↦
    ({ω' | B ω' = k}).indicator
      (fun ω' ↦ Real.exp (θ * ∑ l : Fin m, u l * (Y k l ω' : ℝ))) ω
  have hrew : (fun ω ↦ Real.exp (θ * weightedBinomialStep u B Y ω)) =
      fun ω ↦ ∑ k : Fin m, F k ω := by
    ext ω; symm; rw [Finset.sum_eq_single (B ω)]
    · simp [F]
    · intro k _ hk; simp [F, Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin m)), Integrable (F k) μ :=
    fun k _ ↦ (integrable_exp_mul_weightedSum hY_law hY_indep k θ).indicator
      (hB (measurableSet_singleton k))
  have hsum := integral_finsetSum (Finset.univ : Finset (Fin m)) hint
  rw [mgf, hrew, hsum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let f : Fin m → ℝ := fun j ↦ if j = k then 1 else 0
  let g : (Fin m → ℕ) → ℝ := fun v ↦ Real.exp (θ * ∑ l : Fin m, u l * (v l : ℝ))
  have hf_meas : Measurable f := Measurable.of_discrete
  have hg_meas : Measurable g := Measurable.of_discrete
  have hY_aem : AEMeasurable (fun ω l ↦ Y k l ω) μ :=
    aemeasurable_pi_iff.mpr fun l ↦ (hY_law k l).aemeasurable
  have hind_eq : F k = fun ω ↦ (f ∘ B) ω * (g ∘ fun ω l ↦ Y k l ω) ω := by
    ext ω; by_cases hk : B ω = k <;> simp [F, f, g, hk]
  have hcomp_indep : (f ∘ B) ⟂ᵢ[μ] (g ∘ fun ω l ↦ Y k l ω) :=
    ProbabilityTheory.IndepFun.comp (hBY_indep k) hf_meas hg_meas
  rw [hind_eq, ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hcomp_indep
    (hf_meas.comp hB).aestronglyMeasurable
    (hg_meas.comp_aemeasurable hY_aem).aestronglyMeasurable]
  have hEf : ∫ ω, (f ∘ B) ω ∂μ = μ.real {ω | B ω = k} := by
    have hf_ind : (f ∘ B) = ({ω | B ω = k}).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hk : B ω = k <;> simp [f, hk]
    rw [hf_ind]
    exact integral_indicator_one (hB (measurableSet_singleton k))
  change (∫ ω, (f ∘ B) ω ∂μ) * ∫ ω, g (fun l ↦ Y k l ω) ∂μ ≤ _
  rw [hEf]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have hcast_indep : iIndepFun (fun l ω ↦ u l * (Y k l ω : ℝ)) μ := by
    simpa [Function.comp_def] using
      (hY_indep k).comp (fun l (n : ℕ) ↦ u l * (n : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmgf_prod : ∫ ω, g (fun l ↦ Y k l ω) ∂μ =
      ∏ l : Fin m, mgf (fun ω ↦ (Y k l ω : ℝ)) μ (θ * u l) := by
    change mgf (fun ω ↦ ∑ l : Fin m, u l * (Y k l ω : ℝ)) μ θ = _
    rw [hcast_indep.mgf_sum_of_aemeasurable
      fun l _ ↦ (aemeasurable_real_of_hasLaw_binomial (hY_law k l)).const_mul _]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp [mgf, mul_assoc]
  rw [hmgf_prod]
  have hfactor : ∀ l : Fin m,
      mgf (fun ω ↦ (Y k l ω : ℝ)) μ (θ * u l) ≤
        Real.exp ((N l : ℝ) * (p k l : ℝ) * u l * (Real.exp θ - 1)) := fun l ↦ by
    refine (mgf_le_exp_of_hasLaw_map_cast_binomial (hasLaw_real_of_hasLaw_binomial (hY_law k l))
      (θ * u l)).trans (Real.exp_le_exp.mpr ?_)
    have hprop := exp_mul_sub_one_le_mul_exp_sub_one (hu0 l) (hu1 l) θ
    rw [mul_comm (u l) θ] at hprop
    calc (p k l : ℝ) * (N l : ℝ) * (Real.exp (θ * u l) - 1)
        ≤ (p k l : ℝ) * (N l : ℝ) * (u l * (Real.exp θ - 1)) :=
          mul_le_mul_of_nonneg_left hprop (mul_nonneg (p k l).2.1 (Nat.cast_nonneg _))
      _ = (N l : ℝ) * (p k l : ℝ) * u l * (Real.exp θ - 1) := by ring
  calc ∏ l : Fin m, mgf (fun ω ↦ (Y k l ω : ℝ)) μ (θ * u l)
      ≤ ∏ l : Fin m, Real.exp ((N l : ℝ) * (p k l : ℝ) * u l * (Real.exp θ - 1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun l _ ↦ hfactor l
    _ = Real.exp ((∑ l : Fin m, (N l : ℝ) * (p k l : ℝ) * u l) * (Real.exp θ - 1)) := by
        rw [← Real.exp_sum, Finset.sum_mul]

private lemma single_step_lower_mgf_bound {m : ℕ} {q U : Fin m → ℝ} {B₀ A₀ x : ℝ}
    (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k : Fin m, q k = 1) (hB : 0 < B₀) (hA : 0 ≤ A₀)
    (hlo : ∀ k, B₀ ≤ U k) (hhi : ∀ k, U k ≤ A₀) (hx1 : x < 1) :
    let θ := -(1 - x) / (1 + A₀)
    Real.exp (-θ * x * ∑ k : Fin m, q k * U k) *
        ∑ k : Fin m, q k * Real.exp (U k * (Real.exp θ - 1)) ≤
      largeDeviationRate B₀ A₀ x := by
  intro θ
  have h1A : 0 < 1 + A₀ := by linarith
  have hθ_neg : θ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hx1)) h1A
  have hθ_exp : Real.exp θ - 1 ≤ θ + θ ^ 2 / 2 := by
    linarith [exp_le_one_add_add_sq_div_two_of_nonpos hθ_neg.le]
  have hθ_sq : (Real.exp θ - 1) ^ 2 ≤ θ ^ 2 := by
    have h1 : θ ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
    have h2 : Real.exp θ - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr hθ_neg.le)
    nlinarith
  set E : ℝ := ∑ k : Fin m, q k * U k
  have hBE : B₀ ≤ E := by
    calc B₀ = ∑ k : Fin m, q k * B₀ := by rw [← Finset.sum_mul, hq1, one_mul]
      _ ≤ E := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlo k) (hq0 k)
  have hterm : ∀ k : Fin m,
      Real.exp (U k * (Real.exp θ - 1)) ≤ 1 + U k * (θ + (1 + A₀) / 2 * θ ^ 2) := fun k ↦ by
    have hUk0 : 0 ≤ U k := hB.le.trans (hlo k)
    have hw : U k * (Real.exp θ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hUk0 (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hθ_neg.le))
    have hexp_w := exp_le_one_add_add_sq_div_two_of_nonpos hw
    have hlin : U k * (Real.exp θ - 1) ≤ U k * (θ + θ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hθ_exp hUk0
    have hquad : (U k * (Real.exp θ - 1)) ^ 2 / 2 ≤ A₀ * U k * θ ^ 2 / 2 := by
      have h1 : U k ^ 2 ≤ A₀ * U k := by rw [sq]; exact mul_le_mul_of_nonneg_right (hhi k) hUk0
      have h2 := mul_le_mul h1 hθ_sq (sq_nonneg _) (mul_nonneg hA hUk0)
      linarith [show (U k * (Real.exp θ - 1)) ^ 2 = U k ^ 2 * (Real.exp θ - 1) ^ 2 by ring]
    linarith
  have hsum : ∑ k : Fin m, q k * Real.exp (U k * (Real.exp θ - 1)) ≤
      Real.exp (E * (θ + (1 + A₀) / 2 * θ ^ 2)) := by
    calc ∑ k : Fin m, q k * Real.exp (U k * (Real.exp θ - 1))
        ≤ ∑ k : Fin m, q k * (1 + U k * (θ + (1 + A₀) / 2 * θ ^ 2)) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) (hq0 k)
      _ = 1 + E * (θ + (1 + A₀) / 2 * θ ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_one, hq1, ← mul_assoc, ← Finset.sum_mul]
          congr 1
      _ ≤ Real.exp (E * (θ + (1 + A₀) / 2 * θ ^ 2)) := by
          linarith [Real.add_one_le_exp (E * (θ + (1 + A₀) / 2 * θ ^ 2))]
  have hquad_eq : θ * (1 - x) + (1 + A₀) / 2 * θ ^ 2 = -(1 - x) ^ 2 / (2 * (1 + A₀)) := by
    dsimp only [θ]; field_simp [h1A.ne']; ring
  have hexp_le : -θ * x * E + E * (θ + (1 + A₀) / 2 * θ ^ 2) ≤
      -B₀ * (1 - x) ^ 2 / (2 * (1 + A₀)) := by
    have hfac : -θ * x * E + E * (θ + (1 + A₀) / 2 * θ ^ 2) =
        E * (θ * (1 - x) + (1 + A₀) / 2 * θ ^ 2) := by ring
    rw [hfac, hquad_eq]
    have hneg : -(1 - x) ^ 2 / (2 * (1 + A₀)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc E * (-(1 - x) ^ 2 / (2 * (1 + A₀)))
        ≤ B₀ * (-(1 - x) ^ 2 / (2 * (1 + A₀))) := mul_le_mul_of_nonpos_right hBE hneg
      _ = -B₀ * (1 - x) ^ 2 / (2 * (1 + A₀)) := by ring
  rw [largeDeviationRate_of_lt_one hx1]
  calc Real.exp (-θ * x * E) * ∑ k : Fin m, q k * Real.exp (U k * (Real.exp θ - 1))
      ≤ Real.exp (-θ * x * E) * Real.exp (E * (θ + (1 + A₀) / 2 * θ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = Real.exp (-θ * x * E + E * (θ + (1 + A₀) / 2 * θ ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-B₀ * (1 - x) ^ 2 / (2 * (1 + A₀))) := Real.exp_le_exp.mpr hexp_le

private lemma single_step_upper_mgf_bound {m : ℕ} {q U : Fin m → ℝ} {B₀ A₀ y : ℝ}
    (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k : Fin m, q k = 1) (hB : 0 < B₀) (hA : 0 ≤ A₀)
    (hlo : ∀ k, B₀ ≤ U k) (hhi : ∀ k, U k ≤ A₀) (hy : 1 < y) :
    let z := min (1 / (2 * (A₀ + 1))) ((y - 1) / (2 * (A₀ + y / 2)))
    let θ := Real.log (1 + z)
    Real.exp (-θ * y * ∑ k : Fin m, q k * U k) *
        ∑ k : Fin m, q k * Real.exp (U k * (Real.exp θ - 1)) ≤
      largeDeviationRate B₀ A₀ y := by
  intro z θ
  have hz_pos : 0 < z := lt_min (by positivity) (div_pos (sub_pos.mpr hy) (by linarith))
  have hz_le1 : z ≤ 1 / (2 * (A₀ + 1)) := min_le_left _ _
  have hz_le2 : z ≤ (y - 1) / (2 * (A₀ + y / 2)) := min_le_right _ _
  have hexp_θ : Real.exp θ - 1 = z := by simp [θ, Real.exp_log (by linarith : 0 < 1 + z)]
  have hAz : A₀ * z ≤ 1 / 2 := by
    calc A₀ * z ≤ A₀ * (1 / (2 * (A₀ + 1))) := mul_le_mul_of_nonneg_left hz_le1 hA
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  set E : ℝ := ∑ k : Fin m, q k * U k
  have hBE : B₀ ≤ E := by
    calc B₀ = ∑ k : Fin m, q k * B₀ := by rw [← Finset.sum_mul, hq1, one_mul]
      _ ≤ E := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlo k) (hq0 k)
  have hterm : ∀ k : Fin m,
      Real.exp (U k * (Real.exp θ - 1)) ≤ 1 + (1 + A₀ * z) * z * U k := fun k ↦ by
    rw [hexp_θ]
    have hUk0 : 0 ≤ U k := hB.le.trans (hlo k)
    have hw_le : U k * z ≤ A₀ * z := mul_le_mul_of_nonneg_right (hhi k) hz_pos.le
    have hexp_w := exp_le_one_add_add_sq_of_mem_Icc (mul_nonneg hUk0 hz_pos.le) (hw_le.trans hAz)
    have hsq_le : (U k * z) ^ 2 ≤ (A₀ * z) * (U k * z) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hw_le (mul_nonneg hUk0 hz_pos.le)
    linarith
  have hsum : ∑ k : Fin m, q k * Real.exp (U k * (Real.exp θ - 1)) ≤
      Real.exp (E * z * (1 + A₀ * z)) := by
    calc ∑ k : Fin m, q k * Real.exp (U k * (Real.exp θ - 1))
        ≤ ∑ k : Fin m, q k * (1 + (1 + A₀ * z) * z * U k) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) (hq0 k)
      _ = 1 + E * z * (1 + A₀ * z) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_one, hq1]
          have hs : ∑ k : Fin m, q k * ((1 + A₀ * z) * z * U k) = E * z * (1 + A₀ * z) := by
            calc ∑ k : Fin m, q k * ((1 + A₀ * z) * z * U k)
                = ((1 + A₀ * z) * z) * ∑ k : Fin m, q k * U k := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = E * z * (1 + A₀ * z) := by ring
          rw [hs]; ring
      _ ≤ Real.exp (E * z * (1 + A₀ * z)) := by
          linarith [Real.add_one_le_exp (E * z * (1 + A₀ * z))]
  have hlog_ge : z - z ^ 2 / 2 ≤ θ := sub_sq_div_two_le_log_one_add hz_pos.le
  have hrate_in : -θ * y + z * (1 + A₀ * z) ≤ -z * (y - 1) / 2 := by
    have h1 : -θ * y ≤ -(z - z ^ 2 / 2) * y :=
      mul_le_mul_of_nonneg_right (neg_le_neg hlog_ge) (by linarith)
    have h2 : (A₀ + y / 2) * z ≤ (y - 1) / 2 := by
      have hden : 0 < A₀ + y / 2 := by linarith
      calc (A₀ + y / 2) * z ≤ (A₀ + y / 2) * ((y - 1) / (2 * (A₀ + y / 2))) :=
            mul_le_mul_of_nonneg_left hz_le2 hden.le
        _ = (y - 1) / 2 := by field_simp [hden.ne']
    have h3 : -(z - z ^ 2 / 2) * y + z * (1 + A₀ * z) = z * (-(y - 1) + (A₀ + y / 2) * z) := by ring
    have h4 : z * (-(y - 1) + (A₀ + y / 2) * z) ≤ z * (-(y - 1) + (y - 1) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hz_pos.le
    linarith
  have hexp_le : -θ * y * E + E * z * (1 + A₀ * z) ≤ -B₀ * z * (y - 1) / 2 := by
    have hneg : -z * (y - 1) / 2 ≤ 0 := by
      linarith [mul_nonneg hz_pos.le (sub_nonneg.mpr hy.le)]
    calc -θ * y * E + E * z * (1 + A₀ * z)
        = E * (-θ * y + z * (1 + A₀ * z)) := by ring
      _ ≤ E * (-z * (y - 1) / 2) := mul_le_mul_of_nonneg_left hrate_in (hB.le.trans hBE)
      _ ≤ B₀ * (-z * (y - 1) / 2) := mul_le_mul_of_nonpos_right hBE hneg
      _ = -B₀ * z * (y - 1) / 2 := by ring
  rw [largeDeviationRate_of_one_lt hy]
  calc Real.exp (-θ * y * E) * ∑ k : Fin m, q k * Real.exp (U k * (Real.exp θ - 1))
      ≤ Real.exp (-θ * y * E) * Real.exp (E * z * (1 + A₀ * z)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = Real.exp (-θ * y * E + E * z * (1 + A₀ * z)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-B₀ * z * (y - 1) / 2) := Real.exp_le_exp.mpr hexp_le

private lemma sum_weightedBinomialStep_integrable_exp [IsProbabilityMeasure μ]
    (P : GraphModelParams) {t : ℕ} {N : Fin P.m → ℕ} {p : Fin P.m → Fin P.m → unitInterval}
    {B : Fin t → Ω → Fin P.m} {Y : Fin t → Fin P.m → Fin P.m → Ω → ℕ}
    (hB : ∀ i, Measurable (B i)) (hY_law : ∀ i k l, HasLaw (Y i k l) Bin(N l, p k l) μ)
    (hY_indep : ∀ i k, iIndepFun (fun l ω ↦ Y i k l ω) μ)
    {X : Fin t → Ω → ℝ}
    (hX_eq : ∀ i ω, X i ω = weightedBinomialStep P.perronVec (B i) (Y i) ω)
    (hX_indep : iIndepFun X μ) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * ∑ i : Fin t, X i ω)) μ ∧
      (∀ i, Integrable (X i) μ) ∧
      (mgf (fun ω ↦ ∑ i : Fin t, X i ω) μ θ = ∏ i : Fin t, mgf (X i) μ θ) := by
  have hX_fun : ∀ i, X i = weightedBinomialStep P.perronVec (B i) (Y i) := fun i ↦ funext (hX_eq i)
  have hX_int : ∀ i, Integrable (X i) μ := fun i ↦ by
    rw [hX_fun i]
    exact integrable_finsetSum _ fun k _ ↦
      (integrable_weightedSum (hY_law i) k).indicator (hB i (measurableSet_singleton k))
  have hX_aem : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hX_int i).aemeasurable
  have hX_exp : ∀ i ∈ (Finset.univ : Finset (Fin t)),
      Integrable (fun ω ↦ Real.exp (θ * X i ω)) μ := fun i _ ↦ by
    simp_rw [hX_fun i]
    exact integrable_exp_mul_weightedBinomialStep P.perronVec (hB i) (hY_law i) (hY_indep i) θ
  exact ⟨hX_indep.integrable_exp_mul_sum_of_aemeasurable (fun i _ ↦ hX_aem i) hX_exp,
    hX_int, hX_indep.mgf_sum_of_aemeasurable fun i _ ↦ hX_aem i⟩

private lemma perron_eig_row_mul (P : GraphModelParams) (r : ℝ) (k : Fin P.m) :
    ∑ l : Fin P.m, r * P.a l * P.c k l * P.perronVec l = r * P.perronRoot * P.perronVec k := by
  have hrow := congrFun P.lambdaMatrix_mulVec_perronVec k
  have h1 : ∑ l : Fin P.m, P.a l * P.c k l * P.perronVec l = P.perronRoot * P.perronVec k := by
    simpa [Matrix.mulVec, dotProduct, mul_assoc] using hrow
  calc ∑ l : Fin P.m, r * P.a l * P.c k l * P.perronVec l
      = r * ∑ l : Fin P.m, P.a l * P.c k l * P.perronVec l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = r * (P.perronRoot * P.perronVec k) := by rw [h1]
    _ = r * P.perronRoot * P.perronVec k := by ring

/-- **General two-sided-rate Lemma 3.4**: when `(N l : ℝ) * (p k l : ℝ)` is sandwiched between
`r_lo * P.a l * P.c k l` and `r_hi * P.a l * P.c k l` (`0 < r_lo ≤ r_hi`), both lower (`0 < x < 1`)
and upper (`1 < y`) tails of `Z = ∑ i, X i` decay exponentially as `(G x) ^ t` and `(G y) ^ t`
for `G := largeDeviationRate (P.perronRoot * r_lo * P.uMin) (P.perronRoot * r_hi * P.uMax)`. -/
theorem lemma_large_deviation_of_bounds [IsProbabilityMeasure μ] (P : GraphModelParams)
    (hμ : 0 < P.perronRoot) (hu_pos : ∀ k, 0 < P.perronVec k)
    {r_lo r_hi : ℝ} (hr_lo : 0 < r_lo) (hr_le : r_lo ≤ r_hi)
    {t : ℕ} {N : Fin P.m → ℕ} {p : Fin P.m → Fin P.m → unitInterval}
    (hNp_lo : ∀ k l, r_lo * P.a l * P.c k l ≤ (N l : ℝ) * (p k l : ℝ))
    (hNp_hi : ∀ k l, (N l : ℝ) * (p k l : ℝ) ≤ r_hi * P.a l * P.c k l)
    {B : Fin t → Ω → Fin P.m} {Y : Fin t → Fin P.m → Fin P.m → Ω → ℕ}
    (hB : ∀ i, Measurable (B i))
    (hY_law : ∀ i k l, HasLaw (Y i k l) Bin(N l, p k l) μ)
    (hY_indep : ∀ i k, iIndepFun (fun l ω ↦ Y i k l ω) μ)
    (hBY_indep : ∀ i k, IndepFun (B i) (fun ω l ↦ Y i k l ω) μ)
    {X : Fin t → Ω → ℝ}
    (hX_eq : ∀ i ω, X i ω = weightedBinomialStep P.perronVec (B i) (Y i) ω)
    (hX_indep : iIndepFun X μ) :
    let G := largeDeviationRate (P.perronRoot * r_lo * P.uMin) (P.perronRoot * r_hi * P.uMax)
    (∀ x, 0 < G x) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, G x < 1) ∧ (∀ y > (1 : ℝ), G y < 1) ∧
      Tendsto G atTop (𝓝 0) ∧
      (∀ {x : ℝ}, 0 < x → x < 1 →
        μ.real {ω | ∑ i : Fin t, X i ω ≤ x * ∫ ω', ∑ i : Fin t, X i ω' ∂μ} ≤ G x ^ t) ∧
      (∀ {y : ℝ}, 1 < y →
        μ.real {ω | y * ∫ ω', ∑ i : Fin t, X i ω' ∂μ ≤ ∑ i : Fin t, X i ω} ≤ G y ^ t) := by
  intro G
  have huMin_pos : 0 < P.uMin := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' P.univ_nonempty P.perronVec
    rw [P.uMin_def, hk]; exact hu_pos k
  set B₀ : ℝ := P.perronRoot * r_lo * P.uMin
  set A₀ : ℝ := P.perronRoot * r_hi * P.uMax
  have hB₀ : 0 < B₀ := mul_pos (mul_pos hμ hr_lo) huMin_pos
  have hA₀ : 0 ≤ A₀ := mul_nonneg (mul_nonneg hμ.le (hr_lo.le.trans hr_le)) P.uMax_pos.le
  let U : Fin P.m → ℝ := fun k ↦ ∑ l : Fin P.m, (N l : ℝ) * (p k l : ℝ) * P.perronVec l
  have hU_lo : ∀ k, B₀ ≤ U k := fun k ↦ by
    calc B₀ ≤ P.perronRoot * r_lo * P.perronVec k :=
          mul_le_mul_of_nonneg_left (P.uMin_le_perronVec k) (mul_nonneg hμ.le hr_lo.le)
      _ = r_lo * P.perronRoot * P.perronVec k := by ring
      _ = ∑ l : Fin P.m, r_lo * P.a l * P.c k l * P.perronVec l :=
          (perron_eig_row_mul P r_lo k).symm
      _ ≤ U k := Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_right (hNp_lo k l) (P.perronVec_nonneg l)
  have hU_hi : ∀ k, U k ≤ A₀ := fun k ↦ by
    calc U k ≤ ∑ l : Fin P.m, r_hi * P.a l * P.c k l * P.perronVec l :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hNp_hi k l) (P.perronVec_nonneg l)
      _ = r_hi * P.perronRoot * P.perronVec k := perron_eig_row_mul P r_hi k
      _ = P.perronRoot * r_hi * P.perronVec k := by ring
      _ ≤ A₀ := mul_le_mul_of_nonneg_left (P.perronVec_le_uMax k)
          (mul_nonneg hμ.le (hr_lo.le.trans hr_le))
  have hX_fun : ∀ i, X i = weightedBinomialStep P.perronVec (B i) (Y i) := fun i ↦ funext (hX_eq i)
  refine ⟨largeDeviationRate_pos B₀ A₀,
    fun _ hx ↦ largeDeviationRate_lt_one_of_lt_one hB₀ hA₀ hx.2,
    fun _ hy ↦ largeDeviationRate_lt_one_of_one_lt hB₀ hA₀ hy,
    tendsto_largeDeviationRate_atTop hB₀ hA₀, ?_, ?_⟩
  · intro x _ hx1
    set θ : ℝ := -(1 - x) / (1 + A₀)
    have hθ_nonpos : θ ≤ 0 := (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hx1))
      (by linarith)).le
    obtain ⟨hZ_int, hX_int, hmgf_Z⟩ :=
      sum_weightedBinomialStep_integrable_exp P hB hY_law hY_indep hX_eq hX_indep θ
    have hEZ : ∫ ω', ∑ i : Fin t, X i ω' ∂μ =
        ∑ i : Fin t, ∑ k : Fin P.m, μ.real {ω | B i ω = k} * U k := by
      rw [integral_finsetSum _ fun i _ ↦ hX_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hX_fun i]
      exact integral_weightedBinomialStep P.perronVec (hB i) (hY_law i) (hBY_indep i)
    have hch := measure_le_le_exp_mul_mgf (x * ∫ ω', ∑ i : Fin t, X i ω' ∂μ) hθ_nonpos hZ_int
    rw [hmgf_Z, hEZ] at hch
    have hexp : Real.exp (-θ * (x * ∑ i : Fin t, ∑ k : Fin P.m, μ.real {ω | B i ω = k} * U k)) =
        ∏ i : Fin t, Real.exp (-θ * x * ∑ k : Fin P.m, μ.real {ω | B i ω = k} * U k) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring
    rw [hexp, ← Finset.prod_mul_distrib] at hch
    rw [hEZ]
    refine hch.trans ((Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (Real.exp_pos _).le mgf_nonneg)
      fun i _ ↦ ?_).trans_eq (by rw [Finset.prod_const, Finset.card_fin]))
    have hmgf_i := mgf_weightedBinomialStep_le P.perronVec_nonneg P.perronVec_le_one (hB i)
      (hY_law i) (hY_indep i) (hBY_indep i) θ
    rw [← hX_fun i] at hmgf_i
    exact (mul_le_mul_of_nonneg_left hmgf_i (Real.exp_pos _).le).trans
      (single_step_lower_mgf_bound (fun _ ↦ measureReal_nonneg) (sum_measureReal_eq_one (hB i))
        hB₀ hA₀ hU_lo hU_hi hx1)
  · intro y hy
    set z : ℝ := min (1 / (2 * (A₀ + 1))) ((y - 1) / (2 * (A₀ + y / 2)))
    set θ : ℝ := Real.log (1 + z)
    have hz_pos : 0 < z := lt_min (by positivity) (div_pos (sub_pos.mpr hy) (by linarith))
    have hθ_nonneg : 0 ≤ θ := Real.log_nonneg (by linarith)
    obtain ⟨hZ_int, hX_int, hmgf_Z⟩ :=
      sum_weightedBinomialStep_integrable_exp P hB hY_law hY_indep hX_eq hX_indep θ
    have hEZ : ∫ ω', ∑ i : Fin t, X i ω' ∂μ =
        ∑ i : Fin t, ∑ k : Fin P.m, μ.real {ω | B i ω = k} * U k := by
      rw [integral_finsetSum _ fun i _ ↦ hX_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hX_fun i]
      exact integral_weightedBinomialStep P.perronVec (hB i) (hY_law i) (hBY_indep i)
    have hch := measure_ge_le_exp_mul_mgf (y * ∫ ω', ∑ i : Fin t, X i ω' ∂μ) hθ_nonneg hZ_int
    rw [hmgf_Z, hEZ] at hch
    have hexp : Real.exp (-θ * (y * ∑ i : Fin t, ∑ k : Fin P.m, μ.real {ω | B i ω = k} * U k)) =
        ∏ i : Fin t, Real.exp (-θ * y * ∑ k : Fin P.m, μ.real {ω | B i ω = k} * U k) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring
    rw [hexp, ← Finset.prod_mul_distrib] at hch
    rw [hEZ]
    refine hch.trans ((Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (Real.exp_pos _).le mgf_nonneg)
      fun i _ ↦ ?_).trans_eq (by rw [Finset.prod_const, Finset.card_fin]))
    have hmgf_i := mgf_weightedBinomialStep_le P.perronVec_nonneg P.perronVec_le_one (hB i)
      (hY_law i) (hY_indep i) (hBY_indep i) θ
    rw [← hX_fun i] at hmgf_i
    exact (mul_le_mul_of_nonneg_left hmgf_i (Real.exp_pos _).le).trans
      (single_step_upper_mgf_bound (fun _ ↦ measureReal_nonneg) (sum_measureReal_eq_one (hB i))
        hB₀ hA₀ hU_lo hU_hi hy)

/-- **Lemma 3.4 (`lemma: large deviation`)**: for `P : GraphModelParams` with `P.perronRoot > 0`
and `P.perronVec > 0`, `lam > 0`, `0 ≤ δ < 1`, and binomial step parameters satisfying
`N l * p k l = lam * (1 - δ) * P.a l * P.c k l`, the rate function
`G := largeDeviationRate (P.perronRoot * (lam * (1 - δ)) * P.uMin)
  (P.perronRoot * (lam * (1 - δ)) * P.uMax)` satisfies `G > 0`, `G x < 1` on `(0, 1)`, `G y < 1`
on `(1, ∞)`, `G y → 0` as `y → ∞`, and both exponential tail bounds `(G x) ^ t`, `(G y) ^ t`. -/
theorem lemma_large_deviation [IsProbabilityMeasure μ] (P : GraphModelParams)
    (hμ : 0 < P.perronRoot) (hu_pos : ∀ k, 0 < P.perronVec k)
    {lam δ : ℝ} (hlam : 0 < lam) (_hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {t : ℕ} {N : Fin P.m → ℕ} {p : Fin P.m → Fin P.m → unitInterval}
    (hNp : ∀ k l, (N l : ℝ) * (p k l : ℝ) = lam * (1 - δ) * P.a l * P.c k l)
    {B : Fin t → Ω → Fin P.m} {Y : Fin t → Fin P.m → Fin P.m → Ω → ℕ}
    (hB : ∀ i, Measurable (B i))
    (hY_law : ∀ i k l, HasLaw (Y i k l) Bin(N l, p k l) μ)
    (hY_indep : ∀ i k, iIndepFun (fun l ω ↦ Y i k l ω) μ)
    (hBY_indep : ∀ i k, IndepFun (B i) (fun ω l ↦ Y i k l ω) μ)
    {X : Fin t → Ω → ℝ}
    (hX_eq : ∀ i ω, X i ω = weightedBinomialStep P.perronVec (B i) (Y i) ω)
    (hX_indep : iIndepFun X μ) :
    let G := largeDeviationRate
      (P.perronRoot * (lam * (1 - δ)) * P.uMin)
      (P.perronRoot * (lam * (1 - δ)) * P.uMax)
    (∀ x, 0 < G x) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 1, G x < 1) ∧ (∀ y > (1 : ℝ), G y < 1) ∧
      Tendsto G atTop (𝓝 0) ∧
      (∀ {x : ℝ}, 0 < x → x < 1 →
        μ.real {ω | ∑ i : Fin t, X i ω ≤ x * ∫ ω', ∑ i : Fin t, X i ω' ∂μ} ≤ G x ^ t) ∧
      (∀ {y : ℝ}, 1 < y →
        μ.real {ω | y * ∫ ω', ∑ i : Fin t, X i ω' ∂μ ≤ ∑ i : Fin t, X i ω} ≤ G y ^ t) :=
  lemma_large_deviation_of_bounds P hμ hu_pos (mul_pos hlam (sub_pos.mpr hδ1)) le_rfl
    (fun k l ↦ (hNp k l).ge) (fun k l ↦ (hNp k l).le) hB hY_law hY_indep hBY_indep hX_eq hX_indep

private lemma mgf_sum_weightedBinomialStep_le_exp_const [IsProbabilityMeasure μ]
    (P : GraphModelParams) {t : ℕ} {N : Fin P.m → ℕ} {p : Fin P.m → Fin P.m → unitInterval}
    {B : Fin t → Ω → Fin P.m} {Y : Fin t → Fin P.m → Fin P.m → Ω → ℕ}
    (hB : ∀ i, Measurable (B i)) (hY_law : ∀ i k l, HasLaw (Y i k l) Bin(N l, p k l) μ)
    (hY_indep : ∀ i k, iIndepFun (fun l ω ↦ Y i k l ω) μ)
    (hBY_indep : ∀ i k, IndepFun (B i) (fun ω l ↦ Y i k l ω) μ)
    {X : Fin t → Ω → ℝ}
    (hX_eq : ∀ i ω, X i ω = weightedBinomialStep P.perronVec (B i) (Y i) ω)
    (hX_indep : iIndepFun X μ) {θ C : ℝ}
    (hbound : ∀ k : Fin P.m,
      (∑ l : Fin P.m, (N l : ℝ) * (p k l : ℝ) * P.perronVec l) * (Real.exp θ - 1) ≤ C) :
    mgf (fun ω ↦ ∑ i : Fin t, X i ω) μ θ ≤ Real.exp (C * t) := by
  obtain ⟨_, _, hmgf_Z⟩ :=
    sum_weightedBinomialStep_integrable_exp P hB hY_law hY_indep hX_eq hX_indep θ
  rw [hmgf_Z]
  have hmgf_i : ∀ i : Fin t, mgf (X i) μ θ ≤ Real.exp C := fun i ↦ by
    have hstep := mgf_weightedBinomialStep_le P.perronVec_nonneg P.perronVec_le_one (hB i)
      (hY_law i) (hY_indep i) (hBY_indep i) θ
    have hXfun : weightedBinomialStep P.perronVec (B i) (Y i) = X i :=
      (funext (hX_eq i)).symm
    rw [hXfun] at hstep
    calc mgf (X i) μ θ
        ≤ ∑ k : Fin P.m, μ.real {ω | B i ω = k} * Real.exp C := hstep.trans
          (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hbound k)) measureReal_nonneg)
      _ = Real.exp C := by rw [← Finset.sum_mul, sum_measureReal_eq_one (hB i), one_mul]
  calc ∏ i : Fin t, mgf (X i) μ θ
      ≤ ∏ _i : Fin t, Real.exp C :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i _ ↦ hmgf_i i
    _ = Real.exp (C * t) := by
        rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]; congr 1; ring

/-- **Lower tail of Lemma 4.1 (`lemma: 2nd easy dev`)**: requires only the one-sided lower bound
`lam * (1 - δ) * P.a l * P.c k l ≤ (N l : ℝ) * (p k l : ℝ)` for `0 < x < 1`. -/
theorem lemma_second_easy_dev_lower_of_le [IsProbabilityMeasure μ] (P : GraphModelParams)
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ1 : δ ≤ 1)
    {t : ℕ} {N : Fin P.m → ℕ} {p : Fin P.m → Fin P.m → unitInterval}
    (hNp_lo : ∀ k l, lam * (1 - δ) * P.a l * P.c k l ≤ (N l : ℝ) * (p k l : ℝ))
    {B : Fin t → Ω → Fin P.m} {Y : Fin t → Fin P.m → Fin P.m → Ω → ℕ}
    (hB : ∀ i, Measurable (B i))
    (hY_law : ∀ i k l, HasLaw (Y i k l) Bin(N l, p k l) μ)
    (hY_indep : ∀ i k, iIndepFun (fun l ω ↦ Y i k l ω) μ)
    (hBY_indep : ∀ i k, IndepFun (B i) (fun ω l ↦ Y i k l ω) μ)
    {X : Fin t → Ω → ℝ}
    (hX_eq : ∀ i ω, X i ω = weightedBinomialStep P.perronVec (B i) (Y i) ω)
    (hX_indep : iIndepFun X μ)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    μ.real {ω | ∑ i : Fin t, X i ω ≤ x * P.perronRoot * lam * (1 - δ) * P.uMin * t} ≤
      Real.exp (-gammaRate x * P.perronRoot * lam * (1 - δ) * P.uMin * t) := by
  set θ : ℝ := Real.log x
  obtain ⟨hZ_int, _, _⟩ :=
    sum_weightedBinomialStep_integrable_exp P hB hY_law hY_indep hX_eq hX_indep θ
  have hmgf := mgf_sum_weightedBinomialStep_le_exp_const P hB hY_law hY_indep hBY_indep hX_eq
    hX_indep (θ := θ) (C := P.perronRoot * lam * (1 - δ) * P.uMin * (x - 1)) fun k ↦ by
      rw [show Real.exp θ - 1 = x - 1 by simp [θ, Real.exp_log hx0]]
      have hlo : P.perronRoot * lam * (1 - δ) * P.uMin ≤
          ∑ l : Fin P.m, (N l : ℝ) * (p k l : ℝ) * P.perronVec l := by
        calc P.perronRoot * lam * (1 - δ) * P.uMin
            ≤ P.perronRoot * lam * (1 - δ) * P.perronVec k :=
              mul_le_mul_of_nonneg_left (P.uMin_le_perronVec k)
                (mul_nonneg (mul_nonneg P.perronRoot_nonneg hlam) (sub_nonneg.mpr hδ1))
          _ = lam * (1 - δ) * P.perronRoot * P.perronVec k := by ring
          _ = ∑ l : Fin P.m, lam * (1 - δ) * P.a l * P.c k l * P.perronVec l :=
              (perron_eig_row_mul P (lam * (1 - δ)) k).symm
          _ ≤ ∑ l : Fin P.m, (N l : ℝ) * (p k l : ℝ) * P.perronVec l :=
              Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_right (hNp_lo k l) (P.perronVec_nonneg l)
      exact mul_le_mul_of_nonpos_right hlo (sub_nonpos.mpr hx1.le)
  calc μ.real {ω | ∑ i : Fin t, X i ω ≤ x * P.perronRoot * lam * (1 - δ) * P.uMin * t}
      ≤ Real.exp (-θ * (x * P.perronRoot * lam * (1 - δ) * P.uMin * t)) *
          mgf (fun ω ↦ ∑ i : Fin t, X i ω) μ θ :=
        measure_le_le_exp_mul_mgf _ (Real.log_nonpos hx0.le hx1.le) hZ_int
    _ ≤ Real.exp (-θ * (x * P.perronRoot * lam * (1 - δ) * P.uMin * t)) *
          Real.exp (P.perronRoot * lam * (1 - δ) * P.uMin * (x - 1) * t) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-gammaRate x * P.perronRoot * lam * (1 - δ) * P.uMin * t) := by
        rw [← Real.exp_add]; congr 1; dsimp only [θ]; rw [gammaRate_def]; ring

/-- **Upper tail of Lemma 4.1 (`lemma: 2nd easy dev`)**: requires only the one-sided upper bound
`(N l : ℝ) * (p k l : ℝ) ≤ lam * (1 - δ) * P.a l * P.c k l` for `1 < y`. -/
theorem lemma_second_easy_dev_upper_of_le [IsProbabilityMeasure μ] (P : GraphModelParams)
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ1 : δ ≤ 1)
    {t : ℕ} {N : Fin P.m → ℕ} {p : Fin P.m → Fin P.m → unitInterval}
    (hNp_hi : ∀ k l, (N l : ℝ) * (p k l : ℝ) ≤ lam * (1 - δ) * P.a l * P.c k l)
    {B : Fin t → Ω → Fin P.m} {Y : Fin t → Fin P.m → Fin P.m → Ω → ℕ}
    (hB : ∀ i, Measurable (B i))
    (hY_law : ∀ i k l, HasLaw (Y i k l) Bin(N l, p k l) μ)
    (hY_indep : ∀ i k, iIndepFun (fun l ω ↦ Y i k l ω) μ)
    (hBY_indep : ∀ i k, IndepFun (B i) (fun ω l ↦ Y i k l ω) μ)
    {X : Fin t → Ω → ℝ}
    (hX_eq : ∀ i ω, X i ω = weightedBinomialStep P.perronVec (B i) (Y i) ω)
    (hX_indep : iIndepFun X μ)
    {y : ℝ} (hy : 1 < y) :
    μ.real {ω | y * P.perronRoot * lam * (1 - δ) * P.uMax * t ≤ ∑ i : Fin t, X i ω} ≤
      Real.exp (-gammaRate y * P.perronRoot * lam * (1 - δ) * P.uMax * t) := by
  set θ : ℝ := Real.log y
  obtain ⟨hZ_int, _, _⟩ :=
    sum_weightedBinomialStep_integrable_exp P hB hY_law hY_indep hX_eq hX_indep θ
  have hmgf := mgf_sum_weightedBinomialStep_le_exp_const P hB hY_law hY_indep hBY_indep hX_eq
    hX_indep (θ := θ) (C := P.perronRoot * lam * (1 - δ) * P.uMax * (y - 1)) fun k ↦ by
      rw [show Real.exp θ - 1 = y - 1 by simp [θ, Real.exp_log (zero_lt_one.trans hy)]]
      have hhi : ∑ l : Fin P.m, (N l : ℝ) * (p k l : ℝ) * P.perronVec l ≤
          P.perronRoot * lam * (1 - δ) * P.uMax := by
        calc ∑ l : Fin P.m, (N l : ℝ) * (p k l : ℝ) * P.perronVec l
            ≤ ∑ l : Fin P.m, lam * (1 - δ) * P.a l * P.c k l * P.perronVec l :=
              Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_right (hNp_hi k l) (P.perronVec_nonneg l)
          _ = P.perronRoot * lam * (1 - δ) * P.perronVec k := by
              rw [perron_eig_row_mul P (lam * (1 - δ)) k]; ring
          _ ≤ P.perronRoot * lam * (1 - δ) * P.uMax :=
              mul_le_mul_of_nonneg_left (P.perronVec_le_uMax k)
                (mul_nonneg (mul_nonneg P.perronRoot_nonneg hlam) (sub_nonneg.mpr hδ1))
      exact mul_le_mul_of_nonneg_right hhi (sub_nonneg.mpr hy.le)
  calc μ.real {ω | y * P.perronRoot * lam * (1 - δ) * P.uMax * t ≤ ∑ i : Fin t, X i ω}
      ≤ Real.exp (-θ * (y * P.perronRoot * lam * (1 - δ) * P.uMax * t)) *
          mgf (fun ω ↦ ∑ i : Fin t, X i ω) μ θ :=
        measure_ge_le_exp_mul_mgf _ (Real.log_nonneg hy.le) hZ_int
    _ ≤ Real.exp (-θ * (y * P.perronRoot * lam * (1 - δ) * P.uMax * t)) *
          Real.exp (P.perronRoot * lam * (1 - δ) * P.uMax * (y - 1) * t) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-gammaRate y * P.perronRoot * lam * (1 - δ) * P.uMax * t) := by
        rw [← Real.exp_add]; congr 1; dsimp only [θ]; rw [gammaRate_def]; ring

/-- **Lemma 4.1 (`lemma: 2nd easy dev`)**: bundled lower- and upper-tail Chernoff bounds under the
exact mean condition `N l * p k l = lam * (1 - δ) * P.a l * P.c k l` for `0 < x < 1 < y`. -/
theorem lemma_second_easy_dev [IsProbabilityMeasure μ] (P : GraphModelParams)
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ1 : δ ≤ 1)
    {t : ℕ} {N : Fin P.m → ℕ} {p : Fin P.m → Fin P.m → unitInterval}
    (hNp : ∀ k l, (N l : ℝ) * (p k l : ℝ) = lam * (1 - δ) * P.a l * P.c k l)
    {B : Fin t → Ω → Fin P.m} {Y : Fin t → Fin P.m → Fin P.m → Ω → ℕ}
    (hB : ∀ i, Measurable (B i))
    (hY_law : ∀ i k l, HasLaw (Y i k l) Bin(N l, p k l) μ)
    (hY_indep : ∀ i k, iIndepFun (fun l ω ↦ Y i k l ω) μ)
    (hBY_indep : ∀ i k, IndepFun (B i) (fun ω l ↦ Y i k l ω) μ)
    {X : Fin t → Ω → ℝ}
    (hX_eq : ∀ i ω, X i ω = weightedBinomialStep P.perronVec (B i) (Y i) ω)
    (hX_indep : iIndepFun X μ)
    {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy : 1 < y) :
    μ.real {ω | ∑ i : Fin t, X i ω ≤ x * P.perronRoot * lam * (1 - δ) * P.uMin * t} ≤
        Real.exp (-gammaRate x * P.perronRoot * lam * (1 - δ) * P.uMin * t) ∧
      μ.real {ω | y * P.perronRoot * lam * (1 - δ) * P.uMax * t ≤ ∑ i : Fin t, X i ω} ≤
        Real.exp (-gammaRate y * P.perronRoot * lam * (1 - δ) * P.uMax * t) :=
  ⟨lemma_second_easy_dev_lower_of_le P hlam hδ1 (fun k l ↦ (hNp k l).ge)
    hB hY_law hY_indep hBY_indep hX_eq hX_indep hx0 hx1,
   lemma_second_easy_dev_upper_of_le P hlam hδ1 (fun k l ↦ (hNp k l).le)
    hB hY_law hY_indep hBY_indep hX_eq hX_indep hy⟩

end WeightedStepProperties

end LargeDeviationWalk


/-! ### 4. Non-vacuity witnesses -/

section Witnesses

/-- Concrete ratio-of-exponential witness on `(a, b) = (0, 1)`. -/
theorem exists_nontrivial_ratioExp_witness :
    ratioExpOptP 0 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ratioExp 0 1 (1 / 2) ≤ ratioExp 0 1 (ratioExpOptP 0 1) ∧
      1 ≤ ratioExp 0 1 (1 / 2) :=
  ⟨ratioExpOptP_mem_Ioo zero_ne_one, ratioExp_le_ratioExp_opt zero_ne_one (1 / 2),
    one_le_ratioExp_of_mem_Icc 0 1 ⟨by norm_num, by norm_num⟩⟩

/-- Concrete non-vacuity witness for `lemma_large_deviation` instantiated on `sampleTwoTypeParams`
with `lam = 2`, `δ = 1 / 2`, and `t = 1`. -/
theorem exists_nontrivial_large_deviation_witness :
    ∃ (N : Fin sampleTwoTypeParams.m → ℕ)
      (p : Fin sampleTwoTypeParams.m → Fin sampleTwoTypeParams.m → unitInterval)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (B : Fin 1 → Ω → Fin sampleTwoTypeParams.m)
      (Y : Fin 1 → Fin sampleTwoTypeParams.m → Fin sampleTwoTypeParams.m → Ω → ℕ)
      (X : Fin 1 → Ω → ℝ),
      (∀ k l, (N l : ℝ) * (p k l : ℝ) =
        2 * (1 - 1 / 2) * sampleTwoTypeParams.a l * sampleTwoTypeParams.c k l) ∧
      (∀ i, Measurable (B i)) ∧
      (∀ i k l, HasLaw (Y i k l) Bin(N l, p k l) μ) ∧
      (∀ i k, iIndepFun (fun l ω ↦ Y i k l ω) μ) ∧
      (∀ i k, IndepFun (B i) (fun ω l ↦ Y i k l ω) μ) ∧
      (∀ i ω, X i ω = weightedBinomialStep sampleTwoTypeParams.perronVec (B i) (Y i) ω) ∧
      iIndepFun X μ ∧
      (μ.real {ω | X 0 ω ≤ (1 / 2) * ∫ ω', X 0 ω' ∂μ} ≤
        largeDeviationRate
          (sampleTwoTypeParams.perronRoot * (2 * (1 - 1 / 2)) * sampleTwoTypeParams.uMin)
          (sampleTwoTypeParams.perronRoot * (2 * (1 - 1 / 2)) * sampleTwoTypeParams.uMax)
          (1 / 2)) := by
  let N : Fin 2 → ℕ := ![2, 4]
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → Fin 2 → unitInterval := fun k l ↦ if k.1 = 0 ∧ l.1 = 0 then 0 else half
  have ha : ∀ k : Fin 2, sampleTwoTypeParams.a k = ![1, 2] k := fun k ↦ by
    fin_cases k <;> rfl
  have hc : ∀ k l : Fin 2,
      sampleTwoTypeParams.c k l = (![![0, 1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) k l := fun k l ↦ by
    fin_cases k <;> fin_cases l <;> rfl
  have hNp : ∀ k l : Fin 2, (N l : ℝ) * (p k l : ℝ) =
      2 * (1 - 1 / 2) * sampleTwoTypeParams.a l * sampleTwoTypeParams.c k l := fun k l ↦ by
    rw [ha l, hc k l]
    fin_cases k <;> fin_cases l <;> simp [N, p, half] <;> norm_num
  let Ω := Fin 2 × (Fin 2 → Fin 2 → ℕ)
  let μB : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hμB : IsProbabilityMeasure μB := ⟨by simp [μB, ENNReal.inv_two_add_inv_two]⟩
  let me : (Fin 2 × Fin 2 → ℕ) ≃ᵐ (Fin 2 → Fin 2 → ℕ) :=
    { toEquiv := Equiv.curry (Fin 2) (Fin 2) ℕ
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  let μY_law : (kl : Fin 2 × Fin 2) → Measure ℕ := fun kl ↦ Bin(N kl.2, p kl.1 kl.2)
  let μY : Measure (Fin 2 → Fin 2 → ℕ) := (Measure.pi μY_law).map me
  have hμY : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr inferInstance
  let μ : Measure Ω := μB.prod μY
  have hP : IsProbabilityMeasure μ := @Measure.prod.instIsProbabilityMeasure _ _ _ _ μB μY hμB hμY
  let B : Fin 1 → Ω → Fin 2 := fun _ ω ↦ ω.1
  let Y : Fin 1 → Fin 2 → Fin 2 → Ω → ℕ := fun _ k l ω ↦ ω.2 k l
  let X : Fin 1 → Ω → ℝ := fun i ω ↦
    weightedBinomialStep sampleTwoTypeParams.perronVec (B i) (Y i) ω
  have hB : ∀ i, Measurable (B i) := fun _ ↦ measurable_fst
  have hY_pi : HasLaw (fun ω : Ω ↦ fun kl : Fin 2 × Fin 2 ↦ ω.2 kl.1 kl.2)
      (Measure.pi μY_law) μ := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    have hcomp : (fun ω : Ω ↦ fun kl : Fin 2 × Fin 2 ↦ ω.2 kl.1 kl.2) = (⇑me.symm) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map me.symm.measurable measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
    dsimp only [μY]
    rw [Measure.map_map me.symm.measurable me.measurable]
    have hid : (⇑me.symm ∘ ⇑me) = id := by ext f kl; rfl
    rw [hid, Measure.map_id]
  have hY_law : ∀ i k l, HasLaw (Y i k l) Bin(N l, p k l) μ := fun _ k l ↦
    (measurePreserving_eval μY_law (k, l)).hasLaw.comp hY_pi
  have hY_all_indep : iIndepFun (fun (kl : Fin 2 × Fin 2) (ω : Ω) ↦ ω.2 kl.1 kl.2) μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ Measurable.of_discrete.aemeasurable, hY_pi.map_eq]
    congr 1; funext kl
    exact ((measurePreserving_eval μY_law kl).hasLaw.comp hY_pi).map_eq.symm
  have hY_indep : ∀ i k, iIndepFun (fun l ω ↦ Y i k l ω) μ := fun _ k ↦
    hY_all_indep.precomp (g := fun l : Fin 2 ↦ (k, l)) fun _ _ h ↦ (Prod.ext_iff.mp h).2
  have hBY_indep : ∀ i k, IndepFun (B i) (fun ω l ↦ Y i k l ω) μ := fun _ k ↦
    (@indepFun_prod _ _ _ _ μB μY hμB hμY _ _ _ _ id id measurable_id measurable_id).comp
      measurable_id (Measurable.of_discrete : Measurable fun f : Fin 2 → Fin 2 → ℕ ↦ f k)
  have hX_indep : iIndepFun X μ := @iIndepFun.of_subsingleton _ _ _ μ _ _ _ _ hP
  have hld := @lemma_large_deviation Ω inferInstance μ hP sampleTwoTypeParams
    perronRoot_pos_sampleTwoTypeParams perronVec_pos_sampleTwoTypeParams 2 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) 1 N p hNp B Y hB hY_law hY_indep hBY_indep X
    (fun _ _ ↦ rfl) hX_indep
  refine ⟨N, p, Ω, inferInstance, μ, hP, B, Y, X,
    hNp, hB, hY_law, hY_indep, hBY_indep, (fun _ _ ↦ rfl), hX_indep, ?_⟩
  simpa using hld.2.2.2.2.1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)


end Witnesses

end Papers.arxiv_2411_02898
