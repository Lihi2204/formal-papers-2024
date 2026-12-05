module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

/-!
# Binary-Entropy and Truncated Second-Moment Exponent Bounds for Pure $p$-Spin

Analytic Taylor and tangent bounds on `Real.binEntropy` (under standard Lean axioms) supporting
the truncated second-moment lower bound on $\beta_c(p)$ for Ahmed El Alaoui, *Near-optimal
shattering in the Ising pure $p$-spin and rarity of solutions returned by stable algorithms*
(`arXiv:2412.03511`, Section 1, line 151).

## Main declarations

- `Papers.arxiv_2412_03511.log_two_sub_binEntropy_ge_sum`:
  even Taylor series lower bound $\sum_{k=0}^{K-1} \frac{u^{2k+2}}{(2k+2)(2k+1)} \le \log 2 -
  H\bigl(\frac{1-u}{2}\bigr)$ for $u \in [-1, 1]$.
- `Papers.arxiv_2412_03511.half_sq_le_log_two_sub_binEntropy`:
  quadratic lower bound $u^2 / 2 \le \log 2 - H\bigl(\frac{1-u}{2}\bigr)$ for $u \in [-1, 1]$.
- `Papers.arxiv_2412_03511.purePSpin_trunc_exponent_le`:
  pointwise truncated-moment exponent bound
  $(1 - 2^{-p})^2 (2\log 2) \frac{(1 - 2x)^p}{1 + (1 - 2x)^p} \le \log 2 - H(x)$ for $p \ge 4$
  and $x \in [0, 1/2]$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 1, line 151: analytic binary-entropy estimates underlying the truncated second-moment
    lower bound $(1 - 2^{-p}) \sqrt{2\log 2} \le \beta_c(p)$.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Real Set Topology

/-! ### Binary-entropy Taylor lower bounds -/

/-- Even Taylor partial-sum lower bound
$\sum_{k=0}^{K-1} \frac{u^{2(k+1)}}{(2k+2)(2k+1)} \le \log 2 - H\bigl(\frac{1-u}{2}\bigr)$
for all $u \in [-1, 1]$. -/
theorem log_two_sub_binEntropy_ge_sum (K : ℕ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∑ k ∈ Finset.range K, u ^ (2 * (k + 1)) / (((2 * k + 2 : ℕ) : ℝ) * (2 * k + 1 : ℕ)) ≤
      Real.log 2 - Real.binEntropy ((1 - u) / 2) := by
  let S : ℝ → ℝ := fun v ↦
    ∑ k ∈ Finset.range K, v ^ (2 * (k + 1)) / (((2 * k + 2 : ℕ) : ℝ) * (2 * k + 1 : ℕ))
  let S' : ℝ → ℝ := fun v ↦
    ∑ k ∈ Finset.range K, v ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  let d : ℝ → ℝ := fun v ↦
    (1 / 2 : ℝ) * (Real.log (1 + v) - Real.log (1 - v)) - S' v
  let g : ℝ → ℝ := fun v ↦ Real.log 2 - Real.binEntropy ((1 - v) / 2) - S v
  have hd_deriv : ∀ v ∈ Ico (0 : ℝ) 1, HasDerivAt d (v ^ (2 * K) / (1 - v ^ 2)) v := by
    intro v hv
    have h1pv : 0 < 1 + v := by linarith [hv.1]
    have h1mv : 0 < 1 - v := by linarith [hv.2]
    have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + v)) v := by
      have hx : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 v := (hasDerivAt_id v).const_add 1
      simpa [one_div] using hx.log h1pv.ne'
    · have hx : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) v := (hasDerivAt_id v).const_sub 1
      have hlog2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - v)) v := by
        simpa [neg_div] using hx.log h1mv.ne'
      have hlog_sub : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log (1 + x) - Real.log (1 - x)))
          (1 / (1 - v ^ 2)) v := by
        convert (hlog1.sub hlog2).const_mul (1 / 2 : ℝ) using 1
        have h1v2 : 1 - v ^ 2 = (1 + v) * (1 - v) := by ring
        rw [h1v2]
        field_simp [h1pv.ne', h1mv.ne']
        ring
      have hS'_deriv : HasDerivAt S' (∑ k ∈ Finset.range K, v ^ (2 * k)) v := by
        change HasDerivAt (fun x ↦ ∑ k ∈ Finset.range K, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
          (∑ k ∈ Finset.range K, v ^ (2 * k)) v
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hk0 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hp := (hasDerivAt_pow (2 * k + 1) v).div_const ((2 * k + 1 : ℕ) : ℝ)
        refine hp.congr_deriv ?_
        have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub1, mul_div_cancel_left₀ _ hk0]
      refine (hlog_sub.sub hS'_deriv).congr_deriv ?_
      have hsum_geom : ∑ k ∈ Finset.range K, v ^ (2 * k) =
          ∑ k ∈ Finset.range K, (v ^ 2) ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← pow_mul]
      have hden : 1 - v ^ 2 ≠ 0 := by nlinarith [hv.1, hv.2]
      have hv2_ne : v ^ 2 ≠ 1 := fun h ↦ hden (by linarith)
      rw [hsum_geom, geom_sum_eq hv2_ne, ← pow_mul]
      field_simp [hden, sub_ne_zero.mpr hv2_ne]
      ring
  have hd_mono : MonotoneOn d (Ico (0 : ℝ) 1) := by
    have hd_cont : ContinuousOn d (Ico (0 : ℝ) 1) := fun v hv ↦
      (hd_deriv v hv).continuousAt.continuousWithinAt
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hd_cont
      (fun v hv ↦ (hd_deriv v (interior_subset hv)).hasDerivWithinAt) fun v hv ↦ ?_
    have hv_mem : v ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Ico] at hv
    exact div_nonneg (pow_nonneg hv_mem.1.le _) (by nlinarith [hv_mem.1, hv_mem.2])
  have hd_zero : d 0 = 0 := by simp [d, S']
  have hd_nonneg : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ d v := fun v hv ↦ by
    simpa [hd_zero] using hd_mono (left_mem_Ico.mpr zero_lt_one) hv hv.1
  have hg_deriv : ∀ v ∈ Ico (0 : ℝ) 1, HasDerivAt g (d v) v := by
    intro v hv
    have hx_pos : (1 - v) / 2 ≠ 0 := by linarith [hv.2]
    have hx_ne1 : (1 - v) / 2 ≠ 1 := by linarith [hv.1]
    have hbin : HasDerivAt (fun x : ℝ ↦ Real.binEntropy ((1 - x) / 2))
        ((-1 / 2 : ℝ) * (Real.log ((1 + v) / 2) - Real.log ((1 - v) / 2))) v := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (1 - x) / 2) (-1 / 2 : ℝ) v := by
        have hx : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) v := (hasDerivAt_id v).const_sub 1
        simpa [neg_div] using hx.div_const (2 : ℝ)
      have hcomp := (Real.hasDerivAt_binEntropy hx_pos hx_ne1).comp v hlin
      refine hcomp.congr_deriv ?_
      have h1m : 1 - (1 - v) / 2 = (1 + v) / 2 := by ring
      rw [h1m]; ring
    have hS_deriv : HasDerivAt S (S' v) v := by
      change HasDerivAt (fun x ↦ ∑ k ∈ Finset.range K,
          x ^ (2 * (k + 1)) / (((2 * k + 2 : ℕ) : ℝ) * (2 * k + 1 : ℕ)))
        (S' v) v
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hp := (hasDerivAt_pow (2 * (k + 1)) v).div_const
        (((2 * k + 2 : ℕ) : ℝ) * (2 * k + 1 : ℕ))
      refine hp.congr_deriv ?_
      have h2k2 : ((2 * (k + 1) : ℕ) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) := by push_cast; ring
      have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h2k2, hsub1]
      have h2k2_ne : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h2k2_ne]
    refine (((hasDerivAt_const v (Real.log 2)).sub hbin).sub hS_deriv).congr_deriv ?_
    have h1pv : 0 < 1 + v := by linarith [hv.1]
    have h1mv : 0 < 1 - v := by linarith [hv.2]
    rw [Real.log_div h1pv.ne' two_ne_zero, Real.log_div h1mv.ne' two_ne_zero]
    dsimp [d]
    ring
  have hg_mono : MonotoneOn g (Ico (0 : ℝ) 1) := by
    have hg_cont : ContinuousOn g (Ico (0 : ℝ) 1) := fun v hv ↦
      (hg_deriv v hv).continuousAt.continuousWithinAt
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hg_cont
      (fun v hv ↦ (hg_deriv v (interior_subset hv)).hasDerivWithinAt) fun v hv ↦ ?_
    exact hd_nonneg v (interior_subset hv)
  have hg_zero : g 0 = 0 := by simp [g, S, Real.binEntropy_two_inv]
  have hg_nonneg_Ico : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ g v := fun v hv ↦ by
    simpa [hg_zero] using hg_mono (left_mem_Ico.mpr zero_lt_one) hv hv.1
  have hg_cont_all : Continuous g := by
    dsimp [g, S]
    refine (continuous_const.sub (Real.binEntropy_continuous.comp (by fun_prop))).sub ?_
    exact continuous_finsetSum _ fun _ _ ↦ (continuous_pow _).div_const _
  have hg_nonneg_Icc : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ g v := by
    intro v hv
    rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · have hcl : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
        rw [closure_Ico zero_ne_one]; exact right_mem_Icc.mpr zero_le_one
      exact continuousWithinAt_const.closure_le hcl hg_cont_all.continuousWithinAt hg_nonneg_Ico
    · exact hg_nonneg_Ico v ⟨hv.1, hv1⟩
  have hg_even : ∀ v : ℝ, g (-v) = g v := by
    intro v
    dsimp [g, S]
    have hsym : Real.binEntropy ((1 - (-v)) / 2) = Real.binEntropy ((1 - v) / 2) := by
      have heq : (1 - (-v)) / 2 = 1 - (1 - v) / 2 := by ring
      rw [heq, Real.binEntropy_one_sub]
    have hpow : ∀ k : ℕ, (-v) ^ (2 * (k + 1)) = v ^ (2 * (k + 1)) := fun k ↦ by
      rw [show (2 * (k + 1) : ℕ) = 2 * (k + 1) from rfl, pow_mul, neg_sq, ← pow_mul]
    simp_rw [hsym, hpow]
  have hgu : 0 ≤ g u := by
    rcases le_total 0 u with hu0 | hu0
    · exact hg_nonneg_Icc u ⟨hu0, hu.2⟩
    · rw [← hg_even u]
      exact hg_nonneg_Icc (-u) ⟨neg_nonneg.mpr hu0, by linarith [hu.1]⟩
  dsimp [g, S] at hgu
  linarith

/-- Quadratic lower bound $u^2 / 2 \le \log 2 - H\bigl(\frac{1-u}{2}\bigr)$ for all
$u \in [-1, 1]$. -/
theorem half_sq_le_log_two_sub_binEntropy {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    u ^ 2 / 2 ≤ Real.log 2 - Real.binEntropy ((1 - u) / 2) := by
  simpa using log_two_sub_binEntropy_ge_sum 1 hu

/-! ### Elementary exponential, logarithm, and polynomial helpers -/

private lemma exp_one_pt_one_gt_three : (3 : ℝ) < Real.exp (11 / 10 : ℝ) := by
  have hb := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

private lemma exp_three_gt_twenty : (20 : ℝ) < Real.exp (3 : ℝ) := by
  have hb := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

private lemma exp_one_pt_615_gt_five : (5 : ℝ) < Real.exp (1615 / 1000 : ℝ) := by
  have hb := Real.sum_le_exp_of_nonneg (x := (1615 / 1000 : ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

private lemma log_three_lt : Real.log 3 < 11 / 10 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_one_pt_one_gt_three

private lemma log_twenty_lt : Real.log 20 < 3 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_three_gt_twenty

private lemma log_five_lt : Real.log 5 < 1615 / 1000 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_one_pt_615_gt_five

private lemma binEntropy_le_sub_mul_log {x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1) :
    Real.binEntropy x ≤ x * (1 - Real.log x) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_eq_neg]
  dsimp only
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hlog : -((1 - x) * Real.log (1 - x)) ≤ x := by
    have hinv : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
    rw [Real.log_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left (show -(Real.log (1 - x)) ≤ (1 - x)⁻¹ - 1 from hinv)
      h1mx_pos.le
    rw [mul_neg, mul_sub, mul_inv_cancel₀ h1mx_pos.ne', mul_one] at hmul
    linarith
  linarith

private lemma x_mul_one_sub_log_le_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x * (1 - Real.log x) ≤ a - Real.log a * x := by
  have hlog : Real.log (a / x) ≤ a / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ha hx)
  rw [Real.log_div ha.ne' hx.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at hmul
  linarith

private lemma rpow_one_sub_two_mul_le_exp_neg (p : ℕ) {x : ℝ} (hx : x ≤ 1 / 2) :
    (1 - 2 * x) ^ p ≤ Real.exp (-2 * (p : ℝ) * x) := by
  have h1 : 1 - 2 * x ≤ Real.exp (-2 * x) := by linarith [Real.add_one_le_exp (-2 * x)]
  have hnn : 0 ≤ 1 - 2 * x := by linarith
  calc (1 - 2 * x) ^ p ≤ (Real.exp (-2 * x)) ^ p := pow_le_pow_left₀ hnn h1 p
    _ = Real.exp (-2 * (p : ℝ) * x) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma rpow_div_one_add_le_tanh_bound (p : ℕ) {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p) ≤
      1 / 2 - (1 / 2) * (Real.exp (2 * (p : ℝ) * x) - 1) / (Real.exp (2 * (p : ℝ) * x) + 1) := by
  set y : ℝ := 2 * (p : ℝ) * x
  have hu_le : (1 - 2 * x) ^ p ≤ Real.exp (-y) := by
    simpa [y, neg_mul] using rpow_one_sub_two_mul_le_exp_neg p hx1
  have hu_nn : 0 ≤ (1 - 2 * x) ^ p := pow_nonneg (by linarith) p
  have hmono : (1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p) ≤ Real.exp (-y) / (1 + Real.exp (-y)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hu_le zero_le_one]
  refine hmono.trans_eq ?_
  have hexp_mul : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden1 : 1 + Real.exp (-y) ≠ 0 := by positivity
  have hden2 : Real.exp y + 1 ≠ 0 := by positivity
  field_simp [hden1, hden2]
  have h1 : Real.exp (-y) * (Real.exp y + 1) = 1 + Real.exp (-y) := by
    rw [mul_add, mul_comm (Real.exp (-y)) (Real.exp y), hexp_mul, mul_one]
  linarith [h1]

private lemma tanh_exp_ge_quad {t : ℝ} (ht : 0 ≤ t) :
    (t + t ^ 2) / (1 + t + t ^ 2) ≤ (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) := by
  have hexp_ge : 1 + 2 * t + 2 * t ^ 2 ≤ Real.exp (2 * t) := by
    have hb := Real.sum_le_exp_of_nonneg (x := 2 * t) (by positivity) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    nlinarith [hb]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hexp_ge]

private lemma tanh_exp_ge_cubic {t : ℝ} (ht : 0 ≤ t) :
    (3 * t + 3 * t ^ 2 + 2 * t ^ 3) / (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) ≤
      (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1) := by
  have hexp_ge : 1 + 2 * t + 2 * t ^ 2 + (4 / 3 : ℝ) * t ^ 3 ≤ Real.exp (2 * t) := by
    have hb := Real.sum_le_exp_of_nonneg (x := 2 * t) (by positivity) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    nlinarith [hb]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hexp_ge]

private lemma nat_mul_inv_pow_le {p : ℕ} (hp6 : 6 ≤ p) :
    (p : ℝ) * (2 : ℝ)⁻¹ ^ p ≤ 6 / 64 := by
  induction p, hp6 using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm_ge6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
    have hstep : ((m + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1) ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ m := by
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
      have h2nn : 0 ≤ (2 : ℝ)⁻¹ ^ m := pow_nonneg (by norm_num) m
      nlinarith [hm_ge6]
    exact hstep.trans ih

private lemma nat_cube_mul_inv_pow_two_le {p : ℕ} (hp6 : 6 ≤ p) :
    (p : ℝ) ^ 3 * (2 : ℝ)⁻¹ ^ (2 * p) ≤ 216 / 4096 := by
  induction p, hp6 using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm_ge6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
    have hpow : (2 : ℝ)⁻¹ ^ (2 * (m + 1)) = (2 : ℝ)⁻¹ ^ (2 * m) * (1 / 4 : ℝ) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    have hpoly : (((m + 1 : ℕ) : ℝ)) ^ 3 * (1 / 4 : ℝ) ≤ (m : ℝ) ^ 3 := by
      push_cast
      nlinarith [sq_nonneg ((m : ℝ) - 6)]
    have h2nn : 0 ≤ (2 : ℝ)⁻¹ ^ (2 * m) := pow_nonneg (by norm_num) _
    calc ((m + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ)⁻¹ ^ (2 * (m + 1))
        = (2 : ℝ)⁻¹ ^ (2 * m) * (((m + 1 : ℕ) : ℝ) ^ 3 * (1 / 4 : ℝ)) := by rw [hpow]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ (2 * m) * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hpoly h2nn
      _ = (m : ℝ) ^ 3 * (2 : ℝ)⁻¹ ^ (2 * m) := mul_comm _ _
      _ ≤ 216 / 4096 := ih

private lemma sub_three_mul_pow_two_ge {p : ℕ} (hp6 : 6 ≤ p) :
    2 * (p : ℝ) ^ 2 ≤ ((p : ℝ) - 3) * (2 : ℝ) ^ p * (693 / 1000 : ℝ) := by
  induction p, hp6 using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm_ge6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 2 * (((m + 1 : ℕ) : ℝ)) ^ 2 ≤ 2 * (2 * (m : ℝ) ^ 2) := by
      push_cast; nlinarith [hm_ge6]
    have h2 : 2 * (2 * (m : ℝ) ^ 2) ≤ 2 * (((m : ℝ) - 3) * (2 : ℝ) ^ m * (693 / 1000 : ℝ)) := by
      linarith
    have h3 : 2 * (((m : ℝ) - 3) * (2 : ℝ) ^ m * (693 / 1000 : ℝ)) ≤
        (((m + 1 : ℕ) : ℝ) - 3) * (2 : ℝ) ^ (m + 1) * (693 / 1000 : ℝ) := by
      rw [pow_succ]; push_cast
      have h2m : 0 ≤ (2 : ℝ) ^ m := pow_nonneg (by norm_num) m
      nlinarith [h2m]
    exact h1.trans (h2.trans h3)

private lemma poly3_nonneg_of_mono {A B C t0 t1 t : ℝ} (ht0 : 0 ≤ t0) (ht : t0 ≤ t) (ht1 : t ≤ t1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hderiv : 3 * C * t1 ^ 2 ≤ B)
    (hval : 0 ≤ A + B * t0 + B * t0 ^ 2 - C * t0 ^ 3) :
    0 ≤ A + B * t + B * t ^ 2 - C * t ^ 3 := by
  have h1 : t ^ 2 + t * t0 + t0 ^ 2 ≤ 3 * t1 ^ 2 := by nlinarith
  have h2 : 0 ≤ B + B * (t + t0) - C * (t ^ 2 + t * t0 + t0 ^ 2) := by nlinarith
  have hdiff : A + B * t + B * t ^ 2 - C * t ^ 3 - (A + B * t0 + B * t0 ^ 2 - C * t0 ^ 3) =
      (t - t0) * (B + B * (t + t0) - C * (t ^ 2 + t * t0 + t0 ^ 2)) := by ring
  linarith [mul_nonneg (sub_nonneg.mpr ht) h2]

/-! ### Casewise truncated second-moment analytic bounds -/

private lemma purePSpin_trunc_ineq_p4 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((1 - (2 : ℝ)⁻¹ ^ 4) ^ 2 * (2 * Real.log 2)) * (u ^ 4 / (1 + u ^ 4)) ≤
      Real.log 2 - Real.binEntropy ((1 - u) / 2) := by
  have hlog2_lt := Real.log_two_lt_d9
  have hsum := log_two_sub_binEntropy_ge_sum 4 ⟨by linarith [hu.1], hu.2⟩
  norm_num [Finset.sum_range_succ] at hsum
  set t : ℝ := u ^ 2
  have ht0 : 0 ≤ t := sq_nonneg u
  have ht1 : t ≤ 1 := by nlinarith [hu.1, hu.2]
  have hpow : t ^ 2 = u ^ 4 ∧ t ^ 3 = u ^ 6 ∧ t ^ 4 = u ^ 8 :=
    ⟨by dsimp [t]; ring, by dsimp [t]; ring, by dsimp [t]; ring⟩
  set C : ℝ := (1 - (2 : ℝ)⁻¹ ^ 4) ^ 2 * (2 * Real.log 2)
  have hC_bd : C ≤ 121843 / 100000 := by dsimp [C]; linarith
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hQ : 0 ≤ 1 / 2 - (C - 1 / 12) * t + 8 / 15 * t ^ 2 + 17 / 168 * t ^ 3 +
      1 / 30 * t ^ 4 + 1 / 56 * t ^ 5 := by
    have h1 : 1 / 2 - (121843 / 100000 - 1 / 12 : ℝ) * t + 8 / 15 * t ^ 2 + 17 / 168 * t ^ 3 +
        1 / 30 * t ^ 4 + 1 / 56 * t ^ 5 ≤
        1 / 2 - (C - 1 / 12) * t + 8 / 15 * t ^ 2 + 17 / 168 * t ^ 3 +
        1 / 30 * t ^ 4 + 1 / 56 * t ^ 5 := by
      have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right hC_bd (1 / 12)) ht0
      linarith
    rcases le_total t (3 / 5 : ℝ) with ht_lo | ht_hi
    · set r : ℝ := 3 / 5 - t
      have hr0 : 0 ≤ r := sub_nonneg.mpr ht_lo
      have hrem : 0 ≤ 17 / 168 * t ^ 3 + 1 / 30 * t ^ 4 + 1 / 56 * t ^ 5 := by positivity
      have hid : 1 / 2 - (121843 / 100000 - 1 / 12 : ℝ) * (3 / 5 - r) +
          8 / 15 * (3 / 5 - r) ^ 2 =
          8 / 15 * r ^ 2 + (148529 / 300000 : ℝ) * r + (5471 / 500000 : ℝ) := by ring
      have ht_r : t = 3 / 5 - r := by dsimp [r]; ring
      have hquad : 0 ≤ 1 / 2 - (121843 / 100000 - 1 / 12 : ℝ) * t + 8 / 15 * t ^ 2 := by
        rw [ht_r, hid]; positivity
      linarith
    · rcases le_total t (78 / 100 : ℝ) with ht_mid | ht_top
      · set s : ℝ := t - 69 / 100
        have hs_abs : |s| ≤ 9 / 100 := abs_le.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
        have hs3 : -(9 / 100 : ℝ) ^ 3 ≤ s ^ 3 := by
          have := neg_abs_le (s ^ 3)
          rw [abs_pow] at this
          linarith [pow_le_pow_left₀ (abs_nonneg s) hs_abs 3]
        have hs5 : -(9 / 100 : ℝ) ^ 5 ≤ s ^ 5 := by
          have := neg_abs_le (s ^ 5)
          rw [abs_pow] at this
          linarith [pow_le_pow_left₀ (abs_nonneg s) hs_abs 5]
        have hs4 : 0 ≤ s ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
        have hid : 1 / 2 - (121843 / 100000 - 1 / 12 : ℝ) * (69 / 100 + s) +
            8 / 15 * (69 / 100 + s) ^ 2 + 17 / 168 * (69 / 100 + s) ^ 3 +
            1 / 30 * (69 / 100 + s) ^ 4 + 1 / 56 * (69 / 100 + s) ^ 5 =
            (15064223 / 16800000 : ℝ) * (s - 128033881 / 1205137840) ^ 2 +
              (844904244863273563 / 202463157120000000000 : ℝ) +
              (6677 / 24000 : ℝ) * s ^ 3 + (319 / 3360 : ℝ) * s ^ 4 + (1 / 56 : ℝ) * s ^ 5 := by
          ring
        have hrem : 0 ≤ (844904244863273563 / 202463157120000000000 : ℝ) +
            (6677 / 24000 : ℝ) * s ^ 3 + (1 / 56 : ℝ) * s ^ 5 := by linarith
        have ht_s : t = 69 / 100 + s := by dsimp [s]; ring
        have hsq_nn : 0 ≤ (15064223 / 16800000 : ℝ) * (s - 128033881 / 1205137840) ^ 2 := by
          positivity
        have h4_nn : 0 ≤ (319 / 3360 : ℝ) * s ^ 4 := by positivity
        have hpoly_lhs :
            0 ≤ 1 / 2 - (121843 / 100000 - 1 / 12 : ℝ) * t + 8 / 15 * t ^ 2 +
              17 / 168 * t ^ 3 + 1 / 30 * t ^ 4 + 1 / 56 * t ^ 5 := by
          rw [ht_s, hid]
          linarith [hsq_nn, hrem, h4_nn]
        linarith
      · set s : ℝ := t - 89 / 100
        have hs_abs : |s| ≤ 11 / 100 := abs_le.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
        have hs3 : -(11 / 100 : ℝ) ^ 3 ≤ s ^ 3 := by
          have := neg_abs_le (s ^ 3)
          rw [abs_pow] at this
          linarith [pow_le_pow_left₀ (abs_nonneg s) hs_abs 3]
        have hs5 : -(11 / 100 : ℝ) ^ 5 ≤ s ^ 5 := by
          have := neg_abs_le (s ^ 5)
          rw [abs_pow] at this
          linarith [pow_le_pow_left₀ (abs_nonneg s) hs_abs 5]
        have hs4 : 0 ≤ s ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
        have hid : 1 / 2 - (121843 / 100000 - 1 / 12 : ℝ) * (89 / 100 + s) +
            8 / 15 * (89 / 100 + s) ^ 2 + 17 / 168 * (89 / 100 + s) ^ 3 +
            1 / 30 * (89 / 100 + s) ^ 4 + 1 / 56 * (89 / 100 + s) ^ 5 =
            (18275363 / 16800000 : ℝ) * (s + 137566007 / 1462029040) ^ 2 +
              (1180984771192593403 / 245620878720000000000 : ℝ) +
              (20233 / 56000 : ℝ) * s ^ 3 + (379 / 3360 : ℝ) * s ^ 4 + (1 / 56 : ℝ) * s ^ 5 := by
          ring
        have hrem : 0 ≤ (1180984771192593403 / 245620878720000000000 : ℝ) +
            (20233 / 56000 : ℝ) * s ^ 3 + (1 / 56 : ℝ) * s ^ 5 := by linarith
        have ht_s : t = 89 / 100 + s := by dsimp [s]; ring
        have hsq_nn : 0 ≤ (18275363 / 16800000 : ℝ) * (s + 137566007 / 1462029040) ^ 2 := by
          positivity
        have h4_nn : 0 ≤ (379 / 3360 : ℝ) * s ^ 4 := by positivity
        have hpoly_lhs :
            0 ≤ 1 / 2 - (121843 / 100000 - 1 / 12 : ℝ) * t + 8 / 15 * t ^ 2 +
              17 / 168 * t ^ 3 + 1 / 30 * t ^ 4 + 1 / 56 * t ^ 5 := by
          rw [ht_s, hid]
          linarith [hsq_nn, hrem, h4_nn]
        linarith
  have hpoly : C * t ^ 2 ≤ (t / 2 + t ^ 2 / 12 + t ^ 3 / 30 + t ^ 4 / 56) * (1 + t ^ 2) := by
    have hdiff_factor :
        (t / 2 + t ^ 2 / 12 + t ^ 3 / 30 + t ^ 4 / 56) * (1 + t ^ 2) - C * t ^ 2 =
          t * (1 / 2 - (C - 1 / 12) * t + 8 / 15 * t ^ 2 + 17 / 168 * t ^ 3 +
            1 / 30 * t ^ 4 + 1 / 56 * t ^ 5) := by ring
    have hdiff_nn :
        0 ≤ (t / 2 + t ^ 2 / 12 + t ^ 3 / 30 + t ^ 4 / 56) * (1 + t ^ 2) - C * t ^ 2 := by
      rw [hdiff_factor]; exact mul_nonneg ht0 hQ
    linarith
  have hdiv : C * (t ^ 2 / (1 + t ^ 2)) ≤ t / 2 + t ^ 2 / 12 + t ^ 3 / 30 + t ^ 4 / 56 := by
    rw [mul_div_assoc', div_le_iff₀ hden]; exact hpoly
  rw [hpow.1, hpow.2.1, hpow.2.2] at hdiv
  have hrhs_eq : t / 2 + u ^ 4 / 12 + u ^ 6 / 30 + u ^ 8 / 56 =
      u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 30 + u ^ 8 / 56 := rfl
  rw [← hrhs_eq] at hsum
  exact hdiv.trans hsum

private lemma purePSpin_trunc_ineq_small_x_tail {p : ℕ} (hp6 : 6 ≤ p) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ p) :
    x * (1 - Real.log x) ≤
      ((2 - (2 : ℝ)⁻¹ ^ p) * Real.log 2 * (2 : ℝ)⁻¹ ^ p) +
        ((1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * Real.log 2) *
          (((p : ℝ) * x + ((p : ℝ) * x) ^ 2) / (1 + (p : ℝ) * x + ((p : ℝ) * x) ^ 2)) := by
  set a : ℝ := (2 : ℝ)⁻¹ ^ p
  have ha_pos : 0 < a := pow_pos (by norm_num) p
  have ha_le : a ≤ 1 / 64 := by
    have : a ≤ (2 : ℝ)⁻¹ ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hp6
    linarith [show (2 : ℝ)⁻¹ ^ 6 = 1 / 64 by norm_num]
  have hlin := x_mul_one_sub_log_le_tangent ha_pos hx0
  have hlog_a : -Real.log a = (p : ℝ) * Real.log 2 := by
    dsimp [a]; rw [inv_pow, Real.log_inv, neg_neg, Real.log_pow]
  set t : ℝ := (p : ℝ) * x
  have ht0 : 0 ≤ t := by positivity
  have ht_hi : t ≤ (3 / 2 : ℝ) * (p : ℝ) * a := by
    have hm := mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg p)
    calc t = (p : ℝ) * x := rfl
      _ ≤ (p : ℝ) * ((3 / 2 : ℝ) * a) := hm
      _ = (3 / 2 : ℝ) * (p : ℝ) * a := by ring
  have hp_a_le : (p : ℝ) * a ≤ 6 / 64 := nat_mul_inv_pow_le hp6
  have ht_le_small : t ≤ 9 / 64 := by
    have h1 : (3 / 2 : ℝ) * ((p : ℝ) * a) ≤ (3 / 2 : ℝ) * (6 / 64) :=
      mul_le_mul_of_nonneg_left hp_a_le (by norm_num)
    linarith
  have ht3_div : Real.log 2 * t ^ 3 / a ≤ Real.log 2 * (3 / 2 : ℝ) ^ 3 * (216 / 4096) := by
    have hpow : t ^ 3 ≤ ((3 / 2 : ℝ) * (p : ℝ) * a) ^ 3 := pow_le_pow_left₀ ht0 ht_hi 3
    have ha2 : (2 : ℝ)⁻¹ ^ (2 * p) = a ^ 2 := by
      dsimp [a]; rw [mul_comm, pow_mul]
    have hcube := nat_cube_mul_inv_pow_two_le hp6
    rw [ha2] at hcube
    have h1 : t ^ 3 / a ≤ ((3 / 2 : ℝ) * (p : ℝ) * a) ^ 3 / a :=
      div_le_div_of_nonneg_right hpow ha_pos.le
    have h2 : ((3 / 2 : ℝ) * (p : ℝ) * a) ^ 3 / a =
        (3 / 2 : ℝ) ^ 3 * ((p : ℝ) ^ 3 * a ^ 2) := by
      field_simp [ha_pos.ne']
    have h3 : (3 / 2 : ℝ) ^ 3 * ((p : ℝ) ^ 3 * a ^ 2) ≤ (3 / 2 : ℝ) ^ 3 * (216 / 4096) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    calc Real.log 2 * t ^ 3 / a = Real.log 2 * (t ^ 3 / a) := by ring
      _ ≤ Real.log 2 * ((3 / 2 : ℝ) ^ 3 * (216 / 4096)) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans_le h3)) (Real.log_pos one_lt_two).le
      _ = Real.log 2 * (3 / 2 : ℝ) ^ 3 * (216 / 4096) := by ring
  have hden : 0 < 1 + t + t ^ 2 := by positivity
  set δ : ℝ := (2 - a) * Real.log 2 * a
  set c : ℝ := (1 - a) ^ 2 * Real.log 2
  have hcancel : δ + c = Real.log 2 := by dsimp [δ, c]; ring
  have hdiff :
      (δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) - (a + Real.log 2 * t) * (1 + t + t ^ 2) =
        a * ((2 - a) * Real.log 2 - 1 - t - t ^ 2 - Real.log 2 * t ^ 3 / a) := by
    have hsub : (δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) - (a + Real.log 2 * t) * (1 + t + t ^ 2) =
        (δ - a) + (δ + c - Real.log 2 - a) * t + (δ + c - Real.log 2 - a) * t ^ 2 -
          Real.log 2 * t ^ 3 := by ring
    rw [hsub, hcancel]
    dsimp [δ]
    field_simp [ha_pos.ne']
    ring
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hcoef : 0 ≤ (2 - a) * Real.log 2 - 1 - t - t ^ 2 - Real.log 2 * t ^ 3 / a := by
    have h2ma : (2 - a) * Real.log 2 ≥ (2 - 1 / 64 : ℝ) * (0.6931471803 : ℝ) :=
      mul_le_mul (by linarith) hlog2_gt.le (by positivity) (by linarith)
    nlinarith [ht_le_small, ht0, ht3_div, hlog2_lt]
  have hnum_le : a + Real.log 2 * t ≤ δ + c * ((t + t ^ 2) / (1 + t + t ^ 2)) := by
    rw [← sub_nonneg]
    have hrew : δ + c * ((t + t ^ 2) / (1 + t + t ^ 2)) - (a + Real.log 2 * t) =
        ((δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) -
          (a + Real.log 2 * t) * (1 + t + t ^ 2)) / (1 + t + t ^ 2) := by
      field_simp [hden.ne']
    rw [hrew, hdiff]
    exact div_nonneg (mul_nonneg ha_pos.le hcoef) hden.le
  refine hlin.trans (le_trans (le_of_eq ?_) hnum_le)
  have hml : -(Real.log a * x) = (-Real.log a) * x := by ring
  rw [sub_eq_add_neg, hml, hlog_a]
  dsimp [t]; ring

private lemma purePSpin_trunc_ineq_mid_x {p : ℕ} (hp6 : 6 ≤ p) {x : ℝ}
    (hx_lo : (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ p ≤ x) (hx_hi : (p : ℝ) * x ≤ 1 / (p : ℝ)) :
    x * (1 - Real.log x) ≤
      ((2 - (2 : ℝ)⁻¹ ^ p) * Real.log 2 * (2 : ℝ)⁻¹ ^ p) +
        ((1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * Real.log 2) *
          (((p : ℝ) * x + ((p : ℝ) * x) ^ 2) / (1 + (p : ℝ) * x + ((p : ℝ) * x) ^ 2)) := by
  set a : ℝ := 2 * (2 : ℝ)⁻¹ ^ p
  set b : ℝ := (2 : ℝ)⁻¹ ^ p
  have hp_pos : (0 : ℝ) < p := by positivity
  have ha_pos : 0 < a := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have hlin := x_mul_one_sub_log_le_tangent ha_pos hx0
  have hlog_a : -Real.log a = ((p : ℝ) - 1) * Real.log 2 := by
    dsimp [a]
    rw [Real.log_mul two_ne_zero (pow_pos (by norm_num) p).ne', inv_pow, Real.log_inv,
      Real.log_pow]
    ring
  set t : ℝ := (p : ℝ) * x
  set t0 : ℝ := (3 / 2 : ℝ) * (p : ℝ) * b
  have ht0 : 0 ≤ t0 := by positivity
  have ht_lo : t0 ≤ t := by
    have hm := mul_le_mul_of_nonneg_left hx_lo hp_pos.le
    calc t0 = (p : ℝ) * ((3 / 2 : ℝ) * b) := by dsimp [t0]; ring
      _ ≤ (p : ℝ) * x := hm
  have hb_le : b ≤ 1 / 64 := by
    have : b ≤ (2 : ℝ)⁻¹ ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hp6
    linarith [show (2 : ℝ)⁻¹ ^ 6 = 1 / 64 by norm_num]
  have hp_b_le : (p : ℝ) * b ≤ 6 / 64 := nat_mul_inv_pow_le hp6
  have hden : 0 < 1 + t + t ^ 2 := by positivity
  set δ : ℝ := (2 - b) * Real.log 2 * b
  set c : ℝ := (1 - b) ^ 2 * Real.log 2
  have hcancel : δ + c = Real.log 2 := by dsimp [δ, c]; ring
  have hdiff :
      (δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) -
          (2 * b + ((p : ℝ) - 1) / (p : ℝ) * Real.log 2 * t) * (1 + t + t ^ 2) =
        (δ - 2 * b) + (Real.log 2 / (p : ℝ) - 2 * b) * t +
          (Real.log 2 / (p : ℝ) - 2 * b) * t ^ 2 -
          ((p : ℝ) - 1) / (p : ℝ) * Real.log 2 * t ^ 3 := by
    have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have h1 : (δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) -
        (2 * b + ((p : ℝ) - 1) / (p : ℝ) * Real.log 2 * t) * (1 + t + t ^ 2) =
        (δ - 2 * b) + (δ + c - Real.log 2 + Real.log 2 / (p : ℝ) - 2 * b) * t +
          (δ + c - Real.log 2 + Real.log 2 / (p : ℝ) - 2 * b) * t ^ 2 -
          ((p : ℝ) - 1) / (p : ℝ) * Real.log 2 * t ^ 3 := by
      field_simp [hpne]; ring
    rw [h1, hcancel]
    ring
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  set B : ℝ := Real.log 2 / (p : ℝ) - 2 * b
  set C : ℝ := ((p : ℝ) - 1) / (p : ℝ) * Real.log 2
  have hC_nn : 0 ≤ C := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact mul_nonneg (div_nonneg (by linarith) hp_pos.le) (Real.log_pos one_lt_two).le
  have hderiv : 3 * C * (1 / (p : ℝ)) ^ 2 ≤ B := by
    have hp3_sq := sub_three_mul_pow_two_ge hp6
    have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos zero_lt_two p
    have hlog_ge : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith
    have hp_m3 : 0 ≤ (p : ℝ) - 3 := by
      have : (6 : ℝ) ≤ p := by exact_mod_cast hp6
      linarith
    have h1 : 2 * (p : ℝ) ^ 2 ≤ ((p : ℝ) - 3) * (2 : ℝ) ^ p * Real.log 2 :=
      hp3_sq.trans (mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg hp_m3 hpow2_pos.le))
    have hdiv : 2 * b ≤ ((p : ℝ) - 3) * Real.log 2 / (p : ℝ) ^ 2 := by
      have h2b_eq : 2 * b = (2 * (p : ℝ) ^ 2) / ((p : ℝ) ^ 2 * (2 : ℝ) ^ p) := by
        dsimp [b]; rw [inv_pow]; field_simp [hp_pos.ne', hpow2_pos.ne']
      have hrhs_eq : ((p : ℝ) - 3) * Real.log 2 / (p : ℝ) ^ 2 =
          (((p : ℝ) - 3) * (2 : ℝ) ^ p * Real.log 2) / ((p : ℝ) ^ 2 * (2 : ℝ) ^ p) := by
        field_simp [hp_pos.ne', hpow2_pos.ne']
      rw [h2b_eq, hrhs_eq]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hC_le : 3 * C * (1 / (p : ℝ)) ^ 2 ≤ 3 * Real.log 2 / (p : ℝ) ^ 2 := by
      have hm1 : ((p : ℝ) - 1) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
      have hmul : C ≤ Real.log 2 := by
        calc C = ((p : ℝ) - 1) / (p : ℝ) * Real.log 2 := rfl
          _ ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right hm1 (Real.log_pos one_lt_two).le
          _ = Real.log 2 := one_mul _
      calc 3 * C * (1 / (p : ℝ)) ^ 2 ≤ 3 * Real.log 2 * (1 / (p : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) (sq_nonneg _)
        _ = 3 * Real.log 2 / (p : ℝ) ^ 2 := by ring
    have heq : Real.log 2 / (p : ℝ) - 3 * Real.log 2 / (p : ℝ) ^ 2 =
        ((p : ℝ) - 3) * Real.log 2 / (p : ℝ) ^ 2 := by
      field_simp [hp_pos.ne']
    dsimp [B]; linarith
  have hB_nn : 0 ≤ B := (mul_nonneg (mul_nonneg (by norm_num) hC_nn) (sq_nonneg _)).trans hderiv
  have hval_t0 : 0 ≤ (δ - 2 * b) + B * t0 + B * t0 ^ 2 - C * t0 ^ 3 := by
    have hBt0 : 0 ≤ B * t0 ^ 2 := mul_nonneg hB_nn (sq_nonneg t0)
    have hlin_t0 : (Real.log 2 / (p : ℝ) - 2 * b) * t0 + (δ - 2 * b) =
        b * ((7 / 2 - b) * Real.log 2 - 3 * ((p : ℝ) * b) - 2) := by
      dsimp [δ, t0]; field_simp [hp_pos.ne']; ring
    have ht0_cube : C * t0 ^ 3 ≤ b * (Real.log 2 * (27 / 8 : ℝ) * (216 / 4096)) := by
      have hm1 : ((p : ℝ) - 1) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
      have hb2 : (2 : ℝ)⁻¹ ^ (2 * p) = b ^ 2 := by dsimp [b]; rw [mul_comm, pow_mul]
      have hcube := nat_cube_mul_inv_pow_two_le hp6
      rw [hb2] at hcube
      calc C * t0 ^ 3 = (((p : ℝ) - 1) / (p : ℝ)) * (Real.log 2 * (27 / 8 : ℝ) *
            ((p : ℝ) ^ 3 * b ^ 2) * b) := by
            dsimp [C, t0]; ring
        _ ≤ 1 * (Real.log 2 * (27 / 8 : ℝ) * (216 / 4096) * b) := by
            refine mul_le_mul hm1 (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcube (by positivity)) (by positivity))
              (by positivity) zero_le_one
        _ = b * (Real.log 2 * (27 / 8 : ℝ) * (216 / 4096)) := by ring
    have hcoeff : 0 ≤ (7 / 2 - b) * Real.log 2 - 3 * ((p : ℝ) * b) - 2 -
        Real.log 2 * (27 / 8 : ℝ) * (216 / 4096) := by
      have h72 : (7 / 2 - b) * Real.log 2 ≥ (7 / 2 - 1 / 64 : ℝ) * (0.6931471803 : ℝ) :=
        mul_le_mul (by linarith) hlog2_gt.le (by positivity) (by linarith)
      nlinarith [hp_b_le, hlog2_lt]
    have hmul := mul_nonneg (by positivity : 0 ≤ b) hcoeff
    linarith [hlin_t0, ht0_cube, hBt0]
  have hpoly_nn : 0 ≤ (δ - 2 * b) + B * t + B * t ^ 2 - C * t ^ 3 :=
    poly3_nonneg_of_mono ht0 ht_lo hx_hi hB_nn hC_nn hderiv hval_t0
  have hnum_le : 2 * b + ((p : ℝ) - 1) / (p : ℝ) * Real.log 2 * t ≤
      δ + c * ((t + t ^ 2) / (1 + t + t ^ 2)) := by
    rw [← sub_nonneg]
    have hrew : δ + c * ((t + t ^ 2) / (1 + t + t ^ 2)) -
        (2 * b + ((p : ℝ) - 1) / (p : ℝ) * Real.log 2 * t) =
        ((δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) -
          (2 * b + ((p : ℝ) - 1) / (p : ℝ) * Real.log 2 * t) * (1 + t + t ^ 2)) /
          (1 + t + t ^ 2) := by
      field_simp [hden.ne']
    rw [hrew, hdiff]
    exact div_nonneg hpoly_nn hden.le
  refine hlin.trans (le_trans (le_of_eq ?_) hnum_le)
  have hml : -(Real.log a * x) = (-Real.log a) * x := by ring
  rw [sub_eq_add_neg, hml, hlog_a]
  dsimp [a, b, t]
  field_simp [hp_pos.ne']

private lemma purePSpin_trunc_ineq_ge10 {p : ℕ} (hp10 : 10 ≤ p) {x : ℝ}
    (hx0 : 0 < x) (hx_hi : x ≤ 1 / 10) :
    x * (1 - Real.log x) ≤
      ((2 - (2 : ℝ)⁻¹ ^ p) * Real.log 2 * (2 : ℝ)⁻¹ ^ p) +
        ((1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * Real.log 2) *
          (((p : ℝ) * x + ((p : ℝ) * x) ^ 2) / (1 + (p : ℝ) * x + ((p : ℝ) * x) ^ 2)) := by
  have hp6 : 6 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  set t : ℝ := (p : ℝ) * x
  have ht0 : 0 < t := by positivity
  set b : ℝ := (2 : ℝ)⁻¹ ^ p
  set δ : ℝ := (2 - b) * Real.log 2 * b
  set c : ℝ := (1 - b) ^ 2 * Real.log 2
  have hb_le : b ≤ 1 / 1024 := by
    have : b ≤ (2 : ℝ)⁻¹ ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hp10
    linarith [show (2 : ℝ)⁻¹ ^ 10 = 1 / 1024 by norm_num]
  have hc_ge : 6917 / 10000 ≤ c := by
    have hlog2 := Real.log_two_gt_d9
    have h1mb : (1 - 1 / 1024 : ℝ) ^ 2 ≤ (1 - b) ^ 2 := by
      nlinarith [hb_le, show 0 ≤ b by positivity]
    dsimp [c]
    nlinarith [h1mb, hlog2]
  have hδ_nn : 0 ≤ δ := by
    have : 0 ≤ 2 - b := by linarith
    exact mul_nonneg (mul_nonneg this (Real.log_pos one_lt_two).le) (by positivity)
  have hx_mul_log_mono : ∀ {hi : ℝ}, hi < 1 → x ≤ hi →
      x * (1 - Real.log x) ≤ hi * (1 - Real.log hi) := by
    intro hi hhi1 hx_hi'
    rcases eq_or_lt_of_le hx_hi' with rfl | hlt
    · exact le_rfl
    · have hder : ∀ z ∈ Icc x hi, HasDerivAt (fun w : ℝ ↦ w * (1 - Real.log w))
          (-Real.log z) z := by
        intro z hz
        have hz_pos : 0 < z := hx0.trans_le hz.1
        have hd := (hasDerivAt_id z).mul
          ((hasDerivAt_const z (1 : ℝ)).sub (Real.hasDerivAt_log hz_pos.ne'))
        refine hd.congr_deriv ?_
        change (1 : ℝ) * (1 - Real.log z) + z * (0 - z⁻¹) = -Real.log z
        field_simp [hz_pos.ne']; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x hi)
        (fun z hz ↦ (hder z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hder z (interior_subset hz)).differentiableAt.differentiableWithinAt)
        fun z hz ↦ by
          have hz_mem : z ∈ Ioo x hi := by rwa [interior_Icc] at hz
          rw [(hder z (interior_subset hz)).deriv]
          exact neg_nonneg.mpr (Real.log_nonpos (hx0.le.trans hz_mem.1.le)
            (hz_mem.2.trans hhi1).le)
      exact hmono (left_mem_Icc.mpr hx_hi') (right_mem_Icc.mpr hx_hi') hx_hi'
  rcases le_total x ((3 / 2 : ℝ) * b) with h1 | h1
  · exact purePSpin_trunc_ineq_small_x_tail hp6 hx0 h1
  · rcases le_total ((p : ℝ) * x) (1 / (p : ℝ)) with h2 | h2
    · exact purePSpin_trunc_ineq_mid_x hp6 h1 h2
    · rcases le_total (1 : ℝ) t with h3 | h3
      · have hinc := hx_mul_log_mono (by norm_num) hx_hi
        have hlog10 : Real.log (1 / 10 : ℝ) = -(Real.log 2 + Real.log 5) := by
          rw [one_div, Real.log_inv, show (10 : ℝ) = 2 * 5 by norm_num,
            Real.log_mul two_ne_zero (by norm_num)]
        have hlhs_bd : (1 / 10 : ℝ) * (1 - Real.log (1 / 10)) ≤ 331 / 1000 := by
          rw [hlog10]; linarith [Real.log_two_lt_d9, log_five_lt]
        have hratio : (2 / 3 : ℝ) ≤ (t + t ^ 2) / (1 + t + t ^ 2) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [h3]
        have hrhs_bd : 331 / 1000 ≤ δ + c * ((t + t ^ 2) / (1 + t + t ^ 2)) := by
          have := mul_le_mul_of_nonneg_left hratio (by linarith : 0 ≤ c)
          linarith [hδ_nn, hc_ge]
        exact hinc.trans (hlhs_bd.trans hrhs_bd)
      · rcases le_total (3 / 5 : ℝ) t with h4 | h4
        · have hx_le_invp : x ≤ 1 / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]; linarith [show t = (p : ℝ) * x from rfl]
          have h1p_lt1 : 1 / (p : ℝ) < 1 := by
            rw [one_div_lt hp_pos (by norm_num), one_div, inv_one]
            exact_mod_cast (by omega : 1 < p)
          have hinc := hx_mul_log_mono h1p_lt1 hx_le_invp
          have hp_log_bd : (1 + Real.log (p : ℝ)) / (p : ℝ) ≤ 331 / 1000 := by
            have hp10r : (10 : ℝ) ≤ p := by exact_mod_cast hp10
            have h1 : Real.log ((p : ℝ) / 10) ≤ (p : ℝ) / 10 - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hp_pos (by norm_num))
            have h2 : Real.log (p : ℝ) - (Real.log 2 + Real.log 5) = Real.log ((p : ℝ) / 10) := by
              rw [Real.log_div hp_pos.ne' (by norm_num),
                show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
            have hnum : 1 + Real.log (p : ℝ) ≤ (Real.log 2 + Real.log 5) + (p : ℝ) / 10 := by
              linarith
            rw [div_le_iff₀ hp_pos]
            have h231 : Real.log 2 + Real.log 5 ≤ 231 / 100 := by
              linarith [Real.log_two_lt_d9, log_five_lt]
            nlinarith [hp10r]
          have hlog_eq : (1 / (p : ℝ)) * (1 - Real.log (1 / (p : ℝ))) =
              (1 + Real.log (p : ℝ)) / (p : ℝ) := by
            rw [one_div, Real.log_inv]; ring
          have hratio : (24 / 49 : ℝ) ≤ (t + t ^ 2) / (1 + t + t ^ 2) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith [h4]
          have hrhs_bd : 331 / 1000 ≤ δ + c * ((t + t ^ 2) / (1 + t + t ^ 2)) := by
            have := mul_le_mul_of_nonneg_left hratio (by linarith : 0 ≤ c)
            nlinarith [hδ_nn, hc_ge]
          rw [hlog_eq] at hinc
          exact hinc.trans (hp_log_bd.trans hrhs_bd)
        · set a : ℝ := 1 / (8 * (p : ℝ))
          have ha_pos : 0 < a := by positivity
          have hlin := x_mul_one_sub_log_le_tangent ha_pos hx0
          have hlog_a : -Real.log a = Real.log (8 * (p : ℝ)) := by
            dsimp [a]; rw [one_div, Real.log_inv, neg_neg]
          have hlog8p : 1 / 8 + Real.log (8 * (p : ℝ)) / (p : ℝ) ≤ 564 / 1000 := by
            have hp10r : (10 : ℝ) ≤ p := by exact_mod_cast hp10
            have h1 : Real.log ((p : ℝ) / 10) ≤ (p : ℝ) / 10 - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hp_pos (by norm_num))
            have hdecomp : Real.log (8 * (p : ℝ)) =
                4 * Real.log 2 + Real.log 5 + Real.log ((p : ℝ) / 10) := by
              have hmul : 8 * (p : ℝ) = (2 ^ 4 * 5) * ((p : ℝ) / 10) := by ring
              rw [hmul, Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) (by norm_num), Real.log_pow]
              ring
            have hbd : Real.log (8 * (p : ℝ)) ≤ 339 / 100 + (p : ℝ) / 10 := by
              rw [hdecomp]
              linarith [Real.log_two_lt_d9, log_five_lt, h1]
            have hmul : (1 / 8 : ℝ) * (p : ℝ) + Real.log (8 * (p : ℝ)) ≤
                (564 / 1000 : ℝ) * (p : ℝ) := by
              nlinarith [hp10r, hbd]
            rw [← mul_le_mul_iff_left₀ hp_pos]
            calc (1 / 8 + Real.log (8 * (p : ℝ)) / (p : ℝ)) * (p : ℝ)
                = (1 / 8 : ℝ) * (p : ℝ) + Real.log (8 * (p : ℝ)) := by field_simp [hp_pos.ne']
              _ ≤ (564 / 1000 : ℝ) * (p : ℝ) := hmul
          have hratio : (40 / 49 : ℝ) ≤ (1 + t) / (1 + t + t ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have hfac : 49 * (1 + t) - 40 * (1 + t + t ^ 2) = (3 - 5 * t) * (3 + 8 * t) := by ring
            have h1 : 0 ≤ 3 - 5 * t := by linarith
            have h2 : 0 ≤ 3 + 8 * t := by positivity
            linarith [mul_nonneg h1 h2]
          have h1p_le_t : 1 / (8 * (p : ℝ)) ≤ t / 8 := by
            have : 1 / (p : ℝ) ≤ t := h2
            linarith [show 1 / (8 * (p : ℝ)) = (1 / (p : ℝ)) / 8 by ring]
          have hlhs_t : a - Real.log a * x ≤ (1 / 8 + Real.log (8 * (p : ℝ)) / (p : ℝ)) * t := by
            have hml : -(Real.log a * x) = (-Real.log a) * x := by ring
            rw [sub_eq_add_neg, hml, hlog_a]
            have hprod : Real.log (8 * (p : ℝ)) * x = (Real.log (8 * (p : ℝ)) / (p : ℝ)) * t := by
              dsimp [t]; field_simp [hp_pos.ne']
            rw [hprod]
            dsimp [a]
            linarith [h1p_le_t]
          have hrhs_t : (564 / 1000 : ℝ) * t ≤ c * ((t + t ^ 2) / (1 + t + t ^ 2)) := by
            have h1 : c * (40 / 49) ≤ c * ((1 + t) / (1 + t + t ^ 2)) :=
              mul_le_mul_of_nonneg_left hratio (by linarith : 0 ≤ c)
            have h2 : (564 / 1000 : ℝ) ≤ c * (40 / 49) := by linarith
            have h3 := mul_le_mul_of_nonneg_right (h2.trans h1) ht0.le
            refine h3.trans_eq ?_
            ring
          have hcomb : (1 / 8 + Real.log (8 * (p : ℝ)) / (p : ℝ)) * t ≤ (564 / 1000 : ℝ) * t :=
            mul_le_mul_of_nonneg_right hlog8p ht0.le
          linarith [hlin, hlhs_t, hcomb, hrhs_t, hδ_nn]

private lemma purePSpin_trunc_ineq_p5 {x : ℝ} (hx0 : 0 < x) (hx_hi : x ≤ 1 / 10) :
    x * (1 - Real.log x) ≤
      ((2 - (2 : ℝ)⁻¹ ^ 5) * Real.log 2 * (2 : ℝ)⁻¹ ^ 5) +
        ((1 - (2 : ℝ)⁻¹ ^ 5) ^ 2 * Real.log 2) *
          ((3 * (5 * x) + 3 * (5 * x) ^ 2 + 2 * (5 * x) ^ 3) /
            (3 + 3 * (5 * x) + 3 * (5 * x) ^ 2 + 2 * (5 * x) ^ 3)) := by
  set b : ℝ := (2 : ℝ)⁻¹ ^ 5
  set δ : ℝ := (2 - b) * Real.log 2 * b
  set c : ℝ := (1 - b) ^ 2 * Real.log 2
  set t : ℝ := (5 : ℝ) * x
  have hb_val : b = 1 / 32 := by norm_num [b]
  have hcancel : δ + c = Real.log 2 := by dsimp [δ, c]; ring
  have hden : 0 < 3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3 := by
    have : 0 ≤ t := by dsimp [t]; positivity
    positivity
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hδ_ge : 42644 / 1000000 ≤ δ := by dsimp [δ]; rw [hb_val]; linarith [hlog2_gt]
  have hc_ge : 65049 / 100000 ≤ c := by dsimp [c]; rw [hb_val]; linarith [hlog2_gt]
  rcases le_total x (1 / 25 : ℝ) with hx1 | hx1
  · have hlin := x_mul_one_sub_log_le_tangent (by norm_num : (0 : ℝ) < 1 / 32) hx0
    have hlog_b : -Real.log (1 / 32 : ℝ) = 5 * Real.log 2 := by
      rw [one_div, Real.log_inv, neg_neg, show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
      ring
    have ht_hi : t ≤ 1 / 5 := by dsimp [t]; linarith
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have hdiff :
        (δ * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) + c * (3 * t + 3 * t ^ 2 + 2 * t ^ 3)) -
            (b + Real.log 2 * t) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) =
          b * (3 * ((2 - b) * Real.log 2 - 1) - 3 * t - 3 * t ^ 2 - 2 * t ^ 3) -
            Real.log 2 * (t ^ 3 + 2 * t ^ 4) := by
      have h1 : (δ * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) + c * (3 * t + 3 * t ^ 2 + 2 * t ^ 3)) -
          (b + Real.log 2 * t) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) =
          3 * (δ - b) + (δ + c - Real.log 2 - b) * (3 * t + 3 * t ^ 2 + 2 * t ^ 3) -
            Real.log 2 * (t ^ 3 + 2 * t ^ 4) := by ring
      rw [h1, hcancel]
      dsimp [δ]; ring
    have ht_pow : Real.log 2 * (t ^ 3 + 2 * t ^ 4) ≤
        b * (32 * (0.6931471808 : ℝ) * ((1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4)) := by
      have h1 : t ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ ht0 ht_hi 3
      have h2 : t ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ ht0 ht_hi 4
      have hm := mul_le_mul hlog2_lt.le
        (by linarith : t ^ 3 + 2 * t ^ 4 ≤ (1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4)
        (by positivity) (by norm_num)
      rw [hb_val]
      linarith
    have hcoef : 0 ≤ b * (3 * ((2 - b) * Real.log 2 - 1) - 3 * t - 3 * t ^ 2 - 2 * t ^ 3) -
        Real.log 2 * (t ^ 3 + 2 * t ^ 4) := by
      have ht2 : t ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht_hi 2
      have ht3 : t ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ ht0 ht_hi 3
      have hpos : 0 ≤ (3 * ((2 - b) * Real.log 2 - 1) - 3 * t - 3 * t ^ 2 - 2 * t ^ 3) -
          32 * (0.6931471808 : ℝ) * ((1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4) := by
        rw [hb_val]
        nlinarith [hlog2_gt, ht0, ht_hi, ht2, ht3]
      have hmul : 0 ≤ b * ((3 * ((2 - b) * Real.log 2 - 1) - 3 * t - 3 * t ^ 2 - 2 * t ^ 3) -
          32 * (0.6931471808 : ℝ) * ((1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4)) :=
        mul_nonneg (by positivity : 0 ≤ b) hpos
      have hbd_eq : b * (32 * (0.6931471808 : ℝ) * ((1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4)) =
          (0.6931471808 : ℝ) * ((1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4) := by
        rw [hb_val]; ring
      have h_sub_le : Real.log 2 * (t ^ 3 + 2 * t ^ 4) ≤
          (0.6931471808 : ℝ) * ((1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4) := by
        calc Real.log 2 * (t ^ 3 + 2 * t ^ 4)
            ≤ b * (32 * (0.6931471808 : ℝ) * ((1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4)) := ht_pow
          _ = (0.6931471808 : ℝ) * ((1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4) := hbd_eq
      have hmul_exp :
          b * (3 * ((2 - b) * Real.log 2 - 1) - 3 * t - 3 * t ^ 2 - 2 * t ^ 3) -
              (0.6931471808 : ℝ) * ((1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4) =
            b * ((3 * ((2 - b) * Real.log 2 - 1) - 3 * t - 3 * t ^ 2 - 2 * t ^ 3) -
              32 * (0.6931471808 : ℝ) * ((1 / 5 : ℝ) ^ 3 + 2 * (1 / 5 : ℝ) ^ 4)) := by
        rw [← hbd_eq]; ring
      rw [← hmul_exp] at hmul
      exact sub_nonneg.mpr (h_sub_le.trans (sub_nonneg.mp hmul))
    have hml : -(Real.log (1 / 32 : ℝ) * x) = (-Real.log (1 / 32 : ℝ)) * x := by ring
    have hlin' : x * (1 - Real.log x) ≤ b + Real.log 2 * t := by
      have h1 : x * (1 - Real.log x) ≤ 1 / 32 + (-Real.log (1 / 32 : ℝ)) * x := by
        linarith [hlin, hml]
      rw [hlog_b] at h1
      rw [hb_val]; dsimp [t]; linarith [h1]
    refine hlin'.trans ?_
    rw [← sub_nonneg]
    have hrew : δ + c * ((3 * t + 3 * t ^ 2 + 2 * t ^ 3) / (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3)) -
        (b + Real.log 2 * t) =
        ((δ * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) + c * (3 * t + 3 * t ^ 2 + 2 * t ^ 3)) -
          (b + Real.log 2 * t) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3)) /
          (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) := by
      rw [eq_div_iff hden.ne', sub_mul, add_mul,
        mul_assoc c _ (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3), div_mul_cancel₀ _ hden.ne']
    rw [hrew, hdiff]
    exact div_nonneg hcoef hden.le
  · rcases le_total x (67 / 1000 : ℝ) with hx2 | hx2
    · have hlin := x_mul_one_sub_log_le_tangent (by norm_num : (0 : ℝ) < 1 / 20) hx0
      have hlog20 : -Real.log (1 / 20 : ℝ) ≤ 3 := by
        rw [one_div, Real.log_inv, neg_neg]; exact log_twenty_lt.le
      have hlin' : x * (1 - Real.log x) ≤ 1 / 20 + (3 / 5 : ℝ) * t := by
        have h1 : -(Real.log (1 / 20 : ℝ) * x) = (-Real.log (1 / 20 : ℝ)) * x := by ring
        have h2 : (-Real.log (1 / 20 : ℝ)) * x ≤ 3 * x := mul_le_mul_of_nonneg_right hlog20 hx0.le
        dsimp [t]; linarith
      have ht_lo : 0 ≤ t - 1 / 5 := by dsimp [t]; linarith
      have ht_hi : 0 ≤ 67 / 200 - t := by dsimp [t]; linarith
      have h1 : (42644 / 1000000 : ℝ) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) +
          (65049 / 100000 : ℝ) * (3 * t + 3 * t ^ 2 + 2 * t ^ 3) ≤
          δ * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) + c * (3 * t + 3 * t ^ 2 + 2 * t ^ 3) := by
        have ht0 : 0 ≤ t := by dsimp [t]; positivity
        nlinarith [hδ_ge, hc_ge]
      have hfac :
          (42644 / 1000000 : ℝ) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) +
              (65049 / 100000 : ℝ) * (3 * t + 3 * t ^ 2 + 2 * t ^ 3) -
              (1 / 20 + (3 / 5 : ℝ) * t) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) =
            ((67 / 200 - t) * (92457 / 31250000 : ℝ) +
                (t - 1 / 5) * (2753043021 / 2000000000000 : ℝ)) / (27 / 200 : ℝ) +
              (t - 1 / 5) * (67 / 200 - t) *
                ((6 / 5 : ℝ) * t ^ 2 + (288933 / 250000 : ℝ) * t +
                  (20425731 / 50000000 : ℝ)) := by ring
      have hpoly_nn :
          0 ≤ (42644 / 1000000 : ℝ) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) +
            (65049 / 100000 : ℝ) * (3 * t + 3 * t ^ 2 + 2 * t ^ 3) -
            (1 / 20 + (3 / 5 : ℝ) * t) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) := by
        rw [hfac]
        have hquad : 0 ≤ (6 / 5 : ℝ) * t ^ 2 + (288933 / 250000 : ℝ) * t +
            (20425731 / 50000000 : ℝ) := by
          have : 0 ≤ t := by dsimp [t]; positivity
          positivity
        exact add_nonneg (div_nonneg (by positivity) (by norm_num))
          (mul_nonneg (mul_nonneg ht_lo ht_hi) hquad)
      refine hlin'.trans ?_
      rw [← sub_nonneg]
      have hrew : δ + c * ((3 * t + 3 * t ^ 2 + 2 * t ^ 3) / (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3)) -
          (1 / 20 + (3 / 5 : ℝ) * t) =
          ((δ * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) + c * (3 * t + 3 * t ^ 2 + 2 * t ^ 3)) -
            (1 / 20 + (3 / 5 : ℝ) * t) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3)) /
            (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) := by
        rw [eq_div_iff hden.ne', sub_mul, add_mul,
          mul_assoc c _ (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3), div_mul_cancel₀ _ hden.ne']
      rw [hrew]
      exact div_nonneg (by linarith) hden.le
    · have hlin := x_mul_one_sub_log_le_tangent (by norm_num : (0 : ℝ) < 1 / 12) hx0
      have hlog12 : -Real.log (1 / 12 : ℝ) ≤ 25 / 10 := by
        rw [one_div, Real.log_inv, neg_neg, show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
          Real.log_mul (by positivity) (by norm_num), Real.log_pow]
        linarith [hlog2_lt, log_three_lt]
      have hlin' : x * (1 - Real.log x) ≤ 1 / 12 + (1 / 2 : ℝ) * t := by
        have h1 : -(Real.log (1 / 12 : ℝ) * x) = (-Real.log (1 / 12 : ℝ)) * x := by ring
        have h2 : (-Real.log (1 / 12 : ℝ)) * x ≤ (25 / 10 : ℝ) * x :=
          mul_le_mul_of_nonneg_right hlog12 hx0.le
        dsimp [t]; linarith
      have ht_lo : 0 ≤ t - 67 / 200 := by dsimp [t]; linarith
      have ht_hi : 0 ≤ 1 / 2 - t := by dsimp [t]; linarith
      have h1 : (42644 / 1000000 : ℝ) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) +
          (65049 / 100000 : ℝ) * (3 * t + 3 * t ^ 2 + 2 * t ^ 3) ≤
          δ * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) + c * (3 * t + 3 * t ^ 2 + 2 * t ^ 3) := by
        have ht0 : 0 ≤ t := by dsimp [t]; positivity
        nlinarith [hδ_ge, hc_ge]
      have hfac :
          (42644 / 1000000 : ℝ) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) +
              (65049 / 100000 : ℝ) * (3 * t + 3 * t ^ 2 + 2 * t ^ 3) -
              (1 / 12 + (1 / 2 : ℝ) * t) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) =
            ((1 / 2 - t) * (12675994813 / 6000000000000 : ℝ) +
                (t - 67 / 200) * (82301 / 3000000 : ℝ)) / (33 / 200 : ℝ) +
              (t - 67 / 200) * (1 / 2 - t) *
                (t ^ 2 + (836549 / 750000 : ℝ) * t + (65168383 / 150000000 : ℝ)) := by ring
      have hpoly_nn :
          0 ≤ (42644 / 1000000 : ℝ) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) +
            (65049 / 100000 : ℝ) * (3 * t + 3 * t ^ 2 + 2 * t ^ 3) -
            (1 / 12 + (1 / 2 : ℝ) * t) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) := by
        rw [hfac]
        have hquad : 0 ≤ t ^ 2 + (836549 / 750000 : ℝ) * t + (65168383 / 150000000 : ℝ) := by
          have : 0 ≤ t := by dsimp [t]; positivity
          positivity
        exact add_nonneg (div_nonneg (by positivity) (by norm_num))
          (mul_nonneg (mul_nonneg ht_lo ht_hi) hquad)
      refine hlin'.trans ?_
      rw [← sub_nonneg]
      have hrew : δ + c * ((3 * t + 3 * t ^ 2 + 2 * t ^ 3) / (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3)) -
          (1 / 12 + (1 / 2 : ℝ) * t) =
          ((δ * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) + c * (3 * t + 3 * t ^ 2 + 2 * t ^ 3)) -
            (1 / 12 + (1 / 2 : ℝ) * t) * (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3)) /
            (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3) := by
        rw [eq_div_iff hden.ne', sub_mul, add_mul,
          mul_assoc c _ (3 + 3 * t + 3 * t ^ 2 + 2 * t ^ 3), div_mul_cancel₀ _ hden.ne']
      rw [hrew]
      exact div_nonneg (by linarith) hden.le

private lemma purePSpin_trunc_p6_to_p9_poly_lo {p : ℕ} (hp6 : 6 ≤ p) (hp9 : p ≤ 9) {t : ℝ}
    (ht_lo : 1 / (p : ℝ) ≤ t) (ht_hi : t ≤ (p : ℝ) / 30) :
    0 ≤ ((2 - (2 : ℝ)⁻¹ ^ p) * Real.log 2 * (2 : ℝ)⁻¹ ^ p - 1 / 30) +
      (Real.log 2 - 1 / 30 - (3409 / 1000 : ℝ) / (p : ℝ)) * t +
      (Real.log 2 - 1 / 30 - (3409 / 1000 : ℝ) / (p : ℝ)) * t ^ 2 -
      ((3409 / 1000 : ℝ) / (p : ℝ)) * t ^ 3 := by
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  interval_cases p
  · refine poly3_nonneg_of_mono (by norm_num) ht_lo ht_hi
      (by norm_num; linarith) (by positivity) (by norm_num; linarith) (by norm_num; linarith)
  · refine poly3_nonneg_of_mono (by norm_num) ht_lo ht_hi
      (by norm_num; linarith) (by positivity) (by norm_num; linarith) (by norm_num; linarith)
  · refine poly3_nonneg_of_mono (by norm_num) ht_lo ht_hi
      (by norm_num; linarith) (by positivity) (by norm_num; linarith) (by norm_num; linarith)
  · refine poly3_nonneg_of_mono (by norm_num) ht_lo ht_hi
      (by norm_num; linarith) (by positivity) (by norm_num; linarith) (by norm_num; linarith)

private lemma purePSpin_trunc_p6_to_p9_poly_hi {p : ℕ} (hp6 : 6 ≤ p) (hp9 : p ≤ 9) {t : ℝ}
    (ht_lo : (p : ℝ) / 30 ≤ t) (ht_hi : t ≤ (p : ℝ) / 20) :
    0 ≤ ((2 - (2 : ℝ)⁻¹ ^ p) * Real.log 2 * (2 : ℝ)⁻¹ ^ p - 1 / 20) +
      (Real.log 2 - 1 / 20 - (3 : ℝ) / (p : ℝ)) * t +
      (Real.log 2 - 1 / 20 - (3 : ℝ) / (p : ℝ)) * t ^ 2 -
      ((3 : ℝ) / (p : ℝ)) * t ^ 3 := by
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  interval_cases p
  · refine poly3_nonneg_of_mono (by norm_num) ht_lo ht_hi
      (by norm_num; linarith) (by positivity) (by norm_num; linarith) (by norm_num; linarith)
  · refine poly3_nonneg_of_mono (by norm_num) ht_lo ht_hi
      (by norm_num; linarith) (by positivity) (by norm_num; linarith) (by norm_num; linarith)
  · refine poly3_nonneg_of_mono (by norm_num) ht_lo ht_hi
      (by norm_num; linarith) (by positivity) (by norm_num; linarith) (by norm_num; linarith)
  · refine poly3_nonneg_of_mono (by norm_num) ht_lo ht_hi
      (by norm_num; linarith) (by positivity) (by norm_num; linarith) (by norm_num; linarith)

private lemma purePSpin_trunc_ineq_p6_to_p9 {p : ℕ} (hp6 : 6 ≤ p) (hp9 : p ≤ 9) {x : ℝ}
    (hx0 : 0 < x) (hx_hi : x ≤ 1 / 20) :
    x * (1 - Real.log x) ≤
      ((2 - (2 : ℝ)⁻¹ ^ p) * Real.log 2 * (2 : ℝ)⁻¹ ^ p) +
        ((1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * Real.log 2) *
          (((p : ℝ) * x + ((p : ℝ) * x) ^ 2) / (1 + (p : ℝ) * x + ((p : ℝ) * x) ^ 2)) := by
  rcases le_total x ((3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ p) with h1 | h1
  · exact purePSpin_trunc_ineq_small_x_tail hp6 hx0 h1
  · rcases le_total ((p : ℝ) * x) (1 / (p : ℝ)) with h2 | h2
    · exact purePSpin_trunc_ineq_mid_x hp6 h1 h2
    · set b : ℝ := (2 : ℝ)⁻¹ ^ p
      set δ : ℝ := (2 - b) * Real.log 2 * b
      set c : ℝ := (1 - b) ^ 2 * Real.log 2
      set t : ℝ := (p : ℝ) * x
      have hp_pos : (0 : ℝ) < p := by positivity
      have hcancel : δ + c = Real.log 2 := by dsimp [δ, c]; ring
      have hden : 0 < 1 + t + t ^ 2 := by positivity
      have hlog2_gt := Real.log_two_gt_d9
      have hlog2_lt := Real.log_two_lt_d9
      rcases le_total x (1 / 30 : ℝ) with h30 | h30
      · have hlin := x_mul_one_sub_log_le_tangent (by norm_num : (0 : ℝ) < 1 / 30) hx0
        have hlog30 : -Real.log (1 / 30 : ℝ) ≤ 3409 / 1000 := by
          rw [one_div, Real.log_inv, neg_neg, show (30 : ℝ) = 2 * 3 * 5 by norm_num,
            Real.log_mul (by positivity) (by norm_num),
            Real.log_mul (by positivity) (by norm_num)]
          linarith [hlog2_lt, log_three_lt, log_five_lt]
        have hlin' : x * (1 - Real.log x) ≤ 1 / 30 + (3409 / 1000 : ℝ) / (p : ℝ) * t := by
          have h1' : -(Real.log (1 / 30 : ℝ) * x) = (-Real.log (1 / 30 : ℝ)) * x := by ring
          have h2' : (-Real.log (1 / 30 : ℝ)) * x ≤ (3409 / 1000 : ℝ) * x :=
            mul_le_mul_of_nonneg_right hlog30 hx0.le
          have hp_eq : (3409 / 1000 : ℝ) / (p : ℝ) * t = (3409 / 1000 : ℝ) * x := by
            dsimp [t]; field_simp [hp_pos.ne']
          linarith
        set A : ℝ := δ - 1 / 30
        set B : ℝ := Real.log 2 - 1 / 30 - (3409 / 1000 : ℝ) / (p : ℝ)
        set C : ℝ := (3409 / 1000 : ℝ) / (p : ℝ)
        have hdiff :
            (δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) -
                (1 / 30 + C * t) * (1 + t + t ^ 2) =
              A + B * t + B * t ^ 2 - C * t ^ 3 := by
          have h1' : (δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) -
              (1 / 30 + C * t) * (1 + t + t ^ 2) =
              (δ - 1 / 30) + (δ + c - 1 / 30 - C) * t +
                (δ + c - 1 / 30 - C) * t ^ 2 - C * t ^ 3 := by ring
          rw [h1', hcancel]
        have ht_hi : t ≤ (p : ℝ) / 30 := by
          have hm := mul_le_mul_of_nonneg_left h30 hp_pos.le
          calc t = (p : ℝ) * x := rfl
            _ ≤ (p : ℝ) * (1 / 30 : ℝ) := hm
            _ = (p : ℝ) / 30 := by ring
        have hpoly_nn : 0 ≤ A + B * t + B * t ^ 2 - C * t ^ 3 :=
          purePSpin_trunc_p6_to_p9_poly_lo hp6 hp9 h2 ht_hi
        refine hlin'.trans ?_
        rw [← sub_nonneg]
        have hrew : δ + c * ((t + t ^ 2) / (1 + t + t ^ 2)) - (1 / 30 + C * t) =
            ((δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) - (1 / 30 + C * t) * (1 + t + t ^ 2)) /
              (1 + t + t ^ 2) := by
          rw [eq_div_iff hden.ne', sub_mul, add_mul,
            mul_assoc c _ (1 + t + t ^ 2), div_mul_cancel₀ _ hden.ne']
        rw [hrew, hdiff]
        exact div_nonneg hpoly_nn hden.le
      · have hlin := x_mul_one_sub_log_le_tangent (by norm_num : (0 : ℝ) < 1 / 20) hx0
        have hlog20 : -Real.log (1 / 20 : ℝ) ≤ 3 := by
          rw [one_div, Real.log_inv, neg_neg]; exact log_twenty_lt.le
        have hlin' : x * (1 - Real.log x) ≤ 1 / 20 + (3 : ℝ) / (p : ℝ) * t := by
          have h1' : -(Real.log (1 / 20 : ℝ) * x) = (-Real.log (1 / 20 : ℝ)) * x := by ring
          have h2' : (-Real.log (1 / 20 : ℝ)) * x ≤ 3 * x :=
            mul_le_mul_of_nonneg_right hlog20 hx0.le
          have hp_eq : (3 : ℝ) / (p : ℝ) * t = 3 * x := by dsimp [t]; field_simp [hp_pos.ne']
          linarith
        set A : ℝ := δ - 1 / 20
        set B : ℝ := Real.log 2 - 1 / 20 - (3 : ℝ) / (p : ℝ)
        set C : ℝ := (3 : ℝ) / (p : ℝ)
        have hdiff :
            (δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) -
                (1 / 20 + C * t) * (1 + t + t ^ 2) =
              A + B * t + B * t ^ 2 - C * t ^ 3 := by
          have h1' : (δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) -
              (1 / 20 + C * t) * (1 + t + t ^ 2) =
              (δ - 1 / 20) + (δ + c - 1 / 20 - C) * t +
                (δ + c - 1 / 20 - C) * t ^ 2 - C * t ^ 3 := by ring
          rw [h1', hcancel]
        have ht_lo : (p : ℝ) / 30 ≤ t := by
          have hm := mul_le_mul_of_nonneg_left h30 hp_pos.le
          calc (p : ℝ) / 30 = (p : ℝ) * (1 / 30 : ℝ) := by ring
            _ ≤ (p : ℝ) * x := hm
        have ht_hi : t ≤ (p : ℝ) / 20 := by
          have hm := mul_le_mul_of_nonneg_left hx_hi hp_pos.le
          calc t = (p : ℝ) * x := rfl
            _ ≤ (p : ℝ) * (1 / 20 : ℝ) := hm
            _ = (p : ℝ) / 20 := by ring
        have hpoly_nn : 0 ≤ A + B * t + B * t ^ 2 - C * t ^ 3 :=
          purePSpin_trunc_p6_to_p9_poly_hi hp6 hp9 ht_lo ht_hi
        refine hlin'.trans ?_
        rw [← sub_nonneg]
        have hrew : δ + c * ((t + t ^ 2) / (1 + t + t ^ 2)) - (1 / 20 + C * t) =
            ((δ * (1 + t + t ^ 2) + c * (t + t ^ 2)) - (1 / 20 + C * t) * (1 + t + t ^ 2)) /
              (1 + t + t ^ 2) := by
          rw [eq_div_iff hden.ne', sub_mul, add_mul,
            mul_assoc c _ (1 + t + t ^ 2), div_mul_cancel₀ _ hden.ne']
        rw [hrew, hdiff]
        exact div_nonneg hpoly_nn hden.le

private lemma two_log2_u_pow_six_div_le_poly4 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (9 / 10)) :
    (2 * Real.log 2) * (u ^ 6 / (1 + u ^ 6)) ≤
      u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 30 + u ^ 8 / 56 := by
  have hlog2 := Real.log_two_lt_d9
  set t : ℝ := u ^ 2
  have ht0 : 0 ≤ t := sq_nonneg u
  have ht_hi : t ≤ 81 / 100 := by dsimp [t]; nlinarith [hu.1, hu.2]
  have hpow2 : t ^ 2 = u ^ 4 := by dsimp [t]; ring
  have hpow3 : t ^ 3 = u ^ 6 := by dsimp [t]; ring
  have hpow4 : t ^ 4 = u ^ 8 := by dsimp [t]; ring
  rw [← hpow2, ← hpow3, ← hpow4]
  have hden : 0 < 1 + t ^ 3 := by positivity
  rw [mul_div_assoc', div_le_iff₀ hden]
  have h1 : (2 * Real.log 2) * t ^ 3 ≤ (13863 / 10000) * t ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht0 3)
  have h2 : (13863 / 10000 : ℝ) * t ^ 3 ≤
      (t / 2 + t ^ 2 / 12 + t ^ 3 / 30 + t ^ 4 / 56) * (1 + t ^ 3) := by
    have hfac :
        (t / 2 + t ^ 2 / 12 + t ^ 3 / 30 + t ^ 4 / 56) * (1 + t ^ 3) -
            (13863 / 10000 : ℝ) * t ^ 3 =
          t * ((81 / 100 - t) *
            (-(t ^ 5 / 56) - (803 : ℝ) * t ^ 4 / 16800 - (205043 : ℝ) * t ^ 3 / 1680000 -
              (34536161 : ℝ) * t ^ 2 / 56000000 + (14337552877 : ℝ) * t / 16800000000 +
              (1021341783037 : ℝ) / 1680000000000) +
            (423771858001 : ℝ) / 56000000000000) := by ring
    have hrem : 0 ≤ -(t ^ 5 / 56) - (803 : ℝ) * t ^ 4 / 16800 -
        (205043 : ℝ) * t ^ 3 / 1680000 - (34536161 : ℝ) * t ^ 2 / 56000000 +
        (14337552877 : ℝ) * t / 16800000000 + (1021341783037 : ℝ) / 1680000000000 := by
      have ht2 : t ^ 2 ≤ (81 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht_hi 2
      have ht3 : t ^ 3 ≤ (81 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ ht0 ht_hi 3
      have ht4 : t ^ 4 ≤ (81 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ ht0 ht_hi 4
      have ht5 : t ^ 5 ≤ (81 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ ht0 ht_hi 5
      nlinarith [ht0, ht2, ht3, ht4, ht5]
    have hdiff_nn : 0 ≤ (t / 2 + t ^ 2 / 12 + t ^ 3 / 30 + t ^ 4 / 56) * (1 + t ^ 3) -
        (13863 / 10000 : ℝ) * t ^ 3 := by
      rw [hfac]
      exact mul_nonneg ht0 (add_nonneg (mul_nonneg (sub_nonneg.mpr ht_hi) hrem) (by norm_num))
    linarith
  exact h1.trans h2

private lemma two_log2_u_pow_five_div_le_poly2 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (4 / 5)) :
    (2 * Real.log 2) * (u ^ 5 / (1 + u ^ 5)) ≤ u ^ 2 / 2 + u ^ 4 / 12 := by
  have hlog2 := Real.log_two_lt_d9
  have hu0 : 0 ≤ u := hu.1
  have hu_hi : u ≤ 4 / 5 := hu.2
  have hden : 0 < 1 + u ^ 5 := by positivity
  rw [mul_div_assoc', div_le_iff₀ hden]
  have h1 : (2 * Real.log 2) * u ^ 5 ≤ (13863 / 10000) * u ^ 5 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu0 5)
  have h2 : (13863 / 10000 : ℝ) * u ^ 5 ≤ (u ^ 2 / 2 + u ^ 4 / 12) * (1 + u ^ 5) := by
    have hfac : (u ^ 2 / 2 + u ^ 4 / 12) * (1 + u ^ 5) - (13863 / 10000 : ℝ) * u ^ 5 =
        u ^ 2 * ((4 / 5 - u) *
          (-(u ^ 6 / 12) - u ^ 5 / 15 - (83 : ℝ) * u ^ 4 / 150 - (166 : ℝ) * u ^ 3 / 375 +
            (6193 : ℝ) * u ^ 2 / 6000 + (464 : ℝ) * u / 625 + (1856 : ℝ) / 3125) +
          (777 : ℝ) / 31250) := by ring
    have hrem : 0 ≤ -(u ^ 6 / 12) - u ^ 5 / 15 - (83 : ℝ) * u ^ 4 / 150 -
        (166 : ℝ) * u ^ 3 / 375 + (6193 : ℝ) * u ^ 2 / 6000 + (464 : ℝ) * u / 625 +
        (1856 : ℝ) / 3125 := by
      have hu3 : u ^ 3 ≤ (4 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu_hi 3
      have hu4 : u ^ 4 ≤ (4 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hu0 hu_hi 4
      have hu5 : u ^ 5 ≤ (4 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ hu0 hu_hi 5
      have hu6 : u ^ 6 ≤ (4 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ hu0 hu_hi 6
      nlinarith [hu0, hu3, hu4, hu5, hu6]
    have hdiff_nn :
        0 ≤ (u ^ 2 / 2 + u ^ 4 / 12) * (1 + u ^ 5) - (13863 / 10000 : ℝ) * u ^ 5 := by
      rw [hfac]
      exact mul_nonneg (sq_nonneg u)
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hu_hi) hrem) (by norm_num))
    linarith
  exact h1.trans h2

/-- Pointwise truncated-moment exponent bound: for all $p \ge 4$ and $x \in [0, 1/2]$,
$(1 - 2^{-p})^2 (2 \log 2) \frac{(1 - 2x)^p}{1 + (1 - 2x)^p} \le \log 2 - H(x)$. -/
theorem purePSpin_trunc_exponent_le {p : ℕ} (hp : 4 ≤ p) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    ((1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * (2 * Real.log 2)) *
        ((1 - 2 * x) ^ p / (1 + (1 - 2 * x) ^ p)) ≤
      Real.log 2 - Real.binEntropy x := by
  set u : ℝ := 1 - 2 * x
  have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hx_eq : (1 - u) / 2 = x := by dsimp [u]; ring
  rcases eq_or_lt_of_le hp with rfl | hp5
  · simpa [hx_eq] using purePSpin_trunc_ineq_p4 hu_Icc
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp only [Real.binEntropy_zero, sub_zero]
    have hval : (1 - 2 * (0 : ℝ)) ^ p / (1 + (1 - 2 * (0 : ℝ)) ^ p) = 1 / 2 := by norm_num
    rw [hval]
    have hb_nn : 0 ≤ (2 : ℝ)⁻¹ ^ p := by positivity
    have hb_le : (2 : ℝ)⁻¹ ^ p ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hsq_le : (1 - (2 : ℝ)⁻¹ ^ p) ^ 2 ≤ 1 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hsq_le (Real.log_pos one_lt_two).le
    linarith
  have hx_lt1 : x < 1 := hx.2.trans_lt (by norm_num)
  have hmono_rat : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / (1 + a) ≤ b / (1 + b) := by
    intro a b ha hab
    have hden_a : 0 < 1 + a := by linarith
    have hden_b : 0 < 1 + b := by linarith
    rw [div_le_div_iff₀ hden_a hden_b]
    linarith
  have hu_pow_le : ∀ {q : ℕ}, q ≤ p → u ^ p ≤ u ^ q := fun hq ↦
    pow_le_pow_of_le_one hu_Icc.1 hu_Icc.2 hq
  have hratio_le_of_le : ∀ {q : ℕ}, q ≤ p →
      ((1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * (2 * Real.log 2)) * (u ^ p / (1 + u ^ p)) ≤
        (2 * Real.log 2) * (u ^ q / (1 + u ^ q)) := by
    intro q hq
    have h1 : (1 - (2 : ℝ)⁻¹ ^ p) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ (2 : ℝ)⁻¹ ^ p := by positivity
      have hle : (2 : ℝ)⁻¹ ^ p ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      nlinarith
    have h2 : u ^ p / (1 + u ^ p) ≤ u ^ q / (1 + u ^ q) :=
      hmono_rat (pow_nonneg hu_Icc.1 p) (hu_pow_le hq)
    have hlog_nn : 0 ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_pos one_lt_two).le
    have h3 : (2 * Real.log 2) * (u ^ p / (1 + u ^ p)) ≤ (2 * Real.log 2) * (u ^ q / (1 + u ^ q)) :=
      mul_le_mul_of_nonneg_left h2 hlog_nn
    have hup_nn : 0 ≤ u ^ p := pow_nonneg hu_Icc.1 p
    have hpos_rhs : 0 ≤ (2 * Real.log 2) * (u ^ p / (1 + u ^ p)) :=
      mul_nonneg hlog_nn (div_nonneg hup_nn (by linarith))
    calc ((1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * (2 * Real.log 2)) * (u ^ p / (1 + u ^ p))
        = (1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * ((2 * Real.log 2) * (u ^ p / (1 + u ^ p))) := by ring
      _ ≤ 1 * ((2 * Real.log 2) * (u ^ p / (1 + u ^ p))) :=
          mul_le_mul_of_nonneg_right h1 hpos_rhs
      _ ≤ (2 * Real.log 2) * (u ^ q / (1 + u ^ q)) := by rw [one_mul]; exact h3
  set c : ℝ := (1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * Real.log 2
  set δ : ℝ := (2 - (2 : ℝ)⁻¹ ^ p) * Real.log 2 * (2 : ℝ)⁻¹ ^ p
  have hc_nn : 0 ≤ c := by positivity
  have hfrom_small_x : x * (1 - Real.log x) ≤ δ + c * (1 - 2 * (u ^ p / (1 + u ^ p))) →
      ((1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * (2 * Real.log 2)) * (u ^ p / (1 + u ^ p)) ≤
        Real.log 2 - Real.binEntropy x := by
    intro h
    have hcancel : δ + c = Real.log 2 := by dsimp [δ, c]; ring
    have hbin : Real.binEntropy x ≤ x * (1 - Real.log x) := binEntropy_le_sub_mul_log hx0 hx_lt1
    have hineq : Real.binEntropy x ≤ δ + c * (1 - 2 * (u ^ p / (1 + u ^ p))) := hbin.trans h
    have hexpand : ((1 - (2 : ℝ)⁻¹ ^ p) ^ 2 * (2 * Real.log 2)) * (u ^ p / (1 + u ^ p)) =
        2 * c * (u ^ p / (1 + u ^ p)) := by dsimp [c]; ring
    rw [hexpand]
    linarith [hcancel]
  have h1m2_eq : ∀ {w : ℝ},
      w ≤ (Real.exp (2 * ((p : ℝ) * x)) - 1) / (Real.exp (2 * ((p : ℝ) * x)) + 1) →
      w ≤ 1 - 2 * (u ^ p / (1 + u ^ p)) := by
    intro w hw
    have hr := rpow_div_one_add_le_tanh_bound p hx0.le hx.2
    change u ^ p / (1 + u ^ p) ≤
      1 / 2 - (1 / 2) * (Real.exp (2 * (p : ℝ) * x) - 1) /
        (Real.exp (2 * (p : ℝ) * x) + 1) at hr
    have hrew : 2 * (p : ℝ) * x = 2 * ((p : ℝ) * x) := by ring
    rw [hrew, mul_div_assoc] at hr
    have h2le : 2 * (u ^ p / (1 + u ^ p)) ≤
        1 - (Real.exp (2 * ((p : ℝ) * x)) - 1) / (Real.exp (2 * ((p : ℝ) * x)) + 1) := by
      linarith [hr]
    linarith [hw, h2le]
  have hp5_ge : 5 ≤ p := by omega
  rcases eq_or_lt_of_le hp5_ge with rfl | hp6
  · rcases le_total x (1 / 10 : ℝ) with hx10 | hx10
    · refine hfrom_small_x (le_trans (purePSpin_trunc_ineq_p5 hx0 hx10) ?_)
      have hsub := h1m2_eq (tanh_exp_ge_cubic (by positivity : 0 ≤ (5 : ℝ) * x))
      dsimp only [δ, c]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa using hsub) hc_nn)
    · have hu_le : u ≤ 4 / 5 := by dsimp [u]; linarith
      have hsum := log_two_sub_binEntropy_ge_sum 2 ⟨by linarith [hu_Icc.1], hu_Icc.2⟩
      norm_num [Finset.sum_range_succ] at hsum
      rw [hx_eq] at hsum
      exact (hratio_le_of_le le_rfl).trans
        ((two_log2_u_pow_five_div_le_poly2 ⟨hu_Icc.1, hu_le⟩).trans hsum)
  · rcases le_or_gt p 9 with hp9 | hp10
    · rcases le_total x (1 / 20 : ℝ) with hx20 | hx20
      · refine hfrom_small_x (le_trans (purePSpin_trunc_ineq_p6_to_p9 hp6 hp9 hx0 hx20) ?_)
        dsimp only [δ, c]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (h1m2_eq (tanh_exp_ge_quad (by positivity))) hc_nn)
      · have hu_le : u ≤ 9 / 10 := by dsimp [u]; linarith
        have hsum := log_two_sub_binEntropy_ge_sum 4 ⟨by linarith [hu_Icc.1], hu_Icc.2⟩
        norm_num [Finset.sum_range_succ] at hsum
        rw [hx_eq] at hsum
        exact (hratio_le_of_le hp6).trans
          ((two_log2_u_pow_six_div_le_poly4 ⟨hu_Icc.1, hu_le⟩).trans hsum)
    · rcases le_total x (1 / 10 : ℝ) with hx10 | hx10
      · refine hfrom_small_x (le_trans (purePSpin_trunc_ineq_ge10 hp10 hx0 hx10) ?_)
        dsimp only [δ, c]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (h1m2_eq (tanh_exp_ge_quad (by positivity))) hc_nn)
      · have hu_le : u ≤ 4 / 5 := by dsimp [u]; linarith
        have hsum := log_two_sub_binEntropy_ge_sum 2 ⟨by linarith [hu_Icc.1], hu_Icc.2⟩
        norm_num [Finset.sum_range_succ] at hsum
        rw [hx_eq] at hsum
        exact (hratio_le_of_le (by omega)).trans
          ((two_log2_u_pow_five_div_le_poly2 ⟨hu_Icc.1, hu_le⟩).trans hsum)

end Papers.arxiv_2412_03511
