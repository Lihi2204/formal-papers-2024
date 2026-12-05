module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Curcio, G. Dattoli, E. Di Palma, P.
   Natalini, P. E. Ricci, "Nearly cosine series and generalized trigonometric functions",
   arXiv:2410.22850 (v1), https://arxiv.org/abs/2410.22850. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22850.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Umbral Gaussian `e_m(x)`, Exponential Realizations, and Gauss Integral Transforms

Formalization of Section 3 (`main.tex:335-405`) and Figures 4–5 of Curcio, Dattoli, Di Palma,
Natalini, and Ricci (`arXiv:2410.22850v1`):

1. **Umbral Gaussian `e_m(x)` (Eq 19, Fig 4)**: closed form `nearlyGauss_one`, strict positivity
   `nearlyGauss_pos_of_pos` for `m > 0`, heavy-tail comparisons against `e_0(x) = exp (-x ^ 2)`,
   smoothness and negative-value witness at `m = -1 / 2`, and total mass
   `integral_nearlyGauss_of_pos` for `m > 0`.
2. **Exponential realization & Gauss integral transform (Eqs 20–23b, Fig 5)**: double-umbral
   vacuum evaluations `cMinusAction`, `cPlusAction`, Eq (20), disproofs and repairs for Eqs (21),
   (22), and (23a)–(23b), and real-valued/negative-well checks for `nearlyHalfGauss`.

## Source correspondence & errata

* `main.tex` (`arXiv:2410.22850v1`):
  `\label{GrindEQ__19_}` & `\label{Fig_4}` (`nearlyGauss_one`, `nearlyGauss_pos_of_pos`,
  `nearlyGauss_zero_lt_nearlyGauss_one`, `nearlyGauss_zero_lt_nearlyGauss_half_two`,
  `nearlyGauss_neg_half_smooth`, `nearlyGauss_neg_half_two_neg`, `integral_nearlyGauss_of_pos`),
  `\label{GrindEQ__20_}` (`cMinusAction`, `cPlusAction`, `nearlyCos_div_gamma_eq_umbralSeries`,
  `nearlyCos_div_gamma_eq_tsum`),
  `\label{GrindEQ__21_}` (`eq21LiteralRHS`, `eq21_literal_disproof`, `hasSum_nearlyCos_div_gamma`;
  shifts `(m + 2r)!` to `(m + 2r + 1)!`),
  `\label{GrindEQ__22_}` (`eq22LiteralRHS`, `eq22_literal_disproof`,
  `cexp_neg_sq_eq_gauss_integral`; stray `x` in `2ibξx`),
  `\label{GrindEQ__23a_}`–`\label{GrindEQ__23b_}` & `\label{Fig_5}` (`eq23bLiteralRHS`,
  `eq23b_literal_disproof`, `nearlyCos_div_gamma_eq_halfGauss_integral`, `nearlyHalfGauss_ofReal`,
  `nearlyHalfGauss_zero_param`, `nearlyHalfGauss_zero_three_re_neg`; omits `1 / √π`, and Fig 5
  caption writes `e^{(1/2)}_m(-x)` while plotting `e^{(1/2)}_m(x)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22850

open Filter Finset MeasureTheory Topology
open scoped ContDiff Interval Nat

/-! ### 1. Private Helpers -/

private lemma tsum_le_sum_range_of_pair_nonpos' {f : ℕ → ℝ} (hf : Summable f) (n : ℕ)
    (hpair : ∀ k : ℕ, f (2 * k + n) + f (2 * k + n + 1) ≤ 0) :
    ∑' r : ℕ, f r ≤ ∑ r ∈ range n, f r := by
  let g : ℕ → ℝ := fun r ↦ f (r + n)
  have hshift := (hasSum_nat_add_iff' n).mpr hf.hasSum
  have hs : Summable g := (summable_nat_add_iff n).mpr hf
  have he : Summable fun k : ℕ ↦ g (2 * k) := hs.comp_injective fun _ _ h ↦ by omega
  have ho : Summable fun k : ℕ ↦ g (2 * k + 1) := hs.comp_injective fun _ _ h ↦ by omega
  have hle : ∑' r : ℕ, g r ≤ 0 := by
    rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
    exact tsum_nonpos fun k ↦ by simpa [g, Nat.add_assoc, Nat.add_comm 1 n] using hpair k
  exact sub_nonpos.mp (hshift.tsum_eq.symm ▸ hle)

private lemma add_one_add_natCast_ne_zero_of_gt_neg_one' {m : ℝ} (hm : -1 < m) (k : ℕ) :
    m + 1 + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma neg_one_pow_even' {n : ℕ} (hn : n % 2 = 0) : (-1 : ℝ) ^ n = 1 := by
  rw [show n = 2 * (n / 2) by omega, pow_mul]; norm_num

private lemma neg_one_pow_odd' {n : ℕ} (hn : n % 2 = 1) : (-1 : ℝ) ^ n = -1 := by
  rw [show n = 2 * (n / 2) + 1 by omega, pow_add, pow_mul]; norm_num

private lemma gamma_add_two_mul_add_one {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (r : ℕ) :
    Real.Gamma (m + 2 * (r : ℝ) + 1) =
      (ascPochhammer ℝ (2 * r)).eval (m + 1) * Real.Gamma (m + 1) := by
  have hm' : ∀ k : ℕ, m + 1 ≠ -(k : ℝ) := fun k hk ↦ hm k (by linear_combination hk)
  have h := (div_eq_iff (Real.Gamma_ne_zero hm')).mp
    (Real.Gamma_add_nat_div_Gamma_eq (n := 2 * r) (m + 1) hm')
  push_cast at h; simpa only [show m + 1 + 2 * (r : ℝ) = m + 2 * (r : ℝ) + 1 by ring] using h

private lemma integral_cexp_neg_sq :
    ∫ ξ : ℝ, (Real.exp (-ξ ^ 2) : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  have h := Complex.ofRealCLM.integral_comp_comm
    (by simpa using integrable_exp_neg_mul_sq one_pos : Integrable fun ξ : ℝ ↦ Real.exp (-ξ ^ 2))
  change ∫ ξ : ℝ, (Real.exp (-ξ ^ 2) : ℂ) = ((∫ ξ : ℝ, Real.exp (-ξ ^ 2) : ℝ) : ℂ) at h
  rw [h]; congr 1; simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)

/-! ### 2. Umbral Gaussian `e_m(x)` (Eq 19 and Figure 4) -/

private lemma integrableOn_one_sub_rpow_mul_exp {m : ℝ} (hm : 0 < m) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (m - 1) * Real.exp (-t * c)) (Set.Ioo 0 1) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hr := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
    (by linarith : -1 < m - 1)).comp_sub_left 1
  simp only [sub_self, sub_zero] at hr
  exact hr.symm.mul_continuousOn (by fun_prop)

private lemma nearlyGauss_eq_integral_Ioo {m : ℝ} (hm : 0 < m) (x : ℝ) :
    nearlyGauss m x =
      ∫ t in Set.Ioo (0 : ℝ) 1, m * ((1 - t) ^ (m - 1) * Real.exp (-t * x ^ 2)) := by
  rw [nearlyGauss_eq_integral hm, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]

/-- Closed form for `nearlyGauss 1` away from `0`: `e_1(x) = (1 - exp (-x ^ 2)) / x ^ 2`. -/
theorem nearlyGauss_one {x : ℝ} (hx : x ≠ 0) :
    nearlyGauss 1 x = (1 - Real.exp (-x ^ 2)) / x ^ 2 := by
  rw [nearlyGauss_eq_integral one_pos, one_mul, intervalIntegral.integral_congr (fun t _ ↦ by
      rw [sub_self, Real.rpow_zero, one_mul]; ring_nf : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (1 - t) ^ ((1 : ℝ) - 1) * Real.exp (-t * x ^ 2) = Real.exp ((-x ^ 2) * t)),
    TauCeti.integral_exp_mul (neg_ne_zero.mpr (pow_ne_zero 2 hx)), mul_one, mul_zero,
    Real.exp_zero]
  field_simp [hx]; ring

/-- Strict positivity `0 < nearlyGauss m x` for all `0 < m` and `x : ℝ` (including `m = 0.5`). -/
theorem nearlyGauss_pos_of_pos {m : ℝ} (hm : 0 < m) (x : ℝ) : 0 < nearlyGauss m x := by
  rw [nearlyGauss_eq_integral hm, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine mul_pos hm ((MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) (Real.exp_pos _).le)
    (integrableOn_one_sub_rpow_mul_exp hm (x ^ 2))).mpr ?_)
  rw [Set.inter_eq_right.mpr fun t ht ↦ Function.mem_support.mpr (mul_ne_zero
    (Real.rpow_pos_of_pos (by linarith [ht.2]) _).ne' (Real.exp_pos _).ne')]; simp

/-- Algebraic-tail comparison for Figure 4 (`m = 1` vs `m = 0`): for `2 ≤ |x|`,
`nearlyGauss 0 x < nearlyGauss 1 x`. -/
theorem nearlyGauss_zero_lt_nearlyGauss_one {x : ℝ} (hx : 2 ≤ |x|) :
    nearlyGauss 0 x < nearlyGauss 1 x := by
  have hx0 : x ≠ 0 := fun h ↦ by subst h; norm_num at hx
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
  have h1 : Real.exp (-x ^ 2) * (1 + x ^ 2) < 1 := by
    have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hx2.ne') (Real.exp_pos (-x ^ 2))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm] at h
  rw [nearlyGauss_zero_param, nearlyGauss_one hx0, lt_div_iff₀ hx2]; linarith

/-- Heavy-tail comparison for Figure 4 (`m = 0.5` vs `m = 0` at `x = 2`):
`nearlyGauss 0 2 < nearlyGauss (1 / 2) 2`. -/
theorem nearlyGauss_zero_lt_nearlyGauss_half_two :
    nearlyGauss 0 2 < nearlyGauss (1 / 2) 2 := by
  have h12 : (1 / 2 : ℝ) * nearlyGauss 1 2 ≤ nearlyGauss (1 / 2) 2 := by
    rw [nearlyGauss_eq_integral_Ioo one_pos, nearlyGauss_eq_integral_Ioo (by norm_num),
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on
      (((integrableOn_one_sub_rpow_mul_exp one_pos _).const_mul 1).const_mul _)
      ((integrableOn_one_sub_rpow_mul_exp (by norm_num) _).const_mul _) measurableSet_Ioo
      fun t ht ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by linarith [ht.2])]
    gcongr
    exact (one_le_inv₀ (Real.rpow_pos_of_pos (by linarith [ht.2]) (1 / 2))).mpr
      (Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) (by norm_num))
  have hexp : Real.exp (-4) < 1 / 16 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (1 / 16 : ℝ)⁻¹ = (2 : ℝ) ^ 4).trans_lt
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num))
  have h01 : nearlyGauss 0 2 < 1 / 2 * nearlyGauss 1 2 := by
    rw [nearlyGauss_zero_param, nearlyGauss_one two_ne_zero]; norm_num at hexp ⊢; linarith
  exact h01.trans_le h12

/-- Smoothness of `nearlyGauss (-1 / 2)` on `ℝ` (`-1 / 2 + 1 = 1 / 2 > 0`). -/
theorem nearlyGauss_neg_half_smooth : ContDiff ℝ ∞ (nearlyGauss (-1 / 2)) :=
  contDiff_nearlyGauss (add_one_add_natCast_ne_zero_of_gt_neg_one' (by norm_num))

private def negHalfTwoTerm : ℕ → ℚ
  | 0 => 1
  | r + 1 => -(8 / (2 * (r : ℚ) + 1)) * negHalfTwoTerm r

/-- Negative witness for Figure 4 (`m = -0.5` dips below `0`): `nearlyGauss (-1 / 2) 2 < 0`. -/
theorem nearlyGauss_neg_half_two_neg : nearlyGauss (-1 / 2) 2 < 0 := by
  let f : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * (2 : ℝ) ^ (2 * r) /
    (ascPochhammer ℝ r).eval (1 + (-1 / 2 : ℝ))
  have hsum : HasSum f (nearlyGauss (-1 / 2) 2) :=
    hasSum_nearlyGauss (add_one_add_natCast_ne_zero_of_gt_neg_one' (by norm_num)) 2
  have hrec : ∀ r : ℕ, f (r + 1) = -((8 : ℝ) / (2 * (r : ℝ) + 1)) * f r := fun r ↦ by
    have hpoch := (ascPochhammer_pos r (1 + (-1 / 2 : ℝ)) (by norm_num)).ne'
    dsimp only [f]; rw [ascPochhammer_succ_eval,
      show 1 + (-1 / 2 : ℝ) + (r : ℝ) = (2 * (r : ℝ) + 1) / 2 by ring, pow_succ (-1 : ℝ),
      show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]
    field_simp [hpoch, show (2 * (r : ℝ) + 1) ≠ 0 by positivity]; norm_num
  have hpair : ∀ k : ℕ, f (2 * k + 13) + f (2 * k + 13 + 1) ≤ 0 := fun k ↦ by
    set r := 2 * k + 13
    have hf_neg : f r ≤ 0 := by
      dsimp only [f]; rw [neg_one_pow_odd' (by omega), neg_one_mul, neg_div, neg_nonpos]
      exact div_nonneg (by positivity) (ascPochhammer_pos _ _ (by norm_num)).le
    have hfac : 0 ≤ 1 - (8 : ℝ) / (2 * (r : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : 8 ≤ 2 * r + 1)
    rw [hrec r, show f r + -((8 : ℝ) / (2 * (r : ℝ) + 1)) * f r =
      f r * (1 - 8 / (2 * (r : ℝ) + 1)) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hf_neg hfac
  have hq : ∀ r : ℕ, f r = (negHalfTwoTerm r : ℝ) := fun r ↦ by
    induction r with
    | zero => simp [f, negHalfTwoTerm]
    | succ r ih => rw [hrec r, ih, negHalfTwoTerm]; push_cast; ring
  have hsum13 : ∑ r ∈ range 13, f r = ((-37680637 / 248026779 : ℚ) : ℝ) := by
    simp_rw [hq, ← Rat.cast_sum]; norm_num [negHalfTwoTerm, sum_range_succ]
  have hle := (tsum_le_sum_range_of_pair_nonpos' hsum.summable 13 hpair).trans_eq hsum13
  rw [hsum.tsum_eq] at hle; norm_num at hle; linarith

private lemma integral_nearlyGauss_slice (m : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, m * ((1 - t) ^ (m - 1) * Real.exp (-t * x ^ 2)) =
      m * √Real.pi * (t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ (m - 1)) := by
  simp_rw [mul_assoc, MeasureTheory.integral_const_mul, integral_gaussian,
    Real.sqrt_div Real.pi_pos.le, show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]; ring

private lemma integrable_nearlyGauss_prod {m : ℝ} (hm : 0 < m) :
    Integrable (Function.uncurry fun t x : ℝ ↦
        m * ((1 - t) ^ (m - 1) * Real.exp (-t * x ^ 2)))
      ((volume.restrict (Set.Ioo 0 1)).prod (volume : Measure ℝ)) := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ m * ((1 - t) ^ (m - 1) * Real.exp (-t * x ^ 2))
  rw [integrable_prod_iff (by fun_prop : Measurable (Function.uncurry F)).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa [F, mul_assoc] using (integrable_exp_neg_mul_sq ht.1).const_mul (m * (1 - t) ^ (m - 1))
  · refine IntegrableOn.congr_fun (((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
        (a := 1 / 2) (b := m)).mpr ⟨by norm_num, hm⟩).const_mul (m * √Real.pi))
      (fun t ht ↦ ?_) measurableSet_Ioo
    rw [← integral_nearlyGauss_slice m ht.1]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, F]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm.le
      (mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) (Real.exp_pos _).le))]

/-- For `0 < m`, `nearlyGauss m` is integrable on `ℝ`. -/
theorem integrable_nearlyGauss_of_pos {m : ℝ} (hm : 0 < m) : Integrable (nearlyGauss m) := by
  rw [funext (nearlyGauss_eq_integral_Ioo hm)]
  exact (integrable_nearlyGauss_prod hm).integral_prod_right

/-- Total mass of `nearlyGauss m` on `ℝ` for `0 < m`:
`∫ x, nearlyGauss m x = π * Γ(m + 1) / Γ(m + 1 / 2)`. -/
theorem integral_nearlyGauss_of_pos {m : ℝ} (hm : 0 < m) :
    ∫ x : ℝ, nearlyGauss m x = Real.pi * Real.Gamma (m + 1) / Real.Gamma (m + 1 / 2) := by
  calc ∫ x : ℝ, nearlyGauss m x
      = ∫ x : ℝ, ∫ t in Set.Ioo (0 : ℝ) 1, m * ((1 - t) ^ (m - 1) * Real.exp (-t * x ^ 2)) :=
        integral_congr_ae (.of_forall fun x ↦ nearlyGauss_eq_integral_Ioo hm x)
    _ = ∫ t in Set.Ioo (0 : ℝ) 1, ∫ x : ℝ, m * ((1 - t) ^ (m - 1) * Real.exp (-t * x ^ 2)) :=
        (MeasureTheory.integral_integral_swap (integrable_nearlyGauss_prod hm)).symm
    _ = m * √Real.pi * ProbabilityTheory.beta (1 / 2) m := by
        rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ integral_nearlyGauss_slice m ht.1,
          MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one,
          TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) hm]
    _ = Real.pi * Real.Gamma (m + 1) / Real.Gamma (m + 1 / 2) := by
        rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, Real.Gamma_add_one hm.ne',
          add_comm (1 / 2 : ℝ) m]
        field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < m + 1 / 2)).ne']
        nlinarith [Real.mul_self_sqrt Real.pi_pos.le]

/-! ### 3. Exponential Realization and Gauss Integral Transform (Eqs 20–23b, Fig 5) -/

/-- Umbral vacuum evaluation `c_-^s φ_{-,0} = 1 / Γ(s + 1)` from the exponential realization. -/
def cMinusAction (s : ℝ) : ℝ := (Real.Gamma (s + 1))⁻¹

/-- Defining formula for `cMinusAction`. -/
theorem cMinusAction_def (s : ℝ) : cMinusAction s = (Real.Gamma (s + 1))⁻¹ := by rfl

/-- Umbral vacuum evaluation `c_+^k φ_{+,0} = Γ(k + 1)` from the exponential realization. -/
def cPlusAction (k : ℝ) : ℝ := Real.Gamma (k + 1)

/-- Defining formula for `cPlusAction`. -/
theorem cPlusAction_def (k : ℝ) : cPlusAction k = Real.Gamma (k + 1) := by rfl

/-- At natural numbers `r : ℕ`, `cPlusAction r = r!`. -/
@[simp] theorem cPlusAction_natCast (r : ℕ) : cPlusAction (r : ℝ) = (r ! : ℝ) := by
  rw [cPlusAction_def, Real.Gamma_nat_eq_factorial]

/-- **Eq (20) (Umbral Series Form, `main.tex:360`)**: for `m + 1 ∉ -ℕ`,
`nearlyCos m x / Γ(m + 1) =`
`∑' r, (-1) ^ r * cPlusAction r * cMinusAction (m + 2 * r) / r! * x ^ (2 * r)`. -/
theorem nearlyCos_div_gamma_eq_umbralSeries {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (x : ℝ) :
    nearlyCos m x / Real.Gamma (m + 1) =
      ∑' r : ℕ, (-1 : ℝ) ^ r * cPlusAction (r : ℝ) * cMinusAction (m + 2 * (r : ℝ)) /
        (r ! : ℝ) * x ^ (2 * r) := by
  have hGm : Real.Gamma (m + 1) ≠ 0 := Real.Gamma_ne_zero fun k hk ↦ hm k (by linear_combination hk)
  rw [← ((hasSum_nearlyCos hm x).div_const (Real.Gamma (m + 1))).tsum_eq]
  refine tsum_congr fun r ↦ ?_
  rw [cPlusAction_natCast, cMinusAction_def, gamma_add_two_mul_add_one hm r]
  field_simp [hGm, ascPochhammer_eval_add_one_ne_zero hm (2 * r),
    Nat.cast_ne_zero.mpr r.factorial_ne_zero]

/-- **Eq (20) (Expanded Gamma Form, `main.tex:360`)**: for `m + 1 ∉ -ℕ`,
`nearlyCos m x / Γ(m + 1) = ∑' r, (-1) ^ r * Γ(r + 1) / (r! * Γ(m + 2 * r + 1)) * x ^ (2 * r)`. -/
theorem nearlyCos_div_gamma_eq_tsum {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    nearlyCos m x / Real.Gamma (m + 1) =
      ∑' r : ℕ, (-1 : ℝ) ^ r * Real.Gamma ((r : ℝ) + 1) /
        ((r ! : ℝ) * Real.Gamma (m + 2 * (r : ℝ) + 1)) * x ^ (2 * r) := by
  rw [nearlyCos_div_gamma_eq_umbralSeries hm x]
  exact tsum_congr fun r ↦ by rw [cPlusAction_def, cMinusAction_def]; ring

/-- Literal RHS of Eq (21) (`main.tex:371`), which shifts the denominator factorial from
`(m + 2r)!` (`Γ(m + 2r + 1)`) to `(m + 2r + 1)!` (`Γ(m + 2r + 2)`). -/
def eq21LiteralRHS (m x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r / Real.Gamma (m + 2 * (r : ℝ) + 2) * x ^ (2 * r)

/-- Defining series formula for `eq21LiteralRHS`. -/
theorem eq21LiteralRHS_def (m x : ℝ) :
    eq21LiteralRHS m x =
      ∑' r : ℕ, (-1 : ℝ) ^ r / Real.Gamma (m + 2 * (r : ℝ) + 2) * x ^ (2 * r) := by rfl

/-- **Eq (21) Erratum Disproof (`main.tex:371`)**: at `m = 1, x = 0`, the literal RHS evaluates to
`1 / 2` whereas `nearlyCos 1 0 / Γ(1 + 1) = 1`. -/
theorem eq21_literal_disproof :
    nearlyCos 1 0 / Real.Gamma (1 + 1) ≠ eq21LiteralRHS 1 0 := by
  have hlhs : nearlyCos 1 0 / Real.Gamma (1 + 1) = 1 := by
    rw [nearlyCos_zero_arg, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one]
  have hrhs : eq21LiteralRHS 1 0 = 1 / 2 := by
    rw [eq21LiteralRHS_def,
      (tsum_eq_single 0 fun r hr ↦ by simp [zero_pow (by omega : 2 * r ≠ 0)])]
    simp only [pow_zero, Nat.cast_zero, mul_zero, add_zero, one_div, mul_one,
      show (1 : ℝ) + 2 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hlhs, hrhs]; norm_num

/-- **Repaired Eq (21) (`HasSum` form)**: for `m + 1 ∉ -ℕ`,
`nearlyCos m x / Γ(m + 1) = ∑' r, (-1) ^ r / Γ(m + 2 * r + 1) * x ^ (2 * r)`. -/
theorem hasSum_nearlyCos_div_gamma {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r / Real.Gamma (m + 2 * (r : ℝ) + 1) * x ^ (2 * r))
      (nearlyCos m x / Real.Gamma (m + 1)) := by
  have hGm : Real.Gamma (m + 1) ≠ 0 := Real.Gamma_ne_zero fun k hk ↦ hm k (by linear_combination hk)
  refine ((hasSum_nearlyCos hm x).div_const (Real.Gamma (m + 1))).congr_fun fun r ↦ ?_
  rw [gamma_add_two_mul_add_one hm r]
  field_simp [hGm, ascPochhammer_eval_add_one_ne_zero hm (2 * r)]

/-- **Repaired Eq (21) (`tsum` form)**: `nearlyCos m x / Γ(m + 1)` equals the corrected series
with `Γ(m + 2 * r + 1)` in the denominator. -/
theorem nearlyCos_div_gamma_eq_repaired_tsum {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (x : ℝ) :
    nearlyCos m x / Real.Gamma (m + 1) =
      ∑' r : ℕ, (-1 : ℝ) ^ r / Real.Gamma (m + 2 * (r : ℝ) + 1) * x ^ (2 * r) :=
  (hasSum_nearlyCos_div_gamma hm x).tsum_eq.symm

/-- Literal RHS of Eq (22) (`main.tex:379`), which includes an extraneous factor `x` in the
exponent `2 * I * b * ξ * x`. -/
def eq22LiteralRHS (b x : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ)⁻¹ *
    ∫ ξ : ℝ, (Real.exp (-ξ ^ 2) : ℂ) * Complex.exp (2 * Complex.I * b * (ξ : ℂ) * x)

/-- Defining integral formula for `eq22LiteralRHS`. -/
theorem eq22LiteralRHS_def (b x : ℂ) :
    eq22LiteralRHS b x = (Real.sqrt Real.pi : ℂ)⁻¹ *
      ∫ ξ : ℝ, (Real.exp (-ξ ^ 2) : ℂ) * Complex.exp (2 * Complex.I * b * (ξ : ℂ) * x) := by rfl

/-- **Eq (22) Erratum Disproof (`main.tex:379`)**: at `b = 1, x = 0`, the literal RHS equals `1`
whereas `Complex.exp (-(1 ^ 2)) = Real.exp (-1) ≠ 1`. -/
theorem eq22_literal_disproof : Complex.exp (-(1 : ℂ) ^ 2) ≠ eq22LiteralRHS 1 0 := by
  have hrhs : eq22LiteralRHS 1 0 = 1 := by
    rw [eq22LiteralRHS_def]
    simp_rw [mul_zero, Complex.exp_zero, mul_one, integral_cexp_neg_sq]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  rw [hrhs, show Complex.exp (-(1 : ℂ) ^ 2) = (Real.exp (-1) : ℂ) by
    rw [one_pow, ← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.ofReal_exp],
    Ne, ← Complex.ofReal_one, Complex.ofReal_inj]
  exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne

/-- **Repaired Eq (22) (Gauss Integral Transform, `main.tex:379`)**:
`Complex.exp (-b ^ 2) = (√π)⁻¹ * ∫ ξ, exp (-ξ ^ 2) * Complex.exp (2 * I * b * ξ)`. -/
theorem cexp_neg_sq_eq_gauss_integral (b : ℂ) :
    Complex.exp (-b ^ 2) =
      (Real.sqrt Real.pi : ℂ)⁻¹ *
        ∫ ξ : ℝ, (Real.exp (-ξ ^ 2) : ℂ) * Complex.exp (2 * Complex.I * b * (ξ : ℂ)) := by
  have h := integral_cexp_quadratic (b := (-1 : ℂ)) (by simp) (2 * Complex.I * b) 0
  rw [show ∫ ξ : ℝ, Complex.exp (-1 * (ξ : ℂ) ^ 2 + 2 * Complex.I * b * (ξ : ℂ) + 0) =
      ∫ ξ : ℝ, (Real.exp (-ξ ^ 2) : ℂ) * Complex.exp (2 * Complex.I * b * (ξ : ℂ)) from
      integral_congr_ae (.of_forall fun ξ ↦ by
        dsimp only; rw [add_zero, Complex.exp_add, neg_one_mul, ← Complex.ofReal_pow,
          ← Complex.ofReal_neg, Complex.ofReal_exp]),
    show ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) by
      rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl,
    show Complex.exp (0 - (2 * Complex.I * b) ^ 2 / (4 * (-1 : ℂ))) = Complex.exp (-b ^ 2) by
      congr 1; rw [zero_sub, mul_pow, mul_pow, Complex.I_sq]; field_simp; ring] at h
  rw [h, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'), one_mul]

/-- Literal RHS of Eq (23b) (`main.tex:390`), which omits the normalization prefactor `(√π)⁻¹`. -/
def eq23bLiteralRHS (m x : ℝ) : ℂ :=
  ∫ ξ : ℝ, (Real.exp (-ξ ^ 2) : ℂ) * nearlyHalfGauss m (2 * Complex.I * (x : ℂ) * (ξ : ℂ))

/-- Defining integral formula for `eq23bLiteralRHS`. -/
theorem eq23bLiteralRHS_def (m x : ℝ) :
    eq23bLiteralRHS m x =
      ∫ ξ : ℝ,
        (Real.exp (-ξ ^ 2) : ℂ) * nearlyHalfGauss m (2 * Complex.I * (x : ℂ) * (ξ : ℂ)) :=
  by rfl

/-- **Eq (23b) Erratum Disproof (`main.tex:390`)**: at `m = 0, x = 0`, the literal RHS without
`1 / √π` equals `√π ≠ 1`, whereas `nearlyCos 0 0 / Γ(0 + 1) = 1`. -/
theorem eq23b_literal_disproof :
    (nearlyCos 0 0 : ℂ) / (Real.Gamma (0 + 1) : ℂ) ≠ eq23bLiteralRHS 0 0 := by
  have hrhs : eq23bLiteralRHS 0 0 = (Real.sqrt Real.pi : ℂ) := by
    rw [eq23bLiteralRHS_def]
    simp_rw [Complex.ofReal_zero, mul_zero, zero_mul, nearlyHalfGauss_zero_arg,
      Complex.ofReal_zero, zero_add, Complex.Gamma_one, inv_one, mul_one, integral_cexp_neg_sq]
  rw [show (nearlyCos 0 0 : ℂ) / (Real.Gamma (0 + 1) : ℂ) = 1 by
      rw [nearlyCos_zero_arg, zero_add, Real.Gamma_one]; norm_num,
    hrhs, Ne, ← Complex.ofReal_one, Complex.ofReal_inj]
  exact (Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])).ne

private lemma integrable_abs_pow_mul_exp_neg_sq (r : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ r * Real.exp (-ξ ^ 2)) := by
  have hIoi : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (r : ℝ) * Real.exp (-ξ ^ 2)) (Set.Ioi 0) := by
    simpa only [neg_mul, one_mul] using integrableOn_rpow_mul_exp_neg_mul_sq one_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) r] : (-1 : ℝ) < (r : ℝ))
  exact (TauCeti.MeasureTheory.integrable_comp_abs hIoi).congr
    (.of_forall fun ξ ↦ by simp only [Real.rpow_natCast, sq_abs])

private lemma integral_abs_pow_mul_exp_neg_sq (r : ℕ) :
    ∫ ξ : ℝ, |ξ| ^ r * Real.exp (-ξ ^ 2) = Real.Gamma ((r : ℝ) / 2 + 1 / 2) := by
  have hcomp : ∫ ξ : ℝ, |ξ| ^ r * Real.exp (-ξ ^ 2) =
      2 * ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ (r : ℝ) * Real.exp (-ξ ^ 2) := by
    have hca := integral_comp_abs (f := fun y : ℝ ↦ y ^ r * Real.exp (-y ^ 2))
    simp only [sq_abs] at hca
    rw [hca]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ by rw [Real.rpow_natCast]
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ Real.exp (-u) * u ^ ((r : ℝ) / 2 - 1 / 2)) zero_lt_two
  have hrhs : ∫ ξ in Set.Ioi (0 : ℝ), ((2 : ℝ) * ξ ^ ((2 : ℝ) - 1)) •
      (Real.exp (-(ξ ^ (2 : ℝ))) * (ξ ^ (2 : ℝ)) ^ ((r : ℝ) / 2 - 1 / 2)) =
      2 * ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ (r : ℝ) * Real.exp (-ξ ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    have hpow : ξ * (ξ ^ (2 : ℝ)) ^ ((r : ℝ) / 2 - 1 / 2) = ξ ^ (r : ℝ) := by
      rw [← Real.rpow_mul hξ.le, show ξ * ξ ^ (2 * ((r : ℝ) / 2 - 1 / 2)) =
        ξ ^ (1 : ℝ) * ξ ^ (2 * ((r : ℝ) / 2 - 1 / 2)) by rw [Real.rpow_one],
        ← Real.rpow_add hξ]; congr 1; ring
    rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← hpow, Real.rpow_two]
    ring
  rw [hcomp, ← hrhs, hsub, Real.Gamma_eq_integral (by positivity),
    show (r : ℝ) / 2 + 1 / 2 - 1 = (r : ℝ) / 2 - 1 / 2 by ring]

/-- **Repaired Eq (23b) (`main.tex:390`)**: for `m + 1 ∉ -ℕ` and `x : ℝ`, `(nearlyCos m x : ℂ) /
Γ(m + 1) = (√π)⁻¹ * ∫ ξ, exp (-ξ ^ 2) * nearlyHalfGauss m (2 * I * x * ξ)`. -/
theorem nearlyCos_div_gamma_eq_halfGauss_integral {m : ℝ}
    (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    (nearlyCos m x : ℂ) / (Real.Gamma (m + 1) : ℂ) =
      (Real.sqrt Real.pi : ℂ)⁻¹ *
        ∫ ξ : ℝ, (Real.exp (-ξ ^ 2) : ℂ) *
          nearlyHalfGauss m (2 * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  let coeff : ℕ → ℂ := fun r ↦ (-1 : ℂ) ^ r * (Real.Gamma ((r : ℝ) / 2 + 1) : ℂ) /
    ((r ! : ℂ) * Complex.Gamma ((m : ℂ) + (r : ℂ) + 1))
  let F : ℕ → ℝ → ℂ := fun r ξ ↦
    (Real.exp (-ξ ^ 2) : ℂ) * (coeff r * (2 * Complex.I * (x : ℂ) * (ξ : ℂ)) ^ r)
  have hF_int : ∀ r : ℕ, Integrable (F r) := fun r ↦ by
    rw [show F r = fun ξ : ℝ ↦ (coeff r * (2 * Complex.I * (x : ℂ)) ^ r) *
        ((ξ ^ r * Real.exp (-ξ ^ 2) : ℝ) : ℂ) from funext fun ξ ↦ by
      dsimp only [F]; rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_pow]; ring]
    exact (((integrable_abs_pow_mul_exp_neg_sq r).mono
      (by fun_prop : Continuous fun ξ : ℝ ↦ ξ ^ r * Real.exp (-ξ ^ 2)).aestronglyMeasurable
      (.of_forall fun ξ ↦ by
        simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])).ofReal).const_mul _
  have hF_norm : ∀ r : ℕ, ∫ ξ : ℝ, ‖F r ξ‖ =
      ‖(Complex.Gamma ((m : ℂ) + (r : ℂ) + 1))⁻¹‖ * √Real.pi * |x| ^ r := fun r ↦ by
    have hGpos' : 0 < Real.Gamma ((r : ℝ) * 2⁻¹ + 1) := by
      rw [← div_eq_mul_inv]; exact Real.Gamma_pos_of_pos (by positivity)
    have hpt : ∀ ξ : ℝ, ‖F r ξ‖ = (Real.Gamma ((r : ℝ) / 2 + 1) / (r ! : ℝ) *
        ‖(Complex.Gamma ((m : ℂ) + (r : ℂ) + 1))⁻¹‖ * (2 * |x|) ^ r) *
        (|ξ| ^ r * Real.exp (-ξ ^ 2)) := fun ξ ↦ by
      simp only [F, coeff, div_eq_mul_inv, mul_inv, mul_pow, norm_mul, norm_inv, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Complex.norm_natCast,
        Complex.norm_ofNat, Complex.norm_I, Real.norm_eq_abs, abs_of_pos hGpos',
        abs_of_pos (Real.exp_pos _)]; ring
    simp_rw [hpt, MeasureTheory.integral_const_mul, integral_abs_pow_mul_exp_neg_sq r]
    have hdup := Real.Gamma_mul_Gamma_add_half ((r : ℝ) / 2 + 1 / 2)
    rw [show (r : ℝ) / 2 + 1 / 2 + 1 / 2 = (r : ℝ) / 2 + 1 by ring,
      show 2 * ((r : ℝ) / 2 + 1 / 2) = (r : ℝ) + 1 by ring,
      show 1 - ((r : ℝ) + 1) = -(r : ℝ) by ring, Real.Gamma_nat_eq_factorial,
      Real.rpow_neg zero_le_two, Real.rpow_natCast] at hdup
    have hpi : (2 : ℝ) ^ r * (Real.Gamma ((r : ℝ) / 2 + 1 / 2) *
        Real.Gamma ((r : ℝ) / 2 + 1) / (r ! : ℝ)) = √Real.pi := by
      rw [hdup]
      field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero, pow_ne_zero r two_ne_zero]
    rw [mul_pow, ← hpi]
    ring
  have hF_sum : Summable fun r : ℕ ↦ ∫ ξ : ℝ, ‖F r ξ‖ := by
    simp_rw [hF_norm]; obtain ⟨K, hK⟩ := exists_nat_gt (-m)
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial |x|).mul_left
        (‖(Complex.Gamma ((m : ℂ) + (K : ℂ) + 1))⁻¹‖ * √Real.pi * |x| ^ K))
    have hinv := Complex.norm_inv_Gamma_add_natCast_le
      (show 1 ≤ ((m : ℂ) + (K : ℂ) + 1).re by simp; linarith) n
    rw [show (m : ℂ) + (K : ℂ) + 1 + (n : ℂ) = (m : ℂ) + ((K + n : ℕ) : ℂ) + 1 by
      push_cast; ring] at hinv
    rw [Nat.add_comm n K, pow_add]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (by positivity))
      (by positivity)).trans_eq (by ring)
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpt : ∫ ξ : ℝ, (Real.exp (-ξ ^ 2) : ℂ) *
      nearlyHalfGauss m (2 * Complex.I * (x : ℂ) * (ξ : ℂ)) = ∫ ξ : ℝ, ∑' r : ℕ, F r ξ :=
    integral_congr_ae (.of_forall fun ξ ↦
      ((hasSum_nearlyHalfGauss m _).mul_left (Real.exp (-ξ ^ 2) : ℂ)).tsum_eq.symm)
  let I : ℕ → ℂ := fun r ↦ ∫ ξ : ℝ, F r ξ
  have hsum_int : Summable I :=
    Summable.of_norm_bounded hF_sum fun r ↦ norm_integral_le_integral_norm _
  have heven_sum : Summable fun k : ℕ ↦ I (2 * k) :=
    hsum_int.comp_injective fun _ _ h ↦ by omega
  have hodd_sum : Summable fun k : ℕ ↦ I (2 * k + 1) :=
    hsum_int.comp_injective fun _ _ h ↦ by omega
  have hodd : ∀ k : ℕ, I (2 * k + 1) = 0 := fun k ↦ by
    have heq := integral_neg_eq_self (F (2 * k + 1)) volume
    rw [show (fun ξ : ℝ ↦ F (2 * k + 1) (-ξ)) = fun ξ ↦ -F (2 * k + 1) ξ from funext fun ξ ↦ by
        dsimp only [F]
        rw [neg_sq, Complex.ofReal_neg, show 2 * Complex.I * (x : ℂ) * -(ξ : ℂ) =
          -(2 * Complex.I * (x : ℂ) * (ξ : ℂ)) by ring, pow_succ _ (2 * k), neg_pow,
          show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul]; ring,
      integral_neg, neg_eq_iff_add_eq_zero, ← two_smul ℂ] at heq
    exact (smul_eq_zero.mp heq).resolve_left two_ne_zero
  have heven : ∀ k : ℕ, (Real.sqrt Real.pi : ℂ)⁻¹ * I (2 * k) =
      (((-1 : ℝ) ^ k / Real.Gamma (m + 2 * (k : ℝ) + 1) * x ^ (2 * k) : ℝ) : ℂ) := fun k ↦ by
    have hF_2k : F (2 * k) = fun ξ : ℝ ↦
        (coeff (2 * k) * (2 * Complex.I * (x : ℂ)) ^ (2 * k)) *
          ((|ξ| ^ (2 * k) * Real.exp (-ξ ^ 2) : ℝ) : ℂ) := funext fun ξ ↦ by
      dsimp only [F]; rw [mul_pow, show (ξ : ℂ) ^ (2 * k) = ((|ξ| ^ (2 * k) : ℝ) : ℂ) by
          rw [← Complex.ofReal_pow, pow_mul, pow_mul, sq_abs],
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]; ring
    have hint_c : ∫ ξ : ℝ, ((|ξ| ^ (2 * k) * Real.exp (-ξ ^ 2) : ℝ) : ℂ) =
        (((2 * k)! : ℝ) * √Real.pi / (4 ^ k * (k ! : ℝ)) : ℂ) := by
      have h := Complex.ofRealCLM.integral_comp_comm (integrable_abs_pow_mul_exp_neg_sq (2 * k))
      change ∫ ξ : ℝ, ((|ξ| ^ (2 * k) * Real.exp (-ξ ^ 2) : ℝ) : ℂ) =
        ((∫ ξ : ℝ, |ξ| ^ (2 * k) * Real.exp (-ξ ^ 2) : ℝ) : ℂ) at h
      rw [h, integral_abs_pow_mul_exp_neg_sq (2 * k),
        show ((2 * k : ℕ) : ℝ) / 2 + 1 / 2 = (k : ℝ) + 1 / 2 by push_cast; ring,
        Real.Gamma_nat_add_half_eq_factorial k]; push_cast; rfl
    have hm_ne : Real.Gamma (m + 2 * (k : ℝ) + 1) ≠ 0 :=
      Real.Gamma_ne_zero fun j hj ↦ hm (2 * k + j) (by push_cast; linear_combination hj)
    dsimp only [I]; rw [hF_2k]; dsimp only [coeff]
    rw [MeasureTheory.integral_const_mul, hint_c,
      show Real.Gamma (((2 * k : ℕ) : ℝ) / 2 + 1) = (k ! : ℝ) by
        rw [show ((2 * k : ℕ) : ℝ) / 2 + 1 = (k : ℝ) + 1 by push_cast; ring,
          Real.Gamma_nat_eq_factorial],
      show Complex.Gamma ((m : ℂ) + ((2 * k : ℕ) : ℂ) + 1) =
        (Real.Gamma (m + 2 * (k : ℝ) + 1) : ℂ) by
        rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring,
      show (2 * Complex.I * (x : ℂ)) ^ (2 * k) =
        (-1 : ℂ) ^ k * (4 : ℂ) ^ k * (x : ℂ) ^ (2 * k) by
        rw [mul_pow, mul_pow, pow_mul (2 : ℂ), pow_mul Complex.I, Complex.I_sq,
          show (2 : ℂ) ^ 2 = 4 by norm_num]; ring,
      show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero, Nat.cast_ne_zero.mpr k.factorial_ne_zero,
      (pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0)), Complex.ofReal_ne_zero.mpr hm_ne]
  rw [hpt, ← htsum, show ∑' r : ℕ, ∫ ξ : ℝ, F r ξ = ∑' r : ℕ, I r from rfl,
    ← tsum_even_add_odd heven_sum hodd_sum]
  simp_rw [hodd, tsum_zero, add_zero]; rw [← heven_sum.tsum_mul_left]
  simp_rw [heven, ← Complex.ofReal_tsum, (hasSum_nearlyCos_div_gamma hm x).tsum_eq]
  push_cast; rfl

/-- For real arguments `x : ℝ`, `nearlyHalfGauss m (x : ℂ)` takes real values. -/
theorem nearlyHalfGauss_ofReal (m x : ℝ) :
    nearlyHalfGauss m (x : ℂ) =
      ((∑' r : ℕ, (-1 : ℝ) ^ r * Real.Gamma ((r : ℝ) / 2 + 1) /
        ((r ! : ℝ) * Real.Gamma (m + (r : ℝ) + 1)) * x ^ r : ℝ) : ℂ) := by
  rw [nearlyHalfGauss_def, Complex.ofReal_tsum]
  refine tsum_congr fun r ↦ ?_
  rw [show Complex.Gamma ((m : ℂ) + (r : ℂ) + 1) = (Real.Gamma (m + (r : ℝ) + 1) : ℂ) by
    rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring]
  push_cast; rfl

/-- Specialization of `nearlyHalfGauss` at `m = 0` (`main.tex:391, Fig_5`). -/
theorem nearlyHalfGauss_zero_param (z : ℂ) :
    nearlyHalfGauss 0 z =
      ∑' r : ℕ, (-1 : ℂ) ^ r * (Real.Gamma ((r : ℝ) / 2 + 1) : ℂ) / (r ! : ℂ) ^ 2 * z ^ r := by
  rw [nearlyHalfGauss_def]
  exact tsum_congr fun r ↦ by
    rw [Complex.ofReal_zero, zero_add, Complex.Gamma_nat_eq_factorial, sq]

/-- Negative-well witness for Figure 5 (`m = 0` curve dips below `0`):
`(nearlyHalfGauss 0 3).re < 0`. -/
theorem nearlyHalfGauss_zero_three_re_neg : (nearlyHalfGauss 0 3).re < 0 := by
  let t : ℕ → ℝ := fun r ↦
    (-1 : ℝ) ^ r * Real.Gamma ((r : ℝ) / 2 + 1) / (r ! : ℝ) ^ 2 * (3 : ℝ) ^ r
  have ht_sum : HasSum t (nearlyHalfGauss 0 3).re := by
    refine (Complex.hasSum_re (hasSum_nearlyHalfGauss 0 (3 : ℂ))).congr_fun fun r ↦ ?_
    rw [Complex.ofReal_zero, zero_add, Complex.Gamma_nat_eq_factorial, ← sq,
      show (-1 : ℂ) ^ r * (Real.Gamma ((r : ℝ) / 2 + 1) : ℂ) / (r ! : ℂ) ^ 2 * (3 : ℂ) ^ r =
        ((t r : ℝ) : ℂ) from by dsimp only [t]; push_cast; rfl, Complex.ofReal_re]
  have hpair : ∀ k : ℕ, t (2 * k + 5) + t (2 * k + 5 + 1) ≤ 0 := fun k ↦ by
    set r := 2 * k + 5
    have hgam_le : Real.Gamma (((r : ℝ) + 1) / 2 + 1) ≤
        ((r : ℝ) / 2 + 1) * Real.Gamma ((r : ℝ) / 2 + 1) := by
      have hm := Real.Gamma_strictMonoOn_Ici.monotoneOn
        (by linarith [show (2 : ℝ) ≤ r by exact_mod_cast (by omega : 2 ≤ 2 * k + 5)] :
          (2 : ℝ) ≤ ((r : ℝ) + 1) / 2 + 1)
        (by linarith [show (2 : ℝ) ≤ r by exact_mod_cast (by omega : 2 ≤ 2 * k + 5)] :
          (2 : ℝ) ≤ (r : ℝ) / 2 + 2) (by linarith)
      rwa [show (r : ℝ) / 2 + 2 = ((r : ℝ) / 2 + 1) + 1 by ring,
        Real.Gamma_add_one (s := (r : ℝ) / 2 + 1) (by positivity)] at hm
    have hle : Real.Gamma (((r : ℝ) + 1) / 2 + 1) / ((r + 1)! : ℝ) ^ 2 * (3 : ℝ) ^ (r + 1) ≤
        Real.Gamma ((r : ℝ) / 2 + 1) / (r ! : ℝ) ^ 2 * (3 : ℝ) ^ r := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ (3 : ℝ)]; push_cast
      calc _ ≤ ((r : ℝ) / 2 + 1) * Real.Gamma ((r : ℝ) / 2 + 1) /
              (((r : ℝ) + 1) ^ 2 * (r ! : ℝ) ^ 2) * ((3 : ℝ) ^ r * 3) := by gcongr
        _ = (Real.Gamma ((r : ℝ) / 2 + 1) / (r ! : ℝ) ^ 2 * (3 : ℝ) ^ r) *
              (3 * ((r : ℝ) / 2 + 1) / ((r : ℝ) + 1) ^ 2) := by
            field_simp [(by positivity : (r ! : ℝ) ^ 2 ≠ 0),
              (by positivity : ((r : ℝ) + 1) ^ 2 ≠ 0)]
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).mpr (by
              nlinarith [show (2 : ℝ) ≤ r by exact_mod_cast (by omega : 2 ≤ 2 * k + 5)]))
    dsimp only [t]
    rw [neg_one_pow_odd' (by omega), neg_one_pow_even' (by omega), neg_one_mul, one_mul, neg_div,
      neg_mul]; push_cast; linarith
  have hle := tsum_le_sum_range_of_pair_nonpos' ht_sum.summable 5 hpair
  rw [ht_sum.tsum_eq] at hle
  have hsum5 : ∑ r ∈ range 5, t r = 113 / 32 - 33 / 16 * √Real.pi := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, t]; norm_num [Nat.factorial]
    rw [show (3 / 2 : ℝ) = (1 : ℕ) + 1 / 2 by norm_num,
      show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.Gamma_nat_add_half_eq_factorial 1,
      Real.Gamma_nat_add_half_eq_factorial 2]; norm_num [Nat.factorial]; ring
  linarith [Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three] : (173 / 100 : ℝ) ^ 2 < Real.pi)]

end Papers.arxiv_2410_22850

end
