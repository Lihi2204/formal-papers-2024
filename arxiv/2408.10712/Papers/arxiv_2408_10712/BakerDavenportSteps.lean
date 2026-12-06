module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Prosper Kaggwa, "Perrin
   numbers that are palindromic concatenations of two repdigits", arXiv:2408.10712,
   https://arxiv.org/abs/2408.10712, DOI: https://doi.org/10.5281/zenodo.13886753. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_10712.Defs
public import Papers.arxiv_2408_10712.LogBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_10712.Preliminaries

/-!
# Baker–Davenport Reduction Steps for `arXiv:2408.10712`

Formalizes the three logarithmic linear forms and the Baker–Davenport / Dujella–Pethő reduction
steps bounding the block lengths $\ell$ and $m$ for Perrin numbers that are palindromic
concatenations of two repdigits, together with the contradiction for $n > 700$ once
$2\ell + m \le 72$. All proofs rely only on standard Lean axioms.
-/

namespace Papers.arxiv_2408_10712

public section

/-! ### 1. Elementary Log-Linearization Helpers -/

/-- For all real $x$ with $|x| \le 1/2$, $|\log(1 + x)| \le \frac{3}{2} |x|$. -/
theorem abs_log_add_one_le_three_halves {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ (3 / 2 : ℝ) * |x| := by
  rw [abs_le] at hx
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    have hlog0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hlog0]
    have hle : Real.log (1 + x) ≤ (1 + x) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  · set u : ℝ := -x
    have hu0 : 0 < u := by linarith
    have hu_half : u ≤ 1 / 2 := by linarith
    have h1mu_pos : 0 < 1 - u := by linarith
    have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1mu_pos.le (by linarith)
    have hxeq : 1 + x = 1 - u := by simp only [u]; ring
    rw [hxeq, abs_of_nonpos hlog_neg, abs_of_neg hx0]
    change -Real.log (1 - u) ≤ (3 / 2 : ℝ) * u
    let f : ℝ → ℝ := fun t => (3 / 2 : ℝ) * t + Real.log (1 - t)
    have hf_deriv : ∀ t : ℝ, t < 1 → HasDerivAt f ((3 / 2 : ℝ) - 1 / (1 - t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun y : ℝ => (3 / 2 : ℝ) * y) (3 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 / (1 - t))) t := by
        have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) t := (hasDerivAt_id t).const_sub 1
        have h := hsub.log (by linarith : (1 - t) ≠ 0)
        simpa [div_eq_mul_inv] using h
      simpa [f, sub_eq_add_neg] using h1.fun_add h2
    have hf_nonneg : 0 ≤ f u := by
      rcases le_or_gt u (1 / 3 : ℝ) with hu13 | hu13
      · have hcont : ContinuousOn f (Set.Icc 0 (1 / 3)) := fun t ht =>
          (hf_deriv t (by linarith [ht.2])).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 (1 / 3))) := fun t ht => by
          rw [interior_Icc] at ht
          exact (hf_deriv t (by linarith [ht.2])).differentiableAt.differentiableWithinAt
        have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) hcont hdiff ?_
          intro t ht
          rw [interior_Icc] at ht
          rw [(hf_deriv t (by linarith [ht.2])).deriv]
          have h1mt : 0 < 1 - t := by linarith [ht.2]
          rw [sub_nonneg, div_le_iff₀ h1mt]
          linarith [ht.2]
        have hf0 : f 0 = 0 := by simp [f]
        rw [← hf0]
        exact hmono ⟨le_rfl, by norm_num⟩ ⟨hu0.le, hu13⟩ hu0.le
      · have hcont : ContinuousOn f (Set.Icc (1 / 3) (1 / 2)) := fun t ht =>
          (hf_deriv t (by linarith [ht.2])).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (1 / 3) (1 / 2))) := fun t ht => by
          rw [interior_Icc] at ht
          exact (hf_deriv t (by linarith [ht.2])).differentiableAt.differentiableWithinAt
        have hanti : AntitoneOn f (Set.Icc (1 / 3) (1 / 2)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 3) (1 / 2)) hcont hdiff ?_
          intro t ht
          rw [interior_Icc] at ht
          rw [(hf_deriv t (by linarith [ht.2])).deriv]
          have h1mt : 0 < 1 - t := by linarith [ht.2]
          rw [sub_nonpos, le_div_iff₀ h1mt]
          linarith [ht.1]
        have hf_half : 0 ≤ f (1 / 2) := by
          have h2 : Real.log 2 ≤ (log2Hi28 : ℝ) / (10 ^ 28 : ℝ) := log2_bounds28.2
          have h2lt : Real.log 2 < 3 / 4 := by
            have : (log2Hi28 : ℝ) / (10 ^ 28 : ℝ) < 3 / 4 := by rw [log2Hi28_def]; norm_num
            linarith
          have hfeq : f (1 / 2) = 3 / 4 - Real.log 2 := by
            simp only [f]
            rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
            ring
          linarith
        exact le_trans hf_half (hanti ⟨hu13.le, hu_half⟩ ⟨by norm_num, le_rfl⟩ hu_half)
    simp only [f] at hf_nonneg
    linarith

/-- For all real $x$ with $|x| \le 1/2$, $|\log(1 + x)| \le 2 |x|$. -/
theorem abs_log_add_one_le_two {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have h := abs_log_add_one_le_three_halves hx
  nlinarith [abs_nonneg x]

/-! ### 2. Logarithmic Linear Forms -/

private theorem log_plasticAlpha_pos : 0 < Real.log plasticAlpha :=
  Real.log_pos one_lt_plasticAlpha

private theorem perrinError_bound_of_gt_700 {n : ℕ} (hn : 700 < n) :
    9 * |perrinError n| < 1 := by
  have herr := abs_perrinError_lt n
  have ha12 : (27 : ℝ) < plasticAlpha ^ (12 : ℕ) := by
    have h1 : (1.32 : ℝ) ^ (12 : ℕ) < plasticAlpha ^ (12 : ℕ) :=
      pow_lt_pow_left₀ plasticAlpha_gt_132 (by norm_num) (by decide)
    have h2 : (27 : ℝ) < (1.32 : ℝ) ^ (12 : ℕ) := by norm_num
    linarith
  have hpow : plasticAlpha ^ (12 : ℕ) ≤ plasticAlpha ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_lt_plasticAlpha.le (by
      have hnR : (700 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith)
  have hden : (27 : ℝ) < plasticAlpha ^ ((n : ℝ) / 2) := lt_of_lt_of_le ha12 hpow
  have hpos : 0 < plasticAlpha ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos plasticAlpha_pos _
  have h9 : 9 * |perrinError n| < 27 / plasticAlpha ^ ((n : ℝ) / 2) := by
    have hmul := mul_lt_mul_of_pos_left herr (by norm_num : (0 : ℝ) < 9)
    linarith [show (9 : ℝ) * (3 / plasticAlpha ^ ((n : ℝ) / 2)) =
      27 / plasticAlpha ^ ((n : ℝ) / 2) by ring]
  have hlt1 : 27 / plasticAlpha ^ ((n : ℝ) / 2) < 1 := (div_lt_one hpos).2 hden
  exact lt_trans h9 hlt1

/-- First logarithmic linear form in $\tau = \log 10 / \log \alpha$, valid for all $\ell \ge 2$,
$m \ge 0$, and $n > 700$. -/
theorem step1_linear_form {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 2 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) (hn : 700 < n) :
    |((2 * l + m : ℕ) : ℝ) * tau - (n : ℝ) +
        Real.log ((d₁ : ℝ) / 9) / Real.log plasticAlpha| <
      (42 / Real.log plasticAlpha) * (10 : ℝ) ^ (-(l : ℝ)) := by
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd₁_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have hdiff_abs : |(d₁ : ℝ) - (d₂ : ℝ)| ≤ 9 := by
    rw [abs_le]
    have h1 : (1 : ℝ) ≤ (d₁ : ℝ) := hd₁_ge1
    have h2 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
    have h3 : (0 : ℝ) ≤ (d₂ : ℝ) := Nat.cast_nonneg d₂
    have h4 : (d₂ : ℝ) ≤ 9 := by exact_mod_cast hd₂9
    constructor <;> linarith
  have hpal := palindromicRepdigitConcat_real d₁ d₂ l m
  have hPn : (perrin n : ℝ) = plasticAlpha ^ n + perrinError n := by
    rw [perrinError_def]; ring
  have hEqR : (perrin n : ℝ) = (palindromicRepdigitConcat d₁ d₂ l m : ℝ) := by exact_mod_cast heq
  have h9eq : 9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) =
      -((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
        ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ) - 9 * perrinError n := by
    linarith [hpal, hPn, hEqR]
  have h10l_ge : (100 : ℝ) ≤ (10 : ℝ) ^ l := by
    have : (10 : ℝ) ^ (2 : ℕ) ≤ (10 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hl
    norm_num at this
    exact this
  have h10lm_ge : (10 : ℝ) ^ l ≤ (10 : ℝ) ^ (l + m) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right l m)
  have herr := perrinError_bound_of_gt_700 hn
  have hnum_lt : |9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)| <
      20 * (10 : ℝ) ^ (l + m) := by
    rw [h9eq]
    have h1 : |-((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m)| ≤ 9 * (10 : ℝ) ^ (l + m) := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ (l + m))]
      exact mul_le_mul_of_nonneg_right hdiff_abs (by positivity)
    have h2 : |((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l| ≤ 9 * (10 : ℝ) ^ (l + m) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ l)]
      calc |(d₁ : ℝ) - (d₂ : ℝ)| * (10 : ℝ) ^ l ≤ 9 * (10 : ℝ) ^ l :=
            mul_le_mul_of_nonneg_right hdiff_abs (by positivity)
        _ ≤ 9 * (10 : ℝ) ^ (l + m) := by linarith
    have h3 : |(d₁ : ℝ)| ≤ 9 := by
      rw [abs_of_pos hd₁_pos]; exact_mod_cast hd₁9
    have h4 : |9 * perrinError n| < 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; exact herr
    have htri : |-((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
          ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ) - 9 * perrinError n| ≤
        |-((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m)| +
          |((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l| + |(d₁ : ℝ)| + |9 * perrinError n| := by
      have t1 := abs_sub (-((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
        ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ)) (9 * perrinError n)
      have t2 := abs_sub (-((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
        ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l) (d₁ : ℝ)
      have t3 := abs_add_le (-((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m))
        (((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l)
      linarith
    linarith
  set x : ℝ := 9 * plasticAlpha ^ n / ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)) - 1
  have hden_pos : (0 : ℝ) < (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) := by positivity
  have hpow_split : (10 : ℝ) ^ (2 * l + m) = (10 : ℝ) ^ (l + m) * (10 : ℝ) ^ l := by
    rw [← pow_add]; congr 1; omega
  have hx_eq : x = (9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)) /
      ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)) := by
    simp only [x]; field_simp [hden_pos.ne']
  have hx_lt : |x| < 20 * (10 : ℝ) ^ (-(l : ℝ)) := by
    rw [hx_eq, abs_div, abs_of_pos hden_pos]
    have hden_ge : (10 : ℝ) ^ (l + m) * (10 : ℝ) ^ l ≤ (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) := by
      rw [hpow_split]; nlinarith [show (0 : ℝ) < (10 : ℝ) ^ (l + m) * (10 : ℝ) ^ l by positivity]
    have h1 : |9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)| /
        ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)) <
        (20 * (10 : ℝ) ^ (l + m)) / ((10 : ℝ) ^ (l + m) * (10 : ℝ) ^ l) := by
      calc |9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)| /
            ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m))
          ≤ |9 * plasticAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)| /
            ((10 : ℝ) ^ (l + m) * (10 : ℝ) ^ l) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
        _ < (20 * (10 : ℝ) ^ (l + m)) / ((10 : ℝ) ^ (l + m) * (10 : ℝ) ^ l) :=
            div_lt_div_of_pos_right hnum_lt (by positivity)
    have h2 : (20 * (10 : ℝ) ^ (l + m)) / ((10 : ℝ) ^ (l + m) * (10 : ℝ) ^ l) =
        20 * (10 : ℝ) ^ (-(l : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast]
      have hne1 : (10 : ℝ) ^ (l + m) ≠ 0 := by positivity
      have hne2 : (10 : ℝ) ^ l ≠ 0 := by positivity
      field_simp [hne1, hne2]
    linarith
  have hx_half : |x| ≤ 1 / 2 := by
    have hpow : (10 : ℝ) ^ (-(l : ℝ)) ≤ 1 / 100 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h10l_ge
    linarith
  have hlog_bound : |Real.log (1 + x)| < 42 * (10 : ℝ) ^ (-(l : ℝ)) := by
    have h1 := abs_log_add_one_le_three_halves hx_half
    have hpos_rpow : (0 : ℝ) < (10 : ℝ) ^ (-(l : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have h1px : 1 + x = 9 * plasticAlpha ^ n / ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m)) := by
    simp only [x]; ring
  have hlog_eval : Real.log (1 + x) =
      -(((((2 * l + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log plasticAlpha) +
        Real.log ((d₁ : ℝ) / 9))) := by
    have hnum_ne : 9 * plasticAlpha ^ n ≠ 0 :=
      (mul_pos (by norm_num) (pow_pos plasticAlpha_pos n)).ne'
    rw [h1px, Real.log_div hnum_ne hden_pos.ne',
      Real.log_mul (by norm_num) (pow_pos plasticAlpha_pos n).ne',
      Real.log_mul hd₁_pos.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_div hd₁_pos.ne' (by norm_num)]
    ring
  rw [hlog_eval, abs_neg] at hlog_bound
  have hlogα_pos := log_plasticAlpha_pos
  have hdiv := div_lt_div_of_pos_right hlog_bound hlogα_pos
  have hdiv_eq : ((2 * l + m : ℕ) : ℝ) * tau - (n : ℝ) +
      Real.log ((d₁ : ℝ) / 9) / Real.log plasticAlpha =
      ((((2 * l + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log plasticAlpha) +
        Real.log ((d₁ : ℝ) / 9)) / Real.log plasticAlpha := by
    rw [tau_def]
    field_simp [hlogα_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hlogα_pos]
  have hrhs : 42 * (10 : ℝ) ^ (-(l : ℝ)) / Real.log plasticAlpha =
      (42 / Real.log plasticAlpha) * (10 : ℝ) ^ (-(l : ℝ)) := by ring
  linarith

/-- Second logarithmic linear form in $\tau = \log 10 / \log \alpha$, valid for all solutions with
$m \ge 2$ and $n > 700$. -/
theorem step2_linear_form {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hm2 : 2 ≤ m) (hn : 700 < n) :
    |((l + m : ℕ) : ℝ) * tau - (n : ℝ) +
        Real.log (((d₁ : ℝ) * (10 : ℝ) ^ l - ((d₁ : ℝ) - (d₂ : ℝ))) / 9) /
          Real.log plasticAlpha| <
      (30 / Real.log plasticAlpha) * (10 : ℝ) ^ (-(m : ℝ)) := by
  rcases isPerrinSolution_iff.mp hsol with ⟨hd₁, hd₁9, hd₂9, hl, _, heq⟩
  set C : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ l - ((d₁ : ℝ) - (d₂ : ℝ))
  have h10l_ge : (10 : ℝ) ≤ (10 : ℝ) ^ l := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hl
  have hC_ge9 : (9 : ℝ) ≤ C := by
    have hd₁_ge : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
    have hd₂_ge : (0 : ℝ) ≤ (d₂ : ℝ) := Nat.cast_nonneg d₂
    have : C = (d₁ : ℝ) * ((10 : ℝ) ^ l - 1) + (d₂ : ℝ) := by simp only [C]; ring
    nlinarith
  have hC_pos : 0 < C := by linarith
  have hdiff_abs : |(d₁ : ℝ) - (d₂ : ℝ)| ≤ 9 := by
    rw [abs_le]
    have h1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
    have h2 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
    have h3 : (0 : ℝ) ≤ (d₂ : ℝ) := Nat.cast_nonneg d₂
    have h4 : (d₂ : ℝ) ≤ 9 := by exact_mod_cast hd₂9
    constructor <;> linarith
  have hpal := palindromicRepdigitConcat_real d₁ d₂ l m
  have hPn : (perrin n : ℝ) = plasticAlpha ^ n + perrinError n := by
    rw [perrinError_def]; ring
  have hEqR : (perrin n : ℝ) = (palindromicRepdigitConcat d₁ d₂ l m : ℝ) := by exact_mod_cast heq
  have hpow1 : (10 : ℝ) ^ (2 * l + m) = (10 : ℝ) ^ l * (10 : ℝ) ^ (l + m) := by
    rw [← pow_add]; congr 1; omega
  have h9eq : 9 * plasticAlpha ^ n - C * (10 : ℝ) ^ (l + m) =
      ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ) - 9 * perrinError n := by
    have hCeq : C * (10 : ℝ) ^ (l + m) =
        (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) := by
      simp only [C]; rw [hpow1]; ring
    linarith [hpal, hPn, hEqR, hCeq]
  have herr := perrinError_bound_of_gt_700 hn
  have hnum_lt : |9 * plasticAlpha ^ n - C * (10 : ℝ) ^ (l + m)| < 18 * (10 : ℝ) ^ l := by
    rw [h9eq]
    have h1 : |((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l| ≤ 9 * (10 : ℝ) ^ l := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ l)]
      exact mul_le_mul_of_nonneg_right hdiff_abs (by positivity)
    have h2 : |(d₁ : ℝ)| ≤ 9 := by
      rw [abs_of_pos (by exact_mod_cast (by omega : 0 < d₁) : (0 : ℝ) < (d₁ : ℝ))]
      exact_mod_cast hd₁9
    have h3 : |9 * perrinError n| < 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; exact herr
    have htri : |((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ) - 9 * perrinError n| ≤
        |((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l| + |(d₁ : ℝ)| + |9 * perrinError n| := by
      have t1 := abs_sub (((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ)) (9 * perrinError n)
      have t2 := abs_sub (((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l) (d₁ : ℝ)
      linarith
    linarith
  set x : ℝ := 9 * plasticAlpha ^ n / (C * (10 : ℝ) ^ (l + m)) - 1
  have hden_pos : 0 < C * (10 : ℝ) ^ (l + m) := by positivity
  have hx_eq : x = (9 * plasticAlpha ^ n - C * (10 : ℝ) ^ (l + m)) / (C * (10 : ℝ) ^ (l + m)) := by
    simp only [x]; field_simp [hden_pos.ne']
  have hpow2 : (10 : ℝ) ^ (l + m) = (10 : ℝ) ^ l * (10 : ℝ) ^ m := pow_add 10 l m
  have hx_lt : |x| < 2 * (10 : ℝ) ^ (-(m : ℝ)) := by
    rw [hx_eq, abs_div, abs_of_pos hden_pos]
    have hden_ge : 9 * ((10 : ℝ) ^ l * (10 : ℝ) ^ m) ≤ C * (10 : ℝ) ^ (l + m) := by
      rw [hpow2]; nlinarith [show (0 : ℝ) < (10 : ℝ) ^ l * (10 : ℝ) ^ m by positivity]
    have h1 : |9 * plasticAlpha ^ n - C * (10 : ℝ) ^ (l + m)| / (C * (10 : ℝ) ^ (l + m)) <
        (18 * (10 : ℝ) ^ l) / (9 * ((10 : ℝ) ^ l * (10 : ℝ) ^ m)) := by
      calc |9 * plasticAlpha ^ n - C * (10 : ℝ) ^ (l + m)| / (C * (10 : ℝ) ^ (l + m))
          ≤ |9 * plasticAlpha ^ n - C * (10 : ℝ) ^ (l + m)| /
            (9 * ((10 : ℝ) ^ l * (10 : ℝ) ^ m)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
        _ < (18 * (10 : ℝ) ^ l) / (9 * ((10 : ℝ) ^ l * (10 : ℝ) ^ m)) :=
            div_lt_div_of_pos_right hnum_lt (by positivity)
    have h2 : (18 * (10 : ℝ) ^ l) / (9 * ((10 : ℝ) ^ l * (10 : ℝ) ^ m)) =
        2 * (10 : ℝ) ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast]
      have hne1 : (10 : ℝ) ^ l ≠ 0 := by positivity
      have hne2 : (10 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hne1, hne2]
      ring
    linarith
  have hx_half : |x| ≤ 1 / 2 := by
    have h10m : (100 : ℝ) ≤ (10 : ℝ) ^ m := by
      have : (10 : ℝ) ^ (2 : ℕ) ≤ (10 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm2
      norm_num at this; exact this
    have hpow : (10 : ℝ) ^ (-(m : ℝ)) ≤ 1 / 100 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h10m
    linarith
  have hlog_bound : |Real.log (1 + x)| < 30 * (10 : ℝ) ^ (-(m : ℝ)) := by
    have h1 := abs_log_add_one_le_three_halves hx_half
    have hpos_rpow : (0 : ℝ) < (10 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have h1px : 1 + x = 9 * plasticAlpha ^ n / (C * (10 : ℝ) ^ (l + m)) := by
    simp only [x]; ring
  have hlog_eval : Real.log (1 + x) =
      -(((((l + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log plasticAlpha) +
        Real.log (C / 9))) := by
    have hnum_ne : 9 * plasticAlpha ^ n ≠ 0 :=
      (mul_pos (by norm_num) (pow_pos plasticAlpha_pos n)).ne'
    rw [h1px, Real.log_div hnum_ne hden_pos.ne',
      Real.log_mul (by norm_num) (pow_pos plasticAlpha_pos n).ne',
      Real.log_mul hC_pos.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_div hC_pos.ne' (by norm_num)]
    ring
  rw [hlog_eval, abs_neg] at hlog_bound
  have hlogα_pos := log_plasticAlpha_pos
  have hdiv := div_lt_div_of_pos_right hlog_bound hlogα_pos
  have hdiv_eq : ((l + m : ℕ) : ℝ) * tau - (n : ℝ) +
      Real.log (C / 9) / Real.log plasticAlpha =
      ((((l + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log plasticAlpha) +
        Real.log (C / 9)) / Real.log plasticAlpha := by
    rw [tau_def]
    field_simp [hlogα_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hlogα_pos]
  have hrhs : 30 * (10 : ℝ) ^ (-(m : ℝ)) / Real.log plasticAlpha =
      (30 / Real.log plasticAlpha) * (10 : ℝ) ^ (-(m : ℝ)) := by ring
  linarith

/-- Third logarithmic linear form in $\tau = \log 10 / \log \alpha$, valid for all solutions with
$n > 700$. -/
theorem step3_linear_form {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hn : 700 < n) :
    |(l : ℝ) * tau - (n : ℝ) +
        Real.log (((d₁ : ℝ) * (10 : ℝ) ^ (l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ m +
          ((d₁ : ℝ) - (d₂ : ℝ))) / 9) / Real.log plasticAlpha| <
      (20 / (9 * Real.log plasticAlpha)) * plasticAlpha ^ (-(n : ℝ)) := by
  rcases isPerrinSolution_iff.mp hsol with ⟨hd₁, hd₁9, hd₂9, hl, hm, heq⟩
  set D : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ (l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ m +
    ((d₁ : ℝ) - (d₂ : ℝ))
  have hpal := palindromicRepdigitConcat_real d₁ d₂ l m
  have hPn : (perrin n : ℝ) = plasticAlpha ^ n + perrinError n := by
    rw [perrinError_def]; ring
  have hEqR : (perrin n : ℝ) = (palindromicRepdigitConcat d₁ d₂ l m : ℝ) := by exact_mod_cast heq
  have hpow1 : (10 : ℝ) ^ (2 * l + m) = (10 : ℝ) ^ (l + m) * (10 : ℝ) ^ l := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (10 : ℝ) ^ (l + m) = (10 : ℝ) ^ m * (10 : ℝ) ^ l := by
    rw [← pow_add]; congr 1; omega
  have hDpow : D * (10 : ℝ) ^ l = 9 * (perrin n : ℝ) + (d₁ : ℝ) := by
    have h1 : D * (10 : ℝ) ^ l =
        (d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
          ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l := by
      simp only [D]; rw [hpow1, hpow2]; ring
    linarith [hpal, hEqR, h1]
  have hD_pos : 0 < D := by
    have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
    have hPn_nonneg : (0 : ℝ) ≤ (perrin n : ℝ) := Nat.cast_nonneg _
    have hprod_pos : 0 < D * (10 : ℝ) ^ l := by linarith
    exact pos_of_mul_pos_left hprod_pos (by positivity)
  have hdiff_eq : D * (10 : ℝ) ^ l - 9 * plasticAlpha ^ n = (d₁ : ℝ) + 9 * perrinError n := by
    linarith [hDpow, hPn]
  have herr := perrinError_bound_of_gt_700 hn
  have hnum_lt : |D * (10 : ℝ) ^ l - 9 * plasticAlpha ^ n| < 10 := by
    rw [hdiff_eq]
    have h1 : |(d₁ : ℝ)| ≤ 9 := by
      rw [abs_of_pos (by exact_mod_cast (by omega : 0 < d₁) : (0 : ℝ) < (d₁ : ℝ))]
      exact_mod_cast hd₁9
    have h2 : |9 * perrinError n| < 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; exact herr
    linarith [abs_add_le (d₁ : ℝ) (9 * perrinError n)]
  set x : ℝ := D * (10 : ℝ) ^ l / (9 * plasticAlpha ^ n) - 1
  have hden_pos : 0 < 9 * plasticAlpha ^ n := by positivity [plasticAlpha_pos]
  have hx_eq : x = (D * (10 : ℝ) ^ l - 9 * plasticAlpha ^ n) / (9 * plasticAlpha ^ n) := by
    simp only [x]; field_simp [(pow_pos plasticAlpha_pos n).ne']
  have hx_lt : |x| < (10 / 9 : ℝ) * plasticAlpha ^ (-(n : ℝ)) := by
    rw [hx_eq, abs_div, abs_of_pos hden_pos]
    have h1 : |D * (10 : ℝ) ^ l - 9 * plasticAlpha ^ n| / (9 * plasticAlpha ^ n) <
        10 / (9 * plasticAlpha ^ n) := div_lt_div_of_pos_right hnum_lt hden_pos
    have h2 : 10 / (9 * plasticAlpha ^ n) = (10 / 9 : ℝ) * plasticAlpha ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg plasticAlpha_pos.le, Real.rpow_natCast]
      have hne : plasticAlpha ^ n ≠ 0 := (pow_pos plasticAlpha_pos n).ne'
      field_simp [hne]
    linarith
  have hx_half : |x| ≤ 1 / 2 := by
    have ha12 : (27 : ℝ) < plasticAlpha ^ (12 : ℕ) := by
      have h1 : (1.32 : ℝ) ^ (12 : ℕ) < plasticAlpha ^ (12 : ℕ) :=
        pow_lt_pow_left₀ plasticAlpha_gt_132 (by norm_num) (by decide)
      have h2 : (27 : ℝ) < (1.32 : ℝ) ^ (12 : ℕ) := by norm_num
      linarith
    have han : (27 : ℝ) < plasticAlpha ^ n :=
      lt_of_lt_of_le ha12 (pow_le_pow_right₀ one_lt_plasticAlpha.le (by omega))
    have hinv : plasticAlpha ^ (-(n : ℝ)) < 1 / 27 := by
      rw [Real.rpow_neg plasticAlpha_pos.le, Real.rpow_natCast, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) han
    linarith
  have hlog_bound : |Real.log (1 + x)| < (20 / 9 : ℝ) * plasticAlpha ^ (-(n : ℝ)) := by
    have h1 := abs_log_add_one_le_two hx_half
    linarith
  have h1px : 1 + x = D * (10 : ℝ) ^ l / (9 * plasticAlpha ^ n) := by
    simp only [x]; ring
  have hlog_eval : Real.log (1 + x) =
      (l : ℝ) * Real.log 10 - (n : ℝ) * Real.log plasticAlpha + Real.log (D / 9) := by
    rw [h1px, Real.log_div (by positivity) hden_pos.ne',
      Real.log_mul hD_pos.ne' (by positivity),
      Real.log_mul (by norm_num) (pow_pos plasticAlpha_pos n).ne',
      Real.log_pow, Real.log_pow, Real.log_div hD_pos.ne' (by norm_num)]
    ring
  rw [hlog_eval] at hlog_bound
  have hlogα_pos := log_plasticAlpha_pos
  have hdiv := div_lt_div_of_pos_right hlog_bound hlogα_pos
  have hdiv_eq : (l : ℝ) * tau - (n : ℝ) + Real.log (D / 9) / Real.log plasticAlpha =
      ((l : ℝ) * Real.log 10 - (n : ℝ) * Real.log plasticAlpha + Real.log (D / 9)) /
        Real.log plasticAlpha := by
    rw [tau_def]
    field_simp [hlogα_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hlogα_pos]
  have hrhs : (20 / 9 : ℝ) * plasticAlpha ^ (-(n : ℝ)) / Real.log plasticAlpha =
      (20 / (9 * Real.log plasticAlpha)) * plasticAlpha ^ (-(n : ℝ)) := by ring
  linarith

/-! ### 3. Distance-to-Integer Bracket and Convergent Error Helpers -/

private theorem distInt_ge_of_bracket {x : ℝ} {uLo uHi thresh : ℕ}
    (hlo : (uLo : ℝ) / 10000 ≤ x) (hhi : x ≤ (uHi : ℝ) / 10000)
    (hsame : uLo / 10000 = uHi / 10000)
    (hremLo : thresh ≤ uLo % 10000) (hremHi : uHi % 10000 ≤ 10000 - thresh) :
    (thresh : ℝ) / 10000 ≤ Real.distInt x := by
  set k : ℕ := uLo / 10000
  have hLo_decomp : 10000 * k + thresh ≤ uLo := by
    have := Nat.div_add_mod uLo 10000
    omega
  have hHi_decomp : uHi + thresh ≤ 10000 * (k + 1) := by
    have := Nat.div_add_mod uHi 10000
    omega
  have hx_ge : (k : ℝ) + (thresh : ℝ) / 10000 ≤ x := by
    have hR : (10000 : ℝ) * (k : ℝ) + (thresh : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast hLo_decomp
    linarith
  have hx_le : x ≤ (k : ℝ) + 1 - (thresh : ℝ) / 10000 := by
    have hR : (uHi : ℝ) + (thresh : ℝ) ≤ (10000 : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hHi_decomp
    linarith
  obtain ⟨z, hz⟩ := Real.exists_int_distInt_eq x
  rw [hz]
  rcases le_or_gt z (k : ℤ) with hzk | hzk
  · have hzkR : (z : ℝ) ≤ (k : ℝ) := by exact_mod_cast hzk
    exact le_trans (by linarith) (le_abs_self (x - (z : ℝ)))
  · have hzk1 : (k : ℤ) + 1 ≤ z := by omega
    have hzk1R : (k : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hzk1
    exact le_trans (by linarith) (neg_le_abs (x - (z : ℝ)))

private theorem tau_convergent_err {p q num den : ℕ} (hden : 0 < den)
    (h1 : p * 10 ^ 68 * den ≤ tauLoNat * q * den + num * 10 ^ 68)
    (h2 : tauHiNat * q * den ≤ p * 10 ^ 68 * den + num * 10 ^ 68) :
    |tau * (q : ℝ) - (p : ℝ)| ≤ (num : ℝ) / (den : ℝ) := by
  have ht := tau_bounds
  have hS : (0 : ℝ) < (10 ^ 68 : ℝ) := by positivity
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hlo : (tauLoNat : ℝ) / (10 ^ 68 : ℝ) * (q : ℝ) ≤ tau * (q : ℝ) :=
    mul_le_mul_of_nonneg_right ht.1.le hqR
  have hhi : tau * (q : ℝ) ≤ (tauHiNat : ℝ) / (10 ^ 68 : ℝ) * (q : ℝ) :=
    mul_le_mul_of_nonneg_right ht.2.le hqR
  have h1R : (p : ℝ) * (10 ^ 68 : ℝ) * (den : ℝ) ≤
      (tauLoNat : ℝ) * (q : ℝ) * (den : ℝ) + (num : ℝ) * (10 ^ 68 : ℝ) := by
    have hcast : ((p * 10 ^ 68 * den : ℕ) : ℝ) ≤
        ((tauLoNat * q * den + num * 10 ^ 68 : ℕ) : ℝ) := by exact_mod_cast h1
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have h2R : (tauHiNat : ℝ) * (q : ℝ) * (den : ℝ) ≤
      (p : ℝ) * (10 ^ 68 : ℝ) * (den : ℝ) + (num : ℝ) * (10 ^ 68 : ℝ) := by
    have hcast : ((tauHiNat * q * den : ℕ) : ℝ) ≤
        ((p * 10 ^ 68 * den + num * 10 ^ 68 : ℕ) : ℝ) := by exact_mod_cast h2
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hSD : (0 : ℝ) < (10 ^ 68 : ℝ) * (den : ℝ) := mul_pos hS hdenR
  rw [abs_le]
  constructor
  · have hstep : -((num : ℝ) / (den : ℝ)) ≤ (tauLoNat : ℝ) / (10 ^ 68 : ℝ) * (q : ℝ) - (p : ℝ) := by
      have := div_le_div_of_nonneg_right h1R hSD.le
      have hL : (p : ℝ) * (10 ^ 68 : ℝ) * (den : ℝ) / ((10 ^ 68 : ℝ) * (den : ℝ)) = (p : ℝ) := by
        field_simp [hS.ne', hdenR.ne']
      have hR : ((tauLoNat : ℝ) * (q : ℝ) * (den : ℝ) + (num : ℝ) * (10 ^ 68 : ℝ)) /
          ((10 ^ 68 : ℝ) * (den : ℝ)) =
          (tauLoNat : ℝ) / (10 ^ 68 : ℝ) * (q : ℝ) + (num : ℝ) / (den : ℝ) := by
        field_simp [hS.ne', hdenR.ne']
      linarith
    linarith
  · have hstep : (tauHiNat : ℝ) / (10 ^ 68 : ℝ) * (q : ℝ) - (p : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
      have := div_le_div_of_nonneg_right h2R hSD.le
      have hL : (tauHiNat : ℝ) * (q : ℝ) * (den : ℝ) / ((10 ^ 68 : ℝ) * (den : ℝ)) =
          (tauHiNat : ℝ) / (10 ^ 68 : ℝ) * (q : ℝ) := by
        field_simp [hS.ne', hdenR.ne']
      have hR : ((p : ℝ) * (10 ^ 68 : ℝ) * (den : ℝ) + (num : ℝ) * (10 ^ 68 : ℝ)) /
          ((10 ^ 68 : ℝ) * (den : ℝ)) = (p : ℝ) + (num : ℝ) / (den : ℝ) := by
        field_simp [hS.ne', hdenR.ne']
      linarith
    linarith

private theorem nat_le_of_dujellaPetho_pow10 {κ A μ : ℝ} {M q k B : ℕ} {p : ℤ} {m n : ℕ}
    {ε : ℝ} (hq : 0 < q) (hε : 0 < ε) (_hA : 0 < A)
    (hmargin : ε ≤ Real.distInt (μ * (q : ℝ)) - (M : ℝ) * |κ * (q : ℝ) - (p : ℝ)|)
    (hm : m ≤ M)
    (hlt : |(m : ℝ) * κ - (n : ℝ) + μ| < A * (10 : ℝ) ^ (-(k : ℝ)))
    (hcut : A * (q : ℝ) / ε ≤ (10 : ℝ) ^ (B + 1)) :
    k ≤ B := by
  by_contra hgt
  have hkB : B + 1 ≤ k := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmR : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
  have hpow_le : (10 : ℝ) ^ (B + 1) ≤ (10 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hkB
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  have hAq_le : A * (q : ℝ) * (10 : ℝ) ^ (-(k : ℝ)) ≤ ε := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv_le_iff₀ hpow_pos]
    have h1 : A * (q : ℝ) ≤ (10 : ℝ) ^ (B + 1) * ε := (div_le_iff₀ hε).mp hcut
    nlinarith
  have hmul_lt : |(m : ℝ) * κ - (n : ℝ) + μ| * (q : ℝ) < ε := by
    have h1 : |(m : ℝ) * κ - (n : ℝ) + μ| * (q : ℝ) <
        A * (10 : ℝ) ^ (-(k : ℝ)) * (q : ℝ) := mul_lt_mul_of_pos_right hlt hqR
    linarith
  have hdist_le : Real.distInt (μ * (q : ℝ)) ≤
      |(m : ℝ) * κ - (n : ℝ) + μ| * (q : ℝ) + (m : ℝ) * |κ * (q : ℝ) - (p : ℝ)| := by
    let z : ℤ := (n : ℤ) * (q : ℤ) - (m : ℤ) * p
    have hident : μ * (q : ℝ) - (z : ℝ) =
        ((m : ℝ) * κ - (n : ℝ) + μ) * (q : ℝ) - (m : ℝ) * (κ * (q : ℝ) - (p : ℝ)) := by
      dsimp [z]; push_cast; ring
    calc Real.distInt (μ * (q : ℝ))
        ≤ |μ * (q : ℝ) - (z : ℝ)| := Real.distInt_le_abs_sub_int _ z
      _ = |((m : ℝ) * κ - (n : ℝ) + μ) * (q : ℝ) - (m : ℝ) * (κ * (q : ℝ) - (p : ℝ))| := by
        rw [hident]
      _ ≤ |((m : ℝ) * κ - (n : ℝ) + μ) * (q : ℝ)| + |(m : ℝ) * (κ * (q : ℝ) - (p : ℝ))| :=
        abs_sub _ _
      _ = |(m : ℝ) * κ - (n : ℝ) + μ| * (q : ℝ) + (m : ℝ) * |κ * (q : ℝ) - (p : ℝ)| := by
        rw [abs_mul, abs_of_pos hqR, abs_mul,
          show |(m : ℝ)| = (m : ℝ) from abs_of_nonneg (Nat.cast_nonneg m)]
  have hm_abs : (m : ℝ) * |κ * (q : ℝ) - (p : ℝ)| ≤ (M : ℝ) * |κ * (q : ℝ) - (p : ℝ)| :=
    mul_le_mul_of_nonneg_right hmR (abs_nonneg _)
  linarith

/-! ### 4. Scale-$10^{40}$ Logarithm Brackets and Step 1 Reduction -/

private def s40 : ℕ := 10 ^ 40
private def aLo40 : ℕ := 645385211375711716729239156839929281282
private def aHi40 : ℕ := 645385211375711716729239156839929281298
private def bLo40 : ℕ := 408219945202551295545770651553198701767
private def bHi40 : ℕ := 408219945202551295545770651553198701781
private def cLo40 : ℕ := 124225199985571533112931286312089067620
private def cHi40 : ℕ := 124225199985571533112931286312089067631
private def eLo40 : ℕ := 1335313926245226231463436209313499745887
private def eHi40 : ℕ := 1335313926245226231463436209313499745906

private theorem log_16_15_bounds40 :
    (aLo40 : ℝ) / (s40 : ℝ) ≤ Real.log (16 / 15) ∧
      Real.log (16 / 15) ≤ (aHi40 : ℝ) / (s40 : ℝ) := by
  have h := atanhNatBounds_sound (p := 1) (q := 31) (K := 15) (S := s40) (by decide) (by decide)
  rw [(by decide : (atanhNatBounds 1 31 15 s40).1 = aLo40),
    (by decide : (atanhNatBounds 1 31 15 s40).2 = aHi40)] at h
  have hrat : (((31 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (((31 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 16 / 15 := by
    norm_num
  rwa [hrat] at h

private theorem log_25_24_bounds40 :
    (bLo40 : ℝ) / (s40 : ℝ) ≤ Real.log (25 / 24) ∧
      Real.log (25 / 24) ≤ (bHi40 : ℝ) / (s40 : ℝ) := by
  have h := atanhNatBounds_sound (p := 1) (q := 49) (K := 13) (S := s40) (by decide) (by decide)
  rw [(by decide : (atanhNatBounds 1 49 13 s40).1 = bLo40),
    (by decide : (atanhNatBounds 1 49 13 s40).2 = bHi40)] at h
  have hrat : (((49 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (((49 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 25 / 24 := by
    norm_num
  rwa [hrat] at h

private theorem log_81_80_bounds40 :
    (cLo40 : ℝ) / (s40 : ℝ) ≤ Real.log (81 / 80) ∧
      Real.log (81 / 80) ≤ (cHi40 : ℝ) / (s40 : ℝ) := by
  have h := atanhNatBounds_sound (p := 1) (q := 161) (K := 10) (S := s40) (by decide) (by decide)
  rw [(by decide : (atanhNatBounds 1 161 10 s40).1 = cLo40),
    (by decide : (atanhNatBounds 1 161 10 s40).2 = cHi40)] at h
  have hrat : (((161 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (((161 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) =
      81 / 80 := by norm_num
  rwa [hrat] at h

private theorem log_8_7_bounds40 :
    (eLo40 : ℝ) / (s40 : ℝ) ≤ Real.log (8 / 7) ∧
      Real.log (8 / 7) ≤ (eHi40 : ℝ) / (s40 : ℝ) := by
  have h := atanhNatBounds_sound (p := 1) (q := 15) (K := 18) (S := s40) (by decide) (by decide)
  rw [(by decide : (atanhNatBounds 1 15 18 s40).1 = eLo40),
    (by decide : (atanhNatBounds 1 15 18 s40).2 = eHi40)] at h
  have hrat : (((15 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (((15 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 8 / 7 := by
    norm_num
  rwa [hrat] at h

private def log2Lo40 : ℕ := 7 * aLo40 + 5 * bLo40 + 3 * cLo40
private def log2Hi40 : ℕ := 7 * aHi40 + 5 * bHi40 + 3 * cHi40
private def log3Lo40 : ℕ := 11 * aLo40 + 8 * bLo40 + 5 * cLo40
private def log3Hi40 : ℕ := 11 * aHi40 + 8 * bHi40 + 5 * cHi40
private def log5Lo40 : ℕ := 16 * aLo40 + 12 * bLo40 + 7 * cLo40
private def log5Hi40 : ℕ := 16 * aHi40 + 12 * bHi40 + 7 * cHi40
private def log10Lo40 : ℕ := log2Lo40 + log5Lo40
private def log10Hi40 : ℕ := log2Hi40 + log5Hi40

private theorem log_machin_eq40 {x : ℝ} {e1 e2 e3 : ℕ}
    (hx : x = (16 / 15 : ℝ) ^ e1 * (25 / 24 : ℝ) ^ e2 * (81 / 80 : ℝ) ^ e3) :
    Real.log x =
      (e1 : ℝ) * Real.log (16 / 15) + (e2 : ℝ) * Real.log (25 / 24) +
        (e3 : ℝ) * Real.log (81 / 80) := by
  conv_lhs => rw [hx]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]

private theorem log2_bounds40 :
    (log2Lo40 : ℝ) / (s40 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Hi40 : ℝ) / (s40 : ℝ) := by
  have ha := log_16_15_bounds40
  have hb := log_25_24_bounds40
  have hc := log_81_80_bounds40
  rw [log_machin_eq40 (e1 := 7) (e2 := 5) (e3 := 3) (by norm_num)]
  simp only [log2Lo40, log2Hi40]; push_cast; simp only [add_div, mul_div_assoc]
  constructor <;> linarith

private theorem log3_bounds40 :
    (log3Lo40 : ℝ) / (s40 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (log3Hi40 : ℝ) / (s40 : ℝ) := by
  have ha := log_16_15_bounds40
  have hb := log_25_24_bounds40
  have hc := log_81_80_bounds40
  rw [log_machin_eq40 (e1 := 11) (e2 := 8) (e3 := 5) (by norm_num)]
  simp only [log3Lo40, log3Hi40]; push_cast; simp only [add_div, mul_div_assoc]
  constructor <;> linarith

private theorem log5_bounds40 :
    (log5Lo40 : ℝ) / (s40 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (log5Hi40 : ℝ) / (s40 : ℝ) := by
  have ha := log_16_15_bounds40
  have hb := log_25_24_bounds40
  have hc := log_81_80_bounds40
  rw [log_machin_eq40 (e1 := 16) (e2 := 12) (e3 := 7) (by norm_num)]
  simp only [log5Lo40, log5Hi40]; push_cast; simp only [add_div, mul_div_assoc]
  constructor <;> linarith

private theorem log10_bounds40 :
    (log10Lo40 : ℝ) / (s40 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (log10Hi40 : ℝ) / (s40 : ℝ) := by
  have h2 := log2_bounds40
  have h5 := log5_bounds40
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h10]; simp only [log10Lo40, log10Hi40]; push_cast; simp only [add_div]
  constructor <;> linarith

private def log9DivLo40 : ℕ → ℕ
  | 1 => 2 * log3Lo40
  | 2 => 2 * log3Lo40 - log2Hi40
  | 3 => log3Lo40
  | 4 => 2 * log3Lo40 - 2 * log2Hi40
  | 5 => 2 * log3Lo40 - log5Hi40
  | 6 => log3Lo40 - log2Hi40
  | 7 => 2 * log3Lo40 + eLo40 - 3 * log2Hi40
  | 8 => 2 * log3Lo40 - 3 * log2Hi40
  | _ => 0

private def log9DivHi40 : ℕ → ℕ
  | 1 => 2 * log3Hi40
  | 2 => 2 * log3Hi40 - log2Lo40
  | 3 => log3Hi40
  | 4 => 2 * log3Hi40 - 2 * log2Lo40
  | 5 => 2 * log3Hi40 - log5Lo40
  | 6 => log3Hi40 - log2Lo40
  | 7 => 2 * log3Hi40 + eHi40 - 3 * log2Lo40
  | 8 => 2 * log3Hi40 - 3 * log2Lo40
  | _ => 0

private theorem log9Div_bounds40 {d₁ : ℕ} (hd₁ : 1 ≤ d₁) (hd₁8 : d₁ ≤ 8) :
    (log9DivLo40 d₁ : ℝ) / (s40 : ℝ) ≤ Real.log (9 / (d₁ : ℝ)) ∧
      Real.log (9 / (d₁ : ℝ)) ≤ (log9DivHi40 d₁ : ℝ) / (s40 : ℝ) := by
  have h2 := log2_bounds40
  have h3 := log3_bounds40
  have h5 := log5_bounds40
  have he := log_8_7_bounds40
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h7 : Real.log 7 = 3 * Real.log 2 - Real.log (8 / 7) := by
    rw [Real.log_div (by norm_num) (by norm_num), h8]; ring
  have hcases : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3 ∨ d₁ = 4 ∨ d₁ = 5 ∨ d₁ = 6 ∨ d₁ = 7 ∨ d₁ = 8 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.cast_one, div_one, log9DivLo40, log9DivHi40, h9]
    push_cast; simp only [mul_div_assoc]; constructor <;> linarith
  · simp only [Nat.cast_ofNat, log9DivLo40, log9DivHi40]
    rw [Real.log_div (by norm_num) (by norm_num), h9,
      Nat.cast_sub (by decide : log2Hi40 ≤ 2 * log3Lo40),
      Nat.cast_sub (by decide : log2Lo40 ≤ 2 * log3Hi40)]
    push_cast; simp only [sub_div, mul_div_assoc]; constructor <;> linarith
  · simp only [Nat.cast_ofNat, log9DivLo40, log9DivHi40]
    rw [show (9 : ℝ) / 3 = 3 by norm_num]; exact h3
  · simp only [Nat.cast_ofNat, log9DivLo40, log9DivHi40]
    rw [Real.log_div (by norm_num) (by norm_num), h9, h4,
      Nat.cast_sub (by decide : 2 * log2Hi40 ≤ 2 * log3Lo40),
      Nat.cast_sub (by decide : 2 * log2Lo40 ≤ 2 * log3Hi40)]
    push_cast; simp only [sub_div, mul_div_assoc]; constructor <;> linarith
  · simp only [Nat.cast_ofNat, log9DivLo40, log9DivHi40]
    rw [Real.log_div (by norm_num) (by norm_num), h9,
      Nat.cast_sub (by decide : log5Hi40 ≤ 2 * log3Lo40),
      Nat.cast_sub (by decide : log5Lo40 ≤ 2 * log3Hi40)]
    push_cast; simp only [sub_div, mul_div_assoc]; constructor <;> linarith
  · simp only [Nat.cast_ofNat, log9DivLo40, log9DivHi40]
    rw [Real.log_div (by norm_num) (by norm_num), h9, h6,
      Nat.cast_sub (by decide : log2Hi40 ≤ log3Lo40),
      Nat.cast_sub (by decide : log2Lo40 ≤ log3Hi40)]
    simp only [sub_div]; constructor <;> linarith
  · simp only [Nat.cast_ofNat, log9DivLo40, log9DivHi40]
    rw [Real.log_div (by norm_num) (by norm_num), h9, h7,
      Nat.cast_sub (by decide : 3 * log2Hi40 ≤ 2 * log3Lo40 + eLo40),
      Nat.cast_sub (by decide : 3 * log2Lo40 ≤ 2 * log3Hi40 + eHi40)]
    push_cast; simp only [sub_div, add_div, mul_div_assoc]; constructor <;> linarith
  · simp only [Nat.cast_ofNat, log9DivLo40, log9DivHi40]
    rw [Real.log_div (by norm_num) (by norm_num), h9, h8,
      Nat.cast_sub (by decide : 3 * log2Hi40 ≤ 2 * log3Lo40),
      Nat.cast_sub (by decide : 3 * log2Lo40 ≤ 2 * log3Hi40)]
    push_cast; simp only [sub_div, mul_div_assoc]; constructor <;> linarith

private def checkStep1Digit (d₁ q thresh : ℕ) : Bool :=
  let denHi := log10Hi40 * 10 ^ 68
  let denLo := log10Lo40 * 10 ^ 68
  let uLo := (q * 10000 * log9DivLo40 d₁ * tauLoNat) / denHi
  let uHi := (q * 10000 * log9DivHi40 d₁ * tauHiNat) / denLo + 1
  uLo / 10000 == uHi / 10000 && thresh ≤ uLo % 10000 && uHi % 10000 ≤ 10000 - thresh

private theorem distInt_step1_of_check {d₁ q thresh : ℕ} (hd₁ : 1 ≤ d₁) (hd₁8 : d₁ ≤ 8)
    (hchk : checkStep1Digit d₁ q thresh = true) :
    (thresh : ℝ) / 10000 ≤
      Real.distInt ((Real.log ((d₁ : ℝ) / 9) / Real.log plasticAlpha) * (q : ℝ)) := by
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hneg : (Real.log ((d₁ : ℝ) / 9) / Real.log plasticAlpha) * (q : ℝ) =
      -((Real.log (9 / (d₁ : ℝ)) / Real.log plasticAlpha) * (q : ℝ)) := by
    have hinv : (d₁ : ℝ) / 9 = (9 / (d₁ : ℝ))⁻¹ := by field_simp [hd₁_pos.ne']
    rw [hinv, Real.log_inv]; ring
  rw [hneg, Real.distInt_neg]
  have hμeq : Real.log (9 / (d₁ : ℝ)) / Real.log plasticAlpha =
      (Real.log (9 / (d₁ : ℝ)) / Real.log 10) * tau := by
    rw [tau_def]
    have h10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have ha : Real.log plasticAlpha ≠ 0 := log_plasticAlpha_pos.ne'
    field_simp [h10, ha]
  rw [hμeq]
  have hb := log9Div_bounds40 hd₁ hd₁8
  have h10 := log10_bounds40
  have ht := tau_bounds
  have hS40 : (0 : ℝ) < (s40 : ℝ) := by exact_mod_cast (by decide : 0 < s40)
  have hS68 : (0 : ℝ) < (10 ^ 68 : ℝ) := by positivity
  have h10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hl10Lo_pos : (0 : ℝ) < (log10Lo40 : ℝ) := by exact_mod_cast (by decide : 0 < log10Lo40)
  have hl10Hi_pos : (0 : ℝ) < (log10Hi40 : ℝ) := by exact_mod_cast (by decide : 0 < log10Hi40)
  have h9d_nonneg : 0 ≤ Real.log (9 / (d₁ : ℝ)) := by
    apply Real.log_nonneg
    rw [one_le_div hd₁_pos]
    exact_mod_cast (by omega : d₁ ≤ 9)
  have htauLo_pos : (0 : ℝ) < (tauLoNat : ℝ) / (10 ^ 68 : ℝ) := by
    rw [tauLoNat_def]; positivity
  have hfrac_lo : (log9DivLo40 d₁ : ℝ) / (log10Hi40 : ℝ) ≤
      Real.log (9 / (d₁ : ℝ)) / Real.log 10 := by
    have h1 : (log9DivLo40 d₁ : ℝ) / (s40 : ℝ) / ((log10Hi40 : ℝ) / (s40 : ℝ)) ≤
        Real.log (9 / (d₁ : ℝ)) / Real.log 10 := by
      calc (log9DivLo40 d₁ : ℝ) / (s40 : ℝ) / ((log10Hi40 : ℝ) / (s40 : ℝ))
          ≤ Real.log (9 / (d₁ : ℝ)) / ((log10Hi40 : ℝ) / (s40 : ℝ)) :=
            div_le_div_of_nonneg_right hb.1 (by positivity)
        _ ≤ Real.log (9 / (d₁ : ℝ)) / Real.log 10 :=
            div_le_div_of_nonneg_left h9d_nonneg h10_pos h10.2
    have hsimp : (log9DivLo40 d₁ : ℝ) / (s40 : ℝ) / ((log10Hi40 : ℝ) / (s40 : ℝ)) =
        (log9DivLo40 d₁ : ℝ) / (log10Hi40 : ℝ) := by field_simp [hS40.ne', hl10Hi_pos.ne']
    linarith
  have hfrac_hi : Real.log (9 / (d₁ : ℝ)) / Real.log 10 ≤
      (log9DivHi40 d₁ : ℝ) / (log10Lo40 : ℝ) := by
    have h1 : Real.log (9 / (d₁ : ℝ)) / Real.log 10 ≤
        (log9DivHi40 d₁ : ℝ) / (s40 : ℝ) / ((log10Lo40 : ℝ) / (s40 : ℝ)) := by
      calc Real.log (9 / (d₁ : ℝ)) / Real.log 10
          ≤ Real.log (9 / (d₁ : ℝ)) / ((log10Lo40 : ℝ) / (s40 : ℝ)) :=
            div_le_div_of_nonneg_left h9d_nonneg (by positivity) h10.1
        _ ≤ (log9DivHi40 d₁ : ℝ) / (s40 : ℝ) / ((log10Lo40 : ℝ) / (s40 : ℝ)) :=
            div_le_div_of_nonneg_right hb.2 (by positivity)
    have hsimp : (log9DivHi40 d₁ : ℝ) / (s40 : ℝ) / ((log10Lo40 : ℝ) / (s40 : ℝ)) =
        (log9DivHi40 d₁ : ℝ) / (log10Lo40 : ℝ) := by field_simp [hS40.ne', hl10Lo_pos.ne']
    linarith
  have hprod_lo : ((q : ℝ) * (log9DivLo40 d₁ : ℝ) * (tauLoNat : ℝ)) /
      ((log10Hi40 : ℝ) * (10 ^ 68 : ℝ)) ≤
      (Real.log (9 / (d₁ : ℝ)) / Real.log 10) * tau * (q : ℝ) := by
    have h1 : ((log9DivLo40 d₁ : ℝ) / (log10Hi40 : ℝ)) * ((tauLoNat : ℝ) / (10 ^ 68 : ℝ)) ≤
        (Real.log (9 / (d₁ : ℝ)) / Real.log 10) * tau :=
      mul_le_mul hfrac_lo ht.1.le htauLo_pos.le (div_nonneg h9d_nonneg h10_pos.le)
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) q)
    have hsimp : ((log9DivLo40 d₁ : ℝ) / (log10Hi40 : ℝ)) *
        ((tauLoNat : ℝ) / (10 ^ 68 : ℝ)) * (q : ℝ) =
        ((q : ℝ) * (log9DivLo40 d₁ : ℝ) * (tauLoNat : ℝ)) /
          ((log10Hi40 : ℝ) * (10 ^ 68 : ℝ)) := by ring
    linarith
  have hprod_hi : (Real.log (9 / (d₁ : ℝ)) / Real.log 10) * tau * (q : ℝ) ≤
      ((q : ℝ) * (log9DivHi40 d₁ : ℝ) * (tauHiNat : ℝ)) /
        ((log10Lo40 : ℝ) * (10 ^ 68 : ℝ)) := by
    have htau_pos : 0 < tau := lt_trans htauLo_pos ht.1
    have h1 : (Real.log (9 / (d₁ : ℝ)) / Real.log 10) * tau ≤
        ((log9DivHi40 d₁ : ℝ) / (log10Lo40 : ℝ)) * ((tauHiNat : ℝ) / (10 ^ 68 : ℝ)) :=
      mul_le_mul hfrac_hi ht.2.le htau_pos.le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) q)
    have hsimp : ((log9DivHi40 d₁ : ℝ) / (log10Lo40 : ℝ)) *
        ((tauHiNat : ℝ) / (10 ^ 68 : ℝ)) * (q : ℝ) =
        ((q : ℝ) * (log9DivHi40 d₁ : ℝ) * (tauHiNat : ℝ)) /
          ((log10Lo40 : ℝ) * (10 ^ 68 : ℝ)) := by ring
    linarith
  set denHi := log10Hi40 * 10 ^ 68
  set denLo := log10Lo40 * 10 ^ 68
  set uLo := (q * 10000 * log9DivLo40 d₁ * tauLoNat) / denHi
  set uHi := (q * 10000 * log9DivHi40 d₁ * tauHiNat) / denLo + 1
  simp only [checkStep1Digit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hsame, hremLo⟩, hremHi⟩
  have hdenHi_pos : 0 < denHi := by
    have : 0 < log10Hi40 := by decide
    positivity
  have hdenLo_pos : 0 < denLo := by
    have : 0 < log10Lo40 := by decide
    positivity
  have huLo_le : (uLo : ℝ) / 10000 ≤
      ((q : ℝ) * (log9DivLo40 d₁ : ℝ) * (tauLoNat : ℝ)) / ((log10Hi40 : ℝ) * (10 ^ 68 : ℝ)) := by
    have hdiv : (uLo : ℝ) ≤ ((q * 10000 * log9DivLo40 d₁ * tauLoNat : ℕ) : ℝ) / (denHi : ℝ) :=
      Nat.cast_div_le
    have hdiv2 := div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 10000)
    have hsimp : ((q * 10000 * log9DivLo40 d₁ * tauLoNat : ℕ) : ℝ) / (denHi : ℝ) / 10000 =
        ((q : ℝ) * (log9DivLo40 d₁ : ℝ) * (tauLoNat : ℝ)) / ((log10Hi40 : ℝ) * (10 ^ 68 : ℝ)) := by
      simp only [denHi, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hl10Hi_pos.ne', hS68.ne']
    linarith
  have huHi_ge : ((q : ℝ) * (log9DivHi40 d₁ : ℝ) * (tauHiNat : ℝ)) /
      ((log10Lo40 : ℝ) * (10 ^ 68 : ℝ)) ≤ (uHi : ℝ) / 10000 := by
    have hlt : ((q * 10000 * log9DivHi40 d₁ * tauHiNat : ℕ) : ℝ) <
        (denLo : ℝ) * (uHi : ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ (q * 10000 * log9DivHi40 d₁ * tauHiNat) hdenLo_pos
    have hdenLoR : (0 : ℝ) < (denLo : ℝ) := by exact_mod_cast hdenLo_pos
    have hdiv : ((q * 10000 * log9DivHi40 d₁ * tauHiNat : ℕ) : ℝ) / (denLo : ℝ) ≤ (uHi : ℝ) :=
      (div_le_iff₀ hdenLoR).2 (by linarith)
    have hdiv2 := div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 10000)
    have hsimp : ((q * 10000 * log9DivHi40 d₁ * tauHiNat : ℕ) : ℝ) / (denLo : ℝ) / 10000 =
        ((q : ℝ) * (log9DivHi40 d₁ : ℝ) * (tauHiNat : ℝ)) / ((log10Lo40 : ℝ) * (10 ^ 68 : ℝ)) := by
      simp only [denLo, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hl10Lo_pos.ne', hS68.ne']
    linarith
  exact distInt_ge_of_bracket (le_trans huLo_le hprod_lo) (le_trans hprod_hi huHi_ge)
    hsame hremLo hremHi

private def p72 : ℕ := 3248637108155691749866959523768650
private def q72 : ℕ := 396734685168710318108513756260093
private def p42 : ℕ := 76200291125177096225
private def q42 : ℕ := 9305840419484109278
private def p43 : ℕ := 1373194976793223163492
private def q43 : ℕ := 167699271619353942999
private def p44 : ℕ := 20674124943023524548605
private def q44 : ℕ := 2524794914709793254263
private def p46 : ℕ := 64768764782657019972799
private def q46 : ℕ := 7909783287368087648787

private theorem tau_q72_err :
    |tau * (q72 : ℝ) - ((p72 : ℤ) : ℝ)| ≤ 7 / (10 ^ 34 : ℝ) := by
  have h := tau_convergent_err (p := p72) (q := q72) (num := 7) (den := 10 ^ 34)
    (by decide) (by decide) (by decide)
  simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using h

private theorem tau_q42_err :
    |tau * (q42 : ℝ) - ((p42 : ℤ) : ℝ)| ≤ 6 / (10 ^ 21 : ℝ) := by
  have h := tau_convergent_err (p := p42) (q := q42) (num := 6) (den := 10 ^ 21)
    (by decide) (by decide) (by decide)
  simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using h

private theorem tau_q43_err :
    |tau * (q43 : ℝ) - ((p43 : ℤ) : ℝ)| ≤ 4 / (10 ^ 22 : ℝ) := by
  have h := tau_convergent_err (p := p43) (q := q43) (num := 4) (den := 10 ^ 22)
    (by decide) (by decide) (by decide)
  simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using h

private theorem tau_q44_err :
    |tau * (q44 : ℝ) - ((p44 : ℤ) : ℝ)| ≤ 3 / (10 ^ 22 : ℝ) := by
  have h := tau_convergent_err (p := p44) (q := q44) (num := 3) (den := 10 ^ 22)
    (by decide) (by decide) (by decide)
  simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using h

private theorem tau_q46_err :
    |tau * (q46 : ℝ) - ((p46 : ℤ) : ℝ)| ≤ 3 / (10 ^ 24 : ℝ) := by
  have h := tau_convergent_err (p := p46) (q := q46) (num := 3) (den := 10 ^ 24)
    (by decide) (by decide) (by decide)
  simpa only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] using h

private theorem checkStep1_q72_all {d₁ : ℕ} (hd₁ : 1 ≤ d₁) (hd₁8 : d₁ ≤ 8) :
    checkStep1Digit d₁ q72 400 = true := by
  have hcases : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3 ∨ d₁ = 4 ∨ d₁ = 5 ∨ d₁ = 6 ∨ d₁ = 7 ∨ d₁ = 8 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem checkStep1_q42_all {d₁ : ℕ} (hd₁ : 1 ≤ d₁) (hd₁8 : d₁ ≤ 8) :
    checkStep1Digit d₁ q42 260 = true := by
  have hcases : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3 ∨ d₁ = 4 ∨ d₁ = 5 ∨ d₁ = 6 ∨ d₁ = 7 ∨ d₁ = 8 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem pow10_lt_imp_le {k B : ℕ} (h : (10 : ℝ) ^ k < (10 : ℝ) ^ (B + 1)) : k ≤ B := by
  by_contra hgt
  have hge : B + 1 ≤ k := by omega
  have hpow : (10 : ℝ) ^ (B + 1) ≤ (10 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hge
  linarith

/-- First-iteration Step 1 Baker–Davenport reduction: if $2\ell + m \le 21 \cdot 10^{30}$ and
$n > 700$, then $\ell \le 36$. -/
theorem step1_bound_of_M1 {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) (hn : 700 < n)
    (hM1 : 2 * l + m ≤ 21 * 10 ^ 30) : l ≤ 36 := by
  by_cases hl2 : 2 ≤ l
  · have hlin := step1_linear_form hd₁ hd₁9 hd₂9 hl2 heq hn
    have hlogα := log_plasticAlpha_bounds.1
    have hlogα_pos := log_plasticAlpha_pos
    by_cases hd9 : d₁ = 9
    · subst hd9
      simp only [Nat.cast_ofNat, div_self (by norm_num : (9 : ℝ) ≠ 0), Real.log_one, zero_div,
        add_zero] at hlin
      have hhom := tau_hom_bound_M1 (y := 2 * l + m) (by omega) hM1 (n : ℤ)
      simp only [Int.cast_natCast] at hhom
      have hM1R : ((2 * l + m : ℕ) : ℝ) ≤ (21 * 10 ^ 30 : ℝ) := by exact_mod_cast hM1
      have hlower : 1 / (51 * (21 * 10 ^ 30 : ℝ)) ≤
          1 / ((51 : ℝ) * ((2 * l + m : ℕ) : ℝ)) := by
        apply one_div_le_one_div_of_le
        · have : (0 : ℝ) < ((2 * l + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * l + m)
          positivity
        · linarith
      have hcomb : 1 / (51 * (21 * 10 ^ 30 : ℝ)) <
          (42 / Real.log plasticAlpha) * (10 : ℝ) ^ (-(l : ℝ)) :=
        lt_of_le_of_lt (le_trans hlower hhom) hlin
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast,
        ← div_eq_mul_inv] at hcomb
      have h10l_pos : (0 : ℝ) < (10 : ℝ) ^ l := by positivity
      have hpow_lt : (10 : ℝ) ^ l < (42 / Real.log plasticAlpha) * (51 * (21 * 10 ^ 30 : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) h10l_pos] at hcomb
        linarith
      have hA_lt : 42 / Real.log plasticAlpha < 42 / 0.2811 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hlogα
      have hmul_lt : (42 / Real.log plasticAlpha) * (51 * (21 * 10 ^ 30 : ℝ)) <
          (42 / 0.2811 : ℝ) * (51 * (21 * 10 ^ 30 : ℝ)) :=
        mul_lt_mul_of_pos_right hA_lt (by positivity)
      have hcut : (42 / 0.2811 : ℝ) * (51 * (21 * 10 ^ 30 : ℝ)) < (10 : ℝ) ^ (36 + 1) := by
        norm_num
      exact pow10_lt_imp_le (lt_trans hpow_lt (lt_trans hmul_lt hcut))
    · have hd₁8 : d₁ ≤ 8 := by omega
      have hdist := distInt_step1_of_check hd₁ hd₁8 (checkStep1_q72_all hd₁ hd₁8)
      have herr := tau_q72_err
      have hmargin : (0.025 : ℝ) ≤
          Real.distInt ((Real.log ((d₁ : ℝ) / 9) / Real.log plasticAlpha) * (q72 : ℝ)) -
            ((21 * 10 ^ 30 : ℕ) : ℝ) * |tau * (q72 : ℝ) - ((p72 : ℤ) : ℝ)| := by
        have hM1cast : ((21 * 10 ^ 30 : ℕ) : ℝ) = 21 * (10 ^ 30 : ℝ) := by norm_num
        rw [hM1cast]
        have hprod : 21 * (10 ^ 30 : ℝ) * |tau * (q72 : ℝ) - ((p72 : ℤ) : ℝ)| ≤
            21 * (10 ^ 30 : ℝ) * (7 / (10 ^ 34 : ℝ)) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
        norm_num at hdist hprod
        linarith
      have hcut : (42 / Real.log plasticAlpha) * (q72 : ℝ) / (0.025 : ℝ) ≤
          (10 : ℝ) ^ (36 + 1) := by
        have hA_le : 42 / Real.log plasticAlpha ≤ 42 / 0.2811 :=
          (div_lt_div_of_pos_left (by norm_num) (by norm_num) hlogα).le
        have hnum : (42 / 0.2811 : ℝ) * (q72 : ℝ) / (0.025 : ℝ) ≤ (10 : ℝ) ^ (36 + 1) := by
          simp only [q72]; norm_num
        have hmul := mul_le_mul_of_nonneg_right hA_le (by positivity : (0 : ℝ) ≤ (q72 : ℝ) / 0.025)
        linarith [show (42 / Real.log plasticAlpha) * (q72 : ℝ) / (0.025 : ℝ) =
            (42 / Real.log plasticAlpha) * ((q72 : ℝ) / (0.025 : ℝ)) by ring,
          show (42 / 0.2811 : ℝ) * ((q72 : ℝ) / (0.025 : ℝ)) =
            (42 / 0.2811 : ℝ) * (q72 : ℝ) / (0.025 : ℝ) by ring]
      exact nat_le_of_dujellaPetho_pow10 (by decide : 0 < q72) (by norm_num) (by positivity)
        hmargin hM1 hlin hcut
  · omega

/-- Second-iteration Step 1 Baker–Davenport reduction: if $2\ell + m \le 7 \cdot 10^{16}$ and
$n > 700$, then $\ell \le 22$. -/
theorem step1_bound_of_M2 {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) (hn : 700 < n)
    (hM2 : 2 * l + m ≤ 7 * 10 ^ 16) : l ≤ 22 := by
  by_cases hl2 : 2 ≤ l
  · have hlin := step1_linear_form hd₁ hd₁9 hd₂9 hl2 heq hn
    have hlogα := log_plasticAlpha_bounds.1
    have hlogα_pos := log_plasticAlpha_pos
    by_cases hd9 : d₁ = 9
    · subst hd9
      simp only [Nat.cast_ofNat, div_self (by norm_num : (9 : ℝ) ≠ 0), Real.log_one, zero_div,
        add_zero] at hlin
      have hhom := tau_hom_bound_M2 (y := 2 * l + m) (by omega) hM2 (n : ℤ)
      simp only [Int.cast_natCast] at hhom
      have hM2R : ((2 * l + m : ℕ) : ℝ) ≤ (7 * 10 ^ 16 : ℝ) := by exact_mod_cast hM2
      have hlower : 1 / (15 * (7 * 10 ^ 16 : ℝ)) ≤
          1 / ((15 : ℝ) * ((2 * l + m : ℕ) : ℝ)) := by
        apply one_div_le_one_div_of_le
        · have : (0 : ℝ) < ((2 * l + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * l + m)
          positivity
        · linarith
      have hcomb : 1 / (15 * (7 * 10 ^ 16 : ℝ)) <
          (42 / Real.log plasticAlpha) * (10 : ℝ) ^ (-(l : ℝ)) :=
        lt_of_le_of_lt (le_trans hlower hhom) hlin
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast,
        ← div_eq_mul_inv] at hcomb
      have h10l_pos : (0 : ℝ) < (10 : ℝ) ^ l := by positivity
      have hpow_lt : (10 : ℝ) ^ l < (42 / Real.log plasticAlpha) * (15 * (7 * 10 ^ 16 : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) h10l_pos] at hcomb
        linarith
      have hA_lt : 42 / Real.log plasticAlpha < 42 / 0.2811 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hlogα
      have hmul_lt : (42 / Real.log plasticAlpha) * (15 * (7 * 10 ^ 16 : ℝ)) <
          (42 / 0.2811 : ℝ) * (15 * (7 * 10 ^ 16 : ℝ)) :=
        mul_lt_mul_of_pos_right hA_lt (by positivity)
      have hcut : (42 / 0.2811 : ℝ) * (15 * (7 * 10 ^ 16 : ℝ)) < (10 : ℝ) ^ (22 + 1) := by
        norm_num
      exact pow10_lt_imp_le (lt_trans hpow_lt (lt_trans hmul_lt hcut))
    · have hd₁8 : d₁ ≤ 8 := by omega
      have hdist := distInt_step1_of_check hd₁ hd₁8 (checkStep1_q42_all hd₁ hd₁8)
      have herr := tau_q42_err
      have hmargin : (0.025 : ℝ) ≤
          Real.distInt ((Real.log ((d₁ : ℝ) / 9) / Real.log plasticAlpha) * (q42 : ℝ)) -
            ((7 * 10 ^ 16 : ℕ) : ℝ) * |tau * (q42 : ℝ) - ((p42 : ℤ) : ℝ)| := by
        have hM2cast : ((7 * 10 ^ 16 : ℕ) : ℝ) = 7 * (10 ^ 16 : ℝ) := by norm_num
        rw [hM2cast]
        have hprod : 7 * (10 ^ 16 : ℝ) * |tau * (q42 : ℝ) - ((p42 : ℤ) : ℝ)| ≤
            7 * (10 ^ 16 : ℝ) * (6 / (10 ^ 21 : ℝ)) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
        norm_num at hdist hprod
        linarith
      have hcut : (42 / Real.log plasticAlpha) * (q42 : ℝ) / (0.025 : ℝ) ≤
          (10 : ℝ) ^ (22 + 1) := by
        have hA_le : 42 / Real.log plasticAlpha ≤ 42 / 0.2811 :=
          (div_lt_div_of_pos_left (by norm_num) (by norm_num) hlogα).le
        have hnum : (42 / 0.2811 : ℝ) * (q42 : ℝ) / (0.025 : ℝ) ≤ (10 : ℝ) ^ (22 + 1) := by
          simp only [q42]; norm_num
        have hmul := mul_le_mul_of_nonneg_right hA_le (by positivity : (0 : ℝ) ≤ (q42 : ℝ) / 0.025)
        linarith [show (42 / Real.log plasticAlpha) * (q42 : ℝ) / (0.025 : ℝ) =
            (42 / Real.log plasticAlpha) * ((q42 : ℝ) / (0.025 : ℝ)) by ring,
          show (42 / 0.2811 : ℝ) * ((q42 : ℝ) / (0.025 : ℝ)) =
            (42 / 0.2811 : ℝ) * (q42 : ℝ) / (0.025 : ℝ) by ring]
      exact nat_le_of_dujellaPetho_pow10 (by decide : 0 < q42) (by norm_num) (by positivity)
        hmargin hM2 hlin hcut
  · omega

/-! ### 5. Step 2 Reduction (`l ≤ 22`, `2l + m ≤ 7 · 10^{16}` → `m ≤ 25`) -/

private def checkDistIntScale28 (numLo numHi q thresh : ℕ) : Bool :=
  let uLo := (q * 10000 * numLo) / logAlphaHi28
  let uHi := (q * 10000 * numHi) / logAlphaLo28 + 1
  uLo / 10000 == uHi / 10000 && thresh ≤ uLo % 10000 && uHi % 10000 ≤ 10000 - thresh

private def checkStep2Case (d₁ d₂ l : ℕ) : Bool :=
  let N := d₁ * 10 ^ l + d₂ - d₁
  let b := logBracket N
  log9Hi28 ≤ b.1 && log9Lo28 ≤ b.2 &&
    (let numLo := b.1 - log9Hi28
     let numHi := b.2 - log9Lo28
     checkDistIntScale28 numLo numHi q42 500 ||
     checkDistIntScale28 numLo numHi q43 500 ||
     checkDistIntScale28 numLo numHi q44 500 ||
     checkDistIntScale28 numLo numHi q46 500)

private def checkStep2ForD1 (d₁ : ℕ) : Bool :=
  (List.range 10).all fun d₂ =>
    (List.range 22).all fun i =>
      let l := i + 1
      (d₁ == 9 && d₂ == 9) || (d₁ == 1 && d₂ == 0 && l == 1) || checkStep2Case d₁ d₂ l

private theorem checkStep2ForD1_1 : checkStep2ForD1 1 = true := by decide +kernel
private theorem checkStep2ForD1_2 : checkStep2ForD1 2 = true := by decide +kernel
private theorem checkStep2ForD1_3 : checkStep2ForD1 3 = true := by decide +kernel
private theorem checkStep2ForD1_4 : checkStep2ForD1 4 = true := by decide +kernel
private theorem checkStep2ForD1_5 : checkStep2ForD1 5 = true := by decide +kernel
private theorem checkStep2ForD1_6 : checkStep2ForD1 6 = true := by decide +kernel
private theorem checkStep2ForD1_7 : checkStep2ForD1 7 = true := by decide +kernel
private theorem checkStep2ForD1_8 : checkStep2ForD1 8 = true := by decide +kernel
private theorem checkStep2ForD1_9 : checkStep2ForD1 9 = true := by decide +kernel

private theorem checkStep2Case_of_nondeg {d₁ d₂ l : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl1 : 1 ≤ l) (hl22 : l ≤ 22)
    (hne99 : ¬(d₁ = 9 ∧ d₂ = 9)) (hne101 : ¬(d₁ = 1 ∧ d₂ = 0 ∧ l = 1)) :
    checkStep2Case d₁ d₂ l = true := by
  have hd1_all : checkStep2ForD1 d₁ = true := by
    have hcases : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3 ∨ d₁ = 4 ∨ d₁ = 5 ∨
        d₁ = 6 ∨ d₁ = 7 ∨ d₁ = 8 ∨ d₁ = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkStep2ForD1_1
    · exact checkStep2ForD1_2
    · exact checkStep2ForD1_3
    · exact checkStep2ForD1_4
    · exact checkStep2ForD1_5
    · exact checkStep2ForD1_6
    · exact checkStep2ForD1_7
    · exact checkStep2ForD1_8
    · exact checkStep2ForD1_9
  simp only [checkStep2ForD1, List.all_eq_true, List.mem_range] at hd1_all
  have h := hd1_all d₂ (by omega) (l - 1) (by omega)
  rw [show l - 1 + 1 = l by omega] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | hok
  · exact absurd ⟨h1, h2⟩ hne99
  · exact absurd ⟨h1, h2, h3⟩ hne101
  · exact hok

private theorem distInt_scale28_sound {N q thresh : ℕ} (hN : 1 ≤ N)
    (hlo9 : log9Hi28 ≤ (logBracket N).1) (hhi9 : log9Lo28 ≤ (logBracket N).2)
    (hchk : checkDistIntScale28 ((logBracket N).1 - log9Hi28)
      ((logBracket N).2 - log9Lo28) q thresh = true) :
    (thresh : ℝ) / 10000 ≤
      Real.distInt ((Real.log ((N : ℝ) / 9) / Real.log plasticAlpha) * (q : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbr := logBracket_sound N hN
  have h9 := log9_bounds28
  have hA := logAlpha_bounds28
  have hS28 : (0 : ℝ) < (10 ^ 28 : ℝ) := by positivity
  have hlogA_pos := log_plasticAlpha_pos
  have hAlo_pos : (0 : ℝ) < (logAlphaLo28 : ℝ) := by exact_mod_cast (by decide : 0 < logAlphaLo28)
  have hAhi_pos : (0 : ℝ) < (logAlphaHi28 : ℝ) := by exact_mod_cast (by decide : 0 < logAlphaHi28)
  set numLo : ℕ := (logBracket N).1 - log9Hi28
  set numHi : ℕ := (logBracket N).2 - log9Lo28
  have hnumLo_le : (numLo : ℝ) / (10 ^ 28 : ℝ) ≤ Real.log ((N : ℝ) / 9) := by
    rw [Real.log_div hN_pos.ne' (by norm_num), show (numLo : ℝ) =
      ((logBracket N).1 : ℝ) - (log9Hi28 : ℝ) by exact Nat.cast_sub hlo9, sub_div]
    linarith [hbr.1, h9.2]
  have hnumHi_ge : Real.log ((N : ℝ) / 9) ≤ (numHi : ℝ) / (10 ^ 28 : ℝ) := by
    rw [Real.log_div hN_pos.ne' (by norm_num), show (numHi : ℝ) =
      ((logBracket N).2 : ℝ) - (log9Lo28 : ℝ) by exact Nat.cast_sub hhi9, sub_div]
    linarith [hbr.2, h9.1]
  have hlogN9_nonneg : 0 ≤ Real.log ((N : ℝ) / 9) :=
    le_trans (by positivity) hnumLo_le
  have hq_lo : (q : ℝ) * (numLo : ℝ) / (logAlphaHi28 : ℝ) ≤
      (Real.log ((N : ℝ) / 9) / Real.log plasticAlpha) * (q : ℝ) := by
    have h1 : (numLo : ℝ) / (10 ^ 28 : ℝ) / ((logAlphaHi28 : ℝ) / (10 ^ 28 : ℝ)) ≤
        Real.log ((N : ℝ) / 9) / Real.log plasticAlpha := by
      calc (numLo : ℝ) / (10 ^ 28 : ℝ) / ((logAlphaHi28 : ℝ) / (10 ^ 28 : ℝ))
          ≤ Real.log ((N : ℝ) / 9) / ((logAlphaHi28 : ℝ) / (10 ^ 28 : ℝ)) :=
            div_le_div_of_nonneg_right hnumLo_le (by positivity)
        _ ≤ Real.log ((N : ℝ) / 9) / Real.log plasticAlpha :=
            div_le_div_of_nonneg_left hlogN9_nonneg hlogA_pos hA.2
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) q)
    have hsimp : (numLo : ℝ) / (10 ^ 28 : ℝ) / ((logAlphaHi28 : ℝ) / (10 ^ 28 : ℝ)) * (q : ℝ) =
        (q : ℝ) * (numLo : ℝ) / (logAlphaHi28 : ℝ) := by
      rw [div_div_div_cancel_right₀ hS28.ne']; ring
    linarith
  have hq_hi : (Real.log ((N : ℝ) / 9) / Real.log plasticAlpha) * (q : ℝ) ≤
      (q : ℝ) * (numHi : ℝ) / (logAlphaLo28 : ℝ) := by
    have h1 : Real.log ((N : ℝ) / 9) / Real.log plasticAlpha ≤
        (numHi : ℝ) / (10 ^ 28 : ℝ) / ((logAlphaLo28 : ℝ) / (10 ^ 28 : ℝ)) := by
      calc Real.log ((N : ℝ) / 9) / Real.log plasticAlpha
          ≤ Real.log ((N : ℝ) / 9) / ((logAlphaLo28 : ℝ) / (10 ^ 28 : ℝ)) :=
            div_le_div_of_nonneg_left hlogN9_nonneg (by positivity) hA.1
        _ ≤ (numHi : ℝ) / (10 ^ 28 : ℝ) / ((logAlphaLo28 : ℝ) / (10 ^ 28 : ℝ)) :=
            div_le_div_of_nonneg_right hnumHi_ge (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) q)
    have hsimp : (numHi : ℝ) / (10 ^ 28 : ℝ) / ((logAlphaLo28 : ℝ) / (10 ^ 28 : ℝ)) * (q : ℝ) =
        (q : ℝ) * (numHi : ℝ) / (logAlphaLo28 : ℝ) := by
      rw [div_div_div_cancel_right₀ hS28.ne']; ring
    linarith
  set uLo := (q * 10000 * numLo) / logAlphaHi28
  set uHi := (q * 10000 * numHi) / logAlphaLo28 + 1
  simp only [checkDistIntScale28, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hsame, hremLo⟩, hremHi⟩
  have huLo_le : (uLo : ℝ) / 10000 ≤ (q : ℝ) * (numLo : ℝ) / (logAlphaHi28 : ℝ) := by
    have hdiv : (uLo : ℝ) ≤ ((q * 10000 * numLo : ℕ) : ℝ) / (logAlphaHi28 : ℝ) := Nat.cast_div_le
    have hdiv2 := div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 10000)
    have hsimp : ((q * 10000 * numLo : ℕ) : ℝ) / (logAlphaHi28 : ℝ) / 10000 =
        (q : ℝ) * (numLo : ℝ) / (logAlphaHi28 : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    linarith
  have huHi_ge : (q : ℝ) * (numHi : ℝ) / (logAlphaLo28 : ℝ) ≤ (uHi : ℝ) / 10000 := by
    have hlt : ((q * 10000 * numHi : ℕ) : ℝ) < (logAlphaLo28 : ℝ) * (uHi : ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ (q * 10000 * numHi) (by decide : 0 < logAlphaLo28)
    have hdiv : ((q * 10000 * numHi : ℕ) : ℝ) / (logAlphaLo28 : ℝ) ≤ (uHi : ℝ) :=
      (div_le_iff₀ hAlo_pos).2 (by linarith)
    have hdiv2 := div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 10000)
    have hsimp : ((q * 10000 * numHi : ℕ) : ℝ) / (logAlphaLo28 : ℝ) / 10000 =
        (q : ℝ) * (numHi : ℝ) / (logAlphaLo28 : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    linarith
  exact distInt_ge_of_bracket (le_trans huLo_le hq_lo) (le_trans hq_hi huHi_ge)
    hsame hremLo hremHi

private theorem step2_apply_q {n l m N : ℕ} {p q : ℕ}
    (hq : 0 < q) (hq_le : q ≤ q46)
    (hM2 : l + m ≤ 7 * 10 ^ 16)
    (herr : |tau * (q : ℝ) - ((p : ℤ) : ℝ)| ≤ 6 / (10 ^ 21 : ℝ))
    (hdist : (1 / 20 : ℝ) ≤
      Real.distInt ((Real.log ((N : ℝ) / 9) / Real.log plasticAlpha) * (q : ℝ)))
    (hlin : |((l + m : ℕ) : ℝ) * tau - (n : ℝ) +
      Real.log ((N : ℝ) / 9) / Real.log plasticAlpha| <
      (30 / Real.log plasticAlpha) * (10 : ℝ) ^ (-(m : ℝ))) :
    m ≤ 25 := by
  have hlogα := log_plasticAlpha_bounds.1
  have hlogα_pos := log_plasticAlpha_pos
  have hmargin : (0.049 : ℝ) ≤
      Real.distInt ((Real.log ((N : ℝ) / 9) / Real.log plasticAlpha) * (q : ℝ)) -
        ((7 * 10 ^ 16 : ℕ) : ℝ) * |tau * (q : ℝ) - ((p : ℤ) : ℝ)| := by
    have hM2cast : ((7 * 10 ^ 16 : ℕ) : ℝ) = 7 * (10 ^ 16 : ℝ) := by norm_num
    rw [hM2cast]
    have hprod : 7 * (10 ^ 16 : ℝ) * |tau * (q : ℝ) - ((p : ℤ) : ℝ)| ≤
        7 * (10 ^ 16 : ℝ) * (6 / (10 ^ 21 : ℝ)) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    norm_num at hprod
    linarith
  have hcut : (30 / Real.log plasticAlpha) * (q : ℝ) / (0.049 : ℝ) ≤ (10 : ℝ) ^ (25 + 1) := by
    have hA_le : 30 / Real.log plasticAlpha ≤ 30 / 0.2811 :=
      (div_lt_div_of_pos_left (by norm_num) (by norm_num) hlogα).le
    have hqR : (q : ℝ) ≤ (q46 : ℝ) := by exact_mod_cast hq_le
    have hq_div : (q : ℝ) / (0.049 : ℝ) ≤ (q46 : ℝ) / (0.049 : ℝ) :=
      div_le_div_of_nonneg_right hqR (by norm_num)
    have hnum : (30 / 0.2811 : ℝ) * (q46 : ℝ) / (0.049 : ℝ) ≤ (10 : ℝ) ^ (25 + 1) := by
      simp only [q46]; norm_num
    have hmul := mul_le_mul hA_le hq_div (by positivity) (by norm_num)
    linarith [show (30 / Real.log plasticAlpha) * (q : ℝ) / (0.049 : ℝ) =
      (30 / Real.log plasticAlpha) * ((q : ℝ) / (0.049 : ℝ)) by ring,
      show (30 / 0.2811 : ℝ) * ((q46 : ℝ) / (0.049 : ℝ)) =
      (30 / 0.2811 : ℝ) * (q46 : ℝ) / (0.049 : ℝ) by ring]
  exact nat_le_of_dujellaPetho_pow10 hq (by norm_num) (by positivity) hmargin hM2 hlin hcut

private theorem step2_hom_bound {y n m : ℕ} (hy1 : 1 ≤ y) (hyM : y ≤ 7 * 10 ^ 16)
    (hlin : |(y : ℝ) * tau - (n : ℝ)| < (30 / Real.log plasticAlpha) * (10 : ℝ) ^ (-(m : ℝ))) :
    m ≤ 25 := by
  have hlogα := log_plasticAlpha_bounds.1
  have hhom := tau_hom_bound_M2 hy1 hyM (n : ℤ)
  simp only [Int.cast_natCast] at hhom
  have hyR : (y : ℝ) ≤ (7 * 10 ^ 16 : ℝ) := by exact_mod_cast hyM
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hlower : 1 / (15 * (7 * 10 ^ 16 : ℝ)) ≤ 1 / ((15 : ℝ) * (y : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hcomb : 1 / (15 * (7 * 10 ^ 16 : ℝ)) <
      (30 / Real.log plasticAlpha) * (10 : ℝ) ^ (-(m : ℝ)) :=
    lt_of_le_of_lt (le_trans hlower hhom) hlin
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast,
    ← div_eq_mul_inv] at hcomb
  have h10m_pos : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
  have hpow_lt : (10 : ℝ) ^ m < (30 / Real.log plasticAlpha) * (15 * (7 * 10 ^ 16 : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) h10m_pos] at hcomb
    linarith
  have hA_lt : 30 / Real.log plasticAlpha < 30 / 0.2811 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hlogα
  have hmul_lt : (30 / Real.log plasticAlpha) * (15 * (7 * 10 ^ 16 : ℝ)) <
      (30 / 0.2811 : ℝ) * (15 * (7 * 10 ^ 16 : ℝ)) :=
    mul_lt_mul_of_pos_right hA_lt (by positivity)
  have hcut : (30 / 0.2811 : ℝ) * (15 * (7 * 10 ^ 16 : ℝ)) < (10 : ℝ) ^ (25 + 1) := by norm_num
  exact pow10_lt_imp_le (lt_trans hpow_lt (lt_trans hmul_lt hcut))

/-- Step 2 Baker–Davenport reduction: if $(n, d_1, d_2, \ell, m)$ is a solution with $n > 700$,
$\ell \le 22$, and $2\ell + m \le 7 \cdot 10^{16}$, then $m \le 25$. -/
theorem step2_bound_of_M2 {n d₁ d₂ l m : ℕ}
    (hsol : IsPerrinSolution n d₁ d₂ l m) (hn : 700 < n) (hl22 : l ≤ 22)
    (hM2 : 2 * l + m ≤ 7 * 10 ^ 16) : m ≤ 25 := by
  by_cases hm2 : 2 ≤ m
  · have hlin := step2_linear_form hsol hm2 hn
    rcases isPerrinSolution_iff.mp hsol with ⟨hd₁, hd₁9, hd₂9, hl1, hm1, _⟩
    by_cases h99 : d₁ = 9 ∧ d₂ = 9
    · rcases h99 with ⟨rfl, rfl⟩
      have hlog : Real.log (((9 : ℝ) * (10 : ℝ) ^ l - ((9 : ℝ) - (9 : ℝ))) / 9) /
          Real.log plasticAlpha = (l : ℝ) * tau := by
        rw [show ((9 : ℝ) * (10 : ℝ) ^ l - ((9 : ℝ) - (9 : ℝ))) / 9 = (10 : ℝ) ^ l by ring,
          Real.log_pow, tau_def]
        ring
      simp only [Nat.cast_ofNat] at hlin
      rw [hlog] at hlin
      have heq : ((l + m : ℕ) : ℝ) * tau - (n : ℝ) + (l : ℝ) * tau =
          ((2 * l + m : ℕ) : ℝ) * tau - (n : ℝ) := by push_cast; ring
      rw [heq] at hlin
      exact step2_hom_bound (by omega) hM2 hlin
    · by_cases h101 : d₁ = 1 ∧ d₂ = 0 ∧ l = 1
      · rcases h101 with ⟨rfl, rfl, rfl⟩
        have hlog : Real.log (((1 : ℝ) * (10 : ℝ) ^ (1 : ℕ) - ((1 : ℝ) - (0 : ℝ))) / 9) = 0 := by
          norm_num
        simp only [Nat.cast_one, Nat.cast_zero] at hlin
        rw [hlog, zero_div, add_zero] at hlin
        exact step2_hom_bound (by omega) (by omega) hlin
      · set N : ℕ := d₁ * 10 ^ l + d₂ - d₁
        have hle_sub : d₁ ≤ d₁ * 10 ^ l + d₂ := by
          have h10 : 1 ≤ 10 ^ l := Nat.one_le_pow l 10 (by decide)
          nlinarith
        have hN1 : 1 ≤ N := by
          have h10 : 10 ≤ 10 ^ l := by
            simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hl1
          have : d₁ * 10 ≤ d₁ * 10 ^ l := Nat.mul_le_mul_left d₁ h10
          omega
        have hN_cast : (N : ℝ) = (d₁ : ℝ) * (10 : ℝ) ^ l - ((d₁ : ℝ) - (d₂ : ℝ)) := by
          simp only [N]
          rw [Nat.cast_sub hle_sub]
          push_cast
          ring
        rw [← hN_cast] at hlin
        have hchk := checkStep2Case_of_nondeg hd₁ hd₁9 hd₂9 hl1 hl22 h99 h101
        simp only [checkStep2Case, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨hlo9, hhi9⟩, ((hc42 | hc43) | hc44) | hc46⟩
        · have hdist := distInt_scale28_sound hN1 hlo9 hhi9 hc42
          norm_num at hdist
          exact step2_apply_q (p := p42) (by decide) (by decide) (by omega) tau_q42_err hdist hlin
        · have hdist := distInt_scale28_sound hN1 hlo9 hhi9 hc43
          norm_num at hdist
          exact step2_apply_q (p := p43) (by decide) (by decide) (by omega)
            (le_trans tau_q43_err (by norm_num)) hdist hlin
        · have hdist := distInt_scale28_sound hN1 hlo9 hhi9 hc44
          norm_num at hdist
          exact step2_apply_q (p := p44) (by decide) (by decide) (by omega)
            (le_trans tau_q44_err (by norm_num)) hdist hlin
        · have hdist := distInt_scale28_sound hN1 hlo9 hhi9 hc46
          norm_num at hdist
          exact step2_apply_q (p := p46) (by decide) le_rfl (by omega)
            (le_trans tau_q46_err (by norm_num)) hdist hlin
  · omega

/-! ### 6. Contradiction for `n > 700` from `2l + m ≤ 72` -/

/-- No Perrin number $P_n$ with $n > 700$ can equal a palindromic concatenation of two repdigits
with total digit length $2\ell + m \le 72$. -/
theorem no_solution_of_digit_length_le_72 {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) (hn : 700 < n)
    (hdig : 2 * l + m ≤ 72) : False := by
  have hlow := (perrin_bounds_of_two_le (by omega : 2 ≤ n)).1
  have hup_nat : perrin n < 10 ^ (2 * l + m) := by
    rw [heq]
    exact (pow_le_palindromicRepdigitConcat_lt hd₁ hd₁9 hd₂9 hl).2
  have hup : (perrin n : ℝ) < (10 : ℝ) ^ (72 : ℕ) := by
    have h1 : (perrin n : ℝ) < (10 : ℝ) ^ (2 * l + m) := by exact_mod_cast hup_nat
    have h2 : (10 : ℝ) ^ (2 * l + m) ≤ (10 : ℝ) ^ (72 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) hdig
    linarith
  have hpow_lt : plasticAlpha ^ (n - 2) < (10 : ℝ) ^ (72 : ℕ) := lt_of_le_of_lt hlow hup
  have hlog_lt := Real.log_lt_log (pow_pos plasticAlpha_pos (n - 2)) hpow_lt
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  norm_num at hlog_lt
  have hlogα := log_plasticAlpha_bounds.1
  have hlog10 := log_10_bounds.2
  have hn2 : (699 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 699 ≤ n - 2)
  have h1 : (699 : ℝ) * 0.2811 < ((n - 2 : ℕ) : ℝ) * Real.log plasticAlpha := by nlinarith
  have h2 : (72 : ℝ) * Real.log 10 < 72 * 2.3026 := by linarith
  norm_num at h1 h2
  linarith

end

end Papers.arxiv_2408_10712
