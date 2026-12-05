module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Ali, Mohamad Nazri Bin Husin,
   Muhammad Faisal Nadeem, "Extremal Values of the Atom-Bond Connectivity Index for Trees with
   Given Roman Domination Numbers", arXiv:2411.11850 (v1), https://arxiv.org/abs/2411.11850.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11850.CalculusLemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Bounds `fMin` / `fMax` and Inductive Margin Inequalities

This module defines the extremal atom-bond connectivity ($ABC$) bound functions
$f_{\min}(n, \gamma)$ and $f_{\max}(n, \gamma)$ from Ali, Husin, and Nadeem (`arXiv:2411.11850v1`),
establishes their order-decrement step identities, and proves all real-analytic inductive margin
inequalities needed in Section 3 for the lower-bound and upper-bound tree inductions.

## Main declarations

- **Extremal bound functions and step differences**: `fMin`, `fMin_def`, `fMax`, `fMax_def`,
  `fMin_sub_step_eq`, `fMin_sub_step`, `fMin_sub_step_shift`, `fMax_sub_step_one`,
  `fMax_sub_step_one_shift`, `fMax_sub_step_two`, `fMax_sub_step_two_shift`.
- **Lower-bound inductive margins**: `xi_sub_three_quarters_pos`, `case21_true_margin_pos`,
  `case21_margin_pos`, `case221_margin_pos`, `case222_margin_pos`, `case23_margin_pos`, and
  `star_abc_gt_fMin`.
- **Upper-bound inductive margins**: `them3_case2_margin_neg`, `them3_case2_double_step_neg`,
  `them3_case2_general_neg`, `them3_case2_double_general_neg`, and
  `sum_edgeShift_lt_of_leaf_and_nonleaf`.
-/

public section

namespace Papers.arxiv_2411_11850

/-! ### Private algebraic and square-root helpers -/

private lemma rat_lt_sqrt {q x : ℝ} (hq : 0 ≤ q) (h : q ^ 2 < x) : q < Real.sqrt x := by
  rw [← Real.sqrt_sq hq]
  exact Real.sqrt_lt_sqrt (sq_nonneg q) h

private lemma sqrt_lt_rat {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (h : x < q ^ 2) :
    Real.sqrt x < q := by
  rw [← Real.sqrt_sq hq]
  exact Real.sqrt_lt_sqrt hx h

private lemma one_lt_sqrt_of_one_lt {x : ℝ} (hx : 1 < x) : 1 < Real.sqrt x := by
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt x := Real.sqrt_lt_sqrt zero_le_one hx

private lemma one_le_sqrt_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.sqrt x := by
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

private lemma inv_sqrt_lt_of_gt {x q : ℝ} (hq : 0 < q) (h : q < Real.sqrt x) :
    (Real.sqrt x)⁻¹ < q⁻¹ := by
  simpa only [one_div] using one_div_lt_one_div_of_lt hq h

private lemma inv_sqrt_gt_of_lt {x q : ℝ} (hx : 0 < x) (h : Real.sqrt x < q) :
    q⁻¹ < (Real.sqrt x)⁻¹ := by
  simpa only [one_div] using one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hx) h

private lemma sqrt_sub_sqrt_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsum : Real.sqrt x + Real.sqrt y ≠ 0) :
    Real.sqrt x - Real.sqrt y = (x - y) / (Real.sqrt x + Real.sqrt y) := by
  rw [eq_div_iff hsum]
  have hdiff : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) =
      Real.sqrt x ^ 2 - Real.sqrt y ^ 2 := by ring
  rw [hdiff, Real.sq_sqrt hx, Real.sq_sqrt hy]

/-! ### Extremal bound definitions and step-difference lemmas -/

/-- Lower-bound extremal function $f_{\min}(n, \gamma)$ for trees of order $n$ and Roman
domination number $\gamma$:
$$f_{\min}(n, \gamma) = \frac{n - 1}{\sqrt{2}} + \lceil 2n / 3 \rceil \left(\frac{3}{4} -
\frac{1}{\sqrt{2}}\right) + \gamma \left(\frac{1}{\sqrt{2}} - \frac{3}{4}\right).$$ -/
@[expose] noncomputable def fMin (n : ℕ) (γ : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * ((n : ℝ) - 1) +
    (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) * (3 / 4 - 1 / Real.sqrt 2) +
    γ * (1 / Real.sqrt 2 - 3 / 4)

/-- Definitional formula for `fMin`. -/
theorem fMin_def (n : ℕ) (γ : ℝ) :
    fMin n γ =
      (1 / Real.sqrt 2) * ((n : ℝ) - 1) +
        (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) * (3 / 4 - 1 / Real.sqrt 2) +
        γ * (1 / Real.sqrt 2 - 3 / 4) := rfl

/-- Upper-bound extremal function $f_{\max}(n, \gamma)$ for trees of order $n$ and Roman
domination number $\gamma$:
$$f_{\max}(n, \gamma) = \sqrt{n - \gamma + 1}\sqrt{n - \gamma} -
(\gamma - 2)\left(\frac{1}{2} - \frac{3}{\sqrt{5}}\right).$$ -/
@[expose] noncomputable def fMax (n : ℕ) (γ : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) - γ + 1) * Real.sqrt ((n : ℝ) - γ) -
    (γ - 2) * (1 / 2 - 3 / Real.sqrt 5)

/-- Definitional formula for `fMax`. -/
theorem fMax_def (n : ℕ) (γ : ℝ) :
    fMax n γ =
      Real.sqrt ((n : ℝ) - γ + 1) * Real.sqrt ((n : ℝ) - γ) -
        (γ - 2) * (1 / 2 - 3 / Real.sqrt 5) := rfl

/-- Exact order-decrement identity for `fMin` at fixed $\gamma$ and $n \ge 1$. -/
theorem fMin_sub_step_eq {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) :
    fMin (n - 1) γ - fMin n γ =
      -1 / Real.sqrt 2 +
        ((⌈(2 * ((n - 1 : ℕ) : ℝ)) / 3⌉ : ℝ) - (⌈(2 * (n : ℝ)) / 3⌉ : ℝ)) *
          (3 / 4 - 1 / Real.sqrt 2) := by
  rw [fMin_def, fMin_def, Nat.cast_sub hn, Nat.cast_one]
  ring

/-- Two-sided step bounds $-3/4 \le f_{\min}(n - 1, \gamma) - f_{\min}(n, \gamma) \le -1/\sqrt{2}$
for $n \ge 1$. -/
theorem fMin_sub_step {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) :
    -3 / 4 ≤ fMin (n - 1) γ - fMin n γ ∧
      fMin (n - 1) γ - fMin n γ ≤ -1 / Real.sqrt 2 := by
  rw [fMin_sub_step_eq hn γ]
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := rat_lt_sqrt (by norm_num) (by norm_num)
  have hinv2 := inv_sqrt_lt_of_gt (by norm_num) hs2_lo
  norm_num at hinv2
  have hcoeff : 0 < 3 / 4 - 1 / Real.sqrt 2 := by
    simp only [one_div]
    linarith
  have hceil_le : (⌈(2 * ((n - 1 : ℕ) : ℝ)) / 3⌉ : ℝ) ≤ (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) := by
    exact_mod_cast Int.ceil_mono (by gcongr; omega)
  have hle_ceil : (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) - 1 ≤ (⌈(2 * ((n - 1 : ℕ) : ℝ)) / 3⌉ : ℝ) := by
    have h1 : ⌈(2 * (n : ℝ)) / 3⌉ - 1 ≤ ⌈(2 * ((n - 1 : ℕ) : ℝ)) / 3⌉ := by
      rw [sub_le_iff_le_add, Int.ceil_le]
      push_cast
      rw [Nat.cast_sub hn, Nat.cast_one]
      have hge := Int.le_ceil ((2 * ((n : ℝ) - 1)) / 3)
      linarith
    exact_mod_cast h1
  constructor
  · have hmul : -(3 / 4 - 1 / Real.sqrt 2) ≤
        ((⌈(2 * ((n - 1 : ℕ) : ℝ)) / 3⌉ : ℝ) - (⌈(2 * (n : ℝ)) / 3⌉ : ℝ)) *
          (3 / 4 - 1 / Real.sqrt 2) := by
      nlinarith only [hle_ceil, hcoeff]
    have hid : -1 / Real.sqrt 2 + -(3 / 4 - 1 / Real.sqrt 2) = -3 / 4 := by ring
    linarith
  · have hmul : ((⌈(2 * ((n - 1 : ℕ) : ℝ)) / 3⌉ : ℝ) - (⌈(2 * (n : ℝ)) / 3⌉ : ℝ)) *
        (3 / 4 - 1 / Real.sqrt 2) ≤ 0 := by
      nlinarith only [hceil_le, hcoeff]
    linarith

/-- Two-sided step bounds when both $n$ and $\gamma$ decrease by $1$ ($n \ge 1$):
$-1/\sqrt{2} \le f_{\min}(n - 1, \gamma - 1) - f_{\min}(n, \gamma) \le 3/4 - 2/\sqrt{2}$. -/
theorem fMin_sub_step_shift {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) :
    -1 / Real.sqrt 2 ≤ fMin (n - 1) (γ - 1) - fMin n γ ∧
      fMin (n - 1) (γ - 1) - fMin n γ ≤ 3 / 4 - 2 / Real.sqrt 2 := by
  have hrel : fMin (n - 1) (γ - 1) - fMin n γ =
      (fMin (n - 1) γ - fMin n γ) + (3 / 4 - 1 / Real.sqrt 2) := by
    rw [fMin_def, fMin_def, fMin_def]
    ring
  rw [hrel]
  rcases fMin_sub_step hn γ with ⟨hlo, hhi⟩
  have hid1 : -3 / 4 + (3 / 4 - 1 / Real.sqrt 2) = -1 / Real.sqrt 2 := by ring
  have hid2 : -1 / Real.sqrt 2 + (3 / 4 - 1 / Real.sqrt 2) = 3 / 4 - 2 / Real.sqrt 2 := by ring
  constructor <;> linarith

/-- Single-step order decrement identity for `fMax` at fixed $\gamma$ ($n \ge 1$):
$f_{\max}(n - 1, \gamma) - f_{\max}(n, \gamma) = p_\gamma(n)$. -/
theorem fMax_sub_step_one {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) :
    fMax (n - 1) γ - fMax n γ = maxStepOne n γ := by
  rw [fMax_def, fMax_def, maxStepOne_def, Nat.cast_sub hn, Nat.cast_one]
  have h1 : (n : ℝ) - 1 - γ + 1 = (n : ℝ) - γ := by ring
  have h2 : (n : ℝ) - 1 - γ = (n : ℝ) - γ - 1 := by ring
  rw [h1, h2]
  ring

/-- Single-step simultaneous decrement identity for `fMax` ($n \ge 1$):
$f_{\max}(n - 1, \gamma - 1) - f_{\max}(n, \gamma) = \frac{1}{2} - \frac{3}{\sqrt{5}}$. -/
theorem fMax_sub_step_one_shift {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) :
    fMax (n - 1) (γ - 1) - fMax n γ = 1 / 2 - 3 / Real.sqrt 5 := by
  rw [fMax_def, fMax_def, Nat.cast_sub hn, Nat.cast_one]
  have h1 : (n : ℝ) - 1 - (γ - 1) + 1 = (n : ℝ) - γ + 1 := by ring
  have h2 : (n : ℝ) - 1 - (γ - 1) = (n : ℝ) - γ := by ring
  rw [h1, h2]
  ring

/-- Two-step order decrement identity for `fMax` at fixed $\gamma$ ($n \ge 2$):
$f_{\max}(n - 2, \gamma) - f_{\max}(n, \gamma) = m_\gamma(n)$. -/
theorem fMax_sub_step_two {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    fMax (n - 2) γ - fMax n γ = maxStepTwo n γ := by
  rw [fMax_def, fMax_def, maxStepTwo_def, Nat.cast_sub hn, Nat.cast_two]
  have h1 : (n : ℝ) - 2 - γ + 1 = (n : ℝ) - γ - 1 := by ring
  have h2 : (n : ℝ) - 2 - γ = (n : ℝ) - γ - 2 := by ring
  rw [h1, h2]
  ring

/-- Two-step simultaneous decrement identity for `fMax` ($n \ge 2$):
$$f_{\max}(n - 2, \gamma - 2) - f_{\max}(n, \gamma) =
2\left(\frac{1}{2} - \frac{3}{\sqrt{5}}\right).$$ -/
theorem fMax_sub_step_two_shift {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    fMax (n - 2) (γ - 2) - fMax n γ = 2 * (1 / 2 - 3 / Real.sqrt 5) := by
  rw [fMax_def, fMax_def, Nat.cast_sub hn, Nat.cast_two]
  have h1 : (n : ℝ) - 2 - (γ - 2) + 1 = (n : ℝ) - γ + 1 := by ring
  have h2 : (n : ℝ) - 2 - (γ - 2) = (n : ℝ) - γ := by ring
  rw [h1, h2]
  ring

/-! ### Section 3 Lower-Bound Inductive Margin Inequalities -/

/-- Basic leaf-deletion margin $\Xi(a, b) - \frac{3}{4} > 0$ for $a \ge 3$ and $b \ge 2$. -/
theorem xi_sub_three_quarters_pos {a b : ℝ} (ha : 3 ≤ a) (hb : 2 ≤ b) :
    0 < xiFunc a b - 3 / 4 := by
  have hlt := lem3_gt ha hb
  have hq : (3 / 4 : ℝ) < Real.sqrt 5 / (2 * Real.sqrt 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hposL : 0 ≤ 3 * (2 * Real.sqrt 2) := by positivity
    have hposR : 0 ≤ 4 * Real.sqrt 5 := by positivity
    suffices hsq : (3 * (2 * Real.sqrt 2)) ^ 2 < (4 * Real.sqrt 5) ^ 2 by
      nlinarith only [hposL, hposR, hsq]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

private lemma sub_two_div_sqrt_mono {k m : ℝ} (hk : 0 < k) (hkm : k ≤ m) :
    (k - 2) / Real.sqrt k ≤ (m - 2) / Real.sqrt m := by
  have hm : 0 < m := by linarith
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hk) (Real.sqrt_pos.mpr hm)]
  have hsm_gt : Real.sqrt k ≤ Real.sqrt m := Real.sqrt_le_sqrt hkm
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h1 :
      (k - 2) * Real.sqrt m = Real.sqrt k * (Real.sqrt k * Real.sqrt m) - 2 * Real.sqrt m := by
    calc
      (k - 2) * Real.sqrt m = (Real.sqrt k * Real.sqrt k - 2) * Real.sqrt m := by
        rw [Real.mul_self_sqrt hk.le]
      _ = Real.sqrt k * (Real.sqrt k * Real.sqrt m) - 2 * Real.sqrt m := by ring
  have h2 :
      (m - 2) * Real.sqrt k = Real.sqrt m * (Real.sqrt m * Real.sqrt k) - 2 * Real.sqrt k := by
    calc
      (m - 2) * Real.sqrt k = (Real.sqrt m * Real.sqrt m - 2) * Real.sqrt k := by
        rw [Real.mul_self_sqrt hm.le]
      _ = Real.sqrt m * (Real.sqrt m * Real.sqrt k) - 2 * Real.sqrt k := by ring
  have h3 : Real.sqrt k * (Real.sqrt k * Real.sqrt m) ≤
      Real.sqrt m * (Real.sqrt m * Real.sqrt k) := by
    calc
      Real.sqrt k * (Real.sqrt k * Real.sqrt m) =
          Real.sqrt k * (Real.sqrt k * Real.sqrt m) := rfl
      _ ≤ Real.sqrt m * (Real.sqrt k * Real.sqrt m) :=
          mul_le_mul_of_nonneg_right hsm_gt (mul_nonneg hsk_pos.le hsm_pos.le)
      _ = Real.sqrt m * (Real.sqrt m * Real.sqrt k) := by ring
  linarith

private lemma case21_second_term_bound {m k : ℝ} (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k ≤ m) :
    -1 / (m * Real.sqrt m) ≤
      (1 / Real.sqrt k) * (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 4) / (m - 2))) := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have hk0 : 0 < k := by linarith
  have hq1 : 1 < (m + k - 2) / m := by rw [one_lt_div hm0]; linarith
  have hq2 : 1 < (m + k - 4) / (m - 2) := by rw [one_lt_div hm2]; linarith
  have hs1 : 1 < Real.sqrt ((m + k - 2) / m) := one_lt_sqrt_of_one_lt hq1
  have hs2 : 1 < Real.sqrt ((m + k - 4) / (m - 2)) := one_lt_sqrt_of_one_lt hq2
  have hsum_gt : 2 < Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)) := by
    linarith
  rw [sqrt_sub_sqrt_eq (by linarith) (by linarith) (by linarith)]
  have hnum : (m + k - 2) / m - (m + k - 4) / (m - 2) = -2 * (k - 2) / (m * (m - 2)) := by
    field_simp [hm0.ne', hm2.ne']
    ring
  rw [hnum]
  have hrewrite :
      1 / Real.sqrt k * (-2 * (k - 2) / (m * (m - 2)) /
        (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)))) =
      -((k - 2) / Real.sqrt k *
        (2 / (m * (m - 2) *
          (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)))))) := by
    field_simp [(Real.sqrt_pos.mpr hk0).ne', hm0.ne', hm2.ne',
      (show Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)) ≠ 0 by linarith)]
  rw [hrewrite, neg_div, neg_le_neg_iff]
  have hfrac_le :
      2 / (m * (m - 2) *
        (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)))) ≤
      1 / (m * (m - 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos : 0 < m * (m - 2) := mul_pos hm0 hm2
    nlinarith only [hsum_gt, hpos]
  calc
    (k - 2) / Real.sqrt k *
        (2 / (m * (m - 2) *
          (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2))))) ≤
      (m - 2) / Real.sqrt m * (1 / (m * (m - 2))) :=
      mul_le_mul (sub_two_div_sqrt_mono hk0 hkm) hfrac_le (by positivity) (by positivity)
    _ = 1 / (m * Real.sqrt m) := by
      field_simp [hm0.ne', hm2.ne', (Real.sqrt_pos.mpr hm0).ne']

/-- Corrected Section 3 Case 2.1 margin (substituting the true bound $b_\alpha \le 2$ so the
neighbor sum is nonnegative) for all $m \ge 4$ and $3 \le k \le m$. -/
theorem case21_true_margin_pos {m k : ℝ} (hm : 4 ≤ m) (hk : 3 ≤ k) (hkm : k ≤ m) :
    0 < (1 / Real.sqrt k) *
          (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 4) / (m - 2))) +
        Real.sqrt ((m - 1) / m) - 3 / 4 := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have hk0 : 0 < k := by linarith
  have h3 : Real.sqrt 3 / 2 ≤ Real.sqrt ((m - 1) / m) := by
    have : Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
      rw [Real.sqrt_div' 3 (by norm_num)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    rw [this]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by norm_num) hm0]
    linarith
  have hs3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := rat_lt_sqrt (by norm_num) (by norm_num)
  by_cases hm5 : m < 5
  · -- Tighter sum bound for $4 \le m < 5$
    have hq1 : 6 / 5 ≤ (m + k - 2) / m := by
      rw [div_le_div_iff₀ (by norm_num) hm0]; linarith
    have hq2 : 4 / 3 ≤ (m + k - 4) / (m - 2) := by
      rw [div_le_div_iff₀ (by norm_num) hm2]; linarith
    have hs1 : (109 / 100 : ℝ) ≤ Real.sqrt ((m + k - 2) / m) :=
      (rat_lt_sqrt (by norm_num) (by norm_num)).le.trans (Real.sqrt_le_sqrt hq1)
    have hs2 : (115 / 100 : ℝ) ≤ Real.sqrt ((m + k - 4) / (m - 2)) :=
      (rat_lt_sqrt (by norm_num) (by norm_num)).le.trans (Real.sqrt_le_sqrt hq2)
    have hsum_gt : (224 / 100 : ℝ) ≤
        Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)) := by linarith
    have hm_sq : 8 ≤ m * Real.sqrt m := by
      have hsm : 2 ≤ Real.sqrt m := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith only [hm, hsm]
    have h2_tight : -(25 / 224 : ℝ) ≤
        (1 / Real.sqrt k) *
          (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 4) / (m - 2))) := by
      rw [sqrt_sub_sqrt_eq (by positivity) (by positivity) (by linarith)]
      have hnum : (m + k - 2) / m - (m + k - 4) / (m - 2) = -2 * (k - 2) / (m * (m - 2)) := by
        field_simp [hm0.ne', hm2.ne']; ring
      rw [hnum]
      have hrew :
          1 / Real.sqrt k * (-2 * (k - 2) / (m * (m - 2)) /
            (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)))) =
          -((k - 2) / Real.sqrt k *
            (2 / (m * (m - 2) *
              (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)))))) := by
        field_simp [(Real.sqrt_pos.mpr hk0).ne', hm0.ne', hm2.ne',
          (show Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)) ≠ 0 by linarith)]
      rw [hrew]
      have hle_prod :
          (k - 2) / Real.sqrt k *
            (2 / (m * (m - 2) *
              (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2))))) ≤
          (m - 2) / Real.sqrt m * (2 / (m * (m - 2) * (224 / 100))) := by
        refine mul_le_mul (sub_two_div_sqrt_mono hk0 hkm) ?_ (by positivity) (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos : 0 < m * (m - 2) := mul_pos hm0 hm2
        nlinarith only [hsum_gt, hpos]
      have heval : (m - 2) / Real.sqrt m * (2 / (m * (m - 2) * (224 / 100))) =
          25 / (28 * (m * Real.sqrt m)) := by
        field_simp [hm0.ne', hm2.ne', (Real.sqrt_pos.mpr hm0).ne']
        ring
      have hbound : 25 / (28 * (m * Real.sqrt m)) ≤ 25 / 224 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hm_sq]
      linarith
    linarith
  · push Not at hm5
    have h2 := case21_second_term_bound (by linarith) hk hkm
    have hm_sq : 10 ≤ m * Real.sqrt m := by
      have hsm : 2 ≤ Real.sqrt m := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith only [hm5, hsm]
    have h2' : (-1 / 10 : ℝ) ≤ -1 / (m * Real.sqrt m) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by norm_num) hm_sq
    linarith

/-- Section 3 Case 2.1 printed margin for $m \ge 5$ and $3 \le k \le m$. -/
theorem case21_margin_pos {m k : ℝ} (hm : 5 ≤ m) (hk : 3 ≤ k) (hkm : k ≤ m) :
    0 < ((m - 3 : ℝ) / Real.sqrt 3) *
          (Real.sqrt ((m + 1) / m) - Real.sqrt ((m - 1) / (m - 2))) +
        (1 / Real.sqrt k) *
          (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 4) / (m - 2))) +
        Real.sqrt ((m - 1) / m) - 3 / 4 := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have hk0 : 0 < k := by linarith
  have hq1 : 1 < (m + 1) / m := by rw [one_lt_div hm0]; linarith
  have hq2 : 1 < (m - 1) / (m - 2) := by rw [one_lt_div hm2]; linarith
  have hs1 : 1 < Real.sqrt ((m + 1) / m) := one_lt_sqrt_of_one_lt hq1
  have hs2 : 1 < Real.sqrt ((m - 1) / (m - 2)) := one_lt_sqrt_of_one_lt hq2
  have hs3_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := rat_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := rat_lt_sqrt (by norm_num) (by norm_num)
  have hs5_hi : Real.sqrt 5 < 2237 / 1000 :=
    sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hterm1_id :
      ((m - 3 : ℝ) / Real.sqrt 3) *
        (Real.sqrt ((m + 1) / m) - Real.sqrt ((m - 1) / (m - 2))) =
      -((m - 3) / (m * (m - 2)) *
        (2 / (Real.sqrt 3 * (Real.sqrt ((m + 1) / m) + Real.sqrt ((m - 1) / (m - 2)))))) := by
    rw [sqrt_sub_sqrt_eq (by linarith) (by linarith) (by linarith)]
    have hnum : (m + 1) / m - (m - 1) / (m - 2) = -2 / (m * (m - 2)) := by
      field_simp [hm0.ne', hm2.ne']; ring
    rw [hnum]
    field_simp [(Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)).ne', hm0.ne', hm2.ne',
      (show Real.sqrt ((m + 1) / m) + Real.sqrt ((m - 1) / (m - 2)) ≠ 0 by linarith)]
  have hterm2_id :
      (1 / Real.sqrt k) *
        (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 4) / (m - 2))) =
      -((k - 2) / Real.sqrt k *
        (2 / (m * (m - 2) *
          (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)))))) := by
    have hq3 : 1 < (m + k - 2) / m := by rw [one_lt_div hm0]; linarith
    have hq4 : 1 < (m + k - 4) / (m - 2) := by rw [one_lt_div hm2]; linarith
    have hs3 : 1 < Real.sqrt ((m + k - 2) / m) := one_lt_sqrt_of_one_lt hq3
    have hs4 : 1 < Real.sqrt ((m + k - 4) / (m - 2)) := one_lt_sqrt_of_one_lt hq4
    rw [sqrt_sub_sqrt_eq (by linarith) (by linarith) (by linarith)]
    have hnum : (m + k - 2) / m - (m + k - 4) / (m - 2) = -2 * (k - 2) / (m * (m - 2)) := by
      field_simp [hm0.ne', hm2.ne']; ring
    rw [hnum]
    field_simp [(Real.sqrt_pos.mpr hk0).ne', hm0.ne', hm2.ne',
      (show Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)) ≠ 0 by linarith)]
  by_cases hm6 : m < 6
  · -- Interval $5 \le m < 6$
    have hsum1 : (2198 / 1000 : ℝ) ≤
        Real.sqrt ((m + 1) / m) + Real.sqrt ((m - 1) / (m - 2)) := by
      have ha : (108 / 100 : ℝ) ≤ Real.sqrt ((m + 1) / m) :=
        (rat_lt_sqrt (x := (m + 1) / m) (by norm_num) (by
          rw [lt_div_iff₀ hm0]; linarith)).le
      have hb : (1118 / 1000 : ℝ) ≤ Real.sqrt ((m - 1) / (m - 2)) :=
        (rat_lt_sqrt (x := (m - 1) / (m - 2)) (by norm_num) (by
          rw [lt_div_iff₀ hm2]; linarith)).le
      linarith
    have hrat1 : (m - 3) / (m * (m - 2)) ≤ 2 / 15 := by
      rw [div_le_div_iff₀ (mul_pos hm0 hm2) (by norm_num)]
      have hsq : 0 ≤ (m - 5) ^ 2 := sq_nonneg (m - 5)
      nlinarith only [hm, hsq]
    have ht1 : -(702 / 10000 : ℝ) ≤
        ((m - 3 : ℝ) / Real.sqrt 3) *
          (Real.sqrt ((m + 1) / m) - Real.sqrt ((m - 1) / (m - 2))) := by
      rw [hterm1_id]
      have hprod : (m - 3) / (m * (m - 2)) *
          (2 / (Real.sqrt 3 * (Real.sqrt ((m + 1) / m) + Real.sqrt ((m - 1) / (m - 2))))) ≤
          (2 / 15) * (2 / ((1732 / 1000) * (2198 / 1000))) := by
        refine mul_le_mul hrat1 ?_ (by positivity) (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hs3_lo, hsum1]
      linarith
    have ht3 : (8944 / 10000 : ℝ) ≤ Real.sqrt ((m - 1) / m) := by
      refine (rat_lt_sqrt (x := (m - 1) / m) (by norm_num) (by
        rw [lt_div_iff₀ hm0]; linarith)).le
    by_cases hk4 : k ≤ 4
    · have hsum2 : (219 / 100 : ℝ) ≤
          Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)) := by
        have ha : (108 / 100 : ℝ) ≤ Real.sqrt ((m + k - 2) / m) :=
          (rat_lt_sqrt (x := (m + k - 2) / m) (by norm_num) (by
            rw [lt_div_iff₀ hm0]; norm_num; linarith)).le
        have hb : (111 / 100 : ℝ) ≤ Real.sqrt ((m + k - 4) / (m - 2)) :=
          (rat_lt_sqrt (x := (m + k - 4) / (m - 2)) (by norm_num) (by
            rw [lt_div_iff₀ hm2]; norm_num; linarith)).le
        linarith
      have hk_bound : (k - 2) / Real.sqrt k ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr hk0)]
        have hsq : (k - 2) ^ 2 ≤ k := by nlinarith only [hk, hk4]
        calc
          k - 2 ≤ Real.sqrt ((k - 2) ^ 2) := (Real.sqrt_sq (by linarith)).ge
          _ ≤ Real.sqrt k := Real.sqrt_le_sqrt hsq
      have ht2 : -(65 / 1000 : ℝ) ≤
          (1 / Real.sqrt k) *
            (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 4) / (m - 2))) := by
        rw [hterm2_id]
        have hprod : (k - 2) / Real.sqrt k *
            (2 / (m * (m - 2) *
              (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2))))) ≤
            1 * (2 / (15 * (219 / 100))) := by
          refine mul_le_mul hk_bound ?_ (by positivity) zero_le_one
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 15 ≤ m * (m - 2) := by nlinarith only [hm]
          nlinarith only [h1, hsum2]
        linarith
      linarith
    · push Not at hk4
      by_cases hm52 : m < 26 / 5
      · have hsum2 : (244 / 100 : ℝ) ≤
            Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)) := by
          have ha : (117 / 100 : ℝ) ≤ Real.sqrt ((m + k - 2) / m) :=
            (rat_lt_sqrt (x := (m + k - 2) / m) (by norm_num) (by
              rw [lt_div_iff₀ hm0]; norm_num; linarith)).le
          have hb : (127 / 100 : ℝ) ≤ Real.sqrt ((m + k - 4) / (m - 2)) :=
            (rat_lt_sqrt (x := (m + k - 4) / (m - 2)) (by norm_num) (by
              rw [lt_div_iff₀ hm2]; norm_num; linarith)).le
          linarith
        have ht2 : -(735 / 10000 : ℝ) ≤
            (1 / Real.sqrt k) *
              (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 4) / (m - 2))) := by
          rw [hterm2_id]
          have hprod : (k - 2) / Real.sqrt k *
              (2 / (m * (m - 2) *
                (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2))))) ≤
              (m - 2) / Real.sqrt m * (2 / (m * (m - 2) * (244 / 100))) := by
            refine mul_le_mul (sub_two_div_sqrt_mono hk0 hkm) ?_ (by positivity) (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hpos : 0 < m * (m - 2) := mul_pos hm0 hm2
            nlinarith only [hsum2, hpos]
          have heval : (m - 2) / Real.sqrt m * (2 / (m * (m - 2) * (244 / 100))) =
              200 / (244 * (m * Real.sqrt m)) := by
            field_simp [hm0.ne', hm2.ne', (Real.sqrt_pos.mpr hm0).ne']
            ring
          have hms : 5 * Real.sqrt 5 ≤ m * Real.sqrt m :=
            mul_le_mul hm (Real.sqrt_le_sqrt hm) (by positivity) (by positivity)
          have hbound : 200 / (244 * (m * Real.sqrt m)) ≤ 735 / 10000 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hms, hs5_lo]
          linarith
        linarith
      · push Not at hm52
        have hsum2 : (237 / 100 : ℝ) ≤
            Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2)) := by
          have ha : (115 / 100 : ℝ) ≤ Real.sqrt ((m + k - 2) / m) :=
            (rat_lt_sqrt (x := (m + k - 2) / m) (by norm_num) (by
              rw [lt_div_iff₀ hm0]; norm_num; linarith)).le
          have hb : (122 / 100 : ℝ) ≤ Real.sqrt ((m + k - 4) / (m - 2)) :=
            (rat_lt_sqrt (x := (m + k - 4) / (m - 2)) (by norm_num) (by
              rw [lt_div_iff₀ hm2]; norm_num; linarith)).le
          linarith
        have ht2 : -(720 / 10000 : ℝ) ≤
            (1 / Real.sqrt k) *
              (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 4) / (m - 2))) := by
          rw [hterm2_id]
          have hprod : (k - 2) / Real.sqrt k *
              (2 / (m * (m - 2) *
                (Real.sqrt ((m + k - 2) / m) + Real.sqrt ((m + k - 4) / (m - 2))))) ≤
              (m - 2) / Real.sqrt m * (2 / (m * (m - 2) * (237 / 100))) := by
            refine mul_le_mul (sub_two_div_sqrt_mono hk0 hkm) ?_ (by positivity) (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hpos : 0 < m * (m - 2) := mul_pos hm0 hm2
            nlinarith only [hsum2, hpos]
          have heval : (m - 2) / Real.sqrt m * (2 / (m * (m - 2) * (237 / 100))) =
              200 / (237 * (m * Real.sqrt m)) := by
            field_simp [hm0.ne', hm2.ne', (Real.sqrt_pos.mpr hm0).ne']
            ring
          have hsm_lo : (228 / 100 : ℝ) ≤ Real.sqrt m :=
            (rat_lt_sqrt (x := m) (by norm_num) (by norm_num; linarith)).le
          have hms : (26 / 5) * (228 / 100 : ℝ) ≤ m * Real.sqrt m := by
            nlinarith only [hm52, hsm_lo]
          have hbound : 200 / (237 * (m * Real.sqrt m)) ≤ 720 / 10000 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
        linarith
  · push Not at hm6
    by_cases hm7 : m < 7
    · -- Interval $6 \le m < 7$
      have hsum1 : (214 / 100 : ℝ) ≤
          Real.sqrt ((m + 1) / m) + Real.sqrt ((m - 1) / (m - 2)) := by
        have ha : (106 / 100 : ℝ) ≤ Real.sqrt ((m + 1) / m) :=
          (rat_lt_sqrt (x := (m + 1) / m) (by norm_num) (by
            rw [lt_div_iff₀ hm0]; linarith)).le
        have hb : (108 / 100 : ℝ) ≤ Real.sqrt ((m - 1) / (m - 2)) :=
          (rat_lt_sqrt (x := (m - 1) / (m - 2)) (by norm_num) (by
            rw [lt_div_iff₀ hm2]; linarith)).le
        linarith
      have hrat1 : (m - 3) / (m * (m - 2)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (mul_pos hm0 hm2) (by norm_num)]
        have hsq : 0 ≤ (m - 6) ^ 2 := sq_nonneg (m - 6)
        nlinarith only [hm6, hm7, hsq]
      have ht1 : -(68 / 1000 : ℝ) ≤
          ((m - 3 : ℝ) / Real.sqrt 3) *
            (Real.sqrt ((m + 1) / m) - Real.sqrt ((m - 1) / (m - 2))) := by
        rw [hterm1_id]
        have hprod : (m - 3) / (m * (m - 2)) *
            (2 / (Real.sqrt 3 * (Real.sqrt ((m + 1) / m) + Real.sqrt ((m - 1) / (m - 2))))) ≤
            (1 / 8) * (2 / ((1732 / 1000) * (214 / 100))) := by
          refine mul_le_mul hrat1 ?_ (by positivity) (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hs3_lo, hsum1]
        linarith
      have h2 := case21_second_term_bound (by linarith) hk hkm
      have hm_sq : 14 ≤ m * Real.sqrt m := by
        have hsm : (24 / 10 : ℝ) ≤ Real.sqrt m :=
          (rat_lt_sqrt (x := 6) (by norm_num) (by norm_num)).le.trans (Real.sqrt_le_sqrt hm6)
        nlinarith only [hm6, hsm]
      have ht2 : -(1 / 14 : ℝ) ≤
          (1 / Real.sqrt k) *
            (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 4) / (m - 2))) := by
        have : (-1 / 14 : ℝ) ≤ -1 / (m * Real.sqrt m) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact one_div_le_one_div_of_le (by norm_num) hm_sq
        linarith
      have ht3 : (912 / 1000 : ℝ) ≤ Real.sqrt ((m - 1) / m) :=
        (rat_lt_sqrt (x := (m - 1) / m) (by norm_num) (by
          rw [lt_div_iff₀ hm0]; linarith)).le
      linarith
    · -- Interval $m \ge 7$
      push Not at hm7
      have hrat1 : (m - 3) / (m * (m - 2)) ≤ 4 / 35 := by
        rw [div_le_div_iff₀ (mul_pos hm0 hm2) (by norm_num)]
        have hsq : 0 ≤ (m - 7) ^ 2 := sq_nonneg (m - 7)
        nlinarith only [hm7, hsq]
      have ht1 : -(7 / 100 : ℝ) ≤
          ((m - 3 : ℝ) / Real.sqrt 3) *
            (Real.sqrt ((m + 1) / m) - Real.sqrt ((m - 1) / (m - 2))) := by
        rw [hterm1_id]
        have hsum1 : (2 : ℝ) < Real.sqrt ((m + 1) / m) + Real.sqrt ((m - 1) / (m - 2)) := by
          linarith
        have hprod : (m - 3) / (m * (m - 2)) *
            (2 / (Real.sqrt 3 * (Real.sqrt ((m + 1) / m) + Real.sqrt ((m - 1) / (m - 2))))) ≤
            (4 / 35) * (2 / ((1732 / 1000) * 2)) := by
          refine mul_le_mul hrat1 ?_ (by positivity) (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hs3_lo, hsum1]
        linarith
      have h2 := case21_second_term_bound (by linarith) hk hkm
      have hm_sq : 18 ≤ m * Real.sqrt m := by
        have hsm : (26 / 10 : ℝ) ≤ Real.sqrt m :=
          (rat_lt_sqrt (x := 7) (by norm_num) (by norm_num)).le.trans (Real.sqrt_le_sqrt hm7)
        nlinarith only [hm7, hsm]
      have ht2 : -(1 / 18 : ℝ) ≤
          (1 / Real.sqrt k) *
            (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 4) / (m - 2))) := by
        have : (-1 / 18 : ℝ) ≤ -1 / (m * Real.sqrt m) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact one_div_le_one_div_of_le (by norm_num) hm_sq
        linarith
      have ht3 : (925 / 1000 : ℝ) ≤ Real.sqrt ((m - 1) / m) :=
        (rat_lt_sqrt (x := (m - 1) / m) (by norm_num) (by
          rw [lt_div_iff₀ hm0]; linarith)).le
      linarith

/-- Section 3 Case 2.2.1 margin for $1 \le k \le 4$. -/
theorem case221_margin_pos {k : ℝ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    0 < Real.sqrt ((k + 1) / (3 * k)) + Real.sqrt (2 / 3) - Real.sqrt 2 -
        (3 / 4 - 1 / Real.sqrt 2) := by
  have hk0 : 0 < k := by linarith
  have h1 : Real.sqrt (5 / 12) ≤ Real.sqrt ((k + 1) / (3 * k)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hs512 : (645 / 1000 : ℝ) < Real.sqrt (5 / 12) := rat_lt_sqrt (by norm_num) (by norm_num)
  have hs23 : (816 / 1000 : ℝ) < Real.sqrt (2 / 3) := rat_lt_sqrt (by norm_num) (by norm_num)
  have hs2_hi : Real.sqrt 2 < 1415 / 1000 :=
    sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hinv2 := inv_sqrt_gt_of_lt (by norm_num) hs2_hi
  norm_num at hinv2
  simp only [one_div]
  linarith

/-- Section 3 Case 2.2.2 margin for $k \ge 5$ and $u \ge 2$. -/
theorem case222_margin_pos {k u : ℝ} (hk : 5 ≤ k) (hu : 2 ≤ u) :
    0 < (k - 2) * Real.sqrt ((k + 3) / (5 * k)) -
        (k - 3) * Real.sqrt ((k + 2) / (5 * (k - 1))) +
        Real.sqrt ((k - 1) / k) + Real.sqrt ((k + 1) / (3 * k)) +
        edgeShift u k + 2 / Real.sqrt 2 + Real.sqrt (2 / 3) - 5 / Real.sqrt 2 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hq1 : 1 / 5 < (k + 3) / (5 * k) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hq2 : 1 / 5 < (k + 2) / (5 * (k - 1)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hs1 : 1 / Real.sqrt 5 < Real.sqrt ((k + 3) / (5 * k)) := by
    have h5 : 1 / Real.sqrt 5 = Real.sqrt (1 / 5) := by
      rw [Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
    rw [h5]
    exact Real.sqrt_lt_sqrt (by positivity) hq1
  have hs2 : 1 / Real.sqrt 5 < Real.sqrt ((k + 2) / (5 * (k - 1))) := by
    have h5 : 1 / Real.sqrt 5 = Real.sqrt (1 / 5) := by
      rw [Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
    rw [h5]
    exact Real.sqrt_lt_sqrt (by positivity) hq2
  have hdiff_sqrt :
      Real.sqrt ((k + 2) / (5 * (k - 1))) - Real.sqrt ((k + 3) / (5 * k)) =
      3 / (5 * k * (k - 1) *
        (Real.sqrt ((k + 2) / (5 * (k - 1))) + Real.sqrt ((k + 3) / (5 * k)))) := by
    rw [sqrt_sub_sqrt_eq (by positivity) (by positivity) (by positivity)]
    have hnum : (k + 2) / (5 * (k - 1)) - (k + 3) / (5 * k) = 3 / (5 * k * (k - 1)) := by
      field_simp [hk0.ne', hk1.ne']
      ring
    rw [hnum, div_div]
  have hterm1 :
      7 / (10 * Real.sqrt 5) <
        (k - 2) * Real.sqrt ((k + 3) / (5 * k)) -
          (k - 3) * Real.sqrt ((k + 2) / (5 * (k - 1))) := by
    have hdecomp :
        (k - 2) * Real.sqrt ((k + 3) / (5 * k)) -
          (k - 3) * Real.sqrt ((k + 2) / (5 * (k - 1))) =
        Real.sqrt ((k + 2) / (5 * (k - 1))) -
          (k - 2) * (Real.sqrt ((k + 2) / (5 * (k - 1))) - Real.sqrt ((k + 3) / (5 * k))) := by
      ring
    rw [hdecomp, hdiff_sqrt]
    have hbound :
        (k - 2) * (3 / (5 * k * (k - 1) *
          (Real.sqrt ((k + 2) / (5 * (k - 1))) + Real.sqrt ((k + 3) / (5 * k))))) <
        3 / (10 * Real.sqrt 5) := by
      have hrew :
          (k - 2) * (3 / (5 * k * (k - 1) *
            (Real.sqrt ((k + 2) / (5 * (k - 1))) + Real.sqrt ((k + 3) / (5 * k))))) =
          ((k - 2) / (k - 1)) *
            (3 / (5 * k *
              (Real.sqrt ((k + 2) / (5 * (k - 1))) + Real.sqrt ((k + 3) / (5 * k))))) := by
        field_simp [hk0.ne', hk1.ne',
          (show Real.sqrt ((k + 2) / (5 * (k - 1))) + Real.sqrt ((k + 3) / (5 * k)) ≠ 0 by
            positivity)]
      rw [hrew]
      have hle1 : (k - 2) / (k - 1) < 1 := (div_lt_one hk1).mpr (by linarith)
      have hlt2 :
          3 / (5 * k *
            (Real.sqrt ((k + 2) / (5 * (k - 1))) + Real.sqrt ((k + 3) / (5 * k)))) <
          3 / (10 * Real.sqrt 5) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
        have hsum_gt : 1 / Real.sqrt 5 + 1 / Real.sqrt 5 <
            Real.sqrt ((k + 2) / (5 * (k - 1))) + Real.sqrt ((k + 3) / (5 * k)) := by linarith
        have hsum_nn :
            0 ≤ Real.sqrt ((k + 2) / (5 * (k - 1))) + Real.sqrt ((k + 3) / (5 * k)) := by
          positivity
        have hmul_gt : 5 * (1 / Real.sqrt 5 + 1 / Real.sqrt 5) <
            k * (Real.sqrt ((k + 2) / (5 * (k - 1))) + Real.sqrt ((k + 3) / (5 * k))) := by
          nlinarith only [hk, hsum_gt, hsum_nn]
        have hcancel :
            3 * (10 * Real.sqrt 5) = 15 * (5 * (1 / Real.sqrt 5 + 1 / Real.sqrt 5)) := by
          have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
          field_simp [hs5_pos.ne']
          nlinarith only [hs5]
        have hscaled :
            15 * (5 * (1 / Real.sqrt 5 + 1 / Real.sqrt 5)) <
              3 * (5 * k * (Real.sqrt ((k + 2) / (5 * (k - 1))) +
                Real.sqrt ((k + 3) / (5 * k)))) := by
          linarith
        linarith
      have hposF : 0 < 3 / (5 * k *
          (Real.sqrt ((k + 2) / (5 * (k - 1))) + Real.sqrt ((k + 3) / (5 * k)))) := by positivity
      nlinarith only [hle1, hlt2, hposF]
    have hrem :
        7 / (10 * Real.sqrt 5) = 1 / Real.sqrt 5 - 3 / (10 * Real.sqrt 5) := by ring
    linarith
  have hterm2 : 2 / Real.sqrt 5 ≤ Real.sqrt ((k - 1) / k) := by
    have : 2 / Real.sqrt 5 = Real.sqrt (4 / 5) := by
      rw [Real.sqrt_div' 4 (by norm_num)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    rw [this]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by norm_num) hk0]
    linarith
  have hterm3 : 1 / Real.sqrt 3 < Real.sqrt ((k + 1) / (3 * k)) := by
    have h3 : 1 / Real.sqrt 3 = Real.sqrt (1 / 3) := by
      rw [Real.sqrt_div' 1 (by norm_num), Real.sqrt_one]
    rw [h3]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hterm4 : 1 / Real.sqrt 3 - 1 / Real.sqrt 2 < edgeShift u k :=
    edgeShift_gt_limit (by linarith) hu
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := rat_lt_sqrt (by norm_num) (by norm_num)
  have hs3_hi : Real.sqrt 3 < 1733 / 1000 :=
    sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hs5_hi : Real.sqrt 5 < 2237 / 1000 :=
    sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hs23 : (816 / 1000 : ℝ) < Real.sqrt (2 / 3) := rat_lt_sqrt (by norm_num) (by norm_num)
  have hinv2 := inv_sqrt_lt_of_gt (by norm_num) hs2_lo
  have hinv3 := inv_sqrt_gt_of_lt (by norm_num) hs3_hi
  have hinv5 := inv_sqrt_gt_of_lt (by norm_num) hs5_hi
  norm_num at hinv2 hinv3 hinv5
  have hcomb5 : 7 / (10 * Real.sqrt 5) + 2 / Real.sqrt 5 = (27 / 10) * (Real.sqrt 5)⁻¹ := by ring
  have hcomb2 : 2 / Real.sqrt 2 - 5 / Real.sqrt 2 = -3 * (Real.sqrt 2)⁻¹ := by ring
  simp only [one_div] at hterm3 hterm4
  linarith

/-- Section 3 Case 2.3 margin for $l \ge 3$ and $2 \le k \le l$. -/
theorem case23_margin_pos {l k : ℝ} (hl : 3 ≤ l) (hk : 2 ≤ k) (hkl : k ≤ l) :
    0 < ((l - 3 : ℝ) / Real.sqrt 5) *
          (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) +
        Real.sqrt (1 - 1 / l) +
        (1 / Real.sqrt k) *
          (Real.sqrt ((l + k - 2) / l) - Real.sqrt ((l + k - 3) / (l - 1))) - 3 / 4 := by
  have hl0 : 0 < l := by linarith
  have hl1 : 0 < l - 1 := by linarith
  have hk0 : 0 < k := by linarith
  have hq1 : 1 < (l + 3) / l := by rw [one_lt_div hl0]; linarith
  have hq2 : 1 < (l + 2) / (l - 1) := by rw [one_lt_div hl1]; linarith
  have hs1 : 1 < Real.sqrt ((l + 3) / l) := one_lt_sqrt_of_one_lt hq1
  have hs2 : 1 < Real.sqrt ((l + 2) / (l - 1)) := one_lt_sqrt_of_one_lt hq2
  have hterm1_id :
      ((l - 3 : ℝ) / Real.sqrt 5) *
        (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) =
      -(3 * (l - 3) *
        (1 / (Real.sqrt 5 * l * (l - 1) *
          (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1)))))) := by
    rw [sqrt_sub_sqrt_eq (by positivity) (by positivity) (by linarith)]
    have hnum : (l + 3) / l - (l + 2) / (l - 1) = -3 / (l * (l - 1)) := by
      field_simp [hl0.ne', hl1.ne']; ring
    rw [hnum]
    field_simp [(Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)).ne', hl0.ne', hl1.ne',
      (show Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1)) ≠ 0 by linarith)]
  have hterm3_gen :
      -(l - 2) / (2 * l * Real.sqrt l * (l - 1)) ≤
        (1 / Real.sqrt k) *
          (Real.sqrt ((l + k - 2) / l) - Real.sqrt ((l + k - 3) / (l - 1))) := by
    have hq3 : 1 ≤ (l + k - 2) / l := by rw [one_le_div hl0]; linarith
    have hq4 : 1 ≤ (l + k - 3) / (l - 1) := by rw [one_le_div hl1]; linarith
    have hs3 : 1 ≤ Real.sqrt ((l + k - 2) / l) := one_le_sqrt_of_one_le hq3
    have hs4 : 1 ≤ Real.sqrt ((l + k - 3) / (l - 1)) := one_le_sqrt_of_one_le hq4
    rw [sqrt_sub_sqrt_eq (by positivity) (by positivity) (by linarith)]
    have hnum : (l + k - 2) / l - (l + k - 3) / (l - 1) = -(k - 2) / (l * (l - 1)) := by
      field_simp [hl0.ne', hl1.ne']; ring
    rw [hnum]
    have hrew :
        1 / Real.sqrt k *
          (-(k - 2) / (l * (l - 1)) /
            (Real.sqrt ((l + k - 2) / l) + Real.sqrt ((l + k - 3) / (l - 1)))) =
        -((k - 2) / Real.sqrt k *
          (1 / (l * (l - 1) *
            (Real.sqrt ((l + k - 2) / l) + Real.sqrt ((l + k - 3) / (l - 1)))))) := by
      field_simp [(Real.sqrt_pos.mpr hk0).ne', hl0.ne', hl1.ne',
        (show Real.sqrt ((l + k - 2) / l) + Real.sqrt ((l + k - 3) / (l - 1)) ≠ 0 by linarith)]
    rw [hrew, neg_div, neg_le_neg_iff]
    have hle2 :
        1 / (l * (l - 1) *
          (Real.sqrt ((l + k - 2) / l) + Real.sqrt ((l + k - 3) / (l - 1)))) ≤
        1 / (2 * l * (l - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < l * (l - 1) := mul_pos hl0 hl1
      nlinarith only [hs3, hs4, hpos]
    calc
      (k - 2) / Real.sqrt k *
          (1 / (l * (l - 1) *
            (Real.sqrt ((l + k - 2) / l) + Real.sqrt ((l + k - 3) / (l - 1))))) ≤
        (l - 2) / Real.sqrt l * (1 / (2 * l * (l - 1))) :=
        mul_le_mul (sub_two_div_sqrt_mono hk0 hkl) hle2 (by positivity)
          (div_nonneg (by linarith) (by positivity))
      _ = (l - 2) / (2 * l * Real.sqrt l * (l - 1)) := by
        field_simp [(Real.sqrt_pos.mpr hl0).ne', hl0.ne', hl1.ne']
  have hs3_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := rat_lt_sqrt (by norm_num) (by norm_num)
  have hs5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := rat_lt_sqrt (by norm_num) (by norm_num)
  have hs5_hi : Real.sqrt 5 < 2237 / 1000 :=
    sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hs23 : (816 / 1000 : ℝ) < Real.sqrt (2 / 3) := rat_lt_sqrt (by norm_num) (by norm_num)
  by_cases hl4 : l < 4
  · -- Interval $3 \le l < 4$
    have hsum1 : (273 / 100 : ℝ) ≤
        Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1)) := by
      have ha : (132 / 100 : ℝ) ≤ Real.sqrt ((l + 3) / l) :=
        (rat_lt_sqrt (x := (l + 3) / l) (by norm_num) (by
          rw [lt_div_iff₀ hl0]; linarith)).le
      have hb : (141 / 100 : ℝ) ≤ Real.sqrt ((l + 2) / (l - 1)) :=
        (rat_lt_sqrt (x := (l + 2) / (l - 1)) (by norm_num) (by
          rw [lt_div_iff₀ hl1]; linarith)).le
      linarith
    have hquad : 6 ≤ l * (l - 1) := by nlinarith only [hl, hl1]
    by_cases hl31 : l < 31 / 10
    · have ht1 : -(9 / 1000 : ℝ) ≤
          ((l - 3 : ℝ) / Real.sqrt 5) *
            (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) := by
        rw [hterm1_id]
        have hden : 36 ≤ Real.sqrt 5 * l * (l - 1) *
            (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))) := by
          have h1 : (134 / 10 : ℝ) ≤ Real.sqrt 5 * l * (l - 1) := by
            nlinarith only [hquad, hs5_lo]
          nlinarith only [h1, hsum1]
        have hdiv : 3 * (l - 3) *
            (1 / (Real.sqrt 5 * l * (l - 1) *
              (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))))) ≤ 9 / 1000 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hl, hl31, hden]
        linarith
      have ht2 : (8164 / 10000 : ℝ) ≤ Real.sqrt (1 - 1 / l) :=
        (rat_lt_sqrt (x := 1 - 1 / l) (by norm_num) (by
          have : 1 - 1 / l = (l - 1) / l := by field_simp [hl0.ne']
          rw [this, lt_div_iff₀ hl0]; linarith)).le
      have ht3 : -(l - 2) / (2 * l * Real.sqrt l * (l - 1)) ≥ -54 / 1000 := by
        rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsl : (1732 / 1000 : ℝ) ≤ Real.sqrt l :=
          hs3_lo.le.trans (Real.sqrt_le_sqrt hl)
        have hden : 207 / 10 ≤ 2 * l * Real.sqrt l * (l - 1) := by
          nlinarith only [hquad, hsl]
        nlinarith only [hl, hl31, hden]
      linarith
    · push Not at hl31
      by_cases hl322 : l < 322 / 100
      · have hquad31 : (651 / 100 : ℝ) ≤ l * (l - 1) := by nlinarith only [hl31]
        have ht1 : -(17 / 1000 : ℝ) ≤
            ((l - 3 : ℝ) / Real.sqrt 5) *
              (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) := by
          rw [hterm1_id]
          have hden : 39 ≤ Real.sqrt 5 * l * (l - 1) *
              (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))) := by
            have h1 : (145 / 10 : ℝ) ≤ Real.sqrt 5 * l * (l - 1) := by
              nlinarith only [hquad31, hs5_lo]
            nlinarith only [h1, hsum1]
          have hdiv : 3 * (l - 3) *
              (1 / (Real.sqrt 5 * l * (l - 1) *
                (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))))) ≤ 17 / 1000 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hl31, hl322, hden]
          linarith
        have ht2 : (823 / 1000 : ℝ) ≤ Real.sqrt (1 - 1 / l) :=
          (rat_lt_sqrt (x := 1 - 1 / l) (by norm_num) (by
            have : 1 - 1 / l = (l - 1) / l := by field_simp [hl0.ne']
            rw [this, lt_div_iff₀ hl0]; linarith)).le
        have ht3 : -(l - 2) / (2 * l * Real.sqrt l * (l - 1)) ≥ -54 / 1000 := by
          rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          have hsl : (176 / 100 : ℝ) ≤ Real.sqrt l :=
            (rat_lt_sqrt (x := 31 / 10) (by norm_num) (by norm_num)).le.trans
              (Real.sqrt_le_sqrt hl31)
          have hden : 229 / 10 ≤ 2 * l * Real.sqrt l * (l - 1) := by
            nlinarith only [hquad31, hsl]
          nlinarith only [hl31, hl322, hden]
        linarith
      · push Not at hl322
        by_cases hl335 : l < 335 / 100
        · have hquad322 : (714 / 100 : ℝ) ≤ l * (l - 1) := by nlinarith only [hl322]
          have ht1 : -(25 / 1000 : ℝ) ≤
              ((l - 3 : ℝ) / Real.sqrt 5) *
                (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) := by
            rw [hterm1_id]
            have hden : 43 ≤ Real.sqrt 5 * l * (l - 1) *
                (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))) := by
              have h1 : (159 / 10 : ℝ) ≤ Real.sqrt 5 * l * (l - 1) := by
                nlinarith only [hquad322, hs5_lo]
              nlinarith only [h1, hsum1]
            have hdiv : 3 * (l - 3) *
                (1 / (Real.sqrt 5 * l * (l - 1) *
                  (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))))) ≤ 25 / 1000 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith only [hl322, hl335, hden]
            linarith
          have ht2 : (8303 / 10000 : ℝ) ≤ Real.sqrt (1 - 1 / l) :=
            (rat_lt_sqrt (x := 1 - 1 / l) (by norm_num) (by
              have : 1 - 1 / l = (l - 1) / l := by field_simp [hl0.ne']
              rw [this, lt_div_iff₀ hl0]; linarith)).le
          have ht3 : -(l - 2) / (2 * l * Real.sqrt l * (l - 1)) ≥ -53 / 1000 := by
            rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff,
              div_le_div_iff₀ (by positivity) (by norm_num)]
            have hsl : (179 / 100 : ℝ) ≤ Real.sqrt l :=
              (rat_lt_sqrt (x := 322 / 100) (by norm_num) (by norm_num)).le.trans
                (Real.sqrt_le_sqrt hl322)
            have hden : 255 / 10 ≤ 2 * l * Real.sqrt l * (l - 1) := by
              nlinarith only [hquad322, hsl]
            nlinarith only [hl322, hl335, hden]
          linarith
        · push Not at hl335
          by_cases hl352 : l < 352 / 100
          · have hquad335 : (787 / 100 : ℝ) ≤ l * (l - 1) := by nlinarith only [hl335]
            have ht1 : -(33 / 1000 : ℝ) ≤
                ((l - 3 : ℝ) / Real.sqrt 5) *
                  (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) := by
              rw [hterm1_id]
              have hden : 477 / 10 ≤ Real.sqrt 5 * l * (l - 1) *
                  (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))) := by
                have h1 : (175 / 10 : ℝ) ≤ Real.sqrt 5 * l * (l - 1) := by
                  nlinarith only [hquad335, hs5_lo]
                nlinarith only [h1, hsum1]
              have hdiv : 3 * (l - 3) *
                  (1 / (Real.sqrt 5 * l * (l - 1) *
                    (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))))) ≤ 33 / 1000 := by
                rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith only [hl335, hl352, hden]
              linarith
            have ht2 : (8375 / 10000 : ℝ) ≤ Real.sqrt (1 - 1 / l) :=
              (rat_lt_sqrt (x := 1 - 1 / l) (by norm_num) (by
                have : 1 - 1 / l = (l - 1) / l := by field_simp [hl0.ne']
                rw [this, lt_div_iff₀ hl0]; linarith)).le
            have ht3 : -(l - 2) / (2 * l * Real.sqrt l * (l - 1)) ≥ -53 / 1000 := by
              rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff,
                div_le_div_iff₀ (by positivity) (by norm_num)]
              have hsl : (183 / 100 : ℝ) ≤ Real.sqrt l :=
                (rat_lt_sqrt (x := 335 / 100) (by norm_num) (by norm_num)).le.trans
                  (Real.sqrt_le_sqrt hl335)
              have hden : 288 / 10 ≤ 2 * l * Real.sqrt l * (l - 1) := by
                nlinarith only [hquad335, hsl]
              nlinarith only [hl335, hl352, hden]
            linarith
          · push Not at hl352
            by_cases hl37 : l < 37 / 10
            · have hquad352 : (887 / 100 : ℝ) ≤ l * (l - 1) := by nlinarith only [hl352]
              have ht1 : -(39 / 1000 : ℝ) ≤
                  ((l - 3 : ℝ) / Real.sqrt 5) *
                    (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) := by
                rw [hterm1_id]
                have hden : 54 ≤ Real.sqrt 5 * l * (l - 1) *
                    (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))) := by
                  have h1 : (198 / 10 : ℝ) ≤ Real.sqrt 5 * l * (l - 1) := by
                    nlinarith only [hquad352, hs5_lo]
                  nlinarith only [h1, hsum1]
                have hdiv : 3 * (l - 3) *
                    (1 / (Real.sqrt 5 * l * (l - 1) *
                      (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))))) ≤
                    39 / 1000 := by
                  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                  nlinarith only [hl352, hl37, hden]
                linarith
              have ht2 : (8461 / 10000 : ℝ) ≤ Real.sqrt (1 - 1 / l) :=
                (rat_lt_sqrt (x := 1 - 1 / l) (by norm_num) (by
                  have : 1 - 1 / l = (l - 1) / l := by field_simp [hl0.ne']
                  rw [this, lt_div_iff₀ hl0]; linarith)).le
              have ht3 : -(l - 2) / (2 * l * Real.sqrt l * (l - 1)) ≥ -52 / 1000 := by
                rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff,
                  div_le_div_iff₀ (by positivity) (by norm_num)]
                have hsl : (187 / 100 : ℝ) ≤ Real.sqrt l :=
                  (rat_lt_sqrt (x := 352 / 100) (by norm_num) (by norm_num)).le.trans
                    (Real.sqrt_le_sqrt hl352)
                have hden : 33 ≤ 2 * l * Real.sqrt l * (l - 1) := by
                  nlinarith only [hquad352, hsl]
                nlinarith only [hl352, hl37, hden]
              linarith
            · push Not at hl37
              have hquad37 : (999 / 100 : ℝ) ≤ l * (l - 1) := by nlinarith only [hl37]
              have ht1 : -(5 / 100 : ℝ) ≤
                  ((l - 3 : ℝ) / Real.sqrt 5) *
                    (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) := by
                rw [hterm1_id]
                have hden : 60 ≤ Real.sqrt 5 * l * (l - 1) *
                    (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))) := by
                  have h1 : (223 / 10 : ℝ) ≤ Real.sqrt 5 * l * (l - 1) := by
                    nlinarith only [hquad37, hs5_lo]
                  nlinarith only [h1, hsum1]
                have hdiv : 3 * (l - 3) *
                    (1 / (Real.sqrt 5 * l * (l - 1) *
                      (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))))) ≤ 5 / 100 := by
                  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                  nlinarith only [hl37, hl4, hden]
                linarith
              have ht2 : (8542 / 10000 : ℝ) ≤ Real.sqrt (1 - 1 / l) :=
                (rat_lt_sqrt (x := 1 - 1 / l) (by norm_num) (by
                  have : 1 - 1 / l = (l - 1) / l := by field_simp [hl0.ne']
                  rw [this, lt_div_iff₀ hl0]; linarith)).le
              have ht3 : -(l - 2) / (2 * l * Real.sqrt l * (l - 1)) ≥ -53 / 1000 := by
                rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff,
                  div_le_div_iff₀ (by positivity) (by norm_num)]
                have hsl : (192 / 100 : ℝ) ≤ Real.sqrt l :=
                  (rat_lt_sqrt (x := 37 / 10) (by norm_num) (by norm_num)).le.trans
                    (Real.sqrt_le_sqrt hl37)
                have hden : 38 ≤ 2 * l * Real.sqrt l * (l - 1) := by
                  nlinarith only [hquad37, hsl]
                nlinarith only [hl37, hl4, hden]
              linarith
  · push Not at hl4
    by_cases hl5 : l < 5
    · -- Interval $4 \le l < 5$
      have hsum1 : (258 / 100 : ℝ) ≤
          Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1)) := by
        have ha : (126 / 100 : ℝ) ≤ Real.sqrt ((l + 3) / l) :=
          (rat_lt_sqrt (x := (l + 3) / l) (by norm_num) (by
            rw [lt_div_iff₀ hl0]; linarith)).le
        have hb : (132 / 100 : ℝ) ≤ Real.sqrt ((l + 2) / (l - 1)) :=
          (rat_lt_sqrt (x := (l + 2) / (l - 1)) (by norm_num) (by
            rw [lt_div_iff₀ hl1]; linarith)).le
        linarith
      have hquad4 : 12 ≤ l * (l - 1) := by nlinarith only [hl4]
      by_cases hl43 : l < 43 / 10
      · have ht1 : -(57 / 1000 : ℝ) ≤
            ((l - 3 : ℝ) / Real.sqrt 5) *
              (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) := by
          rw [hterm1_id]
          have hden : 69 ≤ Real.sqrt 5 * l * (l - 1) *
              (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))) := by
            have h1 : (268 / 10 : ℝ) ≤ Real.sqrt 5 * l * (l - 1) := by
              nlinarith only [hquad4, hs5_lo]
            nlinarith only [h1, hsum1]
          have hdiv : 3 * (l - 3) *
              (1 / (Real.sqrt 5 * l * (l - 1) *
                (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))))) ≤ 57 / 1000 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hl4, hl43, hden]
          linarith
        have ht2 : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - 1 / l) := by
          have : Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
            rw [Real.sqrt_div' 3 (by norm_num)]
            have h4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h4]
          rw [this]
          apply Real.sqrt_le_sqrt
          have h1 : 1 - 1 / l = (l - 1) / l := by field_simp [hl0.ne']
          rw [h1, div_le_div_iff₀ (by norm_num) hl0]
          linarith
        have ht3 : -(l - 2) / (2 * l * Real.sqrt l * (l - 1)) ≥ -48 / 1000 := by
          rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          have hsl : 2 ≤ Real.sqrt l := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
          have hden : 48 ≤ 2 * l * Real.sqrt l * (l - 1) := by nlinarith only [hquad4, hsl]
          nlinarith only [hl4, hl43, hden]
        linarith
      · push Not at hl43
        have hquad43 : (1419 / 100 : ℝ) ≤ l * (l - 1) := by nlinarith only [hl43]
        have ht1 : -(745 / 10000 : ℝ) ≤
            ((l - 3 : ℝ) / Real.sqrt 5) *
              (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) := by
          rw [hterm1_id]
          have hden : 81 ≤ Real.sqrt 5 * l * (l - 1) *
              (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))) := by
            have h1 : (317 / 10 : ℝ) ≤ Real.sqrt 5 * l * (l - 1) := by
              nlinarith only [hquad43, hs5_lo]
            nlinarith only [h1, hsum1]
          have hdiv : 3 * (l - 3) *
              (1 / (Real.sqrt 5 * l * (l - 1) *
                (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))))) ≤ 745 / 10000 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hl43, hl5, hden]
          linarith
        have ht2 : (876 / 1000 : ℝ) ≤ Real.sqrt (1 - 1 / l) :=
          (rat_lt_sqrt (x := 1 - 1 / l) (by norm_num) (by
            have : 1 - 1 / l = (l - 1) / l := by field_simp [hl0.ne']
            rw [this, lt_div_iff₀ hl0]; linarith)).le
        have ht3 : -(l - 2) / (2 * l * Real.sqrt l * (l - 1)) ≥ -512 / 10000 := by
          rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          have hsl : (207 / 100 : ℝ) ≤ Real.sqrt l :=
            (rat_lt_sqrt (x := 43 / 10) (by norm_num) (by norm_num)).le.trans
              (Real.sqrt_le_sqrt hl43)
          have hden : 587 / 10 ≤ 2 * l * Real.sqrt l * (l - 1) := by
            nlinarith only [hquad43, hsl]
          nlinarith only [hl43, hl5, hden]
        linarith
    · -- Interval $l \ge 5$
      push Not at hl5
      have ht1_raw :
          -(3 * (l - 3)) / (2 * Real.sqrt 5 * l * (l - 1)) ≥ -16 / (100 * Real.sqrt 5) := by
        rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hid : 32 * (l * (l - 1)) - 300 * (l - 3) =
            32 * (l - 52 / 10) ^ 2 + 8 / 10 * l + 3472 / 100 := by ring
        have hsq : 0 ≤ (l - 52 / 10) ^ 2 := sq_nonneg (l - 52 / 10)
        have hquad : 300 * (l - 3) ≤ 32 * (l * (l - 1)) := by linarith
        have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith only [hs5_pos, hquad]
      have ht1_orig : -(3 * (l - 3)) / (2 * Real.sqrt 5 * l * (l - 1)) ≤
          ((l - 3 : ℝ) / Real.sqrt 5) *
            (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) := by
        rw [hterm1_id, neg_div, neg_le_neg_iff]
        have hle : 1 / (Real.sqrt 5 * l * (l - 1) *
            (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1)))) ≤
            1 / (2 * Real.sqrt 5 * l * (l - 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpos : 0 < Real.sqrt 5 * l * (l - 1) := by positivity
          nlinarith only [hs1, hs2, hpos]
        calc
          3 * (l - 3) * (1 / (Real.sqrt 5 * l * (l - 1) *
              (Real.sqrt ((l + 3) / l) + Real.sqrt ((l + 2) / (l - 1))))) ≤
            3 * (l - 3) * (1 / (2 * Real.sqrt 5 * l * (l - 1))) :=
            mul_le_mul_of_nonneg_left hle (by linarith)
          _ = 3 * (l - 3) / (2 * Real.sqrt 5 * l * (l - 1)) := by ring
      have ht1 : -(16 / (100 * Real.sqrt 5)) ≤
          ((l - 3 : ℝ) / Real.sqrt 5) *
            (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) := by
        have heq : -(16 / (100 * Real.sqrt 5)) = -16 / (100 * Real.sqrt 5) := by ring
        linarith
      have ht2 : 2 / Real.sqrt 5 ≤ Real.sqrt (1 - 1 / l) := by
        have : 2 / Real.sqrt 5 = Real.sqrt (4 / 5) := by
          rw [Real.sqrt_div' 4 (by norm_num)]
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h4]
        rw [this]
        apply Real.sqrt_le_sqrt
        have h1 : 1 - 1 / l = (l - 1) / l := by field_simp [hl0.ne']
        rw [h1, div_le_div_iff₀ (by norm_num) hl0]
        linarith
      have ht3_raw : -(l - 2) / (2 * l * Real.sqrt l * (l - 1)) ≥ -1 / (10 * Real.sqrt 5) := by
        rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hsl : Real.sqrt 5 ≤ Real.sqrt l := Real.sqrt_le_sqrt hl5
        have hid : l * (l - 1) - 5 * (l - 2) = (l - 3) ^ 2 + 1 := by ring
        have hsq3 : 0 ≤ (l - 3) ^ 2 := sq_nonneg (l - 3)
        have hquad : 5 * (l - 2) ≤ l * (l - 1) := by linarith
        have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith only [hl5, hsl, hs5_pos, hquad]
      have ht3 : -(1 / (10 * Real.sqrt 5)) ≤
          (1 / Real.sqrt k) *
            (Real.sqrt ((l + k - 2) / l) - Real.sqrt ((l + k - 3) / (l - 1))) := by
        have heq : -(1 / (10 * Real.sqrt 5)) = -1 / (10 * Real.sqrt 5) := by ring
        linarith
      have hinv5 := inv_sqrt_gt_of_lt (by norm_num) hs5_hi
      norm_num at hinv5
      have hcomb :
          -(16 / (100 * Real.sqrt 5)) + 2 / Real.sqrt 5 - 1 / (10 * Real.sqrt 5) =
          (174 / 100) * (Real.sqrt 5)⁻¹ := by
        have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [h5ne]
        ring
      have htot :
          (174 / 100) * (Real.sqrt 5)⁻¹ - 3 / 4 ≤
            ((l - 3 : ℝ) / Real.sqrt 5) *
              (Real.sqrt ((l + 3) / l) - Real.sqrt ((l + 2) / (l - 1))) +
            Real.sqrt (1 - 1 / l) +
            (1 / Real.sqrt k) *
              (Real.sqrt ((l + k - 2) / l) - Real.sqrt ((l + k - 3) / (l - 1))) - 3 / 4 := by
        linarith only [ht1, ht2, ht3, hcomb]
      linarith only [htot, hinv5]

/-- Strict lower bound $f_{\min}(n, 2) < \sqrt{n - 1}\sqrt{n - 2}$ for the star graph $S_n$
($n \ge 5$). -/
theorem star_abc_gt_fMin {n : ℕ} (hn : 5 ≤ n) :
    fMin n 2 < Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 2) := by
  rw [fMin_def]
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := rat_lt_sqrt (by norm_num) (by norm_num)
  have hinv2 := inv_sqrt_lt_of_gt (by norm_num) hs2_lo
  norm_num at hinv2
  have hcoeff : 0 < 3 / 4 - 1 / Real.sqrt 2 := by
    simp only [one_div]; linarith
  have hceil_lt : (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) < 2 * (n : ℝ) / 3 + 1 :=
    Int.ceil_lt_add_one ((2 * (n : ℝ)) / 3)
  have hf_lt :
      (1 / Real.sqrt 2) * ((n : ℝ) - 1) +
        (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) * (3 / 4 - 1 / Real.sqrt 2) +
        (2 : ℝ) * (1 / Real.sqrt 2 - 3 / 4) <
      (3 / 4) * ((n : ℝ) - 1) := by
    have hmul : (⌈(2 * (n : ℝ)) / 3⌉ : ℝ) * (3 / 4 - 1 / Real.sqrt 2) <
        (2 * (n : ℝ) / 3 + 1) * (3 / 4 - 1 / Real.sqrt 2) :=
      mul_lt_mul_of_pos_right hceil_lt hcoeff
    have hid :
        (1 / Real.sqrt 2) * ((n : ℝ) - 1) +
          (2 * (n : ℝ) / 3 + 1) * (3 / 4 - 1 / Real.sqrt 2) +
          (2 : ℝ) * (1 / Real.sqrt 2 - 3 / 4) =
        (n : ℝ) * (1 / 2 + (1 / 3) * (Real.sqrt 2)⁻¹) - 3 / 4 := by
      simp only [one_div]; ring
    nlinarith only [hn5, hinv2, hmul, hid]
  have hrhs_gt : (3 / 4) * ((n : ℝ) - 1) < Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 2) := by
    have hposL : 0 ≤ (3 / 4) * ((n : ℝ) - 1) := by linarith
    have hposR : 0 ≤ Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 2) := by positivity
    suffices hsq : ((3 / 4) * ((n : ℝ) - 1)) ^ 2 <
        (Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 2)) ^ 2 by
      nlinarith only [hposL, hposR, hsq]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    nlinarith only [hn5]
  linarith

/-! ### Section 3 Upper-Bound Inductive Margin Inequalities -/

/-- Section 3 Theorem 3 Case 2 margin ($\Delta\Gamma_R = 1$ branch): strictly negative whenever
$a - b \ge 2$, $m \ge 3$, and $k \ge 2$. -/
theorem them3_case2_margin_neg {a b m k : ℝ} (hab : 2 ≤ a - b) (hm : 3 ≤ m) (hk : 2 ≤ k) :
    maxStepTwo a b +
      (1 / Real.sqrt k) * (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 3) / (m - 1))) +
      ((m - 2 : ℝ) / Real.sqrt 5) *
        (Real.sqrt ((m + 3) / m) - Real.sqrt ((m + 2) / (m - 1))) +
      Real.sqrt 2 + (1 / 2 - 3 / Real.sqrt 5) < 0 := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hm2 : 0 ≤ m - 2 := by linarith
  have h1 := (lem6_bounds hab).2
  have h2 : (1 / Real.sqrt k) *
      (Real.sqrt ((m + k - 2) / m) - Real.sqrt ((m + k - 3) / (m - 1))) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [sub_nonpos]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hm0 hm1]
    nlinarith only [hm, hk]
  have h3 : ((m - 2 : ℝ) / Real.sqrt 5) *
      (Real.sqrt ((m + 3) / m) - Real.sqrt ((m + 2) / (m - 1))) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [sub_nonpos]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hm0 hm1]
    nlinarith only [hm]
  have hs2 : Real.sqrt 2 < 3 / 2 := sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have h5_pos : 0 < 3 / Real.sqrt 5 := by positivity
  linarith

/-- Section 3 Theorem 3 Case 2 margin ($\Delta\Gamma_R = 2$ branch):
$2(1/2 - 3/\sqrt{5}) + \sqrt{2} < 0$. -/
theorem them3_case2_double_step_neg : 2 * (1 / 2 - 3 / Real.sqrt 5) + Real.sqrt 2 < 0 := by
  have hs2 : Real.sqrt 2 < 142 / 100 := sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hs5 : Real.sqrt 5 < 224 / 100 := sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : (1 + Real.sqrt 2) * Real.sqrt 5 < 6 := by
    have hnn1 : 0 ≤ 1 + Real.sqrt 2 := by positivity
    nlinarith only [hs2, hs5, h5_pos, hnn1]
  have hdiv : 1 + Real.sqrt 2 < 6 / Real.sqrt 5 := (lt_div_iff₀ h5_pos).mpr hprod
  have hrew : 2 * (1 / 2 - 3 / Real.sqrt 5) = 1 - 6 / Real.sqrt 5 := by ring
  linarith

/-- General Section 3 Theorem 3 Case 2 margin ($\Delta\Gamma_R = 1$ branch) for arbitrary
neighbor-shift sum $s \le 1 - \sqrt{2/3}$. -/
theorem them3_case2_general_neg {a b m : ℝ} (hab : 2 ≤ a - b) (hm : 2 ≤ m) (s : ℝ)
    (hs : s ≤ 1 - Real.sqrt (2 / 3)) :
    maxStepTwo a b + s + Real.sqrt 2 + (1 / 2 - 3 / Real.sqrt 5) < 0 := by
  have _ := hm
  have h1 := (lem6_bounds hab).2
  have hs2 : Real.sqrt 2 < 142 / 100 := sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hs5 : Real.sqrt 5 < 224 / 100 := sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hs23 : (816 / 1000 : ℝ) < Real.sqrt (2 / 3) := rat_lt_sqrt (by norm_num) (by norm_num)
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : (300 / 224 : ℝ) * Real.sqrt 5 < 3 := by nlinarith only [hs5, h5_pos]
  have h5_gt : (300 / 224 : ℝ) < 3 / Real.sqrt 5 := (lt_div_iff₀ h5_pos).mpr hprod
  linarith

/-- General Section 3 Theorem 3 Case 2 margin ($\Delta\Gamma_R = 2$ branch) for arbitrary
neighbor-shift sum $s \le 1 - \sqrt{2/3}$. -/
theorem them3_case2_double_general_neg (s : ℝ) (hs : s ≤ 1 - Real.sqrt (2 / 3)) :
    2 * (1 / 2 - 3 / Real.sqrt 5) + Real.sqrt 2 + s < 0 := by
  have hs2 : Real.sqrt 2 < 142 / 100 := sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hs5 : Real.sqrt 5 < 224 / 100 := sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have hs23 : (816 / 1000 : ℝ) < Real.sqrt (2 / 3) := rat_lt_sqrt (by norm_num) (by norm_num)
  have hs23_hi : Real.sqrt (2 / 3) < 1 := sqrt_lt_rat (by norm_num) (by norm_num) (by norm_num)
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : (2 + Real.sqrt 2 - Real.sqrt (2 / 3)) * Real.sqrt 5 < 6 := by
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hnn : 0 ≤ 2 + Real.sqrt 2 - Real.sqrt (2 / 3) := by linarith
    nlinarith only [hs2, hs5, hs23, h5_pos, hnn]
  have hdiv : 2 + Real.sqrt 2 - Real.sqrt (2 / 3) < 6 / Real.sqrt 5 :=
    (lt_div_iff₀ h5_pos).mpr hprod
  have hrew : 2 * (1 / 2 - 3 / Real.sqrt 5) = 1 - 6 / Real.sqrt 5 := by ring
  linarith

private lemma sum_edgeShift_le_count_ones {m : ℕ} (hm : 3 ≤ m) :
    ∀ (l : List ℕ), (∀ d ∈ l, 1 ≤ d) →
      (l.map fun d : ℕ ↦ edgeShift d m).sum ≤ ((l.count 1 : ℕ) : ℝ) * edgeShift 1 m
  | [], _ => by simp
  | d :: ds, hpos => by
    simp only [List.map_cons, List.sum_cons]
    have hd1 : 1 ≤ d := hpos d (List.mem_cons_self ..)
    have hds : ∀ x ∈ ds, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
    have ih := sum_edgeShift_le_count_ones hm ds hds
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt
    · rw [List.count_cons_self, Nat.cast_add, Nat.cast_one]
      linarith
    · rw [List.count_cons_of_ne (by omega : d ≠ 1)]
      have hnp : edgeShift d m ≤ 0 :=
        edgeShift_nonpos (by exact_mod_cast hm) (by exact_mod_cast hd_gt)
      linarith

private lemma count_one_le_length_sub_one :
    ∀ (l : List ℕ), (∃ d ∈ l, 2 ≤ d) → l.count 1 ≤ l.length - 1
  | [], ⟨_, h, _⟩ => by simp at h
  | d :: ds, ⟨x, hx, hx2⟩ => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx_ds
    · rw [List.count_cons_of_ne (by omega : x ≠ 1)]
      simp only [List.length_cons, Nat.add_sub_cancel]
      exact List.count_le_length
    · have ih := count_one_le_length_sub_one ds ⟨x, hx_ds, hx2⟩
      by_cases hd1 : d = 1
      · subst hd1
        rw [List.count_cons_self]
        simp only [List.length_cons, Nat.add_sub_cancel]
        have hlen_pos : 1 ≤ ds.length := List.length_pos_of_mem hx_ds
        omega
      · rw [List.count_cons_of_ne hd1]
        simp only [List.length_cons, Nat.add_sub_cancel]
        exact le_trans ih (Nat.sub_le _ _)

/-- Neighbor-shift sum bound for a non-star vertex of degree $m \ge 3$: if the $m - 1$ remaining
neighbors have degrees `degs` with at least one non-leaf ($d \ge 2$), then
$\sum_{d \in \mathrm{degs}} q_d(m) < 1 - \sqrt{2/3}$. -/
theorem sum_edgeShift_lt_of_leaf_and_nonleaf {m : ℕ} (hm : 3 ≤ m) (degs : List ℕ)
    (hlen : degs.length = m - 1) (hpos : ∀ d ∈ degs, 1 ≤ d)
    (hnonleaf : ∃ d ∈ degs, 2 ≤ d) :
    (degs.map fun d ↦ edgeShift d m).sum < 1 - Real.sqrt (2 / 3) := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hshift1_nonneg : 0 ≤ edgeShift 1 m := by
    rw [edgeShift_def, sub_nonneg]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm3]
  have hcnt_le : degs.count 1 ≤ m - 2 := by
    have h1 := count_one_le_length_sub_one degs hnonleaf
    omega
  have hcnt_real : ((degs.count 1 : ℕ) : ℝ) ≤ (m : ℝ) - 2 := by
    have h1 : ((degs.count 1 : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast hcnt_le
    rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_two] at h1
    exact h1
  have hmap : (degs.map fun d ↦ edgeShift d m) =
      degs.map (fun d : ℕ ↦ edgeShift (d : ℝ) (m : ℝ)) := by
    simp only [List.bind_eq_flatMap, List.pure_def]
    clear hlen hpos hnonleaf hcnt_le hcnt_real
    induction degs with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, ih]
  have hsum_le : (degs.map fun d ↦ edgeShift d m).sum ≤ ((m : ℝ) - 2) * edgeShift 1 m := by
    rw [hmap]
    calc
      (degs.map fun d : ℕ ↦ edgeShift (d : ℝ) (m : ℝ)).sum ≤
          ((degs.count 1 : ℕ) : ℝ) * edgeShift 1 m :=
        sum_edgeShift_le_count_ones hm degs hpos
      _ ≤ ((m : ℝ) - 2) * edgeShift 1 m :=
        mul_le_mul_of_nonneg_right hcnt_real hshift1_nonneg
  have hid : ((m : ℝ) - 2) * edgeShift 1 m =
      leafDelta m - Real.sqrt (((m : ℝ) - 1) / m) := by
    rw [edgeShift_def, leafDelta_def]
    have h1 : ((m : ℝ) + 1 - 2) / ((m : ℝ) * 1) = ((m : ℝ) - 1) / m := by ring
    have h2 : ((m : ℝ) + 1 - 3) / (((m : ℝ) - 1) * 1) = ((m : ℝ) - 2) / ((m : ℝ) - 1) := by ring
    rw [h1, h2]
    ring
  have hleaf := leafDelta_lt_one hm3
  have hsqrt_ge : Real.sqrt (2 / 3) ≤ Real.sqrt (((m : ℝ) - 1) / m) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by norm_num) hm0]
    linarith
  linarith

end Papers.arxiv_2411_11850
