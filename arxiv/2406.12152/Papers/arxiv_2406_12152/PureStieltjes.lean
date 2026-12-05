module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2406_12152.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2406_12152.LogExpBounds
import Papers.arxiv_2406_12152.FactorialBounds
import Papers.arxiv_2406_12152.PartialError
import Papers.arxiv_2406_12152.MainBounds
import Papers.arxiv_2406_12152.SharpDiscreteBounds

/-!
# Continuous Stieltjes--van Boven and Pure Stieltjes Asymptotics

This module formalizes the continuous asymptotic theorems for the Stieltjes--van Boven error
$\varepsilon(x) = \mathrm{li}_*(x) - \mathrm{li}(x)$ and the pure Stieltjes approximation error
$\varepsilon_S(x) = \mathrm{li}_S(x) - \mathrm{li}(x)$ from Section 2 (`section2.tex`) and
Section 6 (`section6.tex`) of Jonatan
Gomez, *On the Stieltjes Approximation Error to the Logarithmic Integral* (`arXiv:2406.12152v4`),
under standard Lean axioms.

## Main results

* `stieltjesApproxError_sub_isBigO`: global expansion
  $\varepsilon(x) - \frac{1}{3}\sqrt{\frac{2\pi}{\log x}} = O(1 / \log x)$ as $x \to \infty$.
* `stieltjesApproxError_sv_main`: strict positivity and strict decreasingness of
  $\varepsilon(x)$ on $[e, \infty)$ together with the $O(1 / \log x)$ asymptotic expansion.
* `pureStieltjesApproxError_sub_isBigO`: signed oscillatory asymptotic expansion
  $\varepsilon_S(x) - \sqrt{\frac{2\pi}{\log x}}\left(\frac{1}{3} - \alpha\right) =
  O(1 / \log x)$, where $\alpha = \log x - \lfloor \log x \rfloor_+$.
* `abs_pureStieltjesApproxError_sub_isBigO`, `abs_pureStieltjesApproxError_sub_isBigO_intFloor`:
  absolute oscillatory asymptotic expansion
  $|\varepsilon_S(x)| - \sqrt{\frac{2\pi}{\log x}}\left|\frac{1}{3} - \alpha\right| =
  O(1 / \log x)$ in both natural-floor and integer-floor formulations.

## Source correspondence

* Section 2 (`section2.tex`) and Section 6 (`section6.tex`):
  * Theorem `\label{thm:sv_main}` (`section2.tex`, lines 24–29; `section6.tex`, lines 127–200)
    → `stieltjesApproxError_sub_isBigO`, `stieltjesApproxError_sv_main`.
  * Theorem `\label{thm:stieltjes_main}` (`section2.tex`, lines 33–38; `section6.tex`, lines
    202–248) → `pureStieltjesApproxError_sub_isBigO`,
    `abs_pureStieltjesApproxError_sub_isBigO`, `abs_pureStieltjesApproxError_sub_isBigO_intFloor`.
-/

public section

namespace Papers.arxiv_2406_12152

open Asymptotics Filter Real

/-! ### 1. Auxiliary logarithmic, square-root, and exponential estimates -/

private lemma log_ge_one_of_exp_one_le {x : ℝ} (hx : exp 1 ≤ x) : 1 ≤ log x := by
  simpa [log_exp] using log_le_log (exp_pos 1) hx

private lemma sqrt_two_pi_lt_three : √(2 * π) < 3 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]
  linarith [Real.pi_lt_four]

private lemma half_log_le_natFloor_log {x : ℝ} (hx : exp 1 ≤ x) :
    log x / 2 ≤ (⌊log x⌋₊ : ℝ) := by
  have hlog1 : 1 ≤ log x := log_ge_one_of_exp_one_le hx
  rcases lt_or_ge (log x) 2 with hlt2 | hge2
  · have hn1 : (1 : ℝ) ≤ (⌊log x⌋₊ : ℝ) := by
      exact_mod_cast (Nat.one_le_floor_iff (log x)).mpr hlog1
    linarith
  · linarith [Nat.sub_one_lt_floor (log x)]

private lemma abs_exp_sub_one_le {u : ℝ} (hu : |u| ≤ 1 / 8) :
    |exp u - 1| ≤ 2 * |u| := by
  obtain ⟨hu_gt, hu_lt⟩ := abs_lt.mp (hu.trans_lt (by norm_num : (1 / 8 : ℝ) < 1))
  have hupp := exp_le_sum_even_pow_div_factorial_add_abs_rem hu_gt hu_lt 1
  simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, div_one] at hupp
  have hrem_le : u ^ 2 / ((1 - |u|) * 2) ≤ |u| := by
    have hsq_le : u ^ 2 ≤ |u| := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    exact (div_le_self (sq_nonneg u) (by linarith)).trans hsq_le
  exact abs_le.mpr
    ⟨by linarith [add_one_le_exp u, neg_abs_le u, abs_nonneg u], by linarith [le_abs_self u]⟩

/-! ### 2. Continuous asymptotics for the Stieltjes--van Boven error -/

private lemma abs_stieltjesApproxError_sub_le {x : ℝ} (hx : exp 1 ≤ x) :
    |stieltjesApproxError x - (1 / 3 : ℝ) * √(2 * π / log x)| ≤ 3 / log x := by
  have hlog1 : 1 ≤ log x := log_ge_one_of_exp_one_le hx
  have hlog_pos : 0 < log x := by linarith
  have hn1 : 1 ≤ ⌊log x⌋₊ := (Nat.one_le_floor_iff (log x)).mpr hlog1
  have hn1_succ : 1 ≤ ⌊log x⌋₊ + 1 := Nat.succ_pos _
  have hmem := stieltjesApproxError_mem_Ioc_seq hx
  have hseq_n := stieltjesSeqError_sub_le_inv_six hn1
  have hseq_n1 := stieltjesSeqError_sub_le_inv_six hn1_succ
  have hsqrt_div : √(2 * π / log x) = √(2 * π) / √(log x) := sqrt_div (by positivity) _
  have hpi3 : √(2 * π) / 3 ≤ 1 := by linarith [sqrt_two_pi_lt_three]
  have hpi_nn : 0 ≤ √(2 * π) / 3 := by positivity
  have hrpow_ge : log x ≤ (log x) ^ ((3 : ℝ) / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hinv_rpow : 1 / (log x) ^ ((3 : ℝ) / 2) ≤ 1 / log x :=
    one_div_le_one_div_of_le hlog_pos hrpow_ge
  have hupp : stieltjesApproxError x - (1 / 3 : ℝ) * √(2 * π / log x) ≤ 3 / log x := by
    have hdiff_le : 1 / √(⌊log x⌋₊ : ℝ) - 1 / √(log x) ≤ 1 / log x :=
      (le_abs_self _).trans ((abs_inv_sqrt_natFloor_log_sub_le_rpow hx).trans hinv_rpow)
    have hmul_le : (√(2 * π) / 3) * (1 / √(⌊log x⌋₊ : ℝ) - 1 / √(log x)) ≤ 1 / log x :=
      (mul_le_mul_of_nonneg_left hdiff_le hpi_nn).trans (by nlinarith [one_div_pos.mpr hlog_pos])
    have heq : √(2 * π) / (3 * √(⌊log x⌋₊ : ℝ)) - (1 / 3 : ℝ) * √(2 * π / log x) =
        (√(2 * π) / 3) * (1 / √(⌊log x⌋₊ : ℝ) - 1 / √(log x)) := by rw [hsqrt_div]; ring
    have hle3 : 1 / log x ≤ 3 / log x := div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
    linarith [hmem.2, hseq_n.1]
  have hlow : -(3 / log x) ≤ stieltjesApproxError x - (1 / 3 : ℝ) * √(2 * π / log x) := by
    have hdiff_le : 1 / √(log x) - 1 / √((⌊log x⌋₊ : ℝ) + 1) ≤ 1 / (2 * log x) := by
      have h1 : 1 / √(log x) - 1 / √((⌊log x⌋₊ : ℝ) + 1) ≤ 1 / (2 * (log x) ^ ((3 : ℝ) / 2)) :=
        (le_abs_self _).trans
          (by rw [abs_sub_comm]; exact abs_inv_sqrt_natFloor_log_add_one_sub_le hx)
      exact h1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hmul_le :
        (√(2 * π) / 3) * (1 / √(log x) - 1 / √((⌊log x⌋₊ : ℝ) + 1)) ≤ 1 / (2 * log x) :=
      (mul_le_mul_of_nonneg_left hdiff_le hpi_nn).trans
        (by nlinarith [show (0 : ℝ) < 1 / (2 * log x) by positivity])
    have hhalf_n : log x / 2 ≤ ((⌊log x⌋₊ + 1 : ℕ) : ℝ) := by
      have h := half_log_le_natFloor_log hx; push_cast; linarith
    have htail_le : √(2 * π) / (6 * ((⌊log x⌋₊ + 1 : ℕ) : ℝ)) ≤ 1 / log x := by
      calc
        √(2 * π) / (6 * ((⌊log x⌋₊ + 1 : ℕ) : ℝ)) ≤ 3 / (6 * (log x / 2)) :=
          div_le_div₀ (by norm_num) sqrt_two_pi_lt_three.le (by positivity) (by linarith)
        _ = 1 / log x := by ring
    have heq : (1 / 3 : ℝ) * √(2 * π / log x) - stieltjesSeqError (⌊log x⌋₊ + 1) =
        (√(2 * π) / (3 * √((⌊log x⌋₊ + 1 : ℕ) : ℝ)) - stieltjesSeqError (⌊log x⌋₊ + 1)) +
          (√(2 * π) / 3) * (1 / √(log x) - 1 / √((⌊log x⌋₊ : ℝ) + 1)) := by
      rw [hsqrt_div]; push_cast; ring
    have hsum3 : 1 / log x + 1 / (2 * log x) ≤ 3 / log x := by
      rw [show 1 / (2 * log x) = (1 / 2) * (1 / log x) by ring,
        show 3 / log x = 3 * (1 / log x) by ring]
      linarith [one_div_pos.mpr hlog_pos]
    linarith [hmem.1, hseq_n1.2]
  exact abs_le.mpr ⟨hlow, hupp⟩

/-- Global asymptotic expansion for the Stieltjes--van Boven approximation error
(`section2.tex`, `section6.tex`):
$\varepsilon(x) - \frac{1}{3}\sqrt{\frac{2\pi}{\log x}} = O\left(\frac{1}{\log x}\right)$
as $x \to \infty$. -/
theorem stieltjesApproxError_sub_isBigO :
    (fun x : ℝ ↦ stieltjesApproxError x - (1 / 3 : ℝ) * √(2 * π / log x)) =O[atTop]
      fun x : ℝ ↦ 1 / log x := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, (eventually_ge_atTop (exp 1)).mono fun x hx ↦ ?_⟩
  have hlog_pos : 0 < log x := lt_of_lt_of_le zero_lt_one (log_ge_one_of_exp_one_le hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlog_pos)]
  calc
    |stieltjesApproxError x - (1 / 3 : ℝ) * √(2 * π / log x)| ≤ 3 / log x :=
      abs_stieltjesApproxError_sub_le hx
    _ = 3 * (1 / log x) := by ring

/-- Combined global properties of the Stieltjes--van Boven approximation error (`section2.tex`,
`section6.tex`): strict positivity and strict decreasingness on
$[e, \infty)$, together with $\varepsilon(x) = \frac{1}{3}\sqrt{\frac{2\pi}{\log x}} +
O\left(\frac{1}{\log x}\right)$ as $x \to \infty$. -/
theorem stieltjesApproxError_sv_main :
    (∀ {x : ℝ}, exp 1 ≤ x → 0 < stieltjesApproxError x) ∧
      StrictAntiOn stieltjesApproxError (Set.Ici (exp 1)) ∧
      (fun x : ℝ ↦ stieltjesApproxError x - (1 / 3 : ℝ) * √(2 * π / log x)) =O[atTop]
        fun x : ℝ ↦ 1 / log x :=
  ⟨fun hx ↦ stieltjesApproxError_pos hx, strictAntiOn_stieltjesApproxError,
    stieltjesApproxError_sub_isBigO⟩

/-! ### 3. Pure Stieltjes oscillatory asymptotics -/

private lemma abs_rem_sub_alpha_mul_sqrt_le {x : ℝ} (hx : exp 1 ≤ x) :
    |(stieltjesApproxError x - pureStieltjesApproxError x) -
      (log x - (⌊log x⌋₊ : ℝ)) * √(2 * π / log x)| ≤ 2 / log x := by
  let n : ℕ := ⌊log x⌋₊
  let α : ℝ := log x - (n : ℝ)
  have hx_pos : 0 < x := (exp_pos 1).trans_le hx
  have hlog1 : 1 ≤ log x := log_ge_one_of_exp_one_le hx
  have hlog_pos : 0 < log x := by linarith
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff (log x)).mpr hlog1
  have hn_real1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le hlog_pos.le)
  have hα_lt : α < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (log x))
  have hα1 : α ≤ 1 := hα_lt.le
  have hlog_eq : (n : ℝ) + α = log x := by dsimp [α]; ring
  have hexp_eq : exp ((n : ℝ) + α) = x := by rw [hlog_eq, exp_log hx_pos]
  let Q : ℝ := (n.factorial : ℝ) / ((n : ℝ) + α) ^ (n + 1) * exp ((n : ℝ) + α)
  have hR_eq : stieltjesApproxError x - pureStieltjesApproxError x = α * Q := by
    rw [stieltjesApproxError_sub_pureStieltjesApproxError x]
    change α * x * (n.factorial : ℝ) / (log x) ^ (n + 1) = α * Q
    rw [← hlog_eq, ← hexp_eq]
    dsimp [Q]
    ring
  obtain ⟨hQ_lo, hQ_hi⟩ := factorial_div_pow_mul_exp_bounds hn1 hα0 hα1
  have hα_prod_le : α * (1 - α) ≤ 1 / 4 := by linarith [sq_nonneg (α - 1 / 2)]
  have hexp_lo :
      -1 / (8 * (n : ℝ)) ≤
        1 / (12 * (n : ℝ) + 1) - 1 / (16 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ)) := by
    have h1 : 0 ≤ 1 / (12 * (n : ℝ) + 1) := by positivity
    have h2 : α * (1 - α) / (4 * (n : ℝ)) ≤ 1 / (16 * (n : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right hα_prod_le (show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity)
      have hq : (1 / 4 : ℝ) / (4 * (n : ℝ)) = 1 / (16 * (n : ℝ)) := by ring
      linarith
    have hdouble : -1 / (8 * (n : ℝ)) = -(1 / (16 * (n : ℝ))) - 1 / (16 * (n : ℝ)) := by ring
    linarith
  have hexp_hi : 1 / (12 * (n : ℝ)) - α * (1 - α) / (4 * (n : ℝ)) ≤ 1 / (8 * (n : ℝ)) := by
    have h1 : 0 ≤ α * (1 - α) / (4 * (n : ℝ)) := div_nonneg (mul_nonneg hα0 (by linarith))
      (by positivity)
    have h2 : 1 / (12 * (n : ℝ)) ≤ 1 / (8 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  let S : ℝ := √(2 * π / log x)
  have hS_pos : 0 < S := sqrt_pos.mpr (by positivity)
  have hS_eq : √(2 * π) / √((n : ℝ) + α) = S := by dsimp [S]; rw [hlog_eq, sqrt_div (by positivity)]
  have hQ_ge : S * exp (-1 / (8 * (n : ℝ))) ≤ Q := by
    have hexp := exp_le_exp.mpr hexp_lo
    rw [← hS_eq, div_mul_eq_mul_div]
    exact le_trans (by gcongr) hQ_lo.le
  have hQ_le : Q ≤ S * exp (1 / (8 * (n : ℝ))) := by
    have hexp := exp_le_exp.mpr hexp_hi
    rw [← hS_eq, div_mul_eq_mul_div]
    exact hQ_hi.le.trans (by gcongr)
  have hdiv_pos : 0 < 1 / (8 * (n : ℝ)) := div_pos zero_lt_one (by positivity)
  have hu_pos : |1 / (8 * (n : ℝ))| ≤ 1 / 8 := by
    rw [abs_of_pos hdiv_pos]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hu_neg : |-(1 / (8 * (n : ℝ)))| ≤ 1 / 8 := by rwa [abs_neg]
  have h28 : 2 * |1 / (8 * (n : ℝ))| = 1 / (4 * (n : ℝ)) := by rw [abs_of_pos hdiv_pos]; ring
  have h28_neg : 2 * |-(1 / (8 * (n : ℝ)))| = 1 / (4 * (n : ℝ)) := by rwa [abs_neg]
  have hexp_pos_err : exp (1 / (8 * (n : ℝ))) - 1 ≤ 1 / (4 * (n : ℝ)) :=
    h28 ▸ (abs_le.mp (abs_exp_sub_one_le hu_pos)).2
  have hexp_neg_err : -(1 / (4 * (n : ℝ))) ≤ exp (-1 / (8 * (n : ℝ))) - 1 := by
    rw [show -1 / (8 * (n : ℝ)) = -(1 / (8 * (n : ℝ))) by ring]
    exact h28_neg ▸ (abs_le.mp (abs_exp_sub_one_le hu_neg)).1
  have hQ_abs : |Q - S| ≤ S / (4 * (n : ℝ)) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : S * -(1 / (4 * (n : ℝ))) ≤ S * (exp (-1 / (8 * (n : ℝ))) - 1) :=
        mul_le_mul_of_nonneg_left hexp_neg_err hS_pos.le
      have heq1 : S * -(1 / (4 * (n : ℝ))) = -(S / (4 * (n : ℝ))) := by ring
      have heq2 : S * (exp (-1 / (8 * (n : ℝ))) - 1) = S * exp (-1 / (8 * (n : ℝ))) - S := by ring
      linarith
    · have h1 : S * (exp (1 / (8 * (n : ℝ))) - 1) ≤ S * (1 / (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_pos_err hS_pos.le
      have heq1 : S * (exp (1 / (8 * (n : ℝ))) - 1) = S * exp (1 / (8 * (n : ℝ))) - S := by ring
      have heq2 : S * (1 / (4 * (n : ℝ))) = S / (4 * (n : ℝ)) := by ring
      linarith
  have hR_abs :
      |(stieltjesApproxError x - pureStieltjesApproxError x) - α * S| ≤
        √(2 * π) / (4 * (n : ℝ) * √(log x)) := by
    rw [hR_eq, ← mul_sub, abs_mul, abs_of_nonneg hα0]
    calc
      α * |Q - S| ≤ 1 * (S / (4 * (n : ℝ))) := mul_le_mul hα1 hQ_abs (abs_nonneg _) zero_le_one
      _ = √(2 * π) / (4 * (n : ℝ) * √(log x)) := by
        dsimp [S]; rw [sqrt_div (by positivity)]; ring
  have hfinal : √(2 * π) / (4 * (n : ℝ) * √(log x)) ≤ 2 / log x := by
    have hn_half : log x / 2 ≤ (n : ℝ) := half_log_le_natFloor_log hx
    have hsqrt_log1 : 1 ≤ √(log x) := one_le_sqrt.mpr hlog1
    have hden : 2 * log x ≤ 4 * (n : ℝ) * √(log x) := by
      have h1 : 2 * log x ≤ 4 * (n : ℝ) := by linarith
      have h2 : 4 * (n : ℝ) * 1 ≤ 4 * (n : ℝ) * √(log x) := by gcongr
      linarith
    calc
      √(2 * π) / (4 * (n : ℝ) * √(log x)) ≤ 3 / (2 * log x) :=
        div_le_div₀ (by norm_num) sqrt_two_pi_lt_three.le (by positivity) hden
      _ ≤ 2 / log x := by
        rw [show (3 : ℝ) / (2 * log x) = (3 / 2) * (1 / log x) by ring,
          show (2 : ℝ) / log x = 2 * (1 / log x) by ring]
        linarith [one_div_pos.mpr hlog_pos]
  exact hR_abs.trans hfinal

/-- Signed oscillatory asymptotic expansion for the pure Stieltjes approximation error
(`section2.tex`, `section6.tex`):
$\varepsilon_S(x) - \sqrt{\frac{2\pi}{\log x}} \left(\frac{1}{3} - (\log x -
\lfloor \log x \rfloor_+)\right) = O\left(\frac{1}{\log x}\right)$ as $x \to \infty$. -/
theorem pureStieltjesApproxError_sub_isBigO :
    (fun x : ℝ ↦
      pureStieltjesApproxError x -
        √(2 * π / log x) * (1 / 3 - (log x - (⌊log x⌋₊ : ℝ)))) =O[atTop]
      fun x : ℝ ↦ 1 / log x := by
  have hR :
      (fun x : ℝ ↦
        (stieltjesApproxError x - pureStieltjesApproxError x) -
          (log x - (⌊log x⌋₊ : ℝ)) * √(2 * π / log x)) =O[atTop]
        fun x : ℝ ↦ 1 / log x := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, (eventually_ge_atTop (exp 1)).mono fun x hx ↦ ?_⟩
    have hlog_pos : 0 < log x := lt_of_lt_of_le zero_lt_one (log_ge_one_of_exp_one_le hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlog_pos)]
    calc
      |(stieltjesApproxError x - pureStieltjesApproxError x) -
          (log x - (⌊log x⌋₊ : ℝ)) * √(2 * π / log x)| ≤ 2 / log x :=
        abs_rem_sub_alpha_mul_sqrt_le hx
      _ = 2 * (1 / log x) := by ring
  refine (stieltjesApproxError_sub_isBigO.sub hR).congr' (Eventually.of_forall fun x ↦ ?_)
    EventuallyEq.rfl
  ring

/-- Absolute oscillatory asymptotic expansion for the pure Stieltjes approximation error
(`section2.tex`, `section6.tex`):
$|\varepsilon_S(x)| - \sqrt{\frac{2\pi}{\log x}} \left|\frac{1}{3} - (\log x -
\lfloor \log x \rfloor_+)\right| = O\left(\frac{1}{\log x}\right)$ as $x \to \infty$. -/
theorem abs_pureStieltjesApproxError_sub_isBigO :
    (fun x : ℝ ↦
      |pureStieltjesApproxError x| -
        √(2 * π / log x) * |1 / 3 - (log x - (⌊log x⌋₊ : ℝ))|) =O[atTop]
      fun x : ℝ ↦ 1 / log x := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp pureStieltjesApproxError_sub_isBigO
  rw [Asymptotics.isBigO_iff]
  refine ⟨c, ?_⟩
  filter_upwards [hc] with x hcx
  have hS_nn : 0 ≤ √(2 * π / log x) := sqrt_nonneg _
  rw [Real.norm_eq_abs] at hcx ⊢
  calc
    |(|pureStieltjesApproxError x| -
        √(2 * π / log x) * |1 / 3 - (log x - (⌊log x⌋₊ : ℝ))|)|
      = |(|pureStieltjesApproxError x| -
          |√(2 * π / log x) * (1 / 3 - (log x - (⌊log x⌋₊ : ℝ)))|)| := by
        rw [abs_mul, abs_of_nonneg hS_nn]
    _ ≤ |pureStieltjesApproxError x -
          √(2 * π / log x) * (1 / 3 - (log x - (⌊log x⌋₊ : ℝ)))| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ c * ‖1 / log x‖ := hcx

/-- Integer-floor formulation of the absolute oscillatory asymptotic expansion for the pure
Stieltjes approximation error (`section2.tex`, `section6.tex`):
$|\varepsilon_S(x)| - \sqrt{\frac{2\pi}{\log x}} \left|\frac{1}{3} - (\log x -
\lfloor \log x \rfloor)\right| = O\left(\frac{1}{\log x}\right)$ as $x \to \infty$. -/
theorem abs_pureStieltjesApproxError_sub_isBigO_intFloor :
    (fun x : ℝ ↦
      |pureStieltjesApproxError x| -
        √(2 * π / log x) * |1 / 3 - (log x - (⌊log x⌋ : ℝ))|) =O[atTop]
      fun x : ℝ ↦ 1 / log x := by
  refine abs_pureStieltjesApproxError_sub_isBigO.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [← Int.cast_natCast ⌊log x⌋₊, natFloor_log_eq_intFloor hx]

end Papers.arxiv_2406_12152
end
