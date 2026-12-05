module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Combinatorial sums, series and integrals involving odd harmonic numbers", arXiv:2401.02470,
   https://arxiv.org/abs/2401.02470v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunle Adegoke, Robert Frontczak, and Taras Goy, "Combinatorial sums, series and integrals involving
odd harmonic numbers", arXiv:2401.02470 (arXiv:2401.02470v1), https://arxiv.org/abs/2401.02470v1.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_02470/README.md.
-/

public import Papers.arxiv_2401_02470.LogIntegral

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fibonacci, Lucas, and Gibonacci Odd-Harmonic Series Identities

Formalizes Section 4 (`L512–636`) of Adegoke, Frontczak, and Goy (*Combinatorial sums, series and
integrals involving odd harmonic numbers*, `arXiv:2401.02470v1`) under standard Lean axioms:
* General `s`-identities (`L519–528`) on `|s| < 1 / (4 * \varphi)` for `L_{n+t}, F_{n+t}, G_{n+t}`,
  plus divergence counterexample `not_sec4_printed_s_lt` at `s = -1` for the missing lower bound
  `-1 / (4 * \varphi) < s` (`L517`);
* `Theorem 12` (`\label{12}`, `L531–542`) and `Theorem 13` (`L544–554`) at `s = \pm 1/8`;
* `Theorem 14` (`L556–567`): disproof of printed `L_{n+t}` at `t = 0` (`not_thm14_printed_lucas`)
  and repaired `L_{2n+t}`, `F_{2n+t}`, `G_{2n+t}` series for all `t \in \mathbb{Z}`;
* `Theorem 15` (`L568–577`), `Theorem 16` (`L579–593`), and `Theorem 17` (`\label{61}`,
  `L595–601`);
* `Lemma 5` (`\label{lem.rsoebsn}`, `L603–609`): unconditional plus forms, counterexamples to
  printed minus forms (`not_lem5_printed_even_sub`, `not_lem5_printed_odd_sub`), and signed minus
  forms (`sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow_of_neg`,
  `sqrt_goldenRatio_zpow_sub_sqrt_neg_goldenConj_zpow_of_neg`);
* `Theorem 18` (`L613–625`) and four `12^{-n}` specializations (`L628–636`): counterexamples
  (`not_thm18_printed_lucas_two_zero`, `not_thm18_printed_lucas_two_neg_two`,
  `not_thm18_printed_fib_two_neg_two`) and unified repaired identities for even `r` and `t : ℤ`.

## Source correspondence & errata

* Section 4 (`L512–636`) of `arXiv:2401.02470v1`.
* **Section 4 `s`-range (`L517`)**: prints `s < 1 / (4 * \alpha)` without `-1 / (4 * \alpha) < s`;
  diverges at `s = -1` (`not_sec4_printed_s_lt`).
* **Theorem 14 (`L556–567`)**: prints `L_{n+t}, F_{n+t}, G_{n+t}` instead of `L_{2n+t}, F_{2n+t},
  G_{2n+t}`; disproved at `t = 0` in `not_thm14_printed_lucas`.
* **Lemma 5 (`L603–609`)**: printed minus identities omit `\mathrm{sgn}(r)`, failing at
  `r = -2` (even) and `r = -1` (odd).
* **Theorem 18 (`L613–625`)**: prints spurious factor `L_r` inside `\sqrt{L_r L_{r+2t} + (-1)^t 2}`
  (fails at `(2, 0)`) and omits `\mathrm{sgn}(r + 2t)` on `\sqrt{L_{r+2t} - 2}` (fails at
  `(2, -2)`).
-/

public section

namespace Papers.arxiv_2401_02470

open Filter Finset Real
open scoped BigOperators Topology goldenRatio

/-! ### Private Binet Combination and Golden-Ratio Helpers -/

private noncomputable def chen (x : ℝ) : ℝ :=
  -Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x))

private lemma hasSum_cb_oh_binet {x₁ x₂ c₁ c₂ : ℝ} (hx₁ : |x₁| < 1 / 4) (hx₂ : |x₂| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
        (c₁ * x₁ ^ n + c₂ * x₂ ^ n)) (c₁ * chen x₁ + c₂ * chen x₂) :=
  ((hasSum_centralBinom_mul_oddHarmonic_mul_pow hx₁).mul_left c₁ |>.add
    ((hasSum_centralBinom_mul_oddHarmonic_mul_pow hx₂).mul_left c₂)).congr_fun fun _ ↦ by ring

private lemma hasSum_shift_congr {f g : ℕ → ℝ} {R : ℝ} (hf : HasSum f R) (hf0 : f 0 = 0)
    (hg : ∀ n : ℕ, f (n + 1) = g n) : HasSum g R := by
  have hs := (hasSum_nat_add_iff' 1).mpr hf
  simp only [sum_range_one, hf0, sub_zero] at hs
  exact hs.congr_fun fun n ↦ (hg n).symm

private lemma hasSum_alt_shift_congr {f g : ℕ → ℝ} {R : ℝ} (hf : HasSum f (-R)) (hf0 : f 0 = 0)
    (hg : ∀ n : ℕ, -f (n + 1) = g n) : HasSum g R :=
  hasSum_shift_congr (by simpa only [neg_neg] using hf.neg) (by simp [hf0]) hg

private lemma hasSum_cb_oh_lucas (s : ℝ) (m t : ℤ) {R : ℝ}
    (h1 : |s * φ ^ m| < 1 / 4) (h2 : |s * ψ ^ m| < 1 / 4)
    (hR : φ ^ t * chen (s * φ ^ m) + ψ ^ t * chen (s * ψ ^ m) = R) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 * s ^ n *
        (Int.lucas (m * (n : ℤ) + t) : ℝ)) R := by
  rw [← hR]
  refine (hasSum_cb_oh_binet (c₁ := φ ^ t) (c₂ := ψ ^ t) h1 h2).congr_fun fun n ↦ ?_
  rw [coe_lucas_eq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, mul_pow, mul_pow]; ring

private lemma hasSum_cb_oh_fib (s : ℝ) (m t : ℤ) {R : ℝ}
    (h1 : |s * φ ^ m| < 1 / 4) (h2 : |s * ψ ^ m| < 1 / 4)
    (hR : φ ^ t * chen (s * φ ^ m) - ψ ^ t * chen (s * ψ ^ m) = √5 * R) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 * s ^ n *
        (Int.fib (m * (n : ℤ) + t) : ℝ)) R := by
  have hdiv : (φ ^ t / √5) * chen (s * φ ^ m) + (-ψ ^ t / √5) * chen (s * ψ ^ m) = R := by
    calc _ = (φ ^ t * chen (s * φ ^ m) - ψ ^ t * chen (s * ψ ^ m)) / √5 := by ring
      _ = R := by rw [hR]; exact mul_div_cancel_left₀ R (by positivity)
  rw [← hdiv]
  refine (hasSum_cb_oh_binet (c₁ := φ ^ t / √5) (c₂ := -ψ ^ t / √5) h1 h2).congr_fun fun n ↦ ?_
  rw [Real.coe_intFib_eq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, mul_pow, mul_pow]; ring

private lemma hasSum_gib_add (a b : ℝ) {lhs f₁ f₂ : ℕ → ℝ} {R₁ R₂ R : ℝ}
    (h₁ : HasSum f₁ R₁) (h₂ : HasSum f₂ R₂)
    (hL : ∀ n, a * f₁ n + b * f₂ n = lhs n) (hR : a * R₁ + b * R₂ = R) : HasSum lhs R := by
  rw [← hR]; exact ((h₁.mul_left a).add (h₂.mul_left b)).congr_fun fun n ↦ (hL n).symm

private lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sqrt4_eq : √4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma sqrt10_eq : √10 = √2 * √5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.sqrt_mul (by norm_num)]
private lemma sqrt15_eq : √15 = √3 * √5 := by
  rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.sqrt_mul (by norm_num)]
private lemma sqrt5_mul_fib (t : ℤ) : √5 * (Int.fib t : ℝ) = φ ^ t - ψ ^ t := by
  rw [Real.coe_intFib_eq]; exact mul_div_cancel₀ _ (by positivity)
private lemma zpow_add_one_phi (t : ℤ) : φ ^ (t + 1) = φ ^ t * φ := by
  rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one]
private lemma zpow_add_one_psi (t : ℤ) : ψ ^ (t + 1) = ψ ^ t * ψ := by
  rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one]
private lemma zpow_sub_one_phi (t : ℤ) : φ ^ (t - 1) = -ψ * φ ^ t := by
  rw [zpow_sub₀ Real.goldenRatio_ne_zero, zpow_one, div_eq_mul_inv, Real.inv_goldenRatio]; ring
private lemma zpow_sub_one_psi (t : ℤ) : ψ ^ (t - 1) = -φ * ψ ^ t := by
  rw [zpow_sub₀ Real.goldenConj_ne_zero, zpow_one, div_eq_mul_inv, Real.inv_goldenConj]; ring

private lemma add_mul_lucas_eq_gibonacci (a b : ℝ) (k : ℤ) :
    a * (Int.lucas (k - 1) : ℝ) + b * (Int.lucas k : ℝ) =
      gibonacci a b (k + 1) + gibonacci a b (k - 1) := by
  simp only [Int.lucas_eq_fib_sub_one_add_fib_add_one, gibonacci_def]; push_cast
  rw [show k + 1 - 1 = k by ring, show k - 1 - 1 = k - 2 by ring]; ring

private lemma gib_fl_comb (a b c₁ c₂ : ℝ) (t : ℤ) :
    a * (c₁ * (Int.fib t : ℝ) + c₂ * (Int.lucas t : ℝ)) +
      b * (c₁ * (Int.fib (t + 1) : ℝ) + c₂ * (Int.lucas (t + 1) : ℝ)) =
    c₁ * gibonacci a b (t + 1) + c₂ * (gibonacci a b (t + 2) + gibonacci a b t) := by
  have hG : a * (Int.fib t : ℝ) + b * (Int.fib (t + 1) : ℝ) = gibonacci a b (t + 1) := by
    simp [gibonacci_def]
  have hL := add_mul_lucas_eq_gibonacci a b (t + 1)
  rw [show t + 1 - 1 = t by ring, show t + 1 + 1 = t + 2 by ring] at hL
  linear_combination c₁ * hG + c₂ * hL

private lemma gib_phi_lucas_comb (a b K L₁ L₂ : ℝ) (u₁ u₂ v : ℤ) :
    a * (K * ((φ ^ (u₁ - 1) + (Int.lucas (v - 1) : ℝ)) * L₁ +
        (φ ^ (u₂ - 1) - (Int.lucas (v - 1) : ℝ)) * L₂)) +
      b * (K * ((φ ^ u₁ + (Int.lucas v : ℝ)) * L₁ + (φ ^ u₂ - (Int.lucas v : ℝ)) * L₂)) =
    K * ((φ ^ (u₁ - 1) * (b * φ + a) + gibonacci a b (v + 1) + gibonacci a b (v - 1)) * L₁ +
      (φ ^ (u₂ - 1) * (b * φ + a) - gibonacci a b (v + 1) - gibonacci a b (v - 1)) * L₂) := by
  have hL := add_mul_lucas_eq_gibonacci a b v
  have hP1 : a * φ ^ (u₁ - 1) + b * φ ^ u₁ = φ ^ (u₁ - 1) * (b * φ + a) := by
    rw [show u₁ = (u₁ - 1) + 1 by ring, zpow_add_one_phi]; ring
  have hP2 : a * φ ^ (u₂ - 1) + b * φ ^ u₂ = φ ^ (u₂ - 1) * (b * φ + a) := by
    rw [show u₂ = (u₂ - 1) + 1 by ring, zpow_add_one_phi]; ring
  linear_combination (K * L₁) * (hP1 + hL) + (K * L₂) * (hP2 - hL)

private lemma abs_mul_phi_lt {s : ℝ} (hs : |s| < 1 / (4 * φ)) : |s * φ ^ (1 : ℤ)| < 1 / 4 := by
  rw [zpow_one, abs_mul, abs_of_pos Real.goldenRatio_pos,
    ← lt_div_iff₀ Real.goldenRatio_pos, div_div]; exact hs

private lemma abs_mul_psi_lt {s : ℝ} (hs : |s| < 1 / (4 * φ)) : |s * ψ ^ (1 : ℤ)| < 1 / 4 := by
  have hpsi : |ψ| < φ := by
    rw [abs_of_neg Real.goldenConj_neg]
    linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
  rw [zpow_one, abs_mul]
  calc |s| * |ψ| ≤ |s| * φ := mul_le_mul_of_nonneg_left hpsi.le (abs_nonneg s)
    _ < (1 / (4 * φ)) * φ := mul_lt_mul_of_pos_right hs Real.goldenRatio_pos
    _ = 1 / 4 := by field_simp [Real.goldenRatio_ne_zero]

private lemma abs_div_lt (k : ℝ) (hk : 8 ≤ |k|) : |1 / k| < 1 / (4 * φ) := by
  rw [one_div, abs_inv, ← one_div]
  refine one_div_lt_one_div_of_lt (show (0 : ℝ) < 4 * φ by positivity) ?_
  have : 4 * φ < 8 := by linarith [Real.goldenRatio_lt_two]
  linarith

private lemma abs_div_phi_sq_lt (k : ℝ) (hk : 12 ≤ |k|) : |1 / k * φ ^ (2 : ℤ)| < 1 / 4 := by
  rw [zpow_ofNat, abs_mul, abs_div, abs_one,
    abs_of_pos (sq_pos_of_ne_zero Real.goldenRatio_ne_zero)]
  have hsq : φ ^ 2 < 3 := by linarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]
  rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma abs_div_psi_sq_lt (k : ℝ) (hk : 12 ≤ |k|) : |1 / k * ψ ^ (2 : ℤ)| < 1 / 4 := by
  rw [zpow_ofNat, abs_mul, abs_div, abs_one, abs_of_nonneg (sq_nonneg ψ)]
  have h1 : |ψ| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, by linarith [Real.goldenConj_neg]⟩
  have hsq : ψ ^ 2 < 1 := by rw [← sq_abs ψ]; nlinarith [abs_nonneg ψ]
  rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma two_add_goldenConj_eq_div_sq : 2 + ψ = (φ + 2) / φ ^ 2 := by
  refine (eq_div_iff (pow_ne_zero 2 Real.goldenRatio_ne_zero)).mpr ?_
  rw [Real.goldenRatio_sq, show 2 + ψ = 3 - φ by linarith [Real.goldenRatio_add_goldenConj]]
  nlinarith [Real.goldenRatio_sq]

private lemma goldenRatio_zpow_mul_goldenConj_zpow (r : ℤ) : φ ^ r * ψ ^ r = (-1 : ℝ) ^ r := by
  rw [← mul_zpow, Real.goldenRatio_mul_goldenConj]

private lemma chen_sq_div_phi (k : ℝ) (hk : 0 < k) {x : ℝ} (hx : 1 - 4 * x = ψ ^ 2 / k) :
    chen x = √k / 2 * φ * (2 * Real.log φ + Real.log k) := by
  have hrt : Real.sqrt (ψ ^ 2 / k) = -ψ / √k := by
    rw [Real.sqrt_div (sq_nonneg ψ), show ψ ^ 2 = (-ψ) ^ 2 by ring,
      Real.sqrt_sq (neg_pos.mpr Real.goldenConj_neg).le]
  have hlog : Real.log (ψ ^ 2 / k) = -2 * Real.log φ - Real.log k := by
    rw [Real.log_div (pow_ne_zero 2 Real.goldenConj_ne_zero) hk.ne', show ψ ^ 2 = (-ψ) ^ 2 by ring,
      Real.log_pow, ← Real.inv_goldenRatio, Real.log_inv]; push_cast; ring
  have hinv : (-ψ)⁻¹ = φ := by rw [← Real.inv_goldenRatio, inv_inv]
  rw [chen, hx, hrt, hlog, show 2 * (-ψ / √k) = (2 * (-ψ)) / √k by ring,
    div_div_eq_mul_div, div_eq_mul_inv, mul_inv, hinv]; ring

private lemma chen_sq_div_psi (k : ℝ) (hk : 0 < k) {x : ℝ} (hx : 1 - 4 * x = φ ^ 2 / k) :
    chen x = √k / 2 * (-ψ) * (-2 * Real.log φ + Real.log k) := by
  have hrt : Real.sqrt (φ ^ 2 / k) = φ / √k := by
    rw [Real.sqrt_div (sq_nonneg φ), Real.sqrt_sq Real.goldenRatio_pos.le]
  have hlog : Real.log (φ ^ 2 / k) = 2 * Real.log φ - Real.log k := by
    rw [Real.log_div (pow_ne_zero 2 Real.goldenRatio_ne_zero) hk.ne', Real.log_pow]; push_cast; ring
  rw [chen, hx, hrt, hlog, show 2 * (φ / √k) = (2 * φ) / √k by ring,
    div_div_eq_mul_div, div_eq_mul_inv, mul_inv, Real.inv_goldenRatio]; ring

private lemma chen_add_two_div (k : ℝ) (hk : 0 < k) {x : ℝ} (hx : 1 - 4 * x = (φ + 2) / k) :
    chen x = -√k / (2 * Real.sqrt (φ + 2)) * (Real.log (√5 / k) + Real.log φ) := by
  have hrt : Real.sqrt ((φ + 2) / k) = Real.sqrt (φ + 2) / √k :=
    Real.sqrt_div (by linarith [Real.goldenRatio_pos]) k
  have hlog : Real.log ((φ + 2) / k) = Real.log (√5 / k) + Real.log φ := by
    rw [goldenRatio_add_two, show √5 * φ / k = (√5 / k) * φ by ring,
      Real.log_mul (by positivity) Real.goldenRatio_ne_zero]
  rw [chen, hx, hrt, hlog, show 2 * (Real.sqrt (φ + 2) / √k) = (2 * Real.sqrt (φ + 2)) / √k by ring,
    div_div_eq_mul_div]; ring

private lemma chen_add_two_div_sq (k : ℝ) (hk : 0 < k) {x : ℝ}
    (hx : 1 - 4 * x = (φ + 2) / (k * φ ^ 2)) :
    chen x = -√k * φ / (2 * Real.sqrt (φ + 2)) * (Real.log (√5 / k) - Real.log φ) := by
  have hrt : Real.sqrt ((φ + 2) / (k * φ ^ 2)) = Real.sqrt (φ + 2) / (√k * φ) := by
    rw [Real.sqrt_div (by linarith [Real.goldenRatio_pos]), Real.sqrt_mul hk.le,
      Real.sqrt_sq Real.goldenRatio_pos.le]
  have hlog : Real.log ((φ + 2) / (k * φ ^ 2)) = Real.log (√5 / k) - Real.log φ := by
    have hdiv : (φ + 2) / (k * φ ^ 2) = (√5 / k) / φ := by
      rw [goldenRatio_add_two]; field_simp [Real.goldenRatio_ne_zero]
    rw [hdiv, Real.log_div (by positivity) Real.goldenRatio_ne_zero]
  rw [chen, hx, hrt, hlog,
    show 2 * (Real.sqrt (φ + 2) / (√k * φ)) = (2 * Real.sqrt (φ + 2)) / (√k * φ) by ring,
    div_div_eq_mul_div]; ring

/-! ### General `s`-Identities (`L519–528`) -/

/-- General Lucas–odd-harmonic series (`Section 4`, `L519`). -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_lucas {s : ℝ} (hs : |s| < 1 / (4 * φ)) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) * s ^ (n + 1) *
        Harmonic.oddHarmonic (n + 1) 1 * (Int.lucas ((n : ℤ) + 1 + t) : ℝ))
      (-1 / 2 * (φ ^ t * Real.log (1 - 4 * s * φ) / Real.sqrt (1 - 4 * s * φ) +
          ψ ^ t * Real.log (1 - 4 * s * ψ) / Real.sqrt (1 - 4 * s * ψ))) := by
  refine hasSum_shift_congr (hasSum_cb_oh_lucas s 1 t (abs_mul_phi_lt hs) (abs_mul_psi_lt hs) ?_)
    (by simp) fun _ ↦ by push_cast; ring
  simp only [chen, zpow_one, show 4 * (s * φ) = 4 * s * φ by ring,
    show 4 * (s * ψ) = 4 * s * ψ by ring]; ring

/-- General Fibonacci–odd-harmonic series (`Section 4`, `L521`). -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_fib {s : ℝ} (hs : |s| < 1 / (4 * φ)) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) * s ^ (n + 1) *
        Harmonic.oddHarmonic (n + 1) 1 * (Int.fib ((n : ℤ) + 1 + t) : ℝ))
      (-√5 / 10 * (φ ^ t * Real.log (1 - 4 * s * φ) / Real.sqrt (1 - 4 * s * φ) -
          ψ ^ t * Real.log (1 - 4 * s * ψ) / Real.sqrt (1 - 4 * s * ψ))) := by
  refine hasSum_shift_congr (hasSum_cb_oh_fib s 1 t (abs_mul_phi_lt hs) (abs_mul_psi_lt hs) ?_)
    (by simp) fun _ ↦ by push_cast; ring
  simp only [chen, zpow_one, show 4 * (s * φ) = 4 * s * φ by ring,
    show 4 * (s * ψ) = 4 * s * ψ by ring]
  have h5 : √5 * (-√5 / 10) = -1 / 2 := by
    rw [show √5 * (-√5 / 10) = -(√5 ^ 2) / 10 by ring, sqrt5_sq]; norm_num
  rw [← mul_assoc, h5]; ring

/-- General gibonacci–odd-harmonic series (`Section 4`, `L526`). -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_gibonacci {s : ℝ} (hs : |s| < 1 / (4 * φ))
    (a b : ℝ) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) * s ^ (n + 1) *
        Harmonic.oddHarmonic (n + 1) 1 * gibonacci a b ((n : ℤ) + 1 + t))
      (-√5 / 10 * ((b - a * ψ) * φ ^ t / Real.sqrt (1 - 4 * s * φ) * Real.log (1 - 4 * s * φ) -
          (b - a * φ) * ψ ^ t / Real.sqrt (1 - 4 * s * ψ) * Real.log (1 - 4 * s * ψ))) := by
  refine hasSum_gib_add a b (hasSum_centralBinom_mul_oddHarmonic_mul_fib hs (t - 1))
    (hasSum_centralBinom_mul_oddHarmonic_mul_fib hs t)
    (fun _ ↦ by rw [gibonacci_def, add_sub_assoc]; ring) ?_
  have hphi : a * φ ^ (t - 1) + b * φ ^ t = (b - a * ψ) * φ ^ t := by rw [zpow_sub_one_phi]; ring
  have hpsi : a * ψ ^ (t - 1) + b * ψ ^ t = (b - a * φ) * ψ ^ t := by rw [zpow_sub_one_psi]; ring
  linear_combination (-√5 / 10 * Real.log (1 - 4 * s * φ) / Real.sqrt (1 - 4 * s * φ)) * hphi +
    (√5 / 10 * Real.log (1 - 4 * s * ψ) / Real.sqrt (1 - 4 * s * ψ)) * hpsi

/-- **Erratum (`Section 4`, `L517`)**: omitting `-1 / (4 * φ) < s` allows `s = -1`, where the
Lucas series (`L519`) diverges (shown here at `t = 0`). -/
theorem not_sec4_printed_s_lt :
    ¬ ∃ R : ℝ, HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) * (-1 : ℝ) ^ (n + 1) *
        Harmonic.oddHarmonic (n + 1) 1 * (Int.lucas ((n : ℤ) + 1) : ℝ)) R := by
  rintro ⟨R, hR⟩
  have ht := hR.summable.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    mul_one] at hlt
  have hcb : (1 : ℝ) ≤ (Nat.centralBinom (N + 1) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.centralBinom_pos (N + 1))
  have hoh : (1 : ℝ) ≤ Harmonic.oddHarmonic (N + 1) 1 := by
    have h1 : Harmonic.oddHarmonic 1 1 = 1 := by simp [oddHarmonic_one_succ]
    linarith [Harmonic.oddHarmonic_mono_left (by omega : 1 ≤ N + 1) 1]
  have hluc : (1 : ℝ) ≤ (Int.lucas ((N : ℤ) + 1) : ℝ) := by
    exact_mod_cast lucas_pos_of_nonneg (by positivity : (0 : ℤ) ≤ (N : ℤ) + 1)
  have habs_cb : |(Nat.centralBinom (N + 1) : ℝ)| = (Nat.centralBinom (N + 1) : ℝ) :=
    abs_of_nonneg (by positivity)
  have habs_oh : |Harmonic.oddHarmonic (N + 1) 1| = Harmonic.oddHarmonic (N + 1) 1 :=
    abs_of_nonneg (Harmonic.oddHarmonic_nonneg _ 1)
  have habs_luc : |(Int.lucas ((N : ℤ) + 1) : ℝ)| = (Int.lucas ((N : ℤ) + 1) : ℝ) :=
    abs_of_nonneg (by linarith)
  rw [habs_cb, habs_oh, habs_luc] at hlt
  have hprod : (1 : ℝ) ≤ (Nat.centralBinom (N + 1) : ℝ) * Harmonic.oddHarmonic (N + 1) 1 *
      (Int.lucas ((N : ℤ) + 1) : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcb hoh) hluc
  linarith

/-! ### Theorem 12 (`L531–542`) -/

/-- **Theorem 12** (`Section 4`, `L534`, Lucas case). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_eight_pow_mul_lucas (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 8 ^ (n + 1)) * (Int.lucas ((n : ℤ) + 1 + t) : ℝ))
      (√2 * (Int.lucas (t + 1) : ℝ) * Real.log φ +
        √10 * Real.log 2 / 2 * (Int.fib (t + 1) : ℝ)) := by
  have hlt := abs_div_lt 8 (by norm_num)
  refine hasSum_shift_congr (hasSum_cb_oh_lucas (1 / 8) 1 t (abs_mul_phi_lt hlt)
    (abs_mul_psi_lt hlt) ?_) (by simp) fun _ ↦ by rw [one_div, inv_pow]; push_cast; ring
  simp only [zpow_one]
  rw [chen_sq_div_phi 2 (by norm_num)
      (by linarith [Real.goldenRatio_add_goldenConj, Real.goldenConj_sq]),
    chen_sq_div_psi 2 (by norm_num)
      (by linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sq]),
    sqrt10_eq, show √2 * √5 * Real.log 2 / 2 * (Int.fib (t + 1) : ℝ) =
      √2 / 2 * Real.log 2 * (√5 * (Int.fib (t + 1) : ℝ)) by ring,
    sqrt5_mul_fib, coe_lucas_eq, zpow_add_one_phi, zpow_add_one_psi]; ring

/-- **Theorem 12** (`Section 4`, `L536`, Fibonacci case). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_eight_pow_mul_fib (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 8 ^ (n + 1)) * (Int.fib ((n : ℤ) + 1 + t) : ℝ))
      (√2 * (Int.fib (t + 1) : ℝ) * Real.log φ + Real.log 2 / √10 * (Int.lucas (t + 1) : ℝ)) := by
  have hlt := abs_div_lt 8 (by norm_num)
  refine hasSum_shift_congr (hasSum_cb_oh_fib (1 / 8) 1 t (abs_mul_phi_lt hlt)
    (abs_mul_psi_lt hlt) ?_) (by simp) fun _ ↦ by rw [one_div, inv_pow]; push_cast; ring
  simp only [zpow_one]
  rw [chen_sq_div_phi 2 (by norm_num)
      (by linarith [Real.goldenRatio_add_goldenConj, Real.goldenConj_sq]),
    chen_sq_div_psi 2 (by norm_num)
      (by linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sq])]
  have hR : √5 * (√2 * (Int.fib (t + 1) : ℝ) * Real.log φ +
        Real.log 2 / √10 * (Int.lucas (t + 1) : ℝ)) =
      √2 * (√5 * (Int.fib (t + 1) : ℝ)) * Real.log φ +
        √2 / 2 * Real.log 2 * (Int.lucas (t + 1) : ℝ) := by
    rw [sqrt10_eq]; field_simp [show (√2 : ℝ) ≠ 0 by positivity, show (√5 : ℝ) ≠ 0 by positivity]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hR, sqrt5_mul_fib, coe_lucas_eq, zpow_add_one_phi, zpow_add_one_psi]; ring

/-- **Theorem 12** (`Section 4`, `L540`, gibonacci case). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_eight_pow_mul_gibonacci (a b : ℝ) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 8 ^ (n + 1)) * gibonacci a b ((n : ℤ) + 1 + t))
      (√2 * gibonacci a b (t + 1) * Real.log φ +
        Real.log 2 / √10 * (gibonacci a b (t + 2) + gibonacci a b t)) := by
  refine hasSum_gib_add a b (hasSum_centralBinom_mul_oddHarmonic_div_eight_pow_mul_fib (t - 1))
    (hasSum_centralBinom_mul_oddHarmonic_div_eight_pow_mul_fib t)
    (fun _ ↦ by rw [gibonacci_def, add_sub_assoc]; ring) ?_
  rw [show t - 1 + 1 = t by ring]
  linear_combination gib_fl_comb a b (√2 * Real.log φ) (Real.log 2 / √10) t

/-! ### Theorem 13 (`L544–554`) -/

private lemma thm13_chen_phi :
    chen ((1 / (-8 : ℝ)) * φ) = -√2 / (2 * Real.sqrt (φ + 2)) * (Real.log (√5 / 2) + Real.log φ) :=
  chen_add_two_div 2 (by norm_num) (by ring)

private lemma thm13_chen_psi :
    chen ((1 / (-8 : ℝ)) * ψ) =
      -√2 * φ / (2 * Real.sqrt (φ + 2)) * (Real.log (√5 / 2) - Real.log φ) :=
  chen_add_two_div_sq 2 (by norm_num) (by
    rw [show 1 - 4 * ((1 / (-8 : ℝ)) * ψ) = (2 + ψ) / 2 by ring, two_add_goldenConj_eq_div_sq,
      div_div, mul_comm (φ ^ 2) 2])

private lemma thm13_coeff_one (t : ℤ) :
    φ ^ (t + 1) - (Int.lucas (t - 1) : ℝ) = φ ^ t + φ * ψ ^ t := by
  rw [coe_lucas_eq, zpow_add_one_phi, zpow_sub_one_phi, zpow_sub_one_psi]
  calc _ = φ ^ t * (φ + ψ) + φ * ψ ^ t := by ring
    _ = _ := by rw [Real.goldenRatio_add_goldenConj, mul_one]

private lemma thm13_coeff_two (t : ℤ) :
    φ ^ (t - 2) + (Int.lucas (t - 1) : ℝ) = φ ^ t - φ * ψ ^ t := by
  rw [coe_lucas_eq, show t - 2 = t - 1 - 1 by ring, zpow_sub_one_phi, zpow_sub_one_phi,
    zpow_sub_one_psi]
  calc _ = φ ^ t * (ψ ^ 2 - ψ) - φ * ψ ^ t := by ring
    _ = _ := by rw [Real.goldenConj_sq]; ring

/-- **Theorem 13** (`Section 4`, `L547`, Lucas case). -/
theorem hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_eight_pow_mul_lucas (t : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 8 ^ (n + 1)) * (Int.lucas ((n : ℤ) + 1 + t) : ℝ))
      (√2 / (2 * Real.sqrt (φ + 2)) * ((φ ^ (t + 1) - (Int.lucas (t - 1) : ℝ)) * Real.log (√5 / 2) +
          (φ ^ (t - 2) + (Int.lucas (t - 1) : ℝ)) * Real.log φ)) := by
  have hlt := abs_div_lt (-8) (by norm_num)
  refine hasSum_alt_shift_congr (hasSum_cb_oh_lucas (1 / (-8)) 1 t (abs_mul_phi_lt hlt)
    (abs_mul_psi_lt hlt) ?_) (by simp) fun n ↦ by
    rw [show (1 / (-8 : ℝ)) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) / 8 ^ (n + 1) by
      rw [div_neg, ← neg_div, div_pow]]
    rw [pow_succ (-1 : ℝ) n]; push_cast; ring
  simp only [zpow_one, thm13_chen_phi, thm13_chen_psi, thm13_coeff_one, thm13_coeff_two]; ring

/-- **Theorem 13** (`Section 4`, `L548`, Fibonacci case). -/
theorem hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_eight_pow_mul_fib (t : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 8 ^ (n + 1)) * (Int.fib ((n : ℤ) + 1 + t) : ℝ))
      (√10 / (10 * Real.sqrt (φ + 2)) *
        ((φ ^ (t - 2) + (Int.lucas (t - 1) : ℝ)) * Real.log (√5 / 2) +
          (φ ^ (t + 1) - (Int.lucas (t - 1) : ℝ)) * Real.log φ)) := by
  have hlt := abs_div_lt (-8) (by norm_num)
  refine hasSum_alt_shift_congr (hasSum_cb_oh_fib (1 / (-8)) 1 t (abs_mul_phi_lt hlt)
    (abs_mul_psi_lt hlt) ?_) (by simp) fun n ↦ by
    rw [show (1 / (-8 : ℝ)) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) / 8 ^ (n + 1) by
      rw [div_neg, ← neg_div, div_pow]]
    rw [pow_succ (-1 : ℝ) n]; push_cast; ring
  simp only [zpow_one, thm13_chen_phi, thm13_chen_psi, thm13_coeff_one, thm13_coeff_two]
  have h5 : √5 * (√10 / (10 * Real.sqrt (φ + 2))) = √2 / (2 * Real.sqrt (φ + 2)) := by
    rw [sqrt10_eq, show √5 * (√2 * √5 / (10 * Real.sqrt (φ + 2))) =
        √2 * √5 ^ 2 / (10 * Real.sqrt (φ + 2)) by ring, sqrt5_sq]; ring
  rw [mul_neg, ← mul_assoc √5, h5]; ring

/-- **Theorem 13** (`Section 4`, `L552–553`, gibonacci case). -/
theorem hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_eight_pow_mul_gibonacci
    (a b : ℝ) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 8 ^ (n + 1)) * gibonacci a b ((n : ℤ) + 1 + t))
      (√10 / (10 * Real.sqrt (φ + 2)) *
        ((φ ^ (t - 3) * (b * φ + a) + gibonacci a b t + gibonacci a b (t - 2)) *
            Real.log (√5 / 2) +
          (φ ^ t * (b * φ + a) - gibonacci a b t - gibonacci a b (t - 2)) * Real.log φ)) := by
  refine hasSum_gib_add a b
    (hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_eight_pow_mul_fib (t - 1))
    (hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_eight_pow_mul_fib t)
    (fun _ ↦ by rw [gibonacci_def, add_sub_assoc]; ring) ?_
  have hc := gib_phi_lucas_comb a b (√10 / (10 * Real.sqrt (φ + 2))) (Real.log (√5 / 2))
    (Real.log φ) (t - 2) (t + 1) (t - 1)
  rw [show t - 2 - 1 = t - 3 by ring, show t + 1 - 1 = t by ring, show t - 1 + 1 = t by ring,
    show t - 1 - 1 = t - 2 by ring] at hc
  rw [show t - 1 - 2 = t - 3 by ring, show t - 1 - 1 = t - 2 by ring, show t - 1 + 1 = t by ring]
  linear_combination hc

/-! ### Theorem 14 (`L556–567`, Erratum + Repaired Form) -/

private lemma thm14_chen_phi :
    chen ((1 / 16 : ℝ) * φ ^ (2 : ℤ)) =
      φ / Real.sqrt (φ + 2) * (Real.log φ - Real.log (√5 / 4)) := by
  have h1 : 1 - 4 * ((1 / 16 : ℝ) * φ ^ (2 : ℤ)) = (φ + 2) / (4 * φ ^ 2) := by
    rw [show 1 - 4 * ((1 / 16 : ℝ) * φ ^ (2 : ℤ)) = (2 + ψ) / 4 by
        rw [zpow_ofNat]; linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sq],
      two_add_goldenConj_eq_div_sq, div_div, mul_comm (φ ^ 2) 4]
  rw [chen_add_two_div_sq 4 (by norm_num) h1, sqrt4_eq]; ring

private lemma thm14_chen_psi :
    chen ((1 / 16 : ℝ) * ψ ^ (2 : ℤ)) =
      -1 / Real.sqrt (φ + 2) * (Real.log φ + Real.log (√5 / 4)) := by
  have h1 : 1 - 4 * ((1 / 16 : ℝ) * ψ ^ (2 : ℤ)) = (φ + 2) / 4 := by
    rw [zpow_ofNat]; linarith [Real.goldenRatio_add_goldenConj, Real.goldenConj_sq]
  rw [chen_add_two_div 4 (by norm_num) h1, sqrt4_eq]; ring

private lemma thm14_coeff_one (t : ℤ) : φ ^ (t + 2) - (Int.lucas t : ℝ) = φ ^ (t + 1) - ψ ^ t := by
  rw [coe_lucas_eq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add_one_phi, zpow_ofNat]
  linear_combination φ ^ t * Real.goldenRatio_sq

private lemma thm14_coeff_two (t : ℤ) : φ ^ (t - 1) + (Int.lucas t : ℝ) = φ ^ (t + 1) + ψ ^ t := by
  rw [coe_lucas_eq, zpow_sub_one_phi, zpow_add_one_phi]
  linear_combination φ ^ t * Real.goldenRatio_add_goldenConj

/-- **Repaired Theorem 14** (`Section 4`, `L559`, Lucas case, $L_{2n+t}$). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_lucas_two_mul_add (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 16 ^ (n + 1)) * (Int.lucas (2 * ((n : ℤ) + 1) + t) : ℝ))
      (1 / Real.sqrt (φ + 2) * ((φ ^ (t + 2) - (Int.lucas t : ℝ)) * Real.log φ -
          (φ ^ (t - 1) + (Int.lucas t : ℝ)) * Real.log (√5 / 4))) := by
  refine hasSum_shift_congr (hasSum_cb_oh_lucas (1 / 16) 2 t (abs_div_phi_sq_lt 16 (by norm_num))
    (abs_div_psi_sq_lt 16 (by norm_num)) ?_) (by simp) fun _ ↦ by
    rw [one_div, inv_pow]; push_cast; ring
  rw [thm14_chen_phi, thm14_chen_psi, thm14_coeff_one, thm14_coeff_two, zpow_add_one_phi]; ring

/-- **Erratum (`Theorem 14`, `L559`)**: printed $L_{n+t}$ strictly underestimates RHS at $t = 0$. -/
theorem not_thm14_printed_lucas :
    ¬ HasSum (fun n : ℕ ↦
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / 16 ^ n * (Int.lucas n : ℝ))
      (1 / Real.sqrt (φ + 2) * ((φ ^ 2 - (Int.lucas 0 : ℝ)) * Real.log φ -
          (φ ^ (-1 : ℤ) + (Int.lucas 0 : ℝ)) * Real.log (√5 / 4))) := by
  intro hprint
  have hrep := hasSum_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_lucas_two_mul_add 0
  simp only [add_zero, zero_add, zero_sub, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    at hrep
  have hrep0 : HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / 16 ^ n *
        (Int.lucas (2 * (n : ℤ)) : ℝ))
      (1 / Real.sqrt (φ + 2) * ((φ ^ 2 - (Int.lucas 0 : ℝ)) * Real.log φ -
        (φ ^ (-1 : ℤ) + (Int.lucas 0 : ℝ)) * Real.log (√5 / 4))) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [sum_range_one, Nat.cast_zero, Harmonic.oddHarmonic_zero_left, mul_zero, zero_div,
      zero_mul, sub_zero]
    exact hrep.congr_fun fun _ ↦ by push_cast; ring
  have hstep : ∀ k : ℕ, 1 ≤ k → Int.lucas (k : ℤ) ≤ Int.lucas ((k + 1 : ℕ) : ℤ) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring, Int.lucas_add_two]
    have := lucas_pos_of_nonneg (Int.natCast_nonneg m); push_cast; omega
  have hmono : ∀ n d : ℕ, 1 ≤ n → Int.lucas (n : ℤ) ≤ Int.lucas (((n + d : ℕ) : ℤ)) :=
    fun n d hn ↦ by
    induction d with | zero => simp | succ d ih => exact ih.trans (hstep (n + d) (by omega))
  have hlt :
      (∑' n : ℕ, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / 16 ^ n * (Int.lucas n : ℝ)) <
        ∑' n : ℕ, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / 16 ^ n *
          (Int.lucas (2 * (n : ℤ)) : ℝ) := by
    refine Summable.tsum_lt_tsum_of_nonneg (i := 1) (fun n ↦ ?_) (fun n ↦ ?_) ?_ hrep0.summable
    · rcases n with _ | n
      · simp
      · have := lucas_pos_of_nonneg (Int.natCast_nonneg (n + 1))
        have := Harmonic.oddHarmonic_nonneg (n + 1) 1; positivity
    · rcases n with _ | n
      · simp
      · have hle : (Int.lucas ((n + 1 : ℕ) : ℤ) : ℝ) ≤ (Int.lucas (2 * ((n + 1 : ℕ) : ℤ)) : ℝ) :=
          Int.cast_le.mpr (by simpa [two_mul] using hmono (n + 1) (n + 1) (by omega))
        have := Harmonic.oddHarmonic_nonneg (n + 1) 1
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    · norm_num [Nat.centralBinom]
  rw [hprint.tsum_eq, hrep0.tsum_eq] at hlt; exact lt_irrefl _ hlt

/-- **Repaired Theorem 14** (`Section 4`, `L560`, Fibonacci case, $F_{2n+t}$). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_fib_two_mul_add (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 16 ^ (n + 1)) * (Int.fib (2 * ((n : ℤ) + 1) + t) : ℝ))
      (√5 / (5 * Real.sqrt (φ + 2)) * ((φ ^ (t - 1) + (Int.lucas t : ℝ)) * Real.log φ -
          (φ ^ (t + 2) - (Int.lucas t : ℝ)) * Real.log (√5 / 4))) := by
  refine hasSum_shift_congr (hasSum_cb_oh_fib (1 / 16) 2 t (abs_div_phi_sq_lt 16 (by norm_num))
    (abs_div_psi_sq_lt 16 (by norm_num)) ?_) (by simp) fun _ ↦ by
    rw [one_div, inv_pow]; push_cast; ring
  rw [thm14_chen_phi, thm14_chen_psi, thm14_coeff_one, thm14_coeff_two, zpow_add_one_phi]
  have h5 : √5 * (√5 / (5 * Real.sqrt (φ + 2))) = 1 / Real.sqrt (φ + 2) := by
    rw [show √5 * (√5 / (5 * Real.sqrt (φ + 2))) = √5 ^ 2 / (5 * Real.sqrt (φ + 2)) by ring,
      sqrt5_sq]; ring
  rw [← mul_assoc √5, h5]; ring

/-- **Repaired Theorem 14** (`Section 4`, `L564–565`, gibonacci case, $G_{2n+t}$). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_gibonacci_two_mul_add
    (a b : ℝ) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 16 ^ (n + 1)) * gibonacci a b (2 * ((n : ℤ) + 1) + t))
      (√5 / (5 * Real.sqrt (φ + 2)) *
        ((φ ^ (t - 2) * (b * φ + a) + gibonacci a b (t + 1) + gibonacci a b (t - 1)) * Real.log φ -
          (φ ^ (t + 1) * (b * φ + a) - gibonacci a b (t + 1) - gibonacci a b (t - 1)) *
            Real.log (√5 / 4))) := by
  refine hasSum_gib_add a b
    (hasSum_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_fib_two_mul_add (t - 1))
    (hasSum_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_fib_two_mul_add t)
    (fun _ ↦ by rw [gibonacci_def, add_sub_assoc]; ring) ?_
  have hc := gib_phi_lucas_comb a b (√5 / (5 * Real.sqrt (φ + 2))) (Real.log φ)
    (-Real.log (√5 / 4)) (t - 1) (t + 2) t
  rw [show t - 1 - 1 = t - 2 by ring, show t + 2 - 1 = t + 1 by ring] at hc
  rw [show t - 1 - 1 = t - 2 by ring, show t - 1 + 2 = t + 1 by ring]
  linear_combination hc

/-! ### Theorem 15 (`L568–577`) -/

private lemma thm15_chen {x : ℝ} (hx : x ^ 2 = x + 1) (hx5 : 0 < x + 5) :
    chen ((1 / (-16 : ℝ)) * x ^ (2 : ℤ)) = -Real.log ((x + 5) / 4) / Real.sqrt (x + 5) := by
  have h1 : 1 - 4 * ((1 / (-16 : ℝ)) * x ^ (2 : ℤ)) = (x + 5) / 4 := by rw [zpow_ofNat]; linarith
  rw [chen, h1, Real.sqrt_div hx5.le, sqrt4_eq]; ring

/-- **Theorem 15** (`Section 4`, `L571`, Lucas case). -/
theorem hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_lucas_two_mul_add
    (t : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 16 ^ (n + 1)) * (Int.lucas (2 * ((n : ℤ) + 1) + t) : ℝ))
      (φ ^ t / Real.sqrt (φ + 5) * Real.log ((φ + 5) / 4) +
        ψ ^ t / Real.sqrt (ψ + 5) * Real.log ((ψ + 5) / 4)) := by
  refine hasSum_alt_shift_congr (hasSum_cb_oh_lucas (1 / (-16)) 2 t
    (abs_div_phi_sq_lt (-16) (by norm_num)) (abs_div_psi_sq_lt (-16) (by norm_num)) ?_)
    (by simp) fun n ↦ by
    rw [show (1 / (-16 : ℝ)) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) / 16 ^ (n + 1) by
      rw [div_neg, ← neg_div, div_pow]]
    rw [pow_succ (-1 : ℝ) n]; push_cast; ring
  rw [thm15_chen Real.goldenRatio_sq (by linarith [Real.goldenRatio_pos]),
    thm15_chen Real.goldenConj_sq (by linarith [Real.neg_one_lt_goldenConj])]; ring

/-- **Theorem 15** (`Section 4`, `L572`, Fibonacci case). -/
theorem hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_fib_two_mul_add
    (t : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 16 ^ (n + 1)) * (Int.fib (2 * ((n : ℤ) + 1) + t) : ℝ))
      (1 / √5 * (φ ^ t / Real.sqrt (φ + 5) * Real.log ((φ + 5) / 4) -
          ψ ^ t / Real.sqrt (ψ + 5) * Real.log ((ψ + 5) / 4))) := by
  refine hasSum_alt_shift_congr (hasSum_cb_oh_fib (1 / (-16)) 2 t
    (abs_div_phi_sq_lt (-16) (by norm_num)) (abs_div_psi_sq_lt (-16) (by norm_num)) ?_)
    (by simp) fun n ↦ by
    rw [show (1 / (-16 : ℝ)) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) / 16 ^ (n + 1) by
      rw [div_neg, ← neg_div, div_pow]]
    rw [pow_succ (-1 : ℝ) n]; push_cast; ring
  have h5 : √5 * (1 / √5) = 1 := mul_one_div_cancel (by positivity)
  rw [thm15_chen Real.goldenRatio_sq (by linarith [Real.goldenRatio_pos]),
    thm15_chen Real.goldenConj_sq (by linarith [Real.neg_one_lt_goldenConj]),
    mul_neg, ← mul_assoc √5, h5]; ring

/-- **Theorem 15** (`Section 4`, `L576`, gibonacci case). -/
theorem
    hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_gibonacci_two_mul_add
    (a b : ℝ) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 / 16 ^ (n + 1)) * gibonacci a b (2 * ((n : ℤ) + 1) + t))
      (1 / √5 * ((b - a * ψ) * φ ^ t / Real.sqrt (φ + 5) * Real.log ((φ + 5) / 4) -
          (b - a * φ) * ψ ^ t / Real.sqrt (ψ + 5) * Real.log ((ψ + 5) / 4))) := by
  refine hasSum_gib_add a b
    (hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_fib_two_mul_add
      (t - 1))
    (hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_sixteen_pow_mul_fib_two_mul_add t)
    (fun _ ↦ by rw [gibonacci_def, add_sub_assoc]; ring) ?_
  have hphi : a * φ ^ (t - 1) + b * φ ^ t = (b - a * ψ) * φ ^ t := by rw [zpow_sub_one_phi]; ring
  have hpsi : a * ψ ^ (t - 1) + b * ψ ^ t = (b - a * φ) * ψ ^ t := by rw [zpow_sub_one_psi]; ring
  linear_combination (1 / √5 / Real.sqrt (φ + 5) * Real.log ((φ + 5) / 4)) * hphi -
    (1 / √5 / Real.sqrt (ψ + 5) * Real.log ((ψ + 5) / 4)) * hpsi

/-! ### Theorem 16 (`L579–593`) -/

private lemma sqrt_add_two_sq : Real.sqrt (φ + 2) ^ 2 = √5 * φ :=
  (Real.sq_sqrt (by linarith [Real.goldenRatio_pos])).trans goldenRatio_add_two

private lemma thm16_chen_phi :
    chen ((1 / 12 : ℝ) * φ) = √15 * Real.sqrt (φ + 2) / 10 * (Real.log φ - Real.log (√5 / 3)) := by
  have h1 : 1 - 4 * ((1 / 12 : ℝ) * φ) = (φ + 2) / (3 * φ ^ 2) := by
    rw [show 1 - 4 * ((1 / 12 : ℝ) * φ) = (2 + ψ) / 3 by linarith [Real.goldenRatio_add_goldenConj],
      two_add_goldenConj_eq_div_sq, div_div, mul_comm (φ ^ 2) 3]
  have hc : -√3 * φ / (2 * Real.sqrt (φ + 2)) = -(√15 * Real.sqrt (φ + 2) / 10) := by
    rw [← neg_div, div_eq_div_iff (by positivity) (by norm_num), sqrt15_eq,
      show -(√3 * √5 * Real.sqrt (φ + 2)) * (2 * Real.sqrt (φ + 2)) =
        -(2 * √3 * √5 * Real.sqrt (φ + 2) ^ 2) by ring, sqrt_add_two_sq,
      show -√3 * φ * 10 = -2 * √3 * √5 ^ 2 * φ by rw [sqrt5_sq]; ring]; ring
  rw [chen_add_two_div_sq 3 (by norm_num) h1, hc]; ring

private lemma thm16_chen_psi :
    chen ((1 / 12 : ℝ) * ψ) =
      √15 * Real.sqrt (φ + 2) * ψ / 10 * (Real.log φ + Real.log (√5 / 3)) := by
  have h1 : 1 - 4 * ((1 / 12 : ℝ) * ψ) = (φ + 2) / 3 := by
    linarith [Real.goldenRatio_add_goldenConj]
  have hc : -√3 / (2 * Real.sqrt (φ + 2)) = √15 * Real.sqrt (φ + 2) * ψ / 10 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), sqrt15_eq,
      show √3 * √5 * Real.sqrt (φ + 2) * ψ * (2 * Real.sqrt (φ + 2)) =
        2 * √3 * √5 * (Real.sqrt (φ + 2) ^ 2 * ψ) by ring, sqrt_add_two_sq,
      show 2 * √3 * √5 * (√5 * φ * ψ) = 2 * √3 * √5 ^ 2 * (φ * ψ) by ring,
      Real.goldenRatio_mul_goldenConj, show -√3 * 10 = -2 * √3 * √5 ^ 2 by rw [sqrt5_sq]; ring]
    ring
  rw [chen_add_two_div 3 (by norm_num) h1, hc]; ring

/-- **Theorem 16** (`Section 4`, `L582–583`, Lucas case). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_twelve_pow_mul_lucas (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 * (Int.lucas ((n : ℤ) + 1 + t) : ℝ) / 12 ^ (n + 1)))
      (√15 * Real.sqrt (φ + 2) / 10 *
        ((φ ^ t + ψ ^ (t + 1)) * Real.log φ - (φ ^ t - ψ ^ (t + 1)) * Real.log (√5 / 3))) := by
  have hlt := abs_div_lt 12 (by norm_num)
  refine hasSum_shift_congr (hasSum_cb_oh_lucas (1 / 12) 1 t (abs_mul_phi_lt hlt)
    (abs_mul_psi_lt hlt) ?_) (by simp) fun _ ↦ by rw [one_div, inv_pow]; push_cast; ring
  simp only [zpow_one, thm16_chen_phi, thm16_chen_psi, zpow_add_one_psi]; ring

/-- **Theorem 16** (`Section 4`, `L584–585`, Fibonacci case). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_twelve_pow_mul_fib (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 * (Int.fib ((n : ℤ) + 1 + t) : ℝ) / 12 ^ (n + 1)))
      (√3 * Real.sqrt (φ + 2) / 10 *
        ((φ ^ t - ψ ^ (t + 1)) * Real.log φ - (φ ^ t + ψ ^ (t + 1)) * Real.log (√5 / 3))) := by
  have hlt := abs_div_lt 12 (by norm_num)
  refine hasSum_shift_congr (hasSum_cb_oh_fib (1 / 12) 1 t (abs_mul_phi_lt hlt)
    (abs_mul_psi_lt hlt) ?_) (by simp) fun _ ↦ by rw [one_div, inv_pow]; push_cast; ring
  simp only [zpow_one, thm16_chen_phi, thm16_chen_psi, zpow_add_one_psi, sqrt15_eq]; ring

/-- **Theorem 16** (`Section 4`, `L589–592`, gibonacci case). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_twelve_pow_mul_gibonacci (a b : ℝ) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 * gibonacci a b ((n : ℤ) + 1 + t) / 12 ^ (n + 1)))
      (√3 * Real.sqrt (φ + 2) / 10 *
        ((a * (φ ^ (t - 1) - ψ ^ t) + b * (φ ^ t - ψ ^ (t + 1))) * Real.log φ -
          (a * (φ ^ (t - 1) + ψ ^ t) + b * (φ ^ t + ψ ^ (t + 1))) * Real.log (√5 / 3))) := by
  refine hasSum_gib_add a b (hasSum_centralBinom_mul_oddHarmonic_div_twelve_pow_mul_fib (t - 1))
    (hasSum_centralBinom_mul_oddHarmonic_div_twelve_pow_mul_fib t)
    (fun _ ↦ by rw [gibonacci_def, add_sub_assoc]; ring) ?_
  rw [show t - 1 + 1 = t by ring]; ring

/-! ### Theorem 17 (`L595–601`) -/

/-- **Theorem 17** (`Section 4`, `L598`, Lucas case). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_twelve_pow_mul_lucas_two_mul_add (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 * (Int.lucas (2 * ((n : ℤ) + 1) + t) : ℝ) / 12 ^ (n + 1)))
      (√3 / 2 * (2 * (Int.lucas (t + 1) : ℝ) * Real.log φ +
        √5 * (Int.fib (t + 1) : ℝ) * Real.log 3)) := by
  refine hasSum_shift_congr (hasSum_cb_oh_lucas (1 / 12) 2 t (abs_div_phi_sq_lt 12 (by norm_num))
    (abs_div_psi_sq_lt 12 (by norm_num)) ?_) (by simp) fun _ ↦ by
    rw [one_div, inv_pow]; push_cast; ring
  rw [chen_sq_div_phi 3 (by norm_num) (by rw [zpow_ofNat]; linarith [Real.goldenRatio_sq,
      Real.goldenRatio_add_goldenConj, Real.goldenConj_sq]),
    chen_sq_div_psi 3 (by norm_num) (by rw [zpow_ofNat]; linarith [Real.goldenRatio_sq,
      Real.goldenRatio_add_goldenConj, Real.goldenConj_sq]),
    coe_lucas_eq, sqrt5_mul_fib, zpow_add_one_phi, zpow_add_one_psi]; ring

/-- **Theorem 17** (`Section 4`, `L599`, Fibonacci case). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_twelve_pow_mul_fib_two_mul_add (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 * (Int.fib (2 * ((n : ℤ) + 1) + t) : ℝ) / 12 ^ (n + 1)))
      (√15 / 10 *
        (2 * √5 * (Int.fib (t + 1) : ℝ) * Real.log φ + (Int.lucas (t + 1) : ℝ) * Real.log 3)) := by
  refine hasSum_shift_congr (hasSum_cb_oh_fib (1 / 12) 2 t (abs_div_phi_sq_lt 12 (by norm_num))
    (abs_div_psi_sq_lt 12 (by norm_num)) ?_) (by simp) fun _ ↦ by
    rw [one_div, inv_pow]; push_cast; ring
  rw [chen_sq_div_phi 3 (by norm_num) (by rw [zpow_ofNat]; linarith [Real.goldenRatio_sq,
      Real.goldenRatio_add_goldenConj, Real.goldenConj_sq]),
    chen_sq_div_psi 3 (by norm_num) (by rw [zpow_ofNat]; linarith [Real.goldenRatio_sq,
      Real.goldenRatio_add_goldenConj, Real.goldenConj_sq]),
    sqrt15_eq, coe_lucas_eq]
  have h5 : √5 * (√3 * √5 / 10) = √3 / 2 := by
    rw [show √5 * (√3 * √5 / 10) = √3 * √5 ^ 2 / 10 by ring, sqrt5_sq]; ring
  rw [← mul_assoc √5, h5, show 2 * √5 * (Int.fib (t + 1) : ℝ) * Real.log φ =
      2 * (√5 * (Int.fib (t + 1) : ℝ)) * Real.log φ by ring, sqrt5_mul_fib,
    zpow_add_one_phi, zpow_add_one_psi]; ring

/-- **Theorem 17** (`Section 4`, `L600`, gibonacci case). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_twelve_pow_mul_gibonacci_two_mul_add
    (a b : ℝ) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 * gibonacci a b (2 * ((n : ℤ) + 1) + t) / 12 ^ (n + 1)))
      (√15 / 10 * (2 * √5 * gibonacci a b (t + 1) * Real.log φ +
          (gibonacci a b (t + 2) + gibonacci a b t) * Real.log 3)) := by
  refine hasSum_gib_add a b
    (hasSum_centralBinom_mul_oddHarmonic_div_twelve_pow_mul_fib_two_mul_add (t - 1))
    (hasSum_centralBinom_mul_oddHarmonic_div_twelve_pow_mul_fib_two_mul_add t)
    (fun _ ↦ by rw [gibonacci_def, add_sub_assoc]; ring) ?_
  have hc := gib_fl_comb a b (√15 / 10 * (2 * √5 * Real.log φ)) (√15 / 10 * Real.log 3) t
  rw [show t - 1 + 1 = t by ring]; linear_combination hc

/-! ### Lemma 5 (`\label{lem.rsoebsn}`, `L603–609`, Errata + Signed Forms) -/

private lemma goldenConj_zpow_pos_of_even {r : ℤ} (hr : Even r) : 0 < ψ ^ r := by
  obtain ⟨k, rfl⟩ := hr; rw [show k + k = 2 * k by ring, zpow_mul]
  exact zpow_pos (sq_pos_of_ne_zero Real.goldenConj_ne_zero) k

private lemma sqrt_goldenRatio_mul_sqrt_goldenConj_of_even {r : ℤ} (hr : Even r) :
    Real.sqrt (φ ^ r) * Real.sqrt (ψ ^ r) = 1 := by
  rw [← Real.sqrt_mul (zpow_nonneg Real.goldenRatio_pos.le r),
    goldenRatio_zpow_mul_goldenConj_zpow, hr.neg_one_zpow, Real.sqrt_one]

private lemma sqrt_goldenRatio_mul_sqrt_neg_goldenConj_of_odd {r : ℤ} (hr : Odd r) :
    Real.sqrt (φ ^ r) * Real.sqrt (-ψ ^ r) = 1 := by
  rw [← Real.sqrt_mul (zpow_nonneg Real.goldenRatio_pos.le r), mul_neg,
    goldenRatio_zpow_mul_goldenConj_zpow, hr.neg_one_zpow, neg_neg, Real.sqrt_one]

private lemma signed_sub_eq_sign_mul_sqrt {r : ℤ} {a b D : ℝ} (hsq : (a - b) ^ 2 = D)
    (hneg : r < 0 → a ≤ b) (hzero : r = 0 → a = b) (hpos : 0 < r → b ≤ a) :
    a - b = (r.sign : ℝ) * Real.sqrt D := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hsq' : (b - a) ^ 2 = D := by rw [← hsq]; ring
    rw [Int.sign_eq_neg_one_of_neg hr, Int.cast_neg, Int.cast_one, neg_one_mul, ← hsq',
      Real.sqrt_sq (sub_nonneg.mpr (hneg hr))]; ring
  · simp [hzero rfl]
  · rw [Int.sign_eq_one_of_pos hr, Int.cast_one, one_mul, ← hsq,
      Real.sqrt_sq (sub_nonneg.mpr (hpos hr))]

/-- **Lemma 5** (`Section 4`, `L606`, even plus case). -/
theorem sqrt_goldenRatio_zpow_add_sqrt_goldenConj_zpow {r : ℤ} (hr : Even r) :
    Real.sqrt (φ ^ r) + Real.sqrt (ψ ^ r) = Real.sqrt ((Int.lucas r : ℝ) + 2) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (φ ^ r) + Real.sqrt (ψ ^ r))]; congr 1
  rw [add_sq, Real.sq_sqrt (zpow_nonneg Real.goldenRatio_pos.le r),
    Real.sq_sqrt (goldenConj_zpow_pos_of_even hr).le, mul_assoc 2,
    sqrt_goldenRatio_mul_sqrt_goldenConj_of_even hr, coe_lucas_eq]; ring

/-- **Repaired Lemma 5** (`Section 4`, `L606`, even signed minus case). -/
theorem sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow {r : ℤ} (hr : Even r) :
    Real.sqrt (φ ^ r) - Real.sqrt (ψ ^ r) = (r.sign : ℝ) * Real.sqrt ((Int.lucas r : ℝ) - 2) := by
  refine signed_sub_eq_sign_mul_sqrt ?_ (fun hrn ↦ ?_) (fun hrz ↦ by simp [hrz]) (fun hrp ↦ ?_)
  · rw [sub_sq, Real.sq_sqrt (zpow_nonneg Real.goldenRatio_pos.le r),
      Real.sq_sqrt (goldenConj_zpow_pos_of_even hr).le, mul_assoc 2,
      sqrt_goldenRatio_mul_sqrt_goldenConj_of_even hr, coe_lucas_eq]; ring
  · have h1 := zpow_lt_one_of_neg₀ Real.one_lt_goldenRatio hrn
    have hm := goldenRatio_zpow_mul_goldenConj_zpow r; rw [hr.neg_one_zpow] at hm
    have hp := zpow_pos Real.goldenRatio_pos r; exact Real.sqrt_le_sqrt (by nlinarith)
  · have h1 := one_lt_zpow₀ Real.one_lt_goldenRatio hrp
    have hm := goldenRatio_zpow_mul_goldenConj_zpow r; rw [hr.neg_one_zpow] at hm
    have hp := goldenConj_zpow_pos_of_even hr; exact Real.sqrt_le_sqrt (by nlinarith)

/-- **Lemma 5** (`Section 4`, `L606`, even minus case for `r ≥ 0`). -/
theorem sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow_of_nonneg {r : ℤ} (hr : Even r)
    (hr0 : 0 ≤ r) : Real.sqrt (φ ^ r) - Real.sqrt (ψ ^ r) = Real.sqrt ((Int.lucas r : ℝ) - 2) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrp
  · simp
  · rw [sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow hr, Int.sign_eq_one_of_pos hrp]; simp

/-- **Lemma 5** (`Section 4`, `L606`, even minus case for `r < 0`). -/
theorem sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow_of_neg {r : ℤ} (hr : Even r) (hr0 : r < 0) :
    Real.sqrt (φ ^ r) - Real.sqrt (ψ ^ r) = -Real.sqrt ((Int.lucas r : ℝ) - 2) := by
  rw [sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow hr, Int.sign_eq_neg_one_of_neg hr0]; simp

/-- **Erratum (`Lemma 5`, `L606`)**: the unsigned even minus formula fails at $r = -2$. -/
theorem not_lem5_printed_even_sub :
    Real.sqrt (φ ^ (-2 : ℤ)) - Real.sqrt (ψ ^ (-2 : ℤ)) ≠ Real.sqrt ((Int.lucas (-2) : ℝ) - 2) := by
  rw [sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow_of_neg (by decide) (by decide),
    Int.lucas_neg_two]
  norm_num

/-- **Lemma 5** (`Section 4`, `L607`, odd plus case). -/
theorem sqrt_goldenRatio_zpow_add_sqrt_neg_goldenConj_zpow {r : ℤ} (hr : Odd r) :
    Real.sqrt (φ ^ r) + Real.sqrt (-ψ ^ r) = Real.sqrt (√5 * (Int.fib r : ℝ) + 2) := by
  have hpsi : 0 < -ψ ^ r := by have := hr.zpow_neg Real.goldenConj_neg; linarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (φ ^ r) + Real.sqrt (-ψ ^ r))]; congr 1
  rw [add_sq, Real.sq_sqrt (zpow_nonneg Real.goldenRatio_pos.le r), Real.sq_sqrt hpsi.le,
    mul_assoc 2, sqrt_goldenRatio_mul_sqrt_neg_goldenConj_of_odd hr, sqrt5_mul_fib]; ring

/-- **Repaired Lemma 5** (`Section 4`, `L607`, odd signed minus case). -/
theorem sqrt_goldenRatio_zpow_sub_sqrt_neg_goldenConj_zpow {r : ℤ} (hr : Odd r) :
    Real.sqrt (φ ^ r) - Real.sqrt (-ψ ^ r) =
      (r.sign : ℝ) * Real.sqrt (√5 * (Int.fib r : ℝ) - 2) := by
  have hpsi : 0 < -ψ ^ r := by have := hr.zpow_neg Real.goldenConj_neg; linarith
  refine signed_sub_eq_sign_mul_sqrt ?_ (fun hrn ↦ ?_) (fun hrz ↦ by simp [hrz] at hr)
    (fun hrp ↦ ?_)
  · rw [sub_sq, Real.sq_sqrt (zpow_nonneg Real.goldenRatio_pos.le r), Real.sq_sqrt hpsi.le,
      mul_assoc 2, sqrt_goldenRatio_mul_sqrt_neg_goldenConj_of_odd hr, sqrt5_mul_fib]; ring
  · have h1 := zpow_lt_one_of_neg₀ Real.one_lt_goldenRatio hrn
    have hm := goldenRatio_zpow_mul_goldenConj_zpow r; rw [hr.neg_one_zpow] at hm
    have hp := zpow_pos Real.goldenRatio_pos r; exact Real.sqrt_le_sqrt (by nlinarith)
  · have h1 := one_lt_zpow₀ Real.one_lt_goldenRatio hrp
    have hm := goldenRatio_zpow_mul_goldenConj_zpow r; rw [hr.neg_one_zpow] at hm
    exact Real.sqrt_le_sqrt (by nlinarith)

/-- **Lemma 5** (`Section 4`, `L607`, odd minus case for `r ≥ 0`). -/
theorem sqrt_goldenRatio_zpow_sub_sqrt_neg_goldenConj_zpow_of_nonneg {r : ℤ} (hr : Odd r)
    (hr0 : 0 ≤ r) :
    Real.sqrt (φ ^ r) - Real.sqrt (-ψ ^ r) = Real.sqrt (√5 * (Int.fib r : ℝ) - 2) := by
  have hrp : 0 < r := lt_of_le_of_ne hr0 (by rintro rfl; simp at hr)
  rw [sqrt_goldenRatio_zpow_sub_sqrt_neg_goldenConj_zpow hr, Int.sign_eq_one_of_pos hrp]; simp

/-- **Lemma 5** (`Section 4`, `L607`, odd minus case for `r < 0`). -/
theorem sqrt_goldenRatio_zpow_sub_sqrt_neg_goldenConj_zpow_of_neg {r : ℤ} (hr : Odd r)
    (hr0 : r < 0) :
    Real.sqrt (φ ^ r) - Real.sqrt (-ψ ^ r) = -Real.sqrt (√5 * (Int.fib r : ℝ) - 2) := by
  rw [sqrt_goldenRatio_zpow_sub_sqrt_neg_goldenConj_zpow hr, Int.sign_eq_neg_one_of_neg hr0]; simp

/-- **Erratum (`Lemma 5`, `L607`)**: the unsigned odd minus formula fails at $r = -1$. -/
theorem not_lem5_printed_odd_sub :
    Real.sqrt (φ ^ (-1 : ℤ)) - Real.sqrt (-ψ ^ (-1 : ℤ)) ≠
      Real.sqrt (√5 * (Int.fib (-1) : ℝ) - 2) := by
  rw [sqrt_goldenRatio_zpow_sub_sqrt_neg_goldenConj_zpow_of_neg (by decide) (by decide)]
  simp only [show (-1 : ℤ) = -(1 : ℕ) by rfl, Int.fib_neg_natCast, Nat.cast_one]
  norm_num; intro h
  have hgt : 2 < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [Real.sqrt_pos.mpr (by linarith : 0 < √5 - 2)]

/-! ### Theorem 18 (`L613–625`, Errata + Unified Repaired Form) & Special Cases (`L628–636`) -/

private lemma thm18_abs_lt {r : ℤ} (hr : Even r) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (Int.lucas r : ℝ) = x + y) : |(1 / (4 * (Int.lucas r : ℝ))) * x| < 1 / 4 := by
  have hL_pos : 0 < (Int.lucas r : ℝ) := Int.cast_pos.mpr (lucas_even_pos hr)
  rw [abs_of_pos (by positivity)]
  calc _ = x / (4 * (x + y)) := by rw [hxy]; ring
    _ < x / (4 * x) := div_lt_div_of_pos_left hx (by positivity) (by linarith)
    _ = 1 / 4 := by field_simp [hx.ne']

private lemma thm18_chen_aux {r : ℤ} (hr : Even r) {x y l : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x * y = 1) (hsum : (Int.lucas r : ℝ) = x + y)
    (hlog : Real.log (y / (Int.lucas r : ℝ)) = l) :
    chen ((1 / (4 * (Int.lucas r : ℝ))) * x) =
      Real.sqrt (Int.lucas r : ℝ) / 2 * Real.sqrt x * (-l) := by
  have hL_pos : 0 < (Int.lucas r : ℝ) := Int.cast_pos.mpr (lucas_even_pos hr)
  have h1 : 1 - 4 * ((1 / (4 * (Int.lucas r : ℝ))) * x) = y / (Int.lucas r : ℝ) := by
    field_simp [hL_pos.ne']; rw [hsum]; ring
  have hmul : Real.sqrt x * Real.sqrt y = 1 := by rw [← Real.sqrt_mul hx.le, hxy, Real.sqrt_one]
  have hinv : (Real.sqrt y)⁻¹ = Real.sqrt x := (eq_inv_of_mul_eq_one_left hmul).symm
  rw [chen, h1, Real.sqrt_div hy.le, hlog, show 2 * (Real.sqrt y / Real.sqrt (Int.lucas r : ℝ)) =
      (2 * Real.sqrt y) / Real.sqrt (Int.lucas r : ℝ) by ring, div_div_eq_mul_div, div_eq_mul_inv,
    mul_inv, hinv]; ring

private lemma thm18_chen_phi {r : ℤ} (hr : Even r) :
    chen ((1 / (4 * (Int.lucas r : ℝ))) * φ ^ r) =
      Real.sqrt (Int.lucas r : ℝ) / 2 * Real.sqrt (φ ^ r) *
      (Real.log (Int.lucas r : ℝ) + (r : ℝ) * Real.log φ) := by
  have hL_pos : 0 < (Int.lucas r : ℝ) := Int.cast_pos.mpr (lucas_even_pos hr)
  have hpsi_pos : 0 < ψ ^ r := goldenConj_zpow_pos_of_even hr
  have hm := goldenRatio_zpow_mul_goldenConj_zpow r; rw [hr.neg_one_zpow] at hm
  have hlog : Real.log (ψ ^ r / (Int.lucas r : ℝ)) =
      -(Real.log (Int.lucas r : ℝ) + (r : ℝ) * Real.log φ) := by
    have hinv : ψ ^ r = φ ^ (-r) := by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right hm
    rw [Real.log_div hpsi_pos.ne' hL_pos.ne', hinv, Real.log_zpow, Int.cast_neg]; ring
  simpa using thm18_chen_aux hr (zpow_pos Real.goldenRatio_pos r) hpsi_pos hm (coe_lucas_eq r) hlog

private lemma thm18_chen_psi {r : ℤ} (hr : Even r) :
    chen ((1 / (4 * (Int.lucas r : ℝ))) * ψ ^ r) =
      Real.sqrt (Int.lucas r : ℝ) / 2 * Real.sqrt (ψ ^ r) *
      (Real.log (Int.lucas r : ℝ) - (r : ℝ) * Real.log φ) := by
  have hL_pos : 0 < (Int.lucas r : ℝ) := Int.cast_pos.mpr (lucas_even_pos hr)
  have hphi_pos : 0 < φ ^ r := zpow_pos Real.goldenRatio_pos r
  have hm : ψ ^ r * φ ^ r = 1 := by
    rw [mul_comm, goldenRatio_zpow_mul_goldenConj_zpow, hr.neg_one_zpow]
  have hlog : Real.log (φ ^ r / (Int.lucas r : ℝ)) =
      -(Real.log (Int.lucas r : ℝ) - (r : ℝ) * Real.log φ) := by
    rw [Real.log_div hphi_pos.ne' hL_pos.ne', Real.log_zpow]; ring
  simpa using thm18_chen_aux hr (goldenConj_zpow_pos_of_even hr) hphi_pos hm
    (by rw [coe_lucas_eq, add_comm]) hlog

private lemma zpow_mul_sqrt_zpow {x : ℝ} (r t : ℤ) (htx : 0 < x ^ t) (hx0 : x ≠ 0) :
    x ^ t * Real.sqrt (x ^ r) = Real.sqrt (x ^ (r + 2 * t)) := by
  rw [← Real.sqrt_sq htx.le, ← Real.sqrt_mul (sq_nonneg _), ← zpow_natCast (x ^ t) 2,
    ← zpow_mul, ← zpow_add₀ hx0]; congr 2; push_cast; ring

private lemma psi_zpow_mul_sqrt_psi_zpow_of_odd {r t : ℤ} (ht : Odd t) :
    ψ ^ t * Real.sqrt (ψ ^ r) = -Real.sqrt (ψ ^ (r + 2 * t)) := by
  have hneg : 0 ≤ -ψ ^ t := by have := ht.zpow_neg Real.goldenConj_neg; linarith
  have hsq : (-ψ ^ t) ^ 2 = ψ ^ (2 * t) := by
    rw [neg_sq, ← zpow_natCast (ψ ^ t) 2, ← zpow_mul]; congr 1; push_cast; ring
  have h1 : ψ ^ t = -Real.sqrt (ψ ^ (2 * t)) := by rw [← hsq, Real.sqrt_sq hneg, neg_neg]
  rw [h1, neg_mul, ← Real.sqrt_mul (goldenConj_zpow_pos_of_even (even_two_mul t)).le,
    ← zpow_add₀ Real.goldenConj_ne_zero]; congr 3; ring

private lemma thm18_lucas_comb {r t : ℤ} (hr : Even r) {A B R : ℝ}
    (h1 : A * (Real.log (Int.lucas r : ℝ) + (r : ℝ) * Real.log φ) +
        B * (Real.log (Int.lucas r : ℝ) - (r : ℝ) * Real.log φ) = R)
    (hA : φ ^ t * Real.sqrt (φ ^ r) = A) (hB : ψ ^ t * Real.sqrt (ψ ^ r) = B) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Harmonic.oddHarmonic n 1 * (Int.lucas (r * (n : ℤ) + t) : ℝ) /
          (4 ^ n * (Int.lucas r : ℝ) ^ n)))
      (Real.sqrt (Int.lucas r : ℝ) / 2 * R) := by
  refine (hasSum_cb_oh_lucas (1 / (4 * (Int.lucas r : ℝ))) r t
    (thm18_abs_lt hr (zpow_pos Real.goldenRatio_pos r) (goldenConj_zpow_pos_of_even hr)
      (coe_lucas_eq r))
    (thm18_abs_lt hr (goldenConj_zpow_pos_of_even hr) (zpow_pos Real.goldenRatio_pos r)
      (by rw [coe_lucas_eq, add_comm])) ?_).congr_fun fun _ ↦ by
    rw [one_div, inv_pow, mul_pow]; ring
  rw [thm18_chen_phi hr, thm18_chen_psi hr, ← h1, ← hA, ← hB]; ring

private lemma thm18_fib_comb {r t : ℤ} (hr : Even r) {A B R : ℝ}
    (h1 : A * (Real.log (Int.lucas r : ℝ) + (r : ℝ) * Real.log φ) -
        B * (Real.log (Int.lucas r : ℝ) - (r : ℝ) * Real.log φ) = R)
    (hA : φ ^ t * Real.sqrt (φ ^ r) = A) (hB : ψ ^ t * Real.sqrt (ψ ^ r) = B) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Harmonic.oddHarmonic n 1 * (Int.fib (r * (n : ℤ) + t) : ℝ) /
          (4 ^ n * (Int.lucas r : ℝ) ^ n)))
      (Real.sqrt (5 * (Int.lucas r : ℝ)) / 10 * R) := by
  refine (hasSum_cb_oh_fib (1 / (4 * (Int.lucas r : ℝ))) r t
    (thm18_abs_lt hr (zpow_pos Real.goldenRatio_pos r) (goldenConj_zpow_pos_of_even hr)
      (coe_lucas_eq r))
    (thm18_abs_lt hr (goldenConj_zpow_pos_of_even hr) (zpow_pos Real.goldenRatio_pos r)
      (by rw [coe_lucas_eq, add_comm])) ?_).congr_fun fun _ ↦ by
    rw [one_div, inv_pow, mul_pow]; ring
  have h5 : √5 * (Real.sqrt (5 * (Int.lucas r : ℝ)) / 10) = Real.sqrt (Int.lucas r : ℝ) / 2 := by
    rw [Real.sqrt_mul (by norm_num),
      show √5 * (√5 * Real.sqrt (Int.lucas r : ℝ) / 10) =
        √5 ^ 2 * Real.sqrt (Int.lucas r : ℝ) / 10 by
        ring, sqrt5_sq]; ring
  rw [thm18_chen_phi hr, thm18_chen_psi hr, ← mul_assoc √5, h5, ← h1, ← hA, ← hB]; ring

/-- **Repaired Theorem 18** (`Section 4`, `L617`, Lucas case, even $t$). -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_lucas_div_pow_of_even {r t : ℤ}
    (hr : Even r) (ht : Even t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Harmonic.oddHarmonic n 1 * (Int.lucas (r * (n : ℤ) + t) : ℝ) /
          (4 ^ n * (Int.lucas r : ℝ) ^ n)))
      (Real.sqrt (Int.lucas r : ℝ) / 2 *
        (Real.sqrt ((Int.lucas (r + 2 * t) : ℝ) + 2) * Real.log (Int.lucas r : ℝ) +
          (r : ℝ) * (((r + 2 * t).sign : ℝ) * Real.sqrt ((Int.lucas (r + 2 * t) : ℝ) - 2)) *
            Real.log φ)) := by
  have hrt := hr.add (even_two_mul t)
  refine thm18_lucas_comb hr ?_
    (zpow_mul_sqrt_zpow r t (zpow_pos Real.goldenRatio_pos t) Real.goldenRatio_ne_zero)
    (zpow_mul_sqrt_zpow r t (goldenConj_zpow_pos_of_even ht) Real.goldenConj_ne_zero)
  rw [← sqrt_goldenRatio_zpow_add_sqrt_goldenConj_zpow hrt,
    ← sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow hrt]; ring

/-- **Repaired Theorem 18** (`Section 4`, `L617`, Lucas case, odd $t$). -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_lucas_div_pow_of_odd {r t : ℤ}
    (hr : Even r) (ht : Odd t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Harmonic.oddHarmonic n 1 * (Int.lucas (r * (n : ℤ) + t) : ℝ) /
          (4 ^ n * (Int.lucas r : ℝ) ^ n)))
      (Real.sqrt (Int.lucas r : ℝ) / 2 *
        ((((r + 2 * t).sign : ℝ) * Real.sqrt ((Int.lucas (r + 2 * t) : ℝ) - 2)) *
            Real.log (Int.lucas r : ℝ) +
          (r : ℝ) * Real.sqrt ((Int.lucas (r + 2 * t) : ℝ) + 2) * Real.log φ)) := by
  have hrt := hr.add (even_two_mul t)
  refine thm18_lucas_comb hr ?_
    (zpow_mul_sqrt_zpow r t (zpow_pos Real.goldenRatio_pos t) Real.goldenRatio_ne_zero)
    (psi_zpow_mul_sqrt_psi_zpow_of_odd ht)
  rw [← sqrt_goldenRatio_zpow_add_sqrt_goldenConj_zpow hrt,
    ← sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow hrt]; ring

/-- **Repaired Theorem 18** (`Section 4`, `L619`, Fibonacci case, even $t$). -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_fib_div_pow_of_even {r t : ℤ}
    (hr : Even r) (ht : Even t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Harmonic.oddHarmonic n 1 * (Int.fib (r * (n : ℤ) + t) : ℝ) /
          (4 ^ n * (Int.lucas r : ℝ) ^ n)))
      (Real.sqrt (5 * (Int.lucas r : ℝ)) / 10 *
        ((((r + 2 * t).sign : ℝ) * Real.sqrt ((Int.lucas (r + 2 * t) : ℝ) - 2)) *
            Real.log (Int.lucas r : ℝ) +
          (r : ℝ) * Real.sqrt ((Int.lucas (r + 2 * t) : ℝ) + 2) * Real.log φ)) := by
  have hrt := hr.add (even_two_mul t)
  refine thm18_fib_comb hr ?_
    (zpow_mul_sqrt_zpow r t (zpow_pos Real.goldenRatio_pos t) Real.goldenRatio_ne_zero)
    (zpow_mul_sqrt_zpow r t (goldenConj_zpow_pos_of_even ht) Real.goldenConj_ne_zero)
  rw [← sqrt_goldenRatio_zpow_add_sqrt_goldenConj_zpow hrt,
    ← sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow hrt]; ring

/-- **Repaired Theorem 18** (`Section 4`, `L619`, Fibonacci case, odd $t$). -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_fib_div_pow_of_odd {r t : ℤ}
    (hr : Even r) (ht : Odd t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Harmonic.oddHarmonic n 1 * (Int.fib (r * (n : ℤ) + t) : ℝ) /
          (4 ^ n * (Int.lucas r : ℝ) ^ n)))
      (Real.sqrt (5 * (Int.lucas r : ℝ)) / 10 *
        (Real.sqrt ((Int.lucas (r + 2 * t) : ℝ) + 2) * Real.log (Int.lucas r : ℝ) +
          (r : ℝ) * (((r + 2 * t).sign : ℝ) * Real.sqrt ((Int.lucas (r + 2 * t) : ℝ) - 2)) *
            Real.log φ)) := by
  have hrt := hr.add (even_two_mul t)
  refine thm18_fib_comb hr ?_
    (zpow_mul_sqrt_zpow r t (zpow_pos Real.goldenRatio_pos t) Real.goldenRatio_ne_zero)
    (psi_zpow_mul_sqrt_psi_zpow_of_odd ht)
  rw [← sqrt_goldenRatio_zpow_add_sqrt_goldenConj_zpow hrt,
    ← sqrt_goldenRatio_zpow_sub_sqrt_goldenConj_zpow hrt]; ring

/-- **Erratum (`Theorem 18`, `L617`)**: printed `L_{rn+t}` fails at `(r, t) = (2, 0)`. -/
theorem not_thm18_printed_lucas_two_zero :
    ¬ HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Harmonic.oddHarmonic n 1 * (Int.lucas (2 * (n : ℤ) + 0) : ℝ) /
          (4 ^ n * (Int.lucas 2 : ℝ) ^ n)))
      (Real.sqrt (Int.lucas 2 : ℝ) / 2 *
        (Real.sqrt ((Int.lucas 2 : ℝ) * (Int.lucas (2 + 2 * 0) : ℝ) + (-1 : ℝ) ^ (0 : ℤ) * 2) *
            Real.log (Int.lucas 2 : ℝ) +
          (2 : ℝ) * Real.sqrt ((Int.lucas (2 + 2 * 0) : ℝ) - (-1 : ℝ) ^ (0 : ℤ) * 2) *
            Real.log φ)) := by
  intro hprint
  have heq := (hasSum_centralBinom_mul_oddHarmonic_mul_lucas_div_pow_of_even
    (r := 2) (t := 0) (by decide) (by decide)).unique hprint
  have hsgn : (2 : ℤ).sign = 1 := rfl
  simp only [Int.lucas_two, Int.cast_ofNat, mul_zero, add_zero, zpow_zero, one_mul, hsgn,
    Int.cast_one] at heq
  norm_num at heq

/-- **Erratum (`Theorem 18`, `L617`)**: printed `L_{rn+t}` fails at `(r, t) = (2, -2)`. -/
theorem not_thm18_printed_lucas_two_neg_two :
    ¬ HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Harmonic.oddHarmonic n 1 * (Int.lucas (2 * (n : ℤ) + (-2)) : ℝ) /
          (4 ^ n * (Int.lucas 2 : ℝ) ^ n)))
      (Real.sqrt (Int.lucas 2 : ℝ) / 2 *
        (Real.sqrt ((Int.lucas 2 : ℝ) * (Int.lucas (2 + 2 * (-2)) : ℝ) + (-1 : ℝ) ^ (-2 : ℤ) * 2) *
            Real.log (Int.lucas 2 : ℝ) +
          (2 : ℝ) * Real.sqrt ((Int.lucas (2 + 2 * (-2)) : ℝ) - (-1 : ℝ) ^ (-2 : ℤ) * 2) *
            Real.log φ)) := by
  intro hprint
  have heq := (hasSum_centralBinom_mul_oddHarmonic_mul_lucas_div_pow_of_even
    (r := 2) (t := -2) (by decide) (by decide)).unique hprint
  have hsgn : (-2 : ℤ).sign = -1 := rfl
  simp only [show (2 : ℤ) + 2 * (-2 : ℤ) = -2 by norm_num, Int.lucas_two, Int.lucas_neg_two,
    show (-1 : ℝ) ^ (-2 : ℤ) = 1 by norm_num, hsgn] at heq
  norm_num at heq
  have hlt : √5 < √11 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3), Real.log_pos Real.one_lt_goldenRatio,
    show (0 : ℝ) < √3 by positivity]

/-- **Erratum (`Theorem 18`, `L619`)**: printed `F_{rn+t}` fails at `(r, t) = (2, -2)`. -/
theorem not_thm18_printed_fib_two_neg_two :
    ¬ HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Harmonic.oddHarmonic n 1 * (Int.fib (2 * (n : ℤ) + (-2)) : ℝ) /
          (4 ^ n * (Int.lucas 2 : ℝ) ^ n)))
      (Real.sqrt (5 * (Int.lucas 2 : ℝ)) / 10 *
        (Real.sqrt ((Int.lucas (2 + 2 * (-2)) : ℝ) - (-1 : ℝ) ^ (-2 : ℤ) * 2) *
            Real.log (Int.lucas 2 : ℝ) +
          (2 : ℝ) * Real.sqrt ((Int.lucas (2 + 2 * (-2)) : ℝ) + (-1 : ℝ) ^ (-2 : ℤ) * 2) *
            Real.log φ)) := by
  intro hprint
  have heq := (hasSum_centralBinom_mul_oddHarmonic_mul_fib_div_pow_of_even
    (r := 2) (t := -2) (by decide) (by decide)).unique hprint
  have hsgn : (-2 : ℤ).sign = -1 := rfl
  simp only [show (2 : ℤ) + 2 * (-2 : ℤ) = -2 by norm_num, Int.lucas_two, Int.lucas_neg_two,
    show (-1 : ℝ) ^ (-2 : ℤ) = 1 by norm_num, hsgn] at heq
  norm_num at heq
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3), show (0 : ℝ) < √15 by positivity]

private lemma twelve_pow_eq (n : ℕ) : (12 : ℝ) ^ n = 4 ^ n * 3 ^ n := by
  rw [← mul_pow]; norm_num

/-- **Theorem 18 Special Case 1** (`Section 4`, `L628–629`): `L_{2n} / 12^n`. -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_lucas_two_mul_div_twelve_pow :
    HasSum (fun n : ℕ ↦
        (Nat.centralBinom n : ℝ) *
          (Harmonic.oddHarmonic n 1 * (Int.lucas (2 * (n : ℤ)) : ℝ) / 12 ^ n))
      (√3 / 2 * (√5 * Real.log 3 + 2 * Real.log φ)) := by
  have h := hasSum_centralBinom_mul_oddHarmonic_mul_lucas_div_pow_of_even
    (r := 2) (t := 0) (by decide) (by decide)
  have hsgn : (2 : ℤ).sign = 1 := rfl
  simp only [add_zero, Int.lucas_two, Int.cast_ofNat, mul_zero, hsgn, Int.cast_one, one_mul] at h
  norm_num at h; exact h.congr_fun fun n ↦ by rw [twelve_pow_eq]

/-- **Theorem 18 Special Case 2** (`Section 4`, `L630–631`): `F_{2n} / 12^n`. -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_fib_two_mul_div_twelve_pow :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) *
        (Harmonic.oddHarmonic n 1 * (Int.fib (2 * (n : ℤ)) : ℝ) / 12 ^ n))
      (√3 / 10 * (√5 * Real.log 3 + 10 * Real.log φ)) := by
  have h := hasSum_centralBinom_mul_oddHarmonic_mul_fib_div_pow_of_even
    (r := 2) (t := 0) (by decide) (by decide)
  have hsgn : (2 : ℤ).sign = 1 := rfl
  simp only [add_zero, Int.lucas_two, Int.cast_ofNat, mul_zero, hsgn, Int.cast_one, one_mul] at h
  norm_num at h
  have hrhs : √15 / 10 * (Real.log 3 + 2 * √5 * Real.log φ) =
      √3 / 10 * (√5 * Real.log 3 + 10 * Real.log φ) := by
    rw [sqrt15_eq, show √3 * √5 / 10 * (Real.log 3 + 2 * √5 * Real.log φ) =
        √3 * √5 / 10 * Real.log 3 + √3 * √5 ^ 2 / 5 * Real.log φ by ring, sqrt5_sq]; ring
  rw [hrhs] at h; exact h.congr_fun fun n ↦ by rw [twelve_pow_eq]

/-- **Theorem 18 Special Case 3** (`Section 4`, `L632–633`): `L_{2(n-1)} / 12^n`. -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_lucas_two_mul_sub_two_div_twelve_pow :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 * (Int.lucas (2 * (n : ℤ)) : ℝ) / 12 ^ (n + 1)))
      (√3 / 2 * (√5 * Real.log 3 - 2 * Real.log φ)) := by
  have h := hasSum_centralBinom_mul_oddHarmonic_mul_lucas_div_pow_of_even
    (r := 2) (t := -2) (by decide) (by decide)
  have hsgn : (-2 : ℤ).sign = -1 := rfl
  simp only [show (2 : ℤ) + 2 * (-2 : ℤ) = -2 by norm_num, Int.lucas_two, Int.lucas_neg_two,
    hsgn] at h
  norm_num at h
  exact hasSum_shift_congr h (by simp) fun n ↦ by
    rw [twelve_pow_eq]; push_cast; rw [show 2 * ((n : ℤ) + 1) + -2 = 2 * (n : ℤ) by ring]

/-- **Theorem 18 Special Case 4** (`Section 4`, `L634–635`): `F_{2(n-1)} / 12^n`. -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_fib_two_mul_sub_two_div_twelve_pow :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) *
        (Harmonic.oddHarmonic (n + 1) 1 * (Int.fib (2 * (n : ℤ)) : ℝ) / 12 ^ (n + 1)))
      (-√3 / 10 * (√5 * Real.log 3 - 10 * Real.log φ)) := by
  have h := hasSum_centralBinom_mul_oddHarmonic_mul_fib_div_pow_of_even
    (r := 2) (t := -2) (by decide) (by decide)
  have hsgn : (-2 : ℤ).sign = -1 := rfl
  simp only [show (2 : ℤ) + 2 * (-2 : ℤ) = -2 by norm_num, Int.lucas_two, Int.lucas_neg_two,
    hsgn] at h
  norm_num at h
  have hrhs : √15 / 10 * (-Real.log 3 + 2 * √5 * Real.log φ) =
      -√3 / 10 * (√5 * Real.log 3 - 10 * Real.log φ) := by
    rw [sqrt15_eq, show √3 * √5 / 10 * (-Real.log 3 + 2 * √5 * Real.log φ) =
        -√3 * √5 / 10 * Real.log 3 + √3 * √5 ^ 2 / 5 * Real.log φ by ring, sqrt5_sq]; ring
  rw [hrhs] at h
  exact hasSum_shift_congr h (by simp) fun n ↦ by
    rw [twelve_pow_eq]; push_cast; rw [show 2 * ((n : ℤ) + 1) + -2 = 2 * (n : ℤ) by ring]

end Papers.arxiv_2401_02470
