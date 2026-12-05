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
# Even/Odd-Indexed Central Binomial Odd-Harmonic Series and Fibonacci/Lucas Evaluations

Formalizes the second half of Section 5 (`L777–860`, `Theorem 24` and `Theorem 25`) of Adegoke,
Frontczak, and Goy (*Combinatorial sums, series and integrals involving odd harmonic numbers*,
`arXiv:2401.02470v1`), proved entirely under standard Lean axioms:
* `Theorem 24` (`\eqref{O2n_id}`, `\eqref{O2n_id2}`, `L777–791`): even- and odd-indexed central
  binomial odd-harmonic generating functions on `|x| < 1 / 4`;
* golden-ratio square-root helpers (`L838–843`) for all `t : ℤ` and nonnegative `t ≥ 0`;
* `Theorem 25` (`\label{th17}`, `L792–858`): disproofs of both printed formulas at `t = 0`,
  unified signed forms for all `t : ℤ`, printed identities for `t : ℕ` with `1 ≤ t`, and both
  `t = 1` numerical evaluations (`L848–857`).

## Formalization Notes

* `Theorem 25` (`L792–824`): stated for `t ≥ 0`, both printed formulas hold for `t ≥ 1` and fail
  at `t = 0` because `√φ * φ^(t - 1) ± √(-ψ) * ψ^(t - 1)` changes sign at `t - 1 = -1`,
  reversing the sign of the `√(√5 * F_{-1} - 2)` terms.
* Proof of `Theorem 25` (`L834`): prints an extra `1 / √α` on the first term and `β^{t-2}`
  instead of `√(-β) β^{t-1}` on the second; the `Theorem 25` statement for `t ≥ 1` still holds.
-/

public section

namespace Papers.arxiv_2401_02470

open Filter Finset Real
open scoped BigOperators Topology goldenRatio

/-! ### Theorem 24: Even/Odd Central Binomial Odd-Harmonic Series (`L777–791`) -/

private lemma even_odd_hasSum_split (a : ℕ → ℝ) {S₁ S₂ : ℝ}
    (h₁ : HasSum a S₁) (h₂ : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) S₂) :
    HasSum (fun n : ℕ ↦ a (2 * n)) ((S₁ + S₂) / 2) ∧
      HasSum (fun n : ℕ ↦ a (2 * n + 1)) ((S₁ - S₂) / 2) := by
  refine ⟨?_, ?_⟩
  · have hsum : HasSum (fun k : ℕ ↦ (a k + (-1 : ℝ) ^ k * a k) / 2) ((S₁ + S₂) / 2) :=
      (h₁.add h₂).div_const 2
    refine ((Function.Injective.hasSum_iff (f := fun k : ℕ ↦ (a k + (-1 : ℝ) ^ k * a k) / 2)
        (g := fun n : ℕ ↦ 2 * n) (fun m n h ↦ by dsimp at h; omega)
        (fun k hk ↦ ?_)).mpr hsum).congr_fun fun n ↦ ?_
    · have hodd : Odd k := Nat.not_even_iff_odd.mp fun ⟨m, hm⟩ ↦ hk ⟨m, by dsimp; omega⟩
      rw [hodd.neg_one_pow]; ring
    · rw [Function.comp_apply, (even_two_mul n).neg_one_pow]; ring
  · have hsum : HasSum (fun k : ℕ ↦ (a k - (-1 : ℝ) ^ k * a k) / 2) ((S₁ - S₂) / 2) :=
      (h₁.sub h₂).div_const 2
    refine ((Function.Injective.hasSum_iff (f := fun k : ℕ ↦ (a k - (-1 : ℝ) ^ k * a k) / 2)
        (g := fun n : ℕ ↦ 2 * n + 1) (fun m n h ↦ by dsimp at h; omega)
        (fun k hk ↦ ?_)).mpr hsum).congr_fun fun n ↦ ?_
    · have hev : Even k := by
        by_contra hn; obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hn; exact hk ⟨m, by dsimp; omega⟩
      rw [hev.neg_one_pow]; ring
    · rw [Function.comp_apply, (odd_two_mul_add_one n).neg_one_pow]; ring

private lemma thm24_rhs_combine {x : ℝ} (hx : |x| < 1 / 4) (s : ℝ) :
    (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x)) +
        s * (-Real.log (1 + 4 * x) / (2 * Real.sqrt (1 + 4 * x)))) / 2 =
      -(Real.sqrt (1 + 4 * x) * Real.log (1 - 4 * x) +
          s * (Real.sqrt (1 - 4 * x) * Real.log (1 + 4 * x))) /
        (4 * Real.sqrt (1 - 16 * x ^ 2)) := by
  have h1 : 0 < 1 + 4 * x := by linarith [abs_lt.mp hx]
  have h2 : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
  have hrt : Real.sqrt (1 + 4 * x) * Real.sqrt (1 - 4 * x) = Real.sqrt (1 - 16 * x ^ 2) := by
    rw [← Real.sqrt_mul h1.le]; ring_nf
  have hs1 : Real.sqrt (1 + 4 * x) ≠ 0 := by positivity
  have hs2 : Real.sqrt (1 - 4 * x) ≠ 0 := by positivity
  rw [← hrt]; field_simp [hs1, hs2]; ring

/-- **Theorem 24** (`Section 5`, `\eqref{O2n_id}`, `L780`):
$\sum_{n=0}^\infty \binom{4n}{2n} O_{2n} x^{2n} =
-\frac{\sqrt{1+4x}\ln(1-4x) + \sqrt{1-4x}\ln(1+4x)}{4\sqrt{1-16x^2}}$
for all $|x| < 1/4$. -/
theorem hasSum_centralBinom_two_mul_mul_oddHarmonic_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦
        (Nat.centralBinom (2 * n) : ℝ) * Harmonic.oddHarmonic (2 * n) 1 * x ^ (2 * n))
      (-(Real.sqrt (1 + 4 * x) * Real.log (1 - 4 * x) +
          Real.sqrt (1 - 4 * x) * Real.log (1 + 4 * x)) /
        (4 * Real.sqrt (1 - 16 * x ^ 2))) := by
  let a : ℕ → ℝ := fun k ↦ (Nat.centralBinom k : ℝ) * Harmonic.oddHarmonic k 1 * x ^ k
  have h1 : HasSum a _ := hasSum_centralBinom_mul_oddHarmonic_mul_pow hx
  have h2 : HasSum (fun k ↦ (-1 : ℝ) ^ k * a k) _ :=
    (hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_mul_pow hx).congr_fun fun _ ↦ by
      dsimp [a]; ring
  have hs := (even_odd_hasSum_split a h1 h2).1
  have hr := thm24_rhs_combine hx 1
  simp only [one_mul] at hr
  rwa [hr] at hs

/-- **Theorem 24** (`Section 5`, `\eqref{O2n_id2}`, `L785`):
$\sum_{n=0}^\infty \binom{4n+2}{2n+1} O_{2n+1} x^{2n+1} =
-\frac{\sqrt{1+4x}\ln(1-4x) - \sqrt{1-4x}\ln(1+4x)}{4\sqrt{1-16x^2}}$
for all $|x| < 1/4$. -/
theorem hasSum_centralBinom_two_mul_add_one_mul_oddHarmonic_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦
        (Nat.centralBinom (2 * n + 1) : ℝ) * Harmonic.oddHarmonic (2 * n + 1) 1 *
          x ^ (2 * n + 1))
      (-(Real.sqrt (1 + 4 * x) * Real.log (1 - 4 * x) -
          Real.sqrt (1 - 4 * x) * Real.log (1 + 4 * x)) /
        (4 * Real.sqrt (1 - 16 * x ^ 2))) := by
  let a : ℕ → ℝ := fun k ↦ (Nat.centralBinom k : ℝ) * Harmonic.oddHarmonic k 1 * x ^ k
  have h1 : HasSum a _ := hasSum_centralBinom_mul_oddHarmonic_mul_pow hx
  have h2 : HasSum (fun k ↦ (-1 : ℝ) ^ k * a k) _ :=
    (hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_mul_pow hx).congr_fun fun _ ↦ by
      dsimp [a]; ring
  have hs := (even_odd_hasSum_split a h1 h2).2
  have hr := thm24_rhs_combine hx (-1)
  rw [show (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x)) -
      -Real.log (1 + 4 * x) / (2 * Real.sqrt (1 + 4 * x))) / 2 =
    (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x)) +
      -1 * (-Real.log (1 + 4 * x) / (2 * Real.sqrt (1 + 4 * x)))) / 2 by ring, hr,
    neg_one_mul, sub_eq_add_neg] at hs
  exact hs

/-! ### Golden-Ratio Square-Root Helper Identities (`L838–843`) -/

private lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma sqrt5_mul_fib (t : ℤ) : √5 * (Int.fib t : ℝ) = φ ^ t - ψ ^ t := by
  rw [Real.coe_intFib_eq]; exact mul_div_cancel₀ _ (by positivity)

private lemma sqrt_goldenRatio_mul_sqrt_neg_goldenConj : Real.sqrt φ * Real.sqrt (-ψ) = 1 := by
  rw [← Real.sqrt_mul Real.goldenRatio_pos.le, mul_neg, Real.goldenRatio_mul_goldenConj, neg_neg,
    Real.sqrt_one]

private lemma sqrt_goldenRatio_mul_zpow_sq_add (t : ℤ) :
    (Real.sqrt φ * φ ^ t) ^ 2 + (Real.sqrt (-ψ) * ψ ^ t) ^ 2 =
      √5 * (Int.fib (2 * t + 1) : ℝ) := by
  have h1 : (Real.sqrt φ * φ ^ t) ^ 2 = φ ^ (2 * t + 1) := by
    rw [mul_pow, Real.sq_sqrt Real.goldenRatio_pos.le,
      show (φ ^ t) ^ 2 = φ ^ (2 * t) by
        rw [show (2 * t : ℤ) = t * (2 : ℕ) by ring, zpow_mul, zpow_natCast],
      zpow_add₀ Real.goldenRatio_ne_zero, zpow_one]; ring
  have h2 : (Real.sqrt (-ψ) * ψ ^ t) ^ 2 = -(ψ ^ (2 * t + 1)) := by
    rw [mul_pow, Real.sq_sqrt (neg_nonneg.mpr Real.goldenConj_neg.le),
      show (ψ ^ t) ^ 2 = ψ ^ (2 * t) by
        rw [show (2 * t : ℤ) = t * (2 : ℕ) by ring, zpow_mul, zpow_natCast],
      zpow_add₀ Real.goldenConj_ne_zero, zpow_one]; ring
  rw [h1, h2, sqrt5_mul_fib]; ring

private lemma sqrt_goldenRatio_mul_zpow_cross (t : ℤ) :
    2 * (Real.sqrt φ * φ ^ t) * (Real.sqrt (-ψ) * ψ ^ t) = 2 * (-1 : ℝ) ^ t := by
  calc 2 * (Real.sqrt φ * φ ^ t) * (Real.sqrt (-ψ) * ψ ^ t)
      = 2 * (Real.sqrt φ * Real.sqrt (-ψ)) * (φ ^ t * ψ ^ t) := by ring
    _ = 2 * 1 * (φ * ψ) ^ t := by rw [sqrt_goldenRatio_mul_sqrt_neg_goldenConj, mul_zpow]
    _ = 2 * (-1 : ℝ) ^ t := by rw [Real.goldenRatio_mul_goldenConj]; ring

private lemma sqrt_goldenRatio_mul_zpow_sub_sign_sq (t : ℤ) :
    (Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * (-ψ) ^ t) =
      (if 0 ≤ t then (1 : ℝ) else -1) *
        Real.sqrt ((Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * (-ψ) ^ t) ^ 2) := by
  set u := Real.sqrt φ * φ ^ t
  set v := Real.sqrt (-ψ) * (-ψ) ^ t
  have hu : 0 < u := mul_pos (Real.sqrt_pos.mpr Real.goldenRatio_pos)
    (zpow_pos Real.goldenRatio_pos t)
  have hv : 0 < v := mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr Real.goldenConj_neg))
    (zpow_pos (neg_pos.mpr Real.goldenConj_neg) t)
  have huv : u * v = 1 := by
    calc u * v = (Real.sqrt φ * Real.sqrt (-ψ)) * (φ * (-ψ)) ^ t := by rw [mul_zpow]; ring
      _ = 1 * (-(φ * ψ)) ^ t := by rw [sqrt_goldenRatio_mul_sqrt_neg_goldenConj]; ring_nf
      _ = 1 := by rw [Real.goldenRatio_mul_goldenConj, neg_neg, one_zpow, one_mul]
  have hrt : 1 < Real.sqrt φ :=
    (Real.lt_sqrt zero_le_one).mpr (by linarith [Real.one_lt_goldenRatio])
  split_ifs with ht
  · have hphi : 1 ≤ φ ^ t := one_le_zpow₀ Real.one_lt_goldenRatio.le ht
    have hu1 : 1 < u := by dsimp [u]; nlinarith
    have hv1 : v < 1 := by nlinarith
    rw [one_mul, Real.sqrt_sq (by linarith)]
  · have hphi : φ ^ t ≤ φ ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
    have hle : u ≤ Real.sqrt φ * φ⁻¹ := by
      dsimp [u]; rw [zpow_neg_one] at hphi
      exact mul_le_mul_of_nonneg_left hphi (Real.sqrt_nonneg _)
    have heq : (Real.sqrt φ * φ⁻¹) ^ 2 = φ⁻¹ := by
      rw [mul_pow, Real.sq_sqrt Real.goldenRatio_pos.le, sq]
      field_simp [Real.goldenRatio_ne_zero]
    have husq : u ^ 2 < 1 :=
      (pow_le_pow_left₀ hu.le hle 2).trans_lt
        (heq.symm ▸ inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
    have hu1 : u < 1 := by nlinarith
    have hv1 : 1 < v := by nlinarith
    rw [show (u - v) ^ 2 = (v - u) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring

/-- **Helper identity (`L838–843`, even plus case)** for all `t : ℤ`. -/
theorem sqrt_goldenRatio_mul_zpow_add_of_even {t : ℤ} (ht : Even t) :
    Real.sqrt φ * φ ^ t + Real.sqrt (-ψ) * ψ ^ t =
      Real.sqrt (√5 * (Int.fib (2 * t + 1) : ℝ) + 2) := by
  have hpsi : ψ ^ t = (-ψ) ^ t := by simpa only [neg_neg] using ht.neg_zpow (-ψ)
  have hsq : (Real.sqrt φ * φ ^ t + Real.sqrt (-ψ) * ψ ^ t) ^ 2 =
      √5 * (Int.fib (2 * t + 1) : ℝ) + 2 := by
    rw [add_sq', sqrt_goldenRatio_mul_zpow_sq_add, sqrt_goldenRatio_mul_zpow_cross, ht.neg_one_zpow,
      mul_one]
  have hpos : 0 ≤ Real.sqrt φ * φ ^ t + Real.sqrt (-ψ) * ψ ^ t := by
    rw [hpsi]
    have := mul_pos (Real.sqrt_pos.mpr Real.goldenRatio_pos) (zpow_pos Real.goldenRatio_pos t)
    have := mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr Real.goldenConj_neg))
      (zpow_pos (neg_pos.mpr Real.goldenConj_neg) t)
    linarith
  rw [← hsq, Real.sqrt_sq hpos]

/-- **Helper identity (`L838–843`, even minus case)** for all `t : ℤ`. -/
theorem sqrt_goldenRatio_mul_zpow_sub_of_even {t : ℤ} (ht : Even t) :
    Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * ψ ^ t =
      (if 0 ≤ t then (1 : ℝ) else -1) * Real.sqrt (√5 * (Int.fib (2 * t + 1) : ℝ) - 2) := by
  have hpsi : ψ ^ t = (-ψ) ^ t := by simpa only [neg_neg] using ht.neg_zpow (-ψ)
  have hsq : (Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * (-ψ) ^ t) ^ 2 =
      √5 * (Int.fib (2 * t + 1) : ℝ) - 2 := by
    rw [← hpsi, sub_sq', sqrt_goldenRatio_mul_zpow_sq_add, sqrt_goldenRatio_mul_zpow_cross,
      ht.neg_one_zpow, mul_one]
  rw [hpsi, sqrt_goldenRatio_mul_zpow_sub_sign_sq, hsq]

/-- **Helper identity (`L838–843`, odd plus case)** for all `t : ℤ`. -/
theorem sqrt_goldenRatio_mul_zpow_add_of_odd {t : ℤ} (ht : Odd t) :
    Real.sqrt φ * φ ^ t + Real.sqrt (-ψ) * ψ ^ t =
      (if 0 ≤ t then (1 : ℝ) else -1) * Real.sqrt (√5 * (Int.fib (2 * t + 1) : ℝ) - 2) := by
  have hpsi : ψ ^ t = -((-ψ) ^ t) := by simpa only [neg_neg] using ht.neg_zpow (-ψ)
  have hsq : (Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * (-ψ) ^ t) ^ 2 =
      √5 * (Int.fib (2 * t + 1) : ℝ) - 2 := by
    rw [show Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * (-ψ) ^ t =
        Real.sqrt φ * φ ^ t + Real.sqrt (-ψ) * ψ ^ t by rw [hpsi]; ring,
      add_sq', sqrt_goldenRatio_mul_zpow_sq_add, sqrt_goldenRatio_mul_zpow_cross, ht.neg_one_zpow]
    ring
  rw [show Real.sqrt φ * φ ^ t + Real.sqrt (-ψ) * ψ ^ t =
      Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * (-ψ) ^ t by rw [hpsi]; ring,
    sqrt_goldenRatio_mul_zpow_sub_sign_sq, hsq]

/-- **Helper identity (`L838–843`, odd minus case)** for all `t : ℤ`. -/
theorem sqrt_goldenRatio_mul_zpow_sub_of_odd {t : ℤ} (ht : Odd t) :
    Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * ψ ^ t =
      Real.sqrt (√5 * (Int.fib (2 * t + 1) : ℝ) + 2) := by
  have hpsi : ψ ^ t = -((-ψ) ^ t) := by simpa only [neg_neg] using ht.neg_zpow (-ψ)
  have hsq : (Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * ψ ^ t) ^ 2 =
      √5 * (Int.fib (2 * t + 1) : ℝ) + 2 := by
    rw [sub_sq', sqrt_goldenRatio_mul_zpow_sq_add, sqrt_goldenRatio_mul_zpow_cross, ht.neg_one_zpow]
    ring
  have hpos : 0 ≤ Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * ψ ^ t := by
    have := mul_pos (Real.sqrt_pos.mpr Real.goldenRatio_pos) (zpow_pos Real.goldenRatio_pos t)
    have := mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr Real.goldenConj_neg))
      (zpow_pos (neg_pos.mpr Real.goldenConj_neg) t)
    rw [hpsi]; linarith
  rw [← hsq, Real.sqrt_sq hpos]

/-- Unified signed helper identity (`L838–843`, plus case) for all `t : ℤ`. -/
theorem sqrt_goldenRatio_mul_zpow_add (t : ℤ) :
    Real.sqrt φ * φ ^ t + Real.sqrt (-ψ) * ψ ^ t =
      if Even t then Real.sqrt (√5 * (Int.fib (2 * t + 1) : ℝ) + 2)
      else (if 0 ≤ t then (1 : ℝ) else -1) *
        Real.sqrt (√5 * (Int.fib (2 * t + 1) : ℝ) - 2) := by
  by_cases ht : Even t
  · simp only [ht, ↓reduceIte]; exact sqrt_goldenRatio_mul_zpow_add_of_even ht
  · simp only [ht, ↓reduceIte]
    exact sqrt_goldenRatio_mul_zpow_add_of_odd (Int.not_even_iff_odd.mp ht)

/-- Unified signed helper identity (`L838–843`, minus case) for all `t : ℤ`. -/
theorem sqrt_goldenRatio_mul_zpow_sub (t : ℤ) :
    Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * ψ ^ t =
      if Even t then (if 0 ≤ t then (1 : ℝ) else -1) *
        Real.sqrt (√5 * (Int.fib (2 * t + 1) : ℝ) - 2)
      else Real.sqrt (√5 * (Int.fib (2 * t + 1) : ℝ) + 2) := by
  by_cases ht : Even t
  · simp only [ht, ↓reduceIte]; exact sqrt_goldenRatio_mul_zpow_sub_of_even ht
  · simp only [ht, ↓reduceIte]
    exact sqrt_goldenRatio_mul_zpow_sub_of_odd (Int.not_even_iff_odd.mp ht)

/-- Exact printed helper identity (`L838–843`, plus case) for nonnegative `t : ℤ`. -/
theorem sqrt_goldenRatio_mul_zpow_add_of_nonneg {t : ℤ} (ht : 0 ≤ t) :
    Real.sqrt φ * φ ^ t + Real.sqrt (-ψ) * ψ ^ t =
      Real.sqrt (√5 * (Int.fib (2 * t + 1) : ℝ) + if Even t then 2 else -2) := by
  rw [sqrt_goldenRatio_mul_zpow_add]
  rcases Int.even_or_odd t with he | ho
  · simp [he]
  · simp [Int.not_even_iff_odd.mpr ho, ht, sub_eq_add_neg]

/-- Exact printed helper identity (`L838–843`, minus case) for nonnegative `t : ℤ`. -/
theorem sqrt_goldenRatio_mul_zpow_sub_of_nonneg {t : ℤ} (ht : 0 ≤ t) :
    Real.sqrt φ * φ ^ t - Real.sqrt (-ψ) * ψ ^ t =
      Real.sqrt (√5 * (Int.fib (2 * t + 1) : ℝ) + if Even t then -2 else 2) := by
  rw [sqrt_goldenRatio_mul_zpow_sub]
  rcases Int.even_or_odd t with he | ho
  · simp [he, ht, sub_eq_add_neg]
  · simp [Int.not_even_iff_odd.mpr ho]

/-! ### Theorem 25 (`\label{th17}`, `L792–858`): Binet Evaluation at `x = φ/8, ψ/8` -/

private noncomputable def chenEven (x : ℝ) : ℝ :=
  -(Real.sqrt (1 + 4 * x) * Real.log (1 - 4 * x) +
      Real.sqrt (1 - 4 * x) * Real.log (1 + 4 * x)) /
    (4 * Real.sqrt (1 - 16 * x ^ 2))

private lemma abs_phi_div_eight_lt : |φ / 8| < 1 / 4 := by
  rw [abs_of_pos (by positivity [Real.goldenRatio_pos])]; linarith [Real.goldenRatio_lt_two]

private lemma abs_psi_div_eight_lt : |ψ / 8| < 1 / 4 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_neg Real.goldenConj_neg]
  linarith [Real.neg_one_lt_goldenConj]

private lemma chenEven_eq_split {x : ℝ} (hx : |x| < 1 / 4) :
    chenEven x = -Real.log (1 - 4 * x) / (4 * Real.sqrt (1 - 4 * x)) -
      Real.log (1 + 4 * x) / (4 * Real.sqrt (1 + 4 * x)) := by
  have h1 : 0 < 1 + 4 * x := by linarith [abs_lt.mp hx]
  have h2 : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
  have hrt : Real.sqrt (1 - 16 * x ^ 2) = Real.sqrt (1 + 4 * x) * Real.sqrt (1 - 4 * x) := by
    rw [← Real.sqrt_mul h1.le]; ring_nf
  have hs1 : Real.sqrt (1 + 4 * x) ≠ 0 := by positivity
  have hs2 : Real.sqrt (1 - 4 * x) ≠ 0 := by positivity
  rw [chenEven, hrt]; field_simp [hs1, hs2]; ring

private lemma zpow_mul_chenEven_phi (t : ℤ) :
    φ ^ t * chenEven (φ / 8) =
      √2 / 4 * φ ^ (t + 1) * (2 * Real.log φ + Real.log 2) -
        √2 / (4 * √(√5)) * (Real.sqrt φ * φ ^ (t - 1)) *
          (1 / 2 * Real.log 5 + Real.log φ - Real.log 2) := by
  rw [chenEven_eq_split abs_phi_div_eight_lt]
  have hsub : 1 - 4 * (φ / 8) = ψ ^ 2 / 2 := by
    linarith [Real.goldenRatio_add_goldenConj, Real.goldenConj_sq]
  have hadd : 1 + 4 * (φ / 8) = √5 * φ / 2 := by linarith [goldenRatio_add_two]
  have hrt_sub : Real.sqrt (1 - 4 * (φ / 8)) = (-ψ) / √2 := by
    rw [hsub, Real.sqrt_div (sq_nonneg ψ), show ψ ^ 2 = (-ψ) ^ 2 by ring,
      Real.sqrt_sq (neg_pos.mpr Real.goldenConj_neg).le]
  have hrt_add : Real.sqrt (1 + 4 * (φ / 8)) = √(√5) * Real.sqrt φ / √2 := by
    rw [hadd, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hlog_sub : Real.log (1 - 4 * (φ / 8)) = -2 * Real.log φ - Real.log 2 := by
    rw [hsub, Real.log_div (pow_ne_zero 2 Real.goldenConj_ne_zero) (by norm_num),
      show ψ ^ 2 = (-ψ) ^ 2 by ring, Real.log_pow, ← Real.inv_goldenRatio, Real.log_inv]
    push_cast; ring
  have hlog_add : Real.log (1 + 4 * (φ / 8)) = 1 / 2 * Real.log 5 + Real.log φ - Real.log 2 := by
    rw [hadd, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) Real.goldenRatio_ne_zero, Real.log_sqrt (by norm_num)]; ring
  have hs2 : (√2 : ℝ) ≠ 0 := by positivity
  have hs5 : √(√5) ≠ 0 := by positivity
  have hsphi : Real.sqrt φ ≠ 0 := by positivity
  have hpsi_ne : (-ψ) ≠ 0 := neg_ne_zero.mpr Real.goldenConj_ne_zero
  have h1 : φ ^ t * (-ψ)⁻¹ = φ ^ (t + 1) := by
    rw [← Real.inv_goldenRatio, inv_inv, zpow_add₀ Real.goldenRatio_ne_zero, zpow_one]
  have h2 : φ ^ t / Real.sqrt φ = Real.sqrt φ * φ ^ (t - 1) := by
    have hphi_sub : φ ^ t = φ ^ (t - 1) * φ := by
      calc φ ^ t = φ ^ ((t - 1) + 1) := by ring_nf
        _ = φ ^ (t - 1) * φ := by rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one]
    have hrt_div : φ / Real.sqrt φ = Real.sqrt φ :=
      (div_eq_iff hsphi).mpr (by rw [← sq, Real.sq_sqrt Real.goldenRatio_pos.le])
    rw [hphi_sub, mul_div_assoc, hrt_div, mul_comm]
  rw [hrt_sub, hrt_add, hlog_sub, hlog_add]
  calc φ ^ t * (-(-2 * Real.log φ - Real.log 2) / (4 * ((-ψ) / √2)) -
        (1 / 2 * Real.log 5 + Real.log φ - Real.log 2) / (4 * (√(√5) * Real.sqrt φ / √2)))
      = √2 / 4 * (φ ^ t * (-ψ)⁻¹) * (2 * Real.log φ + Real.log 2) -
          √2 / (4 * √(√5)) * (φ ^ t / Real.sqrt φ) *
            (1 / 2 * Real.log 5 + Real.log φ - Real.log 2) := by
        field_simp [hs2, hs5, hsphi, hpsi_ne]; ring
    _ = _ := by rw [h1, h2]

private lemma zpow_mul_chenEven_psi (t : ℤ) :
    ψ ^ t * chenEven (ψ / 8) =
      √2 / 4 * ψ ^ (t + 1) * (2 * Real.log φ - Real.log 2) +
        √2 / (4 * √(√5)) * (Real.sqrt (-ψ) * ψ ^ (t - 1)) *
          (1 / 2 * Real.log 5 - Real.log φ - Real.log 2) := by
  rw [chenEven_eq_split abs_psi_div_eight_lt]
  have hneg_psi : 0 < -ψ := neg_pos.mpr Real.goldenConj_neg
  have hsub : 1 - 4 * (ψ / 8) = φ ^ 2 / 2 := by
    linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sq]
  have hadd : 1 + 4 * (ψ / 8) = √5 * (-ψ) / 2 := by
    have h1 : √5 * (-ψ) = 2 + ψ := by
      rw [← Real.goldenRatio_sub_goldenConj]
      calc (φ - ψ) * (-ψ) = -(φ * ψ) + ψ ^ 2 := by ring
        _ = -(-1) + (ψ + 1) := by rw [Real.goldenRatio_mul_goldenConj, Real.goldenConj_sq]
        _ = 2 + ψ := by ring
    linarith
  have hrt_sub : Real.sqrt (1 - 4 * (ψ / 8)) = φ / √2 := by
    rw [hsub, Real.sqrt_div (sq_nonneg φ), Real.sqrt_sq Real.goldenRatio_pos.le]
  have hrt_add : Real.sqrt (1 + 4 * (ψ / 8)) = √(√5) * Real.sqrt (-ψ) / √2 := by
    rw [hadd, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hlog_sub : Real.log (1 - 4 * (ψ / 8)) = 2 * Real.log φ - Real.log 2 := by
    rw [hsub, Real.log_div (pow_ne_zero 2 Real.goldenRatio_ne_zero) (by norm_num), Real.log_pow]
    push_cast; ring
  have hlog_add : Real.log (1 + 4 * (ψ / 8)) = 1 / 2 * Real.log 5 - Real.log φ - Real.log 2 := by
    rw [hadd, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) hneg_psi.ne', Real.log_sqrt (by norm_num),
      ← Real.inv_goldenRatio, Real.log_inv]; ring
  have hs2 : (√2 : ℝ) ≠ 0 := by positivity
  have hs5 : √(√5) ≠ 0 := by positivity
  have hspsi : Real.sqrt (-ψ) ≠ 0 := by positivity
  have hphi_ne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have h1 : ψ ^ t * φ⁻¹ = -(ψ ^ (t + 1)) := by
    rw [Real.inv_goldenRatio, zpow_add₀ Real.goldenConj_ne_zero, zpow_one]; ring
  have h2 : ψ ^ t / Real.sqrt (-ψ) = -(Real.sqrt (-ψ) * ψ ^ (t - 1)) := by
    have hpsi_sub : ψ ^ t = ψ ^ (t - 1) * ψ := by
      calc ψ ^ t = ψ ^ ((t - 1) + 1) := by ring_nf
        _ = ψ ^ (t - 1) * ψ := by rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one]
    have hrt_div : (-ψ) / Real.sqrt (-ψ) = Real.sqrt (-ψ) :=
      (div_eq_iff hspsi).mpr (by rw [← sq, Real.sq_sqrt hneg_psi.le])
    rw [hpsi_sub, show ψ ^ (t - 1) * ψ = -(ψ ^ (t - 1) * (-ψ)) by ring, neg_div,
      mul_div_assoc, hrt_div, mul_comm]
  rw [hrt_sub, hrt_add, hlog_sub, hlog_add]
  calc ψ ^ t * (-(2 * Real.log φ - Real.log 2) / (4 * (φ / √2)) -
        (1 / 2 * Real.log 5 - Real.log φ - Real.log 2) / (4 * (√(√5) * Real.sqrt (-ψ) / √2)))
      = -(√2 / 4 * (ψ ^ t * φ⁻¹) * (2 * Real.log φ - Real.log 2)) -
          √2 / (4 * √(√5)) * (ψ ^ t / Real.sqrt (-ψ)) *
            (1 / 2 * Real.log 5 - Real.log φ - Real.log 2) := by
        field_simp [hs2, hs5, hspsi, hphi_ne]
    _ = _ := by rw [h1, h2]; ring

private lemma hasSum_cb_even_oh_binet (c₁ c₂ : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        Harmonic.oddHarmonic (2 * (n + 1)) 1 / 64 ^ (n + 1) *
          (c₁ * φ ^ (2 * ((n : ℤ) + 1)) + c₂ * ψ ^ (2 * ((n : ℤ) + 1))))
      (c₁ * chenEven (φ / 8) + c₂ * chenEven (ψ / 8)) := by
  have hphi :=
    (hasSum_centralBinom_two_mul_mul_oddHarmonic_mul_pow abs_phi_div_eight_lt).mul_left c₁
  have hpsi :=
    (hasSum_centralBinom_two_mul_mul_oddHarmonic_mul_pow abs_psi_div_eight_lt).mul_left c₂
  have hshift := (hasSum_nat_add_iff' 1).mpr (hphi.add hpsi)
  simp only [sum_range_one, mul_zero, Harmonic.oddHarmonic_zero_left, zero_mul, add_zero,
    sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hpow : ∀ x : ℝ, (x / 8) ^ (2 * (n + 1)) = x ^ (2 * ((n : ℤ) + 1)) / 64 ^ (n + 1) := by
    intro x
    rw [div_pow, show (8 : ℝ) ^ (2 * (n + 1)) = 64 ^ (n + 1) by rw [pow_mul]; norm_num,
      show (2 * ((n : ℤ) + 1) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [hpow φ, hpow ψ]; ring

private lemma hasSum_cb_even_oh_fib_base (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.fib (2 * ((n : ℤ) + 1) + t) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 20 *
        ((10 * (Int.fib (t + 1) : ℝ) -
            √(√5) * (Real.sqrt φ * φ ^ (t - 1) - Real.sqrt (-ψ) * ψ ^ (t - 1))) * Real.log φ +
          (√5 * (Int.lucas (t + 1) : ℝ) +
            √(√5) * (Real.sqrt φ * φ ^ (t - 1) + Real.sqrt (-ψ) * ψ ^ (t - 1))) * Real.log 2 -
          √(√5) / 2 * (Real.sqrt φ * φ ^ (t - 1) + Real.sqrt (-ψ) * ψ ^ (t - 1)) *
            Real.log 5)) := by
  have hb := hasSum_cb_even_oh_binet (φ ^ t / √5) (-ψ ^ t / √5)
  have hrhs :
      (φ ^ t / √5) * chenEven (φ / 8) + (-ψ ^ t / √5) * chenEven (ψ / 8) =
        √2 / 20 *
          ((10 * (Int.fib (t + 1) : ℝ) -
              √(√5) * (Real.sqrt φ * φ ^ (t - 1) - Real.sqrt (-ψ) * ψ ^ (t - 1))) * Real.log φ +
            (√5 * (Int.lucas (t + 1) : ℝ) +
              √(√5) * (Real.sqrt φ * φ ^ (t - 1) + Real.sqrt (-ψ) * ψ ^ (t - 1))) * Real.log 2 -
            √(√5) / 2 * (Real.sqrt φ * φ ^ (t - 1) + Real.sqrt (-ψ) * ψ ^ (t - 1)) *
              Real.log 5) := by
    have hcalc : (φ ^ t / √5) * chenEven (φ / 8) + (-ψ ^ t / √5) * chenEven (ψ / 8) =
        (φ ^ t * chenEven (φ / 8) - ψ ^ t * chenEven (ψ / 8)) / √5 := by ring
    rw [hcalc, zpow_mul_chenEven_phi, zpow_mul_chenEven_psi, Real.coe_intFib_eq, coe_lucas_eq]
    have h54 : √(√5) ^ 2 = √5 := Real.sq_sqrt (by positivity)
    have hrt5 : (√5 : ℝ) ≠ 0 := by positivity
    have hrt54 : √(√5) ≠ 0 := by positivity
    field_simp [hrt5, hrt54]; ring_nf; simp only [h54]; ring_nf; simp only [sqrt5_sq]; ring
  rw [hrhs] at hb
  refine hb.congr_fun fun n ↦ ?_
  rw [Real.coe_intFib_eq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
  ring

private lemma hasSum_cb_even_oh_lucas_base (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.lucas (2 * ((n : ℤ) + 1) + t) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 4 *
        ((2 * (Int.lucas (t + 1) : ℝ) -
            1 / √(√5) * (Real.sqrt φ * φ ^ (t - 1) + Real.sqrt (-ψ) * ψ ^ (t - 1))) * Real.log φ +
          (√5 * (Int.fib (t + 1) : ℝ) +
            1 / √(√5) * (Real.sqrt φ * φ ^ (t - 1) - Real.sqrt (-ψ) * ψ ^ (t - 1))) * Real.log 2 -
          1 / (2 * √(√5)) * (Real.sqrt φ * φ ^ (t - 1) - Real.sqrt (-ψ) * ψ ^ (t - 1)) *
            Real.log 5)) := by
  have hb := hasSum_cb_even_oh_binet (φ ^ t) (ψ ^ t)
  have hrhs :
      φ ^ t * chenEven (φ / 8) + ψ ^ t * chenEven (ψ / 8) =
        √2 / 4 *
          ((2 * (Int.lucas (t + 1) : ℝ) -
              1 / √(√5) * (Real.sqrt φ * φ ^ (t - 1) + Real.sqrt (-ψ) * ψ ^ (t - 1))) *
              Real.log φ +
            (√5 * (Int.fib (t + 1) : ℝ) +
              1 / √(√5) * (Real.sqrt φ * φ ^ (t - 1) - Real.sqrt (-ψ) * ψ ^ (t - 1))) *
              Real.log 2 -
            1 / (2 * √(√5)) * (Real.sqrt φ * φ ^ (t - 1) - Real.sqrt (-ψ) * ψ ^ (t - 1)) *
              Real.log 5) := by
    rw [zpow_mul_chenEven_phi, zpow_mul_chenEven_psi, sqrt5_mul_fib, coe_lucas_eq]
    have hrt54 : √(√5) ≠ 0 := by positivity
    field_simp [hrt54]; ring
  rw [hrhs] at hb
  refine hb.congr_fun fun n ↦ ?_
  rw [coe_lucas_eq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]; ring

/-! ### Theorem 25 (`\label{th17}`, `L792–858`): Unified Forms, `t ≥ 1`, Errata, `t = 1` -/

private lemma odd_sub_one {t : ℤ} (ht : Even t) : Odd (t - 1) := by
  obtain ⟨k, rfl⟩ := ht; exact ⟨k - 1, by ring⟩

private lemma even_sub_one {t : ℤ} (ht : Odd t) : Even (t - 1) := by
  obtain ⟨k, rfl⟩ := ht; exact ⟨k, by ring⟩

private lemma zero_le_sub_one_iff (t : ℤ) : (0 ≤ t - 1) ↔ (1 ≤ t) := by omega

/-- **Unified Theorem 25** (`Section 5`, `L796–801`, Fibonacci, even `t : ℤ`). -/
theorem hasSum_centralBinom_two_mul_mul_fib_div_sixtyFour_pow_mul_oddHarmonic_of_even
    {t : ℤ} (ht : Even t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.fib (2 * ((n : ℤ) + 1) + t) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 20 *
        ((10 * (Int.fib (t + 1) : ℝ) -
            √(√5) * Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) + 2)) * Real.log φ +
          (√5 * (Int.lucas (t + 1) : ℝ) +
            √(√5) * ((if (1 : ℤ) ≤ t then (1 : ℝ) else -1) *
              Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) - 2))) * Real.log 2 -
          √(√5) / 2 * ((if (1 : ℤ) ≤ t then (1 : ℝ) else -1) *
            Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) - 2)) * Real.log 5)) := by
  have hb := hasSum_cb_even_oh_fib_base t
  rw [sqrt_goldenRatio_mul_zpow_add_of_odd (odd_sub_one ht),
    sqrt_goldenRatio_mul_zpow_sub_of_odd (odd_sub_one ht),
    show 2 * (t - 1) + 1 = 2 * t - 1 by ring] at hb
  simpa only [zero_le_sub_one_iff] using hb

/-- **Unified Theorem 25** (`Section 5`, `L802–806`, Fibonacci, odd `t : ℤ`). -/
theorem hasSum_centralBinom_two_mul_mul_fib_div_sixtyFour_pow_mul_oddHarmonic_of_odd
    {t : ℤ} (ht : Odd t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.fib (2 * ((n : ℤ) + 1) + t) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 20 *
        ((10 * (Int.fib (t + 1) : ℝ) -
            √(√5) * ((if (1 : ℤ) ≤ t then (1 : ℝ) else -1) *
              Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) - 2))) * Real.log φ +
          (√5 * (Int.lucas (t + 1) : ℝ) +
            √(√5) * Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) + 2)) * Real.log 2 -
          √(√5) / 2 * Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) + 2) * Real.log 5)) := by
  have hb := hasSum_cb_even_oh_fib_base t
  rw [sqrt_goldenRatio_mul_zpow_add_of_even (even_sub_one ht),
    sqrt_goldenRatio_mul_zpow_sub_of_even (even_sub_one ht),
    show 2 * (t - 1) + 1 = 2 * t - 1 by ring] at hb
  simpa only [zero_le_sub_one_iff] using hb

/-- **Unified Theorem 25** (`Section 5`, `L812–816`, Lucas, even `t : ℤ`). -/
theorem hasSum_centralBinom_two_mul_mul_lucas_div_sixtyFour_pow_mul_oddHarmonic_of_even
    {t : ℤ} (ht : Even t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.lucas (2 * ((n : ℤ) + 1) + t) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 4 *
        ((2 * (Int.lucas (t + 1) : ℝ) -
            1 / √(√5) * ((if (1 : ℤ) ≤ t then (1 : ℝ) else -1) *
              Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) - 2))) * Real.log φ +
          (√5 * (Int.fib (t + 1) : ℝ) +
            1 / √(√5) * Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) + 2)) * Real.log 2 -
          1 / (2 * √(√5)) * Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) + 2) * Real.log 5)) := by
  have hb := hasSum_cb_even_oh_lucas_base t
  rw [sqrt_goldenRatio_mul_zpow_add_of_odd (odd_sub_one ht),
    sqrt_goldenRatio_mul_zpow_sub_of_odd (odd_sub_one ht),
    show 2 * (t - 1) + 1 = 2 * t - 1 by ring] at hb
  simpa only [zero_le_sub_one_iff] using hb

/-- **Unified Theorem 25** (`Section 5`, `L817–821`, Lucas, odd `t : ℤ`). -/
theorem hasSum_centralBinom_two_mul_mul_lucas_div_sixtyFour_pow_mul_oddHarmonic_of_odd
    {t : ℤ} (ht : Odd t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.lucas (2 * ((n : ℤ) + 1) + t) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 4 *
        ((2 * (Int.lucas (t + 1) : ℝ) -
            1 / √(√5) * Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) + 2)) * Real.log φ +
          (√5 * (Int.fib (t + 1) : ℝ) +
            1 / √(√5) * ((if (1 : ℤ) ≤ t then (1 : ℝ) else -1) *
              Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) - 2))) * Real.log 2 -
          1 / (2 * √(√5)) * ((if (1 : ℤ) ≤ t then (1 : ℝ) else -1) *
            Real.sqrt (√5 * (Int.fib (2 * t - 1) : ℝ) - 2)) * Real.log 5)) := by
  have hb := hasSum_cb_even_oh_lucas_base t
  rw [sqrt_goldenRatio_mul_zpow_add_of_even (even_sub_one ht),
    sqrt_goldenRatio_mul_zpow_sub_of_even (even_sub_one ht),
    show 2 * (t - 1) + 1 = 2 * t - 1 by ring] at hb
  simpa only [zero_le_sub_one_iff] using hb

/-- **Theorem 25** (`Section 5`, `L795–801`, Fibonacci, even `t ≥ 1`). -/
theorem hasSum_centralBinom_two_mul_mul_fib_div_sixtyFour_pow_mul_oddHarmonic_nat_of_even
    {t : ℕ} (ht1 : 1 ≤ t) (ht : Even t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.fib (2 * ((n : ℤ) + 1) + (t : ℤ)) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 20 *
        ((10 * (Int.fib ((t : ℤ) + 1) : ℝ) -
            √(√5) * Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) + 2)) * Real.log φ +
          (√5 * (Int.lucas ((t : ℤ) + 1) : ℝ) +
            √(√5) * Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) - 2)) * Real.log 2 -
          √(√5) / 2 * Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) - 2) * Real.log 5)) := by
  have h1 : (1 : ℤ) ≤ (t : ℤ) := by omega
  simpa [h1] using hasSum_centralBinom_two_mul_mul_fib_div_sixtyFour_pow_mul_oddHarmonic_of_even
    ((Int.even_natCast t).mpr ht)

/-- **Theorem 25** (`Section 5`, `L802–806`, Fibonacci, odd `t ≥ 1`). -/
theorem hasSum_centralBinom_two_mul_mul_fib_div_sixtyFour_pow_mul_oddHarmonic_nat_of_odd
    {t : ℕ} (ht1 : 1 ≤ t) (ht : Odd t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.fib (2 * ((n : ℤ) + 1) + (t : ℤ)) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 20 *
        ((10 * (Int.fib ((t : ℤ) + 1) : ℝ) -
            √(√5) * Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) - 2)) * Real.log φ +
          (√5 * (Int.lucas ((t : ℤ) + 1) : ℝ) +
            √(√5) * Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) + 2)) * Real.log 2 -
          √(√5) / 2 * Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) + 2) * Real.log 5)) := by
  have htZ : Odd (t : ℤ) := by obtain ⟨k, rfl⟩ := ht; exact ⟨k, by push_cast; ring⟩
  have h1 : (1 : ℤ) ≤ (t : ℤ) := by omega
  simpa [h1] using hasSum_centralBinom_two_mul_mul_fib_div_sixtyFour_pow_mul_oddHarmonic_of_odd htZ

/-- **Theorem 25** (`Section 5`, `L810–816`, Lucas, even `t ≥ 1`). -/
theorem hasSum_centralBinom_two_mul_mul_lucas_div_sixtyFour_pow_mul_oddHarmonic_nat_of_even
    {t : ℕ} (ht1 : 1 ≤ t) (ht : Even t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.lucas (2 * ((n : ℤ) + 1) + (t : ℤ)) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 4 *
        ((2 * (Int.lucas ((t : ℤ) + 1) : ℝ) -
            1 / √(√5) * Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) - 2)) * Real.log φ +
          (√5 * (Int.fib ((t : ℤ) + 1) : ℝ) +
            1 / √(√5) * Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) + 2)) * Real.log 2 -
          1 / (2 * √(√5)) *
            Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) + 2) * Real.log 5)) := by
  have h1 : (1 : ℤ) ≤ (t : ℤ) := by omega
  simpa [h1] using hasSum_centralBinom_two_mul_mul_lucas_div_sixtyFour_pow_mul_oddHarmonic_of_even
    ((Int.even_natCast t).mpr ht)

/-- **Theorem 25** (`Section 5`, `L817–821`, Lucas, odd `t ≥ 1`). -/
theorem hasSum_centralBinom_two_mul_mul_lucas_div_sixtyFour_pow_mul_oddHarmonic_nat_of_odd
    {t : ℕ} (ht1 : 1 ≤ t) (ht : Odd t) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.lucas (2 * ((n : ℤ) + 1) + (t : ℤ)) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 4 *
        ((2 * (Int.lucas ((t : ℤ) + 1) : ℝ) -
            1 / √(√5) * Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) + 2)) * Real.log φ +
          (√5 * (Int.fib ((t : ℤ) + 1) : ℝ) +
            1 / √(√5) * Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) - 2)) * Real.log 2 -
          1 / (2 * √(√5)) *
            Real.sqrt (√5 * (Int.fib (2 * (t : ℤ) - 1) : ℝ) - 2) * Real.log 5)) := by
  have htZ : Odd (t : ℤ) := by obtain ⟨k, rfl⟩ := ht; exact ⟨k, by push_cast; ring⟩
  have h1 : (1 : ℤ) ≤ (t : ℤ) := by omega
  simpa [h1] using
    hasSum_centralBinom_two_mul_mul_lucas_div_sixtyFour_pow_mul_oddHarmonic_of_odd htZ

private lemma sqrt_sqrt5_sub_two_pos : 0 < Real.sqrt (√5 - 2) := by
  refine Real.sqrt_pos.mpr ?_
  have hgt : 2 < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **Erratum (`Theorem 25`, `L795–801`)**: the printed Fibonacci formula fails at `t = 0`. -/
theorem not_thm25_printed_fib_zero :
    ¬ HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.fib (2 * ((n : ℤ) + 1) + 0) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 20 *
        ((10 * (Int.fib (0 + 1 : ℤ) : ℝ) -
            √(√5) * Real.sqrt (√5 * (Int.fib (2 * (0 : ℤ) - 1) : ℝ) + 2)) * Real.log φ +
          (√5 * (Int.lucas (0 + 1 : ℤ) : ℝ) +
            √(√5) * Real.sqrt (√5 * (Int.fib (2 * (0 : ℤ) - 1) : ℝ) - 2)) * Real.log 2 -
          √(√5) / 2 * Real.sqrt (√5 * (Int.fib (2 * (0 : ℤ) - 1) : ℝ) - 2) * Real.log 5)) := by
  intro hprint
  have htrue := hasSum_centralBinom_two_mul_mul_fib_div_sixtyFour_pow_mul_oddHarmonic_of_even
    (t := 0) (by decide)
  have heq := htrue.unique hprint
  have hfm : Int.fib (2 * (0 : ℤ) - 1) = 1 := rfl
  have hf1 : Int.fib (0 + 1 : ℤ) = 1 := rfl
  rw [hfm, hf1] at heq
  simp only [show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte, Int.cast_one, mul_one] at heq
  have hgap : √2 / 10 * √(√5) * Real.sqrt (√5 - 2) * (Real.log 2 - Real.log 5 / 2) = 0 := by
    linarith
  have hlog : Real.log 2 - Real.log 5 / 2 < 0 := by
    have hlt : ((2 : ℕ) : ℝ) * Real.log 2 < Real.log 5 := by
      rw [← Real.log_pow]; norm_num; exact Real.log_lt_log (by norm_num) (by norm_num)
    norm_num at hlt; linarith
  have hpos : 0 < √2 / 10 * √(√5) * Real.sqrt (√5 - 2) := by
    have := sqrt_sqrt5_sub_two_pos; positivity
  nlinarith

/-- **Erratum (`Theorem 25`, `L810–816`)**: the printed Lucas formula fails at `t = 0`. -/
theorem not_thm25_printed_lucas_zero :
    ¬ HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.lucas (2 * ((n : ℤ) + 1) + 0) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 4 *
        ((2 * (Int.lucas (0 + 1 : ℤ) : ℝ) -
            1 / √(√5) * Real.sqrt (√5 * (Int.fib (2 * (0 : ℤ) - 1) : ℝ) - 2)) * Real.log φ +
          (√5 * (Int.fib (0 + 1 : ℤ) : ℝ) +
            1 / √(√5) * Real.sqrt (√5 * (Int.fib (2 * (0 : ℤ) - 1) : ℝ) + 2)) * Real.log 2 -
          1 / (2 * √(√5)) * Real.sqrt (√5 * (Int.fib (2 * (0 : ℤ) - 1) : ℝ) + 2) *
            Real.log 5)) := by
  intro hprint
  have htrue := hasSum_centralBinom_two_mul_mul_lucas_div_sixtyFour_pow_mul_oddHarmonic_of_even
    (t := 0) (by decide)
  have heq := htrue.unique hprint
  have hfm : Int.fib (2 * (0 : ℤ) - 1) = 1 := rfl
  have hf1 : Int.fib (0 + 1 : ℤ) = 1 := rfl
  rw [hfm, hf1] at heq
  simp only [show ¬ ((1 : ℤ) ≤ 0) by omega, ↓reduceIte, Int.cast_one, mul_one] at heq
  have hgap : √2 / 2 * (1 / √(√5)) * Real.sqrt (√5 - 2) * Real.log φ = 0 := by linarith
  have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hrt := sqrt_sqrt5_sub_two_pos
  have hpos : 0 < √2 / 2 * (1 / √(√5)) * Real.sqrt (√5 - 2) * Real.log φ := by positivity
  linarith

/-- **Theorem 25 (`t = 1` Fibonacci case, `L848–851`)**:
$\sum_{n=1}^\infty \binom{4n}{2n} \frac{F_{2n+1}}{64^n} O_{2n} =
\frac{\sqrt{2}}{20}\big((10 - \sqrt{5-2\sqrt{5}})\ln\varphi +
(3\sqrt{5} + \sqrt{5+2\sqrt{5}})\ln 2 - \frac{1}{2}\sqrt{5+2\sqrt{5}}\ln 5\big)$. -/
theorem
    hasSum_centralBinom_two_mul_mul_fib_two_mul_add_one_div_sixtyFour_pow_mul_oddHarmonic :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.fib (2 * ((n : ℤ) + 1) + 1) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√2 / 20 *
        ((10 - Real.sqrt (5 - 2 * √5)) * Real.log φ +
          (3 * √5 + Real.sqrt (5 + 2 * √5)) * Real.log 2 -
          1 / 2 * Real.sqrt (5 + 2 * √5) * Real.log 5)) := by
  have h := hasSum_centralBinom_two_mul_mul_fib_div_sixtyFour_pow_mul_oddHarmonic_of_odd
    (t := 1) (by decide)
  have hfib2 : Int.fib ((1 : ℤ) + 1) = 1 := rfl
  have hfm : Int.fib (2 * (1 : ℤ) - 1) = 1 := rfl
  have hluc2 : Int.lucas ((1 : ℤ) + 1) = 3 := Int.lucas_two
  have hsub : √(√5) * Real.sqrt (√5 - 2) = Real.sqrt (5 - 2 * √5) := by
    rw [← Real.sqrt_mul (by positivity), show √5 * (√5 - 2) = √5 ^ 2 - 2 * √5 by ring, sqrt5_sq]
  have hadd : √(√5) * Real.sqrt (√5 + 2) = Real.sqrt (5 + 2 * √5) := by
    rw [← Real.sqrt_mul (by positivity), show √5 * (√5 + 2) = √5 ^ 2 + 2 * √5 by ring, sqrt5_sq]
  rw [hfib2, hfm, hluc2] at h
  simp only [show (1 : ℤ) ≤ 1 by omega, ↓reduceIte, Int.cast_one, Int.cast_ofNat, mul_one,
    one_mul] at h
  have hrhs :
      √2 / 20 * ((10 - √(√5) * Real.sqrt (√5 - 2)) * Real.log φ +
          (√5 * 3 + √(√5) * Real.sqrt (√5 + 2)) * Real.log 2 -
          √(√5) / 2 * Real.sqrt (√5 + 2) * Real.log 5) =
        √2 / 20 * ((10 - Real.sqrt (5 - 2 * √5)) * Real.log φ +
          (3 * √5 + Real.sqrt (5 + 2 * √5)) * Real.log 2 -
          1 / 2 * Real.sqrt (5 + 2 * √5) * Real.log 5) := by
    rw [← hsub, ← hadd]; ring
  rwa [hrhs] at h

/-- **Theorem 25 (`t = 1` Lucas case, `L853–857`)**:
$\sum_{n=1}^\infty \binom{4n}{2n} \frac{L_{2n+1}}{64^n} O_{2n} =
\frac{\sqrt{10}}{20}\big((6\sqrt{5} - \sqrt{5+2\sqrt{5}})\ln\varphi +
(5 + \sqrt{5-2\sqrt{5}})\ln 2 - \frac{1}{2}\sqrt{5-2\sqrt{5}}\ln 5\big)$. -/
theorem
    hasSum_centralBinom_two_mul_mul_lucas_two_mul_add_one_div_sixtyFour_pow_mul_oddHarmonic :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom (2 * (n + 1)) : ℝ) *
        (Int.lucas (2 * ((n : ℤ) + 1) + 1) : ℝ) / 64 ^ (n + 1) *
          Harmonic.oddHarmonic (2 * (n + 1)) 1)
      (√10 / 20 *
        ((6 * √5 - Real.sqrt (5 + 2 * √5)) * Real.log φ +
          (5 + Real.sqrt (5 - 2 * √5)) * Real.log 2 -
          1 / 2 * Real.sqrt (5 - 2 * √5) * Real.log 5)) := by
  have h := hasSum_centralBinom_two_mul_mul_lucas_div_sixtyFour_pow_mul_oddHarmonic_of_odd
    (t := 1) (by decide)
  have hfib2 : Int.fib ((1 : ℤ) + 1) = 1 := rfl
  have hfm : Int.fib (2 * (1 : ℤ) - 1) = 1 := rfl
  have hluc2 : Int.lucas ((1 : ℤ) + 1) = 3 := Int.lucas_two
  have hsub : √(√5) * Real.sqrt (√5 - 2) = Real.sqrt (5 - 2 * √5) := by
    rw [← Real.sqrt_mul (by positivity), show √5 * (√5 - 2) = √5 ^ 2 - 2 * √5 by ring, sqrt5_sq]
  have hadd : √(√5) * Real.sqrt (√5 + 2) = Real.sqrt (5 + 2 * √5) := by
    rw [← Real.sqrt_mul (by positivity), show √5 * (√5 + 2) = √5 ^ 2 + 2 * √5 by ring, sqrt5_sq]
  have h10 : √10 = √2 * √5 := by rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.sqrt_mul (by norm_num)]
  have hinv : ∀ y : ℝ, 1 / √(√5) * y = √(√5) * y / √5 := fun y ↦ by
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
    calc y * √5 = y * (√(√5) * √(√5)) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = √(√5) * y * √(√5) := by ring
  rw [hfib2, hfm, hluc2] at h
  simp only [show (1 : ℤ) ≤ 1 by omega, ↓reduceIte, Int.cast_one, Int.cast_ofNat, mul_one,
    one_mul] at h
  have hrhs :
      √2 / 4 * ((2 * 3 - 1 / √(√5) * Real.sqrt (√5 + 2)) * Real.log φ +
          (√5 + 1 / √(√5) * Real.sqrt (√5 - 2)) * Real.log 2 -
          1 / (2 * √(√5)) * Real.sqrt (√5 - 2) * Real.log 5) =
        √10 / 20 * ((6 * √5 - Real.sqrt (5 + 2 * √5)) * Real.log φ +
          (5 + Real.sqrt (5 - 2 * √5)) * Real.log 2 -
          1 / 2 * Real.sqrt (5 - 2 * √5) * Real.log 5) := by
    rw [show 1 / (2 * √(√5)) * Real.sqrt (√5 - 2) = 1 / 2 * (1 / √(√5) * Real.sqrt (√5 - 2)) by
        ring,
      hinv, hinv, hadd, hsub, h10]
    have hrt5 : (√5 : ℝ) ≠ 0 := by positivity
    field_simp [hrt5]; rw [sqrt5_sq]; ring
  rwa [hrhs] at h

end Papers.arxiv_2401_02470
