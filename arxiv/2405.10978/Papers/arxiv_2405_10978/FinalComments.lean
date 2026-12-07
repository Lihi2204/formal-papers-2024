module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
   "Some notes on an identity of Frisch", arXiv:2405.10978v3, https://arxiv.org/abs/2405.10978v3.
   Original paper copyright (c) 2024 Kunle Adegoke and Robert Frontczak, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_10978.Frisch

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Papers.arxiv_2405_10978.HarmonicIdentities

/-!
# Final Comments, Product Identities, and Peterson's Generalization (`arXiv:2405.10978v3`)

This module formalizes Section 4 (Final comments) of Kunle Adegoke and Robert Frontczak,
"Some notes on an identity of Frisch" (`main.tex`, lines 613–646).

Using the `c = 1` reciprocal linear binomial sum `sum_neg_one_pow_choose_div_add` (which
evaluates to `(b * Complex.gammaChoose (n + b) b)⁻¹`), its product expansion yields the
Peterson–Nakata product identity and its squared variant recovers Peterson's quadratic
product–harmonic formula. Differentiating the `c = 1` identity `m - 1` times with respect to `b`
(matching the displayed `(m - 1)`-st derivative in line 643, corresponding to the prose in
line 641) on the regular open domain `{w : ℂ | (∀ j : ℕ, w + 1 ≠ -(j : ℂ)) ∧ w ≠ 0}` establishes
the general `m`-th power derivative expression for Peterson's binomial sum.

## Main declarations

- **Product and linear identities**: `inv_gammaChoose_add_nat_eq_prod`,
  `sum_neg_one_pow_choose_mul_div_add_eq_prod`.
- **Peterson's squared identity**: `sum_neg_one_pow_choose_mul_div_add_sq_eq_prod`.
- **Iterated derivatives and Peterson's general `m`-th power identity**:
  `iteratedDeriv_one_div_add_nat`, `sum_neg_one_pow_choose_div_add_pow`,
  `sum_neg_one_pow_choose_mul_div_add_pow`.

## Source correspondence

- `main.tex`, Section 4 (Final comments, lines 613–646; all
  declarations in `namespace Papers.arxiv_2405_10978`):
  - Restated product identity (lines 619–622):
    `inv_gammaChoose_add_nat_eq_prod`, `sum_neg_one_pow_choose_mul_div_add_eq_prod`.
  - Peterson's squared identity (lines 624–627):
    `sum_neg_one_pow_choose_mul_div_add_sq_eq_prod`.
  - Peterson's general `m`-th power derivative identity (`\label{Peterson}`, lines 628–645):
    `iteratedDeriv_one_div_add_nat`, `sum_neg_one_pow_choose_div_add_pow`,
    `sum_neg_one_pow_choose_mul_div_add_pow`.
  - Equation `\eqref{binomial_frac_id}` (lines 637–640) is formalized as
    `sum_neg_one_pow_choose_div_add` in `Papers/arxiv_2405_10978/HarmonicIdentities.lean`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2405_10978

open Complex

/-! ### Private pole-avoidance and algebraic helpers -/

private lemma add_natCast_add_one_ne_neg_nat {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ))
    (k : ℕ) : ∀ m : ℕ, x + k + 1 ≠ -(m : ℂ) := by
  intro m hm
  apply hx (m + k)
  push_cast
  linear_combination hm

private lemma natCast_add_add_one_ne_neg_nat {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ))
    (k : ℕ) : ∀ m : ℕ, (k : ℂ) + x + 1 ≠ -(m : ℂ) := by
  intro m hm
  rw [add_comm (k : ℂ) x] at hm
  exact add_natCast_add_one_ne_neg_nat hx k m hm

private lemma add_natCast_ne_neg_nat {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ))
    (hx0 : x ≠ 0) (k : ℕ) : ∀ m : ℕ, x + k ≠ -(m : ℂ) := by
  intro m hm
  rcases k with _ | k
  · rw [Nat.cast_zero, add_zero] at hm
    rcases m with _ | m
    · exact hx0 (by simpa using hm)
    · exact hx m (by push_cast at hm ⊢; linear_combination hm)
  · exact hx (m + k) (by push_cast at hm ⊢; linear_combination hm)

private lemma isOpen_forall_add_one_ne_neg_nat_and_ne_zero :
    IsOpen {w : ℂ | (∀ j : ℕ, w + 1 ≠ -(j : ℂ)) ∧ w ≠ 0} := by
  have heq : {w : ℂ | ∀ j : ℕ, w + 1 ≠ -(j : ℂ)} =
      (fun w : ℂ ↦ w + 1) ⁻¹' {z : ℂ | ∀ j : ℕ, z + j ≠ 0} := by
    ext w
    simp [add_eq_zero_iff_eq_neg]
  change IsOpen ({w : ℂ | ∀ j : ℕ, w + 1 ≠ -(j : ℂ)} ∩ {w : ℂ | w ≠ 0})
  rw [heq]
  exact (isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)).inter
    isOpen_ne

private lemma natCast_add_one_mul_gammaChoose_nat_add_succ (n : ℕ) {b : ℂ} (hb0 : b ≠ 0) :
    ((n : ℂ) + 1) * gammaChoose ((n : ℂ) + b) ((n : ℂ) + 1) =
      b * gammaChoose ((n : ℂ) + b) b := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnb : (n : ℂ) + b - (n : ℂ) ≠ 0 := by
    rw [add_sub_cancel_left]
    exact hb0
  rw [gammaChoose_add_one_right hn1 hnb, add_sub_cancel_left, gammaChoose_add_right_comm]
  field_simp [hn1]

private lemma harmonicNumber_nat_add_sub_sub_one (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hb0 : b ≠ 0) :
    harmonicNumber ((n : ℂ) + b) - harmonicNumber (b - 1) =
      1 / b + ∑ k ∈ Finset.Icc 1 n, 1 / (b + k) := by
  induction n with
  | zero =>
    have hb_all : ∀ m : ℕ, b ≠ -(m : ℂ) := by
      simpa only [Nat.cast_zero, add_zero] using add_natCast_ne_neg_nat hb hb0 0
    rw [Nat.cast_zero, zero_add, harmonicNumber_sub_one hb_all]
    simp
  | succ n ih =>
    have hnb : ∀ m : ℕ, ((n : ℂ) + b) + 1 ≠ -(m : ℂ) := natCast_add_add_one_ne_neg_nat hb n
    rw [Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 + b = ((n : ℂ) + b) + 1 by ring,
      harmonicNumber_add_one hnb, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    push_cast
    rw [show (n : ℂ) + b + 1 = b + ((n : ℂ) + 1) by ring]
    linear_combination ih

/-! ### Product identity and linear reciprocal sum -/

/-- Product representation of the reciprocal generalized binomial coefficient
`(gammaChoose (n + b) b)⁻¹`: for every `n : ℕ` and `b ∈ ℂ \ ℤ⁻`,
`(gammaChoose (n + b) b)⁻¹ = ∏ k ∈ Finset.Icc 1 n, k / (b + k)`. -/
theorem inv_gammaChoose_add_nat_eq_prod (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    (gammaChoose ((n : ℂ) + b) b)⁻¹ = ∏ k ∈ Finset.Icc 1 n, (k : ℂ) / (b + k) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, gammaChoose_self (Gamma_ne_zero hb)]
    simp
  | succ n ih =>
    have hnb1 : (n : ℂ) + b + 1 ≠ 0 := by
      simpa only [Nat.cast_zero, neg_zero] using natCast_add_add_one_ne_neg_nat hb n 0
    have hn1 : (n : ℂ) + b - b + 1 ≠ 0 := by
      rw [add_sub_cancel_right]
      exact_mod_cast Nat.succ_ne_zero n
    rw [Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 + b = ((n : ℂ) + b) + 1 by ring,
      gammaChoose_add_one_left hnb1 hn1, add_sub_cancel_right, mul_inv, inv_div, ih,
      Finset.prod_Icc_succ_top (Nat.succ_pos n)]
    push_cast
    rw [show b + ((n : ℂ) + 1) = (n : ℂ) + b + 1 by ring, mul_comm]

/-- **Peterson–Nakata product identity**: for every `n : ℕ` and `b ∈ ℂ \ ℤ⁻` with `b ≠ 0`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^k * (b / (k + b)) =
∏ k ∈ Finset.Icc 1 n, k / (b + k)`. -/
theorem sum_neg_one_pow_choose_mul_div_add_eq_prod (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hb0 : b ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (b / ((k : ℂ) + b)) =
      ∏ k ∈ Finset.Icc 1 n, (k : ℂ) / (b + k) := by
  have h := congrArg (b * ·) (sum_neg_one_pow_choose_div_add n hb hb0)
  have hlhs : b * ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * (-1 : ℂ) ^ k * (1 / ((k : ℂ) + b)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (b / ((k : ℂ) + b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hrhs : b * (1 / (b * gammaChoose ((n : ℂ) + b) b)) =
      ∏ k ∈ Finset.Icc 1 n, (k : ℂ) / (b + k) := by
    rw [one_div, mul_inv, mul_inv_cancel_left₀ hb0, inv_gammaChoose_add_nat_eq_prod n hb]
  rw [hlhs, hrhs] at h
  exact h

/-! ### Peterson's squared identity -/

/-- **Peterson's squared binomial identity**: for every `n : ℕ` and `b ∈ ℂ \ ℤ⁻` with `b ≠ 0`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^k * (b / (b + k))^2 =
(∏ k ∈ Finset.Icc 1 n, k / (b + k)) * (1 + ∑ k ∈ Finset.Icc 1 n, b / (b + k))`. -/
theorem sum_neg_one_pow_choose_mul_div_add_sq_eq_prod (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hb0 : b ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (b / (b + k)) ^ 2 =
      (∏ k ∈ Finset.Icc 1 n, (k : ℂ) / (b + k)) * (1 + ∑ k ∈ Finset.Icc 1 n, b / (b + k)) := by
  have hsq := congrArg (b ^ 2 * ·) (sum_neg_one_pow_choose_div_add_sq n hb hb0)
  have hlhs : b ^ 2 * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * ((n.choose k : ℂ) / (b + k) ^ 2) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (b / (b + k)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow]
    ring
  have hgc_ne : gammaChoose ((n : ℂ) + b) b ≠ 0 := by
    refine gammaChoose_ne_zero (natCast_add_add_one_ne_neg_nat hb n) hb ?_
    rw [add_sub_cancel_right]
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [add_re, natCast_re, one_re, neg_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hden : ((n : ℂ) + 1) * gammaChoose ((n : ℂ) + b) ((n : ℂ) + 1) =
      b * gammaChoose ((n : ℂ) + b) b :=
    natCast_add_one_mul_gammaChoose_nat_add_succ n hb0
  have hrhs : b ^ 2 * ((1 / ((n : ℂ) + 1)) *
      ((harmonicNumber (n + b) - harmonicNumber (b - 1)) / gammaChoose (n + b) (n + 1))) =
      (∏ k ∈ Finset.Icc 1 n, (k : ℂ) / (b + k)) * (1 + ∑ k ∈ Finset.Icc 1 n, b / (b + k)) := by
    calc
      b ^ 2 * ((1 / ((n : ℂ) + 1)) *
          ((harmonicNumber (n + b) - harmonicNumber (b - 1)) / gammaChoose (n + b) (n + 1)))
          = b ^ 2 * ((harmonicNumber ((n : ℂ) + b) - harmonicNumber (b - 1)) /
              (((n : ℂ) + 1) * gammaChoose ((n : ℂ) + b) ((n : ℂ) + 1))) := by
            rw [one_div_mul_eq_div, div_div, mul_comm (gammaChoose ((n : ℂ) + b) ((n : ℂ) + 1))]
      _ = b ^ 2 * ((1 / b + ∑ k ∈ Finset.Icc 1 n, 1 / (b + k)) /
            (b * gammaChoose ((n : ℂ) + b) b)) := by
          rw [hden, harmonicNumber_nat_add_sub_sub_one n hb hb0]
      _ = (gammaChoose ((n : ℂ) + b) b)⁻¹ *
            (b * (1 / b + ∑ k ∈ Finset.Icc 1 n, 1 / (b + k))) := by
          field_simp [hb0, hgc_ne]
      _ = (∏ k ∈ Finset.Icc 1 n, (k : ℂ) / (b + k)) *
            (1 + ∑ k ∈ Finset.Icc 1 n, b / (b + k)) := by
          rw [inv_gammaChoose_add_nat_eq_prod n hb, mul_add, mul_one_div_cancel hb0,
            Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_one_div]
  rw [hlhs, hrhs] at hsq
  exact hsq

/-! ### Iterated derivatives and Peterson's general power identity -/

/-- Exact `r`-th complex derivative of `w ↦ 1 / (w + k)` at `b` whenever `b + k ≠ 0`:
`iteratedDeriv r (fun w ↦ 1 / (w + k)) b = (-1)^r * r! / (b + k)^(r + 1)`. -/
theorem iteratedDeriv_one_div_add_nat (r k : ℕ) {b : ℂ} (hbk : b + k ≠ 0) :
    iteratedDeriv r (fun w : ℂ ↦ 1 / (w + k)) b =
      (-1 : ℂ) ^ r * (r.factorial : ℂ) / (b + k) ^ (r + 1) := by
  induction r generalizing b with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | w + (k : ℂ) ≠ 0} :=
      isOpen_ne.preimage (continuous_id.add continuous_const)
    have hev : iteratedDeriv r (fun w : ℂ ↦ 1 / (w + k)) =ᶠ[𝓝 b]
        fun w : ℂ ↦ (-1 : ℂ) ^ r * (r.factorial : ℂ) / (w + k) ^ (r + 1) := by
      filter_upwards [hopen.mem_nhds hbk] with w hw
      exact ih hw
    have hpow : HasDerivAt (fun w : ℂ ↦ (w + k) ^ (r + 1))
        (((r + 1 : ℕ) : ℂ) * (b + k) ^ r) b := by
      simpa [Pi.pow_def] using ((hasDerivAt_id' b).add_const (k : ℂ)).pow (r + 1)
    have hinv := (hpow.inv (pow_ne_zero (r + 1) hbk)).const_mul
      ((-1 : ℂ) ^ r * (r.factorial : ℂ))
    have hd : HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ r * (r.factorial : ℂ) / (w + k) ^ (r + 1))
        ((-1 : ℂ) ^ (r + 1) * ((r + 1).factorial : ℂ) / (b + k) ^ (r + 2)) b := by
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
      · simp [div_eq_mul_inv]
      · rw [Nat.factorial_succ]
        push_cast
        rw [show ((b + (k : ℂ)) ^ (r + 1)) ^ 2 = (b + k) ^ r * (b + k) ^ (r + 2) by ring]
        have hbr : (b + (k : ℂ)) ^ r ≠ 0 := pow_ne_zero r hbk
        have hb2 : (b + (k : ℂ)) ^ (r + 2) ≠ 0 := pow_ne_zero (r + 2) hbk
        field_simp [hbr, hb2]
        rw [pow_succ']
        ring
    exact (hd.congr_of_eventuallyEq hev).deriv

/-- **Peterson's general power identity in unnormalized form**: for `n : ℕ`, `1 ≤ m`, and
`b ∈ ℂ \ ℤ⁻` with `b ≠ 0`,
`∑ k ∈ Finset.range (n + 1), n.choose k * ((-1)^k / (b + k)^m) =
((-1)^(m - 1) / (m - 1)!) * iteratedDeriv (m - 1) (fun w ↦ 1 / (w * gammaChoose (n + w) w)) b`. -/
theorem sum_neg_one_pow_choose_div_add_pow (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {b : ℂ}
    (hb : ∀ j : ℕ, b + 1 ≠ -(j : ℂ)) (hb0 : b ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (b + k) ^ m) =
      ((-1 : ℂ) ^ (m - 1) / ((m - 1).factorial : ℂ)) *
        iteratedDeriv (m - 1) (fun w : ℂ ↦ 1 / (w * gammaChoose ((n : ℂ) + w) w)) b := by
  have hev : (fun w : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (w + k))) =ᶠ[𝓝 b]
      fun w : ℂ ↦ 1 / (w * gammaChoose ((n : ℂ) + w) w) := by
    filter_upwards [isOpen_forall_add_one_ne_neg_nat_and_ne_zero.mem_nhds ⟨hb, hb0⟩] with w hw
    rw [← sum_neg_one_pow_choose_div_add n hw.1 hw.2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm w (k : ℂ)]
    ring
  have hderiv_eq := hev.iteratedDeriv_eq (m - 1)
  have hcont : ∀ k ∈ Finset.range (n + 1),
      ContDiffAt ℂ (m - 1) (fun w : ℂ ↦ (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (w + k))) b := by
    intro k _
    have hbk : b + k ≠ 0 := by
      simpa only [Nat.cast_zero, neg_zero] using add_natCast_ne_neg_nat hb hb0 k 0
    exact contDiffAt_const.mul (contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) hbk)
  rw [iteratedDeriv_fun_sum hcont] at hderiv_eq
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      iteratedDeriv (m - 1) (fun w : ℂ ↦ (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (w + k))) b) =
      ((-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (b + k) ^ m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbk : b + k ≠ 0 := by
      simpa only [Nat.cast_zero, neg_zero] using add_natCast_ne_neg_nat hb hb0 k 0
    have hcongr : (fun w : ℂ ↦ (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (w + k))) =
        fun w : ℂ ↦ ((n.choose k : ℂ) * (-1 : ℂ) ^ k) * (1 / (w + k)) := by
      ext w
      ring
    rw [hcongr, iteratedDeriv_const_mul_field, iteratedDeriv_one_div_add_nat (m - 1) k hbk,
      Nat.sub_add_cancel hm]
    ring
  rw [hlhs] at hderiv_eq
  have hsign : (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hfac : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (b + k) ^ m)
        = ((-1 : ℂ) ^ (m - 1) / ((m - 1).factorial : ℂ)) *
            (((-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ)) *
              ∑ k ∈ Finset.range (n + 1),
                (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (b + k) ^ m)) := by
          rw [← mul_assoc, div_mul_eq_mul_div, ← mul_assoc ((-1 : ℂ) ^ (m - 1)), hsign, one_mul,
            div_self hfac, one_mul]
    _ = ((-1 : ℂ) ^ (m - 1) / ((m - 1).factorial : ℂ)) *
          iteratedDeriv (m - 1) (fun w : ℂ ↦ 1 / (w * gammaChoose ((n : ℂ) + w) w)) b := by
          rw [hderiv_eq]

/-- **Peterson's general power identity**: for `n : ℕ`, `1 ≤ m`, and `b ∈ ℂ \ ℤ⁻` with `b ≠ 0`,
`∑ k ∈ Finset.range (n + 1), n.choose k * (-1)^k * (b / (b + k))^m =
b^m * (((-1)^(m - 1) / (m - 1)!) *
iteratedDeriv (m - 1) (fun w ↦ 1 / (w * gammaChoose (n + w) w)) b)`. -/
theorem sum_neg_one_pow_choose_mul_div_add_pow (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {b : ℂ}
    (hb : ∀ j : ℕ, b + 1 ≠ -(j : ℂ)) (hb0 : b ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (b / (b + k)) ^ m =
      b ^ m * (((-1 : ℂ) ^ (m - 1) / ((m - 1).factorial : ℂ)) *
        iteratedDeriv (m - 1) (fun w : ℂ ↦ 1 / (w * gammaChoose ((n : ℂ) + w) w)) b) := by
  calc
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (b / (b + k)) ^ m
        = b ^ m * ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (b + k) ^ m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [div_pow]
          ring
    _ = b ^ m * (((-1 : ℂ) ^ (m - 1) / ((m - 1).factorial : ℂ)) *
          iteratedDeriv (m - 1) (fun w : ℂ ↦ 1 / (w * gammaChoose ((n : ℂ) + w) w)) b) := by
          rw [sum_neg_one_pow_choose_div_add_pow n hm hb hb0]

end Papers.arxiv_2405_10978
