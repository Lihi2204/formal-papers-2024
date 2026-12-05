module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
   "Some notes on an identity of Frisch", arXiv:2405.10978v1, https://arxiv.org/abs/2405.10978v1.
   Original paper copyright (c) 2024 Kunle Adegoke and Robert Frontczak, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_10978.Frisch
public import Papers.arxiv_2405_10978.HarmonicIdentities

import PaperLib.Combinatorics.Enumerative.BinomialTransform

/-!
# Cubic-Denominator and Second-Order Harmonic Identities (`arXiv:2405.10978v1`)

This module formalizes the cubic-denominator alternating binomial sums, second-order harmonic
identities for `Complex.harmonicNumberTwo`, quadratic harmonic-number binomial transforms, and
classical origin-limit evaluations derived from Frisch's identity
(`main.tex`, Section 2, lines 305–410).

Using complex differentiation with respect to `b` (`Complex.hasDerivAt_harmonicNumber` and
`Complex.hasDerivAt_inv_gammaChoose_left`), positive-index bounded binomial inversion
(`Combinatorics.sum_Icc_neg_one_pow_choose_eq_of_zero` and
`Combinatorics.sum_neg_one_pow_choose_eq_of_eq_on_pos`), and the punctured origin limit `b → 0`
(`Complex.tendsto_harmonicNumber_div_self`), we prove Bai's cubic harmonic identity, second-order
harmonic transforms, quadratic harmonic product identities, and the classical `H_k / k` and
`1 / k^2` binomial sums.

## Main declarations

- **Cubic-denominator sums**: `sum_neg_one_pow_choose_div_add_cube`,
  `sum_neg_one_pow_choose_div_add_one_cube`, `sum_neg_one_pow_choose_div_add_one_cube_rat`.
- **Second-order harmonic-number identities**:
  `sum_neg_one_pow_sub_one_choose_mul_harmonicNumberTwo`,
  `sum_Icc_neg_one_pow_sub_one_choose_mul_harmonicNumber_sub_div`,
  `sum_Icc_neg_one_pow_sub_one_choose_mul_harmonicNumber_div`.
- **Quadratic harmonic products and specializations**:
  `sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic_mul`,
  `sum_neg_one_pow_choose_mul_harmonic_sq`, `sum_neg_one_pow_choose_mul_harmonic_sq_rat`,
  `sum_neg_one_pow_sub_one_choose_div_central_mul_harmonic`,
  `sum_neg_one_pow_sub_one_choose_div_central_mul_harmonic_rat`.
- **Classical second-order harmonic identities and origin limit**:
  `tendsto_frisch_deriv_b_nat_inv_rhs_zero`, `tendsto_frisch_deriv_b_nat_inv_zero`,
  `tendsto_Icc_frisch_deriv_b_nat_inv_zero`,
  `sum_Icc_neg_one_pow_sub_one_choose_mul_harmonic_div`,
  `sum_Icc_neg_one_pow_sub_one_choose_mul_harmonic_div_rat`,
  `sum_Icc_neg_one_pow_sub_one_choose_div_sq`, `sum_Icc_neg_one_pow_sub_one_choose_div_sq_rat`.

## Source correspondence

- `main.tex` (all declarations in
  `namespace Papers.arxiv_2405_10978`):
  - Section 2, Theorem (`\label{eq.ufus43q}`, lines 305–346):
    `sum_neg_one_pow_choose_div_add_cube`, `sum_neg_one_pow_choose_div_add_one_cube`,
    `sum_neg_one_pow_choose_div_add_one_cube_rat`.
  - Section 2, Theorem (`\label{eq.soe68bj}`,
    lines 348–359): `sum_neg_one_pow_sub_one_choose_mul_harmonicNumberTwo`,
    `sum_Icc_neg_one_pow_sub_one_choose_mul_harmonicNumber_sub_div`,
    `sum_Icc_neg_one_pow_sub_one_choose_mul_harmonicNumber_div`.
  - Section 2, Theorem and specializations (`\label{eq.iauweap}`,
    lines 361–389): `sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic_mul`,
    `sum_neg_one_pow_choose_mul_harmonic_sq`, `sum_neg_one_pow_choose_mul_harmonic_sq_rat`,
    `sum_neg_one_pow_sub_one_choose_div_central_mul_harmonic`,
    `sum_neg_one_pow_sub_one_choose_div_central_mul_harmonic_rat`.
  - Section 2, Corollary (`\label{eq.vsafq0i}`, line 404) & Remark (line 409, lines 391–410):
    `tendsto_frisch_deriv_b_nat_inv_rhs_zero`, `tendsto_frisch_deriv_b_nat_inv_zero`,
    `tendsto_Icc_frisch_deriv_b_nat_inv_zero`,
    `sum_Icc_neg_one_pow_sub_one_choose_mul_harmonic_div`,
    `sum_Icc_neg_one_pow_sub_one_choose_mul_harmonic_div_rat`,
    `sum_Icc_neg_one_pow_sub_one_choose_div_sq`, `sum_Icc_neg_one_pow_sub_one_choose_div_sq_rat`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2405_10978

open Complex PaperLib

/-! ### Private pole-avoidance, regularity, and inversion helpers -/

private lemma add_natCast_add_one_ne_neg_nat {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ))
    (k : ℕ) : ∀ m : ℕ, x + k + 1 ≠ -(m : ℂ) := fun m hm ↦ by
  apply hx (m + k); push_cast; linear_combination hm

private lemma natCast_add_add_one_ne_neg_nat {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ))
    (k : ℕ) : ∀ m : ℕ, (k : ℂ) + x + 1 ≠ -(m : ℂ) := fun m hm ↦ by
  rw [add_comm (k : ℂ) x] at hm; exact add_natCast_add_one_ne_neg_nat hx k m hm

private lemma add_natCast_ne_neg_nat {x : ℂ} (hx : ∀ m : ℕ, x + 1 ≠ -(m : ℂ))
    (hx0 : x ≠ 0) (k : ℕ) : ∀ m : ℕ, x + k ≠ -(m : ℂ) := fun m hm ↦ by
  rcases k with _ | k
  · rw [Nat.cast_zero, add_zero] at hm
    rcases m with _ | m
    · exact hx0 (by simpa using hm)
    · exact hx m (by push_cast at hm ⊢; linear_combination hm)
  · exact hx (m + k) (by push_cast at hm ⊢; linear_combination hm)

private lemma natCast_add_one_ne_neg_nat (n : ℕ) : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp only [add_re, natCast_re, one_re, neg_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

private lemma zero_add_one_ne_neg_nat : ∀ m : ℕ, (0 : ℂ) + 1 ≠ -(m : ℂ) := by
  simpa using natCast_add_one_ne_neg_nat 0

private lemma one_add_ne_neg_nat : ∀ m : ℕ, (1 : ℂ) + 1 ≠ -(m : ℂ) := by
  simpa using natCast_add_one_ne_neg_nat 1

private lemma natCast_add_ne_zero_of_pos {b : ℂ} (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ))
    {n : ℕ} (hn : 1 ≤ n) : (n : ℂ) + b ≠ 0 := fun h ↦ by
  apply hb (n - 1)
  have hn1 : (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hn).symm
  linear_combination h - hn1

private lemma neg_one_zpow_sub_one (k : ℕ) : (-1 : ℂ) ^ ((k : ℤ) - 1) = (-1 : ℂ) ^ (k + 1) := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one, pow_succ]; ring

private lemma sum_neg_one_pow_choose_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) = 0 := by
  have h := Combinatorics.altBinomialTransform_const (1 : ℂ) n
  rw [Combinatorics.altBinomialTransform_ring_apply, ite_eq_right (Nat.ne_of_gt hn)] at h
  simpa only [mul_one] using h

private lemma isOpen_forall_add_one_ne_neg_nat :
    IsOpen {w : ℂ | ∀ m : ℕ, w + 1 ≠ -(m : ℂ)} := by
  rw [show {w : ℂ | ∀ m : ℕ, w + 1 ≠ -(m : ℂ)} =
      (fun w : ℂ ↦ w + 1) ⁻¹' {z : ℂ | ∀ k : ℕ, z + k ≠ 0} from by
    ext w; simp [add_eq_zero_iff_eq_neg]]
  exact isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)

private lemma isOpen_forall_add_one_and_ne_zero :
    IsOpen {w : ℂ | (∀ m : ℕ, w + 1 ≠ -(m : ℂ)) ∧ w ≠ 0} :=
  isOpen_forall_add_one_ne_neg_nat.inter isOpen_compl_singleton

private lemma hasDerivAt_inv_add_sq {a b : ℂ} (hab : a + b ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ ((a + w) ^ 2)⁻¹) (-(2 * (a + b)) / ((a + b) ^ 2) ^ 2) b :=
  (by simpa [Pi.pow_def] using ((hasDerivAt_id' b).const_add a).pow 2 :
    HasDerivAt (fun w : ℂ ↦ (a + w) ^ 2) (2 * (a + b)) b).inv (pow_ne_zero 2 hab)

private lemma sum_Icc_neg_one_pow_succ_choose_eq_sub (φ g : ℕ → ℂ) (n : ℕ)
    (hpos : ∀ k ≤ n, 1 ≤ k →
      ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (j + 1) * (k.choose j : ℂ) * φ j = g k) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * g k = φ n - φ 0 := by
  let f : ℕ → ℂ := fun j ↦ -(φ j - φ 0)
  have hf0 : f 0 = 0 := by simp [f]
  have hinv := Combinatorics.sum_Icc_neg_one_pow_choose_eq_of_zero (R := ℂ) (f := f) (g := g)
    hf0 (n := n) fun k hk hk1 ↦ by
      rw [← Combinatorics.sum_range_neg_one_pow_choose_eq_sum_Icc hf0]
      have hsplit : (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * f j) =
          (∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (j + 1) * (k.choose j : ℂ) * φ j) +
            φ 0 * ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [f, pow_succ]; ring
      rw [hsplit, hpos k hk hk1, sum_neg_one_pow_choose_zero hk1, mul_zero, add_zero]
  have hneg : (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * g k) =
      -∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (n.choose k : ℂ) * g k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
  rw [hneg, hinv]; simp [f]

/-! ### Cubic-denominator alternating binomial sums -/

/-- Cubic-denominator alternating binomial sum obtained by differentiating
`sum_neg_one_pow_choose_div_add_sq` with respect to `b`: for every `n : ℕ` and
`b ∈ ℂ \ ℤ⁻` with `b ≠ 0`,
`∑ k ∈ Finset.range (n + 1), n.choose k * ((-1)^k / (k + b)^3) =
(1 / (2 * n + 2)) * (gammaChoose (n + b) (n + 1))⁻¹ *
((harmonicNumber (n + b) - harmonicNumber (b - 1))^2 -
harmonicNumberTwo (b - 1) + harmonicNumberTwo (n + b))`. -/
theorem sum_neg_one_pow_choose_div_add_cube (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) (hb0 : b ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / ((k : ℂ) + b) ^ 3) =
      (1 / (2 * (n : ℂ) + 2)) * (gammaChoose (n + b) (n + 1))⁻¹ *
        ((harmonicNumber (n + b) - harmonicNumber (b - 1)) ^ 2 -
          harmonicNumberTwo (b - 1) + harmonicNumberTwo (n + b)) := by
  have hb_all : ∀ m : ℕ, b ≠ -(m : ℂ) := by
    simpa only [Nat.cast_zero, add_zero] using add_natCast_ne_neg_nat hb hb0 0
  have hb1 : ∀ m : ℕ, (b - 1) + 1 ≠ -(m : ℂ) := by
    simpa only [sub_add_cancel] using hb_all
  have hnb : ∀ m : ℕ, ((n : ℂ) + b) + 1 ≠ -(m : ℂ) := natCast_add_add_one_ne_neg_nat hb n
  have hev :
      (fun w ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * ((n.choose k : ℂ) / (w + k) ^ 2)) =ᶠ[𝓝 b]
        fun w ↦ (1 / ((n : ℂ) + 1)) *
          ((gammaChoose ((n : ℂ) + w) ((n : ℂ) + 1))⁻¹ *
            (harmonicNumber ((n : ℂ) + w) - harmonicNumber (w - 1))) := by
    filter_upwards [isOpen_forall_add_one_and_ne_zero.mem_nhds ⟨hb, hb0⟩] with w hw
    rw [sum_neg_one_pow_choose_div_add_sq n hw.1 hw.2]
    ring
  have hbk (k : ℕ) : b + (k : ℂ) ≠ 0 := by
    simpa only [Nat.cast_zero, neg_zero] using add_natCast_ne_neg_nat hb hb0 k 0
  have hd_lhs : HasDerivAt
      (fun w ↦ ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * ((n.choose k : ℂ) / (w + k) ^ 2))
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * (-(2 * (k + b)) / ((k + b) ^ 2) ^ 2)) b := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hkb : (k : ℂ) + b ≠ 0 := by rw [add_comm]; exact hbk k
    have hinv := (hasDerivAt_inv_add_sq hkb).const_mul ((-1 : ℂ) ^ k * (n.choose k : ℂ))
    refine (hinv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · simp only [div_eq_mul_inv, add_comm w (k : ℂ), mul_assoc]
    · ring
  have hd_gc : HasDerivAt (fun w ↦ (gammaChoose ((n : ℂ) + w) ((n : ℂ) + 1))⁻¹)
      ((gammaChoose ((n : ℂ) + b) ((n : ℂ) + 1))⁻¹ *
        (digamma (b + 1 - 1) - digamma (b + n + 1))) b :=
    hasDerivAt_inv_gammaChoose_nat_add_left n hb one_add_ne_neg_nat hb1
  have hd_h1 : HasDerivAt (fun w ↦ harmonicNumber ((n : ℂ) + w))
      (polygamma 1 ((n : ℂ) + b + 1)) b := by
    simpa [Function.comp_def, mul_one] using
      (hasDerivAt_harmonicNumber hnb).comp b ((hasDerivAt_id' b).const_add (n : ℂ))
  have hd_h2 : HasDerivAt (fun w ↦ harmonicNumber (w - 1))
      (polygamma 1 (b - 1 + 1)) b := by
    simpa [Function.comp_def, mul_one] using
      (hasDerivAt_harmonicNumber hb1).comp b ((hasDerivAt_id' b).sub_const (1 : ℂ))
  have hd_diff : HasDerivAt (fun w ↦ harmonicNumber ((n : ℂ) + w) - harmonicNumber (w - 1))
      (polygamma 1 ((n : ℂ) + b + 1) - polygamma 1 (b - 1 + 1)) b :=
    (hd_h1.sub hd_h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd_rhs := (hd_gc.mul hd_diff).const_mul (1 / ((n : ℂ) + 1))
  have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hlhs_eq : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * (n.choose k : ℂ) * (-(2 * ((k : ℂ) + b)) / (((k : ℂ) + b) ^ 2) ^ 2)) =
      -2 * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((-1 : ℂ) ^ k / ((k : ℂ) + b) ^ 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkb : (k : ℂ) + b ≠ 0 := by rw [add_comm]; exact hbk k
    field_simp [hkb]
  have hrhs_eq : (1 / ((n : ℂ) + 1)) *
      ((gammaChoose ((n : ℂ) + b) ((n : ℂ) + 1))⁻¹ *
        (digamma (b + 1 - 1) - digamma (b + n + 1)) *
          (harmonicNumber ((n : ℂ) + b) - harmonicNumber (b - 1)) +
        (gammaChoose ((n : ℂ) + b) ((n : ℂ) + 1))⁻¹ *
          (polygamma 1 ((n : ℂ) + b + 1) - polygamma 1 (b - 1 + 1))) =
      -2 * ((1 / (2 * (n : ℂ) + 2)) * (gammaChoose (n + b) (n + 1))⁻¹ *
        ((harmonicNumber (n + b) - harmonicNumber (b - 1)) ^ 2 -
          harmonicNumberTwo (b - 1) + harmonicNumberTwo (n + b))) := by
    have hhar1 : digamma (b + 1 - 1) - digamma (b + n + 1) =
        -(harmonicNumber (n + b) - harmonicNumber (b - 1)) := by
      rw [harmonicNumber_sub_harmonicNumber (n + b) (b - 1),
        show b + 1 - 1 = b - 1 + 1 by ring, show b + (n : ℂ) + 1 = (n : ℂ) + b + 1 by ring]
      ring
    have hhar2 : polygamma 1 ((n : ℂ) + b + 1) - polygamma 1 (b - 1 + 1) =
        harmonicNumberTwo (b - 1) - harmonicNumberTwo (n + b) :=
      (harmonicNumberTwo_sub_harmonicNumberTwo (n + b) (b - 1)).symm
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2n2 : 2 * (n : ℂ) + 2 ≠ 0 := by
      have : 2 * (n : ℂ) + 2 = 2 * ((n : ℂ) + 1) := by ring
      rw [this]
      exact mul_ne_zero (by norm_num) hn1
    rw [hhar1, hhar2]
    field_simp [hn1, h2n2]
    ring
  rw [hlhs_eq, hrhs_eq] at huniq
  exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) huniq

/-- Bai's cubic harmonic identity over `ℂ`: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * ((-1)^k / (k + 1)^3) =
(1 / (2 * n + 2)) * (harmonic (n + 1)^2 + Harmonic.genHarmonic (n + 1) 2)`. -/
theorem sum_neg_one_pow_choose_div_add_one_cube (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ 3) =
      (1 / (2 * (n : ℂ) + 2)) *
        ((harmonic (n + 1) : ℂ) ^ 2 + (Harmonic.genHarmonic (n + 1) 2 : ℂ)) := by
  have h := sum_neg_one_pow_choose_div_add_cube n one_add_ne_neg_nat one_ne_zero
  rwa [sub_self, harmonicNumber_zero, harmonicNumberTwo_zero, sub_zero, sub_zero,
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
    gammaChoose_natCast, Nat.choose_self, Nat.cast_one, inv_one, mul_one,
    harmonicNumber_natCast, harmonicNumberTwo_natCast] at h

/-- Bai's cubic harmonic identity over `ℚ`: for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), n.choose k * ((-1)^k / (k + 1)^3) =
(1 / (2 * n + 2)) * (harmonic (n + 1)^2 + ∑ j ∈ Finset.Icc 1 (n + 1), 1 / j^2)`. -/
theorem sum_neg_one_pow_choose_div_add_one_cube_rat (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * ((-1 : ℚ) ^ k / ((k : ℚ) + 1) ^ 3) =
      (1 / (2 * (n : ℚ) + 2)) *
        (harmonic (n + 1) ^ 2 + ∑ j ∈ Finset.Icc 1 (n + 1), 1 / (j : ℚ) ^ 2) := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [← harmonicNumberTwo_natCast_eq_sum (n + 1), harmonicNumberTwo_natCast]
  exact sum_neg_one_pow_choose_div_add_one_cube n

/-! ### Second-order harmonic-number identities -/

/-- Differentiating `sum_neg_one_pow_succ_choose_mul_harmonicNumber_add` with respect to `b`:
for `1 ≤ n` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^((k : ℤ) - 1) * n.choose k * harmonicNumberTwo (k + b) =
(harmonicNumber (n + b) - harmonicNumber b) / (n * gammaChoose (n + b) n)`. -/
theorem sum_neg_one_pow_sub_one_choose_mul_harmonicNumberTwo {n : ℕ} {b : ℂ}
    (hn : 1 ≤ n) (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * harmonicNumberTwo (k + b) =
      (harmonicNumber (n + b) - harmonicNumber b) / ((n : ℂ) * gammaChoose (n + b) n) := by
  have hnb : ∀ m : ℕ, ((n : ℂ) + b) + 1 ≠ -(m : ℂ) := natCast_add_add_one_ne_neg_nat hb n
  have hev :
      (fun w ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * harmonicNumber (k + w)) =ᶠ[𝓝 b]
        fun w ↦ (1 / (n : ℂ)) * (gammaChoose ((n : ℂ) + w) n)⁻¹ := by
    filter_upwards [isOpen_forall_add_one_ne_neg_nat.mem_nhds hb] with w hw
    rw [sum_neg_one_pow_succ_choose_mul_harmonicNumber_add hn hw]
    ring
  have hd_lhs : HasDerivAt
      (fun w ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * harmonicNumber (k + w))
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * polygamma 1 ((k : ℂ) + b + 1)) b := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk : ∀ m : ℕ, ((k : ℂ) + b) + 1 ≠ -(m : ℂ) := natCast_add_add_one_ne_neg_nat hb k
    have hd := (hasDerivAt_harmonicNumber hk).comp b ((hasDerivAt_id' b).const_add (k : ℂ))
    simpa only [Function.comp_def, mul_one] using
      hd.const_mul ((-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ))
  have hd_rhs : HasDerivAt (fun w ↦ (1 / (n : ℂ)) * (gammaChoose ((n : ℂ) + w) n)⁻¹)
      ((1 / (n : ℂ)) * ((gammaChoose ((n : ℂ) + b) n)⁻¹ *
        (digamma (b + 1) - digamma (n + b + 1)))) b := by
    have hgc := (hasDerivAt_inv_gammaChoose_left hnb (natCast_add_one_ne_neg_nat n)
      (by simpa only [add_sub_cancel_left] using hb)).comp b
      ((hasDerivAt_id' b).const_add (n : ℂ))
    simpa only [Function.comp_def, mul_one, add_sub_cancel_left] using
      hgc.const_mul (1 / (n : ℂ))
  have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hlhs_eq : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * polygamma 1 ((k : ℂ) + b + 1)) =
      -∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * harmonicNumberTwo (k + b) := by
    have hpi : ((Real.pi : ℂ) ^ 2 / 6) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) = 0 := by
      have h0 : (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ)) =
          -∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      rw [h0, sum_neg_one_pow_choose_zero hn, neg_zero, mul_zero]
    rw [← Finset.sum_neg_distrib]
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) * polygamma 1 ((k : ℂ) + b + 1)) =
        (∑ k ∈ Finset.range (n + 1),
            -((-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * harmonicNumberTwo (k + b))) +
          ((Real.pi : ℂ) ^ 2 / 6) *
            ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show polygamma 1 ((k : ℂ) + b + 1) = (Real.pi : ℂ) ^ 2 / 6 - harmonicNumberTwo (k + b)
        by rw [harmonicNumberTwo_def]; ring, neg_one_zpow_sub_one]
      ring
    rw [hsplit, hpi, add_zero]
  have hrhs_eq : (1 / (n : ℂ)) * ((gammaChoose ((n : ℂ) + b) n)⁻¹ *
      (digamma (b + 1) - digamma (n + b + 1))) =
      -((harmonicNumber (n + b) - harmonicNumber b) / ((n : ℂ) * gammaChoose (n + b) n)) := by
    rw [show digamma (b + 1) - digamma (n + b + 1) = -(harmonicNumber (n + b) - harmonicNumber b)
      by rw [harmonicNumber_sub_harmonicNumber (n + b) b]; ring]
    ring
  rw [hlhs_eq, hrhs_eq] at huniq
  exact neg_inj.mp huniq

/-- Positive-index binomial inverse of
`sum_neg_one_pow_sub_one_choose_mul_harmonicNumberTwo`:
for every `n : ℕ` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.Icc 1 n, (-1)^((k : ℤ) - 1) * n.choose k *
((harmonicNumber (k + b) - harmonicNumber b) / (k * gammaChoose (k + b) k)) =
harmonicNumberTwo (n + b) - harmonicNumberTwo b`. -/
theorem sum_Icc_neg_one_pow_sub_one_choose_mul_harmonicNumber_sub_div (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) *
          ((harmonicNumber (k + b) - harmonicNumber b) / ((k : ℂ) * gammaChoose (k + b) k)) =
      harmonicNumberTwo (n + b) - harmonicNumberTwo b := by
  have hinv := sum_Icc_neg_one_pow_succ_choose_eq_sub
    (fun j ↦ harmonicNumberTwo (j + b))
    (fun k ↦ (harmonicNumber (k + b) - harmonicNumber b) / ((k : ℂ) * gammaChoose (k + b) k)) n
    fun k _ hk1 ↦ by
      rw [← sum_neg_one_pow_sub_one_choose_mul_harmonicNumberTwo hk1 hb]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_one_zpow_sub_one]
  have hcongr : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) *
        ((harmonicNumber (k + b) - harmonicNumber b) / ((k : ℂ) * gammaChoose (k + b) k))) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (k + 1) * (n.choose k : ℂ) *
          ((harmonicNumber (k + b) - harmonicNumber b) / ((k : ℂ) * gammaChoose (k + b) k)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [neg_one_zpow_sub_one]
  rw [hcongr, hinv, Nat.cast_zero, zero_add]

/-- Positive-index reciprocal-binomial harmonic sum: for every `n : ℕ` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.Icc 1 n, (-1)^((k : ℤ) - 1) * n.choose k *
(harmonicNumber (k + b) / (k * gammaChoose (k + b) k)) =
(harmonicNumber (n + b) - harmonicNumber b) * harmonicNumber b +
harmonicNumberTwo (n + b) - harmonicNumberTwo b`. -/
theorem sum_Icc_neg_one_pow_sub_one_choose_mul_harmonicNumber_div (n : ℕ) {b : ℂ}
    (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) *
          (harmonicNumber (k + b) / ((k : ℂ) * gammaChoose (k + b) k)) =
      (harmonicNumber (n + b) - harmonicNumber b) * harmonicNumber b +
        harmonicNumberTwo (n + b) - harmonicNumberTwo b := by
  have h1 := sum_Icc_neg_one_pow_sub_one_choose_mul_harmonicNumber_sub_div n hb
  have h2 := sum_Icc_neg_one_pow_choose_div_mul_gammaChoose n hb
  have hsplit : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) *
        ((harmonicNumber (k + b) - harmonicNumber b) / ((k : ℂ) * gammaChoose (k + b) k))) =
      (∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) *
            (harmonicNumber (k + b) / ((k : ℂ) * gammaChoose (k + b) k))) -
        harmonicNumber b *
          ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℂ) ^ (k + 1) * ((n.choose k : ℂ) / ((k : ℂ) * gammaChoose (k + b) k)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_one_zpow_sub_one]; ring
  rw [hsplit, h2] at h1
  linear_combination h1

/-! ### Quadratic harmonic-number identities and specializations -/

/-- Differentiating `sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic` with
respect to `b`: for `1 ≤ n` and `b ∈ ℂ \ ℤ⁻`,
`∑ k ∈ Finset.range (n + 1), (-1)^((k : ℤ) - 1) * (n.choose k / gammaChoose (b + k) b) *
harmonic k * harmonicNumber (k + b) =
(1 / (n + b)) * (b * harmonicNumber b - n / (n + b)) *
(harmonicNumber (n + b) - harmonicNumber b) +
(b / (n + b)) * (harmonicNumberTwo (n + b) - harmonicNumberTwo b) +
(n / (n + b)^2) * (2 / (n + b) + harmonicNumber b)`. -/
theorem sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic_mul {n : ℕ} {b : ℂ}
    (hn : 1 ≤ n) (hb : ∀ m : ℕ, b + 1 ≠ -(m : ℂ)) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * ((n.choose k : ℂ) / gammaChoose (b + k) b) *
          (harmonic k : ℂ) * harmonicNumber (k + b) =
      (1 / ((n : ℂ) + b)) * (b * harmonicNumber b - (n : ℂ) / ((n : ℂ) + b)) *
          (harmonicNumber (n + b) - harmonicNumber b) +
        (b / ((n : ℂ) + b)) * (harmonicNumberTwo (n + b) - harmonicNumberTwo b) +
        ((n : ℂ) / ((n : ℂ) + b) ^ 2) * (2 / ((n : ℂ) + b) + harmonicNumber b) := by
  have hnb_pole : ∀ m : ℕ, ((n : ℂ) + b) + 1 ≠ -(m : ℂ) := natCast_add_add_one_ne_neg_nat hb n
  have hnb : (n : ℂ) + b ≠ 0 := natCast_add_ne_zero_of_pos hb hn
  have hev :
      (fun w ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (harmonic k : ℂ) *
            (gammaChoose (w + k) k)⁻¹) =ᶠ[𝓝 b]
        fun w ↦ (w / ((n : ℂ) + w)) * (harmonicNumber ((n : ℂ) + w) - harmonicNumber w) +
          (n : ℂ) / ((n : ℂ) + w) ^ 2 := by
    filter_upwards [isOpen_forall_add_one_ne_neg_nat.mem_nhds hb] with w hw
    rw [← sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic hn hw]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv]; ring
  have hd_lhs : HasDerivAt
      (fun w ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (harmonic k : ℂ) *
          (gammaChoose (w + k) k)⁻¹)
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (harmonic k : ℂ) *
          ((gammaChoose (b + k) k)⁻¹ * (digamma (b + 1) - digamma (b + k + 1)))) b := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hbk : ∀ m : ℕ, (b + (k : ℂ)) + 1 ≠ -(m : ℂ) := add_natCast_add_one_ne_neg_nat hb k
    have hgc := (hasDerivAt_inv_gammaChoose_left hbk (natCast_add_one_ne_neg_nat k)
      (by simpa only [add_sub_cancel_right] using hb)).comp b
      ((hasDerivAt_id' b).add_const (k : ℂ))
    simpa only [Function.comp_def, mul_one, add_sub_cancel_right] using
      hgc.const_mul ((-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (harmonic k : ℂ))
  have hd_frac : HasDerivAt (fun w : ℂ ↦ w / ((n : ℂ) + w))
      ((1 * ((n : ℂ) + b) - b * 1) / ((n : ℂ) + b) ^ 2) b :=
    (hasDerivAt_id' b).div ((hasDerivAt_id' b).const_add (n : ℂ)) hnb
  have hd_diff : HasDerivAt (fun w ↦ harmonicNumber ((n : ℂ) + w) - harmonicNumber w)
      (polygamma 1 ((n : ℂ) + b + 1) - polygamma 1 (b + 1)) b := by
    have h1 : HasDerivAt (fun w ↦ harmonicNumber ((n : ℂ) + w))
        (polygamma 1 ((n : ℂ) + b + 1)) b := by
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_harmonicNumber hnb_pole).comp b ((hasDerivAt_id' b).const_add (n : ℂ))
    exact (h1.sub (hasDerivAt_harmonicNumber hb)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd_inv2 : HasDerivAt (fun w : ℂ ↦ (n : ℂ) / ((n : ℂ) + w) ^ 2)
      (-((n : ℂ) * (2 * ((n : ℂ) + b))) / (((n : ℂ) + b) ^ 2) ^ 2) b :=
    (((hasDerivAt_inv_add_sq hnb).const_mul (n : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp only [div_eq_mul_inv])).congr_deriv (by ring)
  have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique
    ((hd_frac.mul hd_diff).add hd_inv2)
  have hlhs_eq : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * (harmonic k : ℂ) *
        ((gammaChoose (b + k) k)⁻¹ * (digamma (b + 1) - digamma (b + k + 1)))) =
      -(∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ ((k : ℤ) - 1) * ((n.choose k : ℂ) / gammaChoose (b + k) b) *
            (harmonic k : ℂ) * harmonicNumber (k + b)) +
        harmonicNumber b *
          ((b / ((n : ℂ) + b)) * (harmonicNumber (n + b) - harmonicNumber b) +
            (n : ℂ) / ((n : ℂ) + b) ^ 2) := by
    rw [← sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic hn hb,
      Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show digamma (b + 1) - digamma (b + k + 1) = -(harmonicNumber (k + b) - harmonicNumber b)
      by rw [harmonicNumber_sub_harmonicNumber (k + b) b, add_comm (k : ℂ) b]; ring,
      gammaChoose_add_right_comm b k, div_eq_mul_inv]
    ring
  have hrhs_eq : ((1 * ((n : ℂ) + b) - b * 1) / ((n : ℂ) + b) ^ 2 *
        (harmonicNumber ((n : ℂ) + b) - harmonicNumber b) +
      b / ((n : ℂ) + b) * (polygamma 1 ((n : ℂ) + b + 1) - polygamma 1 (b + 1)) +
      -((n : ℂ) * (2 * ((n : ℂ) + b))) / (((n : ℂ) + b) ^ 2) ^ 2) =
      ((n : ℂ) / ((n : ℂ) + b) ^ 2) * (harmonicNumber (n + b) - harmonicNumber b) -
        (b / ((n : ℂ) + b)) * (harmonicNumberTwo (n + b) - harmonicNumberTwo b) -
        2 * (n : ℂ) / ((n : ℂ) + b) ^ 3 := by
    rw [show polygamma 1 ((n : ℂ) + b + 1) - polygamma 1 (b + 1) =
        -(harmonicNumberTwo (n + b) - harmonicNumberTwo b)
      by rw [← harmonicNumberTwo_sub_harmonicNumberTwo ((n : ℂ) + b) b]; ring]
    field_simp [hnb]; ring
  rw [hlhs_eq, hrhs_eq] at huniq
  field_simp [hnb] at huniq ⊢
  linear_combination -huniq

/-- Binomial transform of `harmonic k ^ 2` over `ℂ`: for `1 ≤ n`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * n.choose k * harmonic k ^ 2 =
harmonic n / n - 2 / n^2`. -/
theorem sum_neg_one_pow_choose_mul_harmonic_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonic k : ℂ) ^ 2 =
      (harmonic n : ℂ) / (n : ℂ) - 2 / (n : ℂ) ^ 2 := by
  have h := sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic_mul hn
    zero_add_one_ne_neg_nat
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ ((k : ℤ) - 1) * ((n.choose k : ℂ) / gammaChoose (0 + k) 0) *
        (harmonic k : ℂ) * harmonicNumber (k + 0)) =
      -∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonic k : ℂ) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zero_add, add_zero,
      gammaChoose_zero_right (Gamma_ne_zero (natCast_add_one_ne_neg_nat k)),
      div_one, harmonicNumber_natCast, neg_one_zpow_sub_one, pow_succ]
    ring
  rw [hlhs, add_zero, harmonicNumber_zero, harmonicNumberTwo_zero, harmonicNumber_natCast] at h
  have hrhs : (1 / (n : ℂ)) * ((0 : ℂ) * 0 - (n : ℂ) / (n : ℂ)) * ((harmonic n : ℂ) - 0) +
      ((0 : ℂ) / (n : ℂ)) * ((Harmonic.genHarmonic n 2 : ℂ) - 0) +
      ((n : ℂ) / (n : ℂ) ^ 2) * (2 / (n : ℂ) + 0) =
      -((harmonic n : ℂ) / (n : ℂ) - 2 / (n : ℂ) ^ 2) := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    field_simp [hn0]
    ring
  simp only [harmonicNumberTwo_natCast] at h
  rw [hrhs] at h
  exact neg_inj.mp h

/-- Binomial transform of `harmonic k ^ 2` over `ℚ`: for `1 ≤ n`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * n.choose k * harmonic k ^ 2 =
harmonic n / n - 2 / n^2`. -/
theorem sum_neg_one_pow_choose_mul_harmonic_sq_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (n.choose k : ℚ) * harmonic k ^ 2 =
      harmonic n / (n : ℚ) - 2 / (n : ℚ) ^ 2 := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  exact sum_neg_one_pow_choose_mul_harmonic_sq hn

/-- Specialization of
`sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic_mul` at `b = n` over `ℂ`:
for `1 ≤ n`,
`∑ k ∈ Finset.range (n + 1),
(-1)^((k : ℤ) - 1) * (n.choose k / (n + k).choose k) * harmonic k * harmonic (k + n) =
(1 / 2) * (Harmonic.genHarmonic (2 * n) 2 - Harmonic.genHarmonic n 2) +
(1 / 2) * harmonic (2 * n) * (harmonic n - 1 / (2 * n)) -
(1 / 2) * harmonic n * harmonic (n - 1) + 1 / (4 * n^2)`. -/
theorem sum_neg_one_pow_sub_one_choose_div_central_mul_harmonic {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * ((n.choose k : ℂ) / ((n + k).choose k : ℂ)) *
          (harmonic k : ℂ) * (harmonic (k + n) : ℂ) =
      (1 / 2 : ℂ) * ((Harmonic.genHarmonic (2 * n) 2 : ℂ) - (Harmonic.genHarmonic n 2 : ℂ)) +
        (1 / 2 : ℂ) * (harmonic (2 * n) : ℂ) * ((harmonic n : ℂ) - 1 / (2 * (n : ℂ))) -
        (1 / 2 : ℂ) * (harmonic n : ℂ) * (harmonic (n - 1) : ℂ) +
        1 / (4 * (n : ℂ) ^ 2) := by
  have h := sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic_mul hn
    (natCast_add_one_ne_neg_nat n)
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ ((k : ℤ) - 1) * ((n.choose k : ℂ) / ((n + k).choose k : ℂ)) *
        (harmonic k : ℂ) * (harmonic (k + n) : ℂ)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * ((n.choose k : ℂ) / gammaChoose ((n : ℂ) + k) n) *
          (harmonic k : ℂ) * harmonicNumber (k + n) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (n : ℂ) + (k : ℂ) = ((n + k : ℕ) : ℂ) by push_cast; rfl,
      show (k : ℂ) + (n : ℂ) = ((k + n : ℕ) : ℂ) by push_cast; rfl,
      gammaChoose_natCast, Nat.choose_symm_add, harmonicNumber_natCast]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hharm_pred : (harmonic (n - 1) : ℂ) = (harmonic n : ℂ) - 1 / (n : ℂ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, harmonic_succ]
    push_cast
    rw [one_div]
    ring
  have h2n : harmonicNumber ((n : ℂ) + (n : ℂ)) = (harmonic (2 * n) : ℂ) := by
    rw [show (n : ℂ) + (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring, harmonicNumber_natCast]
  have h2n2 :
      harmonicNumberTwo ((n : ℂ) + (n : ℂ)) = (Harmonic.genHarmonic (2 * n) 2 : ℂ) := by
    rw [show (n : ℂ) + (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring, harmonicNumberTwo_natCast]
  rw [hlhs, h, h2n, h2n2, harmonicNumber_natCast, harmonicNumberTwo_natCast, hharm_pred]
  field_simp [hn0]
  ring

/-- Specialization of
`sum_neg_one_pow_sub_one_choose_div_gammaChoose_mul_harmonic_mul` at `b = n` over `ℚ`:
for `1 ≤ n`,
`∑ k ∈ Finset.range (n + 1),
(-1)^((k : ℤ) - 1) * (n.choose k / (n + k).choose k) * harmonic k * harmonic (k + n) =
(1 / 2) * (∑ j ∈ Finset.Icc 1 (2 * n), 1 / j^2 - ∑ j ∈ Finset.Icc 1 n, 1 / j^2) +
(1 / 2) * harmonic (2 * n) * (harmonic n - 1 / (2 * n)) -
(1 / 2) * harmonic n * harmonic (n - 1) + 1 / (4 * n^2)`. -/
theorem sum_neg_one_pow_sub_one_choose_div_central_mul_harmonic_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ ((k : ℤ) - 1) * ((n.choose k : ℚ) / ((n + k).choose k : ℚ)) *
          harmonic k * harmonic (k + n) =
      (1 / 2 : ℚ) * ((∑ j ∈ Finset.Icc 1 (2 * n), 1 / (j : ℚ) ^ 2) -
          ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℚ) ^ 2) +
        (1 / 2 : ℚ) * harmonic (2 * n) * (harmonic n - 1 / (2 * (n : ℚ))) -
        (1 / 2 : ℚ) * harmonic n * harmonic (n - 1) +
        1 / (4 * (n : ℚ) ^ 2) := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [← harmonicNumberTwo_natCast_eq_sum (2 * n), harmonicNumberTwo_natCast,
    ← harmonicNumberTwo_natCast_eq_sum n, harmonicNumberTwo_natCast]
  exact sum_neg_one_pow_sub_one_choose_div_central_mul_harmonic hn

/-! ### Classical second-order harmonic identities and origin limit -/

/-- Punctured origin limit of the RHS of `frisch_deriv_b_nat_inv`: for every `n : ℕ`,
`(harmonicNumber (n + b) - harmonic n) / (b * gammaChoose (b + n) b)` converges to
`π² / 6 - Harmonic.genHarmonic n 2` as `b → 0` (`b ≠ 0`). -/
theorem tendsto_frisch_deriv_b_nat_inv_rhs_zero (n : ℕ) :
    Tendsto (fun b : ℂ ↦
        (harmonicNumber (n + b) - (harmonic n : ℂ)) / (b * gammaChoose (b + n) b))
      (𝓝[≠] 0) (𝓝 ((Real.pi : ℂ) ^ 2 / 6 - (Harmonic.genHarmonic n 2 : ℂ))) := by
  have hn_pole : ∀ m : ℕ, (n : ℂ) + 1 ≠ -(m : ℂ) := natCast_add_one_ne_neg_nat n
  have hd : HasDerivAt (fun b : ℂ ↦ harmonicNumber ((n : ℂ) + b))
      (polygamma 1 ((n : ℂ) + 1)) 0 := by
    have h0 : HasDerivAt (fun b : ℂ ↦ (n : ℂ) + b) 1 0 := (hasDerivAt_id' 0).const_add (n : ℂ)
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_harmonicNumber hn_pole).comp_of_eq 0 h0 (add_zero (n : ℂ)).symm
  have hslope : Tendsto (fun b : ℂ ↦ (harmonicNumber ((n : ℂ) + b) - (harmonic n : ℂ)) / b)
      (𝓝[≠] 0) (𝓝 (polygamma 1 ((n : ℂ) + 1))) := by
    refine hd.tendsto_slope_zero.congr fun b ↦ ?_
    rw [zero_add, add_zero, harmonicNumber_natCast, smul_eq_mul, inv_mul_eq_div]
  have hgc : Tendsto (fun b : ℂ ↦ gammaChoose (b + n) b) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
    have hcont : ContinuousAt (fun b : ℂ ↦ gammaChoose (b + (n : ℂ)) n) 0 := by
      have hc : ContinuousAt (fun b : ℂ ↦ b + (n : ℂ)) 0 :=
        (continuous_id.add continuous_const).continuousAt
      exact (analyticAt_gammaChoose_left (n : ℂ) hn_pole).continuousAt.comp_of_eq hc
        (zero_add (n : ℂ))
    have hlim : Tendsto (fun b : ℂ ↦ gammaChoose (b + (n : ℂ)) n) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun b : ℂ ↦ gammaChoose (b + (n : ℂ)) n) (𝓝[≠] 0)
          (𝓝 (gammaChoose (0 + (n : ℂ)) n)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [zero_add, gammaChoose_natCast, Nat.choose_self, Nat.cast_one] using h1
    refine hlim.congr fun b ↦ ?_
    rw [add_comm b (n : ℂ), gammaChoose_add_right_comm, add_comm (n : ℂ) b]
  have hdiv := hslope.div hgc one_ne_zero
  have hpg : polygamma 1 ((n : ℂ) + 1) / 1 =
      (Real.pi : ℂ) ^ 2 / 6 - (Harmonic.genHarmonic n 2 : ℂ) := by
    rw [div_one, ← harmonicNumberTwo_natCast, harmonicNumberTwo_def]
    ring
  rw [hpg] at hdiv
  refine hdiv.congr fun b ↦ ?_
  dsimp only [Pi.div_apply]
  rw [div_div]

/-- Punctured origin limit of the LHS of `frisch_deriv_b_nat_inv`: for `1 ≤ n`,
`∑ k ∈ Finset.range (n + 1), (-1)^k * n.choose k * (harmonicNumber (k + b) / (k + b))`
converges to `π² / 6 - Harmonic.genHarmonic n 2` as `b → 0` (`b ≠ 0`). -/
theorem tendsto_frisch_deriv_b_nat_inv_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun b : ℂ ↦
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonicNumber (k + b) / ((k : ℂ) + b)))
      (𝓝[≠] 0) (𝓝 ((Real.pi : ℂ) ^ 2 / 6 - (Harmonic.genHarmonic n 2 : ℂ))) := by
  refine (tendsto_frisch_deriv_b_nat_inv_rhs_zero n).congr' ?_
  have hopen : {w : ℂ | ∀ m : ℕ, w + 1 ≠ -(m : ℂ)} ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_le_nhds (isOpen_forall_add_one_ne_neg_nat.mem_nhds zero_add_one_ne_neg_nat)
  filter_upwards [hopen, self_mem_nhdsWithin] with b hb hb0
  exact (frisch_deriv_b_nat_inv hn hb hb0).symm

/-- Punctured origin limit of the `Finset.Icc 1 n` tail of `frisch_deriv_b_nat_inv`:
for `1 ≤ n`, `∑ k ∈ Finset.Icc 1 n, (-1)^k * n.choose k * (harmonicNumber (k + b) / (k + b))`
converges to `-Harmonic.genHarmonic n 2` as `b → 0` (`b ≠ 0`). -/
theorem tendsto_Icc_frisch_deriv_b_nat_inv_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun b : ℂ ↦
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonicNumber (k + b) / ((k : ℂ) + b)))
      (𝓝[≠] 0) (𝓝 (-(Harmonic.genHarmonic n 2 : ℂ))) := by
  have hsub := (tendsto_frisch_deriv_b_nat_inv_zero hn).sub tendsto_harmonicNumber_div_self
  have hlim :
      (Real.pi : ℂ) ^ 2 / 6 - (Harmonic.genHarmonic n 2 : ℂ) - (Real.pi : ℂ) ^ 2 / 6 =
        -(Harmonic.genHarmonic n 2 : ℂ) := by ring
  rw [hlim] at hsub
  refine hsub.congr fun b ↦ ?_
  rw [Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ n), Nat.succ_eq_add_one,
    Finset.Ico_add_one_right_eq_Icc]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, zero_add]
  ring

/-- Classical binomial sum for second-order harmonic numbers over `ℂ`: for `1 ≤ n`,
`∑ k ∈ Finset.Icc 1 n, (-1)^((k : ℤ) - 1) * n.choose k * (harmonic k / k) =
Harmonic.genHarmonic n 2`. -/
theorem sum_Icc_neg_one_pow_sub_one_choose_mul_harmonic_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * ((harmonic k : ℂ) / (k : ℂ)) =
      (Harmonic.genHarmonic n 2 : ℂ) := by
  have hcont : Tendsto (fun b : ℂ ↦
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonicNumber (k + b) / ((k : ℂ) + b)))
      (𝓝[≠] 0)
      (𝓝 (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((harmonic k : ℂ) / (k : ℂ)))) := by
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcont_h : ContinuousAt (fun b : ℂ ↦ harmonicNumber ((k : ℂ) + b)) 0 :=
      (analyticAt_harmonicNumber (natCast_add_one_ne_neg_nat k)).continuousAt.comp_of_eq
        (continuous_const.add continuous_id).continuousAt (add_zero (k : ℂ))
    have hcont_d : ContinuousAt (fun b : ℂ ↦ (k : ℂ) + b) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hdiv : ContinuousAt (fun b : ℂ ↦ harmonicNumber ((k : ℂ) + b) / ((k : ℂ) + b)) 0 :=
      hcont_h.div hcont_d (by simpa only [add_zero] using hk0)
    have hterm : Tendsto (fun b : ℂ ↦
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * (harmonicNumber (k + b) / ((k : ℂ) + b)))
        (𝓝 0) (𝓝 ((-1 : ℂ) ^ k * (n.choose k : ℂ) * ((harmonic k : ℂ) / (k : ℂ)))) := by
      simpa only [add_zero, harmonicNumber_natCast] using
        hdiv.tendsto.const_mul ((-1 : ℂ) ^ k * (n.choose k : ℂ))
    exact hterm.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique hcont (tendsto_Icc_frisch_deriv_b_nat_inv_zero hn)
  have hneg : (∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * ((harmonic k : ℂ) / (k : ℂ))) =
      -∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((harmonic k : ℂ) / (k : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_zpow_sub_one, pow_succ]
    ring
  rw [hneg, heq, neg_neg]

/-- Classical binomial sum for second-order harmonic numbers over `ℚ`: for `1 ≤ n`,
`∑ k ∈ Finset.Icc 1 n, (-1)^((k : ℤ) - 1) * n.choose k * (harmonic k / k) =
∑ j ∈ Finset.Icc 1 n, 1 / j^2`. -/
theorem sum_Icc_neg_one_pow_sub_one_choose_mul_harmonic_div_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ ((k : ℤ) - 1) * (n.choose k : ℚ) * (harmonic k / (k : ℚ)) =
      ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℚ) ^ 2 := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [← harmonicNumberTwo_natCast_eq_sum n, harmonicNumberTwo_natCast]
  exact sum_Icc_neg_one_pow_sub_one_choose_mul_harmonic_div hn

/-- Alternating reciprocal-square binomial sum over `ℂ`: for `1 ≤ n`,
`∑ k ∈ Finset.Icc 1 n, n.choose k * ((-1)^((k : ℤ) - 1) / k^2) =
(1 / 2) * (harmonic n ^ 2 + Harmonic.genHarmonic n 2)`. -/
theorem sum_Icc_neg_one_pow_sub_one_choose_div_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1) / (k : ℂ) ^ 2) =
      (1 / 2 : ℂ) * ((harmonic n : ℂ) ^ 2 + (Harmonic.genHarmonic n 2 : ℂ)) := by
  let f : ℕ → ℂ := fun k ↦ (harmonic k : ℂ) ^ 2
  let g : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (harmonic k : ℂ) / (k : ℂ) - 2 / (k : ℂ) ^ 2
  have h0 : g 0 = f 0 := by simp [g, f]
  have hinv := Combinatorics.sum_neg_one_pow_choose_eq_of_eq_on_pos (R := ℂ) h0 (n := n)
    fun k _ hk1 ↦ by
      rw [sum_neg_one_pow_choose_mul_harmonic_sq hk1]
      simp [g, Nat.ne_of_gt hk1]
  rw [Combinatorics.sum_range_neg_one_pow_choose_eq_sum_Icc (f := g) (by simp [g])] at hinv
  have hsplit : (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (n.choose k : ℂ) * g k) =
      -(∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ ((k : ℤ) - 1) * (n.choose k : ℂ) * ((harmonic k : ℂ) / (k : ℂ))) +
        2 * ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1) / (k : ℂ) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    simp only [g, ite_eq_right hk0]
    rw [neg_one_zpow_sub_one, pow_succ]
    ring
  rw [hsplit, sum_Icc_neg_one_pow_sub_one_choose_mul_harmonic_div hn] at hinv
  simp only [f] at hinv
  linear_combination (1 / 2 : ℂ) * hinv

/-- Alternating reciprocal-square binomial sum over `ℚ`: for `1 ≤ n`,
`∑ k ∈ Finset.Icc 1 n, n.choose k * ((-1)^((k : ℤ) - 1) / k^2) =
(1 / 2) * (harmonic n ^ 2 + ∑ j ∈ Finset.Icc 1 n, 1 / j^2)`. -/
theorem sum_Icc_neg_one_pow_sub_one_choose_div_sq_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℚ) * ((-1 : ℚ) ^ ((k : ℤ) - 1) / (k : ℚ) ^ 2) =
      (1 / 2 : ℚ) * (harmonic n ^ 2 + ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℚ) ^ 2) := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [← harmonicNumberTwo_natCast_eq_sum n, harmonicNumberTwo_natCast]
  exact sum_Icc_neg_one_pow_sub_one_choose_div_sq hn

end Papers.arxiv_2405_10978
