module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Alfaya, L. A. Calvo, A. Martínez de
   Guinea, J. Rodrigo, A. Srinivasan, "A classification of Markoff-Fibonacci m-triples",
   arXiv:2405.08509, https://arxiv.org/abs/2405.08509. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08509.FibonacciBounds
public import Papers.arxiv_2405_08509.Positivity

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Monotonicity, Karamata Exponential Bounds, and Initial Index-Gap Reductions

Formalizes the monotonicity, Karamata exponential bound, and initial index-gap lemmas of
Section 4.2 of D. Alfaya, L. A. Calvo, A. Martínez de Guinea, J. Rodrigo, and A. Srinivasan,
*A classification of Markoff-Fibonacci $m$-triples* (`arXiv:2405.08509`):

- Coordinate anti-monotonicity `markoffFibM_anti_left_right` of $m(a, b, c)$ in $2 \le a, b \le c$
  and extremal bounds `markoffFibM_le_two_two` and `markoffFibM_ge_border` for minimal triples.
- Exponential lower and upper Karamata envelopes `karamataLower` ($L_{A,t,C}$) and `karamataUpper`
  ($U_{A,t,C}$) bounding $m(a, b, c) / (\frac{1}{5} \varphi^{2c})$ when $A \le a \le b \le c$,
  $c = a + b + t$, and $c \ge C$ (`karamataLower_le_markoffFibM`, `markoffFibM_le_karamataUpper`),
  together with exact Fibonacci--golden-ratio reductions `goldenRatio_zpow` and
  `inv_sqrt_five_mul_goldenRatio_zpow`.
- Index-gap reduction `c_eq_or_sub_one_of_four_le` ($c' \in \{c, c - 1\}$ for $a \ge 4, c \ge 9$)
  and tight sum identity `add_eq_sub_one_of_c_eq_sub_one` ($a + b = c - 1$ when $c' = c - 1$ and
  $c \ge 7$).

## Main declarations

- `markoffFibM_anti_left_right`, `markoffFibM_le_two_two`, `markoffFibM_ge_border`,
  `markoffFibM_sandwich_of_minimal`, `markoffForm_anti_left_right`.
- `goldenRatio_zpow`, `inv_sqrt_five_mul_goldenRatio_zpow`, `fib_sq_binet_bounds`.
- `karamataLower`, `karamataUpper`, `karamataLower_le_markoffFibM`,
  `markoffFibM_le_karamataUpper`, `markoffFibM_two_two_lt_fifth_pow`.
- `c_eq_or_sub_one_of_four_le`, `add_eq_sub_one_of_c_eq_sub_one`.

## Source correspondence

- `main.tex` (`arXiv:2405.08509`):
  - Lemma `\label{lemma:increasing}` and following Remark: `markoffFibM_anti_left_right`,
    `markoffFibM_le_two_two`, `markoffFibM_ge_border`, `markoffFibM_sandwich_of_minimal`,
    `markoffForm_anti_left_right`.
  - Lemma `\label{lemma:KaramataBound}`: `fib_sq_binet_bounds`, `karamataLower`, `karamataUpper`,
    `karamataLower_le_markoffFibM`, `markoffFibM_le_karamataUpper`.
  - Lemma `\label{lemma:c'c-1}`:
    `markoffFibM_two_two_lt_fifth_pow`, `c_eq_or_sub_one_of_four_le`.
  - Lemma `\label{lemma:sumab}`: `add_eq_sub_one_of_c_eq_sub_one`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_08509

local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

/-! ### Coordinate anti-monotonicity of `m(a, b, c)` -/

private lemma markoffFibM_swap_ab (a b c : ℕ) :
    markoffFibM a b c = markoffFibM b a c := by
  rw [markoffFibM_def, markoffFibM_def]
  ring

private lemma markoffFibM_anti_left {a a' b c : ℕ} (ha : 2 ≤ a) (haa' : a ≤ a')
    (ha'c : a' ≤ c) (hb : 2 ≤ b) :
    markoffFibM a' b c ≤ markoffFibM a b c ∧
      (markoffFibM a' b c = markoffFibM a b c ↔ a = a') := by
  have hdiff : markoffFibM a' b c - markoffFibM a b c =
      ((Nat.fib a' : ℤ) - (Nat.fib a : ℤ)) *
        ((Nat.fib a' : ℤ) + (Nat.fib a : ℤ) - 3 * (Nat.fib b : ℤ) * (Nat.fib c : ℤ)) := by
    rw [markoffFibM_def, markoffFibM_def]
    ring
  have hfa_le : (Nat.fib a : ℤ) ≤ (Nat.fib a' : ℤ) := by
    exact_mod_cast Nat.fib_mono haa'
  have hfa'_le_fc : (Nat.fib a' : ℤ) ≤ (Nat.fib c : ℤ) := by
    exact_mod_cast Nat.fib_mono ha'c
  have hfa_le_fc : (Nat.fib a : ℤ) ≤ (Nat.fib c : ℤ) := hfa_le.trans hfa'_le_fc
  have hfb1 : 1 ≤ (Nat.fib b : ℤ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hfc1 : 1 ≤ (Nat.fib c : ℤ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hneg : (Nat.fib a' : ℤ) + (Nat.fib a : ℤ) - 3 * (Nat.fib b : ℤ) * (Nat.fib c : ℤ) < 0 := by
    nlinarith
  have hle : markoffFibM a' b c ≤ markoffFibM a b c := by
    have hmul : ((Nat.fib a' : ℤ) - (Nat.fib a : ℤ)) *
        ((Nat.fib a' : ℤ) + (Nat.fib a : ℤ) - 3 * (Nat.fib b : ℤ) * (Nat.fib c : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hfa_le) hneg.le
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hzero : ((Nat.fib a' : ℤ) - (Nat.fib a : ℤ)) *
        ((Nat.fib a' : ℤ) + (Nat.fib a : ℤ) - 3 * (Nat.fib b : ℤ) * (Nat.fib c : ℤ)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hzero with hsub | hbad
    · have hfib_eq : Nat.fib a = Nat.fib a' := by omega
      exact (fib_eq_fib_iff_of_two_le ha (ha.trans haa')).mp hfib_eq
    · omega
  · rintro rfl
    rfl

/-- For `2 ≤ a ≤ a' ≤ c` and `2 ≤ b ≤ b' ≤ c`,
`m(a', b', c) ≤ m(a, b, c)` with equality if and only if `a = a'` and `b = b'`. -/
theorem markoffFibM_anti_left_right {a b c a' b' : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (haa' : a ≤ a') (ha'c : a' ≤ c) (hbb' : b ≤ b') (hb'c : b' ≤ c) :
    markoffFibM a' b' c ≤ markoffFibM a b c ∧
      (markoffFibM a' b' c = markoffFibM a b c ↔ a = a' ∧ b = b') := by
  obtain ⟨h1, heq1⟩ := markoffFibM_anti_left ha haa' ha'c hb
  have h2_raw := markoffFibM_anti_left hb hbb' hb'c (ha.trans haa')
  rw [markoffFibM_swap_ab b' a' c, markoffFibM_swap_ab b a' c] at h2_raw
  obtain ⟨h2, heq2⟩ := h2_raw
  refine ⟨h2.trans h1, ?_⟩
  constructor
  · intro heq
    have hmid1 : markoffFibM a' b c = markoffFibM a b c := le_antisymm h1 (heq ▸ h2)
    have hmid2 : markoffFibM a' b' c = markoffFibM a' b c := le_antisymm h2 (heq ▸ h1)
    exact ⟨heq1.mp hmid1, heq2.mp hmid2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For `2 ≤ a ≤ b ≤ c`, `m(a, b, c) ≤ m(2, 2, c)`. -/
theorem markoffFibM_le_two_two {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    markoffFibM a b c ≤ markoffFibM 2 2 c := by
  obtain ⟨h1, _⟩ := markoffFibM_anti_left (by omega : 2 ≤ 2) ha (hab.trans hbc) (by omega : 2 ≤ 2)
  have h2_raw := markoffFibM_anti_left (by omega : 2 ≤ 2) (ha.trans hab) hbc ha
  rw [markoffFibM_swap_ab b a c, markoffFibM_swap_ab 2 a c] at h2_raw
  exact h2_raw.1.trans h1

/-- For `2 ≤ a ≤ b` and `a + b + t ≤ c`, `m(a, c - a - t, c) ≤ m(a, b, c)`. -/
theorem markoffFibM_ge_border {a b c t : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hc : a + b + t ≤ c) :
    markoffFibM a (c - a - t) c ≤ markoffFibM a b c := by
  have hbb' : b ≤ c - a - t := by omega
  have hb'c : c - a - t ≤ c := by omega
  have hraw := markoffFibM_anti_left (ha.trans hab) hbb' hb'c ha
  rw [markoffFibM_swap_ab (c - a - t) a c, markoffFibM_swap_ab b a c] at hraw
  exact hraw.1

/-- For any minimal Markoff--Fibonacci index triple `(a, b, c)`,
`m(a, c - a - 1, c) ≤ m(a, b, c) ≤ m(2, 2, c)`. -/
theorem markoffFibM_sandwich_of_minimal {m a b c : ℕ}
    (h : IsMinimalMarkoffFibIndices m a b c) :
    markoffFibM a (c - a - 1) c ≤ markoffFibM a b c ∧ markoffFibM a b c ≤ markoffFibM 2 2 c := by
  have hcopy := h
  obtain ⟨⟨hm, ha, hab, hbc, _⟩, _⟩ := h
  have hcases := ((isMinimalMarkoffFibIndices_cases_iff hm ha hab hbc).mp hcopy).2
  refine ⟨?_, markoffFibM_le_two_two ha hab hbc⟩
  rcases hcases with hmin | ⟨rfl, rfl, rfl⟩
  · exact markoffFibM_ge_border ha hab hmin
  · decide

/-- Non-Fibonacci monotonicity analogue on `TauCeti.markoffForm`: for positive integers
`0 < a ≤ a' ≤ c` and `0 < b ≤ b' ≤ c`, `markoffForm ![a', b', c] ≤ markoffForm ![a, b, c]`. -/
theorem markoffForm_anti_left_right {a b c a' b' : ℤ}
    (ha : 0 < a) (hb : 0 < b) (haa' : a ≤ a') (ha'c : a' ≤ c) (hbb' : b ≤ b') (hb'c : b' ≤ c) :
    TauCeti.markoffForm ![a', b', c] ≤ TauCeti.markoffForm ![a, b, c] := by
  simp only [TauCeti.markoffForm_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  change a' ^ 2 + b' ^ 2 + c ^ 2 - 3 * a' * b' * c ≤ a ^ 2 + b ^ 2 + c ^ 2 - 3 * a * b * c
  have h1 : (a' ^ 2 + b ^ 2 + c ^ 2 - 3 * a' * b * c) -
      (a ^ 2 + b ^ 2 + c ^ 2 - 3 * a * b * c) = (a' - a) * (a' + a - 3 * b * c) := by ring
  have h2 : (a' ^ 2 + b' ^ 2 + c ^ 2 - 3 * a' * b' * c) -
      (a' ^ 2 + b ^ 2 + c ^ 2 - 3 * a' * b * c) = (b' - b) * (b' + b - 3 * a' * c) := by ring
  have hneg1 : a' + a - 3 * b * c < 0 := by nlinarith
  have hneg2 : b' + b - 3 * a' * c < 0 := by nlinarith
  have hp1 : (a' - a) * (a' + a - 3 * b * c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr haa') hneg1.le
  have hp2 : (b' - b) * (b' + b - 3 * a' * c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbb') hneg2.le
  linarith

/-! ### Exact Fibonacci--golden-ratio power identities -/

private lemma goldenRatio_inv_eq : φ⁻¹ = φ - 1 := by
  refine inv_eq_of_mul_eq_one_right ?_
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  nlinarith

private lemma goldenRatio_pow_nat (n : ℕ) :
    φ ^ n = (Int.fib n : ℝ) * φ + (Int.fib (n - 1) : ℝ) := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    have hrec : Int.fib ((k + 1 : ℕ) : ℤ) =
        Int.fib ((k : ℕ) : ℤ) + Int.fib ((k : ℕ) - 1) := by
      have h := Int.fib_add_two ((k : ℤ) - 1)
      have heq1 : (k : ℤ) - 1 + 2 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have heq2 : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
      rw [heq1, heq2] at h
      linarith
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    rw [hsub, hrec]
    push_cast
    linear_combination (Int.fib k : ℝ) * hsq

private lemma goldenRatio_zpow_neg_nat (n : ℕ) :
    φ ^ (-(n : ℤ)) = (Int.fib (-(n : ℤ)) : ℝ) * φ + (Int.fib (-(n : ℤ) - 1) : ℝ) := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have hstep : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1 : ℤ) := by push_cast; ring
    have hsub1 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
    have hsub2 : -((k + 1 : ℕ) : ℤ) - 1 = -(k : ℤ) - 1 - 1 := by push_cast; ring
    have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    have hrec : Int.fib (-(k : ℤ) - 1 - 1) = Int.fib (-(k : ℤ)) - Int.fib (-(k : ℤ) - 1) := by
      have h := Int.fib_add_two (-(k : ℤ) - 1 - 1)
      have heq1 : -(k : ℤ) - 1 - 1 + 2 = -(k : ℤ) := by ring
      have heq2 : -(k : ℤ) - 1 - 1 + 1 = -(k : ℤ) - 1 := by ring
      rw [heq1, heq2] at h
      linarith
    rw [hsub2, hrec]
    conv_rhs => rw [hsub1]
    rw [hstep, zpow_add₀ Real.goldenRatio_ne_zero, zpow_neg_one, ih, goldenRatio_inv_eq]
    push_cast
    linear_combination (Int.fib (-(k : ℤ)) : ℝ) * hsq

/-- Exact Fibonacci representation `φ^k = F(k) φ + F(k - 1)` for every integer `k : ℤ`. -/
theorem goldenRatio_zpow (k : ℤ) :
    φ ^ k = (Int.fib k : ℝ) * φ + (Int.fib (k - 1) : ℝ) := by
  rcases k with (n | n)
  · simpa using goldenRatio_pow_nat n
  · rw [Int.negSucc_eq]
    simpa [Nat.cast_add] using goldenRatio_zpow_neg_nat (n + 1)

/-- Exact Fibonacci representation
`(1 / √5) φ^k = ((F(k) + 2 F(k - 1)) φ + (2 F(k) - F(k - 1))) / 5` for every integer `k : ℤ`. -/
theorem inv_sqrt_five_mul_goldenRatio_zpow (k : ℤ) :
    (1 / √5) * φ ^ k =
      (((Int.fib k : ℝ) + 2 * (Int.fib (k - 1) : ℝ)) * φ +
        (2 * (Int.fib k : ℝ) - (Int.fib (k - 1) : ℝ))) / 5 := by
  rw [goldenRatio_zpow k]
  have h5 : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hsqrt : √5 = 2 * φ - 1 := by
    have hdef : φ = (1 + √5) / 2 := rfl
    linarith
  have hinv : (1 : ℝ) / √5 = (2 * φ - 1) / 5 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), ← hsqrt]
    linarith [h5]
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  rw [hinv]
  linear_combination (2 * (Int.fib k : ℝ) / 5) * hsq

/-! ### Karamata exponential envelopes `L_{A, t, C}` and `U_{A, t, C}` -/

/-- Lower Karamata envelope `L_{A, t, C}` for `m(a, b, c) / (φ^{2c} / 5)`. -/
noncomputable def karamataLower (A t C : ℕ) : ℝ :=
  1 - (3 / √5) * φ ^ (-(t : ℤ)) +
    (1 - (3 / √5) * φ ^ (t : ℤ)) *
      (φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ))) -
    (6 + (3 / √5) * φ ^ (t : ℤ) + 9 / √5) * φ ^ (-2 * (C : ℤ))

lemma karamataLower_def (A t C : ℕ) :
    karamataLower A t C =
      1 - (3 / √5) * φ ^ (-(t : ℤ)) +
        (1 - (3 / √5) * φ ^ (t : ℤ)) *
          (φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ))) -
        (6 + (3 / √5) * φ ^ (t : ℤ) + 9 / √5) * φ ^ (-2 * (C : ℤ)) := rfl

/-- Upper Karamata envelope `U_{A, t, C}` for `m(a, b, c) / (φ^{2c} / 5)`. -/
noncomputable def karamataUpper (A t C : ℕ) : ℝ :=
  1 - (3 / √5) * φ ^ (-(t : ℤ)) +
    (1 + (3 / √5) * φ ^ (t : ℤ)) *
      (φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ))) +
    9 * φ ^ (-2 * (C : ℤ))

lemma karamataUpper_def (A t C : ℕ) :
    karamataUpper A t C =
      1 - (3 / √5) * φ ^ (-(t : ℤ)) +
        (1 + (3 / √5) * φ ^ (t : ℤ)) *
          (φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ))) +
        9 * φ ^ (-2 * (C : ℤ)) := rfl

private lemma goldenRatio_one_lt : (1 : ℝ) < φ := by
  linarith [goldenRatio_gt]

private lemma goldenRatio_pos : (0 : ℝ) < φ := by
  linarith [goldenRatio_gt]

private lemma zpow_le_zpow_goldenRatio {i j : ℤ} (hij : i ≤ j) : φ ^ i ≤ φ ^ j :=
  zpow_le_zpow_right₀ goldenRatio_one_lt.le hij

private lemma zpow_lt_zpow_goldenRatio {i j : ℤ} (hij : i < j) : φ ^ i < φ ^ j :=
  zpow_lt_zpow_right₀ goldenRatio_one_lt hij

private lemma neg_one_pow_bounds (n : ℕ) : (-1 : ℝ) ≤ (-1 : ℝ) ^ n ∧ (-1 : ℝ) ^ n ≤ 1 := by
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow]
    norm_num
  · rw [hodd.neg_one_pow]
    norm_num

private lemma goldenConj_pow_eq (n : ℕ) :
    ψ ^ n = (-1 : ℝ) ^ n * φ ^ (-(n : ℤ)) := by
  have hψ : ψ = (-1 : ℝ) * φ⁻¹ := by
    have hmul : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
    have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
    calc
      ψ = (φ * ψ) * φ⁻¹ := by rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (-1 : ℝ) * φ⁻¹ := by rw [hmul]
  rw [hψ, mul_pow, inv_pow, zpow_neg, zpow_natCast]

/-- Binet bounds on squared Fibonacci numbers:
`φ^{2n}/5 - 2/5 < F(n)^2 < φ^{2n}/5 + 3/5` for all `n : ℕ`. -/
theorem fib_sq_binet_bounds (n : ℕ) :
    (1 / 5 : ℝ) * φ ^ (2 * (n : ℤ)) - 2 / 5 < (Nat.fib n : ℝ) ^ 2 ∧
      (Nat.fib n : ℝ) ^ 2 < (1 / 5 : ℝ) * φ ^ (2 * (n : ℤ)) + 3 / 5 := by
  rw [binet_fib]
  have h5 : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hφψ : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
  have hpow : φ ^ n * ψ ^ n = (-1 : ℝ) ^ n := by rw [← mul_pow, hφψ]
  have hψ2 : ψ ^ (2 * n) = φ ^ (-2 * (n : ℤ)) := by
    rw [goldenConj_pow_eq (2 * n)]
    have hev : (-1 : ℝ) ^ (2 * n) = 1 := by simp [pow_mul]
    rw [hev, one_mul]
    push_cast
    ring_nf
  have hexp :
      ((φ ^ n - ψ ^ n) / √5) ^ 2 =
        (1 / 5 : ℝ) * φ ^ (2 * (n : ℤ)) + (1 / 5 : ℝ) * φ ^ (-2 * (n : ℤ)) -
          (2 / 5 : ℝ) * (-1 : ℝ) ^ n := by
    have hφ2 : (φ ^ n) ^ 2 = φ ^ (2 * (n : ℤ)) := by
      rw [← pow_mul, ← zpow_natCast]
      push_cast
      ring_nf
    have hψ2' : (ψ ^ n) ^ 2 = ψ ^ (2 * n) := by rw [← pow_mul]; ring_nf
    have hsq : ((φ ^ n - ψ ^ n) / √5) ^ 2 =
        ((φ ^ n) ^ 2 + (ψ ^ n) ^ 2 - 2 * (φ ^ n * ψ ^ n)) / 5 := by
      rw [div_pow, sq √5, h5]
      ring
    rw [hsq, hφ2, hψ2', hψ2, hpow]
    ring
  obtain ⟨hneg_ge, _⟩ := neg_one_pow_bounds n
  have hpos_pow : 0 < φ ^ (-2 * (n : ℤ)) := zpow_pos goldenRatio_pos _
  rw [hexp]
  refine ⟨by linarith, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
    norm_num
  · have hlt_one : φ ^ (-2 * (n : ℤ)) < 1 := by
      have h0 : φ ^ (-2 * (n : ℤ)) < φ ^ (0 : ℤ) := zpow_lt_zpow_goldenRatio (by omega)
      simpa using h0
    linarith

private lemma fib_diff_bounds (n : ℕ) :
    φ ^ (n : ℤ) - φ ^ (-(n : ℤ)) ≤ φ ^ n - ψ ^ n ∧
      φ ^ n - ψ ^ n ≤ φ ^ (n : ℤ) + φ ^ (-(n : ℤ)) := by
  rw [goldenConj_pow_eq n, zpow_natCast]
  have hpos : 0 < φ ^ (-(n : ℤ)) := zpow_pos goldenRatio_pos _
  obtain ⟨hneg_ge, hneg_le⟩ := neg_one_pow_bounds n
  constructor <;> nlinarith

private lemma karamata_convex_gap {a b c t A : ℕ} (hAa : A ≤ a) (hab : a ≤ b)
    (hc : c = a + b + t) :
    φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) + φ ^ (2 * (a : ℤ)) ≤
      φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ)) := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hid :
      (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ))) -
        (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) + φ ^ (2 * (a : ℤ))) =
        (φ ^ (2 * ((b : ℤ) - (A : ℤ))) - 1) * (φ ^ (2 * (a : ℤ)) - φ ^ (2 * (A : ℤ))) := by
    have hcZ : (c : ℤ) = (a : ℤ) + (b : ℤ) + (t : ℤ) := by exact_mod_cast hc
    have h1 : 2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ) =
        2 * ((b : ℤ) - (A : ℤ)) + 2 * (a : ℤ) := by linarith
    have h2 : 2 * ((b : ℤ) - (A : ℤ)) + 2 * (A : ℤ) = 2 * (b : ℤ) := by ring
    have h3 : 2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ) = 2 * (b : ℤ) := by linarith
    rw [h3]
    calc
      φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ)) -
          (φ ^ (2 * (b : ℤ)) + φ ^ (2 * (a : ℤ)))
        = φ ^ (2 * ((b : ℤ) - (A : ℤ))) * φ ^ (2 * (a : ℤ)) + φ ^ (2 * (A : ℤ)) -
            (φ ^ (2 * ((b : ℤ) - (A : ℤ))) * φ ^ (2 * (A : ℤ)) + φ ^ (2 * (a : ℤ))) := by
          rw [← zpow_add₀ hne, ← zpow_add₀ hne, h1, h2]
      _ = (φ ^ (2 * ((b : ℤ) - (A : ℤ))) - 1) * (φ ^ (2 * (a : ℤ)) - φ ^ (2 * (A : ℤ))) := by
          ring
  have hf1 : 0 ≤ φ ^ (2 * ((b : ℤ) - (A : ℤ))) - 1 := by
    have h0 : φ ^ (0 : ℤ) ≤ φ ^ (2 * ((b : ℤ) - (A : ℤ))) :=
      zpow_le_zpow_goldenRatio (by omega)
    simpa using h0
  have hf2 : 0 ≤ φ ^ (2 * (a : ℤ)) - φ ^ (2 * (A : ℤ)) :=
    sub_nonneg.mpr (zpow_le_zpow_goldenRatio (by omega))
  have hprod : 0 ≤ (φ ^ (2 * ((b : ℤ) - (A : ℤ))) - 1) *
      (φ ^ (2 * (a : ℤ)) - φ ^ (2 * (A : ℤ))) := mul_nonneg hf1 hf2
  linarith

private lemma one_sub_three_div_sqrt_five_mul_pow_neg {t : ℕ} (ht : 1 ≤ t) :
    1 - (3 / √5) * φ ^ (t : ℤ) < 0 := by
  have hφ : φ ^ (1 : ℤ) ≤ φ ^ (t : ℤ) := zpow_le_zpow_goldenRatio (by omega)
  rw [zpow_one] at hφ
  have h3 : (3 / √5) * φ > 1 := by
    have h1 : (3 / √5) * φ = 3 * ((1 / √5) * φ ^ (1 : ℤ)) := by
      rw [zpow_one]; ring
    rw [h1, inv_sqrt_five_mul_goldenRatio_zpow 1]
    simp only [Int.fib_one, Int.cast_one, sub_self, Int.fib_zero, Int.cast_zero]
    linarith [goldenRatio_gt]
  have hpos : 0 < 3 / √5 := by positivity
  nlinarith

/-- Lower Karamata bound: for `t ≥ 1`, `A ≤ a ≤ b ≤ c = a + b + t`, and `c ≥ C`,
`L_{A, t, C} * (φ^{2c} / 5) ≤ m(a, b, c)`. -/
theorem karamataLower_le_markoffFibM {A t C a b c : ℕ}
    (ht : 1 ≤ t) (hAa : A ≤ a) (hab : a ≤ b) (hc : c = a + b + t) (hCc : C ≤ c) :
    karamataLower A t C * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) ≤ (markoffFibM a b c : ℝ) := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hcZ : (c : ℤ) = (a : ℤ) + (b : ℤ) + (t : ℤ) := by exact_mod_cast hc
  have hsq_c := (fib_sq_binet_bounds c).1
  have hsq_b := (fib_sq_binet_bounds b).1
  have hsq_a := (fib_sq_binet_bounds a).1
  have hdiff_c := (fib_diff_bounds c).2
  have hdiff_b := (fib_diff_bounds b).2
  have hdiff_a := (fib_diff_bounds a).2
  have hpos_c : 0 ≤ φ ^ c - ψ ^ c := by
    have h0 : φ ^ (-(c : ℤ)) ≤ φ ^ (c : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    linarith [(fib_diff_bounds c).1]
  have hpos_b : 0 ≤ φ ^ b - ψ ^ b := by
    have h0 : φ ^ (-(b : ℤ)) ≤ φ ^ (b : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    linarith [(fib_diff_bounds b).1]
  have hpos_a : 0 ≤ φ ^ a - ψ ^ a := by
    have h0 : φ ^ (-(a : ℤ)) ≤ φ ^ (a : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    linarith [(fib_diff_bounds a).1]
  have hpos_cb : 0 ≤ φ ^ (c : ℤ) + φ ^ (-(c : ℤ)) :=
    add_nonneg (zpow_nonneg goldenRatio_pos.le _) (zpow_nonneg goldenRatio_pos.le _)
  have hpos_bb : 0 ≤ φ ^ (b : ℤ) + φ ^ (-(b : ℤ)) :=
    add_nonneg (zpow_nonneg goldenRatio_pos.le _) (zpow_nonneg goldenRatio_pos.le _)
  have hprod_diff :
      (φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a) ≤
        (φ ^ (c : ℤ) + φ ^ (-(c : ℤ))) * (φ ^ (b : ℤ) + φ ^ (-(b : ℤ))) *
          (φ ^ (a : ℤ) + φ ^ (-(a : ℤ))) := by
    have h12 : (φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) ≤
        (φ ^ (c : ℤ) + φ ^ (-(c : ℤ))) * (φ ^ (b : ℤ) + φ ^ (-(b : ℤ))) :=
      mul_le_mul hdiff_c hdiff_b hpos_b hpos_cb
    exact mul_le_mul h12 hdiff_a hpos_a (mul_nonneg hpos_cb hpos_bb)
  have hexp_prod :
      (φ ^ (c : ℤ) + φ ^ (-(c : ℤ))) * (φ ^ (b : ℤ) + φ ^ (-(b : ℤ))) *
          (φ ^ (a : ℤ) + φ ^ (-(a : ℤ))) =
        φ ^ (2 * (c : ℤ) - (t : ℤ)) + φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) +
          φ ^ (2 * (a : ℤ) + (t : ℤ)) + φ ^ (t : ℤ) +
          (φ ^ (-(t : ℤ)) + φ ^ (-2 * (a : ℤ) - (t : ℤ)) +
            φ ^ (2 * (a : ℤ) - 2 * (c : ℤ) + (t : ℤ)) + φ ^ (-2 * (c : ℤ) + (t : ℤ))) := by
    have he1 : (c : ℤ) + (b : ℤ) + (a : ℤ) = 2 * (c : ℤ) - (t : ℤ) := by linarith
    have he2 : (c : ℤ) + (b : ℤ) + (-(a : ℤ)) = 2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ) := by
      linarith
    have he3 : (c : ℤ) + (-(b : ℤ)) + (a : ℤ) = 2 * (a : ℤ) + (t : ℤ) := by linarith
    have he4 : (c : ℤ) + (-(b : ℤ)) + (-(a : ℤ)) = (t : ℤ) := by linarith
    have he5 : (-(c : ℤ)) + (b : ℤ) + (a : ℤ) = -(t : ℤ) := by linarith
    have he6 : (-(c : ℤ)) + (b : ℤ) + (-(a : ℤ)) = -2 * (a : ℤ) - (t : ℤ) := by linarith
    have he7 : (-(c : ℤ)) + (-(b : ℤ)) + (a : ℤ) = 2 * (a : ℤ) - 2 * (c : ℤ) + (t : ℤ) := by
      linarith
    have he8 : (-(c : ℤ)) + (-(b : ℤ)) + (-(a : ℤ)) = -2 * (c : ℤ) + (t : ℤ) := by linarith
    calc
      (φ ^ (c : ℤ) + φ ^ (-(c : ℤ))) * (φ ^ (b : ℤ) + φ ^ (-(b : ℤ))) *
          (φ ^ (a : ℤ) + φ ^ (-(a : ℤ)))
        = φ ^ (c : ℤ) * φ ^ (b : ℤ) * φ ^ (a : ℤ) +
            φ ^ (c : ℤ) * φ ^ (b : ℤ) * φ ^ (-(a : ℤ)) +
            φ ^ (c : ℤ) * φ ^ (-(b : ℤ)) * φ ^ (a : ℤ) +
            φ ^ (c : ℤ) * φ ^ (-(b : ℤ)) * φ ^ (-(a : ℤ)) +
            (φ ^ (-(c : ℤ)) * φ ^ (b : ℤ) * φ ^ (a : ℤ) +
              φ ^ (-(c : ℤ)) * φ ^ (b : ℤ) * φ ^ (-(a : ℤ)) +
              φ ^ (-(c : ℤ)) * φ ^ (-(b : ℤ)) * φ ^ (a : ℤ) +
              φ ^ (-(c : ℤ)) * φ ^ (-(b : ℤ)) * φ ^ (-(a : ℤ))) := by ring
      _ = _ := by
          simp only [← zpow_add₀ hne, he1, he2, he3, he4, he5, he6, he7, he8]
  have hinv_le : φ ^ (-1 : ℤ) < 3 / 4 := by
    rw [zpow_neg_one, goldenRatio_inv_eq]
    linarith [goldenRatio_lt]
  have htail_lt :
      φ ^ (-(t : ℤ)) + φ ^ (-2 * (a : ℤ) - (t : ℤ)) +
        φ ^ (2 * (a : ℤ) - 2 * (c : ℤ) + (t : ℤ)) + φ ^ (-2 * (c : ℤ) + (t : ℤ)) < 3 := by
    have h1 : φ ^ (-(t : ℤ)) ≤ φ ^ (-1 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h2 : φ ^ (-2 * (a : ℤ) - (t : ℤ)) ≤ φ ^ (-1 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h3 : φ ^ (2 * (a : ℤ) - 2 * (c : ℤ) + (t : ℤ)) ≤ φ ^ (-1 : ℤ) :=
      zpow_le_zpow_goldenRatio (by omega)
    have h4 : φ ^ (-2 * (c : ℤ) + (t : ℤ)) ≤ φ ^ (-1 : ℤ) :=
      zpow_le_zpow_goldenRatio (by omega)
    linarith
  have hfib_prod :
      (Nat.fib a : ℝ) * (Nat.fib b : ℝ) * (Nat.fib c : ℝ) =
        ((φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a)) / (5 * √5) := by
    rw [binet_fib a, binet_fib b, binet_fib c]
    have h5 : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    calc
      (φ ^ a - ψ ^ a) / √5 * ((φ ^ b - ψ ^ b) / √5) * ((φ ^ c - ψ ^ c) / √5)
        = ((φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a)) / ((√5 * √5) * √5) := by ring
      _ = ((φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a)) / (5 * √5) := by rw [h5]
  have h5s_pos : (0 : ℝ) < 5 * √5 := by positivity
  have hm_cast : (markoffFibM a b c : ℝ) =
      (Nat.fib a : ℝ) ^ 2 + (Nat.fib b : ℝ) ^ 2 + (Nat.fib c : ℝ) ^ 2 -
        3 * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ) * (Nat.fib c : ℝ)) := by
    rw [markoffFibM_def]
    push_cast
    ring
  have hstep1 :
      (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
        (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (t : ℤ)) *
          (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) + φ ^ (2 * (a : ℤ))) -
        (6 / 5 + 3 / (5 * √5) * φ ^ (t : ℤ) + 9 / (5 * √5)) < (markoffFibM a b c : ℝ) := by
    have hprod_lt :
        (φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a) <
          φ ^ (2 * (c : ℤ) - (t : ℤ)) + φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) +
            φ ^ (2 * (a : ℤ) + (t : ℤ)) + φ ^ (t : ℤ) + 3 := by
      linarith
    have hdiv_lt :
        ((φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a)) / (5 * √5) <
          (φ ^ (2 * (c : ℤ) - (t : ℤ)) + φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) +
            φ ^ (2 * (a : ℤ) + (t : ℤ)) + φ ^ (t : ℤ) + 3) / (5 * √5) :=
      div_lt_div_of_pos_right hprod_lt h5s_pos
    have hid_alg :
        (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
          (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (t : ℤ)) *
            (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) + φ ^ (2 * (a : ℤ))) -
          (6 / 5 + 3 / (5 * √5) * φ ^ (t : ℤ) + 9 / (5 * √5)) =
        (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) - 2 / 5 +
          ((1 / 5 : ℝ) * φ ^ (2 * (b : ℤ)) - 2 / 5) +
          ((1 / 5 : ℝ) * φ ^ (2 * (a : ℤ)) - 2 / 5) -
          3 * ((φ ^ (2 * (c : ℤ) - (t : ℤ)) + φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) +
            φ ^ (2 * (a : ℤ) + (t : ℤ)) + φ ^ (t : ℤ) + 3) / (5 * √5)) := by
      have he_c : -(t : ℤ) + 2 * (c : ℤ) = 2 * (c : ℤ) - (t : ℤ) := by ring
      have he_b : (t : ℤ) + (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) =
          2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ) := by ring
      have he_a : (t : ℤ) + 2 * (a : ℤ) = 2 * (a : ℤ) + (t : ℤ) := by ring
      have he_b2 : 2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ) = 2 * (b : ℤ) := by linarith
      have hmul_c : φ ^ (-(t : ℤ)) * φ ^ (2 * (c : ℤ)) = φ ^ (2 * (c : ℤ) - (t : ℤ)) := by
        rw [← zpow_add₀ hne, he_c]
      have hmul_b : φ ^ (t : ℤ) * φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) =
          φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) := by
        rw [← zpow_add₀ hne, he_b]
      have hmul_a : φ ^ (t : ℤ) * φ ^ (2 * (a : ℤ)) = φ ^ (2 * (a : ℤ) + (t : ℤ)) := by
        rw [← zpow_add₀ hne, he_a]
      rw [he_b2]
      calc
        (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
            (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (t : ℤ)) *
              (φ ^ (2 * (b : ℤ)) + φ ^ (2 * (a : ℤ))) -
            (6 / 5 + 3 / (5 * √5) * φ ^ (t : ℤ) + 9 / (5 * √5))
          = (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) + (1 / 5 : ℝ) * φ ^ (2 * (b : ℤ)) +
              (1 / 5 : ℝ) * φ ^ (2 * (a : ℤ)) - 6 / 5 -
              (3 / (5 * √5)) * (φ ^ (-(t : ℤ)) * φ ^ (2 * (c : ℤ)) +
                φ ^ (t : ℤ) * φ ^ (2 * (b : ℤ)) + φ ^ (t : ℤ) * φ ^ (2 * (a : ℤ)) +
                φ ^ (t : ℤ) + 3) := by ring
        _ = _ := by
            rw [hmul_c, ← he_b2, hmul_b, hmul_a]
            ring
    rw [hm_cast, hfib_prod, hid_alg]
    linarith
  have hkar := karamata_convex_gap hAa hab hc
  have hneg_fac := one_sub_three_div_sqrt_five_mul_pow_neg ht
  have hstep2 :
      (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (t : ℤ)) *
          (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ))) ≤
        (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (t : ℤ)) *
          (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) + φ ^ (2 * (a : ℤ))) :=
    mul_le_mul_of_nonpos_left hkar (by linarith)
  have hstep3 :
      karamataLower A t C * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) ≤
        (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
          (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (t : ℤ)) *
            (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ))) -
          (6 / 5 + 3 / (5 * √5) * φ ^ (t : ℤ) + 9 / (5 * √5)) := by
    have he1 : (-2 * (t : ℤ) - 2 * (A : ℤ)) + 2 * (c : ℤ) =
        2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ) := by ring
    have he2 : (2 * (A : ℤ) - 2 * (C : ℤ)) + 2 * (c : ℤ) =
        2 * (A : ℤ) + 2 * ((c : ℤ) - (C : ℤ)) := by ring
    have he3 : (-2 * (C : ℤ)) + 2 * (c : ℤ) = 2 * ((c : ℤ) - (C : ℤ)) := by ring
    have hm1 : φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) * φ ^ (2 * (c : ℤ)) =
        φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) := by
      rw [← zpow_add₀ hne, he1]
    have hm2 : φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) * φ ^ (2 * (c : ℤ)) =
        φ ^ (2 * (A : ℤ) + 2 * ((c : ℤ) - (C : ℤ))) := by
      rw [← zpow_add₀ hne, he2]
    have hm3 : φ ^ (-2 * (C : ℤ)) * φ ^ (2 * (c : ℤ)) =
        φ ^ (2 * ((c : ℤ) - (C : ℤ))) := by
      rw [← zpow_add₀ hne, he3]
    have hpowA : φ ^ (2 * (A : ℤ)) ≤ φ ^ (2 * (A : ℤ) + 2 * ((c : ℤ) - (C : ℤ))) :=
      zpow_le_zpow_goldenRatio (by omega)
    have hpow1 : (1 : ℝ) ≤ φ ^ (2 * ((c : ℤ) - (C : ℤ))) := by
      have h0 : φ ^ (0 : ℤ) ≤ φ ^ (2 * ((c : ℤ) - (C : ℤ))) :=
        zpow_le_zpow_goldenRatio (by omega)
      simpa using h0
    have hφt_pos : 0 < φ ^ (t : ℤ) := zpow_pos goldenRatio_pos _
    have htail_pos : 0 ≤ 6 + (3 / √5) * φ ^ (t : ℤ) + 9 / √5 := by positivity
    have hmulA : (1 - (3 / √5) * φ ^ (t : ℤ)) * φ ^ (2 * (A : ℤ) + 2 * ((c : ℤ) - (C : ℤ))) ≤
        (1 - (3 / √5) * φ ^ (t : ℤ)) * φ ^ (2 * (A : ℤ)) :=
      mul_le_mul_of_nonpos_left hpowA hneg_fac.le
    have hmul1 : (6 + (3 / √5) * φ ^ (t : ℤ) + 9 / √5) * 1 ≤
        (6 + (3 / √5) * φ ^ (t : ℤ) + 9 / √5) * φ ^ (2 * ((c : ℤ) - (C : ℤ))) :=
      mul_le_mul_of_nonneg_left hpow1 htail_pos
    rw [karamataLower_def]
    calc
      (1 - (3 / √5) * φ ^ (-(t : ℤ)) +
          (1 - (3 / √5) * φ ^ (t : ℤ)) *
            (φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ) - 2 * (C : ℤ))) -
          (6 + (3 / √5) * φ ^ (t : ℤ) + 9 / √5) * φ ^ (-2 * (C : ℤ))) *
        ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)))
        = (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
            (1 / 5 : ℝ) * ((1 - (3 / √5) * φ ^ (t : ℤ)) *
              (φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) * φ ^ (2 * (c : ℤ))) +
              (1 - (3 / √5) * φ ^ (t : ℤ)) *
                (φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) * φ ^ (2 * (c : ℤ)))) -
            (1 / 5 : ℝ) * ((6 + (3 / √5) * φ ^ (t : ℤ) + 9 / √5) *
              (φ ^ (-2 * (C : ℤ)) * φ ^ (2 * (c : ℤ)))) := by ring
      _ = (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
            (1 / 5 : ℝ) * ((1 - (3 / √5) * φ ^ (t : ℤ)) *
              φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) +
              (1 - (3 / √5) * φ ^ (t : ℤ)) *
                φ ^ (2 * (A : ℤ) + 2 * ((c : ℤ) - (C : ℤ)))) -
            (1 / 5 : ℝ) * ((6 + (3 / √5) * φ ^ (t : ℤ) + 9 / √5) *
              φ ^ (2 * ((c : ℤ) - (C : ℤ)))) := by rw [hm1, hm2, hm3]
      _ ≤ (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
            (1 / 5 : ℝ) * ((1 - (3 / √5) * φ ^ (t : ℤ)) *
              φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) +
              (1 - (3 / √5) * φ ^ (t : ℤ)) * φ ^ (2 * (A : ℤ))) -
            (1 / 5 : ℝ) * ((6 + (3 / √5) * φ ^ (t : ℤ) + 9 / √5) * 1) := by linarith
      _ = _ := by ring
  linarith

/-- Upper Karamata bound: for `t ≥ 1`, `A ≤ a ≤ b ≤ c = a + b + t`, and `c ≥ C`,
`m(a, b, c) ≤ U_{A, t, C} * (φ^{2c} / 5)`. -/
theorem markoffFibM_le_karamataUpper {A t C a b c : ℕ}
    (ht : 1 ≤ t) (hAa : A ≤ a) (hab : a ≤ b) (hc : c = a + b + t) (hCc : C ≤ c) :
    (markoffFibM a b c : ℝ) ≤ karamataUpper A t C * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hcZ : (c : ℤ) = (a : ℤ) + (b : ℤ) + (t : ℤ) := by exact_mod_cast hc
  have hsq_c := (fib_sq_binet_bounds c).2
  have hsq_b := (fib_sq_binet_bounds b).2
  have hsq_a := (fib_sq_binet_bounds a).2
  have hdiff_c := (fib_diff_bounds c).1
  have hdiff_b := (fib_diff_bounds b).1
  have hdiff_a := (fib_diff_bounds a).1
  have hpos_c : 0 ≤ φ ^ (c : ℤ) - φ ^ (-(c : ℤ)) :=
    sub_nonneg.mpr (zpow_le_zpow_goldenRatio (by omega))
  have hpos_b : 0 ≤ φ ^ (b : ℤ) - φ ^ (-(b : ℤ)) :=
    sub_nonneg.mpr (zpow_le_zpow_goldenRatio (by omega))
  have hpos_a : 0 ≤ φ ^ (a : ℤ) - φ ^ (-(a : ℤ)) :=
    sub_nonneg.mpr (zpow_le_zpow_goldenRatio (by omega))
  have hpos_c' : 0 ≤ φ ^ c - ψ ^ c := hpos_c.trans hdiff_c
  have hpos_b' : 0 ≤ φ ^ b - ψ ^ b := hpos_b.trans hdiff_b
  have hprod_diff :
      (φ ^ (c : ℤ) - φ ^ (-(c : ℤ))) * (φ ^ (b : ℤ) - φ ^ (-(b : ℤ))) *
          (φ ^ (a : ℤ) - φ ^ (-(a : ℤ))) ≤
        (φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a) := by
    have h12 : (φ ^ (c : ℤ) - φ ^ (-(c : ℤ))) * (φ ^ (b : ℤ) - φ ^ (-(b : ℤ))) ≤
        (φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) :=
      mul_le_mul hdiff_c hdiff_b hpos_b hpos_c'
    exact mul_le_mul h12 hdiff_a hpos_a (mul_nonneg hpos_c' hpos_b')
  have hexp_prod :
      (φ ^ (c : ℤ) - φ ^ (-(c : ℤ))) * (φ ^ (b : ℤ) - φ ^ (-(b : ℤ))) *
          (φ ^ (a : ℤ) - φ ^ (-(a : ℤ))) =
        φ ^ (2 * (c : ℤ) - (t : ℤ)) - φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) -
          φ ^ (2 * (a : ℤ) + (t : ℤ)) +
          (φ ^ (t : ℤ) - φ ^ (-(t : ℤ)) + φ ^ (-2 * (a : ℤ) - (t : ℤ)) +
            φ ^ (2 * (a : ℤ) - 2 * (c : ℤ) + (t : ℤ)) - φ ^ (-2 * (c : ℤ) + (t : ℤ))) := by
    have he1 : (c : ℤ) + (b : ℤ) + (a : ℤ) = 2 * (c : ℤ) - (t : ℤ) := by linarith
    have he2 : (c : ℤ) + (b : ℤ) + (-(a : ℤ)) = 2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ) := by
      linarith
    have he3 : (c : ℤ) + (-(b : ℤ)) + (a : ℤ) = 2 * (a : ℤ) + (t : ℤ) := by linarith
    have he4 : (c : ℤ) + (-(b : ℤ)) + (-(a : ℤ)) = (t : ℤ) := by linarith
    have he5 : (-(c : ℤ)) + (b : ℤ) + (a : ℤ) = -(t : ℤ) := by linarith
    have he6 : (-(c : ℤ)) + (b : ℤ) + (-(a : ℤ)) = -2 * (a : ℤ) - (t : ℤ) := by linarith
    have he7 : (-(c : ℤ)) + (-(b : ℤ)) + (a : ℤ) = 2 * (a : ℤ) - 2 * (c : ℤ) + (t : ℤ) := by
      linarith
    have he8 : (-(c : ℤ)) + (-(b : ℤ)) + (-(a : ℤ)) = -2 * (c : ℤ) + (t : ℤ) := by linarith
    calc
      (φ ^ (c : ℤ) - φ ^ (-(c : ℤ))) * (φ ^ (b : ℤ) - φ ^ (-(b : ℤ))) *
          (φ ^ (a : ℤ) - φ ^ (-(a : ℤ)))
        = φ ^ (c : ℤ) * φ ^ (b : ℤ) * φ ^ (a : ℤ) -
            φ ^ (c : ℤ) * φ ^ (b : ℤ) * φ ^ (-(a : ℤ)) -
            φ ^ (c : ℤ) * φ ^ (-(b : ℤ)) * φ ^ (a : ℤ) +
            φ ^ (c : ℤ) * φ ^ (-(b : ℤ)) * φ ^ (-(a : ℤ)) -
            φ ^ (-(c : ℤ)) * φ ^ (b : ℤ) * φ ^ (a : ℤ) +
            φ ^ (-(c : ℤ)) * φ ^ (b : ℤ) * φ ^ (-(a : ℤ)) +
            φ ^ (-(c : ℤ)) * φ ^ (-(b : ℤ)) * φ ^ (a : ℤ) -
            φ ^ (-(c : ℤ)) * φ ^ (-(b : ℤ)) * φ ^ (-(a : ℤ)) := by ring
      _ = φ ^ (2 * (c : ℤ) - (t : ℤ)) - φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) -
            φ ^ (2 * (a : ℤ) + (t : ℤ)) + φ ^ (t : ℤ) - φ ^ (-(t : ℤ)) +
            φ ^ (-2 * (a : ℤ) - (t : ℤ)) + φ ^ (2 * (a : ℤ) - 2 * (c : ℤ) + (t : ℤ)) -
            φ ^ (-2 * (c : ℤ) + (t : ℤ)) := by
          simp only [← zpow_add₀ hne, he1, he2, he3, he4, he5, he6, he7, he8]
      _ = _ := by ring
  have htail_pos :
      0 < φ ^ (t : ℤ) - φ ^ (-(t : ℤ)) + φ ^ (-2 * (a : ℤ) - (t : ℤ)) +
        φ ^ (2 * (a : ℤ) - 2 * (c : ℤ) + (t : ℤ)) - φ ^ (-2 * (c : ℤ) + (t : ℤ)) := by
    have hφ1 : (16 / 10 : ℝ) < φ ^ (1 : ℤ) := by rw [zpow_one]; linarith [goldenRatio_gt]
    have ht_ge : φ ^ (1 : ℤ) ≤ φ ^ (t : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have hinv_lt : φ ^ (-1 : ℤ) < 7 / 10 := by
      rw [zpow_neg_one, goldenRatio_inv_eq]
      linarith only [goldenRatio_lt]
    have h1 : φ ^ (-(t : ℤ)) ≤ φ ^ (-1 : ℤ) := zpow_le_zpow_goldenRatio (by omega)
    have h2 : φ ^ (-2 * (c : ℤ) + (t : ℤ)) ≤ φ ^ (-1 : ℤ) :=
      zpow_le_zpow_goldenRatio (by omega)
    have hp1 : 0 < φ ^ (-2 * (a : ℤ) - (t : ℤ)) := zpow_pos goldenRatio_pos _
    have hp2 : 0 < φ ^ (2 * (a : ℤ) - 2 * (c : ℤ) + (t : ℤ)) := zpow_pos goldenRatio_pos _
    linarith
  have hfib_prod :
      (Nat.fib a : ℝ) * (Nat.fib b : ℝ) * (Nat.fib c : ℝ) =
        ((φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a)) / (5 * √5) := by
    rw [binet_fib a, binet_fib b, binet_fib c]
    have h5 : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    calc
      (φ ^ a - ψ ^ a) / √5 * ((φ ^ b - ψ ^ b) / √5) * ((φ ^ c - ψ ^ c) / √5)
        = ((φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a)) / ((√5 * √5) * √5) := by ring
      _ = ((φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a)) / (5 * √5) := by rw [h5]
  have h5s_pos : (0 : ℝ) < 5 * √5 := by positivity
  have hm_cast : (markoffFibM a b c : ℝ) =
      (Nat.fib a : ℝ) ^ 2 + (Nat.fib b : ℝ) ^ 2 + (Nat.fib c : ℝ) ^ 2 -
        3 * ((Nat.fib a : ℝ) * (Nat.fib b : ℝ) * (Nat.fib c : ℝ)) := by
    rw [markoffFibM_def]
    push_cast
    ring
  have hstep1 :
      (markoffFibM a b c : ℝ) <
        (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
          (1 / 5 : ℝ) * (1 + (3 / √5) * φ ^ (t : ℤ)) *
            (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) + φ ^ (2 * (a : ℤ))) + 9 / 5 := by
    have hprod_gt :
        φ ^ (2 * (c : ℤ) - (t : ℤ)) - φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) -
          φ ^ (2 * (a : ℤ) + (t : ℤ)) <
        (φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a) := by
      linarith
    have hdiv_gt :
        (φ ^ (2 * (c : ℤ) - (t : ℤ)) - φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) -
          φ ^ (2 * (a : ℤ) + (t : ℤ))) / (5 * √5) <
        ((φ ^ c - ψ ^ c) * (φ ^ b - ψ ^ b) * (φ ^ a - ψ ^ a)) / (5 * √5) :=
      div_lt_div_of_pos_right hprod_gt h5s_pos
    have hid_alg :
        (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
          (1 / 5 : ℝ) * (1 + (3 / √5) * φ ^ (t : ℤ)) *
            (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) + φ ^ (2 * (a : ℤ))) + 9 / 5 =
        (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) + 3 / 5 +
          ((1 / 5 : ℝ) * φ ^ (2 * (b : ℤ)) + 3 / 5) +
          ((1 / 5 : ℝ) * φ ^ (2 * (a : ℤ)) + 3 / 5) -
          3 * ((φ ^ (2 * (c : ℤ) - (t : ℤ)) - φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) -
            φ ^ (2 * (a : ℤ) + (t : ℤ))) / (5 * √5)) := by
      have he_c : -(t : ℤ) + 2 * (c : ℤ) = 2 * (c : ℤ) - (t : ℤ) := by ring
      have he_b : (t : ℤ) + (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) =
          2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ) := by ring
      have he_a : (t : ℤ) + 2 * (a : ℤ) = 2 * (a : ℤ) + (t : ℤ) := by ring
      have he_b2 : 2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ) = 2 * (b : ℤ) := by linarith
      have hmul_c : φ ^ (-(t : ℤ)) * φ ^ (2 * (c : ℤ)) = φ ^ (2 * (c : ℤ) - (t : ℤ)) := by
        rw [← zpow_add₀ hne, he_c]
      have hmul_b : φ ^ (t : ℤ) * φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) =
          φ ^ (2 * (c : ℤ) - (t : ℤ) - 2 * (a : ℤ)) := by
        rw [← zpow_add₀ hne, he_b]
      have hmul_a : φ ^ (t : ℤ) * φ ^ (2 * (a : ℤ)) = φ ^ (2 * (a : ℤ) + (t : ℤ)) := by
        rw [← zpow_add₀ hne, he_a]
      rw [he_b2]
      calc
        (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
            (1 / 5 : ℝ) * (1 + (3 / √5) * φ ^ (t : ℤ)) *
              (φ ^ (2 * (b : ℤ)) + φ ^ (2 * (a : ℤ))) + 9 / 5
          = (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) + (1 / 5 : ℝ) * φ ^ (2 * (b : ℤ)) +
              (1 / 5 : ℝ) * φ ^ (2 * (a : ℤ)) + 9 / 5 -
              (3 / (5 * √5)) * (φ ^ (-(t : ℤ)) * φ ^ (2 * (c : ℤ)) -
                φ ^ (t : ℤ) * φ ^ (2 * (b : ℤ)) - φ ^ (t : ℤ) * φ ^ (2 * (a : ℤ))) := by ring
        _ = _ := by
            rw [hmul_c, ← he_b2, hmul_b, hmul_a]
            ring
    rw [hm_cast, hfib_prod, hid_alg]
    linarith
  have hkar := karamata_convex_gap hAa hab hc
  have hφt_pos : 0 < φ ^ (t : ℤ) := zpow_pos goldenRatio_pos _
  have hpos_fac : 0 ≤ (1 / 5 : ℝ) * (1 + (3 / √5) * φ ^ (t : ℤ)) := by positivity
  have hstep2 :
      (1 / 5 : ℝ) * (1 + (3 / √5) * φ ^ (t : ℤ)) *
          (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (a : ℤ)) + φ ^ (2 * (a : ℤ))) ≤
        (1 / 5 : ℝ) * (1 + (3 / √5) * φ ^ (t : ℤ)) *
          (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ))) :=
    mul_le_mul_of_nonneg_left hkar hpos_fac
  have hstep3 :
      (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
          (1 / 5 : ℝ) * (1 + (3 / √5) * φ ^ (t : ℤ)) *
            (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ))) + 9 / 5 ≤
        karamataUpper A t C * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) := by
    have he1 : (-2 * (t : ℤ) - 2 * (A : ℤ)) + 2 * (c : ℤ) =
        2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ) := by ring
    have he2 : (2 * (A : ℤ) - 2 * (C : ℤ)) + 2 * (c : ℤ) =
        2 * (A : ℤ) + 2 * ((c : ℤ) - (C : ℤ)) := by ring
    have he3 : (-2 * (C : ℤ)) + 2 * (c : ℤ) = 2 * ((c : ℤ) - (C : ℤ)) := by ring
    have hm1 : φ ^ (-2 * (t : ℤ) - 2 * (A : ℤ)) * φ ^ (2 * (c : ℤ)) =
        φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) := by
      rw [← zpow_add₀ hne, he1]
    have hm2 : φ ^ (2 * (A : ℤ) - 2 * (C : ℤ)) * φ ^ (2 * (c : ℤ)) =
        φ ^ (2 * (A : ℤ) + 2 * ((c : ℤ) - (C : ℤ))) := by
      rw [← zpow_add₀ hne, he2]
    have hm3 : φ ^ (-2 * (C : ℤ)) * φ ^ (2 * (c : ℤ)) =
        φ ^ (2 * ((c : ℤ) - (C : ℤ))) := by
      rw [← zpow_add₀ hne, he3]
    have hpowA : φ ^ (2 * (A : ℤ)) ≤ φ ^ (2 * (A : ℤ) + 2 * ((c : ℤ) - (C : ℤ))) :=
      zpow_le_zpow_goldenRatio (by omega)
    have hpow1 : (1 : ℝ) ≤ φ ^ (2 * ((c : ℤ) - (C : ℤ))) := by
      have h0 : φ ^ (0 : ℤ) ≤ φ ^ (2 * ((c : ℤ) - (C : ℤ))) :=
        zpow_le_zpow_goldenRatio (by omega)
      simpa using h0
    have hmulA : (1 + (3 / √5) * φ ^ (t : ℤ)) * φ ^ (2 * (A : ℤ)) ≤
        (1 + (3 / √5) * φ ^ (t : ℤ)) * φ ^ (2 * (A : ℤ) + 2 * ((c : ℤ) - (C : ℤ))) :=
      mul_le_mul_of_nonneg_left hpowA (by positivity)
    rw [karamataUpper_def]
    calc
      (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
          (1 / 5 : ℝ) * (1 + (3 / √5) * φ ^ (t : ℤ)) *
            (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) + φ ^ (2 * (A : ℤ))) + 9 / 5
        ≤ (1 / 5 : ℝ) * (1 - (3 / √5) * φ ^ (-(t : ℤ))) * φ ^ (2 * (c : ℤ)) +
            (1 / 5 : ℝ) * (1 + (3 / √5) * φ ^ (t : ℤ)) *
              (φ ^ (2 * (c : ℤ) - 2 * (t : ℤ) - 2 * (A : ℤ)) +
                φ ^ (2 * (A : ℤ) + 2 * ((c : ℤ) - (C : ℤ)))) +
            (9 / 5 : ℝ) * φ ^ (2 * ((c : ℤ) - (C : ℤ))) := by linarith
      _ = _ := by
          rw [← hm1, ← hm2, ← hm3]
          ring
  linarith

/-- For `c ≥ 2`, `m(2, 2, c) < φ^{2c} / 5`. -/
theorem markoffFibM_two_two_lt_fifth_pow {c : ℕ} (hc : 2 ≤ c) :
    (markoffFibM 2 2 c : ℝ) < (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) := by
  have hsq := (fib_sq_binet_bounds c).2
  have hfc : (1 : ℝ) ≤ (Nat.fib c : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hm : (markoffFibM 2 2 c : ℝ) = (Nat.fib c : ℝ) ^ 2 - 3 * (Nat.fib c : ℝ) + 2 := by
    rw [markoffFibM_def]
    have hfib2 : (Nat.fib 2 : ℤ) = 1 := rfl
    rw [hfib2]
    push_cast
    ring
  linarith

/-! ### Initial index-gap reductions (`a ≥ 4`, `c' = c - 1`) -/

private lemma karamataLower_4_1_9_gt : φ ^ (-4 : ℤ) < karamataLower 4 1 9 := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  rw [karamataLower_def]
  have hp1 : φ ^ (1 : ℤ) * φ ^ (-2 * (1 : ℤ) - 2 * (4 : ℤ)) = φ ^ (-9 : ℤ) := by
    rw [← zpow_add₀ hne]; norm_num
  have hp2 : φ ^ (1 : ℤ) * φ ^ (2 * (4 : ℤ) - 2 * (9 : ℤ)) = φ ^ (-9 : ℤ) := by
    rw [← zpow_add₀ hne]; norm_num
  have hp3 : φ ^ (1 : ℤ) * φ ^ (-2 * (9 : ℤ)) = φ ^ (-17 : ℤ) := by
    rw [← zpow_add₀ hne]; norm_num
  have h1 : (3 / √5) * φ ^ (1 : ℤ) * φ ^ (-2 * (1 : ℤ) - 2 * (4 : ℤ)) =
      3 * ((1 / √5) * φ ^ (-9 : ℤ)) := by
    calc
      (3 / √5) * φ ^ (1 : ℤ) * φ ^ (-2 * (1 : ℤ) - 2 * (4 : ℤ))
          = 3 * ((1 / √5) * (φ ^ (1 : ℤ) * φ ^ (-2 * (1 : ℤ) - 2 * (4 : ℤ)))) := by ring
      _ = 3 * ((1 / √5) * φ ^ (-9 : ℤ)) := by rw [hp1]
  have h2 : (3 / √5) * φ ^ (1 : ℤ) * φ ^ (2 * (4 : ℤ) - 2 * (9 : ℤ)) =
      3 * ((1 / √5) * φ ^ (-9 : ℤ)) := by
    calc
      (3 / √5) * φ ^ (1 : ℤ) * φ ^ (2 * (4 : ℤ) - 2 * (9 : ℤ))
          = 3 * ((1 / √5) * (φ ^ (1 : ℤ) * φ ^ (2 * (4 : ℤ) - 2 * (9 : ℤ)))) := by ring
      _ = 3 * ((1 / √5) * φ ^ (-9 : ℤ)) := by rw [hp2]
  have h3 : (3 / √5) * φ ^ (1 : ℤ) * φ ^ (-2 * (9 : ℤ)) =
      3 * ((1 / √5) * φ ^ (-17 : ℤ)) := by
    calc
      (3 / √5) * φ ^ (1 : ℤ) * φ ^ (-2 * (9 : ℤ))
          = 3 * ((1 / √5) * (φ ^ (1 : ℤ) * φ ^ (-2 * (9 : ℤ)))) := by ring
      _ = 3 * ((1 / √5) * φ ^ (-17 : ℤ)) := by rw [hp3]
  have hexp :
      1 - (3 / √5) * φ ^ (-(1 : ℤ)) +
          (1 - (3 / √5) * φ ^ (1 : ℤ)) *
            (φ ^ (-2 * (1 : ℤ) - 2 * (4 : ℤ)) + φ ^ (2 * (4 : ℤ) - 2 * (9 : ℤ))) -
          (6 + (3 / √5) * φ ^ (1 : ℤ) + 9 / √5) * φ ^ (-2 * (9 : ℤ)) =
        1 - 3 * ((1 / √5) * φ ^ (-1 : ℤ)) + 2 * φ ^ (-10 : ℤ) -
          6 * ((1 / √5) * φ ^ (-9 : ℤ)) - 6 * φ ^ (-18 : ℤ) -
          3 * ((1 / √5) * φ ^ (-17 : ℤ)) - 9 * ((1 / √5) * φ ^ (-18 : ℤ)) := by
    calc
      1 - (3 / √5) * φ ^ (-(1 : ℤ)) +
          (1 - (3 / √5) * φ ^ (1 : ℤ)) *
            (φ ^ (-2 * (1 : ℤ) - 2 * (4 : ℤ)) + φ ^ (2 * (4 : ℤ) - 2 * (9 : ℤ))) -
          (6 + (3 / √5) * φ ^ (1 : ℤ) + 9 / √5) * φ ^ (-2 * (9 : ℤ))
        = 1 - 3 * ((1 / √5) * φ ^ (-(1 : ℤ))) +
            φ ^ (-2 * (1 : ℤ) - 2 * (4 : ℤ)) + φ ^ (2 * (4 : ℤ) - 2 * (9 : ℤ)) -
            (3 / √5) * φ ^ (1 : ℤ) * φ ^ (-2 * (1 : ℤ) - 2 * (4 : ℤ)) -
            (3 / √5) * φ ^ (1 : ℤ) * φ ^ (2 * (4 : ℤ) - 2 * (9 : ℤ)) -
            6 * φ ^ (-2 * (9 : ℤ)) - (3 / √5) * φ ^ (1 : ℤ) * φ ^ (-2 * (9 : ℤ)) -
            9 * ((1 / √5) * φ ^ (-2 * (9 : ℤ))) := by ring
      _ = _ := by
          rw [h1, h2, h3]
          have ha1 : (-2 * (1 : ℤ) - 2 * (4 : ℤ)) = -10 := by norm_num
          have ha2 : (2 * (4 : ℤ) - 2 * (9 : ℤ)) = -10 := by norm_num
          have ha3 : (-2 * (9 : ℤ)) = -18 := by norm_num
          rw [ha1, ha2, ha3]
          ring
  simp only [Nat.cast_one, Nat.cast_ofNat]
  rw [hexp, inv_sqrt_five_mul_goldenRatio_zpow (-1), inv_sqrt_five_mul_goldenRatio_zpow (-9),
    inv_sqrt_five_mul_goldenRatio_zpow (-17), inv_sqrt_five_mul_goldenRatio_zpow (-18),
    goldenRatio_zpow (-4), goldenRatio_zpow (-10), goldenRatio_zpow (-18)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt, goldenRatio_lt]

/-- For two ordered minimal Markoff--Fibonacci $m$-triples (`m > 0`) with `c' ≤ c`, `a ≥ 4`,
and `c ≥ 9`, either `c' = c` or `c' = c - 1`. -/
theorem c_eq_or_sub_one_of_four_le {m a b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' ≤ c) (ha4 : 4 ≤ a) (hc9 : 9 ≤ c) :
    c' = c ∨ c' = c - 1 := by
  have h1_copy := h1
  obtain ⟨⟨hm, ha, hab, hbc, heq1⟩, _⟩ := h1
  obtain ⟨⟨_, ha', hab', hbc', heq2⟩, _⟩ := h2
  have hmin1 := (isMinimalMarkoffFibIndices_cases_iff hm ha hab hbc).mp h1_copy
  have habc : a + b + 1 ≤ c := by
    rcases hmin1.2 with h | ⟨rfl, _, _⟩
    · exact h
    · omega
  have hborder : markoffFibM a (c - a - 1) c ≤ markoffFibM a b c :=
    markoffFibM_ge_border ha hab habc
  have hkar : karamataLower 4 1 9 * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) ≤
      (markoffFibM a (c - a - 1) c : ℝ) :=
    karamataLower_le_markoffFibM le_rfl ha4 (by omega) (by omega) hc9
  have hlow := karamataLower_4_1_9_gt
  have hpos_pow : 0 < (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) := by
    have : 0 < φ ^ (2 * (c : ℤ)) := zpow_pos goldenRatio_pos _
    positivity
  have hlt1 : φ ^ (-4 : ℤ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) < (m : ℝ) := by
    have hmul : φ ^ (-4 : ℤ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) <
        karamataLower 4 1 9 * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) :=
      mul_lt_mul_of_pos_right hlow hpos_pow
    have hle_m : (markoffFibM a (c - a - 1) c : ℝ) ≤ (m : ℝ) := by
      have : markoffFibM a (c - a - 1) c ≤ (m : ℤ) := heq1 ▸ hborder
      exact_mod_cast this
    linarith
  have hlt2 : (m : ℝ) < (1 / 5 : ℝ) * φ ^ (2 * (c' : ℤ)) := by
    have hle_22 : markoffFibM a' b' c' ≤ markoffFibM 2 2 c' :=
      markoffFibM_le_two_two ha' hab' hbc'
    have hle_m : (m : ℝ) ≤ (markoffFibM 2 2 c' : ℝ) := by
      have : (m : ℤ) ≤ markoffFibM 2 2 c' := heq2 ▸ hle_22
      exact_mod_cast this
    exact hle_m.trans_lt (markoffFibM_two_two_lt_fifth_pow (ha'.trans (hab'.trans hbc')))
  have hpow_lt : φ ^ (2 * (c : ℤ) - 4) < φ ^ (2 * (c' : ℤ)) := by
    have heq : φ ^ (-4 : ℤ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) =
        (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ) - 4) := by
      have : φ ^ (-4 : ℤ) * φ ^ (2 * (c : ℤ)) = φ ^ (2 * (c : ℤ) - 4) := by
        rw [← zpow_add₀ Real.goldenRatio_ne_zero]
        ring_nf
      linarith
    rw [heq] at hlt1
    linarith
  have hexp_lt : 2 * (c : ℤ) - 4 < 2 * (c' : ℤ) := by
    by_contra hle
    push Not at hle
    exact (zpow_le_zpow_goldenRatio hle).not_gt hpow_lt
  omega

private lemma karamataLower_2_2_7_gt : φ ^ (-2 : ℤ) < karamataLower 2 2 7 := by
  have hne : φ ≠ 0 := Real.goldenRatio_ne_zero
  rw [karamataLower_def]
  have hp1 : φ ^ (2 : ℤ) * φ ^ (-2 * (2 : ℤ) - 2 * (2 : ℤ)) = φ ^ (-6 : ℤ) := by
    rw [← zpow_add₀ hne]; norm_num
  have hp2 : φ ^ (2 : ℤ) * φ ^ (2 * (2 : ℤ) - 2 * (7 : ℤ)) = φ ^ (-8 : ℤ) := by
    rw [← zpow_add₀ hne]; norm_num
  have hp3 : φ ^ (2 : ℤ) * φ ^ (-2 * (7 : ℤ)) = φ ^ (-12 : ℤ) := by
    rw [← zpow_add₀ hne]; norm_num
  have h1 : (3 / √5) * φ ^ (2 : ℤ) * φ ^ (-2 * (2 : ℤ) - 2 * (2 : ℤ)) =
      3 * ((1 / √5) * φ ^ (-6 : ℤ)) := by
    calc
      (3 / √5) * φ ^ (2 : ℤ) * φ ^ (-2 * (2 : ℤ) - 2 * (2 : ℤ))
          = 3 * ((1 / √5) * (φ ^ (2 : ℤ) * φ ^ (-2 * (2 : ℤ) - 2 * (2 : ℤ)))) := by ring
      _ = 3 * ((1 / √5) * φ ^ (-6 : ℤ)) := by rw [hp1]
  have h2 : (3 / √5) * φ ^ (2 : ℤ) * φ ^ (2 * (2 : ℤ) - 2 * (7 : ℤ)) =
      3 * ((1 / √5) * φ ^ (-8 : ℤ)) := by
    calc
      (3 / √5) * φ ^ (2 : ℤ) * φ ^ (2 * (2 : ℤ) - 2 * (7 : ℤ))
          = 3 * ((1 / √5) * (φ ^ (2 : ℤ) * φ ^ (2 * (2 : ℤ) - 2 * (7 : ℤ)))) := by ring
      _ = 3 * ((1 / √5) * φ ^ (-8 : ℤ)) := by rw [hp2]
  have h3 : (3 / √5) * φ ^ (2 : ℤ) * φ ^ (-2 * (7 : ℤ)) =
      3 * ((1 / √5) * φ ^ (-12 : ℤ)) := by
    calc
      (3 / √5) * φ ^ (2 : ℤ) * φ ^ (-2 * (7 : ℤ))
          = 3 * ((1 / √5) * (φ ^ (2 : ℤ) * φ ^ (-2 * (7 : ℤ)))) := by ring
      _ = 3 * ((1 / √5) * φ ^ (-12 : ℤ)) := by rw [hp3]
  have hexp :
      1 - (3 / √5) * φ ^ (-(2 : ℤ)) +
          (1 - (3 / √5) * φ ^ (2 : ℤ)) *
            (φ ^ (-2 * (2 : ℤ) - 2 * (2 : ℤ)) + φ ^ (2 * (2 : ℤ) - 2 * (7 : ℤ))) -
          (6 + (3 / √5) * φ ^ (2 : ℤ) + 9 / √5) * φ ^ (-2 * (7 : ℤ)) =
        1 - 3 * ((1 / √5) * φ ^ (-2 : ℤ)) + φ ^ (-8 : ℤ) + φ ^ (-10 : ℤ) -
          3 * ((1 / √5) * φ ^ (-6 : ℤ)) - 3 * ((1 / √5) * φ ^ (-8 : ℤ)) -
          6 * φ ^ (-14 : ℤ) - 3 * ((1 / √5) * φ ^ (-12 : ℤ)) -
          9 * ((1 / √5) * φ ^ (-14 : ℤ)) := by
    calc
      1 - (3 / √5) * φ ^ (-(2 : ℤ)) +
          (1 - (3 / √5) * φ ^ (2 : ℤ)) *
            (φ ^ (-2 * (2 : ℤ) - 2 * (2 : ℤ)) + φ ^ (2 * (2 : ℤ) - 2 * (7 : ℤ))) -
          (6 + (3 / √5) * φ ^ (2 : ℤ) + 9 / √5) * φ ^ (-2 * (7 : ℤ))
        = 1 - 3 * ((1 / √5) * φ ^ (-(2 : ℤ))) +
            φ ^ (-2 * (2 : ℤ) - 2 * (2 : ℤ)) + φ ^ (2 * (2 : ℤ) - 2 * (7 : ℤ)) -
            (3 / √5) * φ ^ (2 : ℤ) * φ ^ (-2 * (2 : ℤ) - 2 * (2 : ℤ)) -
            (3 / √5) * φ ^ (2 : ℤ) * φ ^ (2 * (2 : ℤ) - 2 * (7 : ℤ)) -
            6 * φ ^ (-2 * (7 : ℤ)) - (3 / √5) * φ ^ (2 : ℤ) * φ ^ (-2 * (7 : ℤ)) -
            9 * ((1 / √5) * φ ^ (-2 * (7 : ℤ))) := by ring
      _ = _ := by
          rw [h1, h2, h3]
          have ha1 : (-2 * (2 : ℤ) - 2 * (2 : ℤ)) = -8 := by norm_num
          have ha2 : (2 * (2 : ℤ) - 2 * (7 : ℤ)) = -10 := by norm_num
          have ha3 : (-2 * (7 : ℤ)) = -14 := by norm_num
          rw [ha1, ha2, ha3]
  simp only [Nat.cast_ofNat]
  rw [hexp, inv_sqrt_five_mul_goldenRatio_zpow (-2),
    inv_sqrt_five_mul_goldenRatio_zpow (-6), inv_sqrt_five_mul_goldenRatio_zpow (-8),
    inv_sqrt_five_mul_goldenRatio_zpow (-12), inv_sqrt_five_mul_goldenRatio_zpow (-14),
    goldenRatio_zpow (-2), goldenRatio_zpow (-8), goldenRatio_zpow (-10),
    goldenRatio_zpow (-14)]
  norm_num [Int.fib, Int.even_iff]
  linarith [goldenRatio_gt, goldenRatio_lt]

/-- For two ordered minimal Markoff--Fibonacci $m$-triples (`m > 0`) with `c' = c - 1` and
`c ≥ 7`, we have `a + b = c - 1`. -/
theorem add_eq_sub_one_of_c_eq_sub_one {m a b c a' b' c' : ℕ}
    (h1 : IsMinimalMarkoffFibIndices m a b c) (h2 : IsMinimalMarkoffFibIndices m a' b' c')
    (hcc' : c' = c - 1) (hc7 : 7 ≤ c) :
    a + b = c - 1 := by
  have h1_copy := h1
  obtain ⟨⟨hm, ha, hab, hbc, heq1⟩, _⟩ := h1
  obtain ⟨⟨_, ha', hab', hbc', heq2⟩, _⟩ := h2
  have hmin1 := (isMinimalMarkoffFibIndices_cases_iff hm ha hab hbc).mp h1_copy
  have habc : a + b + 1 ≤ c := by
    rcases hmin1.2 with h | ⟨_, _, rfl⟩
    · exact h
    · omega
  by_contra hne
  have habc2 : a + b + 2 ≤ c := by omega
  have hborder : markoffFibM a (c - a - 2) c ≤ markoffFibM a b c :=
    markoffFibM_ge_border ha hab habc2
  have hkar : karamataLower 2 2 7 * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) ≤
      (markoffFibM a (c - a - 2) c : ℝ) :=
    karamataLower_le_markoffFibM (by omega) ha (by omega) (by omega) hc7
  have hlow := karamataLower_2_2_7_gt
  have hpos_pow : 0 < (1 / 5 : ℝ) * φ ^ (2 * (c : ℤ)) := by
    have : 0 < φ ^ (2 * (c : ℤ)) := zpow_pos goldenRatio_pos _
    positivity
  have hlt1 : φ ^ (-2 : ℤ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) < (m : ℝ) := by
    have hmul : φ ^ (-2 : ℤ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) <
        karamataLower 2 2 7 * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) :=
      mul_lt_mul_of_pos_right hlow hpos_pow
    have hle_m : (markoffFibM a (c - a - 2) c : ℝ) ≤ (m : ℝ) := by
      have : markoffFibM a (c - a - 2) c ≤ (m : ℤ) := heq1 ▸ hborder
      exact_mod_cast this
    linarith
  have hlt2 : (m : ℝ) < (1 / 5 : ℝ) * φ ^ (2 * (c' : ℤ)) := by
    have hle_22 : markoffFibM a' b' c' ≤ markoffFibM 2 2 c' :=
      markoffFibM_le_two_two ha' hab' hbc'
    have hle_m : (m : ℝ) ≤ (markoffFibM 2 2 c' : ℝ) := by
      have : (m : ℤ) ≤ markoffFibM 2 2 c' := heq2 ▸ hle_22
      exact_mod_cast this
    exact hle_m.trans_lt (markoffFibM_two_two_lt_fifth_pow (ha'.trans (hab'.trans hbc')))
  have heq_pow : φ ^ (-2 : ℤ) * ((1 / 5 : ℝ) * φ ^ (2 * (c : ℤ))) =
      (1 / 5 : ℝ) * φ ^ (2 * (c' : ℤ)) := by
    have hc'Z : (c' : ℤ) = (c : ℤ) - 1 := by omega
    have : φ ^ (-2 : ℤ) * φ ^ (2 * (c : ℤ)) = φ ^ (2 * (c' : ℤ)) := by
      rw [← zpow_add₀ Real.goldenRatio_ne_zero, hc'Z]
      ring_nf
    linarith
  linarith

end Papers.arxiv_2405_08509
