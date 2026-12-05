module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2412_11319.Defs

import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Arbitrarily Long Blocks of Zeros and Infinitude of Meta-Fibonacci Ratio Sets

This module formalizes the first part of Section 6 of Miska, Sobolewski, and Ulas
(`arXiv:2412.11319v2`), analyzing the consecutive quotient sets `𝒱(f)` of binary-shifted
meta-Fibonacci sequences `f(n) = a * f(n - u_n - 1) + b * f(n - u_n - 2)` when the shift sequence
`u` contains arbitrarily long blocks of zeros.

When a reset prefix `(0, 1)` at `n₀ ≥ 2` is followed by `0^{d - 1}` (`u_{n₀ + j} = 0` for
`2 ≤ j ≤ d`), `f(n₀ + j)` factors over any commutative ring as `f(n₀) * g(j)`, where `g` is the
unshifted binary recurrence `metaFibBaseSeq a b` (`g(0) = g(1) = 1`,
`g(n + 2) = a * g(n + 1) + b * g(n)`). Consequently:
* if `(0, 1, 0^{d - 1})` occurs for every `d` with `f(n_d) ≠ 0` infinitely often, then
  `𝒱(g) ⊆ 𝒱(f)`, and for nondegenerate integer parameters (`a ≠ 0`, `b ≠ 0`, `a + b ≠ 1`,
  `b ∉ {-a^2, -a^2 / 2, -a^2 / 3}`) both `𝒱(g)` and `𝒱(f)` are infinite;
* for the characteristic sequence `powTwoIndicator` of powers of `2`, every consecutive quotient
  at `n ≥ 4` reduces explicitly to a consecutive quotient of `g`, and at `(a, b) = (2, 0)` its
  ratio set collapses to `{1, 2}`;
* under the weaker pattern of pure zero blocks `0^{d + 1}` (`u_{n_d + j} = 0` for `0 ≤ j ≤ d`)
  with `f(n_d - 1) * f(n_d - 2) ≠ 0` infinitely often, `𝒱(f)` is infinite whenever `a ≠ 0`,
  `b ∉ {-a^2, -a^2 / 2, -a^2 / 3}`, and `a^2 + 4 * b` is not an integer square.

## Main declarations

* `metaFib_add_eq_mul_metaFibBaseSeq`, `metaFib_add_ne_zero_iff`,
  `metaFib_div_eq_metaFibBaseSeq_div`, `projRatioSeq_metaFib_add_eq`, `metaFibRatRatio_add_eq`:
  multiplicative factorization and consecutive quotient identities (over commutative rings, `ℚ`,
  `OnePoint ℝ`, and `ℚ(a, b)`) along `(0, 1, 0, ..., 0)` blocks.
* `seqRatioSet_metaFibBaseSeq_subset`, `realSeqRatioSet_metaFibBaseSeq_subset`: inclusion
  `𝒱(g) ⊆ 𝒱(f)` under arbitrarily long `(0, 1, 0^{d - 1})` blocks with infinitely many nonzero
  block starts.
* `infinite_seqRatioSet_metaFibBaseSeq`, `infinite_seqRatioSet_metaFib_of_zero_one_zero_blocks`:
  infinitude of `𝒱(g)` and `𝒱(f)` for `a ≠ 0`, `b ≠ 0`, `a + b ≠ 1`, and
  `b ∉ {-a^2, -a^2 / 2, -a^2 / 3}`.
* `powTwoIndicator`, `metaFibRatRatio_powTwoIndicator`, `metaFib_powTwoIndicator_div_eq`,
  `projRatioSeq_metaFib_powTwoIndicator_eq`: characteristic sequence of powers of `2` and its
  closed-form consecutive ratio reduction for `n ≥ 4`.
* `seqRatioSet_metaFib_two_zero_powTwoIndicator`, `counterexample_main3_b_eq_zero`: evaluation
  `𝒱(f) = {1, 2}` at `(a, b) = (2, 0)` for `u = powTwoIndicator`, showing sharpness of `b ≠ 0`.
* `infinite_seqRatioSet_metaFib_of_zero_blocks`: infinitude of `𝒱(f)` from arbitrarily long pure
  zero blocks when `a^2 + 4 * b` is not a square in `ℤ`.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`, Section 6
  `\label{sec:general}`, lines 411–488):
  * Proposition 6.1 `\label{01000}`: `metaFib_add_eq_mul_metaFibBaseSeq`,
    `metaFib_add_ne_zero_iff`, `metaFib_div_eq_metaFibBaseSeq_div`,
    `projRatioSeq_metaFib_add_eq`, `metaFibRatRatio_add_eq`.
  * Theorem 6.2 `\label{main3}`: `seqRatioSet_metaFibBaseSeq_subset`,
    `realSeqRatioSet_metaFibBaseSeq_subset`, `infinite_seqRatioSet_metaFibBaseSeq`,
    `infinite_seqRatioSet_metaFib_of_zero_one_zero_blocks`, `counterexample_main3_b_eq_zero`.
  * Example 6.3 `\label{counterex}`: `powTwoIndicator`, `metaFibRatRatio_powTwoIndicator`,
    `metaFib_powTwoIndicator_div_eq`, `projRatioSeq_metaFib_powTwoIndicator_eq`.
  * Theorem 6.4 `\label{000}`: `infinite_seqRatioSet_metaFib_of_zero_blocks`.

## Formalization notes

* Statement discrepancy in `arXiv:2412.11319v2`, Section 6, Theorem 6.2 (`\label{main3}`,
  lines 437–460): the inclusion `𝒱(g) ⊆ 𝒱(f)` holds as stated, whereas the second assertion (that
  `𝒱(f)` is infinite when `a ≠ 0`, `a + b ≠ 1`, and `b ∉ {-a^2, -a^2 / 2, -a^2 / 3}`) implicitly
  requires `b ≠ 0` so that the characteristic polynomial `X^2 - a X - b` has no zero root. When
  `b = 0` and `a = 2`, the powers-of-two indicator sequence `powTwoIndicator` satisfies all stated
  assumptions with `n_d = 2^{d + 2} - 1` and `f(n_d) ≥ 1`, yet `𝒱(f) = {1, 2}` has cardinality `2`
  (`counterexample_main3_b_eq_zero`). Adding `b ≠ 0` yields the intended infinitude result
  (`infinite_seqRatioSet_metaFibBaseSeq`, `infinite_seqRatioSet_metaFib_of_zero_one_zero_blocks`).
* In `v2` Example 6.3 (`\label{counterex}`, line 463), `n_d = 2^d - 1` (`d ∈ ℕ_+`) gives
  `n_1 = 1 < 2` with `u_1 = 1 ≠ 0` at `d = 1`, whereas `n_d = 2^{d + 2} - 1` (`d ∈ ℕ`) satisfies
  all hypotheses (`powTwoIndicator_nseq_block`).
-/

public section

open scoped OnePoint

namespace Papers.arxiv_2412_11319

/-! ### 1. Factorization and consecutive quotients along `(0, 1, 0, ..., 0)` blocks -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Along a block `(u_{n₀}, u_{n₀+1}, u_{n₀+2}, ..., u_{n₀+d}) = (0, 1, 0, ..., 0)` starting at
`n₀ ≥ 2`, `metaFib a b u (n₀ + j)` factors as `metaFib a b u n₀ * metaFibBaseSeq a b j` for every
`j ≤ d`. -/
theorem metaFib_add_eq_mul_metaFibBaseSeq (a b : R) (u : ℕ → Fin 2) {n₀ d : ℕ}
    (hn₀ : 2 ≤ n₀) (hu0 : u n₀ = 0) (hu1 : u (n₀ + 1) = 1)
    (huz : ∀ j ∈ Set.Icc 2 d, u (n₀ + j) = 0) {j : ℕ} (hj : j ≤ d) :
    metaFib a b u (n₀ + j) = metaFib a b u n₀ * metaFibBaseSeq a b j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [metaFib_succ_eq_of_zero_one a b u hn₀ hu0 hu1, metaFibBaseSeq_one, mul_one]
  | more m ih0 ih1 =>
    rw [metaFib_of_eq_zero a b u (by omega) (huz (m + 2) ⟨by omega, hj⟩),
      show n₀ + (m + 2) - 1 = n₀ + (m + 1) by omega, show n₀ + (m + 2) - 2 = n₀ + m by omega,
      ih1 (by omega), ih0 (by omega), metaFibBaseSeq_add_two]
    ring

end CommRing

/-- Along a `(0, 1, 0, ..., 0)` block starting at `n₀ ≥ 2` with `metaFib a b u n₀ ≠ 0`,
nonvanishing of `metaFib a b u (n₀ + j)` is equivalent to nonvanishing of `metaFibBaseSeq a b j`
for every `j ≤ d`. -/
theorem metaFib_add_ne_zero_iff (a b : ℤ) (u : ℕ → Fin 2) {n₀ d : ℕ}
    (hn₀ : 2 ≤ n₀) (hu0 : u n₀ = 0) (hu1 : u (n₀ + 1) = 1)
    (huz : ∀ j ∈ Set.Icc 2 d, u (n₀ + j) = 0) (hfn₀ : metaFib a b u n₀ ≠ 0)
    {j : ℕ} (hj : j ≤ d) :
    metaFib a b u (n₀ + j) ≠ 0 ↔ metaFibBaseSeq a b j ≠ 0 := by
  rw [metaFib_add_eq_mul_metaFibBaseSeq a b u hn₀ hu0 hu1 huz hj, mul_ne_zero_iff,
    and_iff_right hfn₀]

/-- Along a `(0, 1, 0, ..., 0)` block starting at `n₀ ≥ 2` with `metaFib a b u n₀ ≠ 0`, the
consecutive rational quotients of `metaFib a b u` at `n₀ + j` coincide with those of
`metaFibBaseSeq a b` at `j` for every `j < d`. -/
theorem metaFib_div_eq_metaFibBaseSeq_div (a b : ℤ) (u : ℕ → Fin 2) {n₀ d : ℕ}
    (hn₀ : 2 ≤ n₀) (hu0 : u n₀ = 0) (hu1 : u (n₀ + 1) = 1)
    (huz : ∀ j ∈ Set.Icc 2 d, u (n₀ + j) = 0) (hfn₀ : metaFib a b u n₀ ≠ 0)
    {j : ℕ} (hj : j < d) :
    ((metaFib a b u (n₀ + j + 1) : ℤ) : ℚ) / ((metaFib a b u (n₀ + j) : ℤ) : ℚ) =
      ((metaFibBaseSeq a b (j + 1) : ℤ) : ℚ) / ((metaFibBaseSeq a b j : ℤ) : ℚ) := by
  rw [Nat.add_assoc,
    metaFib_add_eq_mul_metaFibBaseSeq a b u hn₀ hu0 hu1 huz (show j + 1 ≤ d by omega),
    metaFib_add_eq_mul_metaFibBaseSeq a b u hn₀ hu0 hu1 huz hj.le]
  push_cast
  exact mul_div_mul_left _ _ (Int.cast_ne_zero.mpr hfn₀)

/-- Projective consecutive ratio identity in `OnePoint ℝ` along a `(0, 1, 0, ..., 0)` block
starting at `n₀ ≥ 2` with `metaFib a b u n₀ ≠ 0`, valid for every `j < d` regardless of whether
`metaFibBaseSeq a b j` vanishes. -/
theorem projRatioSeq_metaFib_add_eq (a b : ℤ) (u : ℕ → Fin 2) {n₀ d : ℕ}
    (hn₀ : 2 ≤ n₀) (hu0 : u n₀ = 0) (hu1 : u (n₀ + 1) = 1)
    (huz : ∀ j ∈ Set.Icc 2 d, u (n₀ + j) = 0) (hfn₀ : metaFib a b u n₀ ≠ 0)
    {j : ℕ} (hj : j < d) :
    projRatioSeq (metaFib a b u) (n₀ + j) = projRatioSeq (metaFibBaseSeq a b) j := by
  have hne0 := metaFib_add_ne_zero_iff a b u hn₀ hu0 hu1 huz hfn₀ hj.le
  have hne1 := metaFib_add_ne_zero_iff a b u hn₀ hu0 hu1 huz hfn₀ (show j + 1 ≤ d by omega)
  have h0_iff : metaFib a b u (n₀ + j) = 0 ↔ metaFibBaseSeq a b j = 0 := not_iff_not.mp hne0
  have h1_iff : metaFib a b u (n₀ + j + 1) = 0 ↔ metaFibBaseSeq a b (j + 1) = 0 := by
    simpa only [Nat.add_assoc] using not_iff_not.mp hne1
  rw [projRatioSeq_def, projRatioSeq_def]
  by_cases hg0 : metaFibBaseSeq a b j = 0
  · simp only [h0_iff.mpr hg0, hg0, ↓reduceIte, h1_iff]
  · simp only [hne0.mpr hg0, hg0, ↓reduceIte]
    congr 1
    rw [Nat.add_assoc,
      metaFib_add_eq_mul_metaFibBaseSeq a b u hn₀ hu0 hu1 huz (show j + 1 ≤ d by omega),
      metaFib_add_eq_mul_metaFibBaseSeq a b u hn₀ hu0 hu1 huz hj.le]
    push_cast
    exact mul_div_mul_left _ _ (Int.cast_ne_zero.mpr hfn₀)

/-- Universal rational-function consecutive ratio identity in `ℚ(a, b)` along a
`(0, 1, 0, ..., 0)` block starting at `n₀ ≥ 2`. -/
theorem metaFibRatRatio_add_eq (u : ℕ → Fin 2) {n₀ d : ℕ}
    (hn₀ : 2 ≤ n₀) (hu0 : u n₀ = 0) (hu1 : u (n₀ + 1) = 1)
    (huz : ∀ j ∈ Set.Icc 2 d, u (n₀ + j) = 0) {j : ℕ} (hj : j < d) :
    metaFibRatRatio u (n₀ + j) =
      metaFibRat (fun _ ↦ 0) (j + 1) / metaFibRat (fun _ ↦ 0) j := by
  have hfn₀ : metaFib paramA paramB u n₀ ≠ 0 := by
    rw [← metaFibRat_def]
    exact metaFibRat_ne_zero u n₀
  rw [metaFibRatRatio_def, metaFibRat_def, Nat.add_assoc,
    metaFib_add_eq_mul_metaFibBaseSeq paramA paramB u hn₀ hu0 hu1 huz (show j + 1 ≤ d by omega),
    metaFib_add_eq_mul_metaFibBaseSeq paramA paramB u hn₀ hu0 hu1 huz hj.le,
    ← metaFib_const_zero paramA paramB (j + 1), ← metaFib_const_zero paramA paramB j,
    mul_div_mul_left _ _ hfn₀, ← metaFibRat_def]

/-! ### 2. Ratio-set inclusion and infinitude for `(0, 1, 0^{d - 1})` blocks -/

/-- If `u` contains `(0, 1, 0^{d - 1})` blocks at positions `nseq d ≥ 2` for every `d : ℕ` and
`metaFib a b u (nseq d) ≠ 0` for infinitely many `d`, then the guarded rational ratio set of
`metaFibBaseSeq a b` is contained in that of `metaFib a b u`. -/
theorem seqRatioSet_metaFibBaseSeq_subset (a b : ℤ) (u : ℕ → Fin 2) {nseq : ℕ → ℕ}
    (hnseq : ∀ d : ℕ, 2 ≤ nseq d ∧ u (nseq d) = 0 ∧ u (nseq d + 1) = 1 ∧
      ∀ j ∈ Set.Icc 2 d, u (nseq d + j) = 0)
    (hinf : {d : ℕ | metaFib a b u (nseq d) ≠ 0}.Infinite) :
    seqRatioSet (metaFibBaseSeq a b) ⊆ seqRatioSet (metaFib a b u) := by
  rintro q ⟨j, hgj, rfl⟩
  obtain ⟨d, hfd, hjd⟩ := hinf.exists_gt j
  rcases hnseq d with ⟨hn₀, hu0, hu1, huz⟩
  exact ⟨nseq d + j, (metaFib_add_ne_zero_iff a b u hn₀ hu0 hu1 huz hfd hjd.le).mpr hgj,
    (metaFib_div_eq_metaFibBaseSeq_div a b u hn₀ hu0 hu1 huz hfd hjd).symm⟩

/-- Real guarded ratio-set inclusion under arbitrarily long `(0, 1, 0^{d - 1})` blocks with
infinitely many nonvanishing block starts. -/
theorem realSeqRatioSet_metaFibBaseSeq_subset (a b : ℤ) (u : ℕ → Fin 2) {nseq : ℕ → ℕ}
    (hnseq : ∀ d : ℕ, 2 ≤ nseq d ∧ u (nseq d) = 0 ∧ u (nseq d + 1) = 1 ∧
      ∀ j ∈ Set.Icc 2 d, u (nseq d + j) = 0)
    (hinf : {d : ℕ | metaFib a b u (nseq d) ≠ 0}.Infinite) :
    realSeqRatioSet (metaFibBaseSeq a b) ⊆ realSeqRatioSet (metaFib a b u) := by
  rw [realSeqRatioSet_eq_image, realSeqRatioSet_eq_image]
  exact Set.image_mono (seqRatioSet_metaFibBaseSeq_subset a b u hnseq hinf)

/-! #### Complex characteristic-root and root-of-unity helpers -/

private noncomputable def csqrtReal (x : ℝ) : ℂ :=
  if 0 ≤ x then (Real.sqrt x : ℂ) else (Real.sqrt (-x) : ℂ) * Complex.I

private lemma csqrtReal_sq (x : ℝ) : csqrtReal x ^ 2 = (x : ℂ) := by
  unfold csqrtReal
  split_ifs with hx
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring

private noncomputable def charRootPlus (a b : ℤ) : ℂ :=
  ((a : ℂ) + csqrtReal ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2

private noncomputable def charRootMinus (a b : ℤ) : ℂ :=
  ((a : ℂ) - csqrtReal ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2

private lemma charRootPlus_add_charRootMinus (a b : ℤ) :
    charRootPlus a b + charRootMinus a b = (a : ℂ) := by
  unfold charRootPlus charRootMinus
  ring

private lemma charRootPlus_sub_charRootMinus (a b : ℤ) :
    charRootPlus a b - charRootMinus a b = csqrtReal ((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
  unfold charRootPlus charRootMinus
  ring

private lemma charRootPlus_mul_charRootMinus (a b : ℤ) :
    charRootPlus a b * charRootMinus a b = -(b : ℂ) := by
  have hsq : csqrtReal ((a : ℝ) ^ 2 + 4 * (b : ℝ)) ^ 2 = (a : ℂ) ^ 2 + 4 * (b : ℂ) := by
    rw [csqrtReal_sq]
    push_cast
    ring
  unfold charRootPlus charRootMinus
  linear_combination -hsq / 4

private lemma charRootPlus_sq (a b : ℤ) :
    charRootPlus a b ^ 2 - (a : ℂ) * charRootPlus a b - (b : ℂ) = 0 := by
  linear_combination
    charRootPlus a b * charRootPlus_add_charRootMinus a b - charRootPlus_mul_charRootMinus a b

private lemma charRootMinus_sq (a b : ℤ) :
    charRootMinus a b ^ 2 - (a : ℂ) * charRootMinus a b - (b : ℂ) = 0 := by
  linear_combination
    charRootMinus a b * charRootPlus_add_charRootMinus a b - charRootPlus_mul_charRootMinus a b

private lemma charRootPlus_ne_charRootMinus {a b : ℤ} (hΔ : a ^ 2 + 4 * b ≠ 0) :
    charRootPlus a b ≠ charRootMinus a b := by
  intro heq
  have hsub : csqrtReal ((a : ℝ) ^ 2 + 4 * (b : ℝ)) = 0 := by
    rw [← charRootPlus_sub_charRootMinus, heq, sub_self]
  have hsq := csqrtReal_sq ((a : ℝ) ^ 2 + 4 * (b : ℝ))
  rw [hsub, zero_pow two_ne_zero] at hsq
  exact hΔ (by exact_mod_cast Complex.ofReal_eq_zero.mp hsq.symm)

private lemma charRootPlus_ne_zero {a b : ℤ} (hb : b ≠ 0) : charRootPlus a b ≠ 0 := by
  intro h0
  have hmul := charRootPlus_mul_charRootMinus a b
  rw [h0, zero_mul] at hmul
  exact hb (Int.cast_eq_zero.mp (by linear_combination hmul))

private lemma charRootMinus_ne_zero {a b : ℤ} (hb : b ≠ 0) : charRootMinus a b ≠ 0 := by
  intro h0
  have hmul := charRootPlus_mul_charRootMinus a b
  rw [h0, mul_zero] at hmul
  exact hb (Int.cast_eq_zero.mp (by linear_combination hmul))

private lemma isIntegral_int_of_pow_eq_one {z : ℂ} {m : ℕ} (hm : 0 < m) (hzm : z ^ m = 1) :
    IsIntegral ℤ z :=
  ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_one hm.ne', by simp [hzm]⟩

private lemma charRoot_ratio_pow_ne_one {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hΔ : a ^ 2 + 4 * b ≠ 0)
    (hb_exc : (b : ℚ) ∉ ({-((a : ℚ) ^ 2), -((a : ℚ) ^ 2) / 2, -((a : ℚ) ^ 2) / 3} : Set ℚ))
    {m : ℕ} (hm : 0 < m) :
    (charRootMinus a b / charRootPlus a b) ^ m ≠ 1 := by
  intro hqm
  set α := charRootPlus a b
  set β := charRootMinus a b
  set q : ℂ := β / α
  have hα0 : α ≠ 0 := charRootPlus_ne_zero hb
  have hβ0 : β ≠ 0 := charRootMinus_ne_zero hb
  have hq0 : q ≠ 0 := div_ne_zero hβ0 hα0
  set c : ℚ := -((a : ℚ) ^ 2) / (b : ℚ) - 2
  have hsum_eq : q + q⁻¹ = (c : ℂ) := by
    have hbc : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hsum1 : q + q⁻¹ = ((α + β) ^ 2 - 2 * (α * β)) / (α * β) := by
      simp only [q]
      field_simp [hα0, hβ0]
      ring
    rw [hsum1, charRootPlus_add_charRootMinus, charRootPlus_mul_charRootMinus]
    simp only [c]
    push_cast
    field_simp [hbc]
    ring
  have hq_int : IsIntegral ℤ q := isIntegral_int_of_pow_eq_one hm hqm
  have hqinv_int : IsIntegral ℤ q⁻¹ :=
    isIntegral_int_of_pow_eq_one hm (by rw [inv_pow, hqm, inv_one])
  have hc_int : IsIntegral ℤ (c : ℂ) := hsum_eq ▸ hq_int.add hqinv_int
  obtain ⟨k, hkc_eq⟩ : (c : ℂ) ∈ Set.range (Int.cast : ℤ → ℂ) :=
    (hc_int.mem_range_ratCast_iff).mp ⟨c, rfl⟩
  have hk : (k : ℚ) = c := by exact_mod_cast hkc_eq
  have hnorm : ‖q‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg q) hm.ne').mp (by rw [← norm_pow, hqm, norm_one])
  have hqinv_conj : q⁻¹ = starRingEnd ℂ q := by
    apply mul_left_cancel₀ hq0
    rw [mul_inv_cancel₀ hq0, Complex.mul_conj', hnorm]
    norm_num
  have hre : (k : ℝ) = 2 * q.re := by
    have hkc : (k : ℂ) = q + starRingEnd ℂ q := by rw [hkc_eq, ← hsum_eq, hqinv_conj]
    simpa [two_mul] using congr_arg Complex.re hkc
  rcases abs_le.mp (hnorm ▸ Complex.abs_re_le_norm q) with ⟨hre_ge, hre_le⟩
  have hk_ge : (-2 : ℤ) ≤ k := by exact_mod_cast (show (-2 : ℝ) ≤ (k : ℝ) by linarith)
  have hk_le : k ≤ 2 := by exact_mod_cast (show (k : ℝ) ≤ 2 by linarith)
  have hb_rat : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hk_eq : ((k + 2 : ℤ) : ℚ) * (b : ℚ) = -((a : ℚ) ^ 2) := by
    simp only [c] at hk
    push_cast
    field_simp [hb_rat] at hk
    linarith
  have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · norm_num at hk_eq
    exact ha hk_eq
  · exact hb_exc (Or.inl (by norm_num at hk_eq; linarith))
  · exact hb_exc (Or.inr (Or.inl (by norm_num at hk_eq; linarith)))
  · refine hb_exc (Or.inr (Or.inr ?_))
    rw [Set.mem_singleton_iff]
    norm_num at hk_eq
    linarith
  · exact hΔ (by exact_mod_cast (show (a : ℚ) ^ 2 + 4 * (b : ℚ) = 0 by norm_num at hk_eq; linarith))

private lemma pow_mul_ne_of_lt {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hq : ∀ m : ℕ, 0 < m → (β / α) ^ m ≠ 1) {i j : ℕ} (hij : i < j) :
    α ^ i * β ^ j ≠ α ^ j * β ^ i := by
  intro heq
  refine hq (j - i) (by omega) ?_
  rw [show j = i + (j - i) by omega, pow_add, pow_add] at heq
  have hpow : β ^ (j - i) = α ^ (j - i) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hα) (pow_ne_zero i hβ))
    linear_combination heq
  rw [div_pow, hpow, div_self (pow_ne_zero _ hα)]

private lemma eq_of_pow_mul_eq {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hq : ∀ m : ℕ, 0 < m → (β / α) ^ m ≠ 1) {i j : ℕ}
    (heq : α ^ i * β ^ j = α ^ j * β ^ i) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (pow_mul_ne_of_lt hα hβ hq hij)
  · rfl
  · exact absurd heq.symm (pow_mul_ne_of_lt hα hβ hq hji)

private lemma binet_zero_unique {W : ℕ → ℤ} {α β γ δ : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (hq : ∀ m : ℕ, 0 < m → (β / α) ^ m ≠ 1)
    (hW : ∀ n : ℕ, ((W n : ℤ) : ℂ) = γ * α ^ n + δ * β ^ n)
    {i j : ℕ} (hi : W i = 0) (hj : W j = 0) : i = j := by
  have hi_c : γ * α ^ i + δ * β ^ i = 0 := by simpa [hi] using (hW i).symm
  have hj_c : γ * α ^ j + δ * β ^ j = 0 := by simpa [hj] using (hW j).symm
  have hcross : δ * (α ^ i * β ^ j - α ^ j * β ^ i) = 0 := by
    linear_combination α ^ i * hj_c - α ^ j * hi_c
  exact eq_of_pow_mul_eq hα hβ hq (sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left hδ))

private lemma binet_ratio_injOn {W : ℕ → ℤ} {α β γ δ : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hq : ∀ m : ℕ, 0 < m → (β / α) ^ m ≠ 1)
    (hW : ∀ n : ℕ, ((W n : ℤ) : ℂ) = γ * α ^ n + δ * β ^ n) :
    Set.InjOn (fun n : ℕ ↦ ((W (n + 1) : ℤ) : ℚ) / ((W n : ℤ) : ℚ)) {n : ℕ | W n ≠ 0} := by
  intro i hi j hj hdiv
  have hmul_q := (div_eq_div_iff (Int.cast_ne_zero.mpr hi) (Int.cast_ne_zero.mpr hj)).mp hdiv
  have hmul_c : ((W (i + 1) : ℤ) : ℂ) * ((W j : ℤ) : ℂ) =
      ((W (j + 1) : ℤ) : ℂ) * ((W i : ℤ) : ℂ) := by exact_mod_cast hmul_q
  rw [hW (i + 1), hW j, hW (j + 1), hW i, pow_succ, pow_succ, pow_succ, pow_succ] at hmul_c
  have hprod : γ * δ * (α - β) * (α ^ i * β ^ j - α ^ j * β ^ i) = 0 := by
    linear_combination hmul_c
  have hnz : γ * δ * (α - β) ≠ 0 := mul_ne_zero (mul_ne_zero hγ hδ) (sub_ne_zero.mpr hαβ)
  exact eq_of_pow_mul_eq hα hβ hq (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hnz))

private lemma horadam_complex_eq_binet {a b : ℤ} (x₀ x₁ : ℤ) (hΔ : a ^ 2 + 4 * b ≠ 0) (n : ℕ) :
    ((LinearRecurrence.horadam x₀ x₁ a b n : ℤ) : ℂ) =
      ((x₁ : ℂ) - (x₀ : ℂ) * charRootMinus a b) / (charRootPlus a b - charRootMinus a b) *
        charRootPlus a b ^ n +
      ((x₀ : ℂ) * charRootPlus a b - (x₁ : ℂ)) / (charRootPlus a b - charRootMinus a b) *
        charRootMinus a b ^ n := by
  have hcast := LinearRecurrence.horadam_map (Int.castRingHom ℂ) x₀ x₁ a b n
  simp only [eq_intCast] at hcast
  rw [hcast, ← charRootPlus_add_charRootMinus a b,
    show (b : ℂ) = -(charRootPlus a b * charRootMinus a b) by
      rw [charRootPlus_mul_charRootMinus, neg_neg],
    LinearRecurrence.horadam_eq_div_of_ne (x₀ : ℂ) (x₁ : ℂ) (charRootPlus_ne_charRootMinus hΔ) n]
  ring

private lemma infinite_seqRatioSet_of_unique_zero_of_injOn {W : ℕ → ℤ}
    (hzero : ∀ i j : ℕ, W i = 0 → W j = 0 → i = j)
    (hinj : Set.InjOn (fun n : ℕ ↦ ((W (n + 1) : ℤ) : ℚ) / ((W n : ℤ) : ℚ)) {n : ℕ | W n ≠ 0}) :
    (seqRatioSet W).Infinite := by
  intro hfin
  obtain ⟨T, hT⟩ := hfin.exists_finset_coe
  let φ : ℕ → ℚ := fun n ↦ ((W (n + 1) : ℤ) : ℚ) / ((W n : ℤ) : ℚ)
  let S : Finset ℕ := (Finset.range (T.card + 2)).filter (fun n ↦ W n ≠ 0)
  let Z : Finset ℕ := (Finset.range (T.card + 2)).filter (fun n ↦ ¬ W n ≠ 0)
  have hcard_sum : S.card + Z.card = T.card + 2 := by
    simpa only [S, Z, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range (T.card + 2)) (fun n ↦ W n ≠ 0)
  have hZ_le : Z.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦
    hzero i j (not_not.mp (Finset.mem_filter.mp hi).2) (not_not.mp (Finset.mem_filter.mp hj).2)
  have hsub : S.image φ ⊆ T := by
    rw [Finset.image_subset_iff]
    intro n hn
    rw [← Finset.mem_coe, hT, mem_seqRatioSet_iff]
    exact ⟨n, (Finset.mem_filter.mp hn).2, rfl⟩
  have hinj_S : Set.InjOn φ S := hinj.mono fun n hn ↦ (Finset.mem_filter.mp hn).2
  have hcard_le : S.card ≤ T.card := by
    rw [← Finset.card_image_of_injOn hinj_S]
    exact Finset.card_le_card hsub
  omega

/-- For integer parameters `a, b : ℤ` with `a ≠ 0`, `b ≠ 0`, `a + b ≠ 1`, and
`b ∉ {-a^2, -a^2 / 2, -a^2 / 3}` in `ℚ`, the guarded rational ratio set of the unshifted base
recurrence `metaFibBaseSeq a b` is infinite. -/
theorem infinite_seqRatioSet_metaFibBaseSeq {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 1)
    (hb_exc : (b : ℚ) ∉ ({-((a : ℚ) ^ 2), -((a : ℚ) ^ 2) / 2, -((a : ℚ) ^ 2) / 3} : Set ℚ)) :
    (seqRatioSet (metaFibBaseSeq a b)).Infinite := by
  by_cases hΔ : a ^ 2 + 4 * b = 0
  · set ρ : ℚ := (a : ℚ) / 2
    have hρ : ρ ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr ha) two_ne_zero
    have h2ρ : 2 * ρ = (a : ℚ) := by simp only [ρ]; ring
    have hρsq : -(ρ ^ 2) = (b : ℚ) := by
      have hΔ_rat : (a : ℚ) ^ 2 + 4 * (b : ℚ) = 0 := by exact_mod_cast hΔ
      simp only [ρ]
      linear_combination -hΔ_rat / 4
    set c : ℚ := 1 / ρ - 1
    have hc : c ≠ 0 := by
      intro hc0
      have hρ1 : ρ = 1 := ((div_eq_one_iff_eq hρ).mp (sub_eq_zero.mp hc0)).symm
      have ha2 : (a : ℚ) = 2 := by rw [← h2ρ, hρ1, mul_one]
      have hb1 : (b : ℚ) = -1 := by rw [← hρsq, hρ1]; norm_num
      exact hab (by exact_mod_cast (show (a : ℚ) + (b : ℚ) = 1 by linarith))
    have hg_eq : ∀ n : ℕ, ((metaFibBaseSeq a b n : ℤ) : ℚ) = ρ ^ n * (1 + (n : ℚ) * c) := by
      intro n
      have hmap := map_metaFibBaseSeq (Int.castRingHom ℚ) a b n
      simp only [eq_intCast] at hmap
      rw [hmap, congr_fun (metaFibBaseSeq_eq_horadam (a : ℚ) (b : ℚ)) n, ← h2ρ, ← hρsq,
        LinearRecurrence.horadam_parabolic_eq 1 1 hρ n]
    refine infinite_seqRatioSet_of_unique_zero_of_injOn ?_ ?_
    · intro i j hi hj
      have hi_lin : 1 + (i : ℚ) * c = 0 := by
        have h := hg_eq i
        rw [hi, Int.cast_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero i hρ)
      have hj_lin : 1 + (j : ℚ) * c = 0 := by
        have h := hg_eq j
        rw [hj, Int.cast_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero j hρ)
      have hsub : ((i : ℚ) - (j : ℚ)) * c = 0 := by linear_combination hi_lin - hj_lin
      exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hc))
    · intro i hi j hj hdiv
      have hmul := (div_eq_div_iff (Int.cast_ne_zero.mpr hi) (Int.cast_ne_zero.mpr hj)).mp hdiv
      rw [hg_eq (i + 1), hg_eq j, hg_eq (j + 1), hg_eq i, pow_succ, pow_succ] at hmul
      push_cast at hmul
      have hprod : ρ ^ i * ρ ^ j * ρ * c ^ 2 * ((j : ℚ) - (i : ℚ)) = 0 := by
        linear_combination hmul
      have hnz : ρ ^ i * ρ ^ j * ρ * c ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero i hρ) (pow_ne_zero j hρ)) hρ)
          (pow_ne_zero 2 hc)
      exact (Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hnz))).symm
  · set α := charRootPlus a b
    set β := charRootMinus a b
    have hα0 : α ≠ 0 := charRootPlus_ne_zero hb
    have hβ0 : β ≠ 0 := charRootMinus_ne_zero hb
    have hαβ : α ≠ β := charRootPlus_ne_charRootMinus hΔ
    set γ : ℂ := (1 - β) / (α - β)
    set δ : ℂ := (α - 1) / (α - β)
    have hγ : γ ≠ 0 := by
      refine div_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr hαβ)
      intro h1
      have hsq : β ^ 2 - (a : ℂ) * β - (b : ℂ) = 0 := charRootMinus_sq a b
      rw [← h1] at hsq
      exact hab (by exact_mod_cast (show (a : ℂ) + (b : ℂ) = 1 by linear_combination -hsq))
    have hδ : δ ≠ 0 := by
      refine div_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr hαβ)
      intro h1
      have hsq : α ^ 2 - (a : ℂ) * α - (b : ℂ) = 0 := charRootPlus_sq a b
      rw [h1] at hsq
      exact hab (by exact_mod_cast (show (a : ℂ) + (b : ℂ) = 1 by linear_combination -hsq))
    have hq := fun m (hm : 0 < m) ↦ charRoot_ratio_pow_ne_one ha hb hΔ hb_exc hm
    have hg_c : ∀ n : ℕ, ((metaFibBaseSeq a b n : ℤ) : ℂ) = γ * α ^ n + δ * β ^ n := by
      intro n
      rw [congr_fun (metaFibBaseSeq_eq_horadam a b) n]
      simpa only [α, β, γ, δ, Int.cast_one, one_mul] using horadam_complex_eq_binet 1 1 hΔ n
    exact infinite_seqRatioSet_of_unique_zero_of_injOn
      (fun i j hi hj ↦ binet_zero_unique hα0 hβ0 hδ hq hg_c hi hj)
      (binet_ratio_injOn hα0 hβ0 hαβ hγ hδ hq hg_c)

/-- If `u` contains arbitrarily long `(0, 1, 0^{d - 1})` blocks at `nseq d ≥ 2` with
`metaFib a b u (nseq d) ≠ 0` for infinitely many `d`, and `a ≠ 0`, `b ≠ 0`, `a + b ≠ 1`, and
`b ∉ {-a^2, -a^2 / 2, -a^2 / 3}` in `ℚ`, then `seqRatioSet (metaFib a b u)` is infinite. -/
theorem infinite_seqRatioSet_metaFib_of_zero_one_zero_blocks {a b : ℤ} {u : ℕ → Fin 2}
    {nseq : ℕ → ℕ}
    (hnseq : ∀ d : ℕ, 2 ≤ nseq d ∧ u (nseq d) = 0 ∧ u (nseq d + 1) = 1 ∧
      ∀ j ∈ Set.Icc 2 d, u (nseq d + j) = 0)
    (hinf : {d : ℕ | metaFib a b u (nseq d) ≠ 0}.Infinite)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 1)
    (hb_exc : (b : ℚ) ∉ ({-((a : ℚ) ^ 2), -((a : ℚ) ^ 2) / 2, -((a : ℚ) ^ 2) / 3} : Set ℚ)) :
    (seqRatioSet (metaFib a b u)).Infinite :=
  (infinite_seqRatioSet_metaFibBaseSeq ha hb hab hb_exc).mono
    (seqRatioSet_metaFibBaseSeq_subset a b u hnseq hinf)

/-! ### 3. Powers-of-two indicator sequence, closed-form quotients, and `b = 0` boundary witness -/

/-- The characteristic binary sequence of powers of `2`, taking value `1` at `n = 2 ^ k` (`k : ℕ`)
and `0` otherwise. -/
noncomputable def powTwoIndicator (n : ℕ) : Fin 2 := by
  classical
  exact if ∃ k : ℕ, n = 2 ^ k then 1 else 0

/-- Conditional evaluation formula for `powTwoIndicator` under any decidability instance on
`∃ k : ℕ, n = 2 ^ k`. -/
theorem powTwoIndicator_def (n : ℕ) [Decidable (∃ k : ℕ, n = 2 ^ k)] :
    powTwoIndicator n = if ∃ k : ℕ, n = 2 ^ k then 1 else 0 := by
  unfold powTwoIndicator
  congr

@[simp, grind =]
theorem powTwoIndicator_pow_two (k : ℕ) : powTwoIndicator (2 ^ k) = 1 := by
  classical
  rw [powTwoIndicator_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨k, rfl⟩ h

/-- Outside powers of `2`, `powTwoIndicator` takes the value `0`. -/
theorem powTwoIndicator_of_ne_pow_two {n : ℕ} (h : ∀ k : ℕ, n ≠ 2 ^ k) :
    powTwoIndicator n = 0 := by
  classical
  rw [powTwoIndicator_def]
  split_ifs with hp
  · rcases hp with ⟨k, rfl⟩
    exact absurd rfl (h k)
  · rfl

@[simp]
theorem powTwoIndicator_eq_one_iff {n : ℕ} :
    powTwoIndicator n = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  classical
  rw [powTwoIndicator_def]
  split_ifs with h <;> simp [h]

@[simp]
theorem powTwoIndicator_eq_zero_iff {n : ℕ} :
    powTwoIndicator n = 0 ↔ ∀ k : ℕ, n ≠ 2 ^ k := by
  classical
  rw [powTwoIndicator_def]
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    simp only [one_ne_zero, false_iff, not_forall, Decidable.not_not]
    exact ⟨k, rfl⟩
  · push Not at h
    simp [h]

private lemma powTwoIndicator_two_pow_sub_one {k : ℕ} (hk : 2 ≤ k) :
    powTwoIndicator (2 ^ k - 1) = 0 := by
  apply powTwoIndicator_of_ne_pow_two
  intro m hm
  rcases lt_or_ge m k with hmk | hkm
  · have hle : 2 ^ m ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hge2 : 2 ≤ 2 ^ (k - 1) :=
      (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hle : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega

private lemma powTwoIndicator_block_zero {k j : ℕ} (hj : j ∈ Set.Icc 2 (2 ^ k)) :
    powTwoIndicator (2 ^ k - 1 + j) = 0 := by
  rcases hj with ⟨hj2, hjk⟩
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  apply powTwoIndicator_of_ne_pow_two
  intro m hm
  rcases le_or_gt m k with hmk | hkm
  · have hle : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hmk
    omega
  · have hle : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    omega

/-- For every `d : ℕ`, `powTwoIndicator` has a `(0, 1, 0^{d - 1})` block starting at
`2 ^ (d + 2) - 1 ≥ 2`. -/
theorem powTwoIndicator_nseq_block (d : ℕ) :
    2 ≤ 2 ^ (d + 2) - 1 ∧
      powTwoIndicator (2 ^ (d + 2) - 1) = 0 ∧
      powTwoIndicator (2 ^ (d + 2) - 1 + 1) = 1 ∧
      ∀ j ∈ Set.Icc 2 d, powTwoIndicator (2 ^ (d + 2) - 1 + j) = 0 := by
  have hk2 : 2 ≤ d + 2 := by omega
  have hpow4 : 4 ≤ 2 ^ (d + 2) :=
    (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hk2
  have hd_lt : d < 2 ^ (d + 2) := lt_trans (by omega : d < d + 2) (d + 2).lt_two_pow_self
  refine ⟨by omega, powTwoIndicator_two_pow_sub_one hk2, ?_, fun j hj ↦ ?_⟩
  · rw [show 2 ^ (d + 2) - 1 + 1 = 2 ^ (d + 2) by omega, powTwoIndicator_pow_two]
  · exact powTwoIndicator_block_zero ⟨hj.1, hj.2.trans hd_lt.le⟩

private lemma powTwoIndicator_log_block {n : ℕ} (hn : 4 ≤ n) :
    let k := Nat.log 2 (n + 1)
    2 ≤ 2 ^ k - 1 ∧
      powTwoIndicator (2 ^ k - 1) = 0 ∧
      powTwoIndicator (2 ^ k - 1 + 1) = 1 ∧
      (∀ j ∈ Set.Icc 2 (2 ^ k), powTwoIndicator (2 ^ k - 1 + j) = 0) ∧
      n + 1 - 2 ^ k < 2 ^ k ∧
      2 ^ k - 1 + (n + 1 - 2 ^ k) = n ∧
      n + 1 - 2 ^ k + 1 = n + 2 - 2 ^ k := by
  intro k
  have hk2 : 2 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ n + 1)
  have hpow4 : 4 ≤ 2 ^ k := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hk2
  have hle : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt : n + 1 < 2 * 2 ^ k := by
    simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  refine ⟨by omega, powTwoIndicator_two_pow_sub_one hk2, ?_,
    fun j hj ↦ powTwoIndicator_block_zero hj, by omega, by omega, by omega⟩
  rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega, powTwoIndicator_pow_two]

/-- For the characteristic sequence `powTwoIndicator` of powers of `2` and every `n ≥ 4`, the
universal ratio `metaFibRatRatio powTwoIndicator n` in `ℚ(a, b)` equals
`g(n - 2 ^ ⌊log₂(n + 1)⌋ + 2) / g(n - 2 ^ ⌊log₂(n + 1)⌋ + 1)`, written with `n + 2 - 2 ^ ...` and
`n + 1 - 2 ^ ...` so no natural-number subtraction underflow occurs when `n + 1` is a power of `2`.
-/
theorem metaFibRatRatio_powTwoIndicator {n : ℕ} (hn : 4 ≤ n) :
    metaFibRatRatio powTwoIndicator n =
      metaFibRat (fun _ ↦ 0) (n + 2 - 2 ^ Nat.log 2 (n + 1)) /
        metaFibRat (fun _ ↦ 0) (n + 1 - 2 ^ Nat.log 2 (n + 1)) := by
  rcases powTwoIndicator_log_block hn with ⟨hn₀, hu0, hu1, huz, hj, hn_eq, hj1_eq⟩
  have h := metaFibRatRatio_add_eq powTwoIndicator hn₀ hu0 hu1 huz hj
  rwa [hn_eq, hj1_eq] at h

/-- Specialized consecutive ratio identity for `powTwoIndicator` over `ℤ` and `ℚ`: for every
`n ≥ 4` such that `metaFib a b powTwoIndicator (2 ^ Nat.log 2 (n + 1) - 1) ≠ 0`, the quotient
`f(n + 1) / f(n)` equals `g(n + 2 - 2 ^ Nat.log 2 (n + 1)) / g(n + 1 - 2 ^ Nat.log 2 (n + 1))`. -/
theorem metaFib_powTwoIndicator_div_eq (a b : ℤ) {n : ℕ} (hn : 4 ≤ n)
    (hf : metaFib a b powTwoIndicator (2 ^ Nat.log 2 (n + 1) - 1) ≠ 0) :
    ((metaFib a b powTwoIndicator (n + 1) : ℤ) : ℚ) /
        ((metaFib a b powTwoIndicator n : ℤ) : ℚ) =
      ((metaFibBaseSeq a b (n + 2 - 2 ^ Nat.log 2 (n + 1)) : ℤ) : ℚ) /
        ((metaFibBaseSeq a b (n + 1 - 2 ^ Nat.log 2 (n + 1)) : ℤ) : ℚ) := by
  rcases powTwoIndicator_log_block hn with ⟨hn₀, hu0, hu1, huz, hj, hn_eq, hj1_eq⟩
  have h := metaFib_div_eq_metaFibBaseSeq_div a b powTwoIndicator hn₀ hu0 hu1 huz hf hj
  rwa [hn_eq, hj1_eq] at h

/-- Projective consecutive ratio identity in `OnePoint ℝ` for `powTwoIndicator` and `n ≥ 4`
whenever `metaFib a b powTwoIndicator (2 ^ Nat.log 2 (n + 1) - 1) ≠ 0`. -/
theorem projRatioSeq_metaFib_powTwoIndicator_eq (a b : ℤ) {n : ℕ} (hn : 4 ≤ n)
    (hf : metaFib a b powTwoIndicator (2 ^ Nat.log 2 (n + 1) - 1) ≠ 0) :
    projRatioSeq (metaFib a b powTwoIndicator) n =
      projRatioSeq (metaFibBaseSeq a b) (n + 1 - 2 ^ Nat.log 2 (n + 1)) := by
  rcases powTwoIndicator_log_block hn with ⟨hn₀, hu0, hu1, huz, hj, hn_eq, _⟩
  have h := projRatioSeq_metaFib_add_eq a b powTwoIndicator hn₀ hu0 hu1 huz hf hj
  rwa [hn_eq] at h

private lemma one_le_metaFib_two_zero (u : ℕ → Fin 2) (n : ℕ) :
    (1 : ℤ) ≤ metaFib 2 0 u n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 => simp
    | k + 3 =>
      rw [metaFib_of_ge_three 2 0 u (by omega)]
      have h1 := ih (k + 3 - (u (k + 3) : ℕ) - 1) (by omega)
      omega

/-- At `(a, b) = (2, 0)`, the guarded rational ratio set of `metaFib 2 0 powTwoIndicator` is
`{1, 2}`. -/
theorem seqRatioSet_metaFib_two_zero_powTwoIndicator :
    seqRatioSet (metaFib (2 : ℤ) 0 powTwoIndicator) = ({1, 2} : Set ℚ) := by
  ext q
  simp only [mem_seqRatioSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hfn, rfl⟩
    have hfn_q : ((metaFib (2 : ℤ) 0 powTwoIndicator n : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hfn
    match n with
    | 0 => exact Or.inl (by simp)
    | 1 => exact Or.inr (by simp)
    | m + 2 =>
      by_cases hu : ∃ k : ℕ, m + 3 = 2 ^ k
      · rcases hu with ⟨k, hk⟩
        have hk2 : 2 ≤ k := by
          by_contra hlt
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> omega
        have hu0 : powTwoIndicator (m + 2) = 0 := by
          rw [show m + 2 = 2 ^ k - 1 by omega]
          exact powTwoIndicator_two_pow_sub_one hk2
        have hu1 : powTwoIndicator (m + 2 + 1) = 1 := by
          rw [show m + 2 + 1 = 2 ^ k by omega, powTwoIndicator_pow_two]
        left
        rw [metaFib_succ_eq_of_zero_one (2 : ℤ) 0 powTwoIndicator (by omega) hu0 hu1,
          div_self hfn_q]
      · have hu0 : powTwoIndicator (m + 2 + 1) = 0 :=
          powTwoIndicator_of_ne_pow_two fun k hk ↦ hu ⟨k, hk⟩
        right
        rw [metaFib_of_eq_zero (2 : ℤ) 0 powTwoIndicator (by omega) hu0]
        simp only [zero_mul, add_zero, Nat.add_sub_cancel]
        push_cast
        exact mul_div_cancel_right₀ 2 hfn_q
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩

/-- Boundary witness at `(a, b) = (2, 0)` with `u = powTwoIndicator` and
`nseq d = 2 ^ (d + 2) - 1`: all unshifted parameter and `(0, 1, 0^{d - 1})` block hypotheses hold
with `metaFib 2 0 powTwoIndicator (nseq d) ≥ 1` for every `d`, while
`seqRatioSet (metaFib 2 0 powTwoIndicator) = {1, 2}` is finite of cardinality `2`, demonstrating
that `b ≠ 0` is necessary for infinitude of the ratio set. -/
theorem counterexample_main3_b_eq_zero :
    (2 : ℤ) ≠ 0 ∧
    (2 : ℤ) + 0 ≠ 1 ∧
    (0 : ℚ) ∉ ({-((2 : ℚ) ^ 2), -((2 : ℚ) ^ 2) / 2, -((2 : ℚ) ^ 2) / 3} : Set ℚ) ∧
    (∃ nseq : ℕ → ℕ,
      (∀ d : ℕ, 2 ≤ nseq d ∧ powTwoIndicator (nseq d) = 0 ∧
        powTwoIndicator (nseq d + 1) = 1 ∧
        (∀ j ∈ Set.Icc 2 d, powTwoIndicator (nseq d + j) = 0) ∧
        1 ≤ metaFib (2 : ℤ) 0 powTwoIndicator (nseq d)) ∧
      {d : ℕ | metaFib (2 : ℤ) 0 powTwoIndicator (nseq d) ≠ 0}.Infinite) ∧
    seqRatioSet (metaFib (2 : ℤ) 0 powTwoIndicator) = ({1, 2} : Set ℚ) ∧
    (seqRatioSet (metaFib (2 : ℤ) 0 powTwoIndicator)).Finite ∧
    (seqRatioSet (metaFib (2 : ℤ) 0 powTwoIndicator)).ncard = 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_,
    seqRatioSet_metaFib_two_zero_powTwoIndicator, ?_, ?_⟩
  · refine ⟨fun d ↦ 2 ^ (d + 2) - 1, fun d ↦ ?_, ?_⟩
    · rcases powTwoIndicator_nseq_block d with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, h4, one_le_metaFib_two_zero powTwoIndicator _⟩
    · refine Set.infinite_univ.mono fun d _ ↦ ?_
      change metaFib (2 : ℤ) 0 powTwoIndicator (2 ^ (d + 2) - 1) ≠ 0
      have h1 := one_le_metaFib_two_zero powTwoIndicator (2 ^ (d + 2) - 1)
      omega
  · rw [seqRatioSet_metaFib_two_zero_powTwoIndicator]
    exact Set.toFinite _
  · rw [seqRatioSet_metaFib_two_zero_powTwoIndicator, Set.ncard_pair (by norm_num)]

/-! ### 4. Infinitude of `𝒱(f)` under arbitrarily long pure blocks of zeros -/

private lemma metaFib_sub_two_add_eq_horadam {R : Type*} [CommRing R] (a b : R) (u : ℕ → Fin 2)
    {n₀ d : ℕ} (hn₀ : 2 ≤ n₀) (huz : ∀ j ≤ d, u (n₀ + j) = 0) {j : ℕ} (hj : j ≤ d + 2) :
    metaFib a b u (n₀ - 2 + j) =
      LinearRecurrence.horadam (metaFib a b u (n₀ - 2)) (metaFib a b u (n₀ - 1)) a b j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => rw [show n₀ - 2 + 1 = n₀ - 1 by omega, LinearRecurrence.horadam_one]
  | more m ih0 ih1 =>
    rw [show n₀ - 2 + (m + 2) = n₀ + m by omega,
      metaFib_of_eq_zero a b u (by omega) (huz m (by omega)),
      show n₀ + m - 1 = n₀ - 2 + (m + 1) by omega, show n₀ + m - 2 = n₀ - 2 + m by omega,
      ih1 (by omega), ih0 (by omega), LinearRecurrence.horadam_add_two]

private lemma isSquare_disc_of_root_eq_rat {a b : ℤ} {z : ℂ} {x₀ x₁ : ℤ}
    (hx₀ : x₀ ≠ 0) (hz_sq : z ^ 2 - (a : ℂ) * z - (b : ℂ) = 0)
    (hlin : (x₁ : ℂ) - (x₀ : ℂ) * z = 0) :
    IsSquare (a ^ 2 + 4 * b) := by
  set q : ℚ := (x₁ : ℚ) / (x₀ : ℚ)
  have hx₀_c : (x₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hx₀
  have hzq : z = (q : ℂ) := by
    apply mul_left_cancel₀ hx₀_c
    simp only [q]
    push_cast
    rw [mul_div_cancel₀ _ hx₀_c]
    linear_combination -hlin
  have hz_int : IsIntegral ℤ z := by
    refine ⟨(LinearRecurrence.orderTwo a (-b)).charPoly,
      (LinearRecurrence.orderTwo a (-b)).charPoly_monic, ?_⟩
    rw [← Polynomial.aeval_def, LinearRecurrence.charPoly_orderTwo]
    simpa [sub_eq_add_neg] using hz_sq
  obtain ⟨r, hrz⟩ : z ∈ Set.range (Int.cast : ℤ → ℂ) :=
    (hz_int.mem_range_ratCast_iff).mp ⟨q, hzq.symm⟩
  have hr_sq : r ^ 2 - a * r - b = 0 := by
    rw [← hrz] at hz_sq
    exact_mod_cast hz_sq
  exact ⟨2 * r - a, by linear_combination -4 * hr_sq⟩

/-- If `u` contains arbitrarily long blocks of zeros starting at `nseq d ≥ 2`
(`u (nseq d + j) = 0` for all `j ≤ d`), `a ≠ 0`, `b ∉ {-a^2, -a^2 / 2, -a^2 / 3}` in `ℚ`,
`a ^ 2 + 4 * b` is not a square in `ℤ`, and
`metaFib a b u (nseq d - 1) * metaFib a b u (nseq d - 2) ≠ 0` for infinitely many `d`, then
`seqRatioSet (metaFib a b u)` is infinite. -/
theorem infinite_seqRatioSet_metaFib_of_zero_blocks {a b : ℤ} {u : ℕ → Fin 2} {nseq : ℕ → ℕ}
    (hnseq : ∀ d : ℕ, 2 ≤ nseq d ∧ ∀ j ≤ d, u (nseq d + j) = 0)
    (ha : a ≠ 0)
    (hb_exc : (b : ℚ) ∉ ({-((a : ℚ) ^ 2), -((a : ℚ) ^ 2) / 2, -((a : ℚ) ^ 2) / 3} : Set ℚ))
    (hsq : ¬ IsSquare (a ^ 2 + 4 * b))
    (hinf : {d : ℕ | metaFib a b u (nseq d - 1) * metaFib a b u (nseq d - 2) ≠ 0}.Infinite) :
    (seqRatioSet (metaFib a b u)).Infinite := by
  have hb : b ≠ 0 := fun hb0 ↦ hsq ⟨a, by rw [hb0]; ring⟩
  have hΔ : a ^ 2 + 4 * b ≠ 0 := fun h0 ↦ hsq ⟨0, by rw [h0]; ring⟩
  set α := charRootPlus a b
  set β := charRootMinus a b
  have hα0 : α ≠ 0 := charRootPlus_ne_zero hb
  have hβ0 : β ≠ 0 := charRootMinus_ne_zero hb
  have hαβ : α ≠ β := charRootPlus_ne_charRootMinus hΔ
  have hq := fun m (hm : 0 < m) ↦ charRoot_ratio_pow_ne_one ha hb hΔ hb_exc hm
  intro hfin
  obtain ⟨T, hT⟩ := hfin.exists_finset_coe
  obtain ⟨d, hprod_ne, hd_gt⟩ := hinf.exists_gt T.card
  rcases hnseq d with ⟨hn₀, huz⟩
  set x₀ := metaFib a b u (nseq d - 2)
  set x₁ := metaFib a b u (nseq d - 1)
  have hx₀ : x₀ ≠ 0 := (mul_ne_zero_iff.mp hprod_ne).2
  set W := LinearRecurrence.horadam x₀ x₁ a b
  set γ : ℂ := ((x₁ : ℂ) - (x₀ : ℂ) * β) / (α - β)
  set δ : ℂ := ((x₀ : ℂ) * α - (x₁ : ℂ)) / (α - β)
  have hγ : γ ≠ 0 := div_ne_zero
    (fun hlin ↦ hsq (isSquare_disc_of_root_eq_rat hx₀ (charRootMinus_sq a b) hlin))
    (sub_ne_zero.mpr hαβ)
  have hδ : δ ≠ 0 := by
    refine div_ne_zero ?_ (sub_ne_zero.mpr hαβ)
    intro hlin
    have hlin' : (x₁ : ℂ) - (x₀ : ℂ) * α = 0 := by linear_combination -hlin
    exact hsq (isSquare_disc_of_root_eq_rat hx₀ (charRootPlus_sq a b) hlin')
  have hW_c : ∀ n : ℕ, ((W n : ℤ) : ℂ) = γ * α ^ n + δ * β ^ n :=
    horadam_complex_eq_binet x₀ x₁ hΔ
  let φ : ℕ → ℚ := fun j ↦ ((W (j + 1) : ℤ) : ℚ) / ((W j : ℤ) : ℚ)
  let S : Finset ℕ := (Finset.range (d + 2)).filter (fun j ↦ W j ≠ 0)
  let Z : Finset ℕ := (Finset.range (d + 2)).filter (fun j ↦ ¬ W j ≠ 0)
  have hcard_sum : S.card + Z.card = d + 2 := by
    simpa only [S, Z, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range (d + 2)) (fun j ↦ W j ≠ 0)
  have hZ_le : Z.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦
    binet_zero_unique hα0 hβ0 hδ hq hW_c
      (not_not.mp (Finset.mem_filter.mp hi).2) (not_not.mp (Finset.mem_filter.mp hj).2)
  have hsub : S.image φ ⊆ T := by
    rw [Finset.image_subset_iff]
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj_range, hWj⟩
    have hj_lt : j < d + 2 := Finset.mem_range.mp hj_range
    have hf0 := metaFib_sub_two_add_eq_horadam a b u hn₀ huz hj_lt.le
    have hf1 := metaFib_sub_two_add_eq_horadam a b u hn₀ huz (show j + 1 ≤ d + 2 by omega)
    rw [← Finset.mem_coe, hT, mem_seqRatioSet_iff]
    exact ⟨nseq d - 2 + j, by rwa [hf0], by rw [Nat.add_assoc, hf1, hf0]⟩
  have hinj_S : Set.InjOn φ S :=
    (binet_ratio_injOn hα0 hβ0 hαβ hγ hδ hq hW_c).mono fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hcard_le : S.card ≤ T.card := by
    rw [← Finset.card_image_of_injOn hinj_S]
    exact Finset.card_le_card hsub
  omega

/-! ### 5. Non-vacuity witnesses on `(a, b) = (1, 1)` and `powTwoIndicator` -/

/-- Intended-domain witness for `infinite_seqRatioSet_metaFib_of_zero_one_zero_blocks`: at the
Fibonacci parameters `(a, b) = (1, 1)`, `powTwoIndicator` satisfies all block and nonvanishing
hypotheses and yields an infinite ratio set. -/
example : (seqRatioSet (metaFib (1 : ℤ) 1 powTwoIndicator)).Infinite := by
  refine infinite_seqRatioSet_metaFib_of_zero_one_zero_blocks
    (nseq := fun d ↦ 2 ^ (d + 2) - 1) powTwoIndicator_nseq_block ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine Set.infinite_univ.mono fun d _ ↦ ?_
  change metaFib (1 : ℤ) 1 powTwoIndicator (2 ^ (d + 2) - 1) ≠ 0
  have hpos := one_le_metaFib_one_one powTwoIndicator (2 ^ (d + 2) - 1)
  omega

/-- Intended-domain witness for `infinite_seqRatioSet_metaFib_of_zero_blocks`: at `(a, b) = (1, 1)`
with `nseq d = 2 ^ (d + 2) + 1`, `powTwoIndicator` has arbitrarily long pure zero blocks,
discriminant `5` (non-square in `ℤ`), and strictly positive sequence values. -/
example : (seqRatioSet (metaFib (1 : ℤ) 1 powTwoIndicator)).Infinite := by
  refine infinite_seqRatioSet_metaFib_of_zero_blocks
    (nseq := fun d ↦ 2 ^ (d + 2) + 1) ?_ (by norm_num) (by norm_num) ?_ ?_
  · intro d
    have hpow4 : 4 ≤ 2 ^ (d + 2) :=
      (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    have hd_lt : d + 2 < 2 ^ (d + 2) := (d + 2).lt_two_pow_self
    refine ⟨by omega, fun j hj ↦ ?_⟩
    rw [show 2 ^ (d + 2) + 1 + j = 2 ^ (d + 2) - 1 + (j + 2) by omega]
    exact powTwoIndicator_block_zero ⟨by omega, by omega⟩
  · rintro ⟨r, hr⟩
    have hle : r ≤ 2 := by nlinarith
    have hge : -2 ≤ r := by nlinarith
    rcases (show r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num at hr
  · refine Set.infinite_univ.mono fun d _ ↦ mul_ne_zero ?_ ?_
    · change metaFib (1 : ℤ) 1 powTwoIndicator (2 ^ (d + 2) + 1 - 1) ≠ 0
      have h1 := one_le_metaFib_one_one powTwoIndicator (2 ^ (d + 2) + 1 - 1)
      omega
    · change metaFib (1 : ℤ) 1 powTwoIndicator (2 ^ (d + 2) + 1 - 2) ≠ 0
      have h2 := one_le_metaFib_one_one powTwoIndicator (2 ^ (d + 2) + 1 - 2)
      omega

end Papers.arxiv_2412_11319
