module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Capitelli, Francisco Somma, "On
   sequences arising from randomizing subtraction games", arXiv:2405.19593,
   https://arxiv.org/abs/2405.19593. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.BinetOperator
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2405_19593.Defs

/-!
# Randomized Two-Element Subtraction Games

This module formalizes Section 2 of Capitelli and Somma, *"On sequences arising from randomizing
subtraction games"* (`arXiv:2405.19593`), completely characterizing convergence and oscillatory
subsequence limits of `subtractionSeq {k, l}` for every two-element subtraction set `{k, l}`
with `0 < k < l`, under standard Lean axioms.

## Main declarations

* `charPolyS_pair`, `pairQuotPoly`, `charPolyS_pair_div_X_add_one`: explicit formula
  `2 * X ^ l + X ^ (l - k) + 1` and exact quotient by `X + 1` when `Odd k` and `Odd l`.
* `norm_le_one_of_isRoot_charPolyS_pair`, `norm_eq_one_iff_charPolyS_pair`,
  `forall_root_norm_lt_one_pair_of_not_both_odd`, `separable_charPolyS_pair_of_odd`: unit-disc
  localization and simplicity of all complex characteristic roots.
* `tendsto_subtractionSeq_pair_half_of_even_mul`,
  `tendsto_subtractionSeq_pair_half_of_mod_two_ne`: convergence to `1 / 2` when `k` and `l` are
  coprime and not both odd.
* `sum_neg_one_pow_mul_singleton_range`, `sum_neg_one_pow_mul_singleton_Ico`: exact alternating
  singleton sums (including the corrected zero value on `[l - k, l)`).
* `alphaOnePair`, `alphaOnePair_neg`, `lagrange_basis_charPolyS_pair`,
  `existsUnique_binetCoeff_charPoly_pair`, `binetCoeff_eq_inv_vandermonde_charPoly_pair`: exact
  Binet coefficient of `-1` via Lagrange/Vandermonde extraction, and proof that
  `alphaOnePair k l < 0`.
* `tendsto_subtractionSeq_pair_even_of_odd`, `tendsto_subtractionSeq_pair_odd_of_odd`,
  `not_tendsto_subtractionSeq_pair_of_odd`: even and odd subsequence limits and non-convergence in
  the odd coprime case.
* `tendsto_subtractionSeq_pair_half_iff_of_coprime`, `tendsto_subtractionSeq_pair_half_iff`,
  `not_tendsto_subtractionSeq_pair_of_divGcd_odd`,
  `tendsto_subtractionSeq_pair_even_stride_of_divGcd_odd`,
  `tendsto_subtractionSeq_pair_odd_stride_of_divGcd_odd`: complete coprime and general
  two-element convergence characterization.

## Source correspondence

* Section 2, `\ref{Prop:Roots2}` and `\eqref{Eq:Division}`:
  `norm_le_one_of_isRoot_charPolyS_pair`, `norm_eq_one_iff_charPolyS_pair`,
  `charPolyS_pair_div_X_add_one`, `separable_charPolyS_pair_of_odd`.
* Section 2, `\ref{Coro:1stCoro}`: `tendsto_subtractionSeq_pair_half_of_not_both_odd`,
  `tendsto_subtractionSeq_pair_half_of_even_mul`,
  `tendsto_subtractionSeq_pair_half_of_mod_two_ne`.
* Section 2, `\eqref{Eq:MatrixForm}`, `\eqref{L_0}`, unnumbered Lemma (1)--(2), and
  `\ref{Coro:2ndCoro}`: `lagrange_basis_charPolyS_pair`, `existsUnique_binetCoeff_charPoly_pair`,
  `binetCoeff_eq_inv_vandermonde_charPoly_pair`, `sum_neg_one_pow_mul_singleton_range`,
  `sum_neg_one_pow_mul_singleton_Ico`, `alphaOnePair`, `alphaOnePair_neg`.
* Section 2, `\ref{Thm:Main2}`: `tendsto_subtractionSeq_pair_half_iff_of_coprime`,
  `tendsto_subtractionSeq_pair_half_iff`, `tendsto_subtractionSeq_pair_even_of_odd`,
  `tendsto_subtractionSeq_pair_odd_of_odd`, `not_tendsto_subtractionSeq_pair_of_divGcd_odd`.
  Note: `tendsto_subtractionSeq_pair_half_iff`,
  `tendsto_subtractionSeq_pair_even_stride_of_divGcd_odd`, and
  `tendsto_subtractionSeq_pair_odd_stride_of_divGcd_odd` also generalize `\ref{Thm:Main2}` beyond
  Section 2's standing `gcd(k, l) = 1` assumption, where convergence depends on
  `Even ((k / gcd k l) * (l / gcd k l))` and the odd-reduced limiting period is `2 * gcd k l`.

## Formalization notes

* In the Section 2 Lemma 2.3 part (2) (source lines 284--287), the stated formula for
  `∑ i ∈ Ico (l - k) l, (-1) ^ i * a_i` is nonzero in general for odd coprime `k ≥ 3` (e.g.
  `{3, 5}` gives `-2` rather than `0`); the true sum is identically `0`
  (`sum_neg_one_pow_mul_singleton_Ico`).
* Consequently, `\ref{Coro:2ndCoro}` (`\eqref{Eq:alpha_1Final}`) and `\ref{Thm:Main2}` retain
  spurious extra terms in `α₁` (e.g. `-3 / 8` instead of `-1 / 8` for `{3, 5}`); the corrected
  value is `alphaOnePair k l = -(⌊(l / k) / 2⌋ + 1) / (l + k)`.
-/

public section

open Filter Finset Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2405_19593

private lemma odd_sub_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : b ≤ a) :
    Even (a - b) := by
  rcases ha with ⟨m, rfl⟩
  rcases hb with ⟨n, rfl⟩
  exact ⟨m - n, by omega⟩

private lemma even_sub_even {a b : ℕ} (ha : Even a) (hb : Even b) (hab : b ≤ a) :
    Even (a - b) := by
  rcases ha with ⟨m, rfl⟩
  rcases hb with ⟨n, rfl⟩
  exact ⟨m - n, by omega⟩

/-! ### 1. Two-element characteristic polynomial and quotient by `X + 1` -/

private lemma pair_card_eq_two {k l : ℕ} (hkl : k < l) : ({k, l} : Finset ℕ).card = 2 :=
  Finset.card_pair hkl.ne

/-- The maximum element of `{k, l}` is `l` whenever `k < l`. -/
theorem pair_max' {k l : ℕ} (hkl : k < l) (hne : ({k, l} : Finset ℕ).Nonempty) :
    ({k, l} : Finset ℕ).max' hne = l := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun j hj ↦ ?_
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hkl.le
    · exact (Finset.mem_singleton.mp hj').le
  · exact Finset.le_max' _ l (Finset.mem_insert_of_mem (Finset.mem_singleton_self l))

/-- Explicit characteristic polynomial `2 * X ^ l + X ^ (l - k) + 1` for `{k, l}` with
`0 < k < l`. -/
theorem charPolyS_pair {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    charPolyS ({k, l} : Finset ℕ) = 2 * X ^ l + X ^ (l - k) + 1 := by
  have hl : 0 < l := hk.trans hkl
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk hl
  rw [charPolyS_def hS.nonempty, pair_card_eq_two hkl, pair_max' hkl hS.nonempty,
    Finset.sum_pair hkl.ne, Nat.sub_self, pow_zero, Nat.cast_ofNat, map_ofNat, add_assoc]

/-- Evaluation formula for `charPolyS ({k, l} : Finset ℕ)` at `z : ℂ`. -/
theorem charPolyS_pair_eval {k l : ℕ} (hk : 0 < k) (hkl : k < l) (z : ℂ) :
    (charPolyS ({k, l} : Finset ℕ)).eval z = 2 * z ^ l + z ^ (l - k) + 1 := by
  rw [charPolyS_pair hk hkl]
  simp

/-- Root characterization for `charPolyS ({k, l} : Finset ℕ)`. -/
theorem charPolyS_pair_isRoot_iff {k l : ℕ} (hk : 0 < k) (hkl : k < l) (z : ℂ) :
    (charPolyS ({k, l} : Finset ℕ)).IsRoot z ↔ 2 * z ^ l + z ^ (l - k) + 1 = 0 := by
  rw [Polynomial.IsRoot, charPolyS_pair_eval hk hkl]

/-- When `k` and `l` are both odd with `0 < k < l`, `-1` is a root of `charPolyS {k, l}`. -/
theorem charPolyS_pair_eval_neg_one {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    (charPolyS ({k, l} : Finset ℕ)).eval (-1) = 0 := by
  rw [charPolyS_pair_eval hk hkl]
  have heven : Even (l - k) := odd_sub_odd hl_odd hk_odd hkl.le
  rw [hl_odd.neg_one_pow, heven.neg_one_pow]
  norm_num

/-- Explicit derivative of `charPolyS ({k, l} : Finset ℕ)`. -/
theorem charPolyS_pair_derivative {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    Polynomial.derivative (charPolyS ({k, l} : Finset ℕ)) =
      C (2 * (l : ℂ)) * X ^ (l - 1) + C ((l - k : ℕ) : ℂ) * X ^ (l - k - 1) := by
  rw [charPolyS_pair hk hkl]
  simp only [derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add,
    derivative_X_pow, derivative_one, add_zero]
  rw [show (2 : ℂ[X]) = C (2 : ℂ) from (map_ofNat C 2).symm, ← mul_assoc, ← C_mul]

/-- When `k` and `l` are both odd with `0 < k < l`, `(derivative (charPolyS {k, l})).eval (-1)`
equals `l + k`. -/
theorem charPolyS_pair_derivative_eval_neg_one {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    (Polynomial.derivative (charPolyS ({k, l} : Finset ℕ))).eval (-1) = ((l + k : ℕ) : ℂ) := by
  rw [charPolyS_pair_derivative hk hkl]
  have heven1 : Even (l - 1) := by rcases hl_odd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  have hodd2 : Odd (l - k - 1) := by
    rcases odd_sub_odd hl_odd hk_odd hkl.le with ⟨m, hm⟩
    have hpos : 0 < l - k := Nat.sub_pos_of_lt hkl
    exact ⟨m - 1, by omega⟩
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, heven1.neg_one_pow, hodd2.neg_one_pow,
    mul_one, mul_neg_one]
  rw [Nat.cast_sub hkl.le]
  push_cast
  ring

/-- The order of `subtractionRecurrence ({k, l} : Finset ℕ)` is `l` when `0 < k < l`. -/
theorem subtractionRecurrence_pair_order {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    (subtractionRecurrence ({k, l} : Finset ℕ)).order = l := by
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk (hk.trans hkl)
  rw [subtractionRecurrence_def, LinearRecurrence.ofMonic_order]
  have hinv : (({k, l} : Finset ℕ).card : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  rw [Polynomial.natDegree_C_mul hinv, charPolyS_natDegree hS, pair_max' hkl hS.nonempty]

/-- Explicit quotient polynomial `χ_{k,l}(x) / (x + 1)` when `k` and `l` are odd with `k < l`:
`∑ i ∈ range (l - k), (-1)^i • X^i + 2 * ∑ i ∈ Ico (l - k) l, (-1)^i • X^i`. -/
@[expose]
noncomputable def pairQuotPoly (k l : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (l - k), (-1 : ℂ) ^ i • X ^ i +
    2 * ∑ i ∈ Finset.Ico (l - k) l, (-1 : ℂ) ^ i • X ^ i

/-- Definitional formula for `pairQuotPoly`. -/
theorem pairQuotPoly_def (k l : ℕ) :
    pairQuotPoly k l = ∑ i ∈ Finset.range (l - k), (-1 : ℂ) ^ i • X ^ i +
      2 * ∑ i ∈ Finset.Ico (l - k) l, (-1 : ℂ) ^ i • X ^ i :=
  rfl

private lemma sum_neg_one_smul_X_pow_eq (s : Finset ℕ) :
    ∑ i ∈ s, (-1 : ℂ) ^ i • (X ^ i : ℂ[X]) = ∑ i ∈ s, (-X : ℂ[X]) ^ i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, ← neg_one_mul (X : ℂ[X]), mul_pow,
    show (-1 : ℂ[X]) ^ i = C ((-1 : ℂ) ^ i) by simp]

private lemma geom_sum_neg_X_mul (m : ℕ) :
    (∑ i ∈ Finset.range m, (-X : ℂ[X]) ^ i) * (X + 1) = 1 - (-X : ℂ[X]) ^ m := by
  have h := geom_sum_mul (-X : ℂ[X]) m
  have h1 : (-X : ℂ[X]) - 1 = -(X + 1) := by ring
  rw [h1, mul_neg] at h
  rw [← neg_neg ((∑ i ∈ Finset.range m, (-X : ℂ[X]) ^ i) * (X + 1)), h]
  ring

/-- Exact quotient identity `(pairQuotPoly k l) * (X + 1) = charPolyS ({k, l} : Finset ℕ)`
when `0 < k < l` and both `k`, `l` are odd. -/
theorem pairQuotPoly_mul_X_add_one {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    pairQuotPoly k l * (X + 1) = charPolyS ({k, l} : Finset ℕ) := by
  have hle : l - k ≤ l := Nat.sub_le l k
  rw [pairQuotPoly_def, sum_neg_one_smul_X_pow_eq, sum_neg_one_smul_X_pow_eq]
  have hico : ∑ i ∈ Finset.Ico (l - k) l, (-X : ℂ[X]) ^ i =
      ∑ i ∈ Finset.range l, (-X : ℂ[X]) ^ i - ∑ i ∈ Finset.range (l - k), (-X : ℂ[X]) ^ i :=
    eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun i ↦ (-X : ℂ[X]) ^ i) hle)
  rw [hico, add_mul, mul_assoc, sub_mul, geom_sum_neg_X_mul, geom_sum_neg_X_mul]
  have heven : Even (l - k) := odd_sub_odd hl_odd hk_odd hkl.le
  rw [heven.neg_pow, hl_odd.neg_pow, charPolyS_pair hk hkl]
  ring

/-- Explicit polynomial quotient identity for `charPolyS {k, l}` divided by `X + 1` when
`0 < k < l` and both `k`, `l` are odd. -/
theorem charPolyS_pair_div_X_add_one {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    (∑ i ∈ Finset.range (l - k), (-1 : ℂ) ^ i • X ^ i +
      2 * ∑ i ∈ Finset.Ico (l - k) l, (-1 : ℂ) ^ i • X ^ i) * (X + 1) =
      charPolyS ({k, l} : Finset ℕ) :=
  pairQuotPoly_mul_X_add_one hk hkl hk_odd hl_odd

/-- Euclidean quotient form `charPolyS {k, l} / (X + 1) = pairQuotPoly k l` when `0 < k < l` and
both `k`, `l` are odd. -/
theorem charPolyS_pair_div_X_add_one_eq {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    charPolyS ({k, l} : Finset ℕ) / (X + 1) = pairQuotPoly k l := by
  have hne : (X + 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0
    simp at h1
  rw [← pairQuotPoly_mul_X_add_one hk hkl hk_odd hl_odd, mul_div_cancel_right₀ _ hne]

/-- Coefficient formula for `pairQuotPoly k l`. -/
theorem pairQuotPoly_coeff (k l i : ℕ) :
    (pairQuotPoly k l).coeff i =
      if i < l - k then (-1 : ℂ) ^ i else if i < l then 2 * (-1 : ℂ) ^ i else 0 := by
  rw [pairQuotPoly_def, coeff_add, ← map_ofNat C 2, coeff_C_mul]
  simp only [Polynomial.smul_eq_C_mul, finsetSum_coeff, coeff_C_mul_X_pow]
  have h1 : ∑ x ∈ Finset.range (l - k), (if i = x then (-1 : ℂ) ^ x else 0) =
      if i < l - k then (-1 : ℂ) ^ i else 0 := by
    simp [Finset.sum_ite_eq]
  have h2 : ∑ x ∈ Finset.Ico (l - k) l, (if i = x then (-1 : ℂ) ^ x else 0) =
      if l - k ≤ i ∧ i < l then (-1 : ℂ) ^ i else 0 := by
    simp [Finset.sum_ite_eq]
  rw [h1, h2]
  by_cases hi1 : i < l - k
  · have hi2 : ¬ (l - k ≤ i ∧ i < l) := fun h ↦ absurd hi1 (not_lt.mpr h.1)
    rw [ite_eq_left hi1, ite_eq_left hi1, ite_eq_right hi2, mul_zero, add_zero]
  · have hi1' : l - k ≤ i := not_lt.mp hi1
    by_cases hi2 : i < l
    · rw [ite_eq_right hi1, ite_eq_right hi1, ite_eq_left hi2, ite_eq_left ⟨hi1', hi2⟩, zero_add]
    · have hi2' : ¬ (l - k ≤ i ∧ i < l) := fun h ↦ hi2 h.2
      rw [ite_eq_right hi1, ite_eq_right hi1, ite_eq_right hi2, ite_eq_right hi2', mul_zero,
        add_zero]

private lemma pairQuotPoly_eq_sum_range_coeff (k l : ℕ) :
    pairQuotPoly k l = ∑ i ∈ Finset.range l, C ((pairQuotPoly k l).coeff i) * X ^ i := by
  have hle : l - k ≤ l := Nat.sub_le l k
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  have hs1 : ∑ i ∈ Finset.range (l - k), C ((pairQuotPoly k l).coeff i) * X ^ i =
      ∑ i ∈ Finset.range (l - k), (-1 : ℂ) ^ i • X ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [pairQuotPoly_coeff k l i, ite_eq_left (Finset.mem_range.mp hi), Polynomial.smul_eq_C_mul]
  have hs2 : ∑ i ∈ Finset.Ico (l - k) l, C ((pairQuotPoly k l).coeff i) * X ^ i =
      2 * ∑ i ∈ Finset.Ico (l - k) l, (-1 : ℂ) ^ i • X ^ i := by
    rw [← map_ofNat C 2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    rw [pairQuotPoly_coeff k l i, ite_eq_right (not_lt.mpr h1), ite_eq_left h2,
      Polynomial.smul_eq_C_mul, map_mul, mul_assoc]
  rw [hs1, hs2, pairQuotPoly_def]

/-- Degree bound for `pairQuotPoly k l`: strictly less than `l` when `k ≤ l`. -/
theorem pairQuotPoly_degree_lt {k l : ℕ} (hkl : k ≤ l) : (pairQuotPoly k l).degree < l := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [pairQuotPoly_coeff k l m]
  rw [ite_eq_right (by omega), ite_eq_right (not_lt.mpr hm)]

/-- Evaluation of `pairQuotPoly k l` at `-1` equals `l + k` when `k ≤ l`. -/
theorem pairQuotPoly_eval_neg_one {k l : ℕ} (hkl : k ≤ l) :
    (pairQuotPoly k l).eval (-1) = ((l + k : ℕ) : ℂ) := by
  rw [pairQuotPoly_def]
  simp only [eval_add, eval_mul, eval_ofNat, eval_finsetSum, Polynomial.smul_eq_C_mul, eval_C,
    eval_pow, eval_X]
  have hsq : ∀ i : ℕ, (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := fun i ↦ by rw [← mul_pow]; norm_num
  have hcard : (Finset.Ico (l - k) l).card = k := by rw [Nat.card_Ico]; omega
  simp [hsq, hcard, Nat.cast_sub hkl]
  ring

private lemma complex_re_sum (s : Finset ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reAddGroupHom f s

/-- For any nonpositive real `r ≤ 0`, `((pairQuotPoly k l).eval (r : ℂ)).re ≥ 1`, so `r` is not a
root of `pairQuotPoly k l`. -/
theorem pairQuotPoly_eval_re_pos_of_nonpos {k l : ℕ} (hkl : k < l) {r : ℝ} (hr : r ≤ 0) :
    1 ≤ ((pairQuotPoly k l).eval (r : ℂ)).re := by
  rw [pairQuotPoly_def]
  simp only [eval_add, eval_mul, eval_ofNat, eval_finsetSum, Polynomial.smul_eq_C_mul, eval_C,
    eval_pow, eval_X, Complex.add_re]
  rw [show (2 * ∑ x ∈ Finset.Ico (l - k) l, (-1 : ℂ) ^ x * (r : ℂ) ^ x).re =
      2 * (∑ x ∈ Finset.Ico (l - k) l, (-1 : ℂ) ^ x * (r : ℂ) ^ x).re by simp,
    complex_re_sum, complex_re_sum]
  have hterm : ∀ i : ℕ, ((-1 : ℂ) ^ i * (r : ℂ) ^ i).re = (-r) ^ i := fun i ↦ by
    rw [← mul_pow, show (-1 : ℂ) * (r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnonneg : ∀ i : ℕ, 0 ≤ (-r) ^ i := fun i ↦ pow_nonneg (neg_nonneg.mpr hr) i
  have hs1 : 1 ≤ ∑ i ∈ Finset.range (l - k), ((-1 : ℂ) ^ i * (r : ℂ) ^ i).re := by
    have h0 : 0 ∈ Finset.range (l - k) := Finset.mem_range.mpr (Nat.sub_pos_of_lt hkl)
    calc
      (1 : ℝ) = (-r) ^ 0 := (pow_zero _).symm
      _ = ((-1 : ℂ) ^ 0 * (r : ℂ) ^ 0).re := (hterm 0).symm
      _ ≤ ∑ i ∈ Finset.range (l - k), ((-1 : ℂ) ^ i * (r : ℂ) ^ i).re :=
        Finset.single_le_sum (f := fun i ↦ ((-1 : ℂ) ^ i * (r : ℂ) ^ i).re)
          (fun i _ ↦ by rw [hterm i]; exact hnonneg i) h0
  have hs2 : 0 ≤ ∑ i ∈ Finset.Ico (l - k) l, ((-1 : ℂ) ^ i * (r : ℂ) ^ i).re :=
    Finset.sum_nonneg fun i _ ↦ by rw [hterm i]; exact hnonneg i
  linarith

/-! ### 2. Unit-disc root localization, simplicity, and even-case convergence -/

/-- Every complex root of `charPolyS ({k, l} : Finset ℕ)` lies in the closed unit disc `‖z‖ ≤ 1`.
-/
theorem norm_le_one_of_isRoot_charPolyS_pair {k l : ℕ} (hk : 0 < k) (hkl : k < l) {z : ℂ}
    (hz : (charPolyS ({k, l} : Finset ℕ)).IsRoot z) : ‖z‖ ≤ 1 := by
  by_contra hlt
  have hz_gt : 1 < ‖z‖ := not_le.mp hlt
  have hl : 0 < l := hk.trans hkl
  have hp1 : 1 < ‖z‖ ^ l := one_lt_pow₀ hz_gt hl.ne'
  have hp2 : ‖z‖ ^ (l - k) < ‖z‖ ^ l := pow_lt_pow_right₀ hz_gt (Nat.sub_lt hl hk)
  have heq : 2 * z ^ l = -(z ^ (l - k) + 1) := by
    linear_combination (charPolyS_pair_isRoot_iff hk hkl z).mp hz
  have hnorm := congrArg norm heq
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_mul, h2, norm_pow, norm_neg] at hnorm
  have htri : ‖z ^ (l - k) + 1‖ ≤ ‖z‖ ^ (l - k) + 1 :=
    (norm_add_le _ _).trans (by rw [norm_pow, norm_one])
  linarith

private lemma pow_eq_of_isRoot_charPolyS_pair_of_norm_eq_one {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    {z : ℂ} (hz : (charPolyS ({k, l} : Finset ℕ)).IsRoot z) (hnorm : ‖z‖ = 1) :
    z ^ k = -1 ∧ z ^ (l - k) = 1 ∧ z ^ l = -1 := by
  have hroot : 2 * z ^ l + z ^ (l - k) + 1 = 0 := (charPolyS_pair_isRoot_iff hk hkl z).mp hz
  have hsplit : z ^ l = z ^ (l - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hkl.le]
  have hfac : z ^ (l - k) * (2 * z ^ k + 1) = -1 := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (z ^ (l - k)) 2, mul_assoc, ← hsplit]
    linear_combination hroot
  have hnorm_fac := congrArg norm hfac
  rw [norm_mul, norm_pow, hnorm, one_pow, one_mul, norm_neg, norm_one] at hnorm_fac
  have hnorm_zk : ‖z ^ k‖ = 1 := by rw [norm_pow, hnorm, one_pow]
  set w : ℂ := z ^ k
  have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) hnorm_zk
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
    exact hsq
  have h2w_sq : (2 * w.re + 1) ^ 2 + (2 * w.im) ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) hnorm_fac
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
    simpa [w] using hsq
  have hw_re : (z ^ k).re = -1 := by change w.re = -1; linarith
  have hw_im : (z ^ k).im = 0 := by change w.im = 0; nlinarith
  have hw_eq : z ^ k = -1 := Complex.ext (by simpa using hw_re) (by simpa using hw_im)
  have hsub_eq : z ^ (l - k) = 1 := by
    have hfac' : z ^ (l - k) * (2 * w + 1) = -1 := hfac
    have hw' : w = -1 := hw_eq
    rw [hw'] at hfac'
    linear_combination -hfac'
  have hl_eq : z ^ l = -1 := by
    have h1 : z ^ l = z ^ (l - k) * (z ^ k) := hsplit
    rw [hsub_eq, hw_eq, one_mul] at h1
    exact h1
  exact ⟨hw_eq, hsub_eq, hl_eq⟩

/-- If `0 < k < l` with `Nat.Coprime k l`, any root `z` of `charPolyS {k, l}` on the unit circle
`‖z‖ = 1` must equal `-1`, and both `k` and `l` must be odd. -/
theorem norm_eq_one_imp_charPolyS_pair {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) {z : ℂ} (hz : (charPolyS ({k, l} : Finset ℕ)).IsRoot z)
    (hnorm : ‖z‖ = 1) : z = -1 ∧ Odd k ∧ Odd l := by
  obtain ⟨hzk, hz_sub, hzl⟩ := pow_eq_of_isRoot_charPolyS_pair_of_norm_eq_one hk hkl hz hnorm
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hcop_sub : Nat.Coprime (l - k) l := by
    refine Nat.coprime_of_dvd fun p hp h1 h2 ↦ ?_
    have hk_dvd : p ∣ k := by rw [show k = l - (l - k) by omega]; exact Nat.dvd_sub h2 h1
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hk_dvd h2)
  have hbez := Nat.gcd_eq_gcd_ab (l - k) l
  rw [hcop_sub, Nat.cast_one] at hbez
  let a := Nat.gcdA (l - k) l
  let b := Nat.gcdB (l - k) l
  have hz_eq : z = (z ^ (l - k)) ^ a * (z ^ l) ^ b := by
    calc
      z = z ^ (1 : ℤ) := (zpow_one z).symm
      _ = z ^ (((l - k : ℕ) : ℤ) * a + (l : ℕ) * b) := by rw [← hbez]
      _ = z ^ (((l - k : ℕ) : ℤ) * a) * z ^ ((l : ℕ) * b) := zpow_add₀ hz0 _ _
      _ = (z ^ (l - k)) ^ a * (z ^ l) ^ b := by
        rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  rw [hz_sub, hzl, one_zpow, one_mul] at hz_eq
  have hz_pm : z = 1 ∨ z = -1 := by
    rw [hz_eq]
    rcases Int.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; rw [hm, ← two_mul, zpow_mul]; norm_num
    · right; rw [hm, zpow_add₀ (by norm_num), zpow_mul]; norm_num
  have hne1 : z ≠ 1 := fun h1 ↦ charPolyS_eval_one_ne_zero
    (isSubtractionSet_pair hk (hk.trans hkl)).nonempty (h1 ▸ hz.eq_zero)
  have hz_neg1 : z = -1 := hz_pm.resolve_left hne1
  have hk_odd : Odd k := by
    rw [hz_neg1] at hzk
    by_contra hk_not
    rw [Nat.not_odd_iff_even] at hk_not
    rw [hk_not.neg_one_pow] at hzk
    norm_num at hzk
  have hl_odd : Odd l := by
    rw [hz_neg1] at hzl
    by_contra hl_not
    rw [Nat.not_odd_iff_even] at hl_not
    rw [hl_not.neg_one_pow] at hzl
    norm_num at hzl
  exact ⟨hz_neg1, hk_odd, hl_odd⟩

/-- Characterization of unit-circle roots of `charPolyS {k, l}` when `0 < k < l` and
`Nat.Coprime k l`. -/
theorem norm_eq_one_iff_charPolyS_pair {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (z : ℂ) :
    ((charPolyS ({k, l} : Finset ℕ)).IsRoot z ∧ ‖z‖ = 1) ↔ z = -1 ∧ Odd k ∧ Odd l :=
  ⟨fun ⟨hz, hn⟩ ↦ norm_eq_one_imp_charPolyS_pair hk hkl hcop hz hn,
    fun ⟨h1, ho, hl⟩ ↦ ⟨h1 ▸ charPolyS_pair_eval_neg_one hk hkl ho hl, by simp [h1]⟩⟩

/-- Every complex root `z` of `charPolyS {k, l}` (with `0 < k < l`, `Nat.Coprime k l`) satisfies
`‖z‖ < 1`, unless `k` and `l` are both odd and `z = -1`. -/
theorem norm_lt_one_or_eq_neg_one_charPolyS_pair {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) {z : ℂ} (hz : (charPolyS ({k, l} : Finset ℕ)).IsRoot z) :
    ‖z‖ < 1 ∨ (z = -1 ∧ Odd k ∧ Odd l) := by
  rcases lt_or_eq_of_le (norm_le_one_of_isRoot_charPolyS_pair hk hkl hz) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr (norm_eq_one_imp_charPolyS_pair hk hkl hcop hz heq)

/-- If `0 < k < l`, `Nat.Coprime k l`, and not both `k` and `l` are odd, then every complex root
of `charPolyS {k, l}` has norm strictly less than `1`. -/
theorem forall_root_norm_lt_one_pair_of_not_both_odd {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hne : ¬ (Odd k ∧ Odd l)) :
    ∀ z : ℂ, (charPolyS ({k, l} : Finset ℕ)).IsRoot z → ‖z‖ < 1 := by
  intro z hz
  rcases norm_lt_one_or_eq_neg_one_charPolyS_pair hk hkl hcop hz with hlt | ⟨_, ho, hl⟩
  · exact hlt
  · exact False.elim (hne ⟨ho, hl⟩)

/-- If `0 < k < l`, `Nat.Coprime k l`, and `Even (k * l)`, then every complex root of
`charPolyS {k, l}` has norm strictly less than `1`. -/
theorem forall_root_norm_lt_one_pair_of_even_mul {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (heven : Even (k * l)) :
    ∀ z : ℂ, (charPolyS ({k, l} : Finset ℕ)).IsRoot z → ‖z‖ < 1 :=
  forall_root_norm_lt_one_pair_of_not_both_odd hk hkl hcop fun ⟨ho, hl⟩ ↦
    (Nat.not_even_iff_odd.mpr (ho.mul hl)) heven

/-- When `0 < k < l`, `Nat.Coprime k l`, and both `k`, `l` are odd, the derivative of
`charPolyS {k, l}` is nonzero at every root `z`. -/
theorem derivative_eval_ne_zero_of_isRoot_charPolyS_pair {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hk_odd : Odd k) (hl_odd : Odd l) {z : ℂ}
    (hz : (charPolyS ({k, l} : Finset ℕ)).IsRoot z) :
    (Polynomial.derivative (charPolyS ({k, l} : Finset ℕ))).eval z ≠ 0 := by
  intro hderiv
  have hl : 0 < l := hk.trans hkl
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk hl
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have h1 := charPolyS_eval_zero_eq_one hS
    rw [h0] at hz
    rw [hz.eq_zero] at h1
    exact zero_ne_one h1
  have hz_neg1 : z ≠ -1 := fun hneg1 ↦ by
    have hdn := charPolyS_pair_derivative_eval_neg_one hk hkl hk_odd hl_odd
    rw [← hneg1, hderiv] at hdn
    exact (Nat.cast_ne_zero.mpr (by omega) : ((l + k : ℕ) : ℂ) ≠ 0) hdn.symm
  rw [charPolyS_pair_derivative hk hkl] at hderiv
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hderiv
  have hl1 : l - 1 = (l - k - 1) + k := by omega
  have hfac_deriv : z ^ (l - k - 1) * (2 * (l : ℂ) * z ^ k + ((l - k : ℕ) : ℂ)) = 0 := by
    rw [mul_add, ← mul_assoc, mul_comm (z ^ (l - k - 1)) (2 * (l : ℂ)), mul_assoc, ← pow_add,
      ← hl1, mul_comm (z ^ (l - k - 1)) ((l - k : ℕ) : ℂ)]
    exact hderiv
  have hzk_eq : 2 * (l : ℂ) * z ^ k + ((l - k : ℕ) : ℂ) = 0 :=
    (mul_eq_zero.mp hfac_deriv).resolve_left (pow_ne_zero _ hz0)
  let rk : ℝ := -((l - k : ℕ) : ℝ) / (2 * (l : ℝ))
  have hzk_real : z ^ k = (rk : ℂ) := by
    have h2lC : (2 * (l : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hl.ne')
    have hdiv : z ^ k = -((l - k : ℕ) : ℂ) / (2 * (l : ℂ)) := by
      rw [eq_div_iff h2lC]; linear_combination hzk_eq
    rw [hdiv]
    simp [rk]
  have hroot : 2 * z ^ l + z ^ (l - k) + 1 = 0 := (charPolyS_pair_isRoot_iff hk hkl z).mp hz
  have hsplit : z ^ l = z ^ (l - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hkl.le]
  have hfac_root : z ^ (l - k) * (2 * z ^ k + 1) = -1 := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (z ^ (l - k)) 2, mul_assoc, ← hsplit]
    linear_combination hroot
  have h2zk_ne : 2 * rk + 1 ≠ 0 := fun h0 ↦ by
    have h0C : 2 * z ^ k + 1 = 0 := by rw [hzk_real]; exact_mod_cast h0
    rw [h0C, mul_zero] at hfac_root
    exact zero_ne_one (by linear_combination -hfac_root)
  let r_sub : ℝ := -1 / (2 * rk + 1)
  have hz_sub_real : z ^ (l - k) = (r_sub : ℂ) := by
    have h2zkC : 2 * z ^ k + 1 ≠ 0 := by rw [hzk_real]; exact_mod_cast h2zk_ne
    have hdiv : z ^ (l - k) = -1 / (2 * z ^ k + 1) := by rw [eq_div_iff h2zkC]; exact hfac_root
    rw [hdiv, hzk_real]
    simp [r_sub]
  let rl : ℝ := r_sub * rk
  have hzl_real : z ^ l = (rl : ℂ) := by rw [hsplit, hz_sub_real, hzk_real]; simp [rl]
  have hbez := Nat.gcd_eq_gcd_ab k l
  rw [hcop, Nat.cast_one] at hbez
  let a := Nat.gcdA k l
  let b := Nat.gcdB k l
  let r : ℝ := rk ^ a * rl ^ b
  have hz_real : z = (r : ℂ) := by
    calc
      z = z ^ (1 : ℤ) := (zpow_one z).symm
      _ = z ^ ((k : ℤ) * a + (l : ℤ) * b) := by rw [← hbez]
      _ = z ^ ((k : ℤ) * a) * z ^ ((l : ℤ) * b) := zpow_add₀ hz0 _ _
      _ = (z ^ k) ^ a * (z ^ l) ^ b := by rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = ((rk : ℂ) ^ a) * ((rl : ℂ) ^ b) := by rw [hzk_real, hzl_real]
      _ = (r : ℂ) := by simp [r]
  rcases le_or_gt 0 r with hr_nonneg | hr_neg
  · have hge1 : 1 ≤ 2 * r ^ l + r ^ (l - k) + 1 := by
      have hp1 : 0 ≤ r ^ l := pow_nonneg hr_nonneg l
      have hp2 : 0 ≤ r ^ (l - k) := pow_nonneg hr_nonneg (l - k)
      linarith
    have hreal_zero : (2 * r ^ l + r ^ (l - k) + 1 : ℝ) = 0 := by
      exact_mod_cast (show ((2 * r ^ l + r ^ (l - k) + 1 : ℝ) : ℂ) = 0 by
        simpa [hz_real] using hroot)
    linarith
  · have hq_mul := congrArg (Polynomial.eval z) (pairQuotPoly_mul_X_add_one hk hkl hk_odd hl_odd)
    rw [eval_mul, eval_add, eval_X, eval_one, hz.eq_zero, mul_eq_zero] at hq_mul
    have hq_zero : (pairQuotPoly k l).eval z = 0 :=
      hq_mul.resolve_right fun h ↦ hz_neg1 (eq_neg_of_add_eq_zero_left h)
    have hge1 := pairQuotPoly_eval_re_pos_of_nonpos hkl hr_neg.le
    rw [← hz_real, hq_zero, Complex.zero_re] at hge1
    linarith

/-- Every root of `charPolyS {k, l}` has multiplicity `1` when `0 < k < l`, `Nat.Coprime k l`,
and `k`, `l` are both odd. -/
theorem rootMultiplicity_charPolyS_pair_eq_one {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hk_odd : Odd k) (hl_odd : Odd l) {z : ℂ}
    (hz : (charPolyS ({k, l} : Finset ℕ)).IsRoot z) :
    (charPolyS ({k, l} : Finset ℕ)).rootMultiplicity z = 1 := by
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk (hk.trans hkl)
  have hpos : 0 < (charPolyS ({k, l} : Finset ℕ)).rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos (charPolyS_ne_zero hS)).mpr hz
  by_contra hne1
  have hge2 : 2 ≤ (charPolyS ({k, l} : Finset ℕ)).rootMultiplicity z := by omega
  rcases dvd_trans (pow_dvd_pow _ hge2) (Polynomial.pow_rootMultiplicity_dvd _ z) with ⟨q, hq⟩
  have hderiv : Polynomial.derivative (charPolyS ({k, l} : Finset ℕ)) =
      2 * (X - C z) * q + (X - C z) ^ 2 * Polynomial.derivative q := by
    rw [hq, derivative_mul, derivative_pow]
    simp only [derivative_X_sub_C, mul_one, Nat.add_one_sub_one, pow_one]
    rw [show (C ((2 : ℕ) : ℂ) : ℂ[X]) = 2 from by rw [Nat.cast_ofNat, map_ofNat]]
  have hdz : (Polynomial.derivative (charPolyS ({k, l} : Finset ℕ))).eval z = 0 := by
    rw [hderiv]; simp
  exact derivative_eval_ne_zero_of_isRoot_charPolyS_pair hk hkl hcop hk_odd hl_odd hz hdz

/-- When `0 < k < l`, `Nat.Coprime k l`, and both `k`, `l` are odd, `charPolyS {k, l}` is
separable (all complex roots are simple). -/
theorem separable_charPolyS_pair_of_odd {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hk_odd : Odd k) (hl_odd : Odd l) :
    Polynomial.Separable (charPolyS ({k, l} : Finset ℕ)) := by
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk (hk.trans hkl)
  refine (Polynomial.nodup_roots_iff_of_splits (charPolyS_ne_zero hS) (IsAlgClosed.splits _)).mp ?_
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_cases hz : (charPolyS ({k, l} : Finset ℕ)).IsRoot z
  · rw [rootMultiplicity_charPolyS_pair_eq_one hk hkl hcop hk_odd hl_odd hz]
  · rw [Polynomial.rootMultiplicity_eq_zero hz]; exact zero_le_one

/-- When `0 < k < l`, `Nat.Coprime k l`, and `k` and `l` are not both odd, `subtractionSeq {k, l}`
converges to `1 / 2`. -/
theorem tendsto_subtractionSeq_pair_half_of_not_both_odd {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hne : ¬ (Odd k ∧ Odd l)) :
    Tendsto (subtractionSeq ({k, l} : Finset ℕ)) atTop (nhds (1 / 2)) :=
  tendsto_subtractionSeq_half_of_forall_root_norm_lt_one (isSubtractionSet_pair hk (hk.trans hkl))
    (forall_root_norm_lt_one_pair_of_not_both_odd hk hkl hcop hne)

/-- When `0 < k < l`, `Nat.Coprime k l`, and `Even (k * l)`, `subtractionSeq {k, l}` converges to
`1 / 2`. -/
theorem tendsto_subtractionSeq_pair_half_of_even_mul {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (heven : Even (k * l)) :
    Tendsto (subtractionSeq ({k, l} : Finset ℕ)) atTop (nhds (1 / 2)) :=
  tendsto_subtractionSeq_half_of_forall_root_norm_lt_one (isSubtractionSet_pair hk (hk.trans hkl))
    (forall_root_norm_lt_one_pair_of_even_mul hk hkl hcop heven)

/-- When `0 < k < l`, `Nat.Coprime k l`, and `k % 2 ≠ l % 2`, `subtractionSeq {k, l}`
converges to `1 / 2`. -/
theorem tendsto_subtractionSeq_pair_half_of_mod_two_ne {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hmod : k % 2 ≠ l % 2) :
    Tendsto (subtractionSeq ({k, l} : Finset ℕ)) atTop (nhds (1 / 2)) := by
  refine tendsto_subtractionSeq_pair_half_of_not_both_odd hk hkl hcop fun ⟨hk_odd, hl_odd⟩ ↦ ?_
  apply hmod
  rw [Nat.odd_iff.mp hk_odd, Nat.odd_iff.mp hl_odd]

/-! ### 3. Alternating singleton sums and the Binet coefficient `alphaOnePair` -/

private lemma sum_neg_one_pow_range_of_even {m : ℕ} (hm : Even m) :
    ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j = 0 := by
  rcases hm with ⟨t, rfl⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show (t + 1) + (t + 1) = (t + t) + 2 by omega, Finset.sum_range_add, ih, zero_add,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hev : Even (t + t) := ⟨t, rfl⟩
    rw [pow_add (-1 : ℝ) (t + t) 1, pow_add (-1 : ℝ) (t + t) 0, hev.neg_one_pow]
    norm_num

private lemma sum_neg_one_pow_range_of_odd {m : ℕ} (hm : Odd m) :
    ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j = 1 := by
  rcases hm with ⟨t, rfl⟩
  rw [Finset.sum_range_succ, sum_neg_one_pow_range_of_even ⟨t, by ring⟩, zero_add]
  exact Even.neg_one_pow ⟨t, by ring⟩

private lemma sum_neg_one_pow_Ico_of_even {a b : ℕ} (hev : Even (b - a)) :
    ∑ i ∈ Finset.Ico a b, (-1 : ℝ) ^ i = 0 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [pow_add, ← Finset.mul_sum, sum_neg_one_pow_range_of_even hev, mul_zero]

private lemma even_odd_half_eq_nat_div (q : ℕ) :
    (if Even q then -((q : ℝ) / 2) else -(((q - 1 : ℕ) : ℝ) / 2)) = -(((q / 2 : ℕ) : ℝ)) := by
  by_cases hq : Even q
  · rw [ite_eq_left hq]
    rcases hq with ⟨t, rfl⟩
    rw [show (t + t) / 2 = t by omega]
    push_cast; ring
  · rw [ite_eq_right hq]
    rcases Nat.not_even_iff_odd.mp hq with ⟨t, rfl⟩
    rw [show (2 * t + 1) / 2 = t by omega, show 2 * t + 1 - 1 = 2 * t by omega]
    push_cast; ring

private lemma sum_alt_block {k : ℕ} (hk : 0 < k) (hk_odd : Odd k) (s : ℕ) :
    ∑ i ∈ Finset.Ico (s * k) ((s + 1) * k),
        (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) =
      if Even s then 0 else -1 := by
  rw [Finset.sum_Ico_eq_sum_range, show (s + 1) * k - s * k = k by rw [add_mul, one_mul]; omega]
  have hcongr : ∀ j ∈ Finset.range k,
      (-1 : ℝ) ^ (s * k + j) * ((1 + (-1 : ℝ) ^ ((s * k + j) / k + 1)) / 2) =
        (-1 : ℝ) ^ (s * k) * (-1 : ℝ) ^ j * ((1 + (-1 : ℝ) ^ (s + 1)) / 2) := by
    intro j hj
    have hdiv : (s * k + j) / k = s := by
      rw [add_comm, mul_comm, Nat.add_mul_div_left j s hk,
        Nat.div_eq_of_lt (Finset.mem_range.mp hj), zero_add]
    rw [hdiv, pow_add]
  rw [Finset.sum_congr rfl hcongr]
  by_cases hs : Even s
  · rw [ite_eq_left hs]
    simp [(hs.add_one).neg_one_pow]
  · have hs_odd : Odd s := Nat.not_even_iff_odd.mp hs
    rw [ite_eq_right hs]
    have hsum : ∑ j ∈ Finset.range k,
        (-1 : ℝ) ^ (s * k) * (-1 : ℝ) ^ j * ((1 + (-1 : ℝ) ^ (s + 1)) / 2) =
        (-1 : ℝ) ^ (s * k) * ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j := by
      rw [(hs_odd.add_odd odd_one).neg_one_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, (hs_odd.mul hk_odd).neg_one_pow, sum_neg_one_pow_range_of_odd hk_odd]
    norm_num

private lemma sum_if_even_neg_one (q : ℕ) :
    ∑ s ∈ Finset.range q, (if Even s then (0 : ℝ) else -1) = -(((q / 2 : ℕ) : ℝ)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hq : Even q
    · rw [ite_eq_left hq, add_zero]
      rcases hq with ⟨t, rfl⟩
      rw [show (t + t) / 2 = t by omega, show (t + t + 1) / 2 = t by omega]
    · rw [ite_eq_right hq]
      rcases Nat.not_even_iff_odd.mp hq with ⟨t, rfl⟩
      rw [show (2 * t + 1) / 2 = t by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega]
      push_cast; ring

private lemma sum_neg_one_pow_mul_singleton_mul {k : ℕ} (hk : 0 < k) (hk_odd : Odd k) (q : ℕ) :
    ∑ i ∈ Finset.range (q * k), (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) =
      -(((q / 2 : ℕ) : ℝ)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hle : q * k ≤ (q + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ q)
    rw [← Finset.sum_range_add_sum_Ico _ hle, ih, sum_alt_block hk hk_odd q,
      ← sum_if_even_neg_one q, ← sum_if_even_neg_one (q + 1), Finset.sum_range_succ]

/-- Simplified `ℕ`-division form of `sum_neg_one_pow_mul_singleton_range`. -/
theorem sum_neg_one_pow_mul_singleton_range_eq_nat_div {k l : ℕ} (hk : 0 < k)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    ∑ i ∈ Finset.range l, (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) =
      -(((l / k / 2 : ℕ) : ℝ)) := by
  let q := l / k
  have hle : q * k ≤ l := Nat.div_mul_le_self l k
  rw [← Finset.sum_range_add_sum_Ico _ hle, sum_neg_one_pow_mul_singleton_mul hk hk_odd q]
  have htail : ∑ i ∈ Finset.Ico (q * k) l,
      (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) = 0 := by
    have hdiv_eq : ∀ i ∈ Finset.Ico (q * k) l, i / k = q := fun i hi ↦ by
      rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
      have hdm : k * q + l % k = l := Nat.div_add_mod l k
      have hmod := Nat.mod_lt l hk
      have hl_lt : l < k * (q + 1) := by nlinarith
      have h1 : q ≤ i / k := (Nat.le_div_iff_mul_le hk).mpr hlo
      have h2 : i / k < q + 1 := Nat.div_lt_of_lt_mul (hhi.trans hl_lt)
      omega
    by_cases hq : Even q
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hdiv_eq i hi, (hq.add_one).neg_one_pow]; ring
    · have hq_odd : Odd q := Nat.not_even_iff_odd.mp hq
      have hcongr : ∀ i ∈ Finset.Ico (q * k) l,
          (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) = (-1 : ℝ) ^ i := fun i hi ↦ by
        rw [hdiv_eq i hi, (hq_odd.add_odd odd_one).neg_one_pow]; ring
      rw [Finset.sum_congr rfl hcongr]
      exact sum_neg_one_pow_Ico_of_even (odd_sub_odd hl_odd (hq_odd.mul hk_odd) hle)
  rw [htail, add_zero]

/-- For `0 < k` with `Odd k` and `Odd l`, the alternating sum of singleton winning probabilities
over `range l` equals `-(l / k) / 2` when `l / k` is even and `-((l / k) - 1) / 2` when `l / k`
is odd. -/
theorem sum_neg_one_pow_mul_singleton_range {k l : ℕ} (hk : 0 < k)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    ∑ i ∈ Finset.range l, (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) =
      if Even (l / k) then -((l / k : ℕ) : ℝ) / 2
      else -(((l / k : ℕ) - 1 : ℕ) : ℝ) / 2 := by
  rw [sum_neg_one_pow_mul_singleton_range_eq_nat_div hk hk_odd hl_odd, ← even_odd_half_eq_nat_div]
  split_ifs <;> ring

/-- For `0 < k < l` with `Odd k` and `Odd l`, the alternating sum of singleton winning
probabilities over `Ico (l - k) l` vanishes identically. -/
theorem sum_neg_one_pow_mul_singleton_Ico {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    ∑ i ∈ Finset.Ico (l - k) l, (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) = 0 := by
  let q := l / k
  have hq_pos : 0 < q := Nat.div_pos hkl.le hk
  have hdm : k * q + l % k = l := Nat.div_add_mod l k
  have hmod := Nat.mod_lt l hk
  have hle1 : l - k ≤ q * k := by
    have h1 : l ≤ q * k + k := by nlinarith
    omega
  have hle2 : q * k ≤ l := Nat.div_mul_le_self l k
  have hsplit : Finset.Ico (l - k) l = Finset.Ico (l - k) (q * k) ∪ Finset.Ico (q * k) l :=
    (Finset.Ico_union_Ico_eq_Ico hle1 hle2).symm
  rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive (l - k) (q * k) l)]
  have hdiv_left : ∀ i ∈ Finset.Ico (l - k) (q * k), i / k = q - 1 := fun i hi ↦ by
    rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
    have hq_mul : (q - 1) * k + k = q * k := by
      rw [← add_one_mul, show q - 1 + 1 = q by omega]
    have hsub_le : (q - 1) * k ≤ l - k := by
      have h1 : (q - 1) * k + k ≤ l := by nlinarith
      omega
    have h1 : q - 1 ≤ i / k := (Nat.le_div_iff_mul_le hk).mpr (hsub_le.trans hlo)
    have h2 : i / k < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    omega
  have hdiv_right : ∀ i ∈ Finset.Ico (q * k) l, i / k = q := fun i hi ↦ by
    rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
    have hl_lt : l < k * (q + 1) := by nlinarith
    have h1 : q ≤ i / k := (Nat.le_div_iff_mul_le hk).mpr hlo
    have h2 : i / k < q + 1 := Nat.div_lt_of_lt_mul (hhi.trans hl_lt)
    omega
  have hev_sub : Even (l - k) := odd_sub_odd hl_odd hk_odd hkl.le
  by_cases hq : Even q
  · have hleft : ∑ i ∈ Finset.Ico (l - k) (q * k),
        (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) = 0 := by
      have hcongr : ∀ i ∈ Finset.Ico (l - k) (q * k),
          (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) = (-1 : ℝ) ^ i := fun i hi ↦ by
        rw [hdiv_left i hi, Nat.sub_add_cancel hq_pos, hq.neg_one_pow]; ring
      rw [Finset.sum_congr rfl hcongr]
      exact sum_neg_one_pow_Ico_of_even (even_sub_even (hq.mul_right k) hev_sub hle1)
    have hright : ∑ i ∈ Finset.Ico (q * k) l,
        (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hdiv_right i hi, (hq.add_one).neg_one_pow]; ring
    rw [hleft, hright, add_zero]
  · have hq_odd : Odd q := Nat.not_even_iff_odd.mp hq
    have hleft : ∑ i ∈ Finset.Ico (l - k) (q * k),
        (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hdiv_left i hi, Nat.sub_add_cancel hq_pos, hq_odd.neg_one_pow]; ring
    have hright : ∑ i ∈ Finset.Ico (q * k) l,
        (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) = 0 := by
      have hcongr : ∀ i ∈ Finset.Ico (q * k) l,
          (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) = (-1 : ℝ) ^ i := fun i hi ↦ by
        rw [hdiv_right i hi, (hq_odd.add_odd odd_one).neg_one_pow]; ring
      rw [Finset.sum_congr rfl hcongr]
      exact sum_neg_one_pow_Ico_of_even (odd_sub_odd hl_odd (hq_odd.mul hk_odd) hle2)
    rw [hleft, hright, zero_add]

/-- The corrected Binet coefficient `α₁` of `(-1) ^ n` for an odd coprime pair `{k, l}`,
equal to `-(⌊(l / k) / 2⌋ + 1) / (l + k)`. -/
@[expose]
noncomputable def alphaOnePair (k l : ℕ) : ℝ :=
  if Even (l / k) then
    (-((l / k : ℕ) : ℝ) / 2 - 1) / ((l + k : ℕ) : ℝ)
  else
    (-(((l / k : ℕ) - 1 : ℕ) : ℝ) / 2 - 1) / ((l + k : ℕ) : ℝ)

/-- Definitional formula for `alphaOnePair`. -/
theorem alphaOnePair_def (k l : ℕ) :
    alphaOnePair k l =
      if Even (l / k) then
        (-((l / k : ℕ) : ℝ) / 2 - 1) / ((l + k : ℕ) : ℝ)
      else
        (-(((l / k : ℕ) - 1 : ℕ) : ℝ) / 2 - 1) / ((l + k : ℕ) : ℝ) :=
  rfl

/-- Simplified `ℕ`-division formula `alphaOnePair k l = -(⌊(l / k) / 2⌋ + 1) / (l + k)`. -/
theorem alphaOnePair_eq_nat_div (k l : ℕ) :
    alphaOnePair k l = -((((l / k / 2 : ℕ) : ℝ) + 1) / ((l + k : ℕ) : ℝ)) := by
  have h := even_odd_half_eq_nat_div (l / k)
  rw [alphaOnePair_def]
  split_ifs at h ⊢
  · linear_combination (h / ((l + k : ℕ) : ℝ))
  · linear_combination (h / ((l + k : ℕ) : ℝ))

/-- For `0 < k` and `0 < l`, `alphaOnePair k l` is strictly negative. -/
theorem alphaOnePair_neg {k l : ℕ} (hk : 0 < k) (hl : 0 < l) : alphaOnePair k l < 0 := by
  rw [alphaOnePair_eq_nat_div]
  have hden : (0 : ℝ) < ((l + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum : (0 : ℝ) < ((l / k / 2 : ℕ) : ℝ) + 1 := by positivity
  linarith [div_pos hnum hden]

/-- For `0 < k` and `0 < l`, `alphaOnePair k l` is nonzero. -/
theorem alphaOnePair_ne_zero {k l : ℕ} (hk : 0 < k) (hl : 0 < l) : alphaOnePair k l ≠ 0 :=
  (alphaOnePair_neg hk hl).ne

/-- Exact evaluation of `alphaOnePair k l` from the Lagrange `L₀`-weighted initial conditions
`subtractionSeq {k, l} i - 1 / 2` for `0 ≤ i < l`. -/
theorem alphaOnePair_eq_sum {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    alphaOnePair k l =
      (1 / ((l + k : ℕ) : ℝ)) *
        (∑ i ∈ Finset.range (l - k),
            (-1 : ℝ) ^ i * (subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2) +
          2 * ∑ i ∈ Finset.Ico (l - k) l,
            (-1 : ℝ) ^ i * (subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2)) := by
  have hle : l - k ≤ l := Nat.sub_le l k
  have hseq : ∀ i < l, subtractionSeq ({k, l} : Finset ℕ) i =
      (1 + (-1 : ℝ) ^ (i / k + 1)) / 2 := fun i hi ↦ by
    rw [subtractionSeq_step_pair hk hkl i, ite_eq_left hi]
  have hev_sub : Even (l - k) := odd_sub_odd hl_odd hk_odd hkl.le
  have hhalf1 : ∑ i ∈ Finset.range (l - k), (-1 : ℝ) ^ i * (1 / 2 : ℝ) = 0 := by
    rw [← Finset.sum_mul, sum_neg_one_pow_range_of_even hev_sub, zero_mul]
  have hhalf2 : ∑ i ∈ Finset.Ico (l - k) l, (-1 : ℝ) ^ i * (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Finset.sum_mul]
    have hico_succ : Finset.Ico (l - k) l = insert (l - k) (Finset.Ico (l - k + 1) l) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hev_tail : Even (l - (l - k + 1)) := by rcases hk_odd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    rw [hico_succ, Finset.sum_insert (by simp), sum_neg_one_pow_Ico_of_even hev_tail,
      add_zero, hev_sub.neg_one_pow, one_mul]
  have hs1 : ∑ i ∈ Finset.range (l - k),
        (-1 : ℝ) ^ i * (subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2) =
      ∑ i ∈ Finset.range (l - k), (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) := by
    have hsub : ∑ i ∈ Finset.range (l - k),
          (-1 : ℝ) ^ i * (subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2) =
        ∑ i ∈ Finset.range (l - k), (-1 : ℝ) ^ i * subtractionSeq ({k, l} : Finset ℕ) i -
          ∑ i ∈ Finset.range (l - k), (-1 : ℝ) ^ i * (1 / 2 : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub, hhalf1, sub_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hseq i ((Finset.mem_range.mp hi).trans_le hle)]
  have hs2 : ∑ i ∈ Finset.Ico (l - k) l,
        (-1 : ℝ) ^ i * (subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2) =
      ∑ i ∈ Finset.Ico (l - k) l, (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) - 1 / 2 := by
    have hsub : ∑ i ∈ Finset.Ico (l - k) l,
          (-1 : ℝ) ^ i * (subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2) =
        ∑ i ∈ Finset.Ico (l - k) l, (-1 : ℝ) ^ i * subtractionSeq ({k, l} : Finset ℕ) i -
          ∑ i ∈ Finset.Ico (l - k) l, (-1 : ℝ) ^ i * (1 / 2 : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub, hhalf2]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hseq i (Finset.mem_Ico.mp hi).2]
  rw [hs1, hs2]
  have hcomb : ∑ i ∈ Finset.range (l - k), (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) +
      2 * (∑ i ∈ Finset.Ico (l - k) l,
        (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) - 1 / 2) =
      ∑ i ∈ Finset.range l, (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) +
        ∑ i ∈ Finset.Ico (l - k) l, (-1 : ℝ) ^ i * ((1 + (-1 : ℝ) ^ (i / k + 1)) / 2) - 1 := by
    rw [← Finset.sum_range_add_sum_Ico _ hle]; ring
  rw [hcomb, sum_neg_one_pow_mul_singleton_range_eq_nat_div hk hk_odd hl_odd,
    sum_neg_one_pow_mul_singleton_Ico hk hkl hk_odd hl_odd, add_zero, alphaOnePair_eq_nat_div]
  ring

/-- Complex inner-product identity expressing `alphaOnePair k l` via the coefficients of
`pairQuotPoly k l`. -/
theorem alphaOnePair_eq_pairQuotPoly_sum {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l) :
    (alphaOnePair k l : ℂ) =
      (∑ i ∈ Finset.range l,
          (pairQuotPoly k l).coeff i * ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ)) /
        ((l + k : ℕ) : ℂ) := by
  have hle : l - k ≤ l := Nat.sub_le l k
  have hC := congrArg (Complex.ofReal) (alphaOnePair_eq_sum hk hkl hk_odd hl_odd)
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_neg] at hC
  rw [hC, one_div_mul_eq_div]
  congr 1
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  have hs1 : ∑ i ∈ Finset.range (l - k),
        (pairQuotPoly k l).coeff i * ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ) =
      ∑ i ∈ Finset.range (l - k),
        (-1 : ℂ) ^ i * ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [pairQuotPoly_coeff k l i, ite_eq_left (Finset.mem_range.mp hi)]
  have hs2 : ∑ i ∈ Finset.Ico (l - k) l,
        (pairQuotPoly k l).coeff i * ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ) =
      2 * ∑ i ∈ Finset.Ico (l - k) l,
        (-1 : ℂ) ^ i * ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    rw [pairQuotPoly_coeff k l i, ite_eq_right (not_lt.mpr h1), ite_eq_left h2]
    ring
  rw [hs1, hs2]

/-! ### 4. Lagrange/Vandermonde Binet extraction and odd-odd subsequence limits -/

/-- When `0 < k < l`, `Nat.Coprime k l`, and both `k`, `l` are odd, there exists an injective
enumeration `lam` of the `l` simple roots of `(subtractionRecurrence {k, l}).charPoly` with
an index `i₀` satisfying `lam i₀ = -1` and `‖lam j‖ < 1` for all `j ≠ i₀`. -/
theorem exists_roots_enumeration_charPoly_pair_of_odd {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hk_odd : Odd k) (hl_odd : Odd l) :
    ∃ (lam : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order → ℂ)
      (i₀ : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order),
      Function.Injective lam ∧ lam i₀ = -1 ∧
        (subtractionRecurrence ({k, l} : Finset ℕ)).charPoly = ∏ j, (X - C (lam j)) ∧
        ∀ j, j ≠ i₀ → ‖lam j‖ < 1 := by
  classical
  have hl : 0 < l := hk.trans hkl
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk hl
  set χ := charPolyS ({k, l} : Finset ℕ)
  have hχ_ne : χ ≠ 0 := charPolyS_ne_zero hS
  have hsep : χ.Separable := separable_charPolyS_pair_of_odd hk hkl hcop hk_odd hl_odd
  have hsplit : χ.Splits := IsAlgClosed.splits χ
  have hnodup : χ.roots.Nodup := Polynomial.nodup_roots hsep
  have hroots_card : χ.roots.toFinset.card = l := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
      charPolyS_natDegree hS, pair_max' hkl hS.nonempty]
  have hmem : (-1 : ℂ) ∈ χ.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hχ_ne]
    exact charPolyS_pair_eval_neg_one hk hkl hk_odd hl_odd
  have hord : (subtractionRecurrence ({k, l} : Finset ℕ)).order = l :=
    subtractionRecurrence_pair_order hk hkl
  have htoFinset_card : Fintype.card (χ.roots.toFinset) =
      (subtractionRecurrence ({k, l} : Finset ℕ)).order := by
    rw [Fintype.card_coe, hroots_card, hord]
  let e := (Fintype.equivFinOfCardEq htoFinset_card).symm
  let lam : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order → ℂ := fun j ↦ (e j).1
  let i₀ : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order := e.symm ⟨-1, hmem⟩
  refine ⟨lam, i₀, fun a b hab ↦ e.injective (Subtype.ext hab), by simp [lam, i₀], ?_, ?_⟩
  · have hprod_roots : (∏ r ∈ χ.roots.toFinset, (X - C r)) = C (χ.leadingCoeff⁻¹) * χ := by
      have hmult : χ = C χ.leadingCoeff * (χ.roots.map (fun r ↦ X - C r)).prod :=
        hsplit.eq_prod_roots
      have hfin : (χ.roots.map (fun r ↦ X - C r)).prod =
          ∏ r ∈ χ.roots.toFinset, (X - C r) := by
        symm
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr hnodup]
      rw [hfin] at hmult
      have hlead : χ.leadingCoeff = 2 := by
        rw [charPolyS_leadingCoeff hS, pair_card_eq_two hkl]; norm_num
      calc
        ∏ r ∈ χ.roots.toFinset, (X - C r)
            = C (χ.leadingCoeff⁻¹) * (C χ.leadingCoeff * ∏ r ∈ χ.roots.toFinset, (X - C r)) := by
              rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hlead ▸ two_ne_zero), C_1, one_mul]
        _ = C (χ.leadingCoeff⁻¹) * χ := by rw [← hmult]
    have hprod_bij : ∏ j, (X - C (lam j)) = ∏ r ∈ χ.roots.toFinset, (X - C r) :=
      (Fintype.prod_equiv e _ (fun r ↦ X - C r.1) fun _ ↦ rfl).trans
        (Finset.prod_coe_sort χ.roots.toFinset (fun r ↦ X - C r))
    rw [hprod_bij, hprod_roots, charPoly_subtractionRecurrence hS, charPolyS_leadingCoeff hS,
      pair_card_eq_two hkl]
  · intro j hj
    have hne : lam j ≠ -1 := fun heq ↦
      hj (e.injective (Subtype.ext (by simpa [lam, i₀] using heq)))
    have hj_root : χ.IsRoot (lam j) :=
      (Polynomial.mem_roots hχ_ne).mp (Multiset.mem_toFinset.mp (e j).2)
    rcases norm_lt_one_or_eq_neg_one_charPolyS_pair hk hkl hcop hj_root with hlt | ⟨heq, _⟩
    · exact hlt
    · exact absurd heq hne

/-- The Lagrange basis polynomial at `-1` for any injective root enumeration of
`(subtractionRecurrence {k, l}).charPoly` equals `C (1 / (l + k)) * pairQuotPoly k l`. -/
theorem lagrange_basis_charPolyS_pair {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l)
    {lam : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order → ℂ}
    {i₀ : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order}
    (hlam : Function.Injective lam) (hi₀ : lam i₀ = -1)
    (hchar : (subtractionRecurrence ({k, l} : Finset ℕ)).charPoly = ∏ j, (X - C (lam j))) :
    Lagrange.basis Finset.univ lam i₀ = C (1 / ((l + k : ℕ) : ℂ)) * pairQuotPoly k l := by
  classical
  have hl : 0 < l := hk.trans hkl
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk hl
  have hord : (subtractionRecurrence ({k, l} : Finset ℕ)).order = l :=
    subtractionRecurrence_pair_order hk hkl
  let univFin : Finset (Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order) := Finset.univ
  have hdeg_L : (Lagrange.basis univFin lam i₀).degree < (univFin.card : ℕ) := by
    rw [Lagrange.degree_basis (hlam.injOn) (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, hord]
    simp only [Nat.cast_withBot, WithBot.coe_lt_coe]
    exact Nat.pred_lt hl.ne'
  have hlk_ne : ((l + k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg_Q : (C (1 / ((l + k : ℕ) : ℂ)) * pairQuotPoly k l).degree < (univFin.card : ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin, hord, degree_C_mul (one_div_ne_zero hlk_ne)]
    exact pairQuotPoly_degree_lt hkl.le
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq univFin (hlam.injOn) hdeg_L hdeg_Q ?_
  intro j _
  by_cases hj : j = i₀
  · subst hj
    rw [Lagrange.eval_basis_self (hlam.injOn) (Finset.mem_univ j), eval_mul, eval_C, hi₀,
      pairQuotPoly_eval_neg_one hkl.le, one_div_mul_cancel hlk_ne]
  · rw [Lagrange.eval_basis_of_ne (Ne.symm hj) (Finset.mem_univ j), eval_mul, eval_C]
    have hroot_rec : (subtractionRecurrence ({k, l} : Finset ℕ)).charPoly.IsRoot (lam j) := by
      rw [Polynomial.IsRoot, hchar, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hroot_χ : (charPolyS ({k, l} : Finset ℕ)).IsRoot (lam j) :=
      (isRoot_subtractionRecurrence_iff hS (lam j)).mp hroot_rec
    have hq_mul := congrArg (Polynomial.eval (lam j))
      (pairQuotPoly_mul_X_add_one hk hkl hk_odd hl_odd)
    rw [eval_mul, eval_add, eval_X, eval_one, hroot_χ.eq_zero, mul_eq_zero] at hq_mul
    have hne : lam j + 1 ≠ 0 := fun h0 ↦
      hj (hlam (by rw [hi₀]; exact eq_neg_of_add_eq_zero_left h0))
    rw [hq_mul.resolve_right hne, mul_zero]

/-- Invertibility of the transposed Vandermonde matrix `(Matrix.vandermonde lam)ᵀ` and unique
Binet recovery with `A i₀ = alphaOnePair k l` for any injective root enumeration `lam` with
`lam i₀ = -1`. -/
theorem existsUnique_binetCoeff_charPoly_pair {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l)
    {lam : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order → ℂ}
    {i₀ : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order}
    (hlam : Function.Injective lam) (hi₀ : lam i₀ = -1)
    (hchar : (subtractionRecurrence ({k, l} : Finset ℕ)).charPoly = ∏ j, (X - C (lam j))) :
    IsUnit (Matrix.vandermonde lam)ᵀ.det ∧
      ∃! A : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order → ℂ,
        (∀ n : ℕ, ((subtractionSeq ({k, l} : Finset ℕ) n - 1 / 2 : ℝ) : ℂ) =
          LinearRecurrence.binetSeq A lam n) ∧ A i₀ = (alphaOnePair k l : ℂ) := by
  have hl : 0 < l := hk.trans hkl
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk hl
  have hunit : IsUnit (Matrix.vandermonde lam)ᵀ.det :=
    LinearRecurrence.isUnit_det_vandermonde_transpose_iff.mpr hlam
  let u : ℕ → ℂ := fun n ↦ ((subtractionSeq ({k, l} : Finset ℕ) n - 1 / 2 : ℝ) : ℂ)
  have hu : (subtractionRecurrence ({k, l} : Finset ℕ)).IsSolution u :=
    isSolution_subtractionSeq_sub_half hS
  obtain ⟨A, hA_seq, hA_uniq⟩ :=
    LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod hlam hchar hu
  have hA_i₀ : A i₀ = (alphaOnePair k l : ℂ) := by
    let Q := pairQuotPoly k l
    have hsum_swap :
        ∑ i ∈ Finset.range l, Q.coeff i * u i =
          ∑ j : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order, A j * Q.eval (lam j) := by
      have hcongr1 : ∀ i ∈ Finset.range l, Q.coeff i * u i =
            ∑ j : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order,
              A j * (Q.coeff i * lam j ^ i) := fun i _ ↦ by
        rw [hA_seq i, LinearRecurrence.binetSeq_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hcongr1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      conv_rhs => rw [show Q = pairQuotPoly k l from rfl, pairQuotPoly_eq_sum_range_coeff k l]
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    have hQ_eval : ∀ j : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order,
        Q.eval (lam j) = if j = i₀ then ((l + k : ℕ) : ℂ) else 0 := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; rw [ite_eq_left rfl, hi₀, pairQuotPoly_eval_neg_one hkl.le]
      · rw [ite_eq_right hj]
        have hroot_rec : (subtractionRecurrence ({k, l} : Finset ℕ)).charPoly.IsRoot (lam j) := by
          rw [Polynomial.IsRoot, hchar, eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
        have hroot_χ : (charPolyS ({k, l} : Finset ℕ)).IsRoot (lam j) :=
          (isRoot_subtractionRecurrence_iff hS (lam j)).mp hroot_rec
        have hq_mul := congrArg (Polynomial.eval (lam j))
          (pairQuotPoly_mul_X_add_one hk hkl hk_odd hl_odd)
        rw [eval_mul, eval_add, eval_X, eval_one, hroot_χ.eq_zero, mul_eq_zero] at hq_mul
        have hne : lam j + 1 ≠ 0 := fun h0 ↦
          hj (hlam (by rw [hi₀]; exact eq_neg_of_add_eq_zero_left h0))
        exact hq_mul.resolve_right hne
    have hcollapse :
        ∑ j : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order, A j * Q.eval (lam j) =
          A i₀ * ((l + k : ℕ) : ℂ) := by simp [hQ_eval]
    rw [hcollapse] at hsum_swap
    have hlk_ne : ((l + k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [alphaOnePair_eq_pairQuotPoly_sum hk hkl hk_odd hl_odd]
    change A i₀ = (∑ i ∈ Finset.range l, Q.coeff i * u i) / ((l + k : ℕ) : ℂ)
    rw [hsum_swap, mul_div_cancel_right₀ _ hlk_ne]
  exact ⟨hunit, ⟨A, ⟨hA_seq, hA_i₀⟩, fun B ⟨hB_seq, _⟩ ↦ hA_uniq B hB_seq⟩⟩

/-- Explicit inverse Vandermonde and Lagrange inner-product recovery of `alphaOnePair k l` as the
Binet coefficient of `lam i₀ = -1` when `0 < k < l` and both `k`, `l` are odd. -/
theorem binetCoeff_eq_inv_vandermonde_charPoly_pair {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk_odd : Odd k) (hl_odd : Odd l)
    {lam : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order → ℂ}
    {i₀ : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order}
    (hlam : Function.Injective lam) (hi₀ : lam i₀ = -1)
    (hchar : (subtractionRecurrence ({k, l} : Finset ℕ)).charPoly = ∏ j, (X - C (lam j))) :
    (((Matrix.vandermonde lam)ᵀ)⁻¹.mulVec
        (fun i ↦ ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ))) i₀ =
      (alphaOnePair k l : ℂ) ∧
      ∑ i : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order,
          (Lagrange.basis Finset.univ lam i₀).coeff i *
            ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ) =
        (alphaOnePair k l : ℂ) := by
  obtain ⟨_, A, ⟨hA_seq, hA_i₀⟩, _⟩ :=
    existsUnique_binetCoeff_charPoly_pair hk hkl hk_odd hl_odd hlam hi₀ hchar
  refine ⟨?_, ?_⟩
  · have hinv := LinearRecurrence.binetCoeff_eq_inv_vandermonde_transpose_mulVec A hlam
    have hfun : (fun i : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order ↦
        LinearRecurrence.binetSeq A lam i) =
        fun i : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order ↦
          ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ) :=
      funext fun i ↦ (hA_seq i).symm
    rw [← hfun]
    exact (congrFun hinv i₀).symm.trans hA_i₀
  · have hlag := lagrange_basis_charPolyS_pair hk hkl hk_odd hl_odd hlam hi₀ hchar
    have hord : (subtractionRecurrence ({k, l} : Finset ℕ)).order = l :=
      subtractionRecurrence_pair_order hk hkl
    have hsum : ∑ i : Fin (subtractionRecurrence ({k, l} : Finset ℕ)).order,
          (Lagrange.basis Finset.univ lam i₀).coeff i *
            ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ) =
        ∑ i ∈ Finset.range l, (1 / ((l + k : ℕ) : ℂ)) * (pairQuotPoly k l).coeff i *
          ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ) := by
      have hcast := Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ (Lagrange.basis Finset.univ lam i₀).coeff i *
          ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ))
        (subtractionRecurrence ({k, l} : Finset ℕ)).order
      rw [hcast]
      simp_rw [hlag, coeff_C_mul]
      rw [hord]
    rw [hsum]
    have hfact : ∑ i ∈ Finset.range l, (1 / ((l + k : ℕ) : ℂ)) * (pairQuotPoly k l).coeff i *
          ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ) =
        (∑ i ∈ Finset.range l, (pairQuotPoly k l).coeff i *
          ((subtractionSeq ({k, l} : Finset ℕ) i - 1 / 2 : ℝ) : ℂ)) / ((l + k : ℕ) : ℂ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfact, ← alphaOnePair_eq_pairQuotPoly_sum hk hkl hk_odd hl_odd]

private lemma aeval_funLeft_pow_seq (f : ℂ[X]) (r : ℂ) (n : ℕ) :
    Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) f (fun m ↦ r ^ m) n = f.eval r * r ^ n := by
  have hshift : ∀ k : ℕ, ((LinearMap.funLeft ℂ ℂ Nat.succ ^ k) (fun m ↦ r ^ m)) n =
      r ^ k * r ^ n := fun k ↦ by
    rw [LinearRecurrence.funLeft_succ_pow_apply]
    dsimp only
    rw [pow_add, mul_comm]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow f]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hshift]
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma aeval_pairQuotPoly_apply (k l : ℕ) (u : ℕ → ℂ) (n : ℕ) :
    Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) (pairQuotPoly k l) u n =
      ∑ i ∈ Finset.range l, (pairQuotPoly k l).coeff i * u (n + i) := by
  conv_lhs => rw [pairQuotPoly_eq_sum_range_coeff k l]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, LinearRecurrence.funLeft_succ_pow_apply]

/-- When `0 < k < l`, `Nat.Coprime k l`, and both `k`, `l` are odd,
`subtractionSeq {k, l} n - 1 / 2 - alphaOnePair k l * (-1) ^ n → 0` as `n → ∞`. -/
theorem tendsto_subtractionSeq_pair_sub_alphaOnePair_zero {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hk_odd : Odd k) (hl_odd : Odd l) :
    Tendsto (fun n : ℕ ↦
        subtractionSeq ({k, l} : Finset ℕ) n - 1 / 2 - alphaOnePair k l * (-1 : ℝ) ^ n)
      atTop (nhds 0) := by
  have hl : 0 < l := hk.trans hkl
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk hl
  set T : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ
  set Q : ℂ[X] := pairQuotPoly k l
  set P : ℂ[X] := C (1 / 2 : ℂ) * Q
  have hQ_deg : Q.natDegree = l - 1 := by
    apply le_antisymm
    · refine Nat.le_pred_of_lt ?_
      by_cases hq0 : Q = 0
      · rw [hq0, natDegree_zero]; exact hl
      · exact (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (pairQuotPoly_degree_lt hkl.le)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [pairQuotPoly_coeff k l (l - 1), ite_eq_right (by omega),
        ite_eq_left (Nat.sub_lt hl one_pos)]
      exact mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))
  have hQ_lead : Q.leadingCoeff = 2 := by
    rw [Polynomial.leadingCoeff, hQ_deg, pairQuotPoly_coeff k l (l - 1),
      ite_eq_right (by omega), ite_eq_left (Nat.sub_lt hl one_pos)]
    have hev : Even (l - 1) := by rcases hl_odd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    rw [hev.neg_one_pow, mul_one]
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hQ_lead]; norm_num
  let u : ℕ → ℂ := fun n ↦ ((subtractionSeq ({k, l} : Finset ℕ) n - 1 / 2 : ℝ) : ℂ)
  let α : ℂ := (alphaOnePair k l : ℂ)
  let w : ℕ → ℂ := fun n ↦ u n - α * (-1 : ℂ) ^ n
  have hu_sol : (subtractionRecurrence ({k, l} : Finset ℕ)).IsSolution u :=
    isSolution_subtractionSeq_sub_half hS
  have hχ_u : Polynomial.aeval T (charPolyS ({k, l} : Finset ℕ)) u = 0 := by
    have hrec := (LinearRecurrence.isSolution_ofMonic_iff (charPolyS_monic_scaled hS)).mp hu_sol
    rw [map_mul, mul_apply_eq_comp] at hrec
    have hcard_ne : (({k, l} : Finset ℕ).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hS.card_pos.ne'
    ext n
    have hn := congrArg (fun f : ℕ → ℂ ↦ (({k, l} : Finset ℕ).card : ℂ) * f n) hrec
    simp only [Polynomial.aeval_C, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, mul_zero] at hn
    rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul] at hn
    exact hn
  set v : ℕ → ℂ := Polynomial.aeval T Q u
  have hv_step : ∀ n : ℕ, v (n + 1) = -v n := fun n ↦ by
    have hmul : ((X : ℂ[X]) + 1) * Q = charPolyS ({k, l} : Finset ℕ) := by
      rw [mul_comm]; exact pairQuotPoly_mul_X_add_one hk hkl hk_odd hl_odd
    have hv_zero : (Polynomial.aeval T ((X : ℂ[X]) + 1) (Polynomial.aeval T Q u)) n = 0 := by
      rw [← mul_apply_eq_comp, ← map_mul, hmul, hχ_u, Pi.zero_apply]
    have hv_add : v (n + 1) + v n = 0 := by
      simpa [T, v, map_add, Polynomial.aeval_X, map_one, LinearMap.add_apply,
        LinearMap.funLeft_apply] using hv_zero
    exact eq_neg_of_add_eq_zero_left hv_add
  have hv_eq : ∀ n : ℕ, v n = (-1 : ℂ) ^ n * v 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [hv_step n, ih, pow_succ]; ring
  have hv0 : v 0 = ((l + k : ℕ) : ℂ) * α := by
    change Polynomial.aeval T Q u 0 = ((l + k : ℕ) : ℂ) * α
    rw [aeval_pairQuotPoly_apply k l u 0]
    simp only [zero_add]
    have hα := alphaOnePair_eq_pairQuotPoly_sum hk hkl hk_odd hl_odd
    have hlk_ne : ((l + k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show α = (alphaOnePair k l : ℂ) from rfl, hα, mul_div_cancel₀ _ hlk_ne]
  have hw_aeval_Q : Polynomial.aeval T Q w = 0 := by
    rw [show w = u - fun n ↦ α * (-1 : ℂ) ^ n from rfl, map_sub]
    ext n
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    change v n = (Polynomial.aeval T Q (α • (fun m : ℕ ↦ (-1 : ℂ) ^ m))) n
    rw [map_smul, Pi.smul_apply, smul_eq_mul, aeval_funLeft_pow_seq Q (-1) n,
      pairQuotPoly_eval_neg_one hkl.le, hv_eq n, hv0]
    ring
  have hw_sol : (LinearRecurrence.ofMonic P).IsSolution w := by
    rw [LinearRecurrence.isSolution_ofMonic_iff hP_monic]
    change Polynomial.aeval T (C (1 / 2 : ℂ) * Q) w = 0
    rw [map_mul, mul_apply_eq_comp, hw_aeval_Q, map_zero]
  have hP_roots : ∀ z : ℂ, (LinearRecurrence.ofMonic P).charPoly.IsRoot z → ‖z‖ < 1 := by
    intro z hz
    rw [LinearRecurrence.charPoly_ofMonic hP_monic, Polynomial.IsRoot, eval_mul, eval_C,
      mul_eq_zero, or_iff_right (by norm_num)] at hz
    have hz_χ : (charPolyS ({k, l} : Finset ℕ)).IsRoot z := by
      have hmul := congrArg (Polynomial.eval z) (pairQuotPoly_mul_X_add_one hk hkl hk_odd hl_odd)
      rw [eval_mul, hz, zero_mul] at hmul
      exact hmul.symm
    rcases norm_lt_one_or_eq_neg_one_charPolyS_pair hk hkl hcop hz_χ with hlt | ⟨heq, _⟩
    · exact hlt
    · exfalso
      rw [heq, pairQuotPoly_eval_neg_one hkl.le] at hz
      exact (Nat.cast_ne_zero.mpr (by omega) : ((l + k : ℕ) : ℂ) ≠ 0) hz
  have hw_tendsto : Tendsto w atTop (nhds 0) :=
    tendsto_zero_of_isSolution_of_forall_norm_lt_one (LinearRecurrence.ofMonic P) hP_roots hw_sol
  refine ((Complex.continuous_re.continuousAt.tendsto).comp hw_tendsto).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply]
  change (u n - α * (-1 : ℂ) ^ n).re =
    subtractionSeq ({k, l} : Finset ℕ) n - 1 / 2 - alphaOnePair k l * (-1 : ℝ) ^ n
  have hmulC : α * (-1 : ℂ) ^ n = (((alphaOnePair k l * (-1 : ℝ) ^ n : ℝ) : ℂ)) := by
    rw [show (-1 : ℂ) ^ n = ((((-1 : ℝ) ^ n : ℝ) : ℂ)) by norm_cast,
      show α = (alphaOnePair k l : ℂ) from rfl, ← Complex.ofReal_mul]
  rw [Complex.sub_re, hmulC, Complex.ofReal_re, Complex.ofReal_re]

/-- When `0 < k < l`, `Nat.Coprime k l`, and both `k`, `l` are odd, `subtractionSeq {k, l} (2 * n)`
converges to `1 / 2 + alphaOnePair k l`. -/
theorem tendsto_subtractionSeq_pair_even_of_odd {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hk_odd : Odd k) (hl_odd : Odd l) :
    Tendsto (fun n : ℕ ↦ subtractionSeq ({k, l} : Finset ℕ) (2 * n))
      atTop (nhds (1 / 2 + alphaOnePair k l)) := by
  have hmul : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hcomp := (tendsto_subtractionSeq_pair_sub_alphaOnePair_zero hk hkl hcop hk_odd hl_odd).comp
    hmul
  have hadd := hcomp.add (tendsto_const_nhds (x := (1 / 2 + alphaOnePair k l : ℝ)))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards with n
  have hev : Even (2 * n) := ⟨n, by ring⟩
  simp only [Function.comp_apply, hev.neg_one_pow, mul_one]
  ring

/-- When `0 < k < l`, `Nat.Coprime k l`, and both `k`, `l` are odd,
`subtractionSeq {k, l} (2 * n + 1)` converges to `1 / 2 - alphaOnePair k l`. -/
theorem tendsto_subtractionSeq_pair_odd_of_odd {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hk_odd : Odd k) (hl_odd : Odd l) :
    Tendsto (fun n : ℕ ↦ subtractionSeq ({k, l} : Finset ℕ) (2 * n + 1))
      atTop (nhds (1 / 2 - alphaOnePair k l)) := by
  have hmul : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hcomp := (tendsto_subtractionSeq_pair_sub_alphaOnePair_zero hk hkl hcop hk_odd hl_odd).comp
    hmul
  have hadd := hcomp.add (tendsto_const_nhds (x := (1 / 2 - alphaOnePair k l : ℝ)))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards with n
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  simp only [Function.comp_apply, hodd.neg_one_pow, mul_neg_one]
  ring

/-- When `0 < k < l`, `Nat.Coprime k l`, and both `k`, `l` are odd,
`subtractionSeq {k, l} (2 * n - 1)` converges to `1 / 2 - alphaOnePair k l`. -/
theorem tendsto_subtractionSeq_pair_two_mul_sub_one_of_odd {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hk_odd : Odd k) (hl_odd : Odd l) :
    Tendsto (fun n : ℕ ↦ subtractionSeq ({k, l} : Finset ℕ) (2 * n - 1))
      atTop (nhds (1 / 2 - alphaOnePair k l)) := by
  have hodd := tendsto_subtractionSeq_pair_odd_of_odd hk hkl hcop hk_odd hl_odd
  have hshift : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun n hn ↦ by omega⟩
  refine (hodd.comp hshift).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply]
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega]

/-- When `0 < k < l`, `Nat.Coprime k l`, and both `k`, `l` are odd, the full sequence
`subtractionSeq {k, l}` does not converge to any limit. -/
theorem not_tendsto_subtractionSeq_pair_of_odd {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) (hk_odd : Odd k) (hl_odd : Odd l) :
    ¬ ∃ L : ℝ, Tendsto (subtractionSeq ({k, l} : Finset ℕ)) atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have hmul2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hmul2p1 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have hL_even : L = 1 / 2 + alphaOnePair k l :=
    tendsto_nhds_unique (hL.comp hmul2)
      (tendsto_subtractionSeq_pair_even_of_odd hk hkl hcop hk_odd hl_odd)
  have hL_odd : L = 1 / 2 - alphaOnePair k l :=
    tendsto_nhds_unique (hL.comp hmul2p1)
      (tendsto_subtractionSeq_pair_odd_of_odd hk hkl hcop hk_odd hl_odd)
  exact alphaOnePair_ne_zero hk (hk.trans hkl) (by linarith)

/-! ### 5. Complete characterization of two-element convergence -/

/-- When `0 < k < l` and `Nat.Coprime k l`, `subtractionSeq {k, l}` converges to `1 / 2` iff
`Even (k * l)`. -/
theorem tendsto_subtractionSeq_pair_half_iff_of_coprime {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) :
    Tendsto (subtractionSeq ({k, l} : Finset ℕ)) atTop (nhds (1 / 2)) ↔ Even (k * l) := by
  refine ⟨fun h ↦ ?_, fun hev ↦ tendsto_subtractionSeq_pair_half_of_even_mul hk hkl hcop hev⟩
  by_contra hnot
  have hodd_mul := Nat.odd_mul.mp (Nat.not_even_iff_odd.mp hnot)
  exact not_tendsto_subtractionSeq_pair_of_odd hk hkl hcop hodd_mul.1 hodd_mul.2 ⟨1 / 2, h⟩

/-- When `0 < k < l` and `Nat.Coprime k l`, `subtractionSeq {k, l}` converges iff
`Even (k * l)`. -/
theorem exists_tendsto_subtractionSeq_pair_iff_of_coprime {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hcop : Nat.Coprime k l) :
    (∃ L : ℝ, Tendsto (subtractionSeq ({k, l} : Finset ℕ)) atTop (nhds L)) ↔ Even (k * l) := by
  refine ⟨?_, fun hev ↦ ⟨1 / 2, tendsto_subtractionSeq_pair_half_of_even_mul hk hkl hcop hev⟩⟩
  rintro ⟨L, hL⟩
  by_contra hnot
  have hodd_mul := Nat.odd_mul.mp (Nat.not_even_iff_odd.mp hnot)
  exact not_tendsto_subtractionSeq_pair_of_odd hk hkl hcop hodd_mul.1 hodd_mul.2 ⟨L, hL⟩

/-- For any two natural numbers `k` and `l`, `gcdS ({k, l} : Finset ℕ) = Nat.gcd k l`. -/
theorem gcdS_pair (k l : ℕ) : gcdS ({k, l} : Finset ℕ) = Nat.gcd k l := by
  rw [gcdS_def, Finset.gcd_insert, Finset.gcd_singleton]
  simp only [id_eq, normalize_eq]
  exact Nat.dvd_antisymm (Nat.dvd_gcd (gcd_dvd_left k l) (gcd_dvd_right k l))
    (dvd_gcd (Nat.gcd_dvd_left k l) (Nat.gcd_dvd_right k l))

/-- Dividing `{k, l}` by `gcdS {k, l}` gives `{k / Nat.gcd k l, l / Nat.gcd k l}`. -/
theorem divGcdS_pair (k l : ℕ) :
    divGcdS ({k, l} : Finset ℕ) = {k / Nat.gcd k l, l / Nat.gcd k l} := by
  rw [divGcdS_def, gcdS_pair, Finset.image_insert, Finset.image_singleton]

private lemma div_gcd_pair_props {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    0 < k / Nat.gcd k l ∧ k / Nat.gcd k l < l / Nat.gcd k l ∧
      Nat.Coprime (k / Nat.gcd k l) (l / Nat.gcd k l) := by
  set d := Nat.gcd k l
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left l hk
  have hmul_k : d * (k / d) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k l)
  have hmul_l : d * (l / d) = l := Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)
  exact ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul_k; omega, by nlinarith,
    Nat.coprime_div_gcd_div_gcd hd_pos⟩

/-- For any `0 < k < l` (without assuming coprimality), `subtractionSeq {k, l}` converges to
`1 / 2` iff `Even ((k / Nat.gcd k l) * (l / Nat.gcd k l))`. -/
theorem tendsto_subtractionSeq_pair_half_iff {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    Tendsto (subtractionSeq ({k, l} : Finset ℕ)) atTop (nhds (1 / 2)) ↔
      Even ((k / Nat.gcd k l) * (l / Nat.gcd k l)) := by
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk (hk.trans hkl)
  obtain ⟨hk', hkl', hcop'⟩ := div_gcd_pair_props hk hkl
  rw [tendsto_subtractionSeq_iff_divGcdS hS (1 / 2), divGcdS_pair]
  exact tendsto_subtractionSeq_pair_half_iff_of_coprime hk' hkl' hcop'

/-- For any `0 < k < l` (without assuming coprimality), `subtractionSeq {k, l}` converges iff
`Even ((k / Nat.gcd k l) * (l / Nat.gcd k l))`. -/
theorem exists_tendsto_subtractionSeq_pair_iff {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    (∃ L : ℝ, Tendsto (subtractionSeq ({k, l} : Finset ℕ)) atTop (nhds L)) ↔
      Even ((k / Nat.gcd k l) * (l / Nat.gcd k l)) := by
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk (hk.trans hkl)
  obtain ⟨hk', hkl', hcop'⟩ := div_gcd_pair_props hk hkl
  refine ⟨?_, fun hev ↦ ⟨1 / 2, (tendsto_subtractionSeq_pair_half_iff hk hkl).mpr hev⟩⟩
  rintro ⟨L, hL⟩
  rw [tendsto_subtractionSeq_iff_divGcdS hS L, divGcdS_pair] at hL
  exact (exists_tendsto_subtractionSeq_pair_iff_of_coprime hk' hkl' hcop').mp ⟨L, hL⟩

/-- When `0 < k < l` and both `k / Nat.gcd k l` and `l / Nat.gcd k l` are odd,
`subtractionSeq {k, l}` does not converge to any limit. -/
theorem not_tendsto_subtractionSeq_pair_of_divGcd_odd {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hk'_odd : Odd (k / Nat.gcd k l)) (hl'_odd : Odd (l / Nat.gcd k l)) :
    ¬ ∃ L : ℝ, Tendsto (subtractionSeq ({k, l} : Finset ℕ)) atTop (nhds L) := by
  rw [exists_tendsto_subtractionSeq_pair_iff hk hkl]
  exact Nat.not_even_iff_odd.mpr (hk'_odd.mul hl'_odd)

/-- When `0 < k < l` and both `k / d` and `l / d` are odd (for `d = Nat.gcd k l`), for every
residue `r < d` the subsequence `n ↦ subtractionSeq {k, l} (2 * d * n + r)` converges to
`1 / 2 + alphaOnePair (k / d) (l / d)`. -/
theorem tendsto_subtractionSeq_pair_even_stride_of_divGcd_odd {k l r : ℕ} (hk : 0 < k)
    (hkl : k < l) (hr : r < Nat.gcd k l)
    (hk'_odd : Odd (k / Nat.gcd k l)) (hl'_odd : Odd (l / Nat.gcd k l)) :
    Tendsto (fun n : ℕ ↦ subtractionSeq ({k, l} : Finset ℕ) (2 * Nat.gcd k l * n + r))
      atTop (nhds (1 / 2 + alphaOnePair (k / Nat.gcd k l) (l / Nat.gcd k l))) := by
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk (hk.trans hkl)
  set d := Nat.gcd k l
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left l hk
  obtain ⟨hk', hkl', hcop'⟩ := div_gcd_pair_props hk hkl
  refine (tendsto_subtractionSeq_pair_even_of_odd hk' hkl' hcop' hk'_odd hl'_odd).congr' ?_
  filter_upwards with n
  rw [subtractionSeq_eq_divGcdS hS, gcdS_pair, divGcdS_pair,
    show (2 * d * n + r) / d = 2 * n by
      rw [show 2 * d * n + r = r + d * (2 * n) by ring, Nat.add_mul_div_left r (2 * n) hd_pos,
        Nat.div_eq_of_lt hr, zero_add]]

/-- When `0 < k < l` and both `k / d` and `l / d` are odd (for `d = Nat.gcd k l`), for every
residue `r < d` the subsequence `n ↦ subtractionSeq {k, l} (2 * d * n + d + r)` converges to
`1 / 2 - alphaOnePair (k / d) (l / d)`. -/
theorem tendsto_subtractionSeq_pair_odd_stride_of_divGcd_odd {k l r : ℕ} (hk : 0 < k)
    (hkl : k < l) (hr : r < Nat.gcd k l)
    (hk'_odd : Odd (k / Nat.gcd k l)) (hl'_odd : Odd (l / Nat.gcd k l)) :
    Tendsto (fun n : ℕ ↦
        subtractionSeq ({k, l} : Finset ℕ) (2 * Nat.gcd k l * n + Nat.gcd k l + r))
      atTop (nhds (1 / 2 - alphaOnePair (k / Nat.gcd k l) (l / Nat.gcd k l))) := by
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk (hk.trans hkl)
  set d := Nat.gcd k l
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left l hk
  obtain ⟨hk', hkl', hcop'⟩ := div_gcd_pair_props hk hkl
  refine (tendsto_subtractionSeq_pair_odd_of_odd hk' hkl' hcop' hk'_odd hl'_odd).congr' ?_
  filter_upwards with n
  rw [subtractionSeq_eq_divGcdS hS, gcdS_pair, divGcdS_pair,
    show (2 * d * n + d + r) / d = 2 * n + 1 by
      rw [show 2 * d * n + d + r = r + d * (2 * n + 1) by ring,
        Nat.add_mul_div_left r (2 * n + 1) hd_pos, Nat.div_eq_of_lt hr, zero_add]]

end Papers.arxiv_2405_19593
