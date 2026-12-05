module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikai Chao, Josh Gabel, Carlye Larson,
   George David Nasr, "Revisiting Dice Relabeling using Cyclotomic Polynomials",
   arXiv:2408.10331 (v2), https://arxiv.org/abs/2408.10331. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Papers.arxiv_2408_10331.Solutions

import Mathlib.Algebra.Ring.GeomSum

/-!
# Different-Size Two-Dice Relabelings and Triangular Grid Decompositions

This module formalizes different-size two-dice relabelings and their combinatorial identities
with triangular numbers in Lean with standard axioms, following Yikai Chao, Josh Gabel, Carlye
Larson, and George David Nasr, *Revisiting Dice Relabeling using Cyclotomic Polynomials*
(`arXiv:2408.10331v2`).

Given `m = a * b`, two standard `m`-sided dice share the same roll-sum frequencies as a standard
`a`-sided die paired with a die `carlyeDie a b` of size `a * b^2` whose face labels lie in
`{1, ..., 2 * m - a}` with multiplicities rising linearly from `1` to `b` on `{1, ..., m}` and
descending from `b - 1` to `1` on `{m + 1, ..., 2 * m - a}`. Evaluating the generating polynomial
of `carlyeDie a b` at `1` in two ways recovers `(a * b)^2 = a^2 * (T_b + T_{b - 1})`,
complemented by explicit grid-partition bijections.

## Main declarations

* `Papers.arxiv_2408_10331.exists_differentSize_twoDice_pair`: existence of solutions of sizes
  `a` and `a * b^2` matching two standard `(a * b)`-sided dice via generating polynomials.
* `Papers.arxiv_2408_10331.carlyeDie`, `Papers.arxiv_2408_10331.size_carlyeDie`,
  `Papers.arxiv_2408_10331.mem_faces_carlyeDie_le`,
  `Papers.arxiv_2408_10331.count_faces_carlyeDie`,
  `Papers.arxiv_2408_10331.genPoly_carlyeDie`,
  `Papers.arxiv_2408_10331.samePairSumFreq_carlyeDie`,
  `Papers.arxiv_2408_10331.eq_carlyeDie_of_counts`,
  `Papers.arxiv_2408_10331.samePairSumFreq_of_carlye_spec`: explicit construction, universal
  count characterization, and sum-frequency theorem for the `(a * b^2)`-sided partner die.
* `Papers.arxiv_2408_10331.triangularNumber`, `Papers.arxiv_2408_10331.triangularNumber_eq`,
  `Papers.arxiv_2408_10331.triangularArray`, `Papers.arxiv_2408_10331.card_triangularArray`:
  triangular numbers via `Nat.polygonalNumber 3` and explicit lower-triangular arrays.
* `Papers.arxiv_2408_10331.sq_eq_triangular_add_pred`,
  `Papers.arxiv_2408_10331.gridEquivTriangular`: `n^2 = T_n + T_{n - 1}` and its grid bijection.
* `Papers.arxiv_2408_10331.mul_sq_eq_sq_mul_triangular_add_pred`,
  `Papers.arxiv_2408_10331.blockGridEquivTriangular`: `(a * b)^2 = a^2 * (T_b + T_{b - 1})` via
  generating-polynomial evaluation at `1` and via block-grid bijection.

## Source correspondence

* Section 6:
  * Theorem 6.1: `exists_differentSize_twoDice_pair`.
  * Corollary 6.2: `carlyeDie`, `size_carlyeDie`,
    `mem_faces_carlyeDie_le`, `count_faces_carlyeDie`, `count_faces_carlyeDie_left`,
    `count_faces_carlyeDie_right`, `count_faces_carlyeDie_mid`, `genPoly_carlyeDie`,
    `samePairSumFreq_carlyeDie`, `eq_carlyeDie_of_counts`, `samePairSumFreq_of_carlye_spec`.
  * Figure 1: `triangularNumber`, `triangularNumber_eq`,
    `triangularArray`, `card_triangularArray`.
  * Proposition 6.5 & Figure 2:
    `sq_eq_triangular_add_pred`, `gridEquivTriangular`.
  * Corollary 6.6 & Figure 3:
    `mul_sq_eq_sq_mul_triangular_add_pred`, `blockGridEquivTriangular`.
  * Remark 6.7: combinatorial block-grid interpretation (`blockGridEquivTriangular`) and
    reduction to `sq_eq_triangular_add_pred`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10331

/-! ### 1. Generating-Polynomial Construction for Sizes `a` and `a * b^2` -/

private lemma geom_sum_X_pow_mul (a b : ℕ) :
    (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) * (Polynomial.X ^ a - 1) =
      Polynomial.X ^ (a * b) - 1 := by
  have hsum : (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) =
      ∑ i ∈ Finset.range b, ((Polynomial.X : Polynomial ℤ) ^ a) ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm i a, pow_mul]
  rw [hsum, geom_sum_mul, ← pow_mul]

private lemma X_pow_sub_one_ne_zero {a : ℕ} (ha : 0 < a) :
    (Polynomial.X ^ a - 1 : Polynomial ℤ) ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval 0) h0
  simp [zero_pow ha.ne'] at hev

private lemma X_sub_one_ne_zero : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
  simpa using X_pow_sub_one_ne_zero (a := 1) one_pos

private lemma std_mul_geom_sq_denom (a b : ℕ) :
    ((standardDie a).genPoly *
        (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2) *
        (Polynomial.X ^ a - 1) * (Polynomial.X - 1) =
      Polynomial.X * (Polynomial.X ^ (a * b) - 1) ^ 2 := by
  calc
    ((standardDie a).genPoly *
        (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2) *
        (Polynomial.X ^ a - 1) * (Polynomial.X - 1)
        = ((standardDie a).genPoly * (Polynomial.X - 1)) *
            ((∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2 *
              (Polynomial.X ^ a - 1)) := by ring
    _ = (Polynomial.X * (Polynomial.X ^ a - 1)) *
          ((∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2 *
            (Polynomial.X ^ a - 1)) := by rw [genPoly_standardDie_mul_X_sub_one]
    _ = Polynomial.X * (((∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) *
            (Polynomial.X ^ a - 1)) ^ 2) := by ring
    _ = Polynomial.X * (Polynomial.X ^ (a * b) - 1) ^ 2 := by rw [geom_sum_X_pow_mul]

private lemma std_mul_std_geom_sq_eq {a : ℕ} (ha : 0 < a) (b : ℕ) :
    (standardDie a).genPoly *
        ((standardDie a).genPoly *
          (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2) =
      (standardDie (a * b)).genPoly * (standardDie (a * b)).genPoly := by
  have hne : (Polynomial.X ^ a - 1 : Polynomial ℤ) * (Polynomial.X - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (X_pow_sub_one_ne_zero ha) (pow_ne_zero 2 X_sub_one_ne_zero)
  apply mul_right_cancel₀ hne
  calc
    (standardDie a).genPoly *
        ((standardDie a).genPoly *
          (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2) *
        ((Polynomial.X ^ a - 1) * (Polynomial.X - 1) ^ 2)
        = ((standardDie a).genPoly * (Polynomial.X - 1)) *
            (((standardDie a).genPoly *
              (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2) *
              (Polynomial.X ^ a - 1) * (Polynomial.X - 1)) := by ring
    _ = (Polynomial.X * (Polynomial.X ^ a - 1)) *
          (Polynomial.X * (Polynomial.X ^ (a * b) - 1) ^ 2) := by
          rw [genPoly_standardDie_mul_X_sub_one, std_mul_geom_sq_denom]
    _ = (Polynomial.X ^ a - 1) * ((standardDie (a * b)).genPoly * (Polynomial.X - 1)) ^ 2 := by
          rw [genPoly_standardDie_mul_X_sub_one]; ring
    _ = (standardDie (a * b)).genPoly * (standardDie (a * b)).genPoly *
          ((Polynomial.X ^ a - 1) * (Polynomial.X - 1) ^ 2) := by ring

private lemma isDiePoly_standardDie_mul_geom_sq (a b : ℕ) :
    IsDiePoly ((standardDie a).genPoly *
      (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2) := by
  rw [isDiePoly_iff]
  refine ⟨(isNonnegPoly_genPoly (standardDie a)).mul ?_, ?_⟩
  · exact (isNonnegPoly_sum _ fun i _ ↦ isNonnegPoly_X_pow (i * a)).pow 2
  · rw [Polynomial.mul_coeff_zero, coeff_genPoly_zero, zero_mul]

/-- Given positive integers `a, b` with `m = a * b`, there exist dice `D₁` of size `a` and `D₂` of
size `a * b^2` matching the pairwise sum frequencies of two standard `m`-sided dice. -/
theorem exists_differentSize_twoDice_pair {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : m = a * b) :
    ∃ D₁ D₂ : Die, D₁.size = a ∧ D₂.size = a * b ^ 2 ∧ D₁ = standardDie a ∧
      D₂.genPoly = (standardDie a).genPoly *
        (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2 ∧
      D₂.genPoly * (Polynomial.X ^ a - 1) * (Polynomial.X - 1) =
        Polynomial.X * (Polynomial.X ^ m - 1) ^ 2 ∧
      SamePairSumFreq D₁ D₂ (standardDie m) (standardDie m) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  let P : Polynomial ℤ :=
    (standardDie a).genPoly *
      (∑ i ∈ Finset.range (b' + 1), (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2
  let hP : IsDiePoly P := isDiePoly_standardDie_mul_geom_sq a (b' + 1)
  refine ⟨standardDie a, dieOfPoly P hP, size_standardDie a, ?_, rfl,
    genPoly_dieOfPoly P hP, ?_, ?_⟩
  · rw [size_dieOfPoly]
    have hev : P.eval 1 = (a : ℤ) * ((b' + 1 : ℕ) : ℤ) ^ 2 := by
      rw [← Polynomial.coe_evalRingHom, map_mul, map_pow, map_sum]
      simp [Polynomial.coe_evalRingHom, eval_one_genPoly]
    rw [hev]; norm_cast
  · rw [genPoly_dieOfPoly, hm]; exact std_mul_geom_sq_denom a (b' + 1)
  · rw [samePairSumFreq_iff_mul_genPoly_eq, genPoly_dieOfPoly, hm]
    exact std_mul_std_geom_sq_eq ha (b' + 1)

/-! ### 2. Explicit Description of the `(a * b^2)`-Sided Partner Die -/

/-- Explicit `(a * b^2)`-sided partner die pairing with the standard `a`-sided die to match two
standard `(a * b)`-sided dice: labels `((i - 1) * a + 1)..(i * a)` and
`(2 * (a * b) - (i + 1) * a + 1)..(2 * (a * b) - i * a)` each appear `i` times for
`1 ≤ i ≤ b - 1`, and labels `(a * b - a + 1)..(a * b)` appear `b` times. -/
def carlyeDie (a b : ℕ) : Die where
  faces :=
    (∑ i ∈ Finset.Icc 1 (b - 1), i • (Finset.Icc ((i - 1) * a + 1) (i * a)).val) +
    b • (Finset.Icc (a * b - a + 1) (a * b)).val +
    (∑ i ∈ Finset.Icc 1 (b - 1),
      i • (Finset.Icc (2 * (a * b) - (i + 1) * a + 1) (2 * (a * b) - i * a)).val)
  faces_pos l hl := by
    simp only [Multiset.mem_add] at hl
    rcases hl with (hl | hl) | hl
    · rw [Multiset.mem_sum] at hl; rcases hl with ⟨i, _, hli⟩
      rcases Multiset.mem_nsmul.mp hli with ⟨_, hmem⟩
      rw [Finset.mem_val, Finset.mem_Icc] at hmem; omega
    · rcases Multiset.mem_nsmul.mp hl with ⟨_, hmem⟩
      rw [Finset.mem_val, Finset.mem_Icc] at hmem; omega
    · rw [Multiset.mem_sum] at hl; rcases hl with ⟨i, _, hli⟩
      rcases Multiset.mem_nsmul.mp hli with ⟨_, hmem⟩
      rw [Finset.mem_val, Finset.mem_Icc] at hmem; omega

theorem carlyeDie_faces_def (a b : ℕ) :
    (carlyeDie a b).faces =
      (∑ i ∈ Finset.Icc 1 (b - 1), i • (Finset.Icc ((i - 1) * a + 1) (i * a)).val) +
      b • (Finset.Icc (a * b - a + 1) (a * b)).val +
      (∑ i ∈ Finset.Icc 1 (b - 1),
        i • (Finset.Icc (2 * (a * b) - (i + 1) * a + 1) (2 * (a * b) - i * a)).val) := by
  rfl

/-- Every face label of `carlyeDie a b` lies in `{1, ..., 2 * (a * b) - a}`. -/
theorem mem_faces_carlyeDie_le (a b : ℕ) :
    ∀ l ∈ (carlyeDie a b).faces, 1 ≤ l ∧ l ≤ 2 * (a * b) - a := by
  intro l hl
  rw [carlyeDie_faces_def] at hl
  simp only [Multiset.mem_add] at hl
  rcases hl with (hl | hl) | hl
  · rw [Multiset.mem_sum] at hl; rcases hl with ⟨i, hi, hli⟩; rw [Finset.mem_Icc] at hi
    rcases Multiset.mem_nsmul.mp hli with ⟨_, hmem⟩; rw [Finset.mem_val, Finset.mem_Icc] at hmem
    have hia : i * a ≤ (b - 1) * a := Nat.mul_le_mul_right a hi.2
    have hba : a ≤ a * b := by
      have hb1 : 1 ≤ b := by omega
      simpa using Nat.mul_le_mul_left a hb1
    have hba2 : (b - 1) * a = a * b - a := by rw [Nat.sub_mul, one_mul, mul_comm]
    omega
  · rcases Multiset.mem_nsmul.mp hl with ⟨_, hmem⟩; rw [Finset.mem_val, Finset.mem_Icc] at hmem
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp only [mul_zero, Nat.zero_sub] at hmem; omega
    · have hba : a ≤ a * b := by simpa using Nat.mul_le_mul_left a hb
      omega
  · rw [Multiset.mem_sum] at hl; rcases hl with ⟨i, hi, hli⟩; rw [Finset.mem_Icc] at hi
    rcases Multiset.mem_nsmul.mp hli with ⟨_, hmem⟩; rw [Finset.mem_val, Finset.mem_Icc] at hmem
    have hia : a ≤ i * a := by simpa using Nat.mul_le_mul_right a hi.1
    omega

private lemma count_Icc_val (lo hi l : ℕ) :
    (Finset.Icc lo hi).val.count l = if lo ≤ l ∧ l ≤ hi then 1 else 0 := by
  split_ifs with h
  · exact Multiset.count_eq_one_of_mem (Finset.Icc lo hi).nodup
      (Finset.mem_val.mpr (Finset.mem_Icc.mpr h))
  · exact Multiset.count_eq_zero.mpr fun hm ↦ h (Finset.mem_Icc.mp (Finset.mem_val.mp hm))

private lemma mem_Icc_mul_iff {a l i : ℕ} (ha : 0 < a) (hi : 1 ≤ i) :
    ((i - 1) * a + 1 ≤ l ∧ l ≤ i * a) ↔ (1 ≤ l ∧ (l - 1) / a + 1 = i) := by
  have hi_eq : (i - 1 + 1) * a = i * a := by rw [Nat.sub_add_cancel hi]
  constructor
  · rintro ⟨h1, h2⟩
    have hdiv : (l - 1) / a = i - 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    exact ⟨by omega, by omega⟩
  · rintro ⟨hl1, hdiv⟩
    have hmod := Nat.div_add_mod (l - 1) a
    have hlt := Nat.mod_lt (l - 1) ha
    have hq : (l - 1) / a = i - 1 := by omega
    rw [hq, mul_comm a (i - 1)] at hmod
    have hia : (i - 1) * a + a = i * a := by rw [← hi_eq, Nat.add_mul, one_mul]
    omega

private lemma mem_Icc_right_iff {a b l i : ℕ} (ha : 0 < a) (hi1 : 1 ≤ i) (hib : i ≤ b - 1) :
    (2 * (a * b) - (i + 1) * a + 1 ≤ l ∧ l ≤ 2 * (a * b) - i * a) ↔
      (a * b < l ∧ l ≤ 2 * (a * b) - a ∧ (2 * (a * b) - l) / a = i) := by
  have hiba : (i + 1) * a ≤ a * b := by
    rw [mul_comm (i + 1) a]; exact Nat.mul_le_mul_left a (by omega)
  have hia : a ≤ i * a := by simpa using Nat.mul_le_mul_right a hi1
  constructor
  · rintro ⟨h1, h2⟩
    rw [Nat.add_mul, one_mul] at h1 hiba
    exact ⟨by omega, by omega, Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)⟩
  · rintro ⟨h1, h2, hdiv⟩
    have hmod := Nat.div_add_mod (2 * (a * b) - l) a
    have hlt := Nat.mod_lt (2 * (a * b) - l) ha
    rw [hdiv, mul_comm a i] at hmod
    rw [Nat.add_mul, one_mul] at hiba ⊢
    omega

private lemma count_sum_nsmul_Icc_left (a b l : ℕ) :
    (∑ i ∈ Finset.Icc 1 (b - 1),
      i • (Finset.Icc ((i - 1) * a + 1) (i * a)).val).count l =
      if 1 ≤ l ∧ l ≤ a * b - a then (l - 1) / a + 1 else 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp; omega
  · rw [Multiset.count_sum']
    simp_rw [Multiset.count_nsmul, count_Icc_val]
    have hcongr : (∑ i ∈ Finset.Icc 1 (b - 1),
        i * if (i - 1) * a + 1 ≤ l ∧ l ≤ i * a then 1 else 0) =
        ∑ i ∈ Finset.Icc 1 (b - 1), if 1 ≤ l ∧ (l - 1) / a + 1 = i then i else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      simp only [mem_Icc_mul_iff ha hi.1]
      split_ifs <;> simp
    rw [hcongr]
    have hba : (b - 1) * a = a * b - a := by rw [Nat.sub_mul, one_mul, mul_comm]
    split_ifs with hl
    · have hb : 2 ≤ b := by
        by_contra hb2
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> simp at hl <;> omega
      rw [← hba] at hl
      have hdiv : (l - 1) / a < b - 1 := (Nat.div_lt_iff_lt_mul ha).mpr (by omega)
      have hmem : (l - 1) / a + 1 ∈ Finset.Icc 1 (b - 1) :=
        Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), hdiv⟩
      rw [Finset.sum_eq_single ((l - 1) / a + 1)]
      · simp [hl.1]
      · intro i _ hne; simp [hne.symm]
      · intro hnot; exact absurd hmem hnot
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      by_cases hl1 : 1 ≤ l
      · have hdiv_ge : b - 1 ≤ (l - 1) / a := by
          rw [Nat.le_div_iff_mul_le ha, hba]; omega
        simp [hl1, show (l - 1) / a + 1 ≠ i by omega]
      · simp [hl1]

private lemma count_sum_nsmul_Icc_right (a b l : ℕ) :
    (∑ i ∈ Finset.Icc 1 (b - 1),
      i • (Finset.Icc (2 * (a * b) - (i + 1) * a + 1) (2 * (a * b) - i * a)).val).count l =
      if a * b < l ∧ l ≤ 2 * (a * b) - a then (2 * (a * b) - l) / a else 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [Multiset.count_sum']
    simp_rw [Multiset.count_nsmul, count_Icc_val]
    have hcongr : (∑ i ∈ Finset.Icc 1 (b - 1),
        i * if 2 * (a * b) - (i + 1) * a + 1 ≤ l ∧ l ≤ 2 * (a * b) - i * a then 1 else 0) =
        ∑ i ∈ Finset.Icc 1 (b - 1),
          if a * b < l ∧ l ≤ 2 * (a * b) - a ∧ (2 * (a * b) - l) / a = i then i else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      simp only [mem_Icc_right_iff ha hi.1 hi.2]
      split_ifs <;> simp
    rw [hcongr]
    split_ifs with hl
    · have hb : 2 ≤ b := by
        by_contra hb2
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> simp at hl <;> omega
      have hq1 : 1 ≤ (2 * (a * b) - l) / a :=
        (Nat.le_div_iff_mul_le ha).mpr (by simpa using show a ≤ 2 * (a * b) - l by omega)
      have hq2 : (2 * (a * b) - l) / a < b :=
        (Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm b a]; omega)
      have hmem : (2 * (a * b) - l) / a ∈ Finset.Icc 1 (b - 1) :=
        Finset.mem_Icc.mpr ⟨hq1, by omega⟩
      rw [Finset.sum_eq_single ((2 * (a * b) - l) / a)]
      · simp [hl]
      · intro i _ hne; simp [hl, hne.symm]
      · intro hnot; exact absurd hmem hnot
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1⟩ hl
      · rfl

/-- Explicit multiplicity of every face label `l` on `carlyeDie a b`. -/
@[grind =]
theorem count_faces_carlyeDie (a b l : ℕ) :
    (carlyeDie a b).faces.count l =
      if 1 ≤ l ∧ l ≤ a * b then (l - 1) / a + 1
      else if a * b < l ∧ l ≤ 2 * (a * b) - a then (2 * (a * b) - l) / a
      else 0 := by
  rw [carlyeDie_faces_def, Multiset.count_add, Multiset.count_add, count_sum_nsmul_Icc_left,
    Multiset.count_nsmul, count_Icc_val, count_sum_nsmul_Icc_right]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp; omega
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have hba : a ≤ a * b := by simpa using Nat.mul_le_mul_left a hb
      by_cases h1 : 1 ≤ l ∧ l ≤ a * b
      · have hright : ¬(a * b < l ∧ l ≤ 2 * (a * b) - a) := by omega
        by_cases hle : l ≤ a * b - a
        · simp [h1, hright, hle]
        · have hmul1 : (b - 1) * a ≤ l - 1 := by rw [Nat.sub_mul, one_mul, mul_comm]; omega
          have hmul2 : l - 1 < (b - 1 + 1) * a := by
            rw [Nat.sub_add_cancel hb, mul_comm b a]; omega
          have hdiv : (l - 1) / a = b - 1 := Nat.div_eq_of_lt_le hmul1 hmul2
          have hmid : a * b - a + 1 ≤ l ∧ l ≤ a * b := ⟨by omega, h1.2⟩
          simp [h1, hright, hle, hmid, hdiv]; omega
      · by_cases h2 : a * b < l ∧ l ≤ 2 * (a * b) - a
        · have hleft : ¬(1 ≤ l ∧ l ≤ a * b - a) := by omega
          have hmid : ¬(a * b - a + 1 ≤ l ∧ l ≤ a * b) := by omega
          simp only [hleft, hmid, h1, h2, ↓reduceIte, mul_zero, add_zero, zero_add]
        · have hleft : ¬(1 ≤ l ∧ l ≤ a * b - a) := by omega
          have hmid : ¬(a * b - a + 1 ≤ l ∧ l ≤ a * b) := by omega
          simp only [hleft, hmid, h1, h2, ↓reduceIte, mul_zero, add_zero]

/-- Multiplicity of labels `(i - 1) * a + 1, ..., i * a` (`1 ≤ i ≤ b - 1`) on `carlyeDie a b`. -/
theorem count_faces_carlyeDie_left {a b i l : ℕ} (hi1 : 1 ≤ i) (hib : i ≤ b - 1)
    (hl1 : (i - 1) * a + 1 ≤ l) (hl2 : l ≤ i * a) :
    (carlyeDie a b).faces.count l = i := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at hl1 hl2; omega
  · have hba : i * a ≤ a * b := by rw [mul_comm i a]; exact Nat.mul_le_mul_left a (by omega)
    have h1 : 1 ≤ l ∧ l ≤ a * b := ⟨by omega, by omega⟩
    have hiff := (mem_Icc_mul_iff ha hi1).mp ⟨hl1, hl2⟩
    rw [count_faces_carlyeDie]; simp [h1, hiff.2]

/-- Multiplicity of labels `2 * (a * b) - (i + 1) * a + 1, ..., 2 * (a * b) - i * a`
(`1 ≤ i ≤ b - 1`) on `carlyeDie a b`. -/
theorem count_faces_carlyeDie_right {a b i l : ℕ} (hi1 : 1 ≤ i) (hib : i ≤ b - 1)
    (hl1 : 2 * (a * b) - (i + 1) * a + 1 ≤ l) (hl2 : l ≤ 2 * (a * b) - i * a) :
    (carlyeDie a b).faces.count l = i := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at hl1 hl2; omega
  · have hiff := (mem_Icc_right_iff ha hi1 hib).mp ⟨hl1, hl2⟩
    rw [count_faces_carlyeDie]
    simp [show ¬(1 ≤ l ∧ l ≤ a * b) by omega, hiff.1, hiff.2.1, hiff.2.2]

/-- Multiplicity of labels `a * b - a + 1, ..., a * b` on `carlyeDie a b`. -/
theorem count_faces_carlyeDie_mid {a b l : ℕ} (hl1 : a * b - a + 1 ≤ l) (hl2 : l ≤ a * b) :
    (carlyeDie a b).faces.count l = b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at hl1 hl2; omega
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp at hl1 hl2; omega
    · have hba : (b - 1) * a = a * b - a := by rw [Nat.sub_mul, one_mul, mul_comm]
      have hmem : (b - 1) * a + 1 ≤ l ∧ l ≤ b * a := by rw [hba, mul_comm b a]; exact ⟨hl1, hl2⟩
      have hiff := (mem_Icc_mul_iff ha hb).mp hmem
      rw [count_faces_carlyeDie]; simp [show 1 ≤ l ∧ l ≤ a * b from ⟨by omega, hl2⟩, hiff.2]

/-- Labels outside `{1, ..., 2 * (a * b) - a}` do not appear on `carlyeDie a b`. -/
theorem count_faces_carlyeDie_outside {a b l : ℕ} (hl : l = 0 ∨ 2 * (a * b) - a < l) :
    (carlyeDie a b).faces.count l = 0 := by
  rw [count_faces_carlyeDie]
  rcases hl with rfl | hl
  · simp
  · have h1 : ¬(1 ≤ l ∧ l ≤ a * b) := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp at hl; omega
      · have hba : a ≤ a * b := by simpa using Nat.mul_le_mul_left a hb
        omega
    simp [h1, show ¬(a * b < l ∧ l ≤ 2 * (a * b) - a) by omega]

private lemma coeff_geom_sum_sq (b k : ℕ) :
    ((∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ i) ^ 2).coeff k =
      if k < b then (k + 1 : ℤ)
      else if k < 2 * b - 1 then (2 * b - 1 - k : ℤ)
      else 0 := by
  rw [sq, Polynomial.coeff_mul]
  have hcoeff : ∀ m : ℕ,
      (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ i).coeff m =
        if m < b then 1 else 0 := by
    intro m
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    by_cases hm : m < b
    · rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro i _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; exact ite_eq_right (by omega)
  simp_rw [hcoeff]
  have hsum_eq : (∑ p ∈ Finset.antidiagonal k,
      (if p.1 < b then (1 : ℤ) else 0) * (if p.2 < b then (1 : ℤ) else 0)) =
      ((Finset.antidiagonal k).filter fun p ↦ p.1 < b ∧ p.2 < b).card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p.1 < b <;> by_cases h2 : p.2 < b <;> simp [h1, h2]
  rw [hsum_eq]
  have hfilter : ((Finset.antidiagonal k).filter fun p ↦ p.1 < b ∧ p.2 < b).card =
      (Finset.Icc (k + 1 - b) (min k (b - 1))).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp; rw [Finset.mem_Icc]; omega
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂; ext <;> omega
    · intro x hx
      rw [Finset.mem_Icc] at hx
      exact ⟨(x, k - x), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩,
        rfl⟩
  rw [hfilter, Nat.card_Icc]
  split_ifs with hkb hkb2
  · have : k + 1 - b = 0 := by omega
    have : min k (b - 1) = k := by omega
    omega
  · have : min k (b - 1) = b - 1 := by omega
    omega
  · have : min k (b - 1) + 1 ≤ k + 1 - b := by omega
    have : min k (b - 1) + 1 - (k + 1 - b) = 0 := by omega
    simp [this]

private lemma coeff_standardDie_mul_expand {a : ℕ} (ha : 0 < a) (Q : Polynomial ℤ) (l : ℕ) :
    ((standardDie a).genPoly * Q.expand ℤ a).coeff l =
      if l = 0 then 0 else Q.coeff ((l - 1) / a) := by
  rw [genPoly_standardDie, Finset.sum_mul, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_mul']
  split_ifs with hl0
  · subst hl0
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; simp [show ¬(j ≤ 0) by omega]
  · let r : ℕ := (l - 1) % a + 1
    have hr_mem : r ∈ Finset.Icc 1 a := Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt (l - 1) ha⟩
    have hdiv := Nat.div_add_mod (l - 1) a
    have hr_le : r ≤ l := by omega
    have hr_sub : l - r = a * ((l - 1) / a) := by omega
    rw [Finset.sum_eq_single r]
    · simp only [hr_le, ↓reduceIte, hr_sub, Polynomial.coeff_expand ha, dvd_mul_right,
        Nat.mul_div_cancel_left _ ha]
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      by_cases hjl : j ≤ l
      · have hndvd : ¬ a ∣ (l - j) := by
          intro ⟨k, hk⟩
          have hlt := Nat.mod_lt (l - 1) ha
          have h1 : a * k + j = a * ((l - 1) / a) + r := by omega
          rcases Nat.lt_trichotomy k ((l - 1) / a) with hlt_k | rfl | hgt_k
          · have hle2 : a * ((l - 1) / a - 1) + a = a * ((l - 1) / a) := by
              have hpos : 1 ≤ (l - 1) / a := by omega
              rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (by nlinarith)]
            have hle1 : a * k ≤ a * ((l - 1) / a - 1) := Nat.mul_le_mul_left a (by omega)
            omega
          · exact hne (by omega)
          · have hle1 : a * ((l - 1) / a + 1) ≤ a * k := Nat.mul_le_mul_left a (by omega)
            rw [Nat.mul_add, mul_one] at hle1; omega
        simp [hjl, Polynomial.coeff_expand ha, hndvd]
      · simp [hjl]
    · intro hnot; exact absurd hr_mem hnot

/-- The generating polynomial of `carlyeDie a b` equals
`(standardDie a).genPoly * (∑ i ∈ Finset.range b, X ^ (i * a))^2`. -/
theorem genPoly_carlyeDie (a b : ℕ) :
    (carlyeDie a b).genPoly =
      (standardDie a).genPoly *
        (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hstd : (standardDie 0).genPoly = 0 := by simp [genPoly_standardDie]
    ext l
    rw [hstd, zero_mul, Polynomial.coeff_zero, coeff_genPoly, count_faces_carlyeDie]
    split_ifs with h₁ h₂ <;> simp_all; omega
  · let Q : Polynomial ℤ := (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ i) ^ 2
    have hexp : Q.expand ℤ a =
        (∑ i ∈ Finset.range b, (Polynomial.X : Polynomial ℤ) ^ (i * a)) ^ 2 := by
      simp only [Q, map_pow, map_sum, Polynomial.expand_X]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← pow_mul, mul_comm a i]
    rw [← hexp]
    ext l
    rw [coeff_genPoly, count_faces_carlyeDie, coeff_standardDie_mul_expand ha Q l]
    by_cases hl0 : l = 0
    · simp [hl0]
    · simp only [hl0, ↓reduceIte]
      dsimp only [Q]
      rw [coeff_geom_sum_sq]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp; omega
      · have hba : a ≤ a * b := by simpa using Nat.mul_le_mul_left a hb
        have hba2 : (2 * b - 1) * a = 2 * (a * b) - a := by
          rw [Nat.sub_mul, one_mul, show (2 * b) * a = 2 * (a * b) by ring]
        by_cases h1 : 1 ≤ l ∧ l ≤ a * b
        · have hdiv : (l - 1) / a < b :=
            (Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm b a]; omega)
          simp [h1, hdiv]
        · have hdiv_not : ¬((l - 1) / a < b) := by
            rw [Nat.div_lt_iff_lt_mul ha, mul_comm b a]; omega
          by_cases h2 : a * b < l ∧ l ≤ 2 * (a * b) - a
          · have hdiv2 : (l - 1) / a < 2 * b - 1 := (Nat.div_lt_iff_lt_mul ha).mpr (by omega)
            have hdiv := Nat.div_add_mod (l - 1) a
            have hmod := Nat.mod_lt (l - 1) ha
            have hle : (l - 1) / a ≤ 2 * b - 1 := by omega
            have hmul1 : (2 * b - 1 - (l - 1) / a) * a ≤ 2 * (a * b) - l := by
              rw [Nat.sub_mul, hba2, mul_comm ((l - 1) / a) a]; omega
            have hmul2 : 2 * (a * b) - l < (2 * b - 1 - (l - 1) / a + 1) * a := by
              rw [show 2 * b - 1 - (l - 1) / a + 1 = 2 * b - (l - 1) / a by omega,
                Nat.sub_mul, show (2 * b) * a = 2 * (a * b) by ring, mul_comm ((l - 1) / a) a]
              omega
            have hrem : (2 * (a * b) - l) / a = 2 * b - 1 - (l - 1) / a :=
              Nat.div_eq_of_lt_le hmul1 hmul2
            simp only [h1, h2, hdiv_not, hdiv2, and_self, ↓reduceIte, hrem]
            rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ 2 * b)]
            push_cast; ring
          · have hdiv2_not : ¬((l - 1) / a < 2 * b - 1) := by
              rw [Nat.div_lt_iff_lt_mul ha]; omega
            simp [h1, h2, hdiv_not, hdiv2_not]

/-- The explicit die `carlyeDie a b` has size `a * b^2`. -/
@[simp]
theorem size_carlyeDie (a b : ℕ) : (carlyeDie a b).size = a * b ^ 2 := by
  have hev := eval_one_genPoly (carlyeDie a b)
  rw [genPoly_carlyeDie, ← Polynomial.coe_evalRingHom, map_mul, map_pow, map_sum] at hev
  simp only [Polynomial.coe_evalRingHom, eval_one_genPoly, size_standardDie, map_pow,
    Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range] at hev
  rw [nsmul_eq_mul, mul_one] at hev
  norm_cast at hev
  exact hev.symm

/-- Pairing the standard `a`-sided die with `carlyeDie a b` matches the pairwise sum frequencies of
two standard `(a * b)`-sided dice. -/
theorem samePairSumFreq_carlyeDie (a b : ℕ) :
    SamePairSumFreq (standardDie a) (carlyeDie a b)
      (standardDie (a * b)) (standardDie (a * b)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [samePairSumFreq_iff_mul_genPoly_eq]; simp [genPoly_standardDie]
  · rw [samePairSumFreq_iff_mul_genPoly_eq, genPoly_carlyeDie]
    exact std_mul_std_geom_sq_eq ha b

/-- Any die of size `a * b^2` whose labels lie in `{1, ..., 2 * (a * b) - a}` with multiplicities
`i` on `((i - 1) * a + 1)..(i * a)` and `(2 * (a * b) - (i + 1) * a + 1)..(2 * (a * b) - i * a)`
(`1 ≤ i ≤ b - 1`) and `b` on `(a * b - a + 1)..(a * b)` coincides with `carlyeDie a b`. -/
theorem eq_carlyeDie_of_counts {a b : ℕ} {D : Die} (hsize : D.size = a * b ^ 2)
    (hrange : ∀ l ∈ D.faces, 1 ≤ l ∧ l ≤ 2 * (a * b) - a)
    (hlr : ∀ i : ℕ, 1 ≤ i → i ≤ b - 1 → ∀ l : ℕ,
      ((i - 1) * a + 1 ≤ l ∧ l ≤ i * a) ∨
        (2 * (a * b) - (i + 1) * a + 1 ≤ l ∧ l ≤ 2 * (a * b) - i * a) →
      D.faces.count l = i)
    (hmid : ∀ l : ℕ, a * b - a + 1 ≤ l → l ≤ a * b → D.faces.count l = b) :
    D = carlyeDie a b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · apply Die.ext
    have hD : D.faces = 0 := Multiset.card_eq_zero.mp (by rw [Die.card_faces, hsize, zero_mul])
    have hC : (carlyeDie 0 b).faces = 0 :=
      Multiset.card_eq_zero.mp (by rw [Die.card_faces, size_carlyeDie, zero_mul])
    rw [hD, hC]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · apply Die.ext
    have hD : D.faces = 0 :=
      Multiset.card_eq_zero.mp
        (by rw [Die.card_faces, hsize, show (0 : ℕ) ^ 2 = 0 by rfl, mul_zero])
    have hC : (carlyeDie a 0).faces = 0 :=
      Multiset.card_eq_zero.mp
        (by rw [Die.card_faces, size_carlyeDie, show (0 : ℕ) ^ 2 = 0 by rfl, mul_zero])
    rw [hD, hC]
  apply Die.ext
  refine Multiset.ext' fun l ↦ ?_
  by_cases hout : l = 0 ∨ 2 * (a * b) - a < l
  · have hnot : l ∉ D.faces := fun hmem ↦ by
      have hlrng := hrange l hmem
      omega
    rw [Multiset.count_eq_zero.mpr hnot, count_faces_carlyeDie_outside hout]
  · have hl1 : 1 ≤ l := by omega
    have hl2 : l ≤ 2 * (a * b) - a := by omega
    have hba : a ≤ a * b := by simpa using Nat.mul_le_mul_left a hb
    by_cases hleft : l ≤ a * b - a
    · have hba2 : (b - 1) * a = a * b - a := by rw [Nat.sub_mul, one_mul, mul_comm]
      have hdiv : (l - 1) / a < b - 1 := (Nat.div_lt_iff_lt_mul ha).mpr (by rw [hba2]; omega)
      let i : ℕ := (l - 1) / a + 1
      have hi1 : 1 ≤ i := Nat.le_add_left 1 _
      have hib : i ≤ b - 1 := hdiv
      have hmem : (i - 1) * a + 1 ≤ l ∧ l ≤ i * a := (mem_Icc_mul_iff ha hi1).mpr ⟨hl1, rfl⟩
      rw [hlr i hi1 hib l (Or.inl hmem), count_faces_carlyeDie_left hi1 hib hmem.1 hmem.2]
    · by_cases hmid_le : l ≤ a * b
      · have hl_mid : a * b - a + 1 ≤ l := by omega
        rw [hmid l hl_mid hmid_le, count_faces_carlyeDie_mid hl_mid hmid_le]
      · let i : ℕ := (2 * (a * b) - l) / a
        have hi1 : 1 ≤ i := (Nat.le_div_iff_mul_le ha).mpr (by rw [one_mul]; omega)
        have hlt_b : i < b := (Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm b a]; omega)
        have hib : i ≤ b - 1 := Nat.le_sub_one_of_lt hlt_b
        have hmem : 2 * (a * b) - (i + 1) * a + 1 ≤ l ∧ l ≤ 2 * (a * b) - i * a :=
          (mem_Icc_right_iff ha hi1 hib).mpr ⟨by omega, hl2, rfl⟩
        rw [hlr i hi1 hib l (Or.inr hmem), count_faces_carlyeDie_right hi1 hib hmem.1 hmem.2]

/-- Any die of size `a * b^2` whose labels lie in `{1, ..., 2 * (a * b) - a}` with multiplicities
`i` on `((i - 1) * a + 1)..(i * a)` and `(2 * (a * b) - (i + 1) * a + 1)..(2 * (a * b) - i * a)`
(`1 ≤ i ≤ b - 1`) and `b` on `(a * b - a + 1)..(a * b)` pairs with `standardDie a` to match the
pairwise sum frequencies of two standard `(a * b)`-sided dice. -/
theorem samePairSumFreq_of_carlye_spec {a b : ℕ} {D : Die} (hsize : D.size = a * b ^ 2)
    (hrange : ∀ l ∈ D.faces, 1 ≤ l ∧ l ≤ 2 * (a * b) - a)
    (hlr : ∀ i : ℕ, 1 ≤ i → i ≤ b - 1 → ∀ l : ℕ,
      ((i - 1) * a + 1 ≤ l ∧ l ≤ i * a) ∨
        (2 * (a * b) - (i + 1) * a + 1 ≤ l ∧ l ≤ 2 * (a * b) - i * a) →
      D.faces.count l = i)
    (hmid : ∀ l : ℕ, a * b - a + 1 ≤ l → l ≤ a * b → D.faces.count l = b) :
    SamePairSumFreq (standardDie a) D (standardDie (a * b)) (standardDie (a * b)) := by
  rw [eq_carlyeDie_of_counts hsize hrange hlr hmid]
  exact samePairSumFreq_carlyeDie a b

/-! ### 3. Triangular Numbers and Triangular Arrays -/

/-- The `n`-th triangular number `T_n = n * (n + 1) / 2`, defined via `Nat.polygonalNumber 3 n`. -/
def triangularNumber (n : ℕ) : ℕ := PaperLib.Nat.polygonalNumber 3 n

theorem triangularNumber_def (n : ℕ) :
    triangularNumber n = PaperLib.Nat.polygonalNumber 3 n := by rfl

/-- Closed-form formula `triangularNumber n = n * (n + 1) / 2`. -/
theorem triangularNumber_eq (n : ℕ) : triangularNumber n = n * (n + 1) / 2 :=
  PaperLib.Nat.polygonalNumber_three_left n

@[simp, grind =] theorem triangularNumber_zero : triangularNumber 0 = 0 :=
  PaperLib.Nat.polygonalNumber_zero 3

@[simp, grind =] theorem triangularNumber_one : triangularNumber 1 = 1 :=
  PaperLib.Nat.polygonalNumber_one 3

theorem triangularNumber_two : triangularNumber 2 = 3 := by rw [triangularNumber_eq]

theorem triangularNumber_three : triangularNumber 3 = 6 := by rw [triangularNumber_eq]

/-- Twice the `n`-th triangular number equals `n * (n + 1)`. -/
theorem two_mul_triangularNumber (n : ℕ) : 2 * triangularNumber n = n * (n + 1) := by
  rw [triangularNumber_eq]
  exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self n).two_dvd)

/-- Recurrence `T_{n + 1} = T_n + (n + 1)` for triangular numbers. -/
theorem triangularNumber_succ (n : ℕ) :
    triangularNumber (n + 1) = triangularNumber n + (n + 1) := by
  have h1 := two_mul_triangularNumber (n + 1)
  have h2 := two_mul_triangularNumber n
  linarith

/-- Sum representation `T_n = ∑_{i=1}^n i` of the `n`-th triangular number. -/
theorem triangularNumber_eq_sum_Icc (n : ℕ) :
    triangularNumber n = ∑ i ∈ Finset.Icc 1 n, i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp [Finset.mem_Icc]
    rw [triangularNumber_succ, ih, hins, Finset.sum_insert hnot, add_comm]

/-- The lower-triangular array of cells `(r, c)` in `Fin n × Fin n` with `c ≤ r`. -/
def triangularArray (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.2 ≤ p.1

theorem triangularArray_def (n : ℕ) :
    triangularArray n = Finset.univ.filter fun p ↦ p.2 ≤ p.1 := by rfl

@[simp, grind =]
theorem mem_triangularArray {n : ℕ} {p : Fin n × Fin n} :
    p ∈ triangularArray n ↔ p.2 ≤ p.1 := by
  simp [triangularArray]

/-- The lower-triangular array `triangularArray n` has cardinality `triangularNumber n`. -/
theorem card_triangularArray (n : ℕ) : (triangularArray n).card = triangularNumber n := by
  rw [triangularArray_def, Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ r : Fin n, (∑ c : Fin n, if c ≤ r then 1 else 0) = r.val + 1 := by
    intro r
    rw [← Finset.card_filter, ← Finset.card_fin (r.val + 1)]
    refine Finset.card_bij
      (fun (c : Fin n) hc ↦ (⟨c.val, by
        rw [Finset.mem_filter, Fin.le_def] at hc; omega⟩ : Fin (r.val + 1))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact Fin.ext (congrArg (fun x : Fin (r.val + 1) ↦ x.val) h)
    · intro j _
      refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
      rw [Finset.mem_filter, Fin.le_def]; dsimp; exact ⟨Finset.mem_univ _, by omega⟩
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) n, triangularNumber_eq_sum_Icc]
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-! ### 4. Triangular Decompositions of Square Grids -/

/-- Partition bijection decomposing an `n × n` grid `Fin n × Fin n` into a lower-triangular array
`triangularArray n` (`c ≤ r`) and a transposed upper-triangular array `triangularArray (n - 1)`
(`r < c`). -/
def gridEquivTriangular (n : ℕ) :
    Fin n × Fin n ≃ triangularArray n ⊕ triangularArray (n - 1) where
  toFun p :=
    if h : p.2 ≤ p.1 then
      Sum.inl ⟨p, mem_triangularArray.mpr h⟩
    else
      Sum.inr ⟨(⟨p.2.val - 1, by omega⟩, ⟨p.1.val, by omega⟩), by
        rw [mem_triangularArray, Fin.le_def]
        exact Nat.le_sub_one_of_lt (Nat.not_le.mp h)⟩
  invFun s :=
    match s with
    | Sum.inl ⟨p, _⟩ => p
    | Sum.inr ⟨q, _⟩ => (⟨q.2.val, by omega⟩, ⟨q.1.val + 1, by omega⟩)
  left_inv p := by
    by_cases h : p.2 ≤ p.1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext <;> simp; omega
  right_inv s := by
    rcases s with ⟨p, hp⟩ | ⟨⟨r', c'⟩, hq⟩
    · have hp' : p.2 ≤ p.1 := mem_triangularArray.mp hp
      simp [hp']
    · have hq' : c'.val ≤ r'.val := by rw [mem_triangularArray, Fin.le_def] at hq; exact hq
      have hnot : ¬((⟨r'.val + 1, by omega⟩ : Fin n) ≤ ⟨c'.val, by omega⟩) := by
        rw [Fin.le_def]; dsimp; omega
      simp only [hnot, ↓reduceDIte]
      congr 2

/-- Every square `n^2` equals the sum of consecutive triangular numbers `T_n + T_{n - 1}`. -/
theorem sq_eq_triangular_add_pred (n : ℕ) :
    n ^ 2 = triangularNumber n + triangularNumber (n - 1) := by
  have h1 := two_mul_triangularNumber n
  have h2 := two_mul_triangularNumber (n - 1)
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel] at h2 ⊢
    have hsq : 2 * (k + 1) ^ 2 = 2 * (triangularNumber (k + 1) + triangularNumber k) := by
      nlinarith
    omega

private lemma eval_one_carlyeDie_eq_triangular_sum (a b : ℕ) :
    (carlyeDie a b).genPoly.eval 1 =
      (a : ℤ) * (triangularNumber b : ℤ) + (a : ℤ) * (triangularNumber (b - 1) : ℤ) := by
  rw [eval_one_genPoly, Die.size_def, carlyeDie_faces_def, Multiset.card_add, Multiset.card_add,
    Multiset.card_sum, Multiset.card_sum]
  simp_rw [Multiset.card_nsmul, Finset.card_val, Nat.card_Icc]
  have hleft : (∑ i ∈ Finset.Icc 1 (b - 1),
      i * (i * a + 1 - ((i - 1) * a + 1))) = a * triangularNumber (b - 1) := by
    have hsum : (∑ i ∈ Finset.Icc 1 (b - 1), i * (i * a + 1 - ((i - 1) * a + 1))) =
        a * ∑ i ∈ Finset.Icc 1 (b - 1), i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hia : a ≤ i * a := by simpa using Nat.mul_le_mul_right a hi.1
      have hdiff : i * a + 1 - ((i - 1) * a + 1) = a := by rw [Nat.sub_mul, one_mul]; omega
      rw [hdiff, mul_comm]
    rw [hsum, triangularNumber_eq_sum_Icc]
  have hright : (∑ i ∈ Finset.Icc 1 (b - 1),
      i * (2 * (a * b) - i * a + 1 - (2 * (a * b) - (i + 1) * a + 1))) =
      a * triangularNumber (b - 1) := by
    have hsum : (∑ i ∈ Finset.Icc 1 (b - 1),
        i * (2 * (a * b) - i * a + 1 - (2 * (a * b) - (i + 1) * a + 1))) =
        a * ∑ i ∈ Finset.Icc 1 (b - 1), i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hiba : (i + 1) * a ≤ a * b := by
        rw [mul_comm (i + 1) a]; exact Nat.mul_le_mul_left a (by omega)
      rw [Nat.add_mul, one_mul] at hiba
      have hdiff : 2 * (a * b) - i * a + 1 - (2 * (a * b) - (i + 1) * a + 1) = a := by
        rw [Nat.add_mul, one_mul]; omega
      rw [hdiff, mul_comm]
    rw [hsum, triangularNumber_eq_sum_Icc]
  rw [hleft, hright]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hba : a ≤ a * b := by simpa using Nat.mul_le_mul_left a hb
    have hmid : b * (a * b + 1 - (a * b - a + 1)) = b * a := by congr 1; omega
    have hsub : b - 1 + 1 = b := Nat.sub_add_cancel hb
    have hsucc : triangularNumber b = triangularNumber (b - 1) + b := by
      have hs := triangularNumber_succ (b - 1)
      rwa [hsub] at hs
    rw [hmid]; push_cast [hsucc]; ring

/-- For `a, b : ℕ`, `(a * b)^2 = a^2 * (T_b + T_{b - 1})`, proved by comparing the two evaluations
of `(carlyeDie a b).genPoly` at `1`. -/
theorem mul_sq_eq_sq_mul_triangular_add_pred (a b : ℕ) :
    (a * b) ^ 2 = a ^ 2 * (triangularNumber b + triangularNumber (b - 1)) := by
  have heval1 : (carlyeDie a b).genPoly.eval 1 = (a : ℤ) * (b : ℤ) ^ 2 := by
    rw [eval_one_genPoly, size_carlyeDie]; push_cast; ring
  have heval2 := eval_one_carlyeDie_eq_triangular_sum a b
  have heq : (a : ℤ) * (b : ℤ) ^ 2 =
      (a : ℤ) * ((triangularNumber b : ℤ) + (triangularNumber (b - 1) : ℤ)) := by linarith
  have hmul := congrArg (fun z : ℤ ↦ (a : ℤ) * z) heq
  have hcast : ((a * b) ^ 2 : ℤ) =
      ((a ^ 2 * (triangularNumber b + triangularNumber (b - 1)) : ℕ) : ℤ) := by
    push_cast; linarith
  exact Int.ofNat.inj hcast

/-- Block-grid partition bijection decomposing an `(a * b) × (a * b)` grid into `a × a` blocks,
each decomposed via `gridEquivTriangular b` into `triangularArray b ⊕ triangularArray (b - 1)`. -/
def blockGridEquivTriangular (a b : ℕ) :
    Fin (a * b) × Fin (a * b) ≃
      Fin a × Fin a × (triangularArray b ⊕ triangularArray (b - 1)) :=
  (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
    (((Equiv.prodAssoc (Fin a) (Fin b) (Fin a × Fin b)).trans
      (Equiv.prodCongr (Equiv.refl (Fin a))
        ((Equiv.prodAssoc (Fin b) (Fin a) (Fin b)).symm.trans
          ((Equiv.prodCongr (Equiv.prodComm (Fin b) (Fin a)) (Equiv.refl (Fin b))).trans
            (Equiv.prodAssoc (Fin a) (Fin b) (Fin b)))))).trans
      (Equiv.prodCongr (Equiv.refl (Fin a))
        (Equiv.prodCongr (Equiv.refl (Fin a)) (gridEquivTriangular b))))

end Papers.arxiv_2408_10331
