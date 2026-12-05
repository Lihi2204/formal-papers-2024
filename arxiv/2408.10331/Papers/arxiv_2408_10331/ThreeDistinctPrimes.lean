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

public import Papers.arxiv_2408_10331.ThreeDistinctPrimesReduction

/-!
# Classification of Two-Dice Relabelings of Size `p q r`

This module completes the classification of two-dice relabelings for `m = p * q * r` (`p, q, r`
pairwise distinct primes) in Lean with standard axioms, following Yikai Chao, Josh Gabel, Carlye
Larson, and George David Nasr, *Revisiting Dice Relabeling using Cyclotomic Polynomials*
(`arXiv:2408.10331v2`).

Building on `Papers.arxiv_2408_10331.ThreeDistinctPrimesReduction`, we establish coefficient
nonnegativity across all 25 valid exponent vectors in five `S_3`-orbits, eliminate all 56 remaining
vectors in `{0, 1, 2}^4` using Corollary 5.1 and Lemmas 5.3–5.6, and deduce Theorem 5.7 (25
solution dice forming 13 unordered two-dice pairs).

## Main declarations

* `Papers.arxiv_2408_10331.IsValidPqrVec`,
  `Papers.arxiv_2408_10331.isValidPqrVec_iff_mem_table8`,
  `Papers.arxiv_2408_10331.isValidPqrVec_iff_nonneg`: exact characterization of the 25 valid
  exponent vectors and elimination of the 56 invalid vectors.
* `Papers.arxiv_2408_10331.isSolutionDieFor_two_pqr_iff`,
  `Papers.arxiv_2408_10331.isTwoDicePair_pqr_iff`,
  `Papers.arxiv_2408_10331.finite_solutionDice_pqr`,
  `Papers.arxiv_2408_10331.ncard_solutionDice_pqr`,
  `Papers.arxiv_2408_10331.finite_twoDicePairs_pqr`,
  `Papers.arxiv_2408_10331.ncard_twoDicePairs_pqr`,
  `Papers.arxiv_2408_10331.nonvacuity_pqr_2_3_5`: Theorem 5.7 classification, cardinality
  theorems (`25` dice, `13` pairs), and explicit non-vacuity at `(2, 3, 5)`.

## Source correspondence

* Section 5:
  * Table 8: `IsValidPqrVec`, `isValidPqrVec_iff_mem_table8`,
    `isNonnegPoly_pqrCore_orbit1`, `isNonnegPoly_pqrCore_orbit2`,
    `isNonnegPoly_pqrCore_orbit3`, `isNonnegPoly_pqrCore_orbit4`, `isNonnegPoly_pqrCore_1111`,
    `isNonnegPoly_pqrPoly_of_valid`, `not_both_isNonnegPoly_pqrPoly_of_not_valid`,
    `isValidPqrVec_iff_nonneg`.
  * Theorem 5.7: `isSolutionDieFor_two_pqr_iff`, `isTwoDicePair_pqr_iff`,
    `finite_solutionDice_pqr`, `ncard_solutionDice_pqr`, `finite_twoDicePairs_pqr`,
    `ncard_twoDicePairs_pqr`, `nonvacuity_pqr_2_3_5`.

## Formalization notes

None (see `ThreeDistinctPrimesReduction` for Corollary 5.2).
-/

public section

namespace Papers.arxiv_2408_10331
/-! ### 3. Table 8 Positivity and Elimination of All 56 Invalid Vectors -/

/-- Exact arithmetic predicate characterizing the 25 valid exponent vectors `(a, b, c, d)` in
Table 8 for two-dice relabelings of size `p * q * r`. -/
def IsValidPqrVec (a b c d : ℕ) : Prop :=
  (d = 0 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ (a + b + c = 1 ∨ a + b + c = 2)) ∨
  (d = 1 ∧ ((a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ a + b + c = 2) ∨
            (a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ a + b + c = 3) ∨
            (1 ≤ a ∧ a ≤ 2 ∧ 1 ≤ b ∧ b ≤ 2 ∧ 1 ≤ c ∧ c ≤ 2 ∧ a + b + c = 4))) ∨
  (d = 2 ∧ 1 ≤ a ∧ a ≤ 2 ∧ 1 ≤ b ∧ b ≤ 2 ∧ 1 ≤ c ∧ c ≤ 2 ∧
    (a + b + c = 4 ∨ a + b + c = 5))

theorem isValidPqrVec_def (a b c d : ℕ) :
    IsValidPqrVec a b c d =
      ((d = 0 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ (a + b + c = 1 ∨ a + b + c = 2)) ∨
      (d = 1 ∧ ((a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ a + b + c = 2) ∨
                (a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ a + b + c = 3) ∨
                (1 ≤ a ∧ a ≤ 2 ∧ 1 ≤ b ∧ b ≤ 2 ∧ 1 ≤ c ∧ c ≤ 2 ∧ a + b + c = 4))) ∨
      (d = 2 ∧ 1 ≤ a ∧ a ≤ 2 ∧ 1 ≤ b ∧ b ≤ 2 ∧ 1 ≤ c ∧ c ≤ 2 ∧
        (a + b + c = 4 ∨ a + b + c = 5))) := by rfl

private def isValidPqrBool (a b c d : ℕ) : Bool :=
  (d == 0 && a.ble 1 && b.ble 1 && c.ble 1 && (a + b + c == 1 || a + b + c == 2)) ||
  (d == 1 && ((a.ble 1 && b.ble 1 && c.ble 1 && a + b + c == 2) ||
              (a.ble 2 && b.ble 2 && c.ble 2 && a + b + c == 3) ||
              (Nat.ble 1 a && a.ble 2 && Nat.ble 1 b && b.ble 2 &&
                Nat.ble 1 c && c.ble 2 && a + b + c == 4))) ||
  (d == 2 && Nat.ble 1 a && a.ble 2 && Nat.ble 1 b && b.ble 2 &&
    Nat.ble 1 c && c.ble 2 && (a + b + c == 4 || a + b + c == 5))

private lemma isValidPqrBool_eq_true (a b c d : ℕ) :
    isValidPqrBool a b c d = true ↔ IsValidPqrVec a b c d := by
  simp only [isValidPqrBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq,
    isValidPqrVec_def, and_assoc, or_assoc]

/-- Explicit equivalence between `IsValidPqrVec` and the 25 exponent vectors listed in Table 8
across the five `S_3`-orbits. -/
theorem isValidPqrVec_iff_mem_table8 {a b c d : ℕ} :
    IsValidPqrVec a b c d ↔ (a, b, c, d) ∈
      ({ (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (1, 2, 2, 2), (2, 1, 2, 2), (2, 2, 1, 2),
         (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 2, 2), (1, 2, 1, 2), (2, 1, 1, 2),
         (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 2, 1), (1, 2, 1, 1), (2, 1, 1, 1),
         (2, 1, 0, 1), (2, 0, 1, 1), (1, 2, 0, 1), (0, 2, 1, 1), (1, 0, 2, 1), (0, 1, 2, 1),
         (1, 1, 1, 1) } : Finset (ℕ × ℕ × ℕ × ℕ)) := by
  constructor
  · intro h
    have hb : a < 3 ∧ b < 3 ∧ c < 3 ∧ d < 3 := by rw [isValidPqrVec_def] at h; lia
    rw [← isValidPqrBool_eq_true] at h
    have hfin : ∀ v : Fin 3 × Fin 3 × Fin 3 × Fin 3,
        isValidPqrBool v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val = true →
        (v.1.val, v.2.1.val, v.2.2.1.val, v.2.2.2.val) ∈
          ({ (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (1, 2, 2, 2), (2, 1, 2, 2), (2, 2, 1, 2),
             (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 2, 2), (1, 2, 1, 2), (2, 1, 1, 2),
             (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 2, 1), (1, 2, 1, 1), (2, 1, 1, 1),
             (2, 1, 0, 1), (2, 0, 1, 1), (1, 2, 0, 1), (0, 2, 1, 1), (1, 0, 2, 1), (0, 1, 2, 1),
             (1, 1, 1, 1) } : Finset (ℕ × ℕ × ℕ × ℕ)) := by decide
    exact hfin (⟨a, hb.1⟩, ⟨b, hb.2.1⟩, ⟨c, hb.2.2.1⟩, ⟨d, hb.2.2.2⟩) h
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;>
      rw [isValidPqrVec_def] <;> lia

/-- `IsValidPqrVec` is invariant under duality `(a, b, c, d) ↦ (2 - a, 2 - b, 2 - c, 2 - d)`
within `{0, 1, 2}^4`. -/
theorem isValidPqrVec_dual_iff {a b c d : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) :
    IsValidPqrVec (2 - a) (2 - b) (2 - c) (2 - d) ↔ IsValidPqrVec a b c d := by
  simp only [isValidPqrVec_def]; constructor <;> intro h <;> omega

private lemma isNonnegPoly_pqrCore_1000_raw {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 0 0 0) := by
  simpa using isNonnegPoly_pqrCore_of_repaired_reduction hp hq hr hpq hpr hqr
    (a := 0) (b := 0) (c := 0) (r_pq := 1) (r_pr := 0) (r_qr := 0)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)

private lemma isNonnegPoly_pqrCore_1222_raw {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 2 2 2) := by
  simpa using isNonnegPoly_pqrCore_of_repaired_reduction hp hq hr hpq hpr hqr
    (a := 0) (b := 1) (c := 1) (r_pq := 0) (r_pr := 1) (r_qr := 0)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)

private lemma isNonnegPoly_pqrCore_1100_raw {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 1 0 0) := by
  simpa using isNonnegPoly_pqrCore_of_repaired_reduction hp hq hr hpq hpr hqr
    (a := 0) (b := 0) (c := 0) (r_pq := 1) (r_pr := 1) (r_qr := 0)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)

private lemma isNonnegPoly_pqrCore_1122_raw {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 1 2 2) := by
  simpa using isNonnegPoly_pqrCore_of_repaired_reduction hp hq hr hpq hpr hqr
    (a := 0) (b := 1) (c := 1) (r_pq := 0) (r_pr := 0) (r_qr := 0)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)

private lemma isNonnegPoly_pqrCore_1101_raw {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 1 0 1) := by
  simpa using isNonnegPoly_pqrCore_of_repaired_reduction hp hq hr hpq hpr hqr
    (a := 1) (b := 0) (c := 0) (r_pq := 0) (r_pr := 0) (r_qr := 0)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)

private lemma isNonnegPoly_pqrCore_1121_raw {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 1 2 1) := by
  simpa using isNonnegPoly_pqrCore_of_repaired_reduction hp hq hr hpq hpr hqr
    (a := 1) (b := 0) (c := 0) (r_pq := 0) (r_pr := 0) (r_qr := 2)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)

private lemma isNonnegPoly_pqrCore_2101_raw {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 2 1 0 1) := by
  simpa using isNonnegPoly_pqrCore_of_repaired_reduction hp hq hr hpq hpr hqr
    (a := 1) (b := 0) (c := 0) (r_pq := 1) (r_pr := 0) (r_qr := 0)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)

private lemma isNonnegPoly_pqrCore_1111_raw {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 1 1 1) := by
  simpa using isNonnegPoly_pqrCore_of_repaired_reduction hp hq hr hpq hpr hqr
    (a := 1) (b := 0) (c := 0) (r_pq := 0) (r_pr := 0) (r_qr := 1)
    (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)

/-- Nonnegativity for the entire `S_3`-orbit of `(1, 0, 0, 0)` and its dual `(1, 2, 2, 2)`. -/
theorem isNonnegPoly_pqrCore_orbit1 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 0 0 0) ∧ IsNonnegPoly (pqrCore p q r 0 1 0 0) ∧
    IsNonnegPoly (pqrCore p q r 0 0 1 0) ∧ IsNonnegPoly (pqrCore p q r 1 2 2 2) ∧
    IsNonnegPoly (pqrCore p q r 2 1 2 2) ∧ IsNonnegPoly (pqrCore p q r 2 2 1 2) := by
  refine ⟨isNonnegPoly_pqrCore_1000_raw hp hq hr hpq hpr hqr, ?_, ?_,
    isNonnegPoly_pqrCore_1222_raw hp hq hr hpq hpr hqr, ?_, ?_⟩
  · rw [← pqrCore_swap_qr]; exact isNonnegPoly_pqrCore_1000_raw hp hr hq hpr hpq hqr.symm
  · rw [← pqrCore_swap_pq, ← pqrCore_swap_qr]
    exact isNonnegPoly_pqrCore_1000_raw hq hr hp hqr hpq.symm hpr.symm
  · rw [← pqrCore_swap_qr]; exact isNonnegPoly_pqrCore_1222_raw hp hr hq hpr hpq hqr.symm
  · rw [← pqrCore_swap_pq, ← pqrCore_swap_qr]
    exact isNonnegPoly_pqrCore_1222_raw hq hr hp hqr hpq.symm hpr.symm

/-- Nonnegativity for the entire `S_3`-orbit of `(1, 1, 0, 0)` and its dual `(1, 1, 2, 2)`. -/
theorem isNonnegPoly_pqrCore_orbit2 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 1 0 0) ∧ IsNonnegPoly (pqrCore p q r 1 0 1 0) ∧
    IsNonnegPoly (pqrCore p q r 0 1 1 0) ∧ IsNonnegPoly (pqrCore p q r 1 1 2 2) ∧
    IsNonnegPoly (pqrCore p q r 1 2 1 2) ∧ IsNonnegPoly (pqrCore p q r 2 1 1 2) := by
  refine ⟨isNonnegPoly_pqrCore_1100_raw hp hq hr hpq hpr hqr, ?_, ?_,
    isNonnegPoly_pqrCore_1122_raw hp hq hr hpq hpr hqr, ?_, ?_⟩
  · rw [← pqrCore_swap_pq]; exact isNonnegPoly_pqrCore_1100_raw hq hp hr hpq.symm hqr hpr
  · rw [← pqrCore_swap_qr, ← pqrCore_swap_pq]
    exact isNonnegPoly_pqrCore_1100_raw hr hp hq hpr.symm hqr.symm hpq
  · rw [← pqrCore_swap_pq]; exact isNonnegPoly_pqrCore_1122_raw hq hp hr hpq.symm hqr hpr
  · rw [← pqrCore_swap_qr, ← pqrCore_swap_pq]
    exact isNonnegPoly_pqrCore_1122_raw hr hp hq hpr.symm hqr.symm hpq

/-- Nonnegativity for the entire `S_3`-orbit of `(1, 1, 0, 1)` and its dual `(1, 1, 2, 1)`. -/
theorem isNonnegPoly_pqrCore_orbit3 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 1 0 1) ∧ IsNonnegPoly (pqrCore p q r 1 0 1 1) ∧
    IsNonnegPoly (pqrCore p q r 0 1 1 1) ∧ IsNonnegPoly (pqrCore p q r 1 1 2 1) ∧
    IsNonnegPoly (pqrCore p q r 1 2 1 1) ∧ IsNonnegPoly (pqrCore p q r 2 1 1 1) := by
  refine ⟨isNonnegPoly_pqrCore_1101_raw hp hq hr hpq hpr hqr, ?_, ?_,
    isNonnegPoly_pqrCore_1121_raw hp hq hr hpq hpr hqr, ?_, ?_⟩
  · rw [← pqrCore_swap_pq]; exact isNonnegPoly_pqrCore_1101_raw hq hp hr hpq.symm hqr hpr
  · rw [← pqrCore_swap_qr, ← pqrCore_swap_pq]
    exact isNonnegPoly_pqrCore_1101_raw hr hp hq hpr.symm hqr.symm hpq
  · rw [← pqrCore_swap_pq]; exact isNonnegPoly_pqrCore_1121_raw hq hp hr hpq.symm hqr hpr
  · rw [← pqrCore_swap_qr, ← pqrCore_swap_pq]
    exact isNonnegPoly_pqrCore_1121_raw hr hp hq hpr.symm hqr.symm hpq

/-- Nonnegativity for the entire `S_3`-orbit of `(2, 1, 0, 1)` and its dual `(0, 1, 2, 1)`. -/
theorem isNonnegPoly_pqrCore_orbit4 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 2 1 0 1) ∧ IsNonnegPoly (pqrCore p q r 2 0 1 1) ∧
    IsNonnegPoly (pqrCore p q r 1 2 0 1) ∧ IsNonnegPoly (pqrCore p q r 0 2 1 1) ∧
    IsNonnegPoly (pqrCore p q r 1 0 2 1) ∧ IsNonnegPoly (pqrCore p q r 0 1 2 1) := by
  refine ⟨isNonnegPoly_pqrCore_2101_raw hp hq hr hpq hpr hqr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pqrCore_swap_pq]; exact isNonnegPoly_pqrCore_2101_raw hq hp hr hpq.symm hqr hpr
  · rw [← pqrCore_swap_qr]; exact isNonnegPoly_pqrCore_2101_raw hp hr hq hpr hpq hqr.symm
  · rw [← pqrCore_swap_qr, ← pqrCore_swap_pq]
    exact isNonnegPoly_pqrCore_2101_raw hr hp hq hpr.symm hqr.symm hpq
  · rw [← pqrCore_swap_pq, ← pqrCore_swap_qr]
    exact isNonnegPoly_pqrCore_2101_raw hq hr hp hqr hpq.symm hpr.symm
  · rw [← pqrCore_swap_qr, ← pqrCore_swap_pq, ← pqrCore_swap_qr]
    exact isNonnegPoly_pqrCore_2101_raw hr hq hp hqr.symm hpr.symm hpq.symm

/-- Nonnegativity for the self-dual standard-die vector `(1, 1, 1, 1)`. -/
theorem isNonnegPoly_pqrCore_1111 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (pqrCore p q r 1 1 1 1) :=
  isNonnegPoly_pqrCore_1111_raw hp hq hr hpq hpr hqr

/-- Every valid Table 8 exponent vector yields a nonnegative `pqrPoly` for all pairwise distinct
primes `p, q, r`. -/
theorem isNonnegPoly_pqrPoly_of_valid {p q r a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hv : IsValidPqrVec a b c d) :
    IsNonnegPoly (pqrPoly p q r a b c d) := by
  rw [isNonnegPoly_pqrPoly_iff]
  rw [isValidPqrVec_iff_mem_table8] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hv
  have h1 := isNonnegPoly_pqrCore_orbit1 hp hq hr hpq hpr hqr
  have h2 := isNonnegPoly_pqrCore_orbit2 hp hq hr hpq hpr hqr
  have h3 := isNonnegPoly_pqrCore_orbit3 hp hq hr hpq hpr hqr
  have h4 := isNonnegPoly_pqrCore_orbit4 hp hq hr hpq hpr hqr
  have h5 := isNonnegPoly_pqrCore_1111 hp hq hr hpq hpr hqr
  rcases hv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · exact h1.1
  · exact h1.2.1
  · exact h1.2.2.1
  · exact h1.2.2.2.1
  · exact h1.2.2.2.2.1
  · exact h1.2.2.2.2.2
  · exact h2.1
  · exact h2.2.1
  · exact h2.2.2.1
  · exact h2.2.2.2.1
  · exact h2.2.2.2.2.1
  · exact h2.2.2.2.2.2
  · exact h3.1
  · exact h3.2.1
  · exact h3.2.2.1
  · exact h3.2.2.2.1
  · exact h3.2.2.2.2.1
  · exact h3.2.2.2.2.2
  · exact h4.1
  · exact h4.2.1
  · exact h4.2.2.1
  · exact h4.2.2.2.1
  · exact h4.2.2.2.2.1
  · exact h4.2.2.2.2.2
  · exact h5

private lemma not_isNonnegPoly_pqrPoly_swap_pq {p q r a b c d : ℕ}
    (h : ¬ IsNonnegPoly (pqrPoly q p r a c b d)) :
    ¬ IsNonnegPoly (pqrPoly p q r a b c d) := by
  rwa [isNonnegPoly_pqrPoly_iff, ← pqrCore_swap_pq, ← isNonnegPoly_pqrPoly_iff]

private lemma not_isNonnegPoly_pqrPoly_swap_qr {p q r a b c d : ℕ}
    (h : ¬ IsNonnegPoly (pqrPoly p r q b a c d)) :
    ¬ IsNonnegPoly (pqrPoly p q r a b c d) := by
  rwa [isNonnegPoly_pqrPoly_iff, ← pqrCore_swap_qr, ← isNonnegPoly_pqrPoly_iff]

private lemma not_isNonnegPoly_pqrPoly_0222_perm {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : (a = 0 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 0)) :
    ¬ IsNonnegPoly (pqrPoly p q r a b c 2) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact not_isNonnegPoly_pqrPoly_0222 hp hq hr hpq hpr hqr
  · exact not_isNonnegPoly_pqrPoly_swap_qr
      (not_isNonnegPoly_pqrPoly_0222 hp hr hq hpr hpq hqr.symm)
  · exact not_isNonnegPoly_pqrPoly_swap_pq (not_isNonnegPoly_pqrPoly_swap_qr
      (not_isNonnegPoly_pqrPoly_0222 hq hr hp hqr hpq.symm hpr.symm))

private lemma not_isNonnegPoly_pqrPoly_0122_perm {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
         (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0)) :
    ¬ IsNonnegPoly (pqrPoly p q r a b c 2) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact not_isNonnegPoly_pqrPoly_0122 hp hq hr hpq hpr hqr
  · exact not_isNonnegPoly_pqrPoly_swap_pq
      (not_isNonnegPoly_pqrPoly_0122 hq hp hr hpq.symm hqr hpr)
  · exact not_isNonnegPoly_pqrPoly_swap_qr
      (not_isNonnegPoly_pqrPoly_0122 hp hr hq hpr hpq hqr.symm)
  · exact not_isNonnegPoly_pqrPoly_swap_qr (not_isNonnegPoly_pqrPoly_swap_pq
      (not_isNonnegPoly_pqrPoly_0122 hr hp hq hpr.symm hqr.symm hpq))
  · exact not_isNonnegPoly_pqrPoly_swap_pq (not_isNonnegPoly_pqrPoly_swap_qr
      (not_isNonnegPoly_pqrPoly_0122 hq hr hp hqr hpq.symm hpr.symm))
  · exact not_isNonnegPoly_pqrPoly_swap_qr (not_isNonnegPoly_pqrPoly_swap_pq
      (not_isNonnegPoly_pqrPoly_swap_qr
        (not_isNonnegPoly_pqrPoly_0122 hr hq hp hqr.symm hpr.symm hpq.symm)))

private lemma not_isNonnegPoly_pqrPoly_2001_perm {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 2)) :
    ¬ IsNonnegPoly (pqrPoly p q r a b c 1) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact not_isNonnegPoly_pqrPoly_2001 hp hq hr hpq hpr hqr
  · exact not_isNonnegPoly_pqrPoly_swap_qr
      (not_isNonnegPoly_pqrPoly_2001 hp hr hq hpr hpq hqr.symm)
  · exact not_isNonnegPoly_pqrPoly_swap_pq (not_isNonnegPoly_pqrPoly_swap_qr
      (not_isNonnegPoly_pqrPoly_2001 hq hr hp hqr hpq.symm hpr.symm))

private def is0222PermBool (a b c : ℕ) : Bool :=
  (a == 0 && b == 2 && c == 2) || (a == 2 && b == 0 && c == 2) ||
  (a == 2 && b == 2 && c == 0)

private lemma is0222PermBool_eq_true {a b c : ℕ} :
    is0222PermBool a b c = true ↔
      (a = 0 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 0) := by
  simp only [is0222PermBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc, or_assoc]

private def is0122PermBool (a b c : ℕ) : Bool :=
  (a == 0 && b == 1 && c == 2) || (a == 0 && b == 2 && c == 1) ||
  (a == 1 && b == 0 && c == 2) || (a == 2 && b == 0 && c == 1) ||
  (a == 1 && b == 2 && c == 0) || (a == 2 && b == 1 && c == 0)

private lemma is0122PermBool_eq_true {a b c : ℕ} :
    is0122PermBool a b c = true ↔
      (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
      (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by
  simp only [is0122PermBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc, or_assoc]

private def is2001PermBool (a b c : ℕ) : Bool :=
  (a == 2 && b == 0 && c == 0) || (a == 0 && b == 2 && c == 0) ||
  (a == 0 && b == 0 && c == 2)

private lemma is2001PermBool_eq_true {a b c : ℕ} :
    is2001PermBool a b c = true ↔
      (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 2) := by
  simp only [is2001PermBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc, or_assoc]

private lemma invalid_pqrFinVec_cases :
    ∀ v : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      isValidPqrBool v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val = false →
      (v.2.2.2.val + 3 < v.1.val + v.2.1.val + v.2.2.1.val) ∨
      ((2 - v.2.2.2.val) + 3 < (2 - v.1.val) + (2 - v.2.1.val) + (2 - v.2.2.1.val)) ∨
      (v.2.2.2.val = 2 ∧ is0222PermBool v.1.val v.2.1.val v.2.2.1.val = true) ∨
      (v.2.2.2.val = 0 ∧
        is0222PermBool (2 - v.1.val) (2 - v.2.1.val) (2 - v.2.2.1.val) = true) ∨
      (v.2.2.2.val = 2 ∧ is0122PermBool v.1.val v.2.1.val v.2.2.1.val = true) ∨
      (v.2.2.2.val = 0 ∧
        is0122PermBool (2 - v.1.val) (2 - v.2.1.val) (2 - v.2.2.1.val) = true) ∨
      (v.2.2.2.val = 1 ∧ is2001PermBool v.1.val v.2.1.val v.2.2.1.val = true) ∨
      (v.2.2.2.val = 1 ∧
        is2001PermBool (2 - v.1.val) (2 - v.2.1.val) (2 - v.2.2.1.val) = true) ∨
      (v.1.val = 1 ∧ v.2.1.val = 1 ∧ v.2.2.1.val = 1 ∧ v.2.2.2.val = 2) ∨
      (2 - v.1.val = 1 ∧ 2 - v.2.1.val = 1 ∧
        2 - v.2.2.1.val = 1 ∧ 2 - v.2.2.2.val = 2) := by
  decide

/-- Elimination of all 56 invalid vectors in `{0, 1, 2}^4`: if `(a, b, c, d)` is not valid, then
at least one of `pqrPoly p q r a b c d` or its dual has a strictly negative coefficient. -/
theorem not_both_isNonnegPoly_pqrPoly_of_not_valid {p q r a b c d : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) (hnv : ¬ IsValidPqrVec a b c d) :
    ¬ (IsNonnegPoly (pqrPoly p q r a b c d) ∧
      IsNonnegPoly (pqrPoly p q r (2 - a) (2 - b) (2 - c) (2 - d))) := by
  rintro ⟨h₁, h₂⟩
  have hfalse : isValidPqrBool a b c d = false := by
    rw [← Bool.not_eq_true, isValidPqrBool_eq_true]; exact hnv
  have hcases := invalid_pqrFinVec_cases
    (⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩) hfalse
  rcases hcases with hlt₁ | hlt₂ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hA, hB, hC, hD⟩
  · exact not_isNonnegPoly_pqrPoly_of_lt hp hq hr hpq hpr hqr hlt₁ h₁
  · exact not_isNonnegPoly_pqrPoly_of_lt hp hq hr hpq hpr hqr hlt₂ h₂
  · exact not_isNonnegPoly_pqrPoly_0222_perm hp hq hr hpq hpr hqr
      (is0222PermBool_eq_true.mp h) h₁
  · exact not_isNonnegPoly_pqrPoly_0222_perm hp hq hr hpq hpr hqr
      (is0222PermBool_eq_true.mp h) h₂
  · exact not_isNonnegPoly_pqrPoly_0122_perm hp hq hr hpq hpr hqr
      (is0122PermBool_eq_true.mp h) h₁
  · exact not_isNonnegPoly_pqrPoly_0122_perm hp hq hr hpq hpr hqr
      (is0122PermBool_eq_true.mp h) h₂
  · exact not_isNonnegPoly_pqrPoly_2001_perm hp hq hr hpq hpr hqr
      (is2001PermBool_eq_true.mp h) h₁
  · exact not_isNonnegPoly_pqrPoly_2001_perm hp hq hr hpq hpr hqr
      (is2001PermBool_eq_true.mp h) h₂
  · exact not_isNonnegPoly_pqrPoly_1112 hp hq hr hpq hpr hqr h₁
  · rw [hA, hB, hC, hD] at h₂; exact not_isNonnegPoly_pqrPoly_1112 hp hq hr hpq hpr hqr h₂

/-- Exact equivalence between Table 8 validity (`IsValidPqrVec`) and coefficient nonnegativity of
both `pqrPoly` and its dual over `{0, 1, 2}^4`. -/
theorem isValidPqrVec_iff_nonneg {p q r a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) :
    IsValidPqrVec a b c d ↔
      IsNonnegPoly (pqrPoly p q r a b c d) ∧
      IsNonnegPoly (pqrPoly p q r (2 - a) (2 - b) (2 - c) (2 - d)) := by
  constructor
  · intro hv
    exact ⟨isNonnegPoly_pqrPoly_of_valid hp hq hr hpq hpr hqr hv,
      isNonnegPoly_pqrPoly_of_valid hp hq hr hpq hpr hqr
        ((isValidPqrVec_dual_iff ha hb hc hd).mpr hv)⟩
  · intro hnn
    by_contra hnv
    exact not_both_isNonnegPoly_pqrPoly_of_not_valid hp hq hr hpq hpr hqr ha hb hc hd hnv hnn

/-! ### 4. Theorem 5.7: Classification and Exact Enumeration (`25` Dice, `13` Pairs) -/

/-- Exact classification of solution dice for `n = 2` dice of size `p * q * r`. -/
theorem isSolutionDieFor_two_pqr_iff {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {D : Die} :
    IsSolutionDieFor 2 (p * q * r) D ↔
      ∃ a b c d : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2 ∧ IsValidPqrVec a b c d ∧
        D.genPoly = pqrPoly p q r a b c d := by
  constructor
  · intro hD
    rw [isSolutionDieFor_two_iff] at hD
    rcases hD with ⟨hDsz, E, _, hfreq⟩
    rw [samePairSumFreq_iff_mul_genPoly_eq, ← sq, ← freqPoly_two] at hfreq
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hDp, hEp⟩ :=
      genPoly_mul_eq_pqrPoly hp hq hr hpq hpr hqr hDsz hfreq
    have hnnD : IsNonnegPoly (pqrPoly p q r a b c d) := hDp ▸ isNonnegPoly_genPoly D
    have hnnE : IsNonnegPoly (pqrPoly p q r (2 - a) (2 - b) (2 - c) (2 - d)) :=
      hEp ▸ isNonnegPoly_genPoly E
    exact ⟨a, b, c, d, ha, hb, hc, hd,
      (isValidPqrVec_iff_nonneg hp hq hr hpq hpr hqr ha hb hc hd).mpr ⟨hnnD, hnnE⟩, hDp⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, hv, hDp⟩
    have hnn := (isValidPqrVec_iff_nonneg hp hq hr hpq hpr hqr ha hb hc hd).mp hv
    have hdieE : IsDiePoly (pqrPoly p q r (2 - a) (2 - b) (2 - c) (2 - d)) := by
      rw [pqrPoly_def, isDiePoly_X_mul_iff, ← isNonnegPoly_pqrPoly_iff]; exact hnn.2
    let E : Die := dieOfPoly (pqrPoly p q r (2 - a) (2 - b) (2 - c) (2 - d)) hdieE
    have hDsz : D.size = p * q * r := by
      have hev := eval_one_genPoly D
      rw [hDp, eval_one_pqrPoly hp hq hr hpq hpr hqr] at hev; lia
    have hEsz : E.size = p * q * r := by
      rw [size_dieOfPoly, eval_one_pqrPoly hp hq hr hpq hpr hqr, ← Nat.cast_mul, ← Nat.cast_mul,
        Int.toNat_natCast]
    rw [isSolutionDieFor_two_iff]
    refine ⟨hDsz, E, hEsz, ?_⟩
    rw [samePairSumFreq_iff_mul_genPoly_eq, hDp, genPoly_dieOfPoly,
      pqrPoly_mul_dual hp hq hr hpq hpr hqr ha hb hc hd, freqPoly_two, sq]

/-- Exact classification of unordered two-dice pairs of size `p * q * r`. -/
theorem isTwoDicePair_pqr_iff {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {P : Sym2 Die} :
    IsTwoDicePair (p * q * r) P ↔
      ∃ a b c d : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2 ∧ IsValidPqrVec a b c d ∧
        ∃ D₁ D₂ : Die, P = s(D₁, D₂) ∧
          D₁.genPoly = pqrPoly p q r a b c d ∧
          D₂.genPoly = pqrPoly p q r (2 - a) (2 - b) (2 - c) (2 - d) := by
  constructor
  · intro hP
    rw [isTwoDicePair_def] at hP
    rcases hP with ⟨D₁, D₂, rfl, h1, _, hfreq⟩
    rw [samePairSumFreq_iff_mul_genPoly_eq, ← sq, ← freqPoly_two] at hfreq
    obtain ⟨a, b, c, d, ha, hb, hc, hd, h1p, h2p⟩ :=
      genPoly_mul_eq_pqrPoly hp hq hr hpq hpr hqr h1 hfreq
    have hnn₁ : IsNonnegPoly (pqrPoly p q r a b c d) := h1p ▸ isNonnegPoly_genPoly D₁
    have hnn₂ : IsNonnegPoly (pqrPoly p q r (2 - a) (2 - b) (2 - c) (2 - d)) :=
      h2p ▸ isNonnegPoly_genPoly D₂
    exact ⟨a, b, c, d, ha, hb, hc, hd,
      (isValidPqrVec_iff_nonneg hp hq hr hpq hpr hqr ha hb hc hd).mpr ⟨hnn₁, hnn₂⟩,
      D₁, D₂, rfl, h1p, h2p⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, _, D₁, D₂, rfl, h1p, h2p⟩
    rw [isTwoDicePair_mk_iff]
    have h1 : D₁.size = p * q * r := by
      have hev := eval_one_genPoly D₁
      rw [h1p, eval_one_pqrPoly hp hq hr hpq hpr hqr] at hev; lia
    have h2 : D₂.size = p * q * r := by
      have hev := eval_one_genPoly D₂
      rw [h2p, eval_one_pqrPoly hp hq hr hpq hpr hqr] at hev; lia
    refine ⟨h1, h2, ?_⟩
    rw [samePairSumFreq_iff_mul_genPoly_eq, h1p, h2p,
      pqrPoly_mul_dual hp hq hr hpq hpr hqr ha hb hc hd, freqPoly_two, sq]

private abbrev PqrFinVec := Fin 3 × Fin 3 × Fin 3 × Fin 3

private def validPqrFinVecs : Finset PqrFinVec :=
  Finset.univ.filter fun v ↦ isValidPqrBool v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val = true

private lemma mem_validPqrFinVecs {v : PqrFinVec} :
    v ∈ validPqrFinVecs ↔ IsValidPqrVec v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val := by
  simp [validPqrFinVecs, isValidPqrBool_eq_true]

private lemma card_validPqrFinVecs : validPqrFinVecs.card = 25 := by decide

private def dualFinVec (v : PqrFinVec) : PqrFinVec :=
  (⟨2 - v.1.val, by omega⟩, ⟨2 - v.2.1.val, by omega⟩,
   ⟨2 - v.2.2.1.val, by omega⟩, ⟨2 - v.2.2.2.val, by omega⟩)

private lemma dualFinVec_involutive (v : PqrFinVec) : dualFinVec (dualFinVec v) = v := by
  rcases v with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  ext <;> simp [dualFinVec] <;> omega

private def validPqrPairs : Finset (Sym2 PqrFinVec) :=
  validPqrFinVecs.image fun v ↦ s(v, dualFinVec v)

private lemma card_validPqrPairs : validPqrPairs.card = 13 := by decide

private noncomputable def vecToDie {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (v : PqrFinVec) : Die :=
  if hv : v ∈ validPqrFinVecs then
    dieOfPoly (pqrPoly p q r v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val) (by
      rw [pqrPoly_def, isDiePoly_X_mul_iff, ← isNonnegPoly_pqrPoly_iff]
      exact isNonnegPoly_pqrPoly_of_valid hp hq hr hpq hpr hqr (mem_validPqrFinVecs.mp hv))
  else standardDie 1

private lemma genPoly_vecToDie {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {v : PqrFinVec} (hv : v ∈ validPqrFinVecs) :
    (vecToDie hp hq hr hpq hpr hqr v).genPoly =
      pqrPoly p q r v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val := by
  rw [vecToDie, dite_eq_left hv, genPoly_dieOfPoly]

private lemma vecToDie_injOn {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Set.InjOn (vecToDie hp hq hr hpq hpr hqr) validPqrFinVecs := by
  intro v₁ hv₁ v₂ hv₂ hEq
  have hpoly := congrArg Die.genPoly hEq
  rw [genPoly_vecToDie hp hq hr hpq hpr hqr hv₁,
    genPoly_vecToDie hp hq hr hpq hpr hqr hv₂] at hpoly
  obtain ⟨h1, h2, h3, h4⟩ := pqrPoly_inj hp hq hr hpq hpr hqr hpoly
  rcases v₁ with ⟨⟨a₁, _⟩, ⟨b₁, _⟩, ⟨c₁, _⟩, ⟨d₁, _⟩⟩
  rcases v₂ with ⟨⟨a₂, _⟩, ⟨b₂, _⟩, ⟨c₂, _⟩, ⟨d₂, _⟩⟩
  ext <;> simpa using ‹_›

private noncomputable def solutionDiePqrEquiv {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    {v : PqrFinVec // v ∈ validPqrFinVecs} ≃ {D : Die // IsSolutionDieFor 2 (p * q * r) D} := by
  classical
  let f : {v : PqrFinVec // v ∈ validPqrFinVecs} →
      {D : Die // IsSolutionDieFor 2 (p * q * r) D} :=
    fun v ↦ ⟨vecToDie hp hq hr hpq hpr hqr v.1,
      (isSolutionDieFor_two_pqr_iff hp hq hr hpq hpr hqr).mpr
        ⟨v.1.1.val, v.1.2.1.val, v.1.2.2.1.val, v.1.2.2.2.val,
          by omega, by omega, by omega, by omega,
          mem_validPqrFinVecs.mp v.2, genPoly_vecToDie hp hq hr hpq hpr hqr v.2⟩⟩
  refine Equiv.ofBijective f ⟨fun v₁ v₂ hEq ↦ ?_, fun D ↦ ?_⟩
  · exact Subtype.ext (vecToDie_injOn hp hq hr hpq hpr hqr v₁.2 v₂.2 (Subtype.mk.inj hEq))
  · obtain ⟨a, b, c, d, ha, hb, hc, hd, hv, hDp⟩ :=
      (isSolutionDieFor_two_pqr_iff hp hq hr hpq hpr hqr).mp D.2
    let v : PqrFinVec := (⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩)
    have hv_mem : v ∈ validPqrFinVecs := mem_validPqrFinVecs.mpr hv
    refine ⟨⟨v, hv_mem⟩, Subtype.ext (genPoly_injective ?_)⟩
    exact (genPoly_vecToDie hp hq hr hpq hpr hqr hv_mem).trans hDp.symm

private noncomputable def twoDicePairPqrEquiv {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    {u : Sym2 PqrFinVec // u ∈ validPqrPairs} ≃
      {P : Sym2 Die // IsTwoDicePair (p * q * r) P} := by
  classical
  let f : Sym2 PqrFinVec → Sym2 Die := Sym2.map (vecToDie hp hq hr hpq hpr hqr)
  have hf_mem : ∀ u ∈ validPqrPairs, IsTwoDicePair (p * q * r) (f u) := by
    intro u hu_mem
    rcases Finset.mem_image.mp hu_mem with ⟨v, hv, rfl⟩
    have hdv : dualFinVec v ∈ validPqrFinVecs := mem_validPqrFinVecs.mpr
      ((isValidPqrVec_dual_iff (by omega) (by omega) (by omega) (by omega)).mpr
        (mem_validPqrFinVecs.mp hv))
    rw [isTwoDicePair_pqr_iff hp hq hr hpq hpr hqr]
    refine ⟨v.1.val, v.2.1.val, v.2.2.1.val, v.2.2.2.val,
      by omega, by omega, by omega, by omega, mem_validPqrFinVecs.mp hv,
      vecToDie hp hq hr hpq hpr hqr v, vecToDie hp hq hr hpq hpr hqr (dualFinVec v),
      Sym2.map_mk _ _ _, genPoly_vecToDie hp hq hr hpq hpr hqr hv, ?_⟩
    rw [genPoly_vecToDie hp hq hr hpq hpr hqr hdv]; rfl
  have hf_inj : Set.InjOn f validPqrPairs := by
    intro u₁ hu₁ u₂ hu₂ hEq
    rcases Finset.mem_image.mp hu₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨v₂, hv₂, rfl⟩
    have hdv₂ : dualFinVec v₂ ∈ validPqrFinVecs := mem_validPqrFinVecs.mpr
      ((isValidPqrVec_dual_iff (by omega) (by omega) (by omega) (by omega)).mpr
        (mem_validPqrFinVecs.mp hv₂))
    dsimp only [f] at hEq
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hEq
    rcases hEq with ⟨hL, _⟩ | ⟨hL, _⟩
    · obtain rfl := vecToDie_injOn hp hq hr hpq hpr hqr hv₁ hv₂ hL; rfl
    · obtain rfl := vecToDie_injOn hp hq hr hpq hpr hqr hv₁ hdv₂ hL
      rw [dualFinVec_involutive, Sym2.eq_swap]
  have hf_surj : ∀ P : Sym2 Die, IsTwoDicePair (p * q * r) P →
      ∃ u ∈ validPqrPairs, f u = P := by
    intro P hP
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hv, D₁, D₂, rfl, h1p, h2p⟩ :=
      (isTwoDicePair_pqr_iff hp hq hr hpq hpr hqr).mp hP
    let v : PqrFinVec := (⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩)
    have hv_mem : v ∈ validPqrFinVecs := mem_validPqrFinVecs.mpr hv
    have hdv_mem : dualFinVec v ∈ validPqrFinVecs :=
      mem_validPqrFinVecs.mpr ((isValidPqrVec_dual_iff ha hb hc hd).mpr hv)
    refine ⟨s(v, dualFinVec v), Finset.mem_image.mpr ⟨v, hv_mem, rfl⟩, ?_⟩
    have hD1 : vecToDie hp hq hr hpq hpr hqr v = D₁ :=
      genPoly_injective ((genPoly_vecToDie hp hq hr hpq hpr hqr hv_mem).trans h1p.symm)
    have hD2 : vecToDie hp hq hr hpq hpr hqr (dualFinVec v) = D₂ :=
      genPoly_injective ((genPoly_vecToDie hp hq hr hpq hpr hqr hdv_mem).trans h2p.symm)
    dsimp only [f]
    rw [Sym2.map_mk, hD1, hD2]
  exact Equiv.ofBijective
    (fun u : {u : Sym2 PqrFinVec // u ∈ validPqrPairs} ↦ ⟨f u.1, hf_mem u.1 u.2⟩)
    ⟨fun u₁ u₂ h ↦ Subtype.ext (hf_inj u₁.2 u₂.2 (Subtype.mk.inj h)),
     fun P ↦ let ⟨u, hu, hEq⟩ := hf_surj P.1 P.2; ⟨⟨u, hu⟩, Subtype.ext hEq⟩⟩

/-- The set of solution dice for two dice of size `p * q * r` is finite. -/
theorem finite_solutionDice_pqr {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ({D : Die | IsSolutionDieFor 2 (p * q * r) D}).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (solutionDiePqrEquiv hp hq hr hpq hpr hqr))

/-- Theorem 5.7 (dice count, `Set.ncard`): there are exactly `25` solution dice for two dice of
size `p * q * r`. -/
theorem ncard_solutionDice_pqr {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ({D : Die | IsSolutionDieFor 2 (p * q * r) D}).ncard = 25 := by
  have hs := finite_solutionDice_pqr hp hq hr hpq hpr hqr
  rw [Set.ncard_eq_toFinset_card _ hs, ← Fintype.card_coe hs.toFinset,
    Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ hs.mem_toFinset).trans
      (solutionDiePqrEquiv hp hq hr hpq hpr hqr).symm),
    Fintype.card_coe, card_validPqrFinVecs]

/-- The set of unordered two-dice pairs of size `p * q * r` is finite. -/
theorem finite_twoDicePairs_pqr {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ({P : Sym2 Die | IsTwoDicePair (p * q * r) P}).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (twoDicePairPqrEquiv hp hq hr hpq hpr hqr))

/-- Theorem 5.7 (pair count, `Set.ncard`): there are exactly `13` unordered two-dice pairs of size
`p * q * r`. -/
theorem ncard_twoDicePairs_pqr {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ({P : Sym2 Die | IsTwoDicePair (p * q * r) P}).ncard = 13 := by
  have hs := finite_twoDicePairs_pqr hp hq hr hpq hpr hqr
  rw [Set.ncard_eq_toFinset_card _ hs, ← Fintype.card_coe hs.toFinset,
    Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ hs.mem_toFinset).trans
      (twoDicePairPqrEquiv hp hq hr hpq hpr hqr).symm),
    Fintype.card_coe, card_validPqrPairs]

/-- Non-vacuity witness at `(p, q, r) = (2, 3, 5)` (`30`-sided dice): verifies all hypotheses of
Theorem 5.7, exhibits a non-standard two-dice relabeling pair corresponding to
`(1, 0, 0, 0) ↔ (1, 2, 2, 2)`, and evaluates the exact counts `25` and `13`. -/
theorem nonvacuity_pqr_2_3_5 :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ 2 ≠ 3 ∧ 2 ≠ 5 ∧ 3 ≠ 5 ∧
      ({D : Die | IsSolutionDieFor 2 (2 * 3 * 5) D}).ncard = 25 ∧
      ({P : Sym2 Die | IsTwoDicePair (2 * 3 * 5) P}).ncard = 13 ∧
      ∃ D₁ D₂ : Die, IsTwoDicePair (2 * 3 * 5) s(D₁, D₂) ∧ D₁ ≠ standardDie (2 * 3 * 5) := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := Nat.prime_three
  have h5 : Nat.Prime 5 := by decide
  have h23 : (2 : ℕ) ≠ 3 := by decide
  have h25 : (2 : ℕ) ≠ 5 := by decide
  have h35 : (3 : ℕ) ≠ 5 := by decide
  have hv : IsValidPqrVec 1 0 0 0 := by rw [isValidPqrVec_def]; lia
  have hnn := (isValidPqrVec_iff_nonneg h2 h3 h5 h23 h25 h35
    (by lia) (by lia) (by lia) (by lia)).mp hv
  let D₁ : Die := dieOfPoly (pqrPoly 2 3 5 1 0 0 0) (by
    rw [pqrPoly_def, isDiePoly_X_mul_iff, ← isNonnegPoly_pqrPoly_iff]; exact hnn.1)
  let D₂ : Die := dieOfPoly (pqrPoly 2 3 5 1 2 2 2) (by
    rw [pqrPoly_def, isDiePoly_X_mul_iff, ← isNonnegPoly_pqrPoly_iff]; exact hnn.2)
  refine ⟨h2, h3, h5, h23, h25, h35,
    ncard_solutionDice_pqr h2 h3 h5 h23 h25 h35,
    ncard_twoDicePairs_pqr h2 h3 h5 h23 h25 h35,
    D₁, D₂, ?_, ?_⟩
  · exact (isTwoDicePair_pqr_iff h2 h3 h5 h23 h25 h35).mpr
      ⟨1, 0, 0, 0, by lia, by lia, by lia, by lia, hv, D₁, D₂, rfl,
        genPoly_dieOfPoly _ _, genPoly_dieOfPoly _ _⟩
  · intro hEq
    have hgp := congrArg Die.genPoly hEq
    rw [genPoly_dieOfPoly, genPoly_standardDie_pqr_eq h2 h3 h5 h23 h25 h35] at hgp
    have hinj := pqrPoly_inj h2 h3 h5 h23 h25 h35 hgp
    lia

end Papers.arxiv_2408_10331
