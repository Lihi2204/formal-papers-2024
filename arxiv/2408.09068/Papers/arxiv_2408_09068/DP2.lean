module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angus L. Gaudry and Vicky Mak-Hau, "A Rapid Algorithm for Beam Illumination Patterns and Hopping
Time Plan", arXiv:2408.09068 (2024-08-16), https://arxiv.org/abs/2408.09068. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_09068.Defs
public import Papers.arxiv_2408_09068.Form3Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Decomposition by Powers of Two (DP2) Heuristic

Formalization of the Decomposition by Powers of Two (DP2) heuristic algorithm and its
unconstrained structural feasibility and upper-bound guarantees under standard Lean axioms for the
satellite beam-hopping optimization problems of Gaudry and Mak-Hau (`arXiv:2408.09068v1`,
`ijcai22.tex`), covering greedy binary decomposition of integer
beam demands and unconstrained feasibility for the fixed-length and flexible-length super-frame
formulations.

## Main declarations

- **Greedy binary decomposition (`DP2`)**: `Papers.arxiv_2408_09068.dp2Step`,
  `Papers.arxiv_2408_09068.dp2Loop`, `Papers.arxiv_2408_09068.dp2MaxDemand`,
  `Papers.arxiv_2408_09068.dp2NumBits`, `Papers.arxiv_2408_09068.dp2Pattern`,
  `Papers.arxiv_2408_09068.dp2Weight`, `Papers.arxiv_2408_09068.dp2ActiveBits`,
  `Papers.arxiv_2408_09068.dp2LayerSet`, `Papers.arxiv_2408_09068.dp2Loop_invariant`,
  `Papers.arxiv_2408_09068.dp2Pattern_isBinary`,
  `Papers.arxiv_2408_09068.dp2Pattern_eq_testBit`,
  `Papers.arxiv_2408_09068.sum_dp2Weight_mul_dp2Pattern`,
  `Papers.arxiv_2408_09068.sum_dp2ActiveBits_mul`,
  `Papers.arxiv_2408_09068.sum_dp2ActiveBits_mul_real`.
- **Unconstrained feasibility and upper bounds**:
  `Papers.arxiv_2408_09068.dp2Weight_mem_sharpWeightSet`,
  `Papers.arxiv_2408_09068.dp2_isForm2Feasible_bot`,
  `Papers.arxiv_2408_09068.dp2_isForm2Feasible_bot_sharp`,
  `Papers.arxiv_2408_09068.dp2_isForm3UnboundedCardFeasible_bot`.

## Source correspondence

Anchored to `ijcai22.tex` (Section 4, lines 508–533):

- `\label{Sec:DP2}`, `\label{alg:greedy}` (lines 508–530): `dp2Step`, `dp2Loop`, `dp2MaxDemand`,
  `dp2NumBits`, `dp2Pattern`, `dp2Weight`, `dp2ActiveBits`, `dp2LayerSet`, `dp2Loop_invariant`,
  `dp2Pattern_eq_testBit`, `sum_dp2Weight_mul_dp2Pattern`, `sum_dp2ActiveBits_mul`.
- Unconstrained upper bound for Formulations 2 and 3 (line 533): `dp2Weight_mem_sharpWeightSet`,
  `dp2_isForm2Feasible_bot`, `dp2_isForm2Feasible_bot_sharp`,
  `dp2_isForm3UnboundedCardFeasible_bot`.

## Formalization Notes

Formalization notes for Section 4 (`ijcai22.tex`, lines 508–533):

- In Algorithm 1 (`\label{alg:greedy}`, line 528), the while loop decrements `K` down to `-1`
  before outputting `$P^0, \ldots, P^K$` and `$h^0, \ldots, h^K$` (and uses superscripts `h^j` in
  the output line rather than subscripts `h_j`), while the zero-demand case produces `0` layers;
  `dp2NumBits` separates the `dp2MaxDemand D = 0` case (`0` bits) from positive maximum demands
  (`Nat.log 2 (dp2MaxDemand D) + 1` bits, indexed `0` through `Nat.log 2 (dp2MaxDemand D)`).
-/

public section

namespace Papers.arxiv_2408_09068

/-! ### 1. Greedy decomposition by powers of two -/

section GreedyAlgorithm

/-- One greedy bit-peeling step at power `2 ^ k` on residual beam demands `rem`, returning
`(pattern, rem')` where `pattern b = 1` if `2 ^ k ≤ rem b` and `0` otherwise, and
`rem' b = rem b - 2 ^ k * pattern b`. -/
def dp2Step {B : Type*} (k : ℕ) (rem : B → ℕ) : (B → ℕ) × (B → ℕ) :=
  let pattern : B → ℕ := fun b ↦ if 2 ^ k ≤ rem b then 1 else 0
  (pattern, fun b ↦ rem b - 2 ^ k * pattern b)

/-- Definitional expansion of `dp2Step`. -/
lemma dp2Step_def {B : Type*} (k : ℕ) (rem : B → ℕ) :
    dp2Step k rem = (fun b ↦ if 2 ^ k ≤ rem b then 1 else 0,
      fun b ↦ rem b - 2 ^ k * (if 2 ^ k ≤ rem b then 1 else 0)) := by rfl

/-- Pointwise evaluation of the pattern component of `dp2Step`. -/
@[simp, grind =] lemma dp2Step_fst {B : Type*} (k : ℕ) (rem : B → ℕ) (b : B) :
    (dp2Step k rem).1 b = if 2 ^ k ≤ rem b then 1 else 0 := by rfl

/-- Pointwise evaluation of the residual-demand component of `dp2Step`. -/
@[simp, grind =] lemma dp2Step_snd {B : Type*} (k : ℕ) (rem : B → ℕ) (b : B) :
    (dp2Step k rem).2 b = rem b - 2 ^ k * (if 2 ^ k ≤ rem b then 1 else 0) := by rfl

/-- Top-down recursive greedy bit-peeling loop from bit index `k` down to `0`, returning the
indexed binary patterns `ℕ → B → ℕ` together with the final residual demands `B → ℕ`. -/
def dp2Loop {B : Type*} : ℕ → (B → ℕ) → (ℕ → B → ℕ) × (B → ℕ)
  | 0, rem =>
    let s := dp2Step 0 rem
    (fun j b ↦ if j = 0 then s.1 b else 0, s.2)
  | k + 1, rem =>
    let s := dp2Step (k + 1) rem
    let tail := dp2Loop k s.2
    (fun j b ↦ if j = k + 1 then s.1 b else tail.1 j b, tail.2)

/-- Base-case expansion of `dp2Loop` at index `0`. -/
lemma dp2Loop_zero {B : Type*} (rem : B → ℕ) :
    dp2Loop 0 rem = let s := dp2Step 0 rem; (fun j b ↦ if j = 0 then s.1 b else 0, s.2) := by
  rfl

/-- Recursive-step expansion of `dp2Loop` at index `k + 1`. -/
lemma dp2Loop_succ {B : Type*} (k : ℕ) (rem : B → ℕ) :
    dp2Loop (k + 1) rem =
      let s := dp2Step (k + 1) rem
      let tail := dp2Loop k s.2
      (fun j b ↦ if j = k + 1 then s.1 b else tail.1 j b, tail.2) := by rfl

/-- Pointwise pattern value at `0` for `dp2Loop 0 rem`. -/
@[simp, grind =] lemma dp2Loop_zero_fst {B : Type*} (rem : B → ℕ) (j : ℕ) (b : B) :
    (dp2Loop 0 rem).1 j b = if j = 0 then (dp2Step 0 rem).1 b else 0 := by rfl

/-- Pointwise residual demand for `dp2Loop 0 rem`. -/
@[simp, grind =] lemma dp2Loop_zero_snd {B : Type*} (rem : B → ℕ) (b : B) :
    (dp2Loop 0 rem).2 b = (dp2Step 0 rem).2 b := by rfl

/-- Pointwise pattern value for `dp2Loop (k + 1) rem`. -/
@[simp, grind =] lemma dp2Loop_succ_fst {B : Type*} (k : ℕ) (rem : B → ℕ) (j : ℕ) (b : B) :
    (dp2Loop (k + 1) rem).1 j b =
      if j = k + 1 then (dp2Step (k + 1) rem).1 b
      else (dp2Loop k (dp2Step (k + 1) rem).2).1 j b := by
  rfl

/-- Pointwise residual demand for `dp2Loop (k + 1) rem`. -/
@[simp, grind =] lemma dp2Loop_succ_snd {B : Type*} (k : ℕ) (rem : B → ℕ) (b : B) :
    (dp2Loop (k + 1) rem).2 b = (dp2Loop k (dp2Step (k + 1) rem).2).2 b := by rfl

/-- Any bit index strictly above `k` vanishes in `(dp2Loop k rem).1`. -/
lemma dp2Loop_fst_eq_zero_of_lt {B : Type*} (k : ℕ) (rem : B → ℕ) {j : ℕ}
    (hj : k < j) (b : B) :
    (dp2Loop k rem).1 j b = 0 := by
  induction k generalizing rem with
  | zero => rw [dp2Loop_zero_fst, ite_eq_right (Nat.ne_of_gt hj)]
  | succ k ih =>
    rw [dp2Loop_succ_fst, ite_eq_right (Nat.ne_of_gt hj)]
    exact ih (dp2Step (k + 1) rem).2 (Nat.lt_of_succ_lt hj)

/-- Loop invariant and exact binary-bit equivalence for `dp2Loop`: whenever every residual demand
lies below `2 ^ (k + 1)`, the final residual vanishes everywhere, all pattern entries lie in
`{0, 1}`, the weighted sum reconstructs `rem b`, and layer `j ≤ k` agrees with
`(rem b).testBit j`. -/
theorem dp2Loop_invariant {B : Type*} (k : ℕ) (rem : B → ℕ)
    (hrem : ∀ b, rem b < 2 ^ (k + 1)) :
    (∀ b, (dp2Loop k rem).2 b = 0) ∧
    (∀ j b, (dp2Loop k rem).1 j b ≤ 1) ∧
    (∀ b, ∑ j ∈ Finset.range (k + 1), 2 ^ j * (dp2Loop k rem).1 j b = rem b) ∧
    (∀ j ≤ k, ∀ b, (dp2Loop k rem).1 j b = if (rem b).testBit j then 1 else 0) := by
  induction k generalizing rem with
  | zero =>
    refine ⟨fun b ↦ ?_, fun j b ↦ ?_, fun b ↦ ?_, fun j hj b ↦ ?_⟩
    · have hrb : rem b < 2 := by simpa using hrem b
      simp only [dp2Loop_zero_snd, dp2Step_snd, pow_zero, one_mul]; split_ifs <;> omega
    · simp only [dp2Loop_zero_fst, dp2Step_fst]; split_ifs <;> omega
    · have hrb : rem b < 2 := by simpa using hrem b
      rw [Finset.sum_range_one]
      simp only [dp2Loop_zero_fst, dp2Step_fst, ↓reduceIte, pow_zero, one_mul]
      split_ifs <;> omega
    · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      have hrb : rem b < 2 := by simpa using hrem b
      simp only [dp2Loop_zero_fst, dp2Step_fst, ↓reduceIte, pow_zero]
      by_cases h1 : 1 ≤ rem b
      · have hrb1 : rem b = 1 := by omega
        rw [ite_eq_left h1, hrb1]; simp [Nat.testBit_zero]
      · have hrb0 : rem b = 0 := by omega
        rw [ite_eq_right h1, hrb0]; simp
  | succ k ih =>
    let s := dp2Step (k + 1) rem
    have hs_lt : ∀ b, s.2 b < 2 ^ (k + 1) := fun b ↦ by
      have hrb : rem b < 2 ^ (k + 1) + 2 ^ (k + 1) := by
        have h := hrem b; rw [Nat.pow_succ, Nat.mul_two] at h; exact h
      change (dp2Step (k + 1) rem).2 b < 2 ^ (k + 1)
      rw [dp2Step_snd]; split_ifs <;> simp only [mul_one, mul_zero] <;> omega
    have hs_sum : ∀ b, 2 ^ (k + 1) * s.1 b + s.2 b = rem b := fun b ↦ by
      change 2 ^ (k + 1) * (dp2Step (k + 1) rem).1 b + (dp2Step (k + 1) rem).2 b = rem b
      rw [dp2Step_fst, dp2Step_snd]; split_ifs <;> simp only [mul_one, mul_zero] <;> omega
    obtain ⟨ih_rem, ih_le, ih_sum, ih_bit⟩ := ih s.2 hs_lt
    refine ⟨fun b ↦ (dp2Loop_succ_snd k rem b).symm ▸ ih_rem b, fun j b ↦ ?_,
      fun b ↦ ?_, fun j hj b ↦ ?_⟩
    · rw [dp2Loop_succ_fst]; split_ifs
      · rw [dp2Step_fst]; split_ifs <;> omega
      · exact ih_le j b
    · rw [Finset.sum_range_succ, dp2Loop_succ_fst, ite_eq_left rfl]
      have hcongr : ∑ j ∈ Finset.range (k + 1), 2 ^ j * (dp2Loop (k + 1) rem).1 j b =
          ∑ j ∈ Finset.range (k + 1), 2 ^ j * (dp2Loop k s.2).1 j b :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [dp2Loop_succ_fst, ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hj))]
      rw [hcongr, ih_sum b, add_comm]; exact hs_sum b
    · rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
      · rw [dp2Loop_succ_fst, ite_eq_left rfl, dp2Step_fst]
        by_cases hge : 2 ^ (k + 1) ≤ rem b
        · rw [ite_eq_left hge, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge (hrem b),
            ite_eq_left rfl]
        · rw [ite_eq_right hge, Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hge)]; rfl
      · rw [dp2Loop_succ_fst, ite_eq_right (Nat.ne_of_lt hjlt),
          ih_bit j (Nat.lt_succ_iff.mp hjlt) b]
        by_cases hge : 2 ^ (k + 1) ≤ rem b
        · have hrem_eq : rem b = 2 ^ (k + 1) + s.2 b := by
            have hs1 : s.1 b = 1 := by
              change (dp2Step (k + 1) rem).1 b = 1; rw [dp2Step_fst, ite_eq_left hge]
            have hsum := hs_sum b; rw [hs1, mul_one] at hsum; exact hsum.symm
          rw [hrem_eq, Nat.testBit_two_pow_add_gt hjlt (s.2 b)]
        · have hs_eq : s.2 b = rem b := by
            change (dp2Step (k + 1) rem).2 b = rem b
            rw [dp2Step_snd, ite_eq_right hge, mul_zero, Nat.sub_zero]
          rw [hs_eq]

/-- Maximum demand `M = max {D b | b ∈ B}` across a finite beam set `B`. -/
def dp2MaxDemand {B : Type*} [Fintype B] (D : B → ℕ) : ℕ := Finset.univ.sup D

/-- Definitional equality for `dp2MaxDemand`. -/
lemma dp2MaxDemand_def {B : Type*} [Fintype B] (D : B → ℕ) :
    dp2MaxDemand D = Finset.univ.sup D := by rfl

/-- Every beam demand is bounded above by `dp2MaxDemand D`. -/
theorem le_dp2MaxDemand {B : Type*} [Fintype B] (D : B → ℕ) (b : B) :
    D b ≤ dp2MaxDemand D := Finset.le_sup (Finset.mem_univ b)

/-- `dp2MaxDemand D` vanishes if and only if every beam has demand `0`. -/
@[simp, grind =] theorem dp2MaxDemand_eq_zero_iff {B : Type*} [Fintype B] (D : B → ℕ) :
    dp2MaxDemand D = 0 ↔ ∀ b, D b = 0 := by
  rw [dp2MaxDemand_def, ← Nat.le_zero, Finset.sup_le_iff]; simp

/-- Number of binary layers produced by the greedy power-of-two decomposition: `0` when all
demands are `0`, and `Nat.log 2 (dp2MaxDemand D) + 1` otherwise. -/
def dp2NumBits {B : Type*} [Fintype B] (D : B → ℕ) : ℕ :=
  if dp2MaxDemand D = 0 then 0 else Nat.log 2 (dp2MaxDemand D) + 1

/-- Definitional equality for `dp2NumBits`. -/
lemma dp2NumBits_def {B : Type*} [Fintype B] (D : B → ℕ) :
    dp2NumBits D = if dp2MaxDemand D = 0 then 0 else Nat.log 2 (dp2MaxDemand D) + 1 := by rfl

/-- `dp2NumBits D = 0` if and only if `dp2MaxDemand D = 0`. -/
@[simp, grind =] theorem dp2NumBits_eq_zero_iff {B : Type*} [Fintype B] (D : B → ℕ) :
    dp2NumBits D = 0 ↔ dp2MaxDemand D = 0 := by
  by_cases h : dp2MaxDemand D = 0 <;> simp [dp2NumBits_def, h]

/-- Every beam demand is strictly less than `2 ^ dp2NumBits D`. -/
theorem lt_two_pow_dp2NumBits {B : Type*} [Fintype B] (D : B → ℕ) (b : B) :
    D b < 2 ^ dp2NumBits D := by
  rw [dp2NumBits_def]; split_ifs with h
  · rw [(dp2MaxDemand_eq_zero_iff D).mp h b, pow_zero]; exact Nat.zero_lt_one
  · exact lt_of_le_of_lt (le_dp2MaxDemand D b) (Nat.lt_pow_succ_log_self Nat.one_lt_two _)

/-- Binary beam illumination pattern `P^j_b` generated by the greedy power-of-two decomposition
for layer `j`. -/
def dp2Pattern {B : Type*} [Fintype B] (D : B → ℕ) (j : ℕ) (b : B) : ℕ :=
  if dp2MaxDemand D = 0 then 0 else (dp2Loop (Nat.log 2 (dp2MaxDemand D)) D).1 j b

/-- Definitional equality for `dp2Pattern`. -/
lemma dp2Pattern_def {B : Type*} [Fintype B] (D : B → ℕ) (j : ℕ) (b : B) :
    dp2Pattern D j b =
      if dp2MaxDemand D = 0 then 0 else (dp2Loop (Nat.log 2 (dp2MaxDemand D)) D).1 j b := by
  rfl

/-- Every entry `dp2Pattern D j b` is at most `1`. -/
theorem dp2Pattern_le_one {B : Type*} [Fintype B] (D : B → ℕ) (j : ℕ) (b : B) :
    dp2Pattern D j b ≤ 1 := by
  rw [dp2Pattern_def]; split_ifs with h
  · exact Nat.zero_le 1
  · have hrem : ∀ b', D b' < 2 ^ (Nat.log 2 (dp2MaxDemand D) + 1) := fun b' ↦
      lt_of_le_of_lt (le_dp2MaxDemand D b') (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
    exact (dp2Loop_invariant (Nat.log 2 (dp2MaxDemand D)) D hrem).2.1 j b

/-- Every entry `dp2Pattern D j b` equals `0` or `1`. -/
theorem dp2Pattern_zero_or_one {B : Type*} [Fintype B] (D : B → ℕ) (j : ℕ) (b : B) :
    dp2Pattern D j b = 0 ∨ dp2Pattern D j b = 1 := by
  have hle := dp2Pattern_le_one D j b; omega

/-- Every real-cast pattern entry `(dp2Pattern D j b : ℝ)` is binary (`0` or `1`). -/
theorem dp2Pattern_isBinary {B : Type*} [Fintype B] (D : B → ℕ) (j : ℕ) (b : B) :
    Optimization.IsBinary (dp2Pattern D j b : ℝ) := by
  rcases dp2Pattern_zero_or_one D j b with h0 | h1
  · rw [h0, Nat.cast_zero]; exact Optimization.isBinary_zero
  · rw [h1, Nat.cast_one]; exact Optimization.isBinary_one

/-- Layers at or above `dp2NumBits D` vanish identically in `dp2Pattern D`. -/
theorem dp2Pattern_eq_zero_of_le {B : Type*} [Fintype B] (D : B → ℕ) {j : ℕ}
    (hj : dp2NumBits D ≤ j) (b : B) :
    dp2Pattern D j b = 0 := by
  rw [dp2Pattern_def]; split_ifs with h
  · rfl
  · rw [dp2NumBits_def, ite_eq_right h] at hj
    exact dp2Loop_fst_eq_zero_of_lt (Nat.log 2 (dp2MaxDemand D)) D hj b

/-- For every layer `j < dp2NumBits D`, `dp2Pattern D j b` equals the `j`-th binary bit of `D b`.
-/
theorem dp2Pattern_eq_testBit {B : Type*} [Fintype B] (D : B → ℕ) {j : ℕ}
    (hj : j < dp2NumBits D) (b : B) :
    dp2Pattern D j b = if (D b).testBit j then 1 else 0 := by
  have hne : dp2MaxDemand D ≠ 0 := fun h0 ↦ by
    rw [dp2NumBits_def, ite_eq_left h0] at hj; exact Nat.not_lt_zero j hj
  rw [dp2NumBits_def, ite_eq_right hne] at hj; rw [dp2Pattern_def, ite_eq_right hne]
  have hrem : ∀ b', D b' < 2 ^ (Nat.log 2 (dp2MaxDemand D) + 1) := fun b' ↦
    lt_of_le_of_lt (le_dp2MaxDemand D b') (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
  exact (dp2Loop_invariant (Nat.log 2 (dp2MaxDemand D)) D hrem).2.2.2 j
    (Nat.lt_succ_iff.mp hj) b

/-- Power-of-two weight `h_j = 2 ^ j` associated with layer `j` of the greedy power-of-two
decomposition. -/
def dp2Weight (j : ℕ) : ℕ := 2 ^ j

/-- Definitional equality for `dp2Weight`. -/
lemma dp2Weight_def (j : ℕ) : dp2Weight j = 2 ^ j := by rfl

/-- Every DP2 layer weight `dp2Weight j` is at least `1`. -/
theorem one_le_dp2Weight (j : ℕ) : 1 ≤ dp2Weight j := by
  rw [dp2Weight_def]; exact Nat.one_le_two_pow

/-- Summing `dp2Weight j * dp2Pattern D j b` over `0 ≤ j < dp2NumBits D` reconstructs `D b`. -/
theorem sum_dp2Weight_mul_dp2Pattern {B : Type*} [Fintype B] (D : B → ℕ) (b : B) :
    ∑ j ∈ Finset.range (dp2NumBits D), dp2Weight j * dp2Pattern D j b = D b := by
  by_cases h0 : dp2MaxDemand D = 0
  · rw [dp2NumBits_def, ite_eq_left h0, Finset.range_zero, Finset.sum_empty]
    exact ((dp2MaxDemand_eq_zero_iff D).mp h0 b).symm
  · rw [dp2NumBits_def, ite_eq_right h0]
    have hrem : ∀ b', D b' < 2 ^ (Nat.log 2 (dp2MaxDemand D) + 1) := fun b' ↦
      lt_of_le_of_lt (le_dp2MaxDemand D b') (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
    have hsum := (dp2Loop_invariant (Nat.log 2 (dp2MaxDemand D)) D hrem).2.2.1 b
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    rw [dp2Weight_def, dp2Pattern_def, ite_eq_right h0]

/-- Subset of bit indices in `Finset.range (dp2NumBits D)` for which at least one beam is
illuminated (`dp2Pattern D j b = 1`). -/
def dp2ActiveBits {B : Type*} [Fintype B] (D : B → ℕ) : Finset ℕ :=
  (Finset.range (dp2NumBits D)).filter (fun j ↦ ∃ b, dp2Pattern D j b = 1)

/-- Definitional equality for `dp2ActiveBits`. -/
lemma dp2ActiveBits_def {B : Type*} [Fintype B] (D : B → ℕ) :
    dp2ActiveBits D =
      (Finset.range (dp2NumBits D)).filter (fun j ↦ ∃ b, dp2Pattern D j b = 1) := by
  rfl

/-- Membership characterization for `dp2ActiveBits`. -/
@[simp, grind =] lemma mem_dp2ActiveBits_iff {B : Type*} [Fintype B] (D : B → ℕ) (j : ℕ) :
    j ∈ dp2ActiveBits D ↔ j < dp2NumBits D ∧ ∃ b, dp2Pattern D j b = 1 := by
  rw [dp2ActiveBits_def, Finset.mem_filter, Finset.mem_range]

/-- Every active bit index set has cardinality at most `dp2NumBits D`. -/
theorem card_dp2ActiveBits_le {B : Type*} [Fintype B] (D : B → ℕ) :
    (dp2ActiveBits D).card ≤ dp2NumBits D := by
  rw [dp2ActiveBits_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range (dp2NumBits D))

/-- Summing `dp2Weight j * dp2Pattern D j b` over `dp2ActiveBits D` reconstructs `D b`. -/
theorem sum_dp2ActiveBits_mul {B : Type*} [Fintype B] (D : B → ℕ) (b : B) :
    ∑ j ∈ dp2ActiveBits D, dp2Weight j * dp2Pattern D j b = D b := by
  rw [dp2ActiveBits_def, Finset.sum_filter]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_dp2Weight_mul_dp2Pattern D b)
  split_ifs with hj
  · rfl
  · have hzero : dp2Pattern D j b = 0 := by
      rcases dp2Pattern_zero_or_one D j b with h0 | h1
      · exact h0
      · exact absurd ⟨b, h1⟩ hj
    rw [hzero, mul_zero]

/-- Real-valued reconstruction of beam demand `(D b : ℝ)` by summing
`(dp2Weight j.1 : ℝ) * (dp2Pattern D j.1 b : ℝ)` over active bit indices `j ∈ dp2ActiveBits D`.
-/
theorem sum_dp2ActiveBits_mul_real {B : Type*} [Fintype B] (D : B → ℕ) (b : B) :
    ∑ j : {j // j ∈ dp2ActiveBits D},
      (dp2Weight j.1 : ℝ) * (dp2Pattern D j.1 b : ℝ) = (D b : ℝ) := by
  rw [Finset.sum_coe_sort (dp2ActiveBits D)
    (fun j ↦ (dp2Weight j : ℝ) * (dp2Pattern D j b : ℝ))]
  have hcast :
      ((∑ j ∈ dp2ActiveBits D, dp2Weight j * dp2Pattern D j b : ℕ) : ℝ) =
        ∑ j ∈ dp2ActiveBits D, (dp2Weight j : ℝ) * (dp2Pattern D j b : ℝ) := by
    rw [Nat.cast_sum]; simp only [Nat.cast_mul]
  rw [← hcast, sum_dp2ActiveBits_mul]

/-- Set of beams illuminated in layer `j` of the greedy power-of-two decomposition. -/
def dp2LayerSet {B : Type*} [Fintype B] (D : B → ℕ) (j : ℕ) : Finset B :=
  Finset.univ.filter (fun b ↦ dp2Pattern D j b = 1)

/-- Definitional equality for `dp2LayerSet`. -/
lemma dp2LayerSet_def {B : Type*} [Fintype B] (D : B → ℕ) (j : ℕ) :
    dp2LayerSet D j = Finset.univ.filter (fun b ↦ dp2Pattern D j b = 1) := by rfl

/-- Membership characterization for `dp2LayerSet`. -/
@[simp, grind =] lemma mem_dp2LayerSet_iff {B : Type*} [Fintype B] (D : B → ℕ) (j : ℕ)
    (b : B) :
    b ∈ dp2LayerSet D j ↔ dp2Pattern D j b = 1 := by
  rw [dp2LayerSet_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ b)

/-- Whenever `j < dp2NumBits D` and `dp2Pattern D j b = 1`, the weight `dp2Weight j` does not
exceed `D b`. -/
theorem dp2Weight_le_of_dp2Pattern_eq_one {B : Type*} [Fintype B] (D : B → ℕ) {j : ℕ}
    (hj : j < dp2NumBits D) {b : B} (hb : dp2Pattern D j b = 1) :
    dp2Weight j ≤ D b := by
  calc
    dp2Weight j = dp2Weight j * dp2Pattern D j b := by rw [hb, mul_one]
    _ ≤ ∑ i ∈ Finset.range (dp2NumBits D), dp2Weight i * dp2Pattern D i b :=
      Finset.single_le_sum (f := fun i ↦ dp2Weight i * dp2Pattern D i b)
        (fun i _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hj)
    _ = D b := sum_dp2Weight_mul_dp2Pattern D b

/-- Every active DP2 bit weight `dp2Weight j` (`j ∈ dp2ActiveBits D`) is bounded by
`dp2MaxDemand D`. -/
theorem dp2Weight_le_dp2MaxDemand {B : Type*} [Fintype B] (D : B → ℕ) {j : ℕ}
    (hj : j ∈ dp2ActiveBits D) :
    dp2Weight j ≤ dp2MaxDemand D := by
  obtain ⟨hj_lt, b, hb⟩ := (mem_dp2ActiveBits_iff D j).mp hj
  exact (dp2Weight_le_of_dp2Pattern_eq_one D hj_lt hb).trans (le_dp2MaxDemand D b)

/-- Every active DP2 bit weight `dp2Weight j` (`j ∈ dp2ActiveBits D`) belongs to
`sharpWeightSet (dp2MaxDemand D)`. -/
theorem dp2Weight_mem_sharpWeightSet {B : Type*} [Fintype B] (D : B → ℕ) {j : ℕ}
    (hj : j ∈ dp2ActiveBits D) :
    dp2Weight j ∈ sharpWeightSet (dp2MaxDemand D) :=
  (mem_sharpWeightSet_iff (dp2MaxDemand D) (dp2Weight j)).mpr
    ⟨one_le_dp2Weight j, dp2Weight_le_dp2MaxDemand D hj⟩

end GreedyAlgorithm

/-! ### 2. Unconstrained DP2 feasibility and upper bounds -/

section UnconstrainedUpperBounds

/-- Without interference or cardinality constraints (`G = ⊥`), the greedy power-of-two
decomposition yields an integer-feasible solution to the linearized fixed-length super-frame BILP
over any weight set `H` containing all active weights `dp2Weight j`, with objective value
`(dp2ActiveBits D).card ≤ dp2NumBits D`. -/
theorem dp2_isForm2Feasible_bot {B : Type*} [Fintype B] (D : B → ℕ) (H : Finset ℕ)
    (hH : ∀ j ∈ dp2ActiveBits D, dp2Weight j ∈ H) :
    ∃ (z : Fin (dp2ActiveBits D).card → ℕ → ℝ)
      (y : Fin (dp2ActiveBits D).card → ℕ → B → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph B) H (fun b ↦ (D b : ℝ)) z y ∧
      fixedSFObj H z = ((dp2ActiveBits D).card : ℝ) ∧
      fixedSFObj H z ≤ (dp2NumBits D : ℝ) := by
  classical
  let e : {j // j ∈ dp2ActiveBits D} ≃ Fin (dp2ActiveBits D).card := (dp2ActiveBits D).equivFin
  let z : Fin (dp2ActiveBits D).card → ℕ → ℝ :=
    fun p h ↦ if h = dp2Weight (e.symm p).1 then 1 else 0
  let y : Fin (dp2ActiveBits D).card → ℕ → B → ℝ :=
    fun p h b ↦ if h = dp2Weight (e.symm p).1 then (dp2Pattern D (e.symm p).1 b : ℝ) else 0
  have hobj : fixedSFObj H z = ((dp2ActiveBits D).card : ℝ) := by
    rw [fixedSFObj_def]
    have hp : ∀ p : Fin (dp2ActiveBits D).card, ∑ h ∈ H, z p h = 1 := fun p ↦ by
      dsimp [z]; rw [Finset.sum_ite_eq', ite_eq_left (hH (e.symm p).1 (e.symm p).2)]
    simp_rw [hp]; simp
  refine ⟨z, y, ?_, hobj, ?_⟩
  · rw [isForm2Feasible_iff]
    refine ⟨fun p h _ ↦ Optimization.isBinary_ite _, fun p h b _ ↦ ?_, ?_, fun b ↦ ?_⟩
    · dsimp [y]; split_ifs
      · exact dp2Pattern_isBinary D (e.symm p).1 b
      · exact Optimization.isBinary_zero
    · rw [isForm1Core_iff]
      refine ⟨fun p h b _ ↦ ?_, fun p ↦ ?_, fun p h b b' _ hadj ↦ ?_⟩
      · dsimp [z, y]; split_ifs
        · exact_mod_cast dp2Pattern_le_one D (e.symm p).1 b
        · exact le_rfl
      · dsimp [z]; rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      · exact False.elim ((SimpleGraph.bot_adj b b').mp hadj)
    · have hp : ∀ p : Fin (dp2ActiveBits D).card, ∑ h ∈ H, (h : ℝ) * y p h b =
          (dp2Weight (e.symm p).1 : ℝ) * (dp2Pattern D (e.symm p).1 b : ℝ) := fun p ↦ by
        dsimp [y]; rw [Finset.sum_eq_single (dp2Weight (e.symm p).1)]
        · rw [ite_eq_left rfl]
        · intro h _ hne; rw [ite_eq_right hne, mul_zero]
        · intro hnot; exact absurd (hH (e.symm p).1 (e.symm p).2) hnot
      simp_rw [hp]
      rw [Equiv.sum_comp e.symm (fun j : {j // j ∈ dp2ActiveBits D} ↦
        (dp2Weight j.1 : ℝ) * (dp2Pattern D j.1 b : ℝ))]
      exact sum_dp2ActiveBits_mul_real D b
  · rw [hobj]; exact_mod_cast card_dp2ActiveBits_le D

/-- Specialization of `dp2_isForm2Feasible_bot` to the sharp candidate weight set
`sharpWeightSet (dp2MaxDemand D)`. -/
theorem dp2_isForm2Feasible_bot_sharp {B : Type*} [Fintype B] (D : B → ℕ) :
    ∃ (z : Fin (dp2ActiveBits D).card → ℕ → ℝ)
      (y : Fin (dp2ActiveBits D).card → ℕ → B → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph B) (sharpWeightSet (dp2MaxDemand D))
        (fun b ↦ (D b : ℝ)) z y ∧
      fixedSFObj (sharpWeightSet (dp2MaxDemand D)) z = ((dp2ActiveBits D).card : ℝ) ∧
      fixedSFObj (sharpWeightSet (dp2MaxDemand D)) z ≤ (dp2NumBits D : ℝ) :=
  dp2_isForm2Feasible_bot D (sharpWeightSet (dp2MaxDemand D))
    fun _ hj ↦ dp2Weight_mem_sharpWeightSet D hj

/-- Without interference or cardinality constraints (`G = ⊥`), the greedy power-of-two
decomposition yields an unbounded-cardinality feasible solution to the flexible-length super-frame
MILP with Big-M bound `dp2MaxDemand D` and objective value `(dp2ActiveBits D).card ≤ dp2NumBits D`.
-/
theorem dp2_isForm3UnboundedCardFeasible_bot {B : Type*} [Fintype B] (D : B → ℕ) :
    ∃ (z : Fin (dp2ActiveBits D).card → ℝ) (y : Fin (dp2ActiveBits D).card → B → ℝ)
      (T : Fin (dp2ActiveBits D).card → ℝ) (x : Fin (dp2ActiveBits D).card → B → ℝ),
      IsForm3UnboundedCardFeasible (⊥ : SimpleGraph B) (fun b ↦ (D b : ℝ))
        (dp2MaxDemand D : ℝ) z y T x ∧
      flexSFObj z = ((dp2ActiveBits D).card : ℝ) ∧
      flexSFObj z ≤ (dp2NumBits D : ℝ) := by
  classical
  let e : {j // j ∈ dp2ActiveBits D} ≃ Fin (dp2ActiveBits D).card := (dp2ActiveBits D).equivFin
  let z : Fin (dp2ActiveBits D).card → ℝ := fun _ ↦ 1
  let y : Fin (dp2ActiveBits D).card → B → ℝ := fun p b ↦ (dp2Pattern D (e.symm p).1 b : ℝ)
  let T : Fin (dp2ActiveBits D).card → ℝ := fun p ↦ (dp2Weight (e.symm p).1 : ℝ)
  let x : Fin (dp2ActiveBits D).card → B → ℝ :=
    fun p b ↦ (dp2Weight (e.symm p).1 : ℝ) * (dp2Pattern D (e.symm p).1 b : ℝ)
  have hobj : flexSFObj z = ((dp2ActiveBits D).card : ℝ) := by rw [flexSFObj_def]; simp [z]
  refine ⟨z, y, T, x, ?_, hobj, ?_⟩
  · rw [isForm3UnboundedCardFeasible_iff]
    refine ⟨fun _ ↦ Optimization.isBinary_one, fun p b ↦ dp2Pattern_isBinary D (e.symm p).1 b,
      fun _ ↦ Nat.cast_nonneg _, fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ?_⟩
    rw [isForm3Core_iff]
    refine ⟨fun p b ↦ ?_, fun p b ↦ ?_, fun b ↦ ?_, fun p b ↦ ?_, fun p b ↦ ?_,
      fun p b b' hadj ↦ ?_⟩
    · dsimp [y, z]; exact_mod_cast dp2Pattern_le_one D (e.symm p).1 b
    · dsimp [x, y]
      rcases dp2Pattern_zero_or_one D (e.symm p).1 b with h0 | h1
      · rw [h0, Nat.cast_zero, mul_zero, mul_zero]
      · rw [h1, Nat.cast_one, mul_one, mul_one]
        exact_mod_cast dp2Weight_le_of_dp2Pattern_eq_one D
          ((mem_dp2ActiveBits_iff D (e.symm p).1).mp (e.symm p).2).1 h1
    · dsimp [x]
      rw [Equiv.sum_comp e.symm (fun j : {j // j ∈ dp2ActiveBits D} ↦
        (dp2Weight j.1 : ℝ) * (dp2Pattern D j.1 b : ℝ))]
      exact sum_dp2ActiveBits_mul_real D b
    · dsimp [x, y, T]; rcases dp2Pattern_zero_or_one D (e.symm p).1 b with h0 | h1
      · rw [h0, Nat.cast_zero, mul_zero, sub_zero, mul_one]
        exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · rw [h1, Nat.cast_one, mul_one, sub_self, mul_zero, add_zero]
    · dsimp [x, y, T]; rcases dp2Pattern_zero_or_one D (e.symm p).1 b with h0 | h1
      · rw [h0, Nat.cast_zero, mul_zero, sub_zero, mul_one, sub_nonpos]
        exact_mod_cast dp2Weight_le_dp2MaxDemand D (e.symm p).2
      · rw [h1, Nat.cast_one, mul_one, sub_self, mul_zero, sub_zero]
    · exact False.elim ((SimpleGraph.bot_adj b b').mp hadj)
  · rw [hobj]; exact_mod_cast card_dp2ActiveBits_le D

end UnconstrainedUpperBounds

end Papers.arxiv_2408_09068
