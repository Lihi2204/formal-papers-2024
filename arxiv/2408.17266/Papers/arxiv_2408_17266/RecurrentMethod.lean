module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze,
"Sufficient conditions for solvability of linear Diophantine equations, and Frobenius numbers",
arXiv:2408.17266, https://arxiv.org/abs/2408.17266.
Original paper copyright (c) 2024 Eteri Samsonadze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2408_17266.Defs
public import Papers.arxiv_2408_17266.CoprimeAndScaling

import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Binary Recurrent Method for Linear Diophantine Equations and Frobenius Numbers

This module formalizes the binary parity-reduction recurrence for Sylvester's denumerant $P(b)$,
the resulting necessary and sufficient solvability criteria in terms of $\{0,1\}$-subset sums,
a small-target unsolvability criterion, and the five-variable Frobenius number computation
$g(6, 8, 11, 13, 15) = 10$.

## Main declarations

- `Papers.«arxiv-2408.17266».subsetSolutionSet`, `Papers.«arxiv-2408.17266».subsetDenumerant`,
  `Papers.«arxiv-2408.17266».evenRecurrenceCutoff`,
  `Papers.«arxiv-2408.17266».oddRecurrenceCutoff`: the $\{0,1\}$-solution set, its cardinality
  $P^\ast(d)$, and the recurrence cutoffs $s_1 = \lfloor (\sum a_i)/2 \rfloor$ and
  $s_2 = \lfloor (\sum a_i - 1)/2 \rfloor$.
- `Papers.«arxiv-2408.17266».denumerant_even_eq_sum`,
  `Papers.«arxiv-2408.17266».denumerant_odd_eq_sum`: the binary parity recurrence for $P(b)$.
- `Papers.«arxiv-2408.17266».isSolvable_even_iff_exists_subsetDenumerant`,
  `Papers.«arxiv-2408.17266».isSolvable_odd_iff_exists_subsetDenumerant`: solvability criteria
  via non-vanishing of $P^\ast(2k)$ / $P^\ast(2k+1)$ and $P(\lfloor b/2 \rfloor - k)$.
- `Papers.«arxiv-2408.17266».subsetSumSet`, `Papers.«arxiv-2408.17266».evenSubsetSums`,
  `Papers.«arxiv-2408.17266».oddSubsetSums`, `Papers.«arxiv-2408.17266».halfEvenSubsetSums`,
  `Papers.«arxiv-2408.17266».halfOddSubsetSums`: the finite sets $T, D, C, D', C'$ of $\{0,1\}$
  subset sums, their even/odd parts, and their floored halves, together with the divisibility
  criterion (`isSolvable_of_dvd_of_mem_subsetSumSet`) and parity-reduction solvability theorems
  (`isSolvable_even_iff_exists_halfEven`, `isSolvable_odd_iff_exists_halfOdd`).
- `Papers.«arxiv-2408.17266».not_isSolvable_of_lt_two_mul_min_of_notMem`,
  `Papers.«arxiv-2408.17266».isSolvable_of_mem_subsetSumSet`: solvability and unsolvability below
  $2 \min_i a_i$.
- `Papers.«arxiv-2408.17266».frobeniusNumber_six_eight_11_13_15`: evaluation
  $g(6, 8, 11, 13, 15) = 10$ via the recurrent method and scaled even solvability.

## Source correspondence

All references are to `Sufficient_conditions_for_solvability.tex`
(`arXiv:2408.17266`, Section 2):

- Theorem 2.19: `denumerant_even_eq_sum`, `denumerant_odd_eq_sum` (note that neither $n \ge 2$ nor
  $\gcd(a_1, \dots, a_n) = 1$ is needed for the parity recurrence; positivity `∀ i, 0 < a i`
  suffices to ensure finite solution sets).
- Proposition 2.20: `isSolvable_even_iff_exists_subsetDenumerant`,
  `isSolvable_odd_iff_exists_subsetDenumerant`.
- Sets $T, D, C, D', C'$, divisibility remark, and Theorem 2.21: `subsetSumSet`,
  `evenSubsetSums`, `oddSubsetSums`, `halfEvenSubsetSums`, `halfOddSubsetSums`,
  `isSolvable_of_dvd_of_mem_subsetSumSet`, `isSolvable_even_iff_exists_halfEven`,
  `isSolvable_odd_iff_exists_halfOdd`.
- Proposition 2.22: `not_isSolvable_of_lt_two_mul_min_of_notMem`, `isSolvable_of_mem_subsetSumSet`.
- Example 2.23: `subsetSumSet_six_eight_11_13_15`, `halfEvenSubsetSums_six_eight_11_13_15`,
  `halfOddSubsetSums_six_eight_11_13_15`, `frobeniusNumber_six_eight_11_13_15`.
-/

@[expose] public section

namespace Papers.arxiv_2408_17266

/-! ### 1. Binary $\{0, 1\}$-solution set, $P^\ast(d)$, and cutoffs -/

/-- The set of `{0, 1}`-valued solutions `x : Fin n → ℕ` to `∑ i, (a i : ℤ) * (x i : ℤ) = d`. -/
def subsetSolutionSet {n : ℕ} (a : Fin n → ℕ) (d : ℤ) : Set (Fin n → ℕ) :=
  {x | (∑ i, (a i : ℤ) * (x i : ℤ)) = d ∧ ∀ i, x i ≤ 1}

/-- Definitional expansion of `subsetSolutionSet`. -/
theorem subsetSolutionSet_def {n : ℕ} (a : Fin n → ℕ) (d : ℤ) :
    subsetSolutionSet a d = {x | (∑ i, (a i : ℤ) * (x i : ℤ)) = d ∧ ∀ i, x i ≤ 1} :=
  rfl

/-- Membership characterization for `subsetSolutionSet`. -/
@[simp, grind =]
theorem mem_subsetSolutionSet_iff {n : ℕ} {a : Fin n → ℕ} {d : ℤ} {x : Fin n → ℕ} :
    x ∈ subsetSolutionSet a d ↔ (∑ i, (a i : ℤ) * (x i : ℤ)) = d ∧ ∀ i, x i ≤ 1 :=
  Iff.rfl

/-- For `d < 0`, `subsetSolutionSet a d` is empty. -/
theorem subsetSolutionSet_of_neg {n : ℕ} {a : Fin n → ℕ} {d : ℤ} (hd : d < 0) :
    subsetSolutionSet a d = ∅ := by
  ext x
  simp only [mem_subsetSolutionSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hsum, -⟩
  have hnonneg : (0 : ℤ) ≤ ∑ i, (a i : ℤ) * (x i : ℤ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  omega

/-- For `d > ∑ i, a i`, `subsetSolutionSet a d` is empty. -/
theorem subsetSolutionSet_of_sum_lt {n : ℕ} {a : Fin n → ℕ} {d : ℤ}
    (hd : ((∑ i, a i : ℕ) : ℤ) < d) :
    subsetSolutionSet a d = ∅ := by
  ext x
  simp only [mem_subsetSolutionSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hsum, hle1⟩
  have hbound : ∑ i, (a i : ℤ) * (x i : ℤ) ≤ ((∑ i, a i : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi : (x i : ℤ) ≤ 1 := by exact_mod_cast hle1 i
    nlinarith [Nat.cast_nonneg (α := ℤ) (a i)]
  omega

/-- `subsetSolutionSet a d` is always finite because every coordinate satisfies `x i ≤ 1`. -/
theorem finite_subsetSolutionSet {n : ℕ} (a : Fin n → ℕ) (d : ℤ) :
    (subsetSolutionSet a d).Finite := by
  refine (Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset ℕ)).finite_toSet.subset ?_
  intro x hx
  rw [mem_subsetSolutionSet_iff] at hx
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hle := hx.2 i
  omega

/-- The count $P^\ast(d)$ of `{0, 1}`-valued solutions to `∑ i, (a i : ℤ) * (x i : ℤ) = d`. -/
noncomputable def subsetDenumerant {n : ℕ} (a : Fin n → ℕ) (d : ℤ) : ℕ :=
  (subsetSolutionSet a d).ncard

/-- Definitional expansion of `subsetDenumerant`. -/
theorem subsetDenumerant_def {n : ℕ} (a : Fin n → ℕ) (d : ℤ) :
    subsetDenumerant a d = (subsetSolutionSet a d).ncard :=
  rfl

/-- For `d < 0`, `subsetDenumerant a d = 0`. -/
theorem subsetDenumerant_of_neg {n : ℕ} {a : Fin n → ℕ} {d : ℤ} (hd : d < 0) :
    subsetDenumerant a d = 0 := by
  rw [subsetDenumerant_def, subsetSolutionSet_of_neg hd, Set.ncard_empty]

/-- For `d > ∑ i, a i`, `subsetDenumerant a d = 0`. -/
theorem subsetDenumerant_of_sum_lt {n : ℕ} {a : Fin n → ℕ} {d : ℤ}
    (hd : ((∑ i, a i : ℕ) : ℤ) < d) :
    subsetDenumerant a d = 0 := by
  rw [subsetDenumerant_def, subsetSolutionSet_of_sum_lt hd, Set.ncard_empty]

/-- `subsetDenumerant a d ≠ 0` if and only if `subsetSolutionSet a d` is nonempty. -/
theorem subsetDenumerant_ne_zero_iff {n : ℕ} {a : Fin n → ℕ} {d : ℤ} :
    subsetDenumerant a d ≠ 0 ↔ (subsetSolutionSet a d).Nonempty := by
  rw [subsetDenumerant_def, ← Nat.pos_iff_ne_zero,
    Set.ncard_pos (finite_subsetSolutionSet a d)]

/-- `0 < subsetDenumerant a d` if and only if `subsetSolutionSet a d` is nonempty. -/
theorem subsetDenumerant_pos_iff {n : ℕ} {a : Fin n → ℕ} {d : ℤ} :
    0 < subsetDenumerant a d ↔ (subsetSolutionSet a d).Nonempty := by
  rw [Nat.pos_iff_ne_zero, subsetDenumerant_ne_zero_iff]

/-- The even-target recurrence cutoff `(∑ i, a i) / 2`. -/
def evenRecurrenceCutoff {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  (∑ i, a i) / 2

/-- Definitional expansion of `evenRecurrenceCutoff`. -/
theorem evenRecurrenceCutoff_def {n : ℕ} (a : Fin n → ℕ) :
    evenRecurrenceCutoff a = (∑ i, a i) / 2 :=
  rfl

/-- The odd-target recurrence cutoff `(∑ i, a i - 1) / 2`. -/
def oddRecurrenceCutoff {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  (∑ i, a i - 1) / 2

/-- Definitional expansion of `oddRecurrenceCutoff`. -/
theorem oddRecurrenceCutoff_def {n : ℕ} (a : Fin n → ℕ) :
    oddRecurrenceCutoff a = (∑ i, a i - 1) / 2 :=
  rfl

/-- Rational floor formula for `evenRecurrenceCutoff`. -/
theorem evenRecurrenceCutoff_eq_floor {n : ℕ} (a : Fin n → ℕ) :
    ((evenRecurrenceCutoff a : ℕ) : ℤ) = ⌊(∑ i, (a i : ℚ)) / 2⌋ := by
  rw [evenRecurrenceCutoff_def]
  symm
  rw [Int.floor_eq_iff]
  set S : ℕ := ∑ i, a i
  have h1 : 2 * (S / 2) ≤ S := Nat.mul_div_le S 2
  have h2 : S < 2 * (S / 2 + 1) := by omega
  have hq1 : (2 : ℚ) * ((S / 2 : ℕ) : ℚ) ≤ (S : ℚ) := by exact_mod_cast h1
  have hq2 : (S : ℚ) < (2 : ℚ) * (((S / 2 : ℕ) : ℚ) + 1) := by exact_mod_cast h2
  have hsum : ∑ i, (a i : ℚ) = (S : ℚ) := by simp [S]
  have hdiv : (2 : ℚ) * ((S : ℚ) / 2) = (S : ℚ) := by ring
  rw [hsum]
  simp only [Int.cast_natCast]
  constructor <;> linarith

/-- Rational floor formula for `oddRecurrenceCutoff` when at least one coefficient is at
least `1`. -/
theorem oddRecurrenceCutoff_eq_floor {n : ℕ} (a : Fin n → ℕ) (hpos : ∃ i, 1 ≤ a i) :
    ((oddRecurrenceCutoff a : ℕ) : ℤ) = ⌊((∑ i, (a i : ℚ)) - 1) / 2⌋ := by
  rw [oddRecurrenceCutoff_def]
  symm
  rw [Int.floor_eq_iff]
  set S : ℕ := ∑ i, a i
  have hS1 : 1 ≤ S := by
    rcases hpos with ⟨i, hi⟩
    exact hi.trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ i))
  have h1 : 2 * ((S - 1) / 2) ≤ S - 1 := Nat.mul_div_le (S - 1) 2
  have h2 : S - 1 < 2 * ((S - 1) / 2 + 1) := by omega
  have h3 : 2 * ((S - 1) / 2) + 1 ≤ S := by omega
  have h4 : S < 2 * ((S - 1) / 2 + 1) + 1 := by omega
  have hq1 : (2 : ℚ) * (((S - 1) / 2 : ℕ) : ℚ) + 1 ≤ (S : ℚ) := by exact_mod_cast h3
  have hq2 : (S : ℚ) < (2 : ℚ) * ((((S - 1) / 2 : ℕ) : ℚ) + 1) + 1 := by exact_mod_cast h4
  have hsum : ∑ i, (a i : ℚ) = (S : ℚ) := by simp [S]
  have hdiv : (2 : ℚ) * (((S : ℚ) - 1) / 2) = (S : ℚ) - 1 := by ring
  rw [hsum]
  simp only [Int.cast_natCast]
  constructor <;> linarith

/-! ### 2. Binary parity recurrence for Sylvester's denumerant -/

private lemma sigma_pair_heq {α β : Type*} {P : ℕ → Set α} {Q : ℕ → Set β}
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) {a₁ : P k₁} {b₁ : Q k₁} {a₂ : P k₂} {b₂ : Q k₂}
    (ha : (a₁ : α) = a₂) (hb : (b₁ : β) = b₂) :
    HEq (a₁, b₁) (a₂, b₂) := by
  subst hk
  exact heq_of_eq (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

private lemma denumerant_two_mul_add_eq_sum {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (b' r : ℕ) (hr : r ≤ 1) :
    denumerant a ((2 * b' + r : ℕ) : ℤ) =
      ∑ k ∈ Finset.Iic ((∑ i, a i - r) / 2),
        subsetDenumerant a ((2 * k + r : ℕ) : ℤ) * denumerant a ((b' : ℤ) - k) := by
  classical
  let s : ℕ := (∑ i, a i - r) / 2
  let e : ↑(solutionSet a ((2 * b' + r : ℕ) : ℤ)) ≃
      Σ k : ↑(Finset.Iic s),
        ↑(subsetSolutionSet a ((2 * k.1 + r : ℕ) : ℤ)) ×
          ↑(solutionSet a ((b' : ℤ) - k.1)) :=
    { toFun := fun ⟨x, hx⟩ ↦
        let y : Fin n → ℕ := fun i ↦ x i % 2
        let q : Fin n → ℕ := fun i ↦ x i / 2
        let d : ℕ := ∑ i, a i * y i
        let m : ℕ := ∑ i, a i * q i
        let k : ℕ := d / 2
        have hsum_nat : ∑ i, a i * x i = 2 * b' + r := by
          rw [mem_solutionSet_iff] at hx
          exact_mod_cast hx
        have hdecomp : 2 * m + d = 2 * b' + r := by
          rw [← hsum_nat, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hxi : 2 * (x i / 2) + x i % 2 = x i := by omega
          calc
            2 * (a i * q i) + a i * y i = a i * (2 * (x i / 2) + x i % 2) := by ring
            _ = a i * x i := by rw [hxi]
        have hd_mod : d % 2 = r := by
          have hmod := congrArg (· % 2) hdecomp
          have h1 : (2 * m + d) % 2 = d % 2 := by omega
          have h2 : (2 * b' + r) % 2 = r := by omega
          omega
        have hd_eq : d = 2 * k + r := by
          have hdiv := Nat.div_add_mod d 2
          omega
        have hy_le : ∀ i, y i ≤ 1 := fun i ↦ by dsimp only [y]; omega
        have hd_le : d ≤ ∑ i, a i := by
          calc
            d = ∑ i, a i * y i := rfl
            _ ≤ ∑ i, a i * 1 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hy_le i)
            _ = ∑ i, a i := by simp
        have hk_mem : k ∈ Finset.Iic s := by
          rw [Finset.mem_Iic]
          dsimp [s]
          omega
        have hy_mem : y ∈ subsetSolutionSet a ((2 * k + r : ℕ) : ℤ) := by
          rw [mem_subsetSolutionSet_iff]
          refine ⟨?_, hy_le⟩
          have hd_nat : ∑ i, a i * y i = 2 * k + r := hd_eq
          exact_mod_cast hd_nat
        have hq_mem : q ∈ solutionSet a ((b' : ℤ) - k) := by
          rw [mem_solutionSet_iff]
          have hm_nat : m + k = b' := by omega
          have hm_int : (m : ℤ) = (b' : ℤ) - (k : ℤ) := by omega
          simpa [m] using hm_int
        ⟨⟨k, hk_mem⟩, ⟨⟨y, hy_mem⟩, ⟨q, hq_mem⟩⟩⟩
      invFun := fun ⟨⟨k, _⟩, ⟨⟨y, hy⟩, ⟨q, hq⟩⟩⟩ ↦
        let x : Fin n → ℕ := fun i ↦ 2 * q i + y i
        have hx_mem : x ∈ solutionSet a ((2 * b' + r : ℕ) : ℤ) := by
          rw [mem_subsetSolutionSet_iff] at hy
          rw [mem_solutionSet_iff] at hq ⊢
          have hsplit : ∑ i, (a i : ℤ) * (x i : ℤ) =
              2 * (∑ i, (a i : ℤ) * (q i : ℤ)) + ∑ i, (a i : ℤ) * (y i : ℤ) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [x]
            push_cast
            ring
          rw [hsplit, hq, hy.1]
          push_cast
          ring
        ⟨x, hx_mem⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        apply Subtype.ext
        ext i
        dsimp
        omega
      right_inv := fun ⟨⟨k, hk⟩, ⟨⟨y, hy⟩, ⟨q, hq⟩⟩⟩ ↦ by
        rw [mem_subsetSolutionSet_iff] at hy
        have hy_le : ∀ i, y i ≤ 1 := hy.2
        have hy_mod : ∀ i, (2 * q i + y i) % 2 = y i := fun i ↦ by have := hy_le i; omega
        have hq_div : ∀ i, (2 * q i + y i) / 2 = q i := fun i ↦ by have := hy_le i; omega
        have hy_sum_nat : ∑ i, a i * y i = 2 * k + r := by exact_mod_cast hy.1
        have hk_eq : (∑ i, a i * ((2 * q i + y i) % 2)) / 2 = k := by
          have hrew : ∑ i, a i * ((2 * q i + y i) % 2) = ∑ i, a i * y i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hy_mod i]
          rw [hrew, hy_sum_nat]
          omega
        refine Sigma.ext (Subtype.ext hk_eq) ?_
        dsimp only
        refine sigma_pair_heq
          (P := fun k ↦ subsetSolutionSet a ((2 * k + r : ℕ) : ℤ))
          (Q := fun k ↦ solutionSet a ((b' : ℤ) - k)) hk_eq ?_ ?_
        · ext i
          exact hy_mod i
        · ext i
          exact hq_div i }
  have instS : Fintype ↑(solutionSet a ((2 * b' + r : ℕ) : ℤ)) := (finite_solutionSet ha).fintype
  have instSub (k : ℕ) : Fintype ↑(subsetSolutionSet a ((2 * k + r : ℕ) : ℤ)) :=
    (finite_subsetSolutionSet a _).fintype
  have instQ (k : ℕ) : Fintype ↑(solutionSet a ((b' : ℤ) - k)) := (finite_solutionSet ha).fintype
  rw [denumerant_def, Set.ncard_eq_toFinset_card _ (finite_solutionSet ha),
    Set.Finite.card_toFinset, Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_prod]
  have hsum_coe :
      (∑ x : ↑(Finset.Iic s),
        Fintype.card ↑(subsetSolutionSet a ((2 * x.1 + r : ℕ) : ℤ)) *
          Fintype.card ↑(solutionSet a ((b' : ℤ) - x.1))) =
      ∑ k ∈ Finset.Iic s,
        Fintype.card ↑(subsetSolutionSet a ((2 * k + r : ℕ) : ℤ)) *
          Fintype.card ↑(solutionSet a ((b' : ℤ) - k)) :=
    Finset.sum_coe_sort (Finset.Iic s) fun k ↦
      Fintype.card ↑(subsetSolutionSet a ((2 * k + r : ℕ) : ℤ)) *
        Fintype.card ↑(solutionSet a ((b' : ℤ) - k))
  rw [hsum_coe]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [subsetDenumerant_def, denumerant_def,
    Set.ncard_eq_toFinset_card _ (finite_subsetSolutionSet a _), Set.Finite.card_toFinset,
    Set.ncard_eq_toFinset_card _ (finite_solutionSet ha), Set.Finite.card_toFinset]

/-- Binary parity recurrence for Sylvester's denumerant when `b` is even. -/
theorem denumerant_even_eq_sum {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {b : ℕ} (hb : Even b) :
    denumerant a (b : ℤ) =
      ∑ k ∈ Finset.Iic (evenRecurrenceCutoff a),
        subsetDenumerant a (2 * k) * denumerant a ((b / 2 : ℤ) - k) := by
  rcases hb with ⟨b', rfl⟩
  have hb_eq : 2 * b' + 0 = b' + b' := by omega
  have hdiv : ((b' + b' : ℕ) / 2 : ℤ) = (b' : ℤ) := by
    have hnat : (b' + b' : ℤ) / 2 = (b' : ℤ) := by omega
    exact hnat
  have h := denumerant_two_mul_add_eq_sum ha b' 0 (by omega)
  rw [hb_eq] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ((2 * k + 0 : ℕ) : ℤ) = 2 * k := by push_cast; ring
  rw [h1, hdiv]

/-- Binary parity recurrence for Sylvester's denumerant when `b` is odd. -/
theorem denumerant_odd_eq_sum {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {b : ℕ} (hb : Odd b) :
    denumerant a (b : ℤ) =
      ∑ k ∈ Finset.Iic (oddRecurrenceCutoff a),
        subsetDenumerant a (2 * k + 1) * denumerant a ((b / 2 : ℤ) - k) := by
  rcases hb with ⟨b', rfl⟩
  have hdiv : ((2 * b' + 1 : ℕ) / 2 : ℤ) = (b' : ℤ) := by
    have hnat : (2 * b' + 1 : ℤ) / 2 = (b' : ℤ) := by omega
    exact hnat
  have h := denumerant_two_mul_add_eq_sum ha b' 1 (by omega)
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ((2 * k + 1 : ℕ) : ℤ) = 2 * k + 1 := by push_cast; ring
  rw [h1, hdiv]

/-! ### 3. Necessary and sufficient solvability conditions via $P^\ast$ -/

/-- Necessary and sufficient solvability condition for an even right-hand side `b : ℕ` in terms
of `subsetDenumerant` and `denumerant` at `(b / 2 : ℤ) - k`. -/
theorem isSolvable_even_iff_exists_subsetDenumerant {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {b : ℕ} (hb : Even b) :
    IsSolvable a (b : ℤ) ↔
      ∃ k ≤ evenRecurrenceCutoff a,
        subsetDenumerant a (2 * k) ≠ 0 ∧ denumerant a ((b / 2 : ℤ) - k) ≠ 0 := by
  rw [← denumerant_ne_zero_iff_isSolvable ha, denumerant_even_eq_sum ha hb, ne_eq,
    Finset.sum_eq_zero_iff]
  push Not
  simp only [Finset.mem_Iic, mul_ne_zero_iff]

/-- Necessary and sufficient solvability condition for an odd right-hand side `b : ℕ` in terms
of `subsetDenumerant` and `denumerant` at `(b / 2 : ℤ) - k`. -/
theorem isSolvable_odd_iff_exists_subsetDenumerant {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) {b : ℕ} (hb : Odd b) :
    IsSolvable a (b : ℤ) ↔
      ∃ k ≤ oddRecurrenceCutoff a,
        subsetDenumerant a (2 * k + 1) ≠ 0 ∧ denumerant a ((b / 2 : ℤ) - k) ≠ 0 := by
  rw [← denumerant_ne_zero_iff_isSolvable ha, denumerant_odd_eq_sum ha hb, ne_eq,
    Finset.sum_eq_zero_iff]
  push Not
  simp only [Finset.mem_Iic, mul_ne_zero_iff]

/-! ### 4. Subset sum sets $T, D, C, D', C'$, divisibility, and parity reduction -/

/-- The finite set $T$ of all subset sums `∑ i, a i * x i` with `x i ∈ {0, 1}`. -/
def subsetSumSet {n : ℕ} (a : Fin n → ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset ℕ)).image (fun x ↦ ∑ i, a i * x i)

/-- Definitional expansion of `subsetSumSet`. -/
theorem subsetSumSet_def {n : ℕ} (a : Fin n → ℕ) :
    subsetSumSet a =
      (Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset ℕ)).image (fun x ↦ ∑ i, a i * x i) :=
  rfl

/-- Membership characterization for `subsetSumSet`. -/
theorem mem_subsetSumSet_iff {n : ℕ} {a : Fin n → ℕ} {t : ℕ} :
    t ∈ subsetSumSet a ↔ ∃ x : Fin n → ℕ, (∀ i, x i ≤ 1) ∧ ∑ i, a i * x i = t := by
  rw [subsetSumSet_def, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Fintype.mem_piFinset] at hx
    refine ⟨x, fun i ↦ ?_, rfl⟩
    have hxi := hx i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
    omega
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hxi := hx i
    omega

/-- Non-vanishing of `subsetDenumerant a (t : ℤ)` is equivalent to `t ∈ subsetSumSet a`. -/
theorem subsetDenumerant_natCast_ne_zero_iff_mem_subsetSumSet {n : ℕ} {a : Fin n → ℕ} {t : ℕ} :
    subsetDenumerant a (t : ℤ) ≠ 0 ↔ t ∈ subsetSumSet a := by
  rw [subsetDenumerant_ne_zero_iff, mem_subsetSumSet_iff]
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_subsetSolutionSet_iff] at hx
    exact ⟨x, hx.2, by exact_mod_cast hx.1⟩
  · rintro ⟨x, hle, hsum⟩
    refine ⟨x, ?_⟩
    rw [mem_subsetSolutionSet_iff]
    exact ⟨by exact_mod_cast hsum, hle⟩

/-- Inductive base case for `subsetSumSet` on `Fin 0`. -/
theorem subsetSumSet_zero (a : Fin 0 → ℕ) : subsetSumSet a = {0} := by
  ext t
  rw [mem_subsetSumSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨x, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨0, fun i ↦ i.elim0, by simp⟩

/-- Inductive step for `subsetSumSet` on `Fin (n + 1)`. -/
theorem subsetSumSet_succ {n : ℕ} (a : Fin (n + 1) → ℕ) :
    subsetSumSet a =
      subsetSumSet (a ∘ Fin.succ) ∪ (subsetSumSet (a ∘ Fin.succ)).image (a 0 + ·) := by
  ext t
  simp only [Finset.mem_union, Finset.mem_image, mem_subsetSumSet_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Fin.sum_univ_succ]
    have hx0 := hx 0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx0 with h0 | h1
    · left
      refine ⟨x ∘ Fin.succ, fun i : Fin n ↦ hx i.succ, ?_⟩
      simp [h0]
    · right
      refine ⟨∑ i : Fin n, a i.succ * x i.succ, ⟨x ∘ Fin.succ, fun i : Fin n ↦ hx i.succ, rfl⟩,
        by simp [h1]⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨s, ⟨y, hy, rfl⟩, rfl⟩)
    · refine ⟨Fin.cons 0 y, Fin.forall_fin_succ.mpr ⟨by simp, hy⟩, ?_⟩
      rw [Fin.sum_univ_succ]
      simp [Function.comp_apply]
    · refine ⟨Fin.cons 1 y, Fin.forall_fin_succ.mpr ⟨by simp, hy⟩, ?_⟩
      rw [Fin.sum_univ_succ]
      simp [Function.comp_apply]

/-- The subset $D$ of even elements in `subsetSumSet a`. -/
noncomputable def evenSubsetSums {n : ℕ} (a : Fin n → ℕ) : Finset ℕ :=
  by classical exact (subsetSumSet a).filter Even

/-- Definitional expansion of `evenSubsetSums`. -/
theorem evenSubsetSums_def {n : ℕ} (a : Fin n → ℕ) :
    evenSubsetSums a = by classical exact (subsetSumSet a).filter Even :=
  rfl

/-- Membership characterization for `evenSubsetSums`. -/
@[simp]
theorem mem_evenSubsetSums_iff {n : ℕ} {a : Fin n → ℕ} {d : ℕ} :
    d ∈ evenSubsetSums a ↔ d ∈ subsetSumSet a ∧ Even d := by
  classical
  rw [evenSubsetSums_def, Finset.mem_filter]

/-- The subset $C$ of odd elements in `subsetSumSet a`. -/
noncomputable def oddSubsetSums {n : ℕ} (a : Fin n → ℕ) : Finset ℕ :=
  by classical exact (subsetSumSet a).filter Odd

/-- Definitional expansion of `oddSubsetSums`. -/
theorem oddSubsetSums_def {n : ℕ} (a : Fin n → ℕ) :
    oddSubsetSums a = by classical exact (subsetSumSet a).filter Odd :=
  rfl

/-- Membership characterization for `oddSubsetSums`. -/
@[simp]
theorem mem_oddSubsetSums_iff {n : ℕ} {a : Fin n → ℕ} {c : ℕ} :
    c ∈ oddSubsetSums a ↔ c ∈ subsetSumSet a ∧ Odd c := by
  classical
  rw [oddSubsetSums_def, Finset.mem_filter]

/-- The set $D'$ of halves `d / 2` of elements `d ∈ evenSubsetSums a`. -/
noncomputable def halfEvenSubsetSums {n : ℕ} (a : Fin n → ℕ) : Finset ℕ :=
  (evenSubsetSums a).image (· / 2)

/-- Definitional expansion of `halfEvenSubsetSums`. -/
theorem halfEvenSubsetSums_def {n : ℕ} (a : Fin n → ℕ) :
    halfEvenSubsetSums a = (evenSubsetSums a).image (· / 2) :=
  rfl

/-- Membership characterization for `halfEvenSubsetSums`. -/
@[simp]
theorem mem_halfEvenSubsetSums_iff {n : ℕ} {a : Fin n → ℕ} {d' : ℕ} :
    d' ∈ halfEvenSubsetSums a ↔ 2 * d' ∈ subsetSumSet a := by
  rw [halfEvenSubsetSums_def, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [mem_evenSubsetSums_iff] at hd
    rcases hd.2 with ⟨m, rfl⟩
    have hm : 2 * ((m + m) / 2) = m + m := by omega
    simpa [hm] using hd.1
  · intro hmem
    refine ⟨2 * d', ?_, by omega⟩
    rw [mem_evenSubsetSums_iff]
    exact ⟨hmem, ⟨d', by omega⟩⟩

/-- The set $C'$ of floored halves `c / 2` of elements `c ∈ oddSubsetSums a`. -/
noncomputable def halfOddSubsetSums {n : ℕ} (a : Fin n → ℕ) : Finset ℕ :=
  (oddSubsetSums a).image (· / 2)

/-- Definitional expansion of `halfOddSubsetSums`. -/
theorem halfOddSubsetSums_def {n : ℕ} (a : Fin n → ℕ) :
    halfOddSubsetSums a = (oddSubsetSums a).image (· / 2) :=
  rfl

/-- Membership characterization for `halfOddSubsetSums`. -/
@[simp]
theorem mem_halfOddSubsetSums_iff {n : ℕ} {a : Fin n → ℕ} {c' : ℕ} :
    c' ∈ halfOddSubsetSums a ↔ 2 * c' + 1 ∈ subsetSumSet a := by
  rw [halfOddSubsetSums_def, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_oddSubsetSums_iff] at hc
    rcases hc.2 with ⟨m, rfl⟩
    have hm : 2 * ((2 * m + 1) / 2) + 1 = 2 * m + 1 := by omega
    simpa [hm] using hc.1
  · intro hmem
    refine ⟨2 * c' + 1, ?_, by omega⟩
    rw [mem_oddSubsetSums_iff]
    exact ⟨hmem, ⟨c', rfl⟩⟩

/-- Every element of `subsetSumSet a` is solvable in `{0, 1}`-valued (hence non-negative)
variables. -/
theorem isSolvable_of_mem_subsetSumSet {n : ℕ} {a : Fin n → ℕ} {b : ℕ}
    (hb : b ∈ subsetSumSet a) :
    IsSolvable a (b : ℤ) := by
  rw [mem_subsetSumSet_iff] at hb
  rcases hb with ⟨x, -, hx⟩
  rw [isSolvable_natCast_iff_exists_nat]
  exact ⟨x, hx⟩

/-- If `b` is divisible by some element `t ∈ subsetSumSet a`, then `IsSolvable a (b : ℤ)`. -/
theorem isSolvable_of_dvd_of_mem_subsetSumSet {n : ℕ} {a : Fin n → ℕ} {t b : ℕ}
    (ht : t ∈ subsetSumSet a) (hdvd : t ∣ b) :
    IsSolvable a (b : ℤ) := by
  rcases hdvd with ⟨k, rfl⟩
  have hsolv := (isSolvable_of_mem_subsetSumSet ht).nsmul k
  have hcast : k • (t : ℤ) = ((t * k : ℕ) : ℤ) := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rwa [hcast] at hsolv

/-- Binary parity-reduction solvability criterion for even `b : ℕ`: `IsSolvable a (b : ℤ)` holds
if and only if `denumerant a ((b / 2 : ℤ) - d') ≠ 0` for some `d' ∈ halfEvenSubsetSums a`. -/
theorem isSolvable_even_iff_exists_halfEven {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {b : ℕ} (hb : Even b) :
    IsSolvable a (b : ℤ) ↔
      ∃ d' ∈ halfEvenSubsetSums a, denumerant a ((b / 2 : ℤ) - d') ≠ 0 := by
  rw [isSolvable_even_iff_exists_subsetDenumerant ha hb]
  constructor
  · rintro ⟨k, -, hsub, hden⟩
    have hcast : (2 * k : ℤ) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, subsetDenumerant_natCast_ne_zero_iff_mem_subsetSumSet] at hsub
    exact ⟨k, mem_halfEvenSubsetSums_iff.mpr hsub, hden⟩
  · rintro ⟨d', hd', hden⟩
    rw [mem_halfEvenSubsetSums_iff] at hd'
    have hd'_bound : d' ≤ evenRecurrenceCutoff a := by
      rw [mem_subsetSumSet_iff] at hd'
      rcases hd' with ⟨x, hx, hsum⟩
      have hle : 2 * d' ≤ ∑ i, a i := by
        calc
          2 * d' = ∑ i, a i * x i := hsum.symm
          _ ≤ ∑ i, a i * 1 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hx i)
          _ = ∑ i, a i := by simp
      rw [evenRecurrenceCutoff_def]
      omega
    have hcast : (2 * d' : ℤ) = ((2 * d' : ℕ) : ℤ) := by push_cast; ring
    refine ⟨d', hd'_bound, ?_, hden⟩
    rw [hcast, subsetDenumerant_natCast_ne_zero_iff_mem_subsetSumSet]
    exact hd'

/-- Binary parity-reduction solvability criterion for odd `b : ℕ`: `IsSolvable a (b : ℤ)` holds
if and only if `denumerant a ((b / 2 : ℤ) - c') ≠ 0` for some `c' ∈ halfOddSubsetSums a`. -/
theorem isSolvable_odd_iff_exists_halfOdd {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {b : ℕ} (hb : Odd b) :
    IsSolvable a (b : ℤ) ↔
      ∃ c' ∈ halfOddSubsetSums a, denumerant a ((b / 2 : ℤ) - c') ≠ 0 := by
  rw [isSolvable_odd_iff_exists_subsetDenumerant ha hb]
  constructor
  · rintro ⟨k, -, hsub, hden⟩
    have hcast : (2 * k + 1 : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, subsetDenumerant_natCast_ne_zero_iff_mem_subsetSumSet] at hsub
    exact ⟨k, mem_halfOddSubsetSums_iff.mpr hsub, hden⟩
  · rintro ⟨c', hc', hden⟩
    rw [mem_halfOddSubsetSums_iff] at hc'
    have hc'_bound : c' ≤ oddRecurrenceCutoff a := by
      rw [mem_subsetSumSet_iff] at hc'
      rcases hc' with ⟨x, hx, hsum⟩
      have hle : 2 * c' + 1 ≤ ∑ i, a i := by
        calc
          2 * c' + 1 = ∑ i, a i * x i := hsum.symm
          _ ≤ ∑ i, a i * 1 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hx i)
          _ = ∑ i, a i := by simp
      rw [oddRecurrenceCutoff_def]
      omega
    have hcast : (2 * c' + 1 : ℤ) = ((2 * c' + 1 : ℕ) : ℤ) := by push_cast; ring
    refine ⟨c', hc'_bound, ?_, hden⟩
    rw [hcast, subsetDenumerant_natCast_ne_zero_iff_mem_subsetSumSet]
    exact hc'

/-! ### 5. Unsolvability below `2 * a_min` -/

/-- If `∀ i, a_min ≤ a i`, `b < 2 * a_min`, and `b ∉ subsetSumSet a`, then `b` has no
non-negative integer solution. -/
theorem not_isSolvable_of_lt_two_mul_min_of_notMem {n : ℕ} {a : Fin n → ℕ} {a_min b : ℕ}
    (ha_min : ∀ i, a_min ≤ a i) (hb : b < 2 * a_min) (hnot : b ∉ subsetSumSet a) :
    ¬ IsSolvable a (b : ℤ) := by
  rw [isSolvable_natCast_iff_exists_nat]
  rintro ⟨x, hx⟩
  apply hnot
  rw [mem_subsetSumSet_iff]
  refine ⟨x, fun i ↦ ?_, hx⟩
  by_contra hgt
  have hge2 : 2 ≤ x i := by omega
  have hle_term : 2 * a_min ≤ a i * x i := by
    calc
      2 * a_min ≤ 2 * a i := Nat.mul_le_mul_left 2 (ha_min i)
      _ ≤ x i * a i := Nat.mul_le_mul_right (a i) hge2
      _ = a i * x i := Nat.mul_comm _ _
  have hle_sum : a i * x i ≤ ∑ j, a j * x j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j * x j)) (Finset.mem_univ i)
  omega

/-! ### 6. Five-variable example `g(6, 8, 11, 13, 15) = 10` -/

/-- The `{0, 1}`-subset sum set `T` for `![6, 8, 11, 13, 15]`. -/
theorem subsetSumSet_six_eight_11_13_15 :
    subsetSumSet ![6, 8, 11, 13, 15] =
      {0, 6, 8, 11, 13, 14, 15, 17, 19, 21, 23, 24, 25, 26, 27, 28,
       29, 30, 32, 34, 36, 38, 39, 40, 42, 45, 47, 53} := by
  have s0 : subsetSumSet (![] : Fin 0 → ℕ) = {0} := subsetSumSet_zero _
  have s1 : subsetSumSet ![15] = {0, 15} := by
    rw [subsetSumSet_succ,
      show (![15] ∘ Fin.succ : Fin 0 → ℕ) = ![] from by ext i; exact i.elim0, s0]
    decide
  have s2 : subsetSumSet ![13, 15] = {0, 13, 15, 28} := by
    rw [subsetSumSet_succ,
      show (![13, 15] ∘ Fin.succ : Fin 1 → ℕ) = ![15] from by ext i; fin_cases i; rfl, s1]
    decide
  have s3 : subsetSumSet ![11, 13, 15] = {0, 11, 13, 15, 24, 26, 28, 39} := by
    rw [subsetSumSet_succ,
      show (![11, 13, 15] ∘ Fin.succ : Fin 2 → ℕ) = ![13, 15] from by
        ext i; fin_cases i <;> rfl, s2]
    decide
  have s4 : subsetSumSet ![8, 11, 13, 15] =
      {0, 8, 11, 13, 15, 19, 21, 23, 24, 26, 28, 32, 34, 36, 39, 47} := by
    rw [subsetSumSet_succ,
      show (![8, 11, 13, 15] ∘ Fin.succ : Fin 3 → ℕ) = ![11, 13, 15] from by
        ext i; fin_cases i <;> rfl, s3]
    decide
  rw [subsetSumSet_succ,
    show (![6, 8, 11, 13, 15] ∘ Fin.succ : Fin 4 → ℕ) = ![8, 11, 13, 15] from by
      ext i; fin_cases i <;> rfl, s4]
  decide

/-- The halved even subset sum set `D'` for `![6, 8, 11, 13, 15]`. -/
theorem halfEvenSubsetSums_six_eight_11_13_15 :
    halfEvenSubsetSums ![6, 8, 11, 13, 15] =
      {0, 3, 4, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21} := by
  ext d'
  rw [mem_halfEvenSubsetSums_iff, subsetSumSet_six_eight_11_13_15]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The halved odd subset sum set `C'` for `![6, 8, 11, 13, 15]`. -/
theorem halfOddSubsetSums_six_eight_11_13_15 :
    halfOddSubsetSums ![6, 8, 11, 13, 15] =
      {5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 22, 23, 26} := by
  ext c'
  rw [mem_halfOddSubsetSums_iff, subsetSumSet_six_eight_11_13_15]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Small unsolvable values below `12` for `![6, 8, 11, 13, 15]`. -/
theorem not_isSolvable_small_six_eight_11_13_15 {b : ℕ}
    (hb : b ∈ ({1, 2, 3, 4, 5, 7, 9, 10} : Finset ℕ)) :
    ¬ IsSolvable ![6, 8, 11, 13, 15] (b : ℤ) := by
  have ha_min : ∀ i : Fin 5, 6 ≤ (![6, 8, 11, 13, 15] : Fin 5 → ℕ) i := by
    intro i; fin_cases i <;> decide
  have hb_lt : b < 2 * 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb; omega
  have hb_not : b ∉ subsetSumSet ![6, 8, 11, 13, 15] := by
    rw [subsetSumSet_six_eight_11_13_15]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢; omega
  exact not_isSolvable_of_lt_two_mul_min_of_notMem ha_min hb_lt hb_not

private lemma isSolvable_six_eight_11_13_15_odd_step {b c' : ℕ}
    (ha : ∀ i : Fin 5, 0 < (![6, 8, 11, 13, 15] : Fin 5 → ℕ) i)
    (hb : Odd b) (hc' : c' ∈ halfOddSubsetSums ![6, 8, 11, 13, 15])
    (hdiff : b / 2 - c' ∈ subsetSumSet ![6, 8, 11, 13, 15])
    (hle : c' ≤ b / 2) :
    IsSolvable ![6, 8, 11, 13, 15] (b : ℤ) := by
  rw [isSolvable_odd_iff_exists_halfOdd ha hb]
  refine ⟨c', hc', ?_⟩
  have hcast : ((b / 2 : ℤ) - c') = ((b / 2 - c' : ℕ) : ℤ) := by omega
  rw [hcast, denumerant_ne_zero_iff_isSolvable ha]
  exact isSolvable_of_mem_subsetSumSet hdiff

/-- Evaluation of the five-variable Frobenius number `frobeniusNumber ![6, 8, 11, 13, 15] = 10`. -/
theorem frobeniusNumber_six_eight_11_13_15 :
    frobeniusNumber ![6, 8, 11, 13, 15] = 10 := by
  let a : Fin 5 → ℕ := ![6, 8, 11, 13, 15]
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> decide
  have hcop6_11 : Nat.Coprime (a 0) (a 2) := by decide
  have hgcd : tupleGcd a = 1 := by
    apply Nat.dvd_one.mp
    rw [← hcop6_11.gcd_eq_one]
    exact Nat.dvd_gcd (tupleGcd_dvd a 0) (tupleGcd_dvd a 2)
  rw [frobeniusNumber_eq_iff hgcd]
  refine ⟨not_isSolvable_small_six_eight_11_13_15 (b := 10) (by decide), ?_⟩
  intro b hb
  have hb_nonneg : 0 ≤ b := by omega
  lift b to ℕ using hb_nonneg
  have hb_ge : 11 ≤ b := by exact_mod_cast hb
  by_cases hgt49 : 49 < b
  · refine isSolvable_of_exists_coprime_pair ha hcop6_11 ?_
    change ((6 : ℤ) * 11 - (6 + 11)) < (b : ℤ); omega
  · rcases Nat.even_or_odd b with heven | hodd
    · have heven_int : Even (b : ℤ) := by rcases heven with ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
      refine isSolvable_of_gcd_pair_eq_two_even (n := 5) (by decide) ha (by decide) heven_int ?_
      change 2 * (((6 / 2 : ℕ) : ℤ) * (8 / 2 : ℕ) - ((6 / 2 : ℕ) + (8 / 2 : ℕ))) < (b : ℤ); omega
    · have hle49 : b ≤ 49 := Nat.le_of_not_lt hgt49
      have hc' : ∀ c' ∈ ({5, 6, 8, 9} : Finset ℕ), c' ∈ halfOddSubsetSums a := by
        rw [halfOddSubsetSums_six_eight_11_13_15]; decide
      have hodd_cases :
          b ∈ ({11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 39, 45, 47} : Finset ℕ) ∨
          b = 31 ∨ b = 33 ∨ b = 35 ∨ b = 37 ∨ b = 41 ∨ b = 43 ∨ b = 49 := by
        rcases hodd with ⟨m, rfl⟩; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      rcases hodd_cases with hT | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine isSolvable_of_mem_subsetSumSet ?_
        rw [subsetSumSet_six_eight_11_13_15]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT ⊢; omega
      · refine isSolvable_six_eight_11_13_15_odd_step ha hodd (hc' 9 (by decide)) ?_ (by decide)
        rw [subsetSumSet_six_eight_11_13_15]; decide
      · refine isSolvable_six_eight_11_13_15_odd_step ha hodd (hc' 5 (by decide)) ?_ (by decide)
        rw [subsetSumSet_six_eight_11_13_15]; decide
      · refine isSolvable_six_eight_11_13_15_odd_step ha hodd (hc' 9 (by decide)) ?_ (by decide)
        rw [subsetSumSet_six_eight_11_13_15]; decide
      · refine isSolvable_six_eight_11_13_15_odd_step ha hodd (hc' 5 (by decide)) ?_ (by decide)
        rw [subsetSumSet_six_eight_11_13_15]; decide
      · refine isSolvable_six_eight_11_13_15_odd_step ha hodd (hc' 6 (by decide)) ?_ (by decide)
        rw [subsetSumSet_six_eight_11_13_15]; decide
      · refine isSolvable_six_eight_11_13_15_odd_step ha hodd (hc' 8 (by decide)) ?_ (by decide)
        rw [subsetSumSet_six_eight_11_13_15]; decide
      · refine isSolvable_six_eight_11_13_15_odd_step ha hodd (hc' 5 (by decide)) ?_ (by decide)
        rw [subsetSumSet_six_eight_11_13_15]; decide

end Papers.arxiv_2408_17266
