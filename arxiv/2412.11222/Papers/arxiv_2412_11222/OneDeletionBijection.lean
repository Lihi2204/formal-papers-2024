module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AJ Bu, Doron Zeilberger, "A Short Proof
   that the number of $(a,b)$-parking functions of length n $a(a+bn)^{n-1}$", arXiv:2412.11222,
   https://arxiv.org/abs/2412.11222. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.UParking
public import PaperLib.Combinatorics.ParkingFunction.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# The $1$-Deletion Bijection and Recurrence for $(a, b)$-Parking Functions (`arxiv-2412.11222`)

This module formalizes the combinatorial setup and the $1$-deletion / shift bijection from
AJ Bu and Doron Zeilberger, *A Short Proof that the number of $(a,b)$-parking functions of
length $n$ is $a(a+bn)^{n-1}$* (`arXiv:2412.11222`, lines 47–65).

Building directly on `Combinatorics.IsUParkingFunction`, `Combinatorics.uParkingFunctions`,
`Combinatorics.parkingFunctions`, and `Combinatorics.uParkingStaircaseEquiv`, we define
$(a, b)$-parking functions via the arithmetic-progression threshold `u i = a + i * b`, establish
their prefix-count characterization, specialize to classical `(1, 1)`-parking functions, exhibit
concrete intended-domain witnesses, construct the explicit $1$-deletion bijection
`oneDeletionEquiv`, and deduce the recurrence relation, boundary conditions, and uniqueness.

## Main declarations

* `Papers.arxiv_2412_11222.abThreshold`, `Papers.arxiv_2412_11222.abThreshold_def`,
  `Papers.arxiv_2412_11222.abThreshold_apply`,
  `Papers.arxiv_2412_11222.monotone_abThreshold`:
  the arithmetic-progression threshold `i ↦ a + i.1 * b` and its monotonicity.
* `Papers.arxiv_2412_11222.IsABParkingFunction`,
  `Papers.arxiv_2412_11222.isABParkingFunction_def`,
  `Papers.arxiv_2412_11222.isABParkingFunction_iff`,
  `Papers.arxiv_2412_11222.instDecidableIsABParkingFunction`,
  `Papers.arxiv_2412_11222.isABParkingFunction_comp_equiv`,
  `Papers.arxiv_2412_11222.isABParkingFunction_of_monotone_iff`,
  `Papers.arxiv_2412_11222.isABParkingFunction_iff_card_filter_le`:
  the $(a, b)$-parking function predicate, permutation invariance, monotone characterization, and
  prefix-count characterization.
* `Papers.arxiv_2412_11222.abParkingFunctions`,
  `Papers.arxiv_2412_11222.abParkingFunctions_def`,
  `Papers.arxiv_2412_11222.mem_abParkingFunctions`,
  `Papers.arxiv_2412_11222.abParkingCount`, `Papers.arxiv_2412_11222.abParkingCount_def`:
  the finset and cardinality of $(a, b)$-parking functions of length `n`.
* `Papers.arxiv_2412_11222.abParkingOneOneEquiv`,
  `Papers.arxiv_2412_11222.abParkingOneOneEquiv_apply`,
  `Papers.arxiv_2412_11222.abParkingOneOneEquiv_symm_apply`,
  `Papers.arxiv_2412_11222.abParkingCount_one_one`:
  specialization at `(a, b) = (1, 1)` to classical parking functions and `(n + 1) ^ (n - 1)`.
* `Papers.arxiv_2412_11222.isABParkingFunction_witness_fin2`,
  `Papers.arxiv_2412_11222.not_isABParkingFunction_witness_fin2`,
  `Papers.arxiv_2412_11222.isABParkingFunction_witness_fin3`:
  concrete positive and negative witnesses on `Fin 2` and `Fin 3`.
* `Papers.arxiv_2412_11222.abParkingWithOnes`,
  `Papers.arxiv_2412_11222.abParkingWithOnes_def`,
  `Papers.arxiv_2412_11222.mem_abParkingWithOnes`,
  `Papers.arxiv_2412_11222.sum_card_abParkingWithOnes`:
  partition of $(a, b)$-parking functions by their number `r` of entries equal to `1`.
* `Papers.arxiv_2412_11222.oneDeletionEquiv`,
  `Papers.arxiv_2412_11222.oneDeletionEquiv_apply_fst`,
  `Papers.arxiv_2412_11222.oneDeletionEquiv_apply_snd`,
  `Papers.arxiv_2412_11222.oneDeletionEquiv_symm_apply_of_mem`,
  `Papers.arxiv_2412_11222.oneDeletionEquiv_symm_apply_of_notMem`,
  `Papers.arxiv_2412_11222.card_abParkingWithOnes`:
  explicit $1$-deletion and shift bijection for `1 ≤ a` and `r ≤ n` and the resulting
  binomial product cardinality formula.
* `Papers.arxiv_2412_11222.abParkingCount_recurrence`,
  `Papers.arxiv_2412_11222.abParkingCount_zero_left`,
  `Papers.arxiv_2412_11222.abParkingCount_zero_mid`,
  `Papers.arxiv_2412_11222.abParkingCount_unique`:
  the combinatorial recurrence, boundary values at `n = 0` and `a = 0`, and unique determination.

## Source correspondence

* `main.tex` (lines 47–65):
  definition of $(a, b)$-parking functions, specialization to $(1, 1)$-parking functions,
  $1$-deletion and shift bijection, recurrence relation, boundary conditions, and uniqueness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_11222

/-! ### Threshold and $(a, b)$-parking functions -/

/-- The arithmetic-progression threshold tuple `i ↦ a + i * b` on `Fin n` defining
$(a, b)$-parking functions. -/
def abThreshold (n a b : ℕ) : Fin n → ℕ :=
  fun i ↦ a + i.1 * b

/-- Definitional unfolding of `Papers.arxiv_2412_11222.abThreshold`. -/
theorem abThreshold_def (n a b : ℕ) :
    abThreshold n a b = fun i ↦ a + i.1 * b := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2412_11222.abThreshold`. -/
@[simp, grind =]
theorem abThreshold_apply (n a b : ℕ) (i : Fin n) :
    abThreshold n a b i = a + i.1 * b := by
  rfl

/-- The threshold `Papers.arxiv_2412_11222.abThreshold n a b` is monotone in the index. -/
theorem monotone_abThreshold (n a b : ℕ) :
    Monotone (abThreshold n a b) := by
  intro i j hij
  simp only [abThreshold_apply]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right b (Fin.le_def.mp hij)) a

/-- A tuple `x : Fin n → ℕ` is an *$(a, b)$-parking function* if `1 ≤ x i` for all `i : Fin n`
and its nondecreasing rearrangement `x ∘ Tuple.sort x` satisfies
`(x ∘ Tuple.sort x) i ≤ a + i.1 * b` for all `i : Fin n`. -/
def IsABParkingFunction {n : ℕ} (a b : ℕ) (x : Fin n → ℕ) : Prop :=
  Combinatorics.IsUParkingFunction (abThreshold n a b) x

/-- Definitional unfolding of `Papers.arxiv_2412_11222.IsABParkingFunction`. -/
theorem isABParkingFunction_def {n : ℕ} (a b : ℕ) (x : Fin n → ℕ) :
    IsABParkingFunction a b x = Combinatorics.IsUParkingFunction (abThreshold n a b) x := by
  rfl

/-- Order-statistic characterization of `Papers.arxiv_2412_11222.IsABParkingFunction`. -/
@[simp, grind =]
theorem isABParkingFunction_iff {n : ℕ} {a b : ℕ} {x : Fin n → ℕ} :
    IsABParkingFunction a b x ↔
      (∀ i : Fin n, 1 ≤ x i) ∧ ∀ i : Fin n, (x ∘ Tuple.sort x) i ≤ a + i.1 * b := by
  rw [isABParkingFunction_def, Combinatorics.isUParkingFunction_iff]
  simp only [abThreshold_apply]

/-- Decidability instance for `Papers.arxiv_2412_11222.IsABParkingFunction`. -/
instance instDecidableIsABParkingFunction {n : ℕ} (a b : ℕ) (x : Fin n → ℕ) :
    Decidable (IsABParkingFunction a b x) :=
  decidable_of_iff _ isABParkingFunction_iff.symm

/-- $(a, b)$-parking functions are invariant under permuting the coordinates of `x`. -/
@[simp 1100, grind =]
theorem isABParkingFunction_comp_equiv {n : ℕ} (a b : ℕ) (x : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    IsABParkingFunction a b (x ∘ σ) ↔ IsABParkingFunction a b x := by
  rw [isABParkingFunction_def, isABParkingFunction_def,
    Combinatorics.isUParkingFunction_comp_equiv]

/-- A nondecreasing tuple `x : Fin n → ℕ` is an $(a, b)$-parking function if and only if
`1 ≤ x i ≤ a + i.1 * b` for every `i : Fin n`. -/
theorem isABParkingFunction_of_monotone_iff {n : ℕ} {a b : ℕ} {x : Fin n → ℕ}
    (hx : Monotone x) :
    IsABParkingFunction a b x ↔
      (∀ i : Fin n, 1 ≤ x i) ∧ ∀ i : Fin n, x i ≤ a + i.1 * b := by
  rw [isABParkingFunction_def, Combinatorics.isUParkingFunction_of_monotone_iff hx]
  simp only [abThreshold_apply]

private lemma card_filter_comp_perm_le {n : ℕ} (z : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (c : ℕ) :
    (Finset.univ.filter fun k : Fin n ↦ (z ∘ σ) k ≤ c).card =
      (Finset.univ.filter fun k : Fin n ↦ z k ≤ c).card :=
  Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ by simpa using hk)
    (fun _ _ _ _ h ↦ σ.injective h) (fun k hk ↦ ⟨σ.symm k, by simpa using hk, by simp⟩)

/-- Prefix-count characterization of `Papers.arxiv_2412_11222.IsABParkingFunction`: `x` is an
$(a, b)$-parking function if and only if `1 ≤ x i` for all `i` and at least `j + 1` entries of `x`
are at most `a + j * b` for every `j : Fin n`. -/
theorem isABParkingFunction_iff_card_filter_le {n : ℕ} {a b : ℕ} {x : Fin n → ℕ} :
    IsABParkingFunction a b x ↔
      (∀ i : Fin n, 1 ≤ x i) ∧
        ∀ j : Fin n, j.1 + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≤ a + j.1 * b).card := by
  rw [isABParkingFunction_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [← card_filter_comp_perm_le x (Tuple.sort x) (a + j.1 * b),
    ← Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x), Nat.succ_le_iff]

/-- The finset of all $(a, b)$-parking functions of length `n`. -/
def abParkingFunctions (n a b : ℕ) : Finset (Fin n → ℕ) :=
  Combinatorics.uParkingFunctions (abThreshold n a b)

/-- Definitional unfolding of `Papers.arxiv_2412_11222.abParkingFunctions`. -/
theorem abParkingFunctions_def (n a b : ℕ) :
    abParkingFunctions n a b = Combinatorics.uParkingFunctions (abThreshold n a b) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2412_11222.abParkingFunctions`. -/
@[simp, grind =]
theorem mem_abParkingFunctions {n a b : ℕ} {x : Fin n → ℕ} :
    x ∈ abParkingFunctions n a b ↔ IsABParkingFunction a b x := by
  rw [abParkingFunctions_def, Combinatorics.mem_uParkingFunctions, isABParkingFunction_def]

/-- The number of $(a, b)$-parking functions of length `n`. -/
def abParkingCount (n a b : ℕ) : ℕ :=
  (abParkingFunctions n a b).card

/-- Definitional unfolding of `Papers.arxiv_2412_11222.abParkingCount`. -/
theorem abParkingCount_def (n a b : ℕ) :
    abParkingCount n a b = (abParkingFunctions n a b).card := by
  rfl

/-! ### Classical `(1, 1)` specialization and non-vacuity witnesses -/

private lemma abThreshold_one_one (n : ℕ) :
    abThreshold n 1 1 = fun i : Fin n ↦ i.1 + 1 := by
  funext i
  simp only [abThreshold_apply]
  omega

private lemma abParkingFunctions_one_one_eq (n : ℕ) :
    abParkingFunctions n 1 1 = Combinatorics.uParkingFunctions (fun i : Fin n ↦ i.1 + 1) := by
  rw [abParkingFunctions_def, abThreshold_one_one]

/-- Canonical equivalence between `(1, 1)`-parking functions of length `n` and classical
zero-indexed parking functions `Combinatorics.parkingFunctions n`. -/
def abParkingOneOneEquiv (n : ℕ) :
    abParkingFunctions n 1 1 ≃ Combinatorics.parkingFunctions n :=
  (Equiv.subtypeEquivRight fun x ↦ by rw [abParkingFunctions_one_one_eq]).trans
    (Combinatorics.uParkingStaircaseEquiv n)

/-- Forward coordinate evaluation of `Papers.arxiv_2412_11222.abParkingOneOneEquiv`. -/
@[simp, grind =]
theorem abParkingOneOneEquiv_apply {n : ℕ}
    (x : abParkingFunctions n 1 1) (i : Fin n) :
    ((abParkingOneOneEquiv n x : Fin n → Fin n) i : ℕ) = (x : Fin n → ℕ) i - 1 := by
  change ((Combinatorics.uParkingStaircaseEquiv n
    ⟨x.1, (abParkingFunctions_one_one_eq n).subset x.2⟩ : Fin n → Fin n) i : ℕ) =
    (x : Fin n → ℕ) i - 1
  exact Combinatorics.uParkingStaircaseEquiv_apply _ i

/-- Inverse coordinate evaluation of `Papers.arxiv_2412_11222.abParkingOneOneEquiv`. -/
@[simp, grind =]
theorem abParkingOneOneEquiv_symm_apply {n : ℕ}
    (y : Combinatorics.parkingFunctions n) (i : Fin n) :
    ((abParkingOneOneEquiv n).symm y : Fin n → ℕ) i = ((y : Fin n → Fin n) i : ℕ) + 1 := by
  change ((Combinatorics.uParkingStaircaseEquiv n).symm y : Fin n → ℕ) i =
    ((y : Fin n → Fin n) i : ℕ) + 1
  exact Combinatorics.uParkingStaircaseEquiv_symm_apply y i

/-- The number of `(1, 1)`-parking functions of length `n` equals `(n + 1) ^ (n - 1)`. -/
theorem abParkingCount_one_one (n : ℕ) :
    abParkingCount n 1 1 = (n + 1) ^ (n - 1) := by
  rw [abParkingCount_def]
  have hcard := Fintype.card_congr (abParkingOneOneEquiv n)
  simp only [Fintype.card_coe] at hcard
  rw [hcard, Combinatorics.card_parkingFunctions]

/-- Positive witness on `Fin 2`: `![2, 5]` is a `(2, 3)`-parking function. -/
theorem isABParkingFunction_witness_fin2 :
    IsABParkingFunction 2 3 ![2, 5] := by
  rw [isABParkingFunction_of_monotone_iff (by decide)]
  decide

/-- Negative witness on `Fin 2`: `![3, 4]` is not a `(2, 3)`-parking function. -/
theorem not_isABParkingFunction_witness_fin2 :
    ¬ IsABParkingFunction 2 3 ![3, 4] := by
  rw [isABParkingFunction_of_monotone_iff (by decide)]
  decide

/-- Positive unsorted witness on `Fin 3`: `![5, 1, 8]` is a `(2, 3)`-parking function. -/
theorem isABParkingFunction_witness_fin3 :
    IsABParkingFunction 2 3 ![5, 1, 8] := by
  rw [← isABParkingFunction_comp_equiv 2 3 ![5, 1, 8] (Equiv.swap 0 1),
    isABParkingFunction_of_monotone_iff (by decide)]
  decide

/-! ### Subset with `r` ones and $1$-deletion / shift bijection -/

/-- The finset of $(a, b)$-parking functions of length `n` having exactly `r` coordinates equal
to `1`. -/
def abParkingWithOnes (n a b r : ℕ) : Finset (Fin n → ℕ) :=
  (abParkingFunctions n a b).filter fun x ↦
    (Finset.univ.filter fun i : Fin n ↦ x i = 1).card = r

/-- Definitional unfolding of `Papers.arxiv_2412_11222.abParkingWithOnes`. -/
theorem abParkingWithOnes_def (n a b r : ℕ) :
    abParkingWithOnes n a b r =
      (abParkingFunctions n a b).filter fun x ↦
        (Finset.univ.filter fun i : Fin n ↦ x i = 1).card = r := by
  rfl

/-- Membership characterization for `Papers.arxiv_2412_11222.abParkingWithOnes`. -/
@[simp, grind =]
theorem mem_abParkingWithOnes {n a b r : ℕ} {x : Fin n → ℕ} :
    x ∈ abParkingWithOnes n a b r ↔
      IsABParkingFunction a b x ∧
        (Finset.univ.filter fun i : Fin n ↦ x i = 1).card = r := by
  rw [abParkingWithOnes_def, Finset.mem_filter, mem_abParkingFunctions]

/-- Summing the cardinalities of `Papers.arxiv_2412_11222.abParkingWithOnes n a b r` over
`0 ≤ r ≤ n` recovers `Papers.arxiv_2412_11222.abParkingCount n a b`. -/
theorem sum_card_abParkingWithOnes (n a b : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (abParkingWithOnes n a b r).card = abParkingCount n a b := by
  rw [abParkingCount_def]
  symm
  refine Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin n → ℕ ↦ (Finset.univ.filter fun i : Fin n ↦ x i = 1).card)
    (s := abParkingFunctions n a b) (t := Finset.range (n + 1)) fun x _ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i = 1)

private lemma card_filter_le_succ_eq_add {n r : ℕ} {x : Fin n → ℕ}
    (hS : (Finset.univ.filter fun i : Fin n ↦ x i = 1).card = r)
    (hT : (Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ x i = 1)).card = n - r)
    (M : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ x i ≤ M + 1).card =
      r + (Finset.univ.filter fun k : Fin (n - r) ↦
        x (((Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ x i = 1)).orderIsoOfFin
          hT k).1) - 1 ≤ M).card := by
  let S := Finset.univ.filter fun i : Fin n ↦ x i = 1
  let T := Finset.univ \ S
  let e := T.orderIsoOfFin hT
  let F := Finset.univ.filter fun i : Fin n ↦ x i ≤ M + 1
  have hSF : S ⊆ F := fun i hi ↦ by
    have hxi : x i = 1 := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
  have hsplit : F.card = S.card + (F \ S).card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hSF]
  have hrest : (F \ S).card =
      (Finset.univ.filter fun k : Fin (n - r) ↦ x (e k).1 - 1 ≤ M).card := by
    symm
    refine Finset.card_bij (fun k _ ↦ (e k).1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_)
      (fun i hi ↦ ?_)
    · have hk' : x (e k).1 - 1 ≤ M := (Finset.mem_filter.mp hk).2
      have heT : (e k).1 ∈ T := (e k).2
      rw [Finset.mem_sdiff] at heT ⊢
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, heT.2⟩
    · exact e.injective (Subtype.ext heq)
    · rw [Finset.mem_sdiff] at hi
      have hiF : x i ≤ M + 1 := (Finset.mem_filter.mp hi.1).2
      have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi.2⟩
      refine ⟨e.symm ⟨i, hiT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hval : (e (e.symm ⟨i, hiT⟩)).1 = i := by simp
        rw [hval]; omega
      · simp
  rw [hsplit, hS, hrest]

private lemma orderIsoOfFin_congr_apply {α : Type*} [LinearOrder α]
    {s t : Finset α} (hst : s = t) {m : ℕ} (hs : s.card = m) (ht : t.card = m)
    (k : Fin m) :
    ((s.orderIsoOfFin hs k : α)) = ((t.orderIsoOfFin ht k : α)) := by
  subst hst
  rfl

private lemma oneDeletionEquiv_toFun_mem {n a b r : ℕ} (ha : 1 ≤ a) (hr : r ≤ n)
    (x : abParkingWithOnes n a b r)
    (hT : (Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ (x : Fin n → ℕ) i = 1)).card =
      n - r) :
    (fun k : Fin (n - r) ↦
      (x : Fin n → ℕ) (((Finset.univ \
        (Finset.univ.filter fun i : Fin n ↦ (x : Fin n → ℕ) i = 1)).orderIsoOfFin
          hT k).1) - 1) ∈
      abParkingFunctions (n - r) (a + b * r - 1) b := by
  obtain ⟨hx_ab, hx_card⟩ := mem_abParkingWithOnes.mp x.2
  obtain ⟨hx_pos, hx_pref⟩ := isABParkingFunction_iff_card_filter_le.mp hx_ab
  let S := Finset.univ.filter fun i : Fin n ↦ (x : Fin n → ℕ) i = 1
  let T := Finset.univ \ S
  let e := T.orderIsoOfFin hT
  rw [mem_abParkingFunctions, isABParkingFunction_iff_card_filter_le]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have heT : (e k).1 ∉ S := (Finset.mem_sdiff.mp (e k).2).2
    have hne : (x : Fin n → ℕ) (e k).1 ≠ 1 := fun h1 ↦
      heT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    exact Nat.sub_pos_of_lt (lt_of_le_of_ne (hx_pos (e k).1) (Ne.symm hne))
  · have hk_lt : k.1 < n - r := k.isLt
    have hrn : r + k.1 < n := by
      have hnr : n - r + r = n := Nat.sub_add_cancel hr
      omega
    let j : Fin n := ⟨r + k.1, hrn⟩
    have hj := hx_pref j
    have hmul : (r + k.1) * b = b * r + k.1 * b := by ring
    have hthresh : a + j.1 * b = ((a + b * r - 1) + k.1 * b) + 1 := by
      change a + (r + k.1) * b = ((a + b * r - 1) + k.1 * b) + 1
      rw [hmul]
      omega
    rw [hthresh, card_filter_le_succ_eq_add hx_card hT ((a + b * r - 1) + k.1 * b)] at hj
    change r + (k.1 + 1) ≤ r + _ at hj
    exact Nat.le_of_add_le_add_left hj

private lemma oneDeletionEquiv_invFun_mem {n a b r : ℕ} (ha : 1 ≤ a)
    (p : (Finset.powersetCard r (Finset.univ : Finset (Fin n))) ×
      abParkingFunctions (n - r) (a + b * r - 1) b)
    (hT : (Finset.univ \ (p.1 : Finset (Fin n))).card = n - r) :
    (fun i : Fin n ↦
      if hi : i ∈ (p.1 : Finset (Fin n)) then 1
      else (p.2 : Fin (n - r) → ℕ)
        (((Finset.univ \ (p.1 : Finset (Fin n))).orderIsoOfFin hT).symm
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩) + 1) ∈
      abParkingWithOnes n a b r := by
  let S : Finset (Fin n) := p.1.1
  have hS_card : S.card = r := (Finset.mem_powersetCard.mp p.1.2).2
  let T := Finset.univ \ S
  let e := T.orderIsoOfFin hT
  let y : Fin (n - r) → ℕ := p.2.1
  obtain ⟨hy_pos, hy_pref⟩ :=
    isABParkingFunction_iff_card_filter_le.mp (mem_abParkingFunctions.mp p.2.2)
  let x : Fin n → ℕ := fun i ↦
    if hi : i ∈ S then 1
    else y (e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩) + 1
  have hx_pos : ∀ i : Fin n, 1 ≤ x i := fun i ↦ by
    dsimp only [x]
    split_ifs
    · exact le_rfl
    · exact Nat.le_add_left 1 _
  have hones : (Finset.univ.filter fun i : Fin n ↦ x i = 1) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]
      exact ⟨fun _ ↦ hi, fun _ ↦ rfl⟩
    · rw [dite_eq_right hi]
      have h1 : 1 ≤ y (e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩) :=
        hy_pos (e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hi⟩
  have hx_card : (Finset.univ.filter fun i : Fin n ↦ x i = 1).card = r := by
    rw [hones, hS_card]
  have hT' : (Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ x i = 1)).card = n - r := by
    rw [hones]; exact hT
  have hx_shift : ∀ k : Fin (n - r),
      x (((Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ x i = 1)).orderIsoOfFin
        hT' k).1) - 1 = y k := fun k ↦ by
    have hcongr :
        ((Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ x i = 1)).orderIsoOfFin
          hT' k).1 = (e k).1 :=
      orderIsoOfFin_congr_apply (by rw [hones]) hT' hT k
    rw [hcongr]
    have he_not_S : (e k).1 ∉ S := (Finset.mem_sdiff.mp (e k).2).2
    change (if hi : (e k).1 ∈ S then 1
      else y (e.symm ⟨(e k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ (e k).1, hi⟩⟩) + 1) - 1 =
      y k
    rw [dite_eq_right he_not_S]
    have he_eq :
        (⟨(e k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ (e k).1, he_not_S⟩⟩ : T) = e k :=
      Subtype.ext rfl
    rw [he_eq, e.symm_apply_apply]
    omega
  rw [mem_abParkingWithOnes, isABParkingFunction_iff_card_filter_le]
  refine ⟨⟨hx_pos, fun j ↦ ?_⟩, hx_card⟩
  rcases lt_or_ge j.1 r with hjr | hrj
  · have hsub : S ⊆ Finset.univ.filter fun i : Fin n ↦ x i ≤ a + j.1 * b := fun i hi ↦ by
      have hxi : x i = 1 := by dsimp only [x]; rw [dite_eq_left hi]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    have hle := Finset.card_le_card hsub
    rw [hS_card] at hle
    exact Nat.le_trans (Nat.succ_le_of_lt hjr) hle
  · have hj_lt : j.1 < n := j.isLt
    let k : Fin (n - r) := ⟨j.1 - r, by omega⟩
    let M := (a + b * r - 1) + k.1 * b
    have hmul : b * r + (j.1 - r) * b = j.1 * b := by
      rw [Nat.mul_comm b r, ← Nat.add_mul, Nat.add_sub_of_le hrj]
    have hthresh : a + j.1 * b = M + 1 := by
      dsimp only [M, k]
      omega
    have hk := hy_pref k
    have hsplit := card_filter_le_succ_eq_add hx_card hT' M
    have hfilt :
        (Finset.univ.filter fun m : Fin (n - r) ↦
          x (((Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ x i = 1)).orderIsoOfFin
            hT' m).1) - 1 ≤ M).card =
          (Finset.univ.filter fun m : Fin (n - r) ↦ y m ≤ M).card := by
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx_shift]
    have hj_eq : j.1 + 1 = r + (k.1 + 1) := by dsimp only [k]; omega
    rw [hthresh, hsplit, hfilt, hj_eq]
    exact Nat.add_le_add_left hk r

/-- Explicit $1$-deletion and shift bijection between $(a, b)$-parking functions of length `n`
with `r` entries equal to `1` and pairs `(S, y)` of an `r`-element subset `S ⊆ Fin n` and an
`(a + b * r - 1, b)`-parking function `y` of length `n - r`, for `1 ≤ a` and `r ≤ n`. -/
@[expose]
def oneDeletionEquiv (n a b r : ℕ) (ha : 1 ≤ a) (hr : r ≤ n) :
    abParkingWithOnes n a b r ≃
      (Finset.powersetCard r (Finset.univ : Finset (Fin n))) ×
        abParkingFunctions (n - r) (a + b * r - 1) b where
  toFun x :=
    let S := Finset.univ.filter fun i : Fin n ↦ (x : Fin n → ℕ) i = 1
    have hS : S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (mem_abParkingWithOnes.mp x.2).2⟩
    have hT : (Finset.univ \ S).card = n - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, (mem_abParkingWithOnes.mp x.2).2]
    (⟨S, hS⟩,
      ⟨fun k ↦ (x : Fin n → ℕ) (((Finset.univ \ S).orderIsoOfFin hT k).1) - 1,
        by exact oneDeletionEquiv_toFun_mem ha hr x hT⟩)
  invFun p :=
    have hT : (Finset.univ \ (p.1 : Finset (Fin n))).card = n - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, (Finset.mem_powersetCard.mp p.1.2).2]
    ⟨fun i ↦
      if hi : i ∈ (p.1 : Finset (Fin n)) then 1
      else (p.2 : Fin (n - r) → ℕ)
        (((Finset.univ \ (p.1 : Finset (Fin n))).orderIsoOfFin hT).symm
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩) + 1,
      by exact oneDeletionEquiv_invFun_mem ha p hT⟩
  left_inv x := by
    ext i
    let S := Finset.univ.filter fun j : Fin n ↦ (x : Fin n → ℕ) j = 1
    have hT : (Finset.univ \ S).card = n - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, (mem_abParkingWithOnes.mp x.2).2]
    dsimp only
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]
      exact (Finset.mem_filter.mp hi).2.symm
    · rw [dite_eq_right hi]
      let e := (Finset.univ \ S).orderIsoOfFin hT
      let k := e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hek : (e k).1 = i := by simp [k]
      change (x : Fin n → ℕ) (e k).1 - 1 + 1 = (x : Fin n → ℕ) i
      rw [hek]
      have h1 := (isABParkingFunction_iff.mp (mem_abParkingWithOnes.mp x.2).1).1 i
      omega
  right_inv p := by
    have hT : (Finset.univ \ (p.1 : Finset (Fin n))).card = n - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, (Finset.mem_powersetCard.mp p.1.2).2]
    let e := (Finset.univ \ (p.1 : Finset (Fin n))).orderIsoOfFin hT
    have hSS' :
        (Finset.univ.filter fun i : Fin n ↦
          (if hi : i ∈ (p.1 : Finset (Fin n)) then 1
          else (p.2 : Fin (n - r) → ℕ)
            (e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩) + 1) = 1) =
          (p.1 : Finset (Fin n)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ (p.1 : Finset (Fin n))
      · rw [dite_eq_left hi]
        exact ⟨fun _ ↦ hi, fun _ ↦ rfl⟩
      · rw [dite_eq_right hi]
        have h1 : 1 ≤ (p.2 : Fin (n - r) → ℕ)
            (e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩) :=
          (isABParkingFunction_iff.mp (mem_abParkingFunctions.mp p.2.2)).1 _
        exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hi⟩
    ext1
    · exact Subtype.ext hSS'
    · ext k
      dsimp only
      have hT' :
          (Finset.univ \ (Finset.univ.filter fun i : Fin n ↦
            (if hi : i ∈ (p.1 : Finset (Fin n)) then 1
            else (p.2 : Fin (n - r) → ℕ)
              (e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩) + 1) = 1)).card =
            n - r := by
        rw [hSS', hT]
      have hcongr :
          ((Finset.univ \ _).orderIsoOfFin hT' k).1 = (e k).1 :=
        orderIsoOfFin_congr_apply (congrArg (Finset.univ \ ·) hSS') hT' hT k
      rw [hcongr]
      have he_not_mem : (e k).1 ∉ (p.1 : Finset (Fin n)) := (Finset.mem_sdiff.mp (e k).2).2
      rw [dite_eq_right he_not_mem]
      have he_eq :
          (⟨(e k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ (e k).1, he_not_mem⟩⟩ :
            ↥(Finset.univ \ (p.1 : Finset (Fin n)))) = e k :=
        Subtype.ext rfl
      rw [he_eq, e.symm_apply_apply]
      omega

/-- First coordinate (subset of `1`-locations) of `Papers.arxiv_2412_11222.oneDeletionEquiv`. -/
@[simp, grind =]
theorem oneDeletionEquiv_apply_fst {n a b r : ℕ} (ha : 1 ≤ a) (hr : r ≤ n)
    (x : abParkingWithOnes n a b r) :
    ((oneDeletionEquiv n a b r ha hr x).1 : Finset (Fin n)) =
      Finset.univ.filter fun i : Fin n ↦ (x : Fin n → ℕ) i = 1 := by
  rfl

/-- Second coordinate (deleted and shifted tuple) of
`Papers.arxiv_2412_11222.oneDeletionEquiv`. -/
@[simp, grind =]
theorem oneDeletionEquiv_apply_snd {n a b r : ℕ} (ha : 1 ≤ a) (hr : r ≤ n)
    (x : abParkingWithOnes n a b r) (k : Fin (n - r)) :
    ((oneDeletionEquiv n a b r ha hr x).2 : Fin (n - r) → ℕ) k =
      (x : Fin n → ℕ)
        ((Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ (x : Fin n → ℕ) i = 1)).orderEmbOfFin
          (by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, (mem_abParkingWithOnes.mp x.2).2]) k) - 1 := by
  rfl

/-- Inverse evaluation of `Papers.arxiv_2412_11222.oneDeletionEquiv` at an index inside the
selected subset of `1`-locations. -/
@[simp, grind =]
theorem oneDeletionEquiv_symm_apply_of_mem {n a b r : ℕ} (ha : 1 ≤ a) (hr : r ≤ n)
    (p : (Finset.powersetCard r (Finset.univ : Finset (Fin n))) ×
      abParkingFunctions (n - r) (a + b * r - 1) b)
    {i : Fin n} (hi : i ∈ (p.1 : Finset (Fin n))) :
    ((oneDeletionEquiv n a b r ha hr).symm p : Fin n → ℕ) i = 1 :=
  dite_eq_left hi

/-- Inverse evaluation of `Papers.arxiv_2412_11222.oneDeletionEquiv` at an index outside the
selected subset of `1`-locations. -/
@[simp, grind =]
theorem oneDeletionEquiv_symm_apply_of_notMem {n a b r : ℕ} (ha : 1 ≤ a) (hr : r ≤ n)
    (p : (Finset.powersetCard r (Finset.univ : Finset (Fin n))) ×
      abParkingFunctions (n - r) (a + b * r - 1) b)
    {i : Fin n} (hi : i ∉ (p.1 : Finset (Fin n))) :
    ((oneDeletionEquiv n a b r ha hr).symm p : Fin n → ℕ) i =
      (p.2 : Fin (n - r) → ℕ)
        (((Finset.univ \ (p.1 : Finset (Fin n))).orderIsoOfFin
          (by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, (Finset.mem_powersetCard.mp p.1.2).2])).symm
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩) + 1 :=
  dite_eq_right hi

/-- For `1 ≤ a` and `r ≤ n`, the number of $(a, b)$-parking functions of length `n` with `r`
entries equal to `1` is `Nat.choose n r * abParkingCount (n - r) (a + b * r - 1) b`. -/
theorem card_abParkingWithOnes {n a b r : ℕ} (ha : 1 ≤ a) (hr : r ≤ n) :
    (abParkingWithOnes n a b r).card =
      Nat.choose n r * abParkingCount (n - r) (a + b * r - 1) b := by
  have hcard := Fintype.card_congr (oneDeletionEquiv n a b r ha hr)
  simp only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at hcard
  rw [abParkingCount_def]
  exact hcard

/-! ### Recurrence, boundary conditions, and uniqueness -/

/-- Recurrence relation for the number of $(a, b)$-parking functions of length `n` when `1 ≤ a`. -/
theorem abParkingCount_recurrence (n a b : ℕ) (ha : 1 ≤ a) :
    abParkingCount n a b =
      ∑ r ∈ Finset.range (n + 1),
        Nat.choose n r * abParkingCount (n - r) (a + b * r - 1) b := by
  rw [← sum_card_abParkingWithOnes n a b]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  exact card_abParkingWithOnes ha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))

/-- Boundary condition at length `n = 0`: `abParkingCount 0 a b = 1`. -/
theorem abParkingCount_zero_left (a b : ℕ) :
    abParkingCount 0 a b = 1 := by
  rw [abParkingCount_def]
  have hsing : abParkingFunctions 0 a b = {Fin.elim0} := by
    ext x
    simp only [mem_abParkingFunctions, isABParkingFunction_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun h ↦ ?_⟩
    subst h
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  rw [hsing, Finset.card_singleton]

/-- Boundary condition at `a = 0` for positive length `1 ≤ n`: `abParkingCount n 0 b = 0`. -/
theorem abParkingCount_zero_mid {n : ℕ} (hn : 1 ≤ n) (b : ℕ) :
    abParkingCount n 0 b = 0 := by
  rw [abParkingCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_abParkingFunctions, isABParkingFunction_iff] at hx
  have hpos := hx.1 (Tuple.sort x ⟨0, hn⟩)
  have hle := hx.2 ⟨0, hn⟩
  simp only [Function.comp_apply, zero_add, zero_mul] at hle
  omega

/-- Uniqueness of solutions to the $(a, b)$-parking function recurrence subject to the boundary
conditions at `n = 0` and `a = 0`. -/
theorem abParkingCount_unique (f : ℕ → ℕ → ℕ → ℕ)
    (h0 : ∀ a b, f 0 a b = 1)
    (ha0 : ∀ n b, 1 ≤ n → f n 0 b = 0)
    (hrec : ∀ n a b, 1 ≤ n → 1 ≤ a →
      f n a b = ∑ r ∈ Finset.range (n + 1),
        Nat.choose n r * f (n - r) (a + b * r - 1) b)
    (n a b : ℕ) :
    f n a b = abParkingCount n a b := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih_n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h0 a b, abParkingCount_zero_left]
    · induction a generalizing b with
      | zero =>
        rw [ha0 n b hn, abParkingCount_zero_mid hn]
      | succ a ih_a =>
        rw [hrec n (a + 1) b hn (Nat.succ_pos a),
          abParkingCount_recurrence n (a + 1) b (Nat.succ_pos a),
          Finset.sum_range_succ', Finset.sum_range_succ']
        have hzero : Nat.choose n 0 * f (n - 0) ((a + 1) + b * 0 - 1) b =
            Nat.choose n 0 * abParkingCount (n - 0) ((a + 1) + b * 0 - 1) b := by
          simp only [Nat.sub_zero, mul_zero, add_zero, Nat.add_sub_cancel, ih_a b]
        have hpos :
            ∑ r ∈ Finset.range n,
              Nat.choose n (r + 1) * f (n - (r + 1)) ((a + 1) + b * (r + 1) - 1) b =
            ∑ r ∈ Finset.range n,
              Nat.choose n (r + 1) *
                abParkingCount (n - (r + 1)) ((a + 1) + b * (r + 1) - 1) b := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_lt : r < n := Finset.mem_range.mp hr
          rw [ih_n (n - (r + 1)) (by omega)]
        rw [hzero, hpos]

end Papers.arxiv_2412_11222
