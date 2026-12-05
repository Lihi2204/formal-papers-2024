module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05726.Avoid010102Push

import Mathlib.Tactic.FinCases

/-!
# The Class `\mathfrak B` and Cases 1–2.2 of the Recurrence for `I(010, 102)`

Formalization of the class `\mathfrak B` of non-constant sequences in `\mathfrak A`, its support
bounds and vanishing criterion, and the bijections for Cases 1, 2.1.1, 2.1.2, and 2.2 of
Lemma 10 (`lem010+102`) in Section 4.2 of Benjamin Testart, *Generating trees growing on the left
for pattern-avoiding inversion sequences* (`arXiv:2411.05726`, DMTCS 27:1, 2025), proved under
standard Lean axioms.

## Main declarations

- Class `\mathfrak B`: `IsNonConstNoOne`, `isNonConstNoOne_iff_exists_gt_one`,
  `nonConstNoOneFinset`, `nonConstNoOneZerosFinset`, `nonConstNoOneZerosSitesFinset`, `bCard`,
  `bZerosCard`, `bCardTriple`, `avoid010102NoOneFinset_card_eq_bCard_add_one`.
- Bounds and vanishing: `bounds_of_isNonConstNoOne`, `bCardTriple_eq_zero_of_not_mem`.
- Partition and case bijections (Lemma 10): `IsCase1`, `IsCase211`, `IsCase212`, `IsCase22`,
  `IsCase23`, `bCardTriple_eq_sum_cases`, `case1Equiv`, `card_case1`, `case211_subsingleton`,
  `case211_nonempty_iff`, `card_case211`, `case212_empty_of_ne_two`, `case212Equiv`,
  `card_case212`, `case22Equiv`, `card_case22`.

## Source correspondence

Corresponds to `main.tex` (lines 406–434, 443–448, 461).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset

private theorem card_filter_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  rw [← Fintype.card_coe]
  let e : {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ i.val < k} ≃ Fin k :=
    { toFun := fun i ↦ ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩
      invFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  simpa using Fintype.card_congr e

private theorem card_filter_ge (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val).card = n - m := by
  rw [← Fintype.card_coe]
  let e : {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ m ≤ i.val} ≃ Fin (n - m) :=
    { toFun := fun i ↦ ⟨i.1.val - m, by have := (Finset.mem_filter.mp i.2).2; omega⟩
      invFun := fun j ↦ ⟨⟨m + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by
        have := (Finset.mem_filter.mp i.2).2; dsimp; omega))
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  simpa using Fintype.card_congr e

/-! ### 1. The class `\mathfrak B` (`main.tex:406, 461`) -/

section ClassB

/-- Membership in `\mathfrak B_n`: sequences in `\mathfrak A_n` that are non-constant. -/
def IsNonConstNoOne {n : ℕ} (σ : InversionSeq n) : Prop :=
  IsAvoid010102NoOne σ ∧ (zeros σ).card < n

@[simp, grind =] theorem isNonConstNoOne_iff {n : ℕ} (σ : InversionSeq n) :
    IsNonConstNoOne σ ↔ IsAvoid010102NoOne σ ∧ (zeros σ).card < n := by rfl

instance instDecidablePredIsNonConstNoOne {n : ℕ} : DecidablePred (@IsNonConstNoOne n) :=
  fun σ ↦ inferInstanceAs (Decidable (IsAvoid010102NoOne σ ∧ (zeros σ).card < n))

/-- Equivalent characterization of `\mathfrak B`: avoiding `010`, `102`, omitting `1`, and
containing at least one entry strictly greater than `1`. -/
theorem isNonConstNoOne_iff_exists_gt_one {n : ℕ} (σ : InversionSeq n) :
    IsNonConstNoOne σ ↔ IsAvoid010102NoOne σ ∧ ∃ i : Fin n, 1 < (σ i).val := by
  rw [isNonConstNoOne_iff]
  refine and_congr_right fun hA ↦ ⟨fun hlt ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have h1 := (isAvoid010102NoOne_iff σ).mp hA
    have hsub : Finset.univ ⊆ zeros σ := fun i _ ↦ mem_zeros.mpr (by
      have hne : (σ i).val ≠ 1 := fun h ↦ h1.2.2 (mem_vals.mpr ⟨i, h⟩)
      have := hno i; omega)
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
  · have hi0 : i ∉ zeros σ := fun h ↦ by rw [mem_zeros] at h; omega
    have hss : zeros σ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq ↦
      hi0 (heq ▸ Finset.mem_univ i)
    simpa [Finset.card_univ] using Finset.card_lt_card hss

/-- The finset `\mathfrak B_n` of non-constant sequences of size `n` in `\mathfrak A`. -/
def nonConstNoOneFinset (n : ℕ) : Finset (InversionSeq n) :=
  Finset.univ.filter IsNonConstNoOne

/-- Definitional unfolding of `nonConstNoOneFinset`. -/
theorem nonConstNoOneFinset_def (n : ℕ) :
    nonConstNoOneFinset n = Finset.univ.filter IsNonConstNoOne := by rfl

@[simp, grind =] theorem mem_nonConstNoOneFinset {n : ℕ} {σ : InversionSeq n} :
    σ ∈ nonConstNoOneFinset n ↔ IsNonConstNoOne σ := by
  simp [nonConstNoOneFinset_def]

/-- The finset `\mathfrak B_{n,z}` of sequences in `\mathfrak B_n` with `z` zeros. -/
def nonConstNoOneZerosFinset (n z : ℕ) : Finset (InversionSeq n) :=
  Finset.univ.filter fun σ ↦ IsNonConstNoOne σ ∧ (zeros σ).card = z

/-- Definitional unfolding of `nonConstNoOneZerosFinset`. -/
theorem nonConstNoOneZerosFinset_def (n z : ℕ) :
    nonConstNoOneZerosFinset n z =
      Finset.univ.filter fun σ ↦ IsNonConstNoOne σ ∧ (zeros σ).card = z := by rfl

@[simp, grind =] theorem mem_nonConstNoOneZerosFinset {n z : ℕ} {σ : InversionSeq n} :
    σ ∈ nonConstNoOneZerosFinset n z ↔ IsNonConstNoOne σ ∧ (zeros σ).card = z := by
  simp [nonConstNoOneZerosFinset_def]

/-- The finset `\mathfrak B_{n,z,s}` of sequences in `\mathfrak B_{n,z}` with `s` sites. -/
def nonConstNoOneZerosSitesFinset (n z s : ℕ) : Finset (InversionSeq n) :=
  Finset.univ.filter fun σ ↦
    IsNonConstNoOne σ ∧ (zeros σ).card = z ∧ (sites σ).card = s

/-- Definitional unfolding of `nonConstNoOneZerosSitesFinset`. -/
theorem nonConstNoOneZerosSitesFinset_def (n z s : ℕ) :
    nonConstNoOneZerosSitesFinset n z s = Finset.univ.filter fun σ ↦
      IsNonConstNoOne σ ∧ (zeros σ).card = z ∧ (sites σ).card = s := by rfl

@[simp, grind =] theorem mem_nonConstNoOneZerosSitesFinset {n z s : ℕ}
    {σ : InversionSeq n} :
    σ ∈ nonConstNoOneZerosSitesFinset n z s ↔
      IsNonConstNoOne σ ∧ (zeros σ).card = z ∧ (sites σ).card = s := by
  simp [nonConstNoOneZerosSitesFinset_def]

/-- Cardinality `\mathfrak b_n = |\mathfrak B_n|`. -/
def bCard (n : ℕ) : ℕ := (nonConstNoOneFinset n).card

/-- Definitional unfolding of `bCard`. -/
theorem bCard_def (n : ℕ) : bCard n = (nonConstNoOneFinset n).card := by rfl

/-- Cardinality `\mathfrak b_{n,z} = |\mathfrak B_{n,z}|`. -/
def bZerosCard (n z : ℕ) : ℕ := (nonConstNoOneZerosFinset n z).card

/-- Definitional unfolding of `bZerosCard`. -/
theorem bZerosCard_def (n z : ℕ) :
    bZerosCard n z = (nonConstNoOneZerosFinset n z).card := by rfl

/-- Cardinality `\mathfrak b_{n,z,s} = |\mathfrak B_{n,z,s}|`. -/
def bCardTriple (n z s : ℕ) : ℕ := (nonConstNoOneZerosSitesFinset n z s).card

/-- Definitional unfolding of `bCardTriple`. -/
theorem bCardTriple_def (n z s : ℕ) :
    bCardTriple n z s = (nonConstNoOneZerosSitesFinset n z s).card := by rfl

/-- For every `n ≥ 0`, `|\mathfrak A_n| = \mathfrak b_n + 1`, where `(0)^n` is the unique
constant sequence in `\mathfrak A_n \setminus \mathfrak B_n` (`main.tex:461`). -/
theorem avoid010102NoOneFinset_card_eq_bCard_add_one (n : ℕ) :
    (avoid010102NoOneFinset n).card = bCard n + 1 := by
  let zeroSeq : InversionSeq n := fun i ↦ ⟨0, Nat.succ_pos i.val⟩
  have hzero_val : ∀ i : Fin n, (zeroSeq i).val = 0 := fun _ ↦ rfl
  have hzero_memA : zeroSeq ∈ avoid010102NoOneFinset n := by
    rw [mem_avoid010102NoOneFinset, isAvoid010102NoOne_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [avoids_iff, hasOccurrence_pat010_iff]
      rintro ⟨a, b, _, _, _, _, hba⟩; simp only [hzero_val] at hba; omega
    · rw [avoids_iff, hasOccurrence_pat102_iff]
      rintro ⟨a, b, _, _, _, hba, _⟩; simp only [hzero_val] at hba; omega
    · intro h1; obtain ⟨i, hi⟩ := mem_vals.mp h1; simp only [hzero_val] at hi; omega
  have hzero_notB : zeroSeq ∉ nonConstNoOneFinset n := by
    rw [mem_nonConstNoOneFinset, isNonConstNoOne_iff]
    intro ⟨_, hlt⟩
    have huniv : zeros zeroSeq = Finset.univ := by
      ext i; simp only [mem_zeros, Finset.mem_univ, iff_true]; rfl
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hlt; omega
  have heq : avoid010102NoOneFinset n = insert zeroSeq (nonConstNoOneFinset n) := by
    ext σ
    simp only [mem_avoid010102NoOneFinset, Finset.mem_insert, mem_nonConstNoOneFinset,
      isNonConstNoOne_iff]
    constructor
    · intro hA
      have hle : (zeros σ).card ≤ n := by simpa using Finset.card_le_univ (zeros σ)
      rcases lt_or_eq_of_le hle with hlt | heqc
      · exact Or.inr ⟨hA, hlt⟩
      · left; ext i
        have huniv : zeros σ = Finset.univ :=
          Finset.eq_univ_of_card (zeros σ) (by simpa using heqc)
        have hi0 : (σ i).val = 0 := mem_zeros.mp (huniv ▸ Finset.mem_univ i)
        exact hi0.trans (hzero_val i).symm
    · rintro (rfl | ⟨hA, _⟩)
      · exact mem_avoid010102NoOneFinset.mp hzero_memA
      · exact hA
  rw [bCard_def, heq, Finset.card_insert_of_notMem hzero_notB]

end ClassB

/-! ### 2. Bounds and vanishing for `\mathfrak B_{n,z,s}` (`main.tex:417, 420`) -/

section Bounds

/-- Support bounds for every sequence in `\mathfrak B_n`: `3 ≤ n`, `2 ≤ z ≤ n - 1`, and
`2 ≤ s ≤ n - z + 1` (`main.tex:420`). -/
theorem bounds_of_isNonConstNoOne {n : ℕ} {σ : InversionSeq n} (hσ : IsNonConstNoOne σ) :
    3 ≤ n ∧ 2 ≤ (zeros σ).card ∧ (zeros σ).card ≤ n - 1 ∧
      2 ≤ (sites σ).card ∧ (sites σ).card ≤ n - (zeros σ).card + 1 := by
  obtain ⟨hA, hzlt⟩ := hσ
  have hA' := (isAvoid010102NoOne_iff σ).mp hA
  have hn1 : 1 ≤ n := by omega
  have hz1 : 1 ≤ (zeros σ).card := Finset.card_pos.mpr ⟨⟨0, hn1⟩, by
    rw [mem_zeros]; have := val_le_coe σ ⟨0, hn1⟩; change (σ ⟨0, hn1⟩).val ≤ 0 at this; omega⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt; have hn_eq : n = 1 := by omega
    subst hn_eq; omega
  have h1val : (σ ⟨1, hn2⟩).val = 0 := by
    have hle := val_le_coe σ ⟨1, hn2⟩
    have hne : (σ ⟨1, hn2⟩).val ≠ 1 := fun h ↦ hA'.2.2 (mem_vals.mpr ⟨⟨1, hn2⟩, h⟩)
    change (σ ⟨1, hn2⟩).val ≤ 1 at hle; omega
  have hz2 : 2 ≤ (zeros σ).card := by
    have hsub : ({⟨0, hn1⟩, ⟨1, hn2⟩} : Finset (Fin n)) ⊆ zeros σ := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [mem_zeros]; have := val_le_coe σ ⟨0, hn1⟩
        change (σ ⟨0, hn1⟩).val ≤ 0 at this; omega
      · exact mem_zeros.mpr h1val
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] at hc
  have hn3 : 3 ≤ n := by omega
  have hzn : (zeros σ).card ≤ n - 1 := by omega
  have hs2 : 2 ≤ (sites σ).card := two_le_card_sites hn1 hA hzlt
  have hsn : (sites σ).card ≤ n - (zeros σ).card + 1 := by
    have hc := Finset.card_le_card (sites_subset_Icc hn1 hA)
    rw [Nat.card_Icc] at hc; omega
  exact ⟨hn3, hz2, hzn, hs2, hsn⟩

/-- Outside `3 ≤ n`, `2 ≤ z ≤ n - 1`, `2 ≤ s ≤ n - z + 1`, we have `\mathfrak b_{n,z,s} = 0`
(`main.tex:417`). -/
theorem bCardTriple_eq_zero_of_not_mem {n z s : ℕ}
    (h : ¬ (3 ≤ n ∧ 2 ≤ z ∧ z ≤ n - 1 ∧ 2 ≤ s ∧ s ≤ n - z + 1)) :
    bCardTriple n z s = 0 := by
  rw [bCardTriple_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hmem
  rw [mem_nonConstNoOneZerosSitesFinset] at hmem
  obtain ⟨hn3, hz2, hzn, hs2, hsn⟩ := bounds_of_isNonConstNoOne hmem.1
  rw [hmem.2.1] at hz2 hzn hsn
  rw [hmem.2.2] at hs2 hsn
  exact h ⟨hn3, hz2, hzn, hs2, hsn⟩

end Bounds

/-! ### 3. Casting, `unpushPred`, `push`, and site/zero transfers -/

section Transfers

/-- Re-indexes an inversion sequence along a length equality `m = n`. -/
def castSeq {m n : ℕ} (h : m = n) (σ : InversionSeq m) : InversionSeq n :=
  fun i : Fin n ↦ σ (i.cast h.symm)

/-- Definitional unfolding of `castSeq`. -/
theorem castSeq_def {m n : ℕ} (h : m = n) (σ : InversionSeq m) :
    castSeq h σ = fun i : Fin n ↦ σ (i.cast h.symm) := by rfl

@[simp] theorem val_castSeq {m n : ℕ} (h : m = n) (σ : InversionSeq m) (i : Fin n) :
    (castSeq h σ i).val = (σ (i.cast h.symm)).val := by rfl

@[simp] theorem castSeq_rfl {n : ℕ} (σ : InversionSeq n) : castSeq rfl σ = σ := by
  ext i; rfl

@[simp] theorem castSeq_castSeq {m n k : ℕ} (h1 : m = n) (h2 : n = k) (σ : InversionSeq m) :
    castSeq h2 (castSeq h1 σ) = castSeq (h1.trans h2) σ := by
  subst h1; subst h2; rfl

theorem castSeq_avoids {m n k : ℕ} (h : m = n) {σ : InversionSeq m} {ρ : Fin k → ℕ} :
    Avoids (castSeq h σ) ρ ↔ Avoids σ ρ := by subst h; rfl

theorem castSeq_vals {m n : ℕ} (h : m = n) (σ : InversionSeq m) :
    vals (castSeq h σ) = vals σ := by subst h; rfl

theorem card_zeros_castSeq {m n : ℕ} (h : m = n) (σ : InversionSeq m) :
    (zeros (castSeq h σ)).card = (zeros σ).card := by subst h; rfl

theorem sites_castSeq {m n : ℕ} (h : m = n) (σ : InversionSeq m) :
    sites (castSeq h σ) = sites σ := by subst h; rfl

theorem isAvoid010102NoOne_castSeq {m n : ℕ} (h : m = n) {σ : InversionSeq m} :
    IsAvoid010102NoOne (castSeq h σ) ↔ IsAvoid010102NoOne σ := by subst h; rfl

/-- Applies `unpush` to `σ : InversionSeq n` under `1 ≤ n`, yielding `InversionSeq (n - 1)`. -/
def unpushPred {n : ℕ} (hn : 1 ≤ n) (σ : InversionSeq n) : InversionSeq (n - 1) :=
  unpush (castSeq (Nat.sub_add_cancel hn).symm σ)

/-- Definitional unfolding of `unpushPred`. -/
theorem unpushPred_def {n : ℕ} (hn : 1 ≤ n) (σ : InversionSeq n) :
    unpushPred hn σ = unpush (castSeq (Nat.sub_add_cancel hn).symm σ) := by rfl

@[simp] theorem val_unpushPred {n : ℕ} (hn : 1 ≤ n) (σ : InversionSeq n) (i : Fin (n - 1)) :
    (unpushPred hn σ i).val = (σ ⟨i.val + 1, by omega⟩).val - 1 := by
  rw [unpushPred_def, val_unpush, val_castSeq]; rfl

/-- Applies `push` to `σ' : InversionSeq (n - 1)` under `1 ≤ n`, yielding `InversionSeq n`. -/
def pushCast {n : ℕ} (hn : 1 ≤ n) (σ' : InversionSeq (n - 1)) : InversionSeq n :=
  castSeq (Nat.sub_add_cancel hn) (push σ')

/-- Definitional unfolding of `pushCast`. -/
theorem pushCast_def {n : ℕ} (hn : 1 ≤ n) (σ' : InversionSeq (n - 1)) :
    pushCast hn σ' = castSeq (Nat.sub_add_cancel hn) (push σ') := by rfl

@[simp] theorem unpushPred_pushCast {n : ℕ} (hn : 1 ≤ n) (σ' : InversionSeq (n - 1)) :
    unpushPred hn (pushCast hn σ') = σ' := by
  rw [unpushPred_def, pushCast_def, castSeq_castSeq, castSeq_rfl, unpush_push]

private theorem val_pushCast_succ {n : ℕ} (hn : 1 ≤ n) (σ' : InversionSeq (n - 1))
    (j : Fin n) (hj : 1 ≤ j.val) :
    (pushCast hn σ' j).val - 1 = (σ' ⟨j.val - 1, by omega⟩).val := by
  have hu := val_unpushPred hn (pushCast hn σ') ⟨j.val - 1, by omega⟩
  rw [unpushPred_pushCast] at hu
  have hjeq : (⟨(⟨j.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = j :=
    Fin.ext (by dsimp; omega)
  simpa only [congrArg (fun x ↦ (pushCast hn σ' x).val) hjeq] using hu.symm

theorem pushCast_unpushPred {n : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n} (h1 : 1 ∉ vals σ) :
    pushCast hn (unpushPred hn σ) = σ := by
  rw [pushCast_def, unpushPred_def]
  have h1' : 1 ∉ vals (castSeq (Nat.sub_add_cancel hn).symm σ) := by rwa [castSeq_vals]
  rw [push_unpush h1', castSeq_castSeq, castSeq_rfl]

theorem unpushPred_avoids {n : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n} (h1 : 1 ∉ vals σ)
    {k : ℕ} {ρ : Fin k → ℕ} (hρ : Avoids σ ρ) : Avoids (unpushPred hn σ) ρ := by
  rw [unpushPred_def]
  exact unpush_avoids_of_notMem_one (by rwa [castSeq_vals]) ((castSeq_avoids _).mpr hρ)

/-- `push` increases the number of zeros by `1`. -/
theorem card_zeros_push {m : ℕ} (τ : InversionSeq m) :
    (zeros (push τ)).card = (zeros τ).card + 1 := by
  have heq : zeros (push τ) = insert 0 ((zeros τ).image Fin.succ) := by
    ext j
    cases j using Fin.cases with
    | zero => simp [val_zero_eq_zero]
    | succ i =>
      simp only [mem_zeros, push_succ, Finset.mem_insert, Finset.mem_image,
        Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right]
      split_ifs with hz <;> simp [hz]
  have h0 : (0 : Fin (m + 1)) ∉ (zeros τ).image Fin.succ := by simp [Fin.succ_ne_zero]
  rw [heq, Finset.card_insert_of_notMem h0,
    Finset.card_image_of_injective _ (Fin.succ_injective m)]

theorem card_zeros_pushCast {n : ℕ} (hn : 1 ≤ n) (σ' : InversionSeq (n - 1)) :
    (zeros (pushCast hn σ')).card = (zeros σ').card + 1 := by
  rw [pushCast_def, card_zeros_castSeq, card_zeros_push]

/-- For `σ ∈ \mathfrak A_n` with `z` zeros (`1 ≤ z`), `unpushPred hn σ` has zeros precisely at
indices `< z - 1`. -/
theorem val_unpushPred_eq_zero_iff {n z : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n}
    (hA : IsAvoid010102NoOne σ) (hz : (zeros σ).card = z) (i : Fin (n - 1)) :
    (unpushPred hn σ i).val = 0 ↔ i.val < z - 1 := by
  rw [val_unpushPred]
  have hA' := (isAvoid010102NoOne_iff σ).mp hA
  let j : Fin n := ⟨i.val + 1, by omega⟩
  have h0 := val_eq_zero_iff_lt_card_zeros hA'.1 j
  have h1 : (σ j).val ≠ 1 := fun h ↦ hA'.2.2 (mem_vals.mpr ⟨j, h⟩)
  change (σ j).val = 0 ↔ i.val + 1 < (zeros σ).card at h0
  rw [hz] at h0
  have hz1 : 1 ≤ z := by
    rw [← hz]
    exact Finset.card_pos.mpr ⟨⟨0, hn⟩, mem_zeros.mpr (by
      have := val_le_coe σ ⟨0, hn⟩; change (σ ⟨0, hn⟩).val ≤ 0 at this; omega)⟩
  change (σ j).val - 1 = 0 ↔ i.val < z - 1
  omega

theorem card_zeros_unpushPred {n : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n}
    (hA : IsAvoid010102NoOne σ) :
    (zeros (unpushPred hn σ)).card = (zeros σ).card - 1 := by
  have heq : zeros (unpushPred hn σ) =
      Finset.univ.filter fun i : Fin (n - 1) ↦ i.val < (zeros σ).card - 1 := by
    ext i
    simp only [mem_zeros, Finset.mem_filter, Finset.mem_univ, true_and]
    exact val_unpushPred_eq_zero_iff hn hA rfl i
  have hle : (zeros σ).card - 1 ≤ n - 1 := by
    have := Finset.card_le_univ (zeros σ); simp at this; omega
  rw [heq, card_filter_lt _ _ hle]

/-- For `1 ≤ m` and `τ ∈ \mathfrak A_m`, `Sites(push τ) = {p + 1 | p ∈ Sites(τ)}`. -/
theorem sites_push_of_one_le {m : ℕ} (hm : 1 ≤ m) {τ : InversionSeq m}
    (hτ : IsAvoid010102NoOne τ) : sites (push τ) = (sites τ).image (· + 1) := by
  have hτ' := (isAvoid010102NoOne_iff τ).mp hτ
  have hzτ : 1 ≤ (zeros τ).card := Finset.card_pos.mpr ⟨⟨0, hm⟩, mem_zeros.mpr (by
    have := val_le_coe τ ⟨0, hm⟩; change (τ ⟨0, hm⟩).val ≤ 0 at this; omega)⟩
  have hpushA : IsAvoid010102NoOne (push τ) := isAvoid010102NoOne_push hτ'.1 hτ'.2.1
  have hmem : ∀ p : ℕ, p + 1 ∈ sites (push τ) ↔ p ∈ sites τ := fun p ↦ by
    rw [propSitesA (Nat.succ_pos m) hpushA (p + 1), propSitesA hm hτ p, card_zeros_push]
    refine and_congr (by omega) (and_congr (by omega) ?_)
    constructor
    · intro h j₁ j₂ hj₁z hj₁p hj₂p
      have h1 : 0 < (τ j₁).val := pos_of_card_zeros_le hτ'.1 hj₁z
      have h2 : 0 < (τ j₂).val := pos_of_card_zeros_le hτ'.1 (by omega)
      have hle := h j₁.succ j₂.succ (by simp [hj₁z]) (by simp [hj₁p]) (by simp [hj₂p])
      rw [push_succ, push_succ] at hle; split_ifs at hle <;> omega
    · intro h j₁ j₂ hj₁z hj₁p hj₂p
      have hj₁_pos : 0 < j₁.val := by omega
      have hj₂_pos : 0 < j₂.val := by omega
      obtain ⟨k₁, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp hj₁_pos)
      obtain ⟨k₂, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp hj₂_pos)
      simp only [Fin.val_succ] at hj₁z hj₁p hj₂p
      have hle := h k₁ k₂ (by omega) (by omega) (by omega)
      have h1 : 0 < (τ k₁).val := pos_of_card_zeros_le hτ'.1 (by omega)
      have h2 : 0 < (τ k₂).val := pos_of_card_zeros_le hτ'.1 (by omega)
      rw [push_succ, push_succ]; split_ifs <;> omega
  ext q
  simp only [Finset.mem_image]
  constructor
  · intro hq
    have hq_ge : 2 ≤ q := by
      have := (propSitesA (Nat.succ_pos m) hpushA q).mp hq
      rw [card_zeros_push] at this; omega
    refine ⟨q - 1, (hmem (q - 1)).mp (by rwa [Nat.sub_add_cancel (by omega)]), by omega⟩
  · rintro ⟨p, hp, rfl⟩; exact (hmem p).mpr hp

theorem card_sites_push_of_one_le {m : ℕ} (hm : 1 ≤ m) {τ : InversionSeq m}
    (hτ : IsAvoid010102NoOne τ) : (sites (push τ)).card = (sites τ).card := by
  rw [sites_push_of_one_le hm hτ, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

theorem card_sites_pushCast {n : ℕ} (hn : 2 ≤ n) {σ' : InversionSeq (n - 1)}
    (hσ' : IsAvoid010102NoOne σ') :
    (sites (pushCast (by omega : 1 ≤ n) σ')).card = (sites σ').card := by
  rw [pushCast_def, sites_castSeq, card_sites_push_of_one_le (by omega) hσ']

end Transfers

/-! ### 4. The five case predicates and partition (`main.tex:422-440`) -/

section CasePartition

/-- Case 1 predicate (`main.tex:424`): `1 ∉ Vals(σ')`. -/
def IsCase1 {n : ℕ} (hn : 3 ≤ n) (σ : InversionSeq n) : Prop :=
  1 ∉ vals (unpushPred (by omega) σ)

/-- Case 2.1.1 predicate (`main.tex:429`): `1 ∈ Vals(σ')`, `σ'_{z-1} = 1`, and all entries
from `z - 1` onward equal `1`. -/
def IsCase211 {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (σ : InversionSeq n) : Prop :=
  let σ' := unpushPred (by omega : 1 ≤ n) σ
  1 ∈ vals σ' ∧ (σ' ⟨z - 1, by omega⟩).val = 1 ∧
    ∀ i : Fin (n - 1), z - 1 ≤ i.val → (σ' i).val = 1

/-- Case 2.1.2 predicate (`main.tex:430`): `1 ∈ Vals(σ')`, `σ'_{z-1} = 1`, and some entry from
`z - 1` onward is strictly greater than `1`. -/
def IsCase212 {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (σ : InversionSeq n) : Prop :=
  let σ' := unpushPred (by omega : 1 ≤ n) σ
  1 ∈ vals σ' ∧ (σ' ⟨z - 1, by omega⟩).val = 1 ∧
    ∃ i : Fin (n - 1), z - 1 ≤ i.val ∧ 1 < (σ' i).val

/-- Case 2.2 predicate (`main.tex:434`): `1 ∈ Vals(σ')`, `1 < σ'_{z-1}`, and `σ'_{n-2} = 1`. -/
def IsCase22 {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (σ : InversionSeq n) : Prop :=
  let σ' := unpushPred (by omega : 1 ≤ n) σ
  1 ∈ vals σ' ∧ 1 < (σ' ⟨z - 1, by omega⟩).val ∧ (σ' ⟨n - 2, by omega⟩).val = 1

/-- Case 2.3 predicate (`main.tex:435`): `1 ∈ Vals(σ')`, `1 < σ'_{z-1}`, and `1 < σ'_{n-2}`. -/
def IsCase23 {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (σ : InversionSeq n) : Prop :=
  let σ' := unpushPred (by omega : 1 ≤ n) σ
  1 ∈ vals σ' ∧ 1 < (σ' ⟨z - 1, by omega⟩).val ∧ 1 < (σ' ⟨n - 2, by omega⟩).val

theorem isCase1_iff {n : ℕ} (hn : 3 ≤ n) (σ : InversionSeq n) :
    IsCase1 hn σ ↔ 1 ∉ vals (unpushPred (by omega) σ) := by rfl

theorem isCase211_iff {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (σ : InversionSeq n) :
    IsCase211 hn hz2 hzn σ ↔
      1 ∈ vals (unpushPred (by omega) σ) ∧
        (unpushPred (by omega) σ ⟨z - 1, by omega⟩).val = 1 ∧
        ∀ i : Fin (n - 1), z - 1 ≤ i.val → (unpushPred (by omega) σ i).val = 1 := by rfl

theorem isCase212_iff {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (σ : InversionSeq n) :
    IsCase212 hn hz2 hzn σ ↔
      1 ∈ vals (unpushPred (by omega) σ) ∧
        (unpushPred (by omega) σ ⟨z - 1, by omega⟩).val = 1 ∧
        ∃ i : Fin (n - 1), z - 1 ≤ i.val ∧ 1 < (unpushPred (by omega) σ i).val := by rfl

theorem isCase22_iff {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (σ : InversionSeq n) :
    IsCase22 hn hz2 hzn σ ↔
      1 ∈ vals (unpushPred (by omega) σ) ∧
        1 < (unpushPred (by omega) σ ⟨z - 1, by omega⟩).val ∧
        (unpushPred (by omega) σ ⟨n - 2, by omega⟩).val = 1 := by rfl

theorem isCase23_iff {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (σ : InversionSeq n) :
    IsCase23 hn hz2 hzn σ ↔
      1 ∈ vals (unpushPred (by omega) σ) ∧
        1 < (unpushPred (by omega) σ ⟨z - 1, by omega⟩).val ∧
        1 < (unpushPred (by omega) σ ⟨n - 2, by omega⟩).val := by rfl

instance instDecidablePredIsCase1 {n : ℕ} (hn : 3 ≤ n) : DecidablePred (IsCase1 hn) :=
  fun σ ↦ inferInstanceAs (Decidable (1 ∉ vals (unpushPred (by omega) σ)))

instance instDecidablePredIsCase211 {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    DecidablePred (IsCase211 hn hz2 hzn) := fun σ ↦
  inferInstanceAs (Decidable (1 ∈ vals (unpushPred (by omega) σ) ∧
    (unpushPred (by omega) σ ⟨z - 1, by omega⟩).val = 1 ∧
    ∀ i : Fin (n - 1), z - 1 ≤ i.val → (unpushPred (by omega) σ i).val = 1))

instance instDecidablePredIsCase212 {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    DecidablePred (IsCase212 hn hz2 hzn) := fun σ ↦
  inferInstanceAs (Decidable (1 ∈ vals (unpushPred (by omega) σ) ∧
    (unpushPred (by omega) σ ⟨z - 1, by omega⟩).val = 1 ∧
    ∃ i : Fin (n - 1), z - 1 ≤ i.val ∧ 1 < (unpushPred (by omega) σ i).val))

instance instDecidablePredIsCase22 {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    DecidablePred (IsCase22 hn hz2 hzn) := fun σ ↦
  inferInstanceAs (Decidable (1 ∈ vals (unpushPred (by omega) σ) ∧
    1 < (unpushPred (by omega) σ ⟨z - 1, by omega⟩).val ∧
    (unpushPred (by omega) σ ⟨n - 2, by omega⟩).val = 1))

instance instDecidablePredIsCase23 {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    DecidablePred (IsCase23 hn hz2 hzn) := fun σ ↦
  inferInstanceAs (Decidable (1 ∈ vals (unpushPred (by omega) σ) ∧
    1 < (unpushPred (by omega) σ ⟨z - 1, by omega⟩).val ∧
    1 < (unpushPred (by omega) σ ⟨n - 2, by omega⟩).val))

/-- Partition of `\mathfrak B_{n,z,s}` into the five disjoint cases of Lemma 10. -/
theorem cases_partition {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    {σ : InversionSeq n} (hσ : σ ∈ nonConstNoOneZerosSitesFinset n z s) :
    (IsCase1 hn σ ∧ ¬ IsCase211 hn hz2 hzn σ ∧ ¬ IsCase212 hn hz2 hzn σ ∧
      ¬ IsCase22 hn hz2 hzn σ ∧ ¬ IsCase23 hn hz2 hzn σ) ∨
    (¬ IsCase1 hn σ ∧ IsCase211 hn hz2 hzn σ ∧ ¬ IsCase212 hn hz2 hzn σ ∧
      ¬ IsCase22 hn hz2 hzn σ ∧ ¬ IsCase23 hn hz2 hzn σ) ∨
    (¬ IsCase1 hn σ ∧ ¬ IsCase211 hn hz2 hzn σ ∧ IsCase212 hn hz2 hzn σ ∧
      ¬ IsCase22 hn hz2 hzn σ ∧ ¬ IsCase23 hn hz2 hzn σ) ∨
    (¬ IsCase1 hn σ ∧ ¬ IsCase211 hn hz2 hzn σ ∧ ¬ IsCase212 hn hz2 hzn σ ∧
      IsCase22 hn hz2 hzn σ ∧ ¬ IsCase23 hn hz2 hzn σ) ∨
    (¬ IsCase1 hn σ ∧ ¬ IsCase211 hn hz2 hzn σ ∧ ¬ IsCase212 hn hz2 hzn σ ∧
      ¬ IsCase22 hn hz2 hzn σ ∧ IsCase23 hn hz2 hzn σ) := by
  rw [mem_nonConstNoOneZerosSitesFinset] at hσ
  obtain ⟨⟨hA, _⟩, hz, _⟩ := hσ
  have hge : ∀ i : Fin (n - 1), z - 1 ≤ i.val → 1 ≤ (unpushPred (by omega) σ i).val := by
    intro i hi
    have hne0 : (unpushPred (by omega) σ i).val ≠ 0 := fun h0 ↦ by
      rw [val_unpushPred_eq_zero_iff (by omega) hA hz i] at h0; omega
    omega
  by_cases h1 : 1 ∈ vals (unpushPred (by omega) σ)
  · have hzl := hge ⟨z - 1, by omega⟩ le_rfl
    rcases Nat.eq_or_lt_of_le hzl with hzeq | hzgt
    · by_cases hall : ∀ i : Fin (n - 1), z - 1 ≤ i.val →
          (unpushPred (by omega) σ i).val = 1
      · refine Or.inr (Or.inl ⟨fun h ↦ h h1, ⟨h1, hzeq.symm, hall⟩, ?_, ?_, ?_⟩)
        · rintro ⟨_, _, ⟨i, hi, hlt⟩⟩; have := hall i hi; omega
        · rintro ⟨_, hgt, _⟩; omega
        · rintro ⟨_, hgt, _⟩; omega
      · have hex : ∃ i : Fin (n - 1), z - 1 ≤ i.val ∧ 1 < (unpushPred (by omega) σ i).val := by
          push Not at hall; obtain ⟨i, hi, hne⟩ := hall
          exact ⟨i, hi, Nat.lt_of_le_of_ne (hge i hi) (Ne.symm hne)⟩
        refine Or.inr (Or.inr (Or.inl ⟨fun h ↦ h h1, ?_, ⟨h1, hzeq.symm, hex⟩, ?_, ?_⟩))
        · rintro ⟨_, _, hall'⟩; obtain ⟨i, hi, hlt⟩ := hex; have := hall' i hi; omega
        · rintro ⟨_, hgt, _⟩; omega
        · rintro ⟨_, hgt, _⟩; omega
    · have hnl := hge ⟨n - 2, by omega⟩ (by dsimp; omega)
      rcases Nat.eq_or_lt_of_le hnl with hneq | hngt
      · refine Or.inr (Or.inr (Or.inr (Or.inl
            ⟨fun h ↦ h h1, ?_, ?_, ⟨h1, hzgt, hneq.symm⟩, ?_⟩)))
        · rintro ⟨_, heq, _⟩; omega
        · rintro ⟨_, heq, _⟩; omega
        · rintro ⟨_, _, hgt⟩; omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr
            ⟨fun h ↦ h h1, ?_, ?_, ?_, ⟨h1, hzgt, hngt⟩⟩)))
        · rintro ⟨_, heq, _⟩; omega
        · rintro ⟨_, heq, _⟩; omega
        · rintro ⟨_, _, heq⟩; omega
  · exact Or.inl ⟨h1, fun h ↦ h1 h.1, fun h ↦ h1 h.1, fun h ↦ h1 h.1, fun h ↦ h1 h.1⟩

/-- Cardinality decomposition of `\mathfrak b_{n,z,s}` across the five cases of Lemma 10. -/
theorem bCardTriple_eq_sum_cases {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    bCardTriple n z s =
      Fintype.card {σ : InversionSeq n //
        σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase1 hn σ} +
      Fintype.card {σ : InversionSeq n //
        σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase211 hn hz2 hzn σ} +
      Fintype.card {σ : InversionSeq n //
        σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase212 hn hz2 hzn σ} +
      Fintype.card {σ : InversionSeq n //
        σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase22 hn hz2 hzn σ} +
      Fintype.card {σ : InversionSeq n //
        σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase23 hn hz2 hzn σ} := by
  let S := nonConstNoOneZerosSitesFinset n z s
  have hpart : ∀ σ ∈ S,
      (if IsCase1 hn σ then 1 else 0) +
      (if IsCase211 hn hz2 hzn σ then 1 else 0) +
      (if IsCase212 hn hz2 hzn σ then 1 else 0) +
      (if IsCase22 hn hz2 hzn σ then 1 else 0) +
      (if IsCase23 hn hz2 hzn σ then 1 else 0) = 1 := fun σ hσ ↦ by
    rcases cases_partition hn hz2 hzn hσ with h | h | h | h | h <;>
      simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ite_true, ite_false]
  have hsum : bCardTriple n z s = ∑ σ ∈ S,
      ((if IsCase1 hn σ then 1 else 0) +
      (if IsCase211 hn hz2 hzn σ then 1 else 0) +
      (if IsCase212 hn hz2 hzn σ then 1 else 0) +
      (if IsCase22 hn hz2 hzn σ then 1 else 0) +
      (if IsCase23 hn hz2 hzn σ then 1 else 0)) := by
    rw [bCardTriple_def, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun σ hσ ↦ (hpart σ hσ).symm
  have hfilt : ∀ (P : InversionSeq n → Prop) [DecidablePred P],
      (∑ σ ∈ S, if P σ then 1 else 0) =
        Fintype.card {σ : InversionSeq n // σ ∈ S ∧ P σ} := fun P _ ↦ by
    rw [← Finset.card_filter, ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mp x.2⟩,
       fun x ↦ ⟨x.1, Finset.mem_filter.mpr x.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hfilt, hfilt, hfilt, hfilt, hfilt]

end CasePartition

/-! ### 5. Bijections and cardinalities for Cases 1, 2.1.1, 2.1.2, and 2.2 -/

section CaseBijections

/-- Case 1 bijection (`main.tex:424, 445`): `σ ↦ unpush σ` maps Case 1 sequences in
`\mathfrak B_{n,z,s}` bijectively onto `\mathfrak B_{n-1,z-1,s}`. -/
def case1Equiv {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    {σ : InversionSeq n // σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase1 hn σ} ≃
      {σ' : InversionSeq (n - 1) //
        σ' ∈ nonConstNoOneZerosSitesFinset (n - 1) (z - 1) s} where
  toFun x := ⟨unpushPred (by omega) x.1, by
    have hx := mem_nonConstNoOneZerosSitesFinset.mp x.2.1
    have hA := (isAvoid010102NoOne_iff x.1).mp hx.1.1
    have h1 : 1 ∉ vals (unpushPred (by omega) x.1) := x.2.2
    have hA' : IsAvoid010102NoOne (unpushPred (by omega) x.1) :=
      (isAvoid010102NoOne_iff _).mpr ⟨unpushPred_avoids (by omega) hA.2.2 hA.1,
        unpushPred_avoids (by omega) hA.2.2 hA.2.1, h1⟩
    have hz' : (zeros (unpushPred (by omega) x.1)).card = z - 1 := by
      rw [card_zeros_unpushPred (by omega) hx.1.1, hx.2.1]
    have hlt' : (zeros (unpushPred (by omega) x.1)).card < n - 1 := by omega
    have hs' : (sites (unpushPred (by omega) x.1)).card = s := by
      have hpc := pushCast_unpushPred (by omega : 1 ≤ n) hA.2.2
      have hc := card_sites_pushCast (by omega : 2 ≤ n) hA'
      rw [hpc, hx.2.2] at hc; exact hc.symm
    exact mem_nonConstNoOneZerosSitesFinset.mpr ⟨⟨hA', hlt'⟩, hz', hs'⟩⟩
  invFun y := ⟨pushCast (by omega) y.1, by
    have hy := mem_nonConstNoOneZerosSitesFinset.mp y.2
    have hyA := (isAvoid010102NoOne_iff y.1).mp hy.1.1
    have hA : IsAvoid010102NoOne (pushCast (by omega : 1 ≤ n) y.1) := by
      rw [pushCast_def, isAvoid010102NoOne_castSeq]
      exact isAvoid010102NoOne_push hyA.1 hyA.2.1
    have hz : (zeros (pushCast (by omega : 1 ≤ n) y.1)).card = z := by
      rw [card_zeros_pushCast, hy.2.1]; omega
    have hs : (sites (pushCast (by omega : 1 ≤ n) y.1)).card = s := by
      rw [card_sites_pushCast (by omega : 2 ≤ n) hy.1.1, hy.2.2]
    refine ⟨mem_nonConstNoOneZerosSitesFinset.mpr ⟨⟨hA, by omega⟩, hz, hs⟩, ?_⟩
    rw [isCase1_iff, unpushPred_pushCast]
    exact hyA.2.2⟩
  left_inv x := Subtype.ext (pushCast_unpushPred (by omega)
    ((isAvoid010102NoOne_iff x.1).mp (mem_nonConstNoOneZerosSitesFinset.mp x.2.1).1.1).2.2)
  right_inv y := Subtype.ext (unpushPred_pushCast (by omega) y.1)

@[simp] theorem case1Equiv_apply {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (x : {σ : InversionSeq n // σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase1 hn σ}) :
    (case1Equiv hn hz2 hzn x).1 = unpushPred (by omega) x.1 := by rfl

@[simp] theorem case1Equiv_symm_apply {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z)
    (hzn : z ≤ n - 1)
    (y : {σ' : InversionSeq (n - 1) //
      σ' ∈ nonConstNoOneZerosSitesFinset (n - 1) (z - 1) s}) :
    ((case1Equiv hn hz2 hzn).symm y).1 = pushCast (by omega) y.1 := by rfl

/-- Cardinality of Case 1 (`\mathfrak b_{n-1,z-1,s}`). -/
theorem card_case1 {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    Fintype.card {σ : InversionSeq n //
      σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase1 hn σ} =
      bCardTriple (n - 1) (z - 1) s := by
  rw [bCardTriple_def, ← Fintype.card_coe]
  exact Fintype.card_congr (case1Equiv hn hz2 hzn)

private def seq211 (n z : ℕ) (hz2 : 2 ≤ z) : InversionSeq n :=
  fun i ↦ if hi : i.val < z then ⟨0, Nat.succ_pos i.val⟩
    else ⟨2, by have : z ≤ i.val := Nat.le_of_not_lt hi; omega⟩

private theorem val_seq211 {n z : ℕ} (hz2 : 2 ≤ z) (i : Fin n) :
    (seq211 n z hz2 i).val = if i.val < z then 0 else 2 := by
  dsimp [seq211]; split_ifs <;> rfl

private theorem eq_seq211_of_isCase211 {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    {σ : InversionSeq n} (hmem : σ ∈ nonConstNoOneZerosSitesFinset n z s)
    (h211 : IsCase211 hn hz2 hzn σ) : σ = seq211 n z hz2 := by
  have hx := mem_nonConstNoOneZerosSitesFinset.mp hmem
  have hA := (isAvoid010102NoOne_iff σ).mp hx.1.1
  have hall := ((isCase211_iff hn hz2 hzn σ).mp h211).2.2
  ext i
  rw [val_seq211]
  split_ifs with hi
  · exact (val_eq_zero_iff_lt_card_zeros hA.1 i).mpr (hx.2.1 ▸ hi)
  · have hzi : z ≤ i.val := Nat.le_of_not_lt hi
    let j : Fin (n - 1) := ⟨i.val - 1, by omega⟩
    have hj := hall j (by dsimp [j]; omega)
    rw [val_unpushPred] at hj
    have heqi : (⟨j.val + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
    rw [heqi] at hj
    omega

/-- Case 2.1.1 has at most one element (`(0)^z (2)^{n-z}`, `main.tex:429`). -/
theorem case211_subsingleton {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    Subsingleton {σ : InversionSeq n //
      σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase211 hn hz2 hzn σ} :=
  ⟨fun x y ↦ Subtype.ext ((eq_seq211_of_isCase211 hn hz2 hzn x.2.1 x.2.2).trans
    (eq_seq211_of_isCase211 hn hz2 hzn y.2.1 y.2.2).symm)⟩

private theorem seq211_props {n z : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    IsNonConstNoOne (seq211 n z hz2) ∧ (zeros (seq211 n z hz2)).card = z ∧
      (sites (seq211 n z hz2)).card = n - z + 1 ∧ IsCase211 hn hz2 hzn (seq211 n z hz2) := by
  have h010 : Avoids (seq211 n z hz2) pat010 := by
    rw [avoids_iff, hasOccurrence_pat010_iff]; rintro ⟨a, b, c, hab, hbc, hac, hba⟩
    simp only [val_seq211] at hac hba; split_ifs at hac hba <;> omega
  have h102 : Avoids (seq211 n z hz2) pat102 := by
    rw [avoids_iff, hasOccurrence_pat102_iff]; rintro ⟨a, b, c, hab, hbc, hba, hac⟩
    simp only [val_seq211] at hba hac; split_ifs at hba hac <;> omega
  have h1 : 1 ∉ vals (seq211 n z hz2) := by
    intro hmem; obtain ⟨i, hi⟩ := mem_vals.mp hmem
    rw [val_seq211] at hi; by_cases h : i.val < z <;> simp [h] at hi
  have hA : IsAvoid010102NoOne (seq211 n z hz2) := (isAvoid010102NoOne_iff _).mpr ⟨h010, h102, h1⟩
  have hzeq : zeros (seq211 n z hz2) = Finset.univ.filter fun i : Fin n ↦ i.val < z := by
    ext i; simp only [mem_zeros, val_seq211, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i.val < z <;> simp [h]
  have hzcard : (zeros (seq211 n z hz2)).card = z := by
    rw [hzeq, card_filter_lt n z (by omega)]
  have hsites : sites (seq211 n z hz2) = Finset.Icc z n := by
    ext p
    rw [propSitesA (by omega) hA p, hzcard, Finset.mem_Icc]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun j₁ j₂ hj₁ _ hj₂ ↦ ?_⟩⟩
    simp only [val_seq211]; split_ifs <;> omega
  have hscard : (sites (seq211 n z hz2)).card = n - z + 1 := by
    rw [hsites, Nat.card_Icc]; omega
  have h211 : IsCase211 hn hz2 hzn (seq211 n z hz2) := by
    rw [isCase211_iff]
    have hall : ∀ i : Fin (n - 1), z - 1 ≤ i.val →
        (unpushPred (by omega) (seq211 n z hz2) i).val = 1 := fun i hi ↦ by
      rw [val_unpushPred, val_seq211]; dsimp; split_ifs <;> omega
    exact ⟨mem_vals.mpr ⟨⟨z - 1, by omega⟩, hall ⟨z - 1, by omega⟩ le_rfl⟩,
      hall ⟨z - 1, by omega⟩ le_rfl, hall⟩
  exact ⟨⟨hA, by omega⟩, hzcard, hscard, h211⟩

/-- Case 2.1.1 is nonempty iff `z + s = n + 1` (`main.tex:429`). -/
theorem case211_nonempty_iff {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    Nonempty {σ : InversionSeq n //
      σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase211 hn hz2 hzn σ} ↔ z + s = n + 1 := by
  obtain ⟨hB, hzcard, hscard, h211⟩ := seq211_props hn hz2 hzn
  constructor
  · rintro ⟨⟨σ, hmem, h211σ⟩⟩
    have heq := eq_seq211_of_isCase211 hn hz2 hzn hmem h211σ
    have hs := (mem_nonConstNoOneZerosSitesFinset.mp hmem).2.2
    rw [heq, hscard] at hs; omega
  · intro hsum
    refine ⟨⟨seq211 n z hz2, mem_nonConstNoOneZerosSitesFinset.mpr ⟨hB, hzcard, ?_⟩, h211⟩⟩
    rw [hscard]; omega

/-- Cardinality of Case 2.1.1 (`\chi(z + s = n + 1)`). -/
theorem card_case211 {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    Fintype.card {σ : InversionSeq n //
      σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase211 hn hz2 hzn σ} =
      if z + s = n + 1 then 1 else 0 := by
  split_ifs with hsum
  · obtain ⟨x⟩ := (case211_nonempty_iff (s := s) hn hz2 hzn).mpr hsum
    exact Fintype.card_eq_one_iff.mpr
      ⟨x, fun y ↦ @Subsingleton.elim _ (case211_subsingleton hn hz2 hzn) y x⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun x ↦
      hsum ((case211_nonempty_iff hn hz2 hzn).mp ⟨x⟩)⟩

private theorem case212_common_props {n z z' : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (hzz' : z ≤ z') (hz'n : z' < n - 1) {τ σ' : InversionSeq (n - 1)}
    (hτB : IsNonConstNoOne τ) (hzτ : (zeros τ).card = z')
    (h0 : ∀ j : Fin (n - 1), j.val < z - 1 → (σ' j).val = 0)
    (h1 : ∀ j : Fin (n - 1), z - 1 ≤ j.val → j.val < z' → (σ' j).val = 1)
    (hgt : ∀ j : Fin (n - 1), z' ≤ j.val → (σ' j).val = (τ j).val) :
    Avoids σ' pat010 ∧ Avoids σ' pat102 ∧
      IsNonConstNoOne (pushCast (by omega : 1 ≤ n) σ') ∧
      (zeros (pushCast (by omega : 1 ≤ n) σ')).card = z ∧
      sites (pushCast (by omega : 1 ≤ n) σ') = {z, n} ∧
      (sites (pushCast (by omega : 1 ≤ n) σ')).card = 2 ∧
      IsCase212 hn hz2 hzn (pushCast (by omega : 1 ≤ n) σ') := by
  have hτA := (isAvoid010102NoOne_iff τ).mp hτB.1
  have hτ_ge2 : ∀ j : Fin (n - 1), z' ≤ j.val → 2 ≤ (τ j).val := fun j hj ↦ by
    have hp := pos_of_card_zeros_le hτA.1 (hzτ ▸ hj)
    have hne1 : (τ j).val ≠ 1 := fun h ↦ hτA.2.2 (mem_vals.mpr ⟨j, h⟩)
    omega
  have h010 : Avoids σ' pat010 := by
    rw [avoids_iff, hasOccurrence_pat010_iff]; rintro ⟨a, b, c, hab, hbc, hac, hba⟩
    by_cases hc1 : c.val < z - 1
    · have := h0 a (by omega); have := h0 b (by omega); omega
    · by_cases ha1 : a.val < z - 1
      · have := h0 a ha1
        by_cases hc2 : c.val < z'
        · have := h1 c (by omega) hc2; omega
        · have := hgt c (by omega); have := hτ_ge2 c (by omega); omega
      · by_cases hc2 : c.val < z'
        · have := h1 a (by omega) (by omega); have := h1 b (by omega) (by omega); omega
        · by_cases ha2 : a.val < z'
          · have := h1 a (by omega) ha2; have := hgt c (by omega)
            have := hτ_ge2 c (by omega); omega
          · have := hgt a (by omega); have := hgt b (by omega); have := hgt c (by omega)
            exact hτA.1 ((hasOccurrence_pat010_iff τ).mpr ⟨a, b, c, hab, hbc, by omega, by omega⟩)
  have h102 : Avoids σ' pat102 := by
    rw [avoids_iff, hasOccurrence_pat102_iff]; rintro ⟨a, b, c, hab, hbc, hba, hac⟩
    by_cases ha1 : a.val < z - 1
    · have := h0 a ha1; omega
    · by_cases ha2 : a.val < z'
      · have := h1 a (by omega) ha2
        by_cases hb1 : b.val < z - 1
        · omega
        · by_cases hb2 : b.val < z'
          · have := h1 b (by omega) hb2; omega
          · have := hgt b (by omega); have := hτ_ge2 b (by omega); omega
      · have := hgt a (by omega); have := hgt b (by omega); have := hgt c (by omega)
        exact hτA.2.1 ((hasOccurrence_pat102_iff τ).mpr ⟨a, b, c, hab, hbc, by omega, by omega⟩)
  let σ := pushCast (by omega : 1 ≤ n) σ'
  have hσA : IsAvoid010102NoOne σ := by
    dsimp only [σ]; rw [pushCast_def, isAvoid010102NoOne_castSeq]
    exact isAvoid010102NoOne_push h010 h102
  have hz' : (zeros σ').card = z - 1 := by
    have heq : zeros σ' = Finset.univ.filter fun j : Fin (n - 1) ↦ j.val < z - 1 := by
      ext j; simp only [mem_zeros, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hj ↦ by_contra fun hge ↦ ?_, h0 j⟩
      by_cases hlt2 : j.val < z'
      · have := h1 j (by omega) hlt2; omega
      · have := hgt j (by omega); have := hτ_ge2 j (by omega); omega
    rw [heq, card_filter_lt (n - 1) (z - 1) (by omega)]
  have hzσ : (zeros σ).card = z := by rw [card_zeros_pushCast, hz']; omega
  have hσ_z : (σ ⟨z, by omega⟩).val = 2 := by
    have := h1 ⟨z - 1, by omega⟩ le_rfl (by dsimp; omega)
    have hval := val_pushCast_succ (by omega : 1 ≤ n) σ' ⟨z, by omega⟩ (by dsimp; omega)
    change (σ ⟨z, by omega⟩).val - 1 = (σ' ⟨z - 1, by omega⟩).val at hval; omega
  have hσ_end : 2 < (σ ⟨n - 1, by omega⟩).val := by
    have hg' := hgt ⟨n - 2, by omega⟩ (by dsimp; omega)
    have h2' := hτ_ge2 ⟨n - 2, by omega⟩ (by dsimp; omega)
    have hval := val_pushCast_succ (by omega : 1 ≤ n) σ' ⟨n - 1, by omega⟩ (by dsimp; omega)
    change (σ ⟨n - 1, by omega⟩).val - 1 = (σ' ⟨n - 2, by omega⟩).val at hval; omega
  have hsites : sites σ = {z, n} := by
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hp ↦ by_contra fun hne ↦ ?_, ?_⟩
    · rw [propSitesA (by omega) hσA p, hzσ] at hp; push Not at hne
      have := hp.2.2 ⟨z, by omega⟩ ⟨n - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega); omega
    · rintro (rfl | rfl)
      · exact hzσ ▸ card_zeros_mem_sites (by omega) hσA
      · exact length_mem_sites (by omega) hσA
  have h212 : IsCase212 hn hz2 hzn σ := by
    rw [isCase212_iff, unpushPred_pushCast]
    have hz1 := h1 ⟨z - 1, by omega⟩ le_rfl (by dsimp; omega)
    have he1 := hgt ⟨z', by omega⟩ le_rfl; have he2 := hτ_ge2 ⟨z', by omega⟩ le_rfl
    exact ⟨mem_vals.mpr ⟨⟨z - 1, by omega⟩, hz1⟩, hz1,
      ⟨⟨z', by omega⟩, by dsimp; omega, by omega⟩⟩
  exact ⟨h010, h102, ⟨hσA, by dsimp only [σ] at hzσ; omega⟩, hzσ, hsites,
    by rw [hsites, Finset.card_pair (by omega)], h212⟩

private def case212Tau {n : ℕ} (hn : 1 ≤ n) (σ : InversionSeq n) : InversionSeq (n - 1) :=
  fun j ↦ if (unpushPred hn σ j).val = 1 then ⟨0, Nat.succ_pos j.val⟩ else unpushPred hn σ j

private theorem val_case212Tau {n : ℕ} (hn : 1 ≤ n) (σ : InversionSeq n) (j : Fin (n - 1)) :
    (case212Tau hn σ j).val =
      if (unpushPred hn σ j).val = 1 then 0 else (unpushPred hn σ j).val := by
  dsimp [case212Tau]; split_ifs <;> rfl

private def case212Extend {n z : ℕ} (hz2 : 2 ≤ z) (z' : ℕ) (τ : InversionSeq (n - 1)) :
    InversionSeq (n - 1) :=
  fun j ↦ if h : z - 1 ≤ j.val ∧ j.val < z' then ⟨1, by omega⟩ else τ j

private theorem case212Extend_val {n z : ℕ} (hz2 : 2 ≤ z) (z' : ℕ) (τ : InversionSeq (n - 1))
    (j : Fin (n - 1)) :
    (case212Extend hz2 z' τ j).val = if z - 1 ≤ j.val ∧ j.val < z' then 1 else (τ j).val := by
  dsimp [case212Extend]; split_ifs <;> rfl

private theorem case212_tau_props {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    {σ : InversionSeq n} (hmem : σ ∈ nonConstNoOneZerosSitesFinset n z s)
    (h212 : IsCase212 hn hz2 hzn σ) :
    let τ := case212Tau (by omega) σ
    let z' := (zeros τ).card
    z ≤ z' ∧ z' < n - 1 ∧ τ ∈ nonConstNoOneZerosFinset (n - 1) z' ∧
      (∀ j : Fin (n - 1), j.val < z - 1 → (unpushPred (by omega) σ j).val = 0) ∧
      (∀ j : Fin (n - 1), z - 1 ≤ j.val → j.val < z' → (unpushPred (by omega) σ j).val = 1) ∧
      (∀ j : Fin (n - 1), z' ≤ j.val →
        (unpushPred (by omega) σ j).val = (τ j).val ∧ 1 < (τ j).val) ∧
      (sites σ).card = 2 := by
  have hx := mem_nonConstNoOneZerosSitesFinset.mp hmem
  have hA := (isAvoid010102NoOne_iff σ).mp hx.1.1
  let σ' := unpushPred (by omega : 1 ≤ n) σ
  have hσ'010 : Avoids σ' pat010 := unpushPred_avoids (by omega) hA.2.2 hA.1
  have hσ'102 : Avoids σ' pat102 := unpushPred_avoids (by omega) hA.2.2 hA.2.1
  obtain ⟨_, hz1, i₀, hi₀z, hi₀gt⟩ := (isCase212_iff hn hz2 hzn σ).mp h212
  have hi₀_gt : z - 1 < i₀.val := by
    rcases eq_or_lt_of_le hi₀z with h | h
    · have : i₀ = ⟨z - 1, by omega⟩ := Fin.ext h.symm; rw [this] at hi₀gt; omega
    · exact h
  let S1 : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ (σ' j).val = 1
  have hne : S1.Nonempty := ⟨⟨z - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩⟩
  let m := S1.max' hne
  have hm_mem : (σ' m).val = 1 := (Finset.mem_filter.mp (S1.max'_mem hne)).2
  have hm_lt : m.val < i₀.val := by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
    · have : m = i₀ := Fin.ext heq.symm; dsimp only [σ'] at hm_mem; rw [this] at hm_mem; omega
    · have h1 := prop010_ones hσ'010
        (by change (⟨z - 1, by omega⟩ : Fin (n - 1)) < i₀; exact hi₀_gt) hlt hz1 hm_mem
      dsimp only [σ'] at h1; omega
  let z' := m.val + 1
  have hz'n : z' < n - 1 := by omega
  have hzz' : z ≤ z' := by
    have hle : (⟨z - 1, by omega⟩ : Fin (n - 1)) ≤ m :=
      Finset.le_max' S1 _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩)
    change z - 1 ≤ m.val at hle; omega
  let τ := case212Tau (by omega : 1 ≤ n) σ
  have h0 : ∀ j : Fin (n - 1), j.val < z - 1 → (σ' j).val = 0 := fun j hj ↦
    (val_unpushPred_eq_zero_iff (by omega) hx.1.1 hx.2.1 j).mpr hj
  have h1 : ∀ j : Fin (n - 1), z - 1 ≤ j.val → j.val < z' → (σ' j).val = 1 := fun j hj1 hj2 ↦ by
    rcases eq_or_lt_of_le hj1 with heq | hlt1
    · have : j = ⟨z - 1, by omega⟩ := Fin.ext heq.symm; rw [this]; exact hz1
    · rcases eq_or_lt_of_le (by omega : j.val ≤ m.val) with heq2 | hlt2
      · have : j = m := Fin.ext heq2; rw [this]; exact hm_mem
      · exact prop010_ones hσ'010 hlt1 hlt2 hz1 hm_mem
  have hgt : ∀ j : Fin (n - 1), z' ≤ j.val → 1 < (σ' j).val := fun j hj ↦ by
    have hne0 : (σ' j).val ≠ 0 := fun h0' ↦ by
      rw [val_unpushPred_eq_zero_iff (by omega) hx.1.1 hx.2.1 j] at h0'; omega
    have hne1 : (σ' j).val ≠ 1 := fun h1' ↦ by
      have hle := Finset.le_max' S1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩)
      change j.val ≤ m.val at hle; omega
    omega
  have hτ_lt : ∀ j : Fin (n - 1), j.val < z' → (τ j).val = 0 := fun j hj ↦ by
    rw [val_case212Tau]
    by_cases hj1 : j.val < z - 1
    · have := h0 j hj1; split_ifs <;> omega
    · have := h1 j (by omega) hj; split_ifs <;> omega
  have hτ_ge : ∀ j : Fin (n - 1), z' ≤ j.val → (τ j).val = (σ' j).val ∧ 1 < (τ j).val :=
    fun j hj ↦ by
      have h2 := hgt j hj; have hne1 : (σ' j).val ≠ 1 := by omega
      rw [val_case212Tau, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne1]; exact ⟨rfl, h2⟩
  have hτ010 : Avoids τ pat010 := by
    rw [avoids_iff, hasOccurrence_pat010_iff]; rintro ⟨a, b, c, hab, hbc, hac, hba⟩
    by_cases hc : c.val < z'
    · have := hτ_lt a (by omega); have := hτ_lt b (by omega); omega
    · have := (hτ_ge c (by omega)).2
      by_cases ha : a.val < z'
      · have := hτ_lt a ha; omega
      · rw [(hτ_ge a (by omega)).1, (hτ_ge c (by omega)).1] at hac
        rw [(hτ_ge a (by omega)).1, (hτ_ge b (by omega)).1] at hba
        exact hσ'010 ((hasOccurrence_pat010_iff σ').mpr ⟨a, b, c, hab, hbc, hac, hba⟩)
  have hτ102 : Avoids τ pat102 := by
    rw [avoids_iff, hasOccurrence_pat102_iff]; rintro ⟨a, b, c, hab, hbc, hba, hac⟩
    by_cases ha : a.val < z'
    · have := hτ_lt a ha; omega
    · rw [(hτ_ge a (by omega)).1, (hτ_ge b (by omega)).1] at hba
      rw [(hτ_ge a (by omega)).1, (hτ_ge c (by omega)).1] at hac
      exact hσ'102 ((hasOccurrence_pat102_iff σ').mpr ⟨a, b, c, hab, hbc, hba, hac⟩)
  have hτ1 : 1 ∉ vals τ := fun hm ↦ by
    obtain ⟨j, hj⟩ := mem_vals.mp hm
    by_cases hjz : j.val < z'
    · have := hτ_lt j hjz; omega
    · have := (hτ_ge j (by omega)).2; omega
  have hτA : IsAvoid010102NoOne τ := (isAvoid010102NoOne_iff τ).mpr ⟨hτ010, hτ102, hτ1⟩
  have hzeros_τ : (zeros τ).card = z' := by
    have heq : zeros τ = Finset.univ.filter fun j : Fin (n - 1) ↦ j.val < z' := by
      ext j; simp only [mem_zeros, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hj ↦ by_contra fun hge ↦ by have := (hτ_ge j (by omega)).2; omega, hτ_lt j⟩
    rw [heq, card_filter_lt (n - 1) z' (by omega)]
  have hτB : IsNonConstNoOne τ := ⟨hτA, by omega⟩
  have hcomm := case212_common_props hn hz2 hzn hzz' hz'n hτB hzeros_τ h0 h1
    (fun j hj ↦ (hτ_ge j hj).1.symm)
  rw [pushCast_unpushPred (by omega) hA.2.2] at hcomm
  exact ⟨hzeros_τ ▸ hzz', hzeros_τ ▸ hz'n, mem_nonConstNoOneZerosFinset.mpr ⟨hτB, rfl⟩,
    h0, fun j hj1 hj2 ↦ h1 j hj1 (hzeros_τ ▸ hj2),
    fun j hj ↦ ⟨(hτ_ge j (hzeros_τ ▸ hj)).1.symm, (hτ_ge j (hzeros_τ ▸ hj)).2⟩,
    hcomm.2.2.2.2.2.1⟩

/-- In Case 2.1.2, `s` must equal `2` (`main.tex:430`), so the case is empty when `s ≠ 2`. -/
theorem case212_empty_of_ne_two {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (hs : s ≠ 2) :
    IsEmpty {σ : InversionSeq n //
      σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase212 hn hz2 hzn σ} := by
  refine ⟨fun ⟨σ, hmem, h212⟩ ↦ hs ?_⟩
  have hsσ := (mem_nonConstNoOneZerosSitesFinset.mp hmem).2.2
  exact hsσ.symm.trans (case212_tau_props hn hz2 hzn hmem h212).2.2.2.2.2.2

/-- Case 2.1.2 bijection when `s = 2` (`main.tex:430-432, 447`). -/
def case212Equiv {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) (hs : s = 2) :
    {σ : InversionSeq n // σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase212 hn hz2 hzn σ} ≃
      Σ z' : {z' : ℕ // z ≤ z' ∧ z' ≤ n - 1},
        {τ : InversionSeq (n - 1) // τ ∈ nonConstNoOneZerosFinset (n - 1) z'.1} where
  toFun x :=
    have hp := case212_tau_props hn hz2 hzn x.2.1 x.2.2
    ⟨⟨(zeros (case212Tau (by omega) x.1)).card, hp.1, le_of_lt hp.2.1⟩,
     ⟨case212Tau (by omega) x.1, hp.2.2.1⟩⟩
  invFun y :=
    let z' := y.1.1
    let τ := y.2.1
    have hy := mem_nonConstNoOneZerosFinset.mp y.2.2
    have hzz' : z ≤ z' := y.1.2.1
    have hz'n : z' < n - 1 := by have := hy.1.2; rw [hy.2] at this; exact this
    let σ' := case212Extend hz2 z' τ
    have hτA := (isAvoid010102NoOne_iff τ).mp hy.1.1
    have h0 : ∀ j : Fin (n - 1), j.val < z - 1 → (σ' j).val = 0 := fun j hj ↦ by
      simp only [σ', case212Extend_val, show ¬ (z - 1 ≤ j.val ∧ j.val < z') by omega,
        ite_false]
      exact (val_eq_zero_iff_lt_card_zeros hτA.1 j).mpr (by rw [hy.2]; omega)
    have h1 : ∀ j : Fin (n - 1), z - 1 ≤ j.val → j.val < z' → (σ' j).val = 1 :=
      fun j hj1 hj2 ↦ by simp [σ', case212Extend_val, hj1, hj2]
    have hgt : ∀ j : Fin (n - 1), z' ≤ j.val → (σ' j).val = (τ j).val := fun j hj ↦ by
      simp [σ', case212Extend_val, show ¬ j.val < z' by omega]
    have hcomm := case212_common_props hn hz2 hzn hzz' hz'n hy.1 hy.2 h0 h1 hgt
    ⟨pushCast (by omega) σ',
      mem_nonConstNoOneZerosSitesFinset.mpr ⟨hcomm.2.2.1, hcomm.2.2.2.1,
        hcomm.2.2.2.2.2.1.trans hs.symm⟩,
      hcomm.2.2.2.2.2.2⟩
  left_inv x := by
    have hx := mem_nonConstNoOneZerosSitesFinset.mp x.2.1
    have hA := (isAvoid010102NoOne_iff x.1).mp hx.1.1
    have hp := case212_tau_props hn hz2 hzn x.2.1 x.2.2
    refine Subtype.ext ?_
    change pushCast (by omega)
      (case212Extend hz2 (zeros (case212Tau (by omega) x.1)).card (case212Tau (by omega) x.1)) =
      x.1
    have hσ' : case212Extend hz2 (zeros (case212Tau (by omega) x.1)).card
        (case212Tau (by omega) x.1) = unpushPred (by omega) x.1 := by
      ext j; rw [case212Extend_val]; split_ifs with hcond
      · exact (hp.2.2.2.2.1 j hcond.1 hcond.2).symm
      · by_cases hlt : j.val < z - 1
        · rw [val_case212Tau, hp.2.2.2.1 j hlt]; split_ifs <;> omega
        · exact (hp.2.2.2.2.2.1 j (by omega)).1.symm
    rw [hσ', pushCast_unpushPred (by omega) hA.2.2]
  right_inv y := by
    rcases y with ⟨⟨z', hz'⟩, ⟨τ, hτ⟩⟩
    have hy := mem_nonConstNoOneZerosFinset.mp hτ
    have hτA := (isAvoid010102NoOne_iff τ).mp hy.1.1
    let σ' := case212Extend hz2 z' τ
    have hσ'eq : unpushPred (by omega : 1 ≤ n) (pushCast (by omega : 1 ≤ n) σ') = σ' :=
      unpushPred_pushCast (by omega) σ'
    have hτ_rec : case212Tau (by omega : 1 ≤ n) (pushCast (by omega : 1 ≤ n) σ') = τ := by
      ext j; rw [val_case212Tau, hσ'eq, case212Extend_val]
      by_cases hc : z - 1 ≤ j.val ∧ j.val < z'
      · simp only [hc]
        exact ((val_eq_zero_iff_lt_card_zeros hτA.1 j).mpr (by rw [hy.2]; exact hc.2)).symm
      · have hne1 : (τ j).val ≠ 1 := fun h ↦ hτA.2.2 (mem_vals.mpr ⟨j, h⟩)
        simp only [hc, ite_false, hne1]
    have hz_val : (zeros (case212Tau (by omega : 1 ≤ n) (pushCast (by omega : 1 ≤ n) σ'))).card =
        z' := by rw [hτ_rec, hy.2]
    have heq_fn : ∀ {a b : {z' : ℕ // z ≤ z' ∧ z' ≤ n - 1}} (hab : a = b)
        {u : {τ : InversionSeq (n - 1) // τ ∈ nonConstNoOneZerosFinset (n - 1) a.1}}
        {v : {τ : InversionSeq (n - 1) // τ ∈ nonConstNoOneZerosFinset (n - 1) b.1}},
        u.1 = v.1 → (⟨a, u⟩ : Σ z' : {z' : ℕ // z ≤ z' ∧ z' ≤ n - 1},
          {τ : InversionSeq (n - 1) // τ ∈ nonConstNoOneZerosFinset (n - 1) z'.1}) = ⟨b, v⟩ := by
      rintro a _ rfl u v huv; exact congrArg (Sigma.mk a) (Subtype.ext huv)
    exact heq_fn (Subtype.ext hz_val) hτ_rec

/-- Cardinality of Case 2.1.2 (`\chi(s = 2) ∑_{z' ≥ z} \mathfrak b_{n-1,z'}`). -/
theorem card_case212 {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    Fintype.card {σ : InversionSeq n //
      σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase212 hn hz2 hzn σ} =
      if s = 2 then ∑ z' ∈ Finset.Icc z (n - 1), bZerosCard (n - 1) z' else 0 := by
  split_ifs with hs
  · let eIcc : (Σ z' : {z' : ℕ // z ≤ z' ∧ z' ≤ n - 1},
        {τ : InversionSeq (n - 1) // τ ∈ nonConstNoOneZerosFinset (n - 1) z'.1}) ≃
        Σ z' : Finset.Icc z (n - 1),
        {τ : InversionSeq (n - 1) // τ ∈ nonConstNoOneZerosFinset (n - 1) z'.1} :=
      { toFun := fun x ↦ ⟨⟨x.1.1, Finset.mem_Icc.mpr x.1.2⟩, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1.1, Finset.mem_Icc.mp y.1.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr ((case212Equiv hn hz2 hzn hs).trans eIcc), Fintype.card_sigma,
      Finset.sum_coe_sort (Finset.Icc z (n - 1))
        (fun z' : ℕ ↦ Fintype.card {τ : InversionSeq (n - 1) //
          τ ∈ nonConstNoOneZerosFinset (n - 1) z'})]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [bZerosCard_def, ← Fintype.card_coe]
  · exact @Fintype.card_eq_zero _ _ (case212_empty_of_ne_two hn hz2 hzn hs)

private theorem case22_common_props {n z k : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (hk1 : 1 ≤ k) (hnk : z ≤ n - k - 1)
    {τ : InversionSeq (n - k - 1)} (hτB : IsNonConstNoOne τ) (hzτ : (zeros τ).card = z - 1)
    {σ' : InversionSeq (n - 1)}
    (hpref : ∀ i : Fin (n - k - 1), (σ' ⟨i.val, by omega⟩).val = (τ i).val)
    (hsuf : ∀ j : Fin (n - 1), n - k - 1 ≤ j.val → (σ' j).val = 1) :
    Avoids σ' pat010 ∧ Avoids σ' pat102 ∧
      IsNonConstNoOne (pushCast (by omega : 1 ≤ n) σ') ∧
      (zeros (pushCast (by omega : 1 ≤ n) σ')).card = z ∧
      sites (pushCast (by omega : 1 ≤ n) σ') =
        (sites τ).image (· + 1) ∪ Finset.Icc (n - k + 1) n ∧
      Disjoint ((sites τ).image (· + 1)) (Finset.Icc (n - k + 1) n) ∧
      (sites (pushCast (by omega : 1 ≤ n) σ')).card = (sites τ).card + k ∧
      onesCount σ' = k ∧
      IsCase22 hn hz2 hzn (pushCast (by omega : 1 ≤ n) σ') := by
  have hτA := (isAvoid010102NoOne_iff τ).mp hτB.1
  have hpref_val : ∀ (j : Fin (n - 1)) (hj : j.val < n - k - 1),
      (σ' j).val = (τ ⟨j.val, hj⟩).val := fun j hj ↦ hpref ⟨j.val, hj⟩
  have h010 : Avoids σ' pat010 := by
    rw [avoids_iff, hasOccurrence_pat010_iff]; rintro ⟨a, b, c, hab, hbc, hac, hba⟩
    by_cases hc : c.val < n - k - 1
    · have ha := hpref_val a (by omega)
      have hb := hpref_val b (by omega); have hc' := hpref_val c hc
      exact hτA.1 ((hasOccurrence_pat010_iff τ).mpr ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩,
        ⟨c.val, hc⟩, hab, hbc, by omega, by omega⟩)
    · have hc1 := hsuf c (by omega)
      have ha_ge : n - k - 1 ≤ a.val := by_contra fun hlt ↦ by
        have ha := hpref_val a (by omega)
        exact hτA.2.2 (mem_vals.mpr ⟨⟨a.val, by omega⟩, by omega⟩)
      have hb1 := hsuf b (by omega); omega
  have h102 : Avoids σ' pat102 := by
    rw [avoids_iff, hasOccurrence_pat102_iff]; rintro ⟨a, b, c, hab, hbc, hba, hac⟩
    by_cases hc : c.val < n - k - 1
    · have ha := hpref_val a (by omega)
      have hb := hpref_val b (by omega); have hc' := hpref_val c hc
      exact hτA.2.1 ((hasOccurrence_pat102_iff τ).mpr ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩,
        ⟨c.val, hc⟩, hab, hbc, by omega, by omega⟩)
    · have hc1 := hsuf c (by omega); omega
  let σ := pushCast (by omega : 1 ≤ n) σ'
  have hσA : IsAvoid010102NoOne σ := by
    dsimp only [σ]; rw [pushCast_def, isAvoid010102NoOne_castSeq]
    exact isAvoid010102NoOne_push h010 h102
  have hz' : (zeros σ').card = z - 1 := by
    have heq : zeros σ' = Finset.univ.filter fun j : Fin (n - 1) ↦ j.val < z - 1 := by
      ext j; simp only [mem_zeros, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj; by_cases hjlt : j.val < n - k - 1
        · have := hpref_val j hjlt
          have h0j := (val_eq_zero_iff_lt_card_zeros hτA.1 ⟨j.val, hjlt⟩).mp (by omega)
          change j.val < (zeros τ).card at h0j; omega
        · have := hsuf j (by omega); omega
      · intro hj; have := hpref_val j (by omega)
        have h0j := (val_eq_zero_iff_lt_card_zeros hτA.1 ⟨j.val, by omega⟩).mpr (by dsimp; omega)
        omega
    rw [heq, card_filter_lt (n - 1) (z - 1) (by omega)]
  have hzσ : (zeros σ).card = z := by rw [card_zeros_pushCast, hz']; omega
  have hσB : IsNonConstNoOne σ := ⟨hσA, by omega⟩
  have hnk_le : z ≤ n - k := by omega
  have hσ_val_pref : ∀ (a : Fin n) (_ha1 : 1 ≤ a.val) (hak : a.val < n - k),
      (σ a).val = if a.val < z then 0 else (τ ⟨a.val - 1, by omega⟩).val + 1 := by
    intro a ha1 hak
    have hu := val_pushCast_succ (by omega : 1 ≤ n) σ' a ha1
    change (σ a).val - 1 = (σ' ⟨a.val - 1, by omega⟩).val at hu
    have hp := hpref ⟨a.val - 1, by omega⟩
    have hσA' := (isAvoid010102NoOne_iff σ).mp hσA
    have h0a := val_eq_zero_iff_lt_card_zeros hσA'.1 a
    rw [hzσ] at h0a
    have h1a : (σ a).val ≠ 1 := fun h ↦ hσA'.2.2 (mem_vals.mpr ⟨a, h⟩)
    split_ifs with haz
    · exact h0a.mpr haz
    · have hnz : (σ a).val ≠ 0 := fun h0' ↦ by have := h0a.mp h0'; omega
      dsimp at hp; omega
  have hσ_val_suf : ∀ (a : Fin n), n - k ≤ a.val → (σ a).val = 2 := by
    intro a ha
    have hu := val_pushCast_succ (by omega : 1 ≤ n) σ' a (by omega)
    change (σ a).val - 1 = (σ' ⟨a.val - 1, by omega⟩).val at hu
    have hs := hsuf ⟨a.val - 1, by omega⟩ (by dsimp; omega)
    omega
  have hτ_ge2 : ∀ i : Fin (n - k - 1), z - 1 ≤ i.val → 2 ≤ (τ i).val := fun i hi ↦ by
    have hp := pos_of_card_zeros_le hτA.1 (hzτ ▸ hi)
    have hne1 : (τ i).val ≠ 1 := fun h ↦ hτA.2.2 (mem_vals.mpr ⟨i, h⟩)
    omega
  have hsites : sites σ = (sites τ).image (· + 1) ∪ Finset.Icc (n - k + 1) n := by
    have hmem_pref : ∀ q : ℕ, q ≤ n - k - 1 → (q ∈ sites τ ↔ q + 1 ∈ sites σ) :=
      fun q hq_le ↦ by
        rw [propSitesA (by omega : 1 ≤ n - k - 1) hτB.1 q,
          propSitesA (by omega : 1 ≤ n) hσA (q + 1), hzτ, hzσ]
        simp only [hq_le, true_and, show q + 1 ≤ n by omega]
        refine and_congr (by omega) ⟨fun h j₁ j₂ hj₁z hj₁p hj₂p ↦ ?_,
          fun h u₁ u₂ hu₁z hu₁q hu₂q ↦ ?_⟩
        · have hj₁p' := hσ_val_pref j₁ (by omega) (by omega)
          rw [ite_eq_right_iff.mpr (by intro hlt; omega)] at hj₁p'
          by_cases hj₂lt : j₂.val < n - k
          · have hj₂p' := hσ_val_pref j₂ (by omega) hj₂lt
            rw [ite_eq_right_iff.mpr (by intro hlt; omega)] at hj₂p'
            have hle := h ⟨j₁.val - 1, by omega⟩ ⟨j₂.val - 1, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            dsimp at hle; omega
          · have hj₂s := hσ_val_suf j₂ (by omega)
            have := hτ_ge2 ⟨j₁.val - 1, by omega⟩ (by dsimp; omega); omega
        · have hj₁ := hσ_val_pref ⟨u₁.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hj₂ := hσ_val_pref ⟨u₂.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          rw [ite_eq_right_iff.mpr (by intro hlt; dsimp at hlt; omega)] at hj₁
          rw [ite_eq_right_iff.mpr (by intro hlt; dsimp at hlt; omega)] at hj₂
          have hle := h ⟨u₁.val + 1, by omega⟩ ⟨u₂.val + 1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          have heq1 : (⟨(⟨u₁.val + 1, by omega⟩ : Fin n).val - 1,
            by dsimp; omega⟩ : Fin (n - k - 1)) = u₁ := Fin.ext rfl
          have heq2 : (⟨(⟨u₂.val + 1, by omega⟩ : Fin n).val - 1,
            by dsimp; omega⟩ : Fin (n - k - 1)) = u₂ := Fin.ext rfl
          rw [heq1] at hj₁; rw [heq2] at hj₂; omega
    ext p; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hp
      have hp_bnd := (propSitesA (by omega : 1 ≤ n) hσA p).mp hp
      rw [hzσ] at hp_bnd
      by_cases hple : p ≤ n - k
      · left; exact ⟨p - 1, (hmem_pref (p - 1) (by omega)).mpr
          (by rwa [Nat.sub_add_cancel (by omega)]), by omega⟩
      · right; omega
    · rintro (⟨q, hq, rfl⟩ | ⟨hp1, hp2⟩)
      · have hq_le := (propSitesA (by omega : 1 ≤ n - k - 1) hτB.1 q).mp hq
        exact (hmem_pref q hq_le.2.1).mp hq
      · rw [propSitesA (by omega : 1 ≤ n) hσA p, hzσ]
        refine ⟨by omega, hp2, fun j₁ j₂ hj₁z _ hj₂p ↦ ?_⟩
        have hj₂s := hσ_val_suf j₂ (by omega)
        by_cases hj₁lt : j₁.val < n - k
        · have hj₁p := hσ_val_pref j₁ (by omega) hj₁lt
          rw [ite_eq_right_iff.mpr (by intro hlt; omega)] at hj₁p
          have := hτ_ge2 ⟨j₁.val - 1, by omega⟩ (by dsimp; omega); omega
        · have hj₁s := hσ_val_suf j₁ (by omega); omega
  have hdisj : Disjoint ((sites τ).image (· + 1)) (Finset.Icc (n - k + 1) n) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp1
    have hq_le := (propSitesA (by omega : 1 ≤ n - k - 1) hτB.1 q).mp hq
    rw [Finset.mem_Icc] at hp2; omega
  have hscard : (sites σ).card = (sites τ).card + k := by
    rw [hsites, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Icc]
    omega
  have hones : onesCount σ' = k := by
    rw [onesCount_def]
    have heq : (Finset.univ.filter fun j : Fin (n - 1) ↦ (σ' j).val = 1) =
        Finset.univ.filter fun j : Fin (n - 1) ↦ n - k - 1 ≤ j.val := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj; by_contra hlt
        let j' : Fin (n - k - 1) := ⟨j.val, by omega⟩
        have hje := hpref j'
        have hjeq : (⟨j'.val, by omega⟩ : Fin (n - 1)) = j := Fin.ext rfl
        rw [hjeq] at hje
        exact hτA.2.2 (mem_vals.mpr ⟨j', by omega⟩)
      · exact hsuf j
    rw [heq, card_filter_ge (n - 1) (n - k - 1) (by omega)]; omega
  have h22 : IsCase22 hn hz2 hzn σ := by
    rw [isCase22_iff, unpushPred_pushCast]
    have h1 := hsuf ⟨n - 2, by omega⟩ (by dsimp; omega)
    have hz_lt : z - 1 < n - k - 1 := by omega
    have hz_eq := hpref ⟨z - 1, hz_lt⟩
    have hz_gt := hτ_ge2 ⟨z - 1, hz_lt⟩ le_rfl
    have heqz : (⟨(⟨z - 1, hz_lt⟩ : Fin (n - k - 1)).val, by omega⟩ : Fin (n - 1)) =
        ⟨z - 1, by omega⟩ := Fin.ext rfl
    rw [heqz] at hz_eq
    exact ⟨mem_vals.mpr ⟨⟨n - 2, by omega⟩, h1⟩, by omega, h1⟩
  exact ⟨h010, h102, hσB, hzσ, hsites, hdisj, hscard, hones, h22⟩

private def case22Tau {n : ℕ} (hn : 1 ≤ n) (σ : InversionSeq n) :
    InversionSeq (n - onesCount (unpushPred hn σ) - 1) :=
  fun i ↦ ⟨(unpushPred hn σ ⟨i.val, by omega⟩).val,
    (unpushPred hn σ ⟨i.val, by omega⟩).isLt⟩

private def case22Extend {n k : ℕ} (h3 : 3 ≤ n - k - 1) (τ : InversionSeq (n - k - 1)) :
    InversionSeq (n - 1) :=
  fun j ↦ if h : j.val < n - k - 1 then ⟨(τ ⟨j.val, h⟩).val, (τ ⟨j.val, h⟩).isLt⟩
    else ⟨1, by have : j.val ≥ n - k - 1 := Nat.le_of_not_lt h; omega⟩

private theorem case22Extend_pref {n k : ℕ} (h3 : 3 ≤ n - k - 1)
    (τ : InversionSeq (n - k - 1)) (i : Fin (n - k - 1)) :
    (case22Extend h3 τ ⟨i.val, by omega⟩).val = (τ i).val := by
  dsimp [case22Extend]; split_ifs with hlt
  · rfl
  · exact absurd i.isLt hlt

private theorem case22Extend_suf {n k : ℕ} (h3 : 3 ≤ n - k - 1) (τ : InversionSeq (n - k - 1))
    (j : Fin (n - 1)) (hj : n - k - 1 ≤ j.val) :
    (case22Extend h3 τ j).val = 1 := by
  dsimp [case22Extend]; split_ifs with hlt
  · omega
  · rfl

private theorem case22_forward_props {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    {σ : InversionSeq n} (hmem : σ ∈ nonConstNoOneZerosSitesFinset n z s)
    (h22 : IsCase22 hn hz2 hzn σ) :
    let hn1 : 1 ≤ n := by omega
    let σ' := unpushPred hn1 σ
    let k := onesCount σ'
    1 ≤ k ∧ z ≤ n - k - 1 ∧ 3 ≤ n - k - 1 ∧
      (∀ j : Fin (n - 1), j.val < n - k - 1 → (σ' j).val ≠ 1) ∧
      (∀ j : Fin (n - 1), n - k - 1 ≤ j.val → (σ' j).val = 1) ∧
      case22Tau hn1 σ ∈ nonConstNoOneZerosSitesFinset (n - k - 1) (z - 1) (s - k) ∧
      k ≤ min (n - 1) s := by
  have hx := mem_nonConstNoOneZerosSitesFinset.mp hmem
  have hA := (isAvoid010102NoOne_iff σ).mp hx.1.1
  let σ' := unpushPred (by omega : 1 ≤ n) σ
  have hσ'010 : Avoids σ' pat010 := unpushPred_avoids (by omega) hA.2.2 hA.1
  have hσ'102 : Avoids σ' pat102 := unpushPred_avoids (by omega) hA.2.2 hA.2.1
  obtain ⟨_, hz_gt, hn_eq1⟩ := (isCase22_iff hn hz2 hzn σ).mp h22
  let S1 : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ (σ' j).val = 1
  have hne : S1.Nonempty := ⟨⟨n - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn_eq1⟩⟩
  let m := S1.min' hne
  have hm_mem : (σ' m).val = 1 := (Finset.mem_filter.mp (S1.min'_mem hne)).2
  have hm_gt : z - 1 < m.val := by
    by_contra hle
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt
    · have : m = ⟨z - 1, by omega⟩ := Fin.ext heq
      dsimp only [σ'] at hm_mem; rw [this] at hm_mem; omega
    · have h0m := (val_unpushPred_eq_zero_iff (by omega) hx.1.1 hx.2.1 m).mpr hlt
      dsimp only [σ'] at hm_mem; omega
  have hm_le : m.val ≤ n - 2 := by
    have := S1.min'_le ⟨n - 2, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn_eq1⟩)
    change m.val ≤ n - 2 at this; exact this
  have hS1_eq : S1 = Finset.univ.filter fun j : Fin (n - 1) ↦ m.val ≤ j.val := by
    ext j; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj; exact Finset.min'_le S1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · intro hj
      rcases eq_or_lt_of_le hj with heq | hlt1
      · have : j = m := Fin.ext heq.symm; rw [this]; exact hm_mem
      · rcases eq_or_lt_of_le (by omega : j.val ≤ n - 2) with heq2 | hlt2
        · have : j = ⟨n - 2, by omega⟩ := Fin.ext heq2; rw [this]; exact hn_eq1
        · exact prop010_ones hσ'010 hlt1 hlt2 hm_mem hn_eq1
  have hk_eq : onesCount σ' = n - 1 - m.val := by
    rw [onesCount_def]
    change S1.card = n - 1 - m.val
    rw [hS1_eq, card_filter_ge (n - 1) m.val (by omega)]
  have hm_eq : m.val = n - onesCount σ' - 1 := by omega
  have hk1 : 1 ≤ onesCount σ' := by omega
  have hznk : z ≤ n - onesCount σ' - 1 := by omega
  have hz3 : 3 ≤ z := by
    have hle := val_le_coe σ' ⟨z - 1, by omega⟩
    change (σ' ⟨z - 1, by omega⟩).val ≤ z - 1 at hle
    dsimp only [σ'] at hz_gt; omega
  have h3nk : 3 ≤ n - onesCount σ' - 1 := by omega
  have hpref_ne1 : ∀ j : Fin (n - 1), j.val < n - onesCount σ' - 1 → (σ' j).val ≠ 1 :=
    fun j hj h1 ↦ by
      have hmem1 : j ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
      rw [hS1_eq, Finset.mem_filter] at hmem1
      have := hmem1.2; omega
  have hsuf_eq1 : ∀ j : Fin (n - 1), n - onesCount σ' - 1 ≤ j.val → (σ' j).val = 1 :=
    fun j hj ↦ by
      have hmem2 : j ∈ Finset.univ.filter fun u : Fin (n - 1) ↦ m.val ≤ u.val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
      rw [← hS1_eq, Finset.mem_filter] at hmem2
      exact hmem2.2
  let τ := case22Tau (by omega : 1 ≤ n) σ
  have hτ_val : ∀ i : Fin (n - onesCount σ' - 1),
      (τ i).val = (σ' ⟨i.val, by omega⟩).val := fun _ ↦ rfl
  have hτ010 : Avoids τ pat010 := by
    rw [avoids_iff, hasOccurrence_pat010_iff]; rintro ⟨a, b, c, hab, hbc, hac, hba⟩
    exact hσ'010 ((hasOccurrence_pat010_iff σ').mpr ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩,
      ⟨c.val, by omega⟩, hab, hbc, hac, hba⟩)
  have hτ102 : Avoids τ pat102 := by
    rw [avoids_iff, hasOccurrence_pat102_iff]; rintro ⟨a, b, c, hab, hbc, hba, hac⟩
    exact hσ'102 ((hasOccurrence_pat102_iff σ').mpr ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩,
      ⟨c.val, by omega⟩, hab, hbc, hba, hac⟩)
  have hτ1 : 1 ∉ vals τ := by
    intro hm; obtain ⟨i, hi⟩ := mem_vals.mp hm
    exact hpref_ne1 ⟨i.val, by omega⟩ i.isLt hi
  have hτA : IsAvoid010102NoOne τ := (isAvoid010102NoOne_iff τ).mpr ⟨hτ010, hτ102, hτ1⟩
  have hzeros_τ : (zeros τ).card = z - 1 := by
    have heq :
        zeros τ = Finset.univ.filter fun i : Fin (n - onesCount σ' - 1) ↦ i.val < z - 1 := by
      ext i; simp only [mem_zeros, Finset.mem_filter, Finset.mem_univ, true_and]
      exact val_unpushPred_eq_zero_iff (by omega) hx.1.1 hx.2.1 ⟨i.val, by omega⟩
    rw [heq, card_filter_lt _ _ (by omega)]
  have hlt_τ : (zeros τ).card < n - onesCount σ' - 1 := by rw [hzeros_τ]; omega
  have hτB : IsNonConstNoOne τ := ⟨hτA, hlt_τ⟩
  have hcomm := case22_common_props hn hz2 hzn hk1 hznk hτB hzeros_τ
    (fun i ↦ (hτ_val i).symm) hsuf_eq1
  rw [pushCast_unpushPred (by omega) hA.2.2] at hcomm
  have hs_eq : (sites τ).card = s - onesCount σ' := by
    have := hcomm.2.2.2.2.2.2.1; rw [hx.2.2] at this; omega
  have hk_min : onesCount σ' ≤ min (n - 1) s := by
    have := hcomm.2.2.2.2.2.2.1; rw [hx.2.2] at this
    exact le_min (by omega) (by omega)
  exact ⟨hk1, hznk, h3nk, hpref_ne1, hsuf_eq1,
    mem_nonConstNoOneZerosSitesFinset.mpr ⟨hτB, hzeros_τ, hs_eq⟩, hk_min⟩

private theorem sigma_eq_case22 {n z s : ℕ}
    {k₁ k₂ : {k : ℕ // 1 ≤ k ∧ k ≤ min (n - 1) s}} (hk : k₁ = k₂)
    {τ₁ : {τ : InversionSeq (n - k₁.1 - 1) //
      τ ∈ nonConstNoOneZerosSitesFinset (n - k₁.1 - 1) (z - 1) (s - k₁.1)}}
    {τ₂ : {τ : InversionSeq (n - k₂.1 - 1) //
      τ ∈ nonConstNoOneZerosSitesFinset (n - k₂.1 - 1) (z - 1) (s - k₂.1)}}
    (hτ : ∀ i : Fin (n - k₂.1 - 1),
      (τ₁.1 ⟨i.val, by rw [hk]; exact i.isLt⟩).val = (τ₂.1 i).val) :
    (⟨k₁, τ₁⟩ : Σ k : {k : ℕ // 1 ≤ k ∧ k ≤ min (n - 1) s},
      {τ : InversionSeq (n - k.1 - 1) //
        τ ∈ nonConstNoOneZerosSitesFinset (n - k.1 - 1) (z - 1) (s - k.1)}) =
      ⟨k₂, τ₂⟩ := by
  cases hk; congr 1; ext i; exact hτ i

private theorem onesCount_case22Extend {n z k : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z)
    (hzn : z ≤ n - 1) (hk1 : 1 ≤ k) (hznk : z ≤ n - k - 1)
    {τ : InversionSeq (n - k - 1)} (hτB : IsNonConstNoOne τ) (hzτ : (zeros τ).card = z - 1)
    (h3 : 3 ≤ n - k - 1) :
    onesCount (case22Extend h3 τ) = k :=
  (case22_common_props hn hz2 hzn hk1 hznk hτB hzτ (case22Extend_pref h3 τ)
    (case22Extend_suf h3 τ)).2.2.2.2.2.2.2.1

/-- Case 2.2 bijection (`main.tex:434, 448`). -/
def case22Equiv {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    {σ : InversionSeq n // σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase22 hn hz2 hzn σ} ≃
      Σ k : {k : ℕ // 1 ≤ k ∧ k ≤ min (n - 1) s},
        {τ : InversionSeq (n - k.1 - 1) //
          τ ∈ nonConstNoOneZerosSitesFinset (n - k.1 - 1) (z - 1) (s - k.1)} where
  toFun x :=
    have hp := case22_forward_props hn hz2 hzn x.2.1 x.2.2
    ⟨⟨onesCount (unpushPred (by omega) x.1), hp.1, hp.2.2.2.2.2.2⟩,
      ⟨case22Tau (by omega) x.1, hp.2.2.2.2.2.1⟩⟩
  invFun y :=
    let k := y.1.1
    let τ := y.2.1
    have hy := mem_nonConstNoOneZerosSitesFinset.mp y.2.2
    have h3 : 3 ≤ n - k - 1 := (bounds_of_isNonConstNoOne hy.1).1
    have hznk : z ≤ n - k - 1 := by
      have : (zeros τ).card < n - k - 1 := hy.1.2; rw [hy.2.1] at this; omega
    let σ' := case22Extend h3 τ
    have hpref := case22Extend_pref h3 τ
    have hsuf := case22Extend_suf h3 τ
    have hcomm := case22_common_props hn hz2 hzn y.1.2.1 hznk hy.1 hy.2.1 hpref hsuf
    ⟨pushCast (by omega) σ',
      mem_nonConstNoOneZerosSitesFinset.mpr ⟨hcomm.2.2.1, hcomm.2.2.2.1,
        by rw [hcomm.2.2.2.2.2.2.1, hy.2.2]; have := y.1.2.2; omega⟩,
      hcomm.2.2.2.2.2.2.2.2⟩
  left_inv x := by
    have hx := mem_nonConstNoOneZerosSitesFinset.mp x.2.1
    have hA := (isAvoid010102NoOne_iff x.1).mp hx.1.1
    have hp := case22_forward_props hn hz2 hzn x.2.1 x.2.2
    refine Subtype.ext ?_
    change pushCast (by omega) (case22Extend hp.2.2.1 (case22Tau (by omega) x.1)) = x.1
    have hσ' : case22Extend hp.2.2.1 (case22Tau (by omega) x.1) = unpushPred (by omega) x.1 := by
      ext j; dsimp [case22Extend, case22Tau]
      split_ifs with hlt
      · rfl
      · exact (hp.2.2.2.2.1 j (by omega)).symm
    rw [hσ', pushCast_unpushPred (by omega) hA.2.2]
  right_inv y := by
    rcases y with ⟨⟨k, hk⟩, ⟨τ, hτ⟩⟩
    have hy := mem_nonConstNoOneZerosSitesFinset.mp hτ
    have h3 : 3 ≤ n - k - 1 := (bounds_of_isNonConstNoOne hy.1).1
    have hznk : z ≤ n - k - 1 := by
      have : (zeros τ).card < n - k - 1 := hy.1.2; rw [hy.2.1] at this; omega
    refine sigma_eq_case22 (Subtype.ext ?_) fun i ↦ ?_
    · dsimp only
      rw [unpushPred_pushCast, onesCount_case22Extend hn hz2 hzn hk.1 hznk hy.1 hy.2.1 h3]
    · dsimp only [case22Tau]
      have h_eq := unpushPred_pushCast (by omega : 1 ≤ n) (case22Extend h3 τ)
      have h_idx : (unpushPred (by omega : 1 ≤ n) (pushCast (by omega : 1 ≤ n)
          (case22Extend h3 τ)) ⟨i.val, by omega⟩).val =
          (case22Extend h3 τ ⟨i.val, by omega⟩).val :=
        congrArg (fun s : InversionSeq (n - 1) ↦ (s ⟨i.val, by omega⟩).val) h_eq
      exact h_idx.trans (case22Extend_pref h3 τ i)

/-- Cardinality of Case 2.2 (`∑_{k ≥ 1} \mathfrak b_{n-k-1, z-1, s-k}`). -/
theorem card_case22 {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    Fintype.card {σ : InversionSeq n //
      σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase22 hn hz2 hzn σ} =
      ∑ k ∈ Finset.Icc 1 (min (n - 1) s), bCardTriple (n - k - 1) (z - 1) (s - k) := by
  let eIcc : (Σ k : {k : ℕ // 1 ≤ k ∧ k ≤ min (n - 1) s},
      {τ : InversionSeq (n - k.1 - 1) //
        τ ∈ nonConstNoOneZerosSitesFinset (n - k.1 - 1) (z - 1) (s - k.1)}) ≃
      Σ k : Finset.Icc 1 (min (n - 1) s),
      {τ : InversionSeq (n - k.1 - 1) //
        τ ∈ nonConstNoOneZerosSitesFinset (n - k.1 - 1) (z - 1) (s - k.1)} :=
    { toFun := fun x ↦ ⟨⟨x.1.1, Finset.mem_Icc.mpr x.1.2⟩, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1, Finset.mem_Icc.mp y.1.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr ((case22Equiv hn hz2 hzn).trans eIcc), Fintype.card_sigma,
    Finset.sum_coe_sort (Finset.Icc 1 (min (n - 1) s))
      (fun k : ℕ ↦ Fintype.card {τ : InversionSeq (n - k - 1) //
        τ ∈ nonConstNoOneZerosSitesFinset (n - k - 1) (z - 1) (s - k)})]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bCardTriple_def, ← Fintype.card_coe]

end CaseBijections

end Papers.arxiv_2411_05726
