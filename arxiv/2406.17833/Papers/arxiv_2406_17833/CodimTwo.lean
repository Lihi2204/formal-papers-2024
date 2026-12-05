module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Dhar, "Classification of Certain
   Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy", arXiv:2406.17833,
   https://arxiv.org/abs/2406.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17833.Normalizers
public import Papers.arxiv_2406_17833.ActionRanks
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Codimension-2 Upper-Triangular Regular Subalgebras: Enumeration and Counts

This module defines the five families of codimension-2 upper-triangular standard regular
subalgebras of $\mathfrak{sl}(n, \mathbb C)$ together with their maximal nilpotent subalgebras,
proves the complete enumeration and cardinality formulas (including the total $2n^2 - 3n - 1$ for
$n \ge 2$), and separates the $P$, $M$, and $N$ families up to $\mathrm{SL}(n, \mathbb C)$-
conjugacy via nilpotent dimension.

## Main declarations

* `idxCast2`, `idxSucc2`: index embeddings `Fin (n - 2) → Fin (n - 1)`.
* `algP`, `algM`, `pairsN`, `nilpN`, `algN`, `pairsNR`, `nilpNR`, `algNR`, `pairsNC`, `nilpNC`,
  `algNC`: the five codimension-2 standard regular subalgebra families and their nilpotent parts.
* `isStdRegular_codim_two_iff`, `finsetP`, `finsetM`, `finsetN_diag`, `finsetNR`, `finsetNC`,
  `finsetN`, `finsetCodimTwo`, `card_finsetCodimTwo`: complete enumeration and exact counts
  (Theorem `subalgebras of 2 dimension less`).
* `not_isSLConjugate_algP_algM`, `not_isSLConjugate_algP_algN`, `not_isSLConjugate_algP_algNR`,
  `not_isSLConjugate_algP_algNC`, `not_isSLConjugate_algM_algN`, `not_isSLConjugate_algM_algNR`,
  `not_isSLConjugate_algM_algNC`: cross-family non-conjugacy via `nilpotentDim`.

## Source correspondence

Corresponds to Theorem `subalgebras of 2 dimension less` (Section 4.2) of `arXiv:2406.17833`. The
conjugacy classification within each family is proved in `CodimTwoClass`.

## Formalization notes

In Theorem `subalgebras of 2 dimension less`, the display for $M_{ij}$ adds "$i < j$" while the
accompanying count and proof give $(n - 1)^2$ (all pairs $(i, j)$); the proof also writes
$2(n - 1)$ instead of $2(n - 2)$ for the $N_{R_i}, N_{C_i}$ families while the theorem statement
and total $2n^2 - 3n - 1$ use $2(n - 2)$. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-! ### Part A: Index embeddings and codimension-2 standard regular families -/

/-- Embed `i : Fin (n - 2)` into `Fin (n - 1)` as `i`. -/
def idxCast2 {n : ℕ} (i : Fin (n - 2)) : Fin (n - 1) :=
  ⟨i.1, by omega⟩

/-- Embed `i : Fin (n - 2)` into `Fin (n - 1)` as `i + 1`. -/
def idxSucc2 {n : ℕ} (i : Fin (n - 2)) : Fin (n - 1) :=
  ⟨i.1 + 1, by omega⟩

@[simp]
lemma idxCast2_val {n : ℕ} (i : Fin (n - 2)) : (idxCast2 i).val = i.val := by rfl

@[simp]
lemma idxSucc2_val {n : ℕ} (i : Fin (n - 2)) : (idxSucc2 i).val = i.val + 1 := by rfl

lemma idxCast2_lt_idxSucc2 {n : ℕ} (i : Fin (n - 2)) : idxCast2 i < idxSucc2 i := by
  simp [Fin.lt_def]

lemma idxCast2_injective {n : ℕ} : Function.Injective (@idxCast2 n) := fun _ _ h ↦
  Fin.ext (by simpa using congrArg Fin.val h)

lemma idxSucc2_injective {n : ℕ} : Function.Injective (@idxSucc2 n) := fun a b h ↦ by
  have hval : a.val + 1 = b.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

lemma idxSucc_idxCast2 {n : ℕ} (i : Fin (n - 2)) :
    idxSucc (idxCast2 i) = idxCast (idxSucc2 i) := by
  ext; simp

private lemma idxCast_idxCast2_lt_idxSucc_idxSucc2 {n : ℕ} (i : Fin (n - 2)) :
    idxCast (idxCast2 i) < idxSucc (idxSucc2 i) := by
  simp only [Fin.lt_def, idxCast_val, idxSucc_val, idxCast2_val, idxSucc2_val]; omega

private lemma pair_ne_of_val_ne {n : ℕ} {a b c d : Fin n} (h : a.val ≠ c.val ∨ b.val ≠ d.val) :
    (a, b) ≠ (c, d) := by
  intro heq
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact h.elim (fun h1 ↦ h1 rfl) (fun h2 ↦ h2 rfl)

private lemma pair_ne_of_gap_ne {n : ℕ} {a b c d : Fin n}
    (h : b.val - a.val ≠ d.val - c.val) : (a, b) ≠ (c, d) := by
  intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h rfl

/-- Standard regular subalgebra $P_{ij} = \mathrm{span}(E \cup (H \setminus \{H_i, H_j\}))$. -/
def algP {n : ℕ} (i j : Fin (n - 1)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (upperPairs n) (isTransClosed_upperPairs n) (Finset.univ \ {i, j})

lemma algP_def {n : ℕ} (i j : Fin (n - 1)) :
    algP i j = mkStdRegular (upperPairs n) (isTransClosed_upperPairs n) (Finset.univ \ {i, j}) := by
  rfl

lemma mem_algP_iff {n : ℕ} {i j : Fin (n - 1)} {X : sl (Fin n) ℂ} :
    X ∈ algP i j ↔ X ∈ upperSL n ∧ corootCoord X i = 0 ∧ corootCoord X j = 0 := by
  rw [algP, mem_mkStdRegular_iff]
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
    not_not]
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3 i (Or.inl rfl), h3 j (Or.inr rfl)⟩
  · rintro ⟨h1, hi, hj⟩
    refine ⟨h1, fun _ hp hnot ↦ absurd hp hnot, fun k hk ↦ ?_⟩
    rcases hk with rfl | rfl
    · exact hi
    · exact hj

lemma algP_le_upperSL {n : ℕ} (i j : Fin (n - 1)) : algP i j ≤ upperSL n :=
  fun _ hX ↦ (mem_algP_iff.mp hX).1

lemma finrank_algP {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) :
    Module.finrank ℂ (algP i j) + 2 = Module.finrank ℂ (upperSL n) := by
  rw [algP, finrank_mkStdRegular _ (Finset.Subset.refl _) _ _, card_upperPairs, finrank_upperSL]
  have hsub : ({i, j} : Finset (Fin (n - 1))) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : (Finset.univ \ ({i, j} : Finset (Fin (n - 1)))).card = (n - 1) - 2 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_fin, Finset.card_pair hij]
  have h2 : 2 ≤ n - 1 := by
    have hc : ({i, j} : Finset (Fin (n - 1))).card ≤ Finset.univ.card := Finset.card_le_univ _
    rw [Finset.card_pair hij, Finset.card_fin] at hc; exact hc
  omega

lemma nilpotentDim_algP {n : ℕ} (i j : Fin (n - 1)) :
    nilpotentDim (algP i j) = n * (n - 1) / 2 := by
  rw [algP, nilpotentDim_mkStdRegular _ (Finset.Subset.refl _) _ _, card_upperPairs]

/-- Standard regular subalgebra
$M_{ij} = \mathrm{span}((E \setminus \{E_{i,i+1}\}) \cup (H \setminus \{H_j\}))$. -/
def algM {n : ℕ} (i j : Fin (n - 1)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (pairsWithoutE i) (isTransClosed_pairsWithoutE i) (Finset.univ.erase j)

lemma algM_def {n : ℕ} (i j : Fin (n - 1)) :
    algM i j =
      mkStdRegular (pairsWithoutE i) (isTransClosed_pairsWithoutE i) (Finset.univ.erase j) := by
  rfl

lemma mem_algM_iff {n : ℕ} {i j : Fin (n - 1)} {X : sl (Fin n) ℂ} :
    X ∈ algM i j ↔
      X ∈ upperSL n ∧ X.val (idxCast i) (idxSucc i) = 0 ∧ corootCoord X j = 0 := by
  rw [algM, mem_mkStdRegular_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2 (idxCast i, idxSucc i) (mem_upperPairs_iff.mpr (idxCast_lt_idxSucc i)) (by simp),
      h3 j (by simp)⟩
  · rintro ⟨h1, hE, hH⟩
    refine ⟨h1, fun p hp hnot ↦ ?_, fun k hk ↦ ?_⟩
    · have hpeq : p = (idxCast i, idxSucc i) := by
        by_contra hne
        exact hnot (mem_pairsWithoutE_iff.mpr ⟨hne, mem_upperPairs_iff.mp hp⟩)
      rw [hpeq]; exact hE
    · have hkj : k = j := by
        by_contra hne; exact hk (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
      rw [hkj]; exact hH

lemma algM_le_upperSL {n : ℕ} (i j : Fin (n - 1)) : algM i j ≤ upperSL n :=
  fun _ hX ↦ (mem_algM_iff.mp hX).1

lemma finrank_algM {n : ℕ} (i j : Fin (n - 1)) :
    Module.finrank ℂ (algM i j) + 2 = Module.finrank ℂ (upperSL n) := by
  rw [algM, finrank_mkStdRegular _ (pairsWithoutE_subset_upperPairs i) _ _, finrank_upperSL]
  have hE := card_pairsWithoutE_add_one i
  have hH : (Finset.univ.erase j).card + 1 = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have hj : j.val < n - 1 := j.isLt; omega
  omega

lemma nilpotentDim_algM {n : ℕ} (i j : Fin (n - 1)) :
    nilpotentDim (algM i j) = n * (n - 1) / 2 - 1 := by
  rw [algM, nilpotentDim_mkStdRegular _ (pairsWithoutE_subset_upperPairs i) _ _, card_pairsWithoutE]

/-- Strictly upper-triangular pairs with two superdiagonal entries `(i, i + 1)` and `(j, j + 1)`
removed. -/
def pairsN {n : ℕ} (i j : Fin (n - 1)) : Finset (Fin n × Fin n) :=
  upperPairs n \ {(idxCast i, idxSucc i), (idxCast j, idxSucc j)}

lemma pairsN_def {n : ℕ} (i j : Fin (n - 1)) :
    pairsN i j = upperPairs n \ {(idxCast i, idxSucc i), (idxCast j, idxSucc j)} := by rfl

@[simp]
lemma mem_pairsN_iff {n : ℕ} {i j : Fin (n - 1)} {p : Fin n × Fin n} :
    p ∈ pairsN i j ↔ p.1 < p.2 ∧ p ≠ (idxCast i, idxSucc i) ∧ p ≠ (idxCast j, idxSucc j) := by
  simp [pairsN, not_or]

lemma pairsN_subset_upperPairs {n : ℕ} (i j : Fin (n - 1)) : pairsN i j ⊆ upperPairs n :=
  Finset.sdiff_subset

lemma isTransClosed_pairsN {n : ℕ} (i j : Fin (n - 1)) : IsTransClosed (pairsN i j) := by
  rw [isTransClosed_def]
  intro a k b hak hkb
  rw [mem_pairsN_iff] at hak hkb ⊢
  have h1 : a.val < k.val := hak.1
  have h2 : k.val < b.val := hkb.1
  refine ⟨lt_trans hak.1 hkb.1,
    pair_ne_of_gap_ne (by simp; omega), pair_ne_of_gap_ne (by simp; omega)⟩

lemma card_pairsN_add_two {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) :
    (pairsN i j).card + 2 = n * (n - 1) / 2 := by
  have hsub : ({(idxCast i, idxSucc i), (idxCast j, idxSucc j)} : Finset (Fin n × Fin n)) ⊆
      upperPairs n := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [idxCast_lt_idxSucc]
  have hne : (idxCast i, idxSucc i) ≠ (idxCast j, idxSucc j) := fun h ↦
    hij (idxCast_injective (Prod.mk.inj h).1)
  have hle : 2 ≤ (upperPairs n).card := by
    have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
  rw [pairsN, Finset.card_sdiff_of_subset hsub, Finset.card_pair hne, card_upperPairs]
  rw [card_upperPairs] at hle; omega

lemma card_pairsN {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) :
    (pairsN i j).card = n * (n - 1) / 2 - 2 := by
  have h := card_pairsN_add_two hij; omega

/-- Purely nilpotent codimension-2 subalgebra
$\mathcal{N}_{ij} = \mathrm{span}(E \setminus \{E_{i,i+1}, E_{j,j+1}\})$. -/
def nilpN {n : ℕ} (i j : Fin (n - 1)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (pairsN i j) (isTransClosed_pairsN i j) ∅

lemma nilpN_def {n : ℕ} (i j : Fin (n - 1)) :
    nilpN i j = mkStdRegular (pairsN i j) (isTransClosed_pairsN i j) ∅ := by rfl

lemma mem_nilpN_iff {n : ℕ} {i j : Fin (n - 1)} {X : sl (Fin n) ℂ} :
    X ∈ nilpN i j ↔
      X ∈ strictlyUpperSL n ∧
        X.val (idxCast i) (idxSucc i) = 0 ∧ X.val (idxCast j) (idxSucc j) = 0 := by
  rw [nilpN, mem_mkStdRegular_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hsu : X ∈ strictlyUpperSL n := by
      rw [strictlyUpperSL_eq_mkStdRegular, mem_mkStdRegular_iff]
      exact ⟨h1, fun _ hp hnot ↦ absurd hp hnot, h3⟩
    exact ⟨hsu,
      h2 (idxCast i, idxSucc i) (mem_upperPairs_iff.mpr (idxCast_lt_idxSucc i)) (by simp),
      h2 (idxCast j, idxSucc j) (mem_upperPairs_iff.mpr (idxCast_lt_idxSucc j)) (by simp)⟩
  · rintro ⟨hsu, hi, hj⟩
    rw [strictlyUpperSL_eq_mkStdRegular, mem_mkStdRegular_iff] at hsu
    refine ⟨hsu.1, fun p hp hnot ↦ ?_, hsu.2.2⟩
    by_cases hp1 : p = (idxCast i, idxSucc i)
    · rw [hp1]; exact hi
    · by_cases hp2 : p = (idxCast j, idxSucc j)
      · rw [hp2]; exact hj
      · exact absurd (mem_pairsN_iff.mpr ⟨mem_upperPairs_iff.mp hp, hp1, hp2⟩) hnot

lemma finrank_nilpN {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) :
    Module.finrank ℂ (nilpN i j) = n * (n - 1) / 2 - 2 := by
  rw [nilpN, finrank_mkStdRegular _ (pairsN_subset_upperPairs i j) _ ∅,
    Finset.card_empty, add_zero, card_pairsN hij]

lemma nilpotentDim_nilpN {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) :
    nilpotentDim (nilpN i j) = n * (n - 1) / 2 - 2 := by
  rw [nilpN, nilpotentDim_mkStdRegular _ (pairsN_subset_upperPairs i j) _ ∅, card_pairsN hij]

/-- Standard regular subalgebra
$N_{ij} = \mathrm{span}((E \setminus \{E_{i,i+1}, E_{j,j+1}\}) \cup H)$. -/
def algN {n : ℕ} (i j : Fin (n - 1)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (pairsN i j) (isTransClosed_pairsN i j) Finset.univ

lemma algN_def {n : ℕ} (i j : Fin (n - 1)) :
    algN i j = mkStdRegular (pairsN i j) (isTransClosed_pairsN i j) Finset.univ := by rfl

lemma mem_algN_iff {n : ℕ} {i j : Fin (n - 1)} {X : sl (Fin n) ℂ} :
    X ∈ algN i j ↔
      X ∈ upperSL n ∧ X.val (idxCast i) (idxSucc i) = 0 ∧ X.val (idxCast j) (idxSucc j) = 0 := by
  rw [algN, mem_mkStdRegular_iff]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1,
      h2 (idxCast i, idxSucc i) (mem_upperPairs_iff.mpr (idxCast_lt_idxSucc i)) (by simp),
      h2 (idxCast j, idxSucc j) (mem_upperPairs_iff.mpr (idxCast_lt_idxSucc j)) (by simp)⟩
  · rintro ⟨h1, hi, hj⟩
    refine ⟨h1, fun p hp hnot ↦ ?_, fun k hk ↦ absurd (Finset.mem_univ k) hk⟩
    by_cases hp1 : p = (idxCast i, idxSucc i)
    · rw [hp1]; exact hi
    · by_cases hp2 : p = (idxCast j, idxSucc j)
      · rw [hp2]; exact hj
      · exact absurd (mem_pairsN_iff.mpr ⟨mem_upperPairs_iff.mp hp, hp1, hp2⟩) hnot

lemma algN_le_upperSL {n : ℕ} (i j : Fin (n - 1)) : algN i j ≤ upperSL n :=
  fun _ hX ↦ (mem_algN_iff.mp hX).1

lemma finrank_algN {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) :
    Module.finrank ℂ (algN i j) + 2 = Module.finrank ℂ (upperSL n) := by
  rw [algN, finrank_mkStdRegular _ (pairsN_subset_upperPairs i j) _ _, Finset.card_fin,
    finrank_upperSL]
  have h := card_pairsN_add_two hij; omega

lemma nilpotentPart_algN {n : ℕ} (i j : Fin (n - 1)) : nilpotentPart (algN i j) = nilpN i j :=
  nilpotentPart_mkStdRegular (pairsN i j) (isTransClosed_pairsN i j) Finset.univ

lemma nilpotentDim_algN {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) :
    nilpotentDim (algN i j) = n * (n - 1) / 2 - 2 := by
  rw [algN, nilpotentDim_mkStdRegular _ (pairsN_subset_upperPairs i j) _ _, card_pairsN hij]

/-- Strictly upper-triangular pairs with `(i, i + 1)` and `(i, i + 2)` removed (row-pair). -/
def pairsNR {n : ℕ} (i : Fin (n - 2)) : Finset (Fin n × Fin n) :=
  upperPairs n \
    {(idxCast (idxCast2 i), idxSucc (idxCast2 i)), (idxCast (idxCast2 i), idxSucc (idxSucc2 i))}

lemma pairsNR_def {n : ℕ} (i : Fin (n - 2)) :
    pairsNR i = upperPairs n \
      {(idxCast (idxCast2 i), idxSucc (idxCast2 i)),
        (idxCast (idxCast2 i), idxSucc (idxSucc2 i))} := by rfl

@[simp]
lemma mem_pairsNR_iff {n : ℕ} {i : Fin (n - 2)} {p : Fin n × Fin n} :
    p ∈ pairsNR i ↔
      p.1 < p.2 ∧
        p ≠ (idxCast (idxCast2 i), idxSucc (idxCast2 i)) ∧
        p ≠ (idxCast (idxCast2 i), idxSucc (idxSucc2 i)) := by
  simp [pairsNR, not_or]

lemma pairsNR_subset_upperPairs {n : ℕ} (i : Fin (n - 2)) : pairsNR i ⊆ upperPairs n :=
  Finset.sdiff_subset

lemma isTransClosed_pairsNR {n : ℕ} (i : Fin (n - 2)) : IsTransClosed (pairsNR i) := by
  rw [isTransClosed_def]
  intro a k b hak hkb
  rw [mem_pairsNR_iff] at hak hkb ⊢
  have h1 : a.val < k.val := hak.1
  have h2 : k.val < b.val := hkb.1
  refine ⟨lt_trans hak.1 hkb.1, pair_ne_of_gap_ne (by simp; omega), fun heq ↦ ?_⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  apply hak.2.1
  exact Prod.ext rfl (Fin.ext (by simp at h1 h2 ⊢; omega))

lemma card_pairsNR_add_two {n : ℕ} (i : Fin (n - 2)) :
    (pairsNR i).card + 2 = n * (n - 1) / 2 := by
  have hsub :
      ({(idxCast (idxCast2 i), idxSucc (idxCast2 i)),
        (idxCast (idxCast2 i), idxSucc (idxSucc2 i))} : Finset (Fin n × Fin n)) ⊆
        upperPairs n := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mem_upperPairs_iff.mpr (idxCast_lt_idxSucc _)
    · exact mem_upperPairs_iff.mpr (idxCast_idxCast2_lt_idxSucc_idxSucc2 i)
  have hne : (idxCast (idxCast2 i), idxSucc (idxCast2 i)) ≠
      (idxCast (idxCast2 i), idxSucc (idxSucc2 i)) :=
    pair_ne_of_val_ne (Or.inr (by simp))
  have hle : 2 ≤ (upperPairs n).card := by
    have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
  rw [pairsNR, Finset.card_sdiff_of_subset hsub, Finset.card_pair hne, card_upperPairs]
  rw [card_upperPairs] at hle; omega

lemma card_pairsNR {n : ℕ} (i : Fin (n - 2)) : (pairsNR i).card = n * (n - 1) / 2 - 2 := by
  have h := card_pairsNR_add_two i; omega

/-- Purely nilpotent codimension-2 subalgebra
$\mathcal{N}_{R_i} = \mathrm{span}(E \setminus \{E_{i,i+1}, E_{i,i+2}\})$. -/
def nilpNR {n : ℕ} (i : Fin (n - 2)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (pairsNR i) (isTransClosed_pairsNR i) ∅

lemma nilpNR_def {n : ℕ} (i : Fin (n - 2)) :
    nilpNR i = mkStdRegular (pairsNR i) (isTransClosed_pairsNR i) ∅ := by rfl

lemma mem_nilpNR_iff {n : ℕ} {i : Fin (n - 2)} {X : sl (Fin n) ℂ} :
    X ∈ nilpNR i ↔
      X ∈ strictlyUpperSL n ∧
        X.val (idxCast (idxCast2 i)) (idxSucc (idxCast2 i)) = 0 ∧
        X.val (idxCast (idxCast2 i)) (idxSucc (idxSucc2 i)) = 0 := by
  rw [nilpNR, mem_mkStdRegular_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hsu : X ∈ strictlyUpperSL n := by
      rw [strictlyUpperSL_eq_mkStdRegular, mem_mkStdRegular_iff]
      exact ⟨h1, fun _ hp hnot ↦ absurd hp hnot, h3⟩
    exact ⟨hsu,
      h2 (idxCast (idxCast2 i), idxSucc (idxCast2 i))
        (mem_upperPairs_iff.mpr (idxCast_lt_idxSucc _)) (by simp),
      h2 (idxCast (idxCast2 i), idxSucc (idxSucc2 i))
        (mem_upperPairs_iff.mpr (idxCast_idxCast2_lt_idxSucc_idxSucc2 i)) (by simp)⟩
  · rintro ⟨hsu, h1, h2⟩
    rw [strictlyUpperSL_eq_mkStdRegular, mem_mkStdRegular_iff] at hsu
    refine ⟨hsu.1, fun p hp hnot ↦ ?_, hsu.2.2⟩
    by_cases hp1 : p = (idxCast (idxCast2 i), idxSucc (idxCast2 i))
    · rw [hp1]; exact h1
    · by_cases hp2 : p = (idxCast (idxCast2 i), idxSucc (idxSucc2 i))
      · rw [hp2]; exact h2
      · exact absurd (mem_pairsNR_iff.mpr ⟨mem_upperPairs_iff.mp hp, hp1, hp2⟩) hnot

lemma finrank_nilpNR {n : ℕ} (i : Fin (n - 2)) :
    Module.finrank ℂ (nilpNR i) = n * (n - 1) / 2 - 2 := by
  rw [nilpNR, finrank_mkStdRegular _ (pairsNR_subset_upperPairs i) _ ∅,
    Finset.card_empty, add_zero, card_pairsNR]

lemma nilpotentDim_nilpNR {n : ℕ} (i : Fin (n - 2)) :
    nilpotentDim (nilpNR i) = n * (n - 1) / 2 - 2 := by
  rw [nilpNR, nilpotentDim_mkStdRegular _ (pairsNR_subset_upperPairs i) _ ∅, card_pairsNR]

/-- Standard regular subalgebra
$N_{R_i} = \mathrm{span}((E \setminus \{E_{i,i+1}, E_{i,i+2}\}) \cup H)$. -/
def algNR {n : ℕ} (i : Fin (n - 2)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (pairsNR i) (isTransClosed_pairsNR i) Finset.univ

lemma algNR_def {n : ℕ} (i : Fin (n - 2)) :
    algNR i = mkStdRegular (pairsNR i) (isTransClosed_pairsNR i) Finset.univ := by rfl

lemma mem_algNR_iff {n : ℕ} {i : Fin (n - 2)} {X : sl (Fin n) ℂ} :
    X ∈ algNR i ↔
      X ∈ upperSL n ∧
        X.val (idxCast (idxCast2 i)) (idxSucc (idxCast2 i)) = 0 ∧
        X.val (idxCast (idxCast2 i)) (idxSucc (idxSucc2 i)) = 0 := by
  rw [algNR, mem_mkStdRegular_iff]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1,
      h2 (idxCast (idxCast2 i), idxSucc (idxCast2 i))
        (mem_upperPairs_iff.mpr (idxCast_lt_idxSucc _)) (by simp),
      h2 (idxCast (idxCast2 i), idxSucc (idxSucc2 i))
        (mem_upperPairs_iff.mpr (idxCast_idxCast2_lt_idxSucc_idxSucc2 i)) (by simp)⟩
  · rintro ⟨h1, ha, hb⟩
    refine ⟨h1, fun p hp hnot ↦ ?_, fun k hk ↦ absurd (Finset.mem_univ k) hk⟩
    by_cases hp1 : p = (idxCast (idxCast2 i), idxSucc (idxCast2 i))
    · rw [hp1]; exact ha
    · by_cases hp2 : p = (idxCast (idxCast2 i), idxSucc (idxSucc2 i))
      · rw [hp2]; exact hb
      · exact absurd (mem_pairsNR_iff.mpr ⟨mem_upperPairs_iff.mp hp, hp1, hp2⟩) hnot

lemma algNR_le_upperSL {n : ℕ} (i : Fin (n - 2)) : algNR i ≤ upperSL n :=
  fun _ hX ↦ (mem_algNR_iff.mp hX).1

lemma finrank_algNR {n : ℕ} (i : Fin (n - 2)) :
    Module.finrank ℂ (algNR i) + 2 = Module.finrank ℂ (upperSL n) := by
  rw [algNR, finrank_mkStdRegular _ (pairsNR_subset_upperPairs i) _ _, Finset.card_fin,
    finrank_upperSL]
  have h := card_pairsNR_add_two i; omega

lemma nilpotentPart_algNR {n : ℕ} (i : Fin (n - 2)) : nilpotentPart (algNR i) = nilpNR i :=
  nilpotentPart_mkStdRegular (pairsNR i) (isTransClosed_pairsNR i) Finset.univ

lemma nilpotentDim_algNR {n : ℕ} (i : Fin (n - 2)) :
    nilpotentDim (algNR i) = n * (n - 1) / 2 - 2 := by
  rw [algNR, nilpotentDim_mkStdRegular _ (pairsNR_subset_upperPairs i) _ _, card_pairsNR]

/-- Strictly upper-triangular pairs with `(i, i + 2)` and `(i + 1, i + 2)` removed (column-pair). -/
def pairsNC {n : ℕ} (i : Fin (n - 2)) : Finset (Fin n × Fin n) :=
  upperPairs n \
    {(idxCast (idxCast2 i), idxSucc (idxSucc2 i)), (idxCast (idxSucc2 i), idxSucc (idxSucc2 i))}

lemma pairsNC_def {n : ℕ} (i : Fin (n - 2)) :
    pairsNC i = upperPairs n \
      {(idxCast (idxCast2 i), idxSucc (idxSucc2 i)),
        (idxCast (idxSucc2 i), idxSucc (idxSucc2 i))} := by rfl

@[simp]
lemma mem_pairsNC_iff {n : ℕ} {i : Fin (n - 2)} {p : Fin n × Fin n} :
    p ∈ pairsNC i ↔
      p.1 < p.2 ∧
        p ≠ (idxCast (idxCast2 i), idxSucc (idxSucc2 i)) ∧
        p ≠ (idxCast (idxSucc2 i), idxSucc (idxSucc2 i)) := by
  simp [pairsNC, not_or]

lemma pairsNC_subset_upperPairs {n : ℕ} (i : Fin (n - 2)) : pairsNC i ⊆ upperPairs n :=
  Finset.sdiff_subset

lemma isTransClosed_pairsNC {n : ℕ} (i : Fin (n - 2)) : IsTransClosed (pairsNC i) := by
  rw [isTransClosed_def]
  intro a k b hak hkb
  rw [mem_pairsNC_iff] at hak hkb ⊢
  have h1 : a.val < k.val := hak.1
  have h2 : k.val < b.val := hkb.1
  refine ⟨lt_trans hak.1 hkb.1, fun heq ↦ ?_, pair_ne_of_gap_ne (by simp; omega)⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  apply hkb.2.2
  exact Prod.ext (Fin.ext (by simp at h1 h2 ⊢; omega)) rfl

lemma card_pairsNC_add_two {n : ℕ} (i : Fin (n - 2)) :
    (pairsNC i).card + 2 = n * (n - 1) / 2 := by
  have hsub :
      ({(idxCast (idxCast2 i), idxSucc (idxSucc2 i)),
        (idxCast (idxSucc2 i), idxSucc (idxSucc2 i))} : Finset (Fin n × Fin n)) ⊆
        upperPairs n := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mem_upperPairs_iff.mpr (idxCast_idxCast2_lt_idxSucc_idxSucc2 i)
    · exact mem_upperPairs_iff.mpr (idxCast_lt_idxSucc _)
  have hne : (idxCast (idxCast2 i), idxSucc (idxSucc2 i)) ≠
      (idxCast (idxSucc2 i), idxSucc (idxSucc2 i)) :=
    pair_ne_of_val_ne (Or.inl (by simp))
  have hle : 2 ≤ (upperPairs n).card := by
    have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
  rw [pairsNC, Finset.card_sdiff_of_subset hsub, Finset.card_pair hne, card_upperPairs]
  rw [card_upperPairs] at hle; omega

lemma card_pairsNC {n : ℕ} (i : Fin (n - 2)) : (pairsNC i).card = n * (n - 1) / 2 - 2 := by
  have h := card_pairsNC_add_two i; omega

/-- Purely nilpotent codimension-2 subalgebra
$\mathcal{N}_{C_i} = \mathrm{span}(E \setminus \{E_{i,i+2}, E_{i+1,i+2}\})$. -/
def nilpNC {n : ℕ} (i : Fin (n - 2)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (pairsNC i) (isTransClosed_pairsNC i) ∅

lemma nilpNC_def {n : ℕ} (i : Fin (n - 2)) :
    nilpNC i = mkStdRegular (pairsNC i) (isTransClosed_pairsNC i) ∅ := by rfl

lemma mem_nilpNC_iff {n : ℕ} {i : Fin (n - 2)} {X : sl (Fin n) ℂ} :
    X ∈ nilpNC i ↔
      X ∈ strictlyUpperSL n ∧
        X.val (idxCast (idxCast2 i)) (idxSucc (idxSucc2 i)) = 0 ∧
        X.val (idxCast (idxSucc2 i)) (idxSucc (idxSucc2 i)) = 0 := by
  rw [nilpNC, mem_mkStdRegular_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hsu : X ∈ strictlyUpperSL n := by
      rw [strictlyUpperSL_eq_mkStdRegular, mem_mkStdRegular_iff]
      exact ⟨h1, fun _ hp hnot ↦ absurd hp hnot, h3⟩
    exact ⟨hsu,
      h2 (idxCast (idxCast2 i), idxSucc (idxSucc2 i))
        (mem_upperPairs_iff.mpr (idxCast_idxCast2_lt_idxSucc_idxSucc2 i)) (by simp),
      h2 (idxCast (idxSucc2 i), idxSucc (idxSucc2 i))
        (mem_upperPairs_iff.mpr (idxCast_lt_idxSucc _)) (by simp)⟩
  · rintro ⟨hsu, h1, h2⟩
    rw [strictlyUpperSL_eq_mkStdRegular, mem_mkStdRegular_iff] at hsu
    refine ⟨hsu.1, fun p hp hnot ↦ ?_, hsu.2.2⟩
    by_cases hp1 : p = (idxCast (idxCast2 i), idxSucc (idxSucc2 i))
    · rw [hp1]; exact h1
    · by_cases hp2 : p = (idxCast (idxSucc2 i), idxSucc (idxSucc2 i))
      · rw [hp2]; exact h2
      · exact absurd (mem_pairsNC_iff.mpr ⟨mem_upperPairs_iff.mp hp, hp1, hp2⟩) hnot

lemma finrank_nilpNC {n : ℕ} (i : Fin (n - 2)) :
    Module.finrank ℂ (nilpNC i) = n * (n - 1) / 2 - 2 := by
  rw [nilpNC, finrank_mkStdRegular _ (pairsNC_subset_upperPairs i) _ ∅,
    Finset.card_empty, add_zero, card_pairsNC]

lemma nilpotentDim_nilpNC {n : ℕ} (i : Fin (n - 2)) :
    nilpotentDim (nilpNC i) = n * (n - 1) / 2 - 2 := by
  rw [nilpNC, nilpotentDim_mkStdRegular _ (pairsNC_subset_upperPairs i) _ ∅, card_pairsNC]

/-- Standard regular subalgebra
$N_{C_i} = \mathrm{span}((E \setminus \{E_{i,i+2}, E_{i+1,i+2}\}) \cup H)$. -/
def algNC {n : ℕ} (i : Fin (n - 2)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (pairsNC i) (isTransClosed_pairsNC i) Finset.univ

lemma algNC_def {n : ℕ} (i : Fin (n - 2)) :
    algNC i = mkStdRegular (pairsNC i) (isTransClosed_pairsNC i) Finset.univ := by rfl

lemma mem_algNC_iff {n : ℕ} {i : Fin (n - 2)} {X : sl (Fin n) ℂ} :
    X ∈ algNC i ↔
      X ∈ upperSL n ∧
        X.val (idxCast (idxCast2 i)) (idxSucc (idxSucc2 i)) = 0 ∧
        X.val (idxCast (idxSucc2 i)) (idxSucc (idxSucc2 i)) = 0 := by
  rw [algNC, mem_mkStdRegular_iff]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1,
      h2 (idxCast (idxCast2 i), idxSucc (idxSucc2 i))
        (mem_upperPairs_iff.mpr (idxCast_idxCast2_lt_idxSucc_idxSucc2 i)) (by simp),
      h2 (idxCast (idxSucc2 i), idxSucc (idxSucc2 i))
        (mem_upperPairs_iff.mpr (idxCast_lt_idxSucc _)) (by simp)⟩
  · rintro ⟨h1, ha, hb⟩
    refine ⟨h1, fun p hp hnot ↦ ?_, fun k hk ↦ absurd (Finset.mem_univ k) hk⟩
    by_cases hp1 : p = (idxCast (idxCast2 i), idxSucc (idxSucc2 i))
    · rw [hp1]; exact ha
    · by_cases hp2 : p = (idxCast (idxSucc2 i), idxSucc (idxSucc2 i))
      · rw [hp2]; exact hb
      · exact absurd (mem_pairsNC_iff.mpr ⟨mem_upperPairs_iff.mp hp, hp1, hp2⟩) hnot

lemma algNC_le_upperSL {n : ℕ} (i : Fin (n - 2)) : algNC i ≤ upperSL n :=
  fun _ hX ↦ (mem_algNC_iff.mp hX).1

lemma finrank_algNC {n : ℕ} (i : Fin (n - 2)) :
    Module.finrank ℂ (algNC i) + 2 = Module.finrank ℂ (upperSL n) := by
  rw [algNC, finrank_mkStdRegular _ (pairsNC_subset_upperPairs i) _ _, Finset.card_fin,
    finrank_upperSL]
  have h := card_pairsNC_add_two i; omega

lemma nilpotentPart_algNC {n : ℕ} (i : Fin (n - 2)) : nilpotentPart (algNC i) = nilpNC i :=
  nilpotentPart_mkStdRegular (pairsNC i) (isTransClosed_pairsNC i) Finset.univ

lemma nilpotentDim_algNC {n : ℕ} (i : Fin (n - 2)) :
    nilpotentDim (algNC i) = n * (n - 1) / 2 - 2 := by
  rw [algNC, nilpotentDim_mkStdRegular _ (pairsNC_subset_upperPairs i) _ _, card_pairsNC]

/-! ### Part B: Enumeration and counts (Theorem `subalgebras of 2 dimension less`) -/

private lemma sdiff_eq_sdiff_of_subset {α : Type*} [DecidableEq α] {U A B : Finset α}
    (hA : A ⊆ U) (hB : B ⊆ U) : U \ A = U \ B ↔ A = B := by
  constructor
  · intro h; ext x
    constructor
    · intro hx; by_contra hnot
      have hmem : x ∈ U \ B := Finset.mem_sdiff.mpr ⟨hA hx, hnot⟩
      rw [← h] at hmem; exact (Finset.mem_sdiff.mp hmem).2 hx
    · intro hx; by_contra hnot
      have hmem : x ∈ U \ A := Finset.mem_sdiff.mpr ⟨hB hx, hnot⟩
      rw [h] at hmem; exact (Finset.mem_sdiff.mp hmem).2 hx
  · rintro rfl; rfl

private lemma pair_eq_iff_of_lt {α : Type*} [LinearOrder α] {a b c d : α}
    (hab : a < b) (hcd : c < d) : ({a, b} : Finset α) = {c, d} ↔ a = c ∧ b = d := by
  constructor
  · intro hset
    have ha : a ∈ ({c, d} : Finset α) := by rw [← hset]; simp
    have hb : b ∈ ({c, d} : Finset α) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl
    · rcases hb with hba | rfl
      · exact absurd hba (ne_of_gt hab)
      · exact ⟨rfl, rfl⟩
    · rcases hb with rfl | rfl
      · exact absurd (lt_trans hab hcd) (lt_irrefl _)
      · exact absurd rfl (ne_of_lt hab)
  · rintro ⟨rfl, rfl⟩; rfl

/-- Classification of transitively closed subsets `SE ⊆ upperPairs n` missing exactly two pairs. -/
theorem transClosed_codim_two_nilp {n : ℕ} {SE : Finset (Fin n × Fin n)}
    (hSE : SE ⊆ upperPairs n) (hc : IsTransClosed SE)
    (hcard : (upperPairs n \ SE).card = 2) :
    (∃ i j : Fin (n - 1), i < j ∧ SE = pairsN i j) ∨
      (∃ i : Fin (n - 2), SE = pairsNR i) ∨
      (∃ i : Fin (n - 2), SE = pairsNC i) := by
  obtain ⟨p, q, hpq, hmiss⟩ := Finset.card_eq_two.mp hcard
  have hp_mem : p ∈ upperPairs n \ SE := by rw [hmiss]; simp
  have hq_mem : q ∈ upperPairs n \ SE := by rw [hmiss]; simp
  have hp_lt : p.1 < p.2 := mem_upperPairs_iff.mp (Finset.mem_sdiff.mp hp_mem).1
  have hq_lt : q.1 < q.2 := mem_upperPairs_iff.mp (Finset.mem_sdiff.mp hq_mem).1
  have hp_not : p ∉ SE := (Finset.mem_sdiff.mp hp_mem).2
  have hq_not : q ∉ SE := (Finset.mem_sdiff.mp hq_mem).2
  have hSE_eq : SE = upperPairs n \ {p, q} := by
    rw [← hmiss, Finset.sdiff_sdiff_eq_self hSE]
  have hSE_card : SE.card + 2 = n * (n - 1) / 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hSE
    rw [hcard, card_upperPairs] at h1; omega
  have hp_gap : p.2.val - p.1.val ≤ 2 := by
    have hb := card_le_of_not_mem_transClosed hSE hc hp_lt hp_not; omega
  have hq_gap : q.2.val - q.1.val ≤ 2 := by
    have hb := card_le_of_not_mem_transClosed hSE hc hq_lt hq_not; omega
  have hgap2_case : ∀ {a b : Fin n × Fin n},
      SE = upperPairs n \ {a, b} → a ∉ SE → a.2.val = a.1.val + 2 →
      (∃ i : Fin (n - 2), SE = pairsNR i) ∨ (∃ i : Fin (n - 2), SE = pairsNC i) := by
    intro a b hEq ha_not hgap
    have ha2 : a.2.val < n := a.2.isLt
    let i : Fin (n - 2) := ⟨a.1.val, by omega⟩
    let k : Fin n := idxSucc (idxCast2 i)
    have ha_eq : a = (idxCast (idxCast2 i), idxSucc (idxSucc2 i)) :=
      Prod.ext (Fin.ext (by simp [i])) (Fin.ext (by simp [i]; omega))
    rcases nilpotent_removal_pair hc ha_not k with h1 | h2
    · left; refine ⟨i, ?_⟩
      have h1_miss : (a.1, k) ∈ upperPairs n \ SE :=
        Finset.mem_sdiff.mpr ⟨mem_upperPairs_iff.mpr (by simp [Fin.lt_def, k, i]), h1⟩
      have h1_ab : (a.1, k) ∈ ({a, b} : Finset (Fin n × Fin n)) := by
        rw [hEq] at h1_miss
        by_contra hnot
        exact (Finset.mem_sdiff.mp h1_miss).2
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1_miss).1, hnot⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1_ab
      have hne_a : (a.1, k) ≠ a := pair_ne_of_val_ne (Or.inr (by simp [k, i]; omega))
      have hb_eq : b = (idxCast (idxCast2 i), idxSucc (idxCast2 i)) := by
        rcases h1_ab with h | h
        · exact absurd h hne_a
        · rw [← h]; exact Prod.ext (Fin.ext (by simp [i])) rfl
      rw [hEq, ha_eq, hb_eq, pairsNR, Finset.pair_comm]
    · right; refine ⟨i, ?_⟩
      have h2_miss : (k, a.2) ∈ upperPairs n \ SE :=
        Finset.mem_sdiff.mpr ⟨mem_upperPairs_iff.mpr (by simp [Fin.lt_def, k, i]; omega), h2⟩
      have h2_ab : (k, a.2) ∈ ({a, b} : Finset (Fin n × Fin n)) := by
        rw [hEq] at h2_miss
        by_contra hnot
        exact (Finset.mem_sdiff.mp h2_miss).2
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h2_miss).1, hnot⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2_ab
      have hne_a : (k, a.2) ≠ a := pair_ne_of_val_ne (Or.inl (by simp [k, i]))
      have hb_eq : b = (idxCast (idxSucc2 i), idxSucc (idxSucc2 i)) := by
        rcases h2_ab with h | h
        · exact absurd h hne_a
        · rw [← h]
          exact Prod.ext (Fin.ext (by simp [k, i])) (Fin.ext (by simp [i]; omega))
      rw [hEq, ha_eq, hb_eq, pairsNC]
  by_cases hp2 : p.2.val = p.1.val + 2
  · exact Or.inr (hgap2_case hSE_eq hp_not hp2)
  · by_cases hq2 : q.2.val = q.1.val + 2
    · exact Or.inr (hgap2_case (by rw [hSE_eq, Finset.pair_comm]) hq_not hq2)
    · left
      have hp1 : p.2.val = p.1.val + 1 := by have : p.1.val < p.2.val := hp_lt; omega
      have hq1 : q.2.val = q.1.val + 1 := by have : q.1.val < q.2.val := hq_lt; omega
      have hp2_lt : p.2.val < n := p.2.isLt
      have hq2_lt : q.2.val < n := q.2.isLt
      let i : Fin (n - 1) := ⟨p.1.val, by omega⟩
      let j : Fin (n - 1) := ⟨q.1.val, by omega⟩
      have hpeq : p = (idxCast i, idxSucc i) :=
        Prod.ext (Fin.ext (by simp [i])) (Fin.ext (by simp [i]; omega))
      have hqeq : q = (idxCast j, idxSucc j) :=
        Prod.ext (Fin.ext (by simp [j])) (Fin.ext (by simp [j]; omega))
      have hij : i ≠ j := fun h ↦ hpq (by rw [hpeq, hqeq, h])
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨i, j, hlt, by rw [hSE_eq, hpeq, hqeq, pairsN]⟩
      · exact ⟨j, i, hgt, by rw [hSE_eq, hpeq, hqeq, Finset.pair_comm, pairsN]⟩

/-- Theorem `subalgebras of 2 dimension less` (complete enumeration): a subalgebra `L` is a
codimension-2 standard regular subalgebra of `upperSL n` if and only if `L` belongs to one of the
five families `algP i j` (`i < j`), `algM i j`, `algN i j` (`i < j`), `algNR i`, or `algNC i`. -/
theorem isStdRegular_codim_two_iff {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    (IsStdRegular L ∧ Module.finrank ℂ L + 2 = Module.finrank ℂ (upperSL n)) ↔
      (∃ i j : Fin (n - 1), i < j ∧ L = algP i j) ∨
      (∃ i j : Fin (n - 1), L = algM i j) ∨
      (∃ i j : Fin (n - 1), i < j ∧ L = algN i j) ∨
      (∃ i : Fin (n - 2), L = algNR i) ∨
      (∃ i : Fin (n - 2), L = algNC i) := by
  constructor
  · rintro ⟨hreg, hdim⟩
    obtain ⟨SE, hSE, hc, SH, rfl⟩ := (isStdRegular_def L).mp hreg
    rw [finrank_mkStdRegular SE hSE hc SH, finrank_upperSL] at hdim
    have hE_sum : SE.card + (upperPairs n \ SE).card = n * (n - 1) / 2 := by
      have := Finset.card_sdiff_add_card_eq_card hSE; rw [card_upperPairs] at this; omega
    have hH_sum : SH.card + (Finset.univ \ SH).card = n - 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ SH)
      rw [Finset.card_fin] at this; omega
    set dE := (upperPairs n \ SE).card
    set dH := (Finset.univ \ SH).card
    have hcases : (dE = 0 ∧ dH = 2) ∨ (dE = 1 ∧ dH = 1) ∨ (dE = 2 ∧ dH = 0) := by omega
    rcases hcases with ⟨hE0, hH2⟩ | ⟨hE1, hH1⟩ | ⟨hE2, hH0⟩
    · left
      have hSE_eq : SE = upperPairs n := Finset.Subset.antisymm hSE
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hE0))
      obtain ⟨i, j, hij, hSH_diff⟩ := Finset.card_eq_two.mp hH2
      have hSH_eq : SH = Finset.univ \ {i, j} := by
        rw [← hSH_diff, Finset.sdiff_sdiff_eq_self (Finset.subset_univ SH)]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨i, j, hlt, ?_⟩
        rw [algP_def, mkStdRegular_eq_iff hSE (Finset.Subset.refl _)]
        exact ⟨hSE_eq, hSH_eq⟩
      · refine ⟨j, i, hgt, ?_⟩
        rw [algP_def, mkStdRegular_eq_iff hSE (Finset.Subset.refl _)]
        exact ⟨hSE_eq, by rw [hSH_eq, Finset.pair_comm]⟩
    · right; left
      obtain ⟨p, hp_diff⟩ := Finset.card_eq_one.mp hE1
      obtain ⟨j, hj_diff⟩ := Finset.card_eq_one.mp hH1
      have hp_mem : p ∈ upperPairs n \ SE := by rw [hp_diff]; simp
      have hp_lt : p.1 < p.2 := mem_upperPairs_iff.mp (Finset.mem_sdiff.mp hp_mem).1
      have hp_not : p ∉ SE := (Finset.mem_sdiff.mp hp_mem).2
      have hp_gap : p.2.val - p.1.val ≤ 1 := by
        have hb := card_le_of_not_mem_transClosed hSE hc hp_lt hp_not; omega
      have hp_val : p.2.val = p.1.val + 1 := by have : p.1.val < p.2.val := hp_lt; omega
      have hp2_lt : p.2.val < n := p.2.isLt
      let i : Fin (n - 1) := ⟨p.1.val, by omega⟩
      have hpeq : p = (idxCast i, idxSucc i) :=
        Prod.ext (Fin.ext (by simp [i])) (Fin.ext (by simp [i]; omega))
      have hSE_eq : SE = pairsWithoutE i := by
        have h1 : SE = upperPairs n \ {p} := by
          rw [← hp_diff, Finset.sdiff_sdiff_eq_self hSE]
        rw [h1, hpeq, pairsWithoutE_def, Finset.sdiff_singleton_eq_erase]
      have hSH_eq : SH = Finset.univ.erase j := by
        have h1 : SH = Finset.univ \ {j} := by
          rw [← hj_diff, Finset.sdiff_sdiff_eq_self (Finset.subset_univ SH)]
        rw [h1, Finset.sdiff_singleton_eq_erase]
      refine ⟨i, j, ?_⟩
      rw [algM_def, mkStdRegular_eq_iff hSE (pairsWithoutE_subset_upperPairs i)]
      exact ⟨hSE_eq, hSH_eq⟩
    · right; right
      have hSH_eq : SH = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ SH)
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hH0))
      rcases transClosed_codim_two_nilp hSE hc hE2 with
        ⟨i, j, hij, hSE_eq⟩ | ⟨i, hSE_eq⟩ | ⟨i, hSE_eq⟩
      · left; refine ⟨i, j, hij, ?_⟩
        rw [algN_def, mkStdRegular_eq_iff hSE (pairsN_subset_upperPairs i j)]
        exact ⟨hSE_eq, hSH_eq⟩
      · right; left; refine ⟨i, ?_⟩
        rw [algNR_def, mkStdRegular_eq_iff hSE (pairsNR_subset_upperPairs i)]
        exact ⟨hSE_eq, hSH_eq⟩
      · right; right; refine ⟨i, ?_⟩
        rw [algNC_def, mkStdRegular_eq_iff hSE (pairsNC_subset_upperPairs i)]
        exact ⟨hSE_eq, hSH_eq⟩
  · rintro (⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(isStdRegular_def _).mpr ⟨_, Finset.Subset.refl _, _, _, rfl⟩,
        finrank_algP (ne_of_lt hij)⟩
    · exact ⟨(isStdRegular_def _).mpr ⟨_, pairsWithoutE_subset_upperPairs i, _, _, rfl⟩,
        finrank_algM i j⟩
    · exact ⟨(isStdRegular_def _).mpr ⟨_, pairsN_subset_upperPairs i j, _, _, rfl⟩,
        finrank_algN (ne_of_lt hij)⟩
    · exact ⟨(isStdRegular_def _).mpr ⟨_, pairsNR_subset_upperPairs i, _, _, rfl⟩,
        finrank_algNR i⟩
    · exact ⟨(isStdRegular_def _).mpr ⟨_, pairsNC_subset_upperPairs i, _, _, rfl⟩,
        finrank_algNC i⟩

/-- Exact `Finset` of codimension-2 subalgebras of type $P_{ij}$ ($i < j$). -/
noncomputable def finsetP (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact ((Finset.univ : Finset (Fin (n - 1) × Fin (n - 1))).filter
    fun p ↦ p.1 < p.2).image fun p ↦ algP p.1 p.2

/-- Exact `Finset` of codimension-2 subalgebras of type $M_{ij}$. -/
noncomputable def finsetM (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (Finset.univ : Finset (Fin (n - 1) × Fin (n - 1))).image fun p ↦ algM p.1 p.2

/-- Exact `Finset` of codimension-2 subalgebras of type $N_{ij}$ ($i < j$). -/
noncomputable def finsetN_diag (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact ((Finset.univ : Finset (Fin (n - 1) × Fin (n - 1))).filter
    fun p ↦ p.1 < p.2).image fun p ↦ algN p.1 p.2

/-- Exact `Finset` of codimension-2 subalgebras of type $N_{R_i}$. -/
noncomputable def finsetNR (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (Finset.univ : Finset (Fin (n - 2))).image algNR

/-- Exact `Finset` of codimension-2 subalgebras of type $N_{C_i}$. -/
noncomputable def finsetNC (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact (Finset.univ : Finset (Fin (n - 2))).image algNC

/-- Combined `Finset` of codimension-2 subalgebras missing two root vectors ($N_{ij}$, $N_{R_i}$,
$N_{C_i}$). -/
noncomputable def finsetN (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact finsetN_diag n ∪ finsetNR n ∪ finsetNC n

/-- Complete `Finset` of all codimension-2 standard regular subalgebras of `upperSL n`. -/
noncomputable def finsetCodimTwo (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact finsetP n ∪ finsetM n ∪ finsetN n

lemma mem_finsetP_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetP n ↔ ∃ i j : Fin (n - 1), i < j ∧ L = algP i j := by
  classical
  simp only [finsetP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, h.symm⟩, fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, h.symm⟩⟩

lemma mem_finsetM_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetM n ↔ ∃ i j : Fin (n - 1), L = algM i j := by
  classical
  simp only [finsetM, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨i, j, h⟩ ↦ ⟨i, j, h.symm⟩, fun ⟨i, j, h⟩ ↦ ⟨i, j, h.symm⟩⟩

lemma mem_finsetN_diag_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetN_diag n ↔ ∃ i j : Fin (n - 1), i < j ∧ L = algN i j := by
  classical
  simp only [finsetN_diag, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, h.symm⟩, fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, h.symm⟩⟩

lemma mem_finsetNR_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetNR n ↔ ∃ i : Fin (n - 2), L = algNR i := by
  classical
  simp only [finsetNR, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩

lemma mem_finsetNC_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetNC n ↔ ∃ i : Fin (n - 2), L = algNC i := by
  classical
  simp only [finsetNC, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩

lemma mem_finsetN_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetN n ↔
      (∃ i j : Fin (n - 1), i < j ∧ L = algN i j) ∨
      (∃ i : Fin (n - 2), L = algNR i) ∨
      (∃ i : Fin (n - 2), L = algNC i) := by
  classical
  simp only [finsetN, Finset.mem_union, mem_finsetN_diag_iff, mem_finsetNR_iff, mem_finsetNC_iff,
    or_assoc]

lemma mem_finsetCodimTwo_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetCodimTwo n ↔
      IsStdRegular L ∧ Module.finrank ℂ L + 2 = Module.finrank ℂ (upperSL n) := by
  classical
  rw [isStdRegular_codim_two_iff]
  simp only [finsetCodimTwo, Finset.mem_union, mem_finsetP_iff, mem_finsetM_iff, mem_finsetN_iff,
    or_assoc]

private lemma card_strict_pairs_fin (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).card = m.choose 2 := by
  have h1 := card_upperPairs m
  rw [upperPairs_def] at h1
  rw [h1, Nat.choose_two_right]

lemma card_finsetP (n : ℕ) : (finsetP n).card = (n - 1).choose 2 := by
  classical
  rw [finsetP, Finset.card_image_of_injOn, card_strict_pairs_fin]
  rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl heq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hij hkl
  dsimp only at heq
  rw [algP_def, algP_def, mkStdRegular_eq_iff (Finset.Subset.refl _) (Finset.Subset.refl _)] at heq
  have hpair : ({i, j} : Finset (Fin (n - 1))) = {k, l} :=
    (sdiff_eq_sdiff_of_subset (Finset.subset_univ _) (Finset.subset_univ _)).mp heq.2
  rcases (pair_eq_iff_of_lt hij hkl).mp hpair with ⟨rfl, rfl⟩; rfl

lemma card_finsetM (n : ℕ) : (finsetM n).card = (n - 1) * (n - 1) := by
  classical
  rw [finsetM, Finset.card_image_of_injective]
  · simp [Fintype.card_prod]
  · rintro ⟨i, j⟩ ⟨k, l⟩ heq
    dsimp only at heq
    rw [algM_def, algM_def, mkStdRegular_eq_iff (pairsWithoutE_subset_upperPairs i)
      (pairsWithoutE_subset_upperPairs k)] at heq
    have hi : i = k := by
      have hnot : (idxCast i, idxSucc i) ∉ pairsWithoutE k := by rw [← heq.1]; simp
      by_contra hne
      exact hnot (mem_pairsWithoutE_iff.mpr
        ⟨fun h ↦ hne (idxCast_injective (Prod.mk.inj h).1), idxCast_lt_idxSucc i⟩)
    have hj : j = l := by
      have hnot : j ∉ (Finset.univ.erase l : Finset (Fin (n - 1))) := by rw [← heq.2]; simp
      by_contra hne
      exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    exact Prod.ext hi hj

lemma card_finsetN_diag (n : ℕ) : (finsetN_diag n).card = (n - 1).choose 2 := by
  classical
  rw [finsetN_diag, Finset.card_image_of_injOn, card_strict_pairs_fin]
  rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl heq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hij hkl
  dsimp only at heq
  rw [algN_def, algN_def, mkStdRegular_eq_iff (pairsN_subset_upperPairs i j)
    (pairsN_subset_upperPairs k l)] at heq
  have hsub1 : ({(idxCast i, idxSucc i), (idxCast j, idxSucc j)} : Finset (Fin n × Fin n)) ⊆
      upperPairs n := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [idxCast_lt_idxSucc]
  have hsub2 : ({(idxCast k, idxSucc k), (idxCast l, idxSucc l)} : Finset (Fin n × Fin n)) ⊆
      upperPairs n := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [idxCast_lt_idxSucc]
  have hpair := (sdiff_eq_sdiff_of_subset hsub1 hsub2).mp heq.1
  have hpair_fst : ({i, j} : Finset (Fin (n - 1))) = {k, l} := by
    ext x
    have hx : (idxCast x, idxSucc x) ∈
        ({(idxCast i, idxSucc i), (idxCast j, idxSucc j)} : Finset (Fin n × Fin n)) ↔
      (idxCast x, idxSucc x) ∈
        ({(idxCast k, idxSucc k), (idxCast l, idxSucc l)} : Finset (Fin n × Fin n)) := by
      rw [hpair]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      idxCast_injective.eq_iff, idxSucc_injective.eq_iff, and_self] at hx ⊢
    exact hx
  rcases (pair_eq_iff_of_lt hij hkl).mp hpair_fst with ⟨rfl, rfl⟩; rfl

lemma card_finsetNR (n : ℕ) : (finsetNR n).card = n - 2 := by
  classical
  rw [finsetNR, Finset.card_image_of_injective, Finset.card_fin]
  intro i j heq
  rw [algNR_def, algNR_def, mkStdRegular_eq_iff (pairsNR_subset_upperPairs i)
    (pairsNR_subset_upperPairs j)] at heq
  have hnot : (idxCast (idxCast2 i), idxSucc (idxSucc2 i)) ∉ pairsNR j := by rw [← heq.1]; simp
  by_contra hne
  exact hnot (mem_pairsNR_iff.mpr ⟨idxCast_idxCast2_lt_idxSucc_idxSucc2 i,
    pair_ne_of_gap_ne (by simp; omega),
    pair_ne_of_val_ne (Or.inl (by
      simp only [idxCast_val, idxCast2_val]; exact fun h ↦ hne (Fin.ext h)))⟩)

lemma card_finsetNC (n : ℕ) : (finsetNC n).card = n - 2 := by
  classical
  rw [finsetNC, Finset.card_image_of_injective, Finset.card_fin]
  intro i j heq
  rw [algNC_def, algNC_def, mkStdRegular_eq_iff (pairsNC_subset_upperPairs i)
    (pairsNC_subset_upperPairs j)] at heq
  have hnot : (idxCast (idxCast2 i), idxSucc (idxSucc2 i)) ∉ pairsNC j := by rw [← heq.1]; simp
  by_contra hne
  exact hnot (mem_pairsNC_iff.mpr ⟨idxCast_idxCast2_lt_idxSucc_idxSucc2 i,
    pair_ne_of_val_ne (Or.inl (by
      simp only [idxCast_val, idxCast2_val]; exact fun h ↦ hne (Fin.ext h))),
    pair_ne_of_gap_ne (by simp; omega)⟩)

private lemma pairsN_ne_pairsNR {n : ℕ} (i j : Fin (n - 1)) (k : Fin (n - 2)) :
    pairsN i j ≠ pairsNR k := by
  intro heq
  have hmem : (idxCast (idxCast2 k), idxSucc (idxSucc2 k)) ∈ pairsN i j :=
    mem_pairsN_iff.mpr ⟨idxCast_idxCast2_lt_idxSucc_idxSucc2 k,
      pair_ne_of_gap_ne (by simp; omega), pair_ne_of_gap_ne (by simp; omega)⟩
  rw [heq] at hmem; simp at hmem

private lemma pairsN_ne_pairsNC {n : ℕ} (i j : Fin (n - 1)) (k : Fin (n - 2)) :
    pairsN i j ≠ pairsNC k := by
  intro heq
  have hmem : (idxCast (idxCast2 k), idxSucc (idxSucc2 k)) ∈ pairsN i j :=
    mem_pairsN_iff.mpr ⟨idxCast_idxCast2_lt_idxSucc_idxSucc2 k,
      pair_ne_of_gap_ne (by simp; omega), pair_ne_of_gap_ne (by simp; omega)⟩
  rw [heq] at hmem; simp at hmem

private lemma pairsNR_ne_pairsNC {n : ℕ} (i j : Fin (n - 2)) : pairsNR i ≠ pairsNC j := by
  intro heq
  have hmem : (idxCast (idxSucc2 j), idxSucc (idxSucc2 j)) ∈ pairsNR i := by
    refine mem_pairsNR_iff.mpr ⟨idxCast_lt_idxSucc _, ?_, pair_ne_of_gap_ne (by simp; omega)⟩
    intro h
    have hv1 : j.val + 1 = i.val := by
      simpa using congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
    have hnot : (idxCast (idxCast2 i), idxSucc (idxSucc2 i)) ∉ pairsNC j := by rw [← heq]; simp
    exact hnot (mem_pairsNC_iff.mpr ⟨idxCast_idxCast2_lt_idxSucc_idxSucc2 i,
      pair_ne_of_val_ne (Or.inl (by simp; omega)), pair_ne_of_gap_ne (by simp; omega)⟩)
  rw [heq] at hmem; simp at hmem

lemma card_finsetN (n : ℕ) : (finsetN n).card = (n - 1).choose 2 + 2 * (n - 2) := by
  classical
  have hd1 : Disjoint (finsetN_diag n) (finsetNR n) := by
    rw [Finset.disjoint_left]
    intro L h1 h2
    obtain ⟨i, j, _, rfl⟩ := mem_finsetN_diag_iff.mp h1
    obtain ⟨k, heq⟩ := mem_finsetNR_iff.mp h2
    rw [algN_def, algNR_def, mkStdRegular_eq_iff (pairsN_subset_upperPairs i j)
      (pairsNR_subset_upperPairs k)] at heq
    exact pairsN_ne_pairsNR i j k heq.1
  have hd2 : Disjoint (finsetN_diag n ∪ finsetNR n) (finsetNC n) := by
    rw [Finset.disjoint_left]
    intro L h1 h2
    obtain ⟨k, heq⟩ := mem_finsetNC_iff.mp h2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · obtain ⟨i, j, _, rfl⟩ := mem_finsetN_diag_iff.mp h1a
      rw [algN_def, algNC_def, mkStdRegular_eq_iff (pairsN_subset_upperPairs i j)
        (pairsNC_subset_upperPairs k)] at heq
      exact pairsN_ne_pairsNC i j k heq.1
    · obtain ⟨i, rfl⟩ := mem_finsetNR_iff.mp h1b
      rw [algNR_def, algNC_def, mkStdRegular_eq_iff (pairsNR_subset_upperPairs i)
        (pairsNC_subset_upperPairs k)] at heq
      exact pairsNR_ne_pairsNC i k heq.1
  rw [finsetN, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    card_finsetN_diag, card_finsetNR, card_finsetNC]
  omega

lemma two_mul_card_finsetN {n : ℕ} (hn : 2 ≤ n) :
    2 * (finsetN n).card = n ^ 2 + n - 6 := by
  rw [card_finsetN, Nat.choose_two_right]
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]
  have heven : 2 ∣ (n - 1) * (n - 2) := Nat.even_mul_pred_self (n - 1) |>.two_dvd
  have hmul : 2 * ((n - 1) * (n - 2) / 2) = (n - 1) * (n - 2) := Nat.mul_div_cancel' heven
  have hcalc : (n - 1) * (n - 2) + 4 * (n - 2) + 6 = n ^ 2 + n := by
    zify [hn, show 1 ≤ n by omega]; ring
  omega

/-- Non-conjugacy between `algP` and `algM` via nilpotent dimension. -/
theorem not_isSLConjugate_algP_algM {n : ℕ} {i j k l : Fin (n - 1)} (hij : i ≠ j) :
    ¬IsSLConjugate (algP i j) (algM k l) := by
  intro hconj
  have hdim := hconj.nilpotentDim_eq (algP_le_upperSL i j) (algM_le_upperSL k l)
  rw [nilpotentDim_algP, nilpotentDim_algM] at hdim
  have hlt := card_pairsN_add_two hij; omega

/-- Non-conjugacy between `algP` and `algN` via nilpotent dimension. -/
theorem not_isSLConjugate_algP_algN {n : ℕ} {i j k l : Fin (n - 1)} (hkl : k ≠ l) :
    ¬IsSLConjugate (algP i j) (algN k l) := by
  intro hconj
  have hdim := hconj.nilpotentDim_eq (algP_le_upperSL i j) (algN_le_upperSL k l)
  rw [nilpotentDim_algP, nilpotentDim_algN hkl] at hdim
  have hlt := card_pairsN_add_two hkl; omega

/-- Non-conjugacy between `algP` and `algNR` via nilpotent dimension. -/
theorem not_isSLConjugate_algP_algNR {n : ℕ} (i j : Fin (n - 1)) (k : Fin (n - 2)) :
    ¬IsSLConjugate (algP i j) (algNR k) := by
  intro hconj
  have hdim := hconj.nilpotentDim_eq (algP_le_upperSL i j) (algNR_le_upperSL k)
  rw [nilpotentDim_algP, nilpotentDim_algNR] at hdim
  have hlt := card_pairsNR_add_two k; omega

/-- Non-conjugacy between `algP` and `algNC` via nilpotent dimension. -/
theorem not_isSLConjugate_algP_algNC {n : ℕ} (i j : Fin (n - 1)) (k : Fin (n - 2)) :
    ¬IsSLConjugate (algP i j) (algNC k) := by
  intro hconj
  have hdim := hconj.nilpotentDim_eq (algP_le_upperSL i j) (algNC_le_upperSL k)
  rw [nilpotentDim_algP, nilpotentDim_algNC] at hdim
  have hlt := card_pairsNC_add_two k; omega

/-- Non-conjugacy between `algM` and `algN` via nilpotent dimension. -/
theorem not_isSLConjugate_algM_algN {n : ℕ} {i j k l : Fin (n - 1)} (hkl : k ≠ l) :
    ¬IsSLConjugate (algM i j) (algN k l) := by
  intro hconj
  have hdim := hconj.nilpotentDim_eq (algM_le_upperSL i j) (algN_le_upperSL k l)
  rw [nilpotentDim_algM, nilpotentDim_algN hkl] at hdim
  have hlt := card_pairsN_add_two hkl; omega

/-- Non-conjugacy between `algM` and `algNR` via nilpotent dimension. -/
theorem not_isSLConjugate_algM_algNR {n : ℕ} (i j : Fin (n - 1)) (k : Fin (n - 2)) :
    ¬IsSLConjugate (algM i j) (algNR k) := by
  intro hconj
  have hdim := hconj.nilpotentDim_eq (algM_le_upperSL i j) (algNR_le_upperSL k)
  rw [nilpotentDim_algM, nilpotentDim_algNR] at hdim
  have hlt := card_pairsNR_add_two k; omega

/-- Non-conjugacy between `algM` and `algNC` via nilpotent dimension. -/
theorem not_isSLConjugate_algM_algNC {n : ℕ} (i j : Fin (n - 1)) (k : Fin (n - 2)) :
    ¬IsSLConjugate (algM i j) (algNC k) := by
  intro hconj
  have hdim := hconj.nilpotentDim_eq (algM_le_upperSL i j) (algNC_le_upperSL k)
  rw [nilpotentDim_algM, nilpotentDim_algNC] at hdim
  have hlt := card_pairsNC_add_two k; omega

lemma disjoint_finsetP_finsetM (n : ℕ) : Disjoint (finsetP n) (finsetM n) := by
  rw [Finset.disjoint_left]
  intro L h1 h2
  obtain ⟨i, j, hij, rfl⟩ := mem_finsetP_iff.mp h1
  obtain ⟨k, l, heq⟩ := mem_finsetM_iff.mp h2
  exact not_isSLConjugate_algP_algM (ne_of_lt hij) (by rw [← heq]; exact IsSLConjugate.refl _)

lemma disjoint_finsetP_finsetN (n : ℕ) : Disjoint (finsetP n) (finsetN n) := by
  rw [Finset.disjoint_left]
  intro L h1 h2
  obtain ⟨i, j, _, rfl⟩ := mem_finsetP_iff.mp h1
  rcases mem_finsetN_iff.mp h2 with ⟨k, l, hkl, heq⟩ | ⟨k, heq⟩ | ⟨k, heq⟩
  · exact not_isSLConjugate_algP_algN (ne_of_lt hkl) (by rw [← heq]; exact IsSLConjugate.refl _)
  · exact not_isSLConjugate_algP_algNR i j k (by rw [← heq]; exact IsSLConjugate.refl _)
  · exact not_isSLConjugate_algP_algNC i j k (by rw [← heq]; exact IsSLConjugate.refl _)

lemma disjoint_finsetM_finsetN (n : ℕ) : Disjoint (finsetM n) (finsetN n) := by
  rw [Finset.disjoint_left]
  intro L h1 h2
  obtain ⟨i, j, rfl⟩ := mem_finsetM_iff.mp h1
  rcases mem_finsetN_iff.mp h2 with ⟨k, l, hkl, heq⟩ | ⟨k, heq⟩ | ⟨k, heq⟩
  · exact not_isSLConjugate_algM_algN (ne_of_lt hkl) (by rw [← heq]; exact IsSLConjugate.refl _)
  · exact not_isSLConjugate_algM_algNR i j k (by rw [← heq]; exact IsSLConjugate.refl _)
  · exact not_isSLConjugate_algM_algNC i j k (by rw [← heq]; exact IsSLConjugate.refl _)

/-- Theorem `subalgebras of 2 dimension less` (total count): for $n \ge 2$, there are exactly
$2n^2 - 3n - 1$ codimension-2 upper-triangular standard regular subalgebras of
$\mathfrak{sl}(n, \mathbb C)$. -/
theorem card_finsetCodimTwo {n : ℕ} (hn : 2 ≤ n) :
    (finsetCodimTwo n).card = 2 * n ^ 2 - 3 * n - 1 := by
  classical
  have hd1 := disjoint_finsetP_finsetM n
  have hd2 : Disjoint (finsetP n ∪ finsetM n) (finsetN n) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_finsetP_finsetN n, disjoint_finsetM_finsetN n⟩
  rw [finsetCodimTwo, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    card_finsetP, card_finsetM, card_finsetN, Nat.choose_two_right]
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]
  have heven : 2 ∣ (n - 1) * (n - 2) := Nat.even_mul_pred_self (n - 1) |>.two_dvd
  have hmul : 2 * ((n - 1) * (n - 2) / 2) = (n - 1) * (n - 2) := Nat.mul_div_cancel' heven
  have hcalc : (n - 1) * (n - 2) + (n - 1) * (n - 1) + 2 * (n - 2) + 3 * n + 1 = 2 * n ^ 2 := by
    zify [hn, show 1 ≤ n by omega]; ring
  omega

end

end Papers.arxiv_2406_17833
