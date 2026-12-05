module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, "A Simple Construction of
   Tournaments with Finite and Uncountable Dichromatic Number", arXiv:2401.00829,
   https://arxiv.org/abs/2401.00829v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Tactic.Linarith

/-!
# Sparse Partitions of Checkerboards

This module formalizes Section 2.1 of Arpan Sadhukhan, *"A Simple Construction of Tournaments with
Finite and Uncountable Dichromatic Number"* (`arXiv:2401.00829`), on `c-sparse` and
`weak-c-sparse` subsets and partitions of `n × m` checkerboards `Fin n × Fin m` under the
row-major lexicographic order `toLex p₁ < toLex p₂`:

- `IsCSparse`, `IsWeakCSparse`: `c-sparse` and `weak-c-sparse` subsets of any grid `α × β`
  equipped with linear orders on `α` and `β`.
- `IsCSparse.preimage_prodMap`: hereditary preservation under deleting rows and columns.
- `card_le_two_mul_sub_one_of_isCSparse`: every `c-sparse` subset of `Fin n × Fin n` (`1 ≤ n`)
  has cardinality at most `2 * n - 1`.
- `card_le_add_sub_one_of_isCSparse`: every `c-sparse` subset of `Fin n × Fin m`
  (`1 ≤ n`, `1 ≤ m`) has cardinality at most `n + m - 1`.
- `sparseBlock`, `isCSparse_sparseBlock`: the explicit `4`-diagonal `c-sparse` blocks
  `D_{2k} ∪ D_{2k+1} ∪ D_{2k-n} ∪ D_{2k-n-1}` for odd `n`.
- `cSparsePartitionNumber`, `cSparsePartitionNumber_self_eq`: the minimum size `σ(G_{n×n})` of a
  `c-sparse` partition of `Fin n × Fin n` (`1 ≤ n`) equals `n / 2 + 1`.
- `card_le_add_two_mul_sub_two_of_isWeakCSparse`: every `weak-c-sparse` subset of `Fin n × Fin m`
  (`1 ≤ n`, `1 ≤ m`) has cardinality at most `n + 2 * m - 2`.

## Source correspondence

- `Tournaments_with_fixed_dichromatic_number.tex`
  (`arXiv:2401.00829`), Section 2.1:
  - `\label{deletion}`: `IsCSparse.preimage_prodMap`.
  - `\label{upper bound}`: `card_le_two_mul_sub_one_of_isCSparse`,
    `ncard_le_two_mul_sub_one_of_isCSparse`.
  - `\label{general upper bound}`: `card_le_add_sub_one_of_isCSparse`,
    `ncard_le_add_sub_one_of_isCSparse`.
  - `\label{lower bound}`: `sparseBlock`, `isCSparse_sparseBlock`.
  - `\label{sparse partition}`: `IsCSparsePartition`, `cSparsePartitionNumber`,
    `cSparsePartitionNumber_self_eq`, `cSparsePartitionNumber_self_eq_sInf_real`.
  - `\label{upper bound weak-c-sparse}`: `card_le_add_two_mul_sub_two_of_isWeakCSparse`,
    `ncard_le_add_two_mul_sub_two_of_isWeakCSparse`.

## Formalization Notes

None.
-/

@[expose] public section

open Function

namespace Papers.arxiv_2401_00829

section Definitions

section WeakDef
variable {α β : Type*} [LinearOrder α]

/-- A subset `S` of a grid `α × β` is `weak-c-sparse` if whenever two cells `(a₁, b), (a₂, b) ∈ S`
share the same second coordinate `b`, no cell `(x, y) ∈ S` with `y ≠ b` has `a₁ < x < a₂`
(equivalently, `a₁ < x < a₂` and `toLex (a₁, b) < toLex (x, y) < toLex (a₂, b)`). -/
def IsWeakCSparse (S : Set (α × β)) : Prop :=
  ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ q ∈ S, p₁.2 = p₂.2 → p₁.1 < q.1 → q.1 < p₂.1 → q.2 = p₁.2

/-- Definitional unfolding of `IsWeakCSparse`. -/
lemma isWeakCSparse_def (S : Set (α × β)) :
    IsWeakCSparse S =
      ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ q ∈ S, p₁.2 = p₂.2 → p₁.1 < q.1 → q.1 < p₂.1 → q.2 = p₁.2 := rfl

@[grind =] theorem isWeakCSparse_iff {S : Set (α × β)} :
    IsWeakCSparse S ↔
      ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ q ∈ S, p₁.2 = p₂.2 → p₁.1 < q.1 → q.1 < p₂.1 → q.2 = p₁.2 := .rfl

/-- Subsets of `weak-c-sparse` sets are `weak-c-sparse`. -/
theorem IsWeakCSparse.mono {S' S : Set (α × β)} (hsub : S' ⊆ S) (hS : IsWeakCSparse S) :
    IsWeakCSparse S' :=
  fun p₁ hp₁ p₂ hp₂ q hq hb h1 h2 ↦ hS p₁ (hsub hp₁) p₂ (hsub hp₂) q (hsub hq) hb h1 h2

end WeakDef

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A subset `S` of a grid `α × β` is `c-sparse` if whenever two cells `(a₁, b), (a₂, b) ∈ S`
share the same second coordinate `b`, no cell `(x, y) ∈ S` with `y ≠ b` lies strictly between
them in the row-major lexicographic order. -/
def IsCSparse (S : Set (α × β)) : Prop :=
  ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ q ∈ S,
    p₁.2 = p₂.2 → toLex p₁ < toLex q → toLex q < toLex p₂ → q.2 = p₁.2

/-- Definitional unfolding of `IsCSparse`. -/
lemma isCSparse_def (S : Set (α × β)) :
    IsCSparse S =
      ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ q ∈ S,
        p₁.2 = p₂.2 → toLex p₁ < toLex q → toLex q < toLex p₂ → q.2 = p₁.2 := rfl

@[grind =] theorem isCSparse_iff {S : Set (α × β)} :
    IsCSparse S ↔
      ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ q ∈ S,
        p₁.2 = p₂.2 → toLex p₁ < toLex q → toLex q < toLex p₂ → q.2 = p₁.2 := .rfl

/-- Contrapositive form matching the source definition of `c-sparse`. -/
theorem isCSparse_iff_not_mem {S : Set (α × β)} :
    IsCSparse S ↔
      ∀ a₁ a₂ : α, ∀ b : β, ∀ x : α, ∀ y : β,
        (a₁, b) ∈ S → (a₂, b) ∈ S → y ≠ b →
        toLex (a₁, b) < toLex (x, y) → toLex (x, y) < toLex (a₂, b) → (x, y) ∉ S := by
  constructor
  · intro h a₁ a₂ b x y h1 h2 hne hlt1 hlt2 hmem
    exact hne (h (a₁, b) h1 (a₂, b) h2 (x, y) hmem rfl hlt1 hlt2)
  · rintro h ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ⟨x, y⟩ hmem hb hlt1 hlt2
    dsimp only at hb hlt1 hlt2 ⊢
    subst hb
    by_contra hne
    exact h a₁ a₂ b₁ x y h1 h2 hne hlt1 hlt2 hmem

/-- Characterization of `IsWeakCSparse` matching the explicit lexicographic-sandwich phrasing. -/
theorem isWeakCSparse_iff_not_mem {S : Set (α × β)} :
    IsWeakCSparse S ↔
      ∀ a₁ a₂ : α, ∀ b : β, ∀ x : α, ∀ y : β,
        (a₁, b) ∈ S → (a₂, b) ∈ S → y ≠ b → a₁ < x → x < a₂ →
        toLex (a₁, b) < toLex (x, y) → toLex (x, y) < toLex (a₂, b) → (x, y) ∉ S := by
  constructor
  · intro h a₁ a₂ b x y h1 h2 hne hlt1 hlt2 _ _ hmem
    exact hne (h (a₁, b) h1 (a₂, b) h2 (x, y) hmem rfl hlt1 hlt2)
  · rintro h ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ⟨x, y⟩ hmem hb hlt1 hlt2
    dsimp only at hb hlt1 hlt2 ⊢
    subst hb
    by_contra hne
    exact h a₁ a₂ b₁ x y h1 h2 hne hlt1 hlt2
      (Prod.Lex.toLex_lt_toLex.mpr (.inl hlt1))
      (Prod.Lex.toLex_lt_toLex.mpr (.inl hlt2)) hmem

/-- Every `c-sparse` set is `weak-c-sparse`. -/
theorem IsCSparse.isWeakCSparse {S : Set (α × β)} (hS : IsCSparse S) : IsWeakCSparse S :=
  fun p₁ hp₁ p₂ hp₂ q hq hb h1 h2 ↦
    hS p₁ hp₁ p₂ hp₂ q hq hb
      (Prod.Lex.toLex_lt_toLex.mpr (.inl h1)) (Prod.Lex.toLex_lt_toLex.mpr (.inl h2))

/-- Subsets of `c-sparse` sets are `c-sparse`. -/
theorem IsCSparse.mono {S' S : Set (α × β)} (hsub : S' ⊆ S) (hS : IsCSparse S) :
    IsCSparse S' :=
  fun p₁ hp₁ p₂ hp₂ q hq hb h1 h2 ↦ hS p₁ (hsub hp₁) p₂ (hsub hp₂) q (hsub hq) hb h1 h2

/-- **Deletion observation**: pulling a `c-sparse` set back along order embeddings of rows and
columns (corresponding to deleting rows and columns while preserving induced order) yields a
`c-sparse` set. -/
theorem IsCSparse.preimage_prodMap {α' β' : Type*} [LinearOrder α'] [LinearOrder β']
    {S : Set (α × β)} (hS : IsCSparse S) (f : α' ↪o α) (g : β' ↪o β) :
    IsCSparse (Prod.map f g ⁻¹' S) := by
  intro p₁ hp₁ p₂ hp₂ q hq hb h1 h2
  rw [Prod.Lex.toLex_lt_toLex] at h1 h2
  have h1' : toLex (Prod.map f g p₁) < toLex (Prod.map f g q) := by
    rw [Prod.Lex.toLex_lt_toLex]
    rcases h1 with hlt | ⟨heq, hlt⟩
    · exact .inl (f.lt_iff_lt.mpr hlt)
    · exact .inr ⟨congrArg f heq, g.lt_iff_lt.mpr hlt⟩
  have h2' : toLex (Prod.map f g q) < toLex (Prod.map f g p₂) := by
    rw [Prod.Lex.toLex_lt_toLex]
    rcases h2 with hlt | ⟨heq, hlt⟩
    · exact .inl (f.lt_iff_lt.mpr hlt)
    · exact .inr ⟨congrArg f heq, g.lt_iff_lt.mpr hlt⟩
  exact g.injective (hS (Prod.map f g p₁) hp₁ (Prod.map f g p₂) hp₂ (Prod.map f g q) hq
    (congrArg g hb) h1' h2')

end Definitions

section UpperBounds

/-- Deleting row `r` and column `c` from `Fin (n + 1) × Fin (m + 1)` via order embeddings. -/
private noncomputable def deleteRowColEmb {n m : ℕ} (r : Fin (n + 1)) (c : Fin (m + 1)) :
    (Fin n ↪o Fin (n + 1)) × (Fin m ↪o Fin (m + 1)) :=
  (Finset.orderEmbOfFin (Finset.univ.erase r) (by simp),
    Finset.orderEmbOfFin (Finset.univ.erase c) (by simp))

private lemma card_preimage_deleteRowCol {n m : ℕ} (S : Finset (Fin (n + 1) × Fin (m + 1)))
    (r : Fin (n + 1)) (c : Fin (m + 1)) :
    let f := (deleteRowColEmb r c).1
    let g := (deleteRowColEmb r c).2
    (S.filter (fun p ↦ p.1 ≠ r ∧ p.2 ≠ c)).card =
      (Finset.univ.filter (fun q : Fin n × Fin m ↦ (f q.1, g q.2) ∈ S)).card := by
  intro f g
  refine Finset.card_bij (fun q _ ↦ (f q.1, g q.2)) ?_ ?_ ?_ |>.symm
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨hq, ?_, ?_⟩
    · exact (Finset.mem_erase.mp (Finset.orderEmbOfFin_mem _ (by simp) q.1)).1
    · exact (Finset.mem_erase.mp (Finset.orderEmbOfFin_mem _ (by simp) q.2)).1
  · intro q₁ _ q₂ _ hEq
    exact Prod.ext (f.injective (Prod.ext_iff.mp hEq).1) (g.injective (Prod.ext_iff.mp hEq).2)
  · intro p hp
    simp only [Finset.mem_filter] at hp
    have hr : p.1 ∈ Set.range f := by
      dsimp only [f, deleteRowColEmb]
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_erase.mpr ⟨hp.2.1, Finset.mem_univ _⟩
    have hc : p.2 ∈ Set.range g := by
      dsimp only [g, deleteRowColEmb]
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_erase.mpr ⟨hp.2.2, Finset.mem_univ _⟩
    obtain ⟨i, hi⟩ := hr
    obtain ⟨j, hj⟩ := hc
    exact ⟨(i, j), by simp [hp.1, hi, hj], Prod.ext hi hj⟩

private lemma exists_other_col_card_le_one {n : ℕ} {S : Finset (Fin (n + 1) × Fin (n + 1))}
    (hcard : S.card = 2 * (n + 1)) {j₀ : Fin (n + 1)}
    (hj₀ : 3 ≤ (S.filter (fun p ↦ p.2 = j₀)).card) :
    ∃ j₁ : Fin (n + 1), j₁ ≠ j₀ ∧ (S.filter (fun p ↦ p.2 = j₁)).card ≤ 1 := by
  by_contra hno
  push Not at hno
  have hsum :
      S.card = ∑ j : Fin (n + 1), (S.filter (fun p ↦ p.2 = j)).card :=
    Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.2
  have hge :
      ∑ j ∈ Finset.univ.erase j₀, (S.filter (fun p ↦ p.2 = j)).card ≥ 2 * n := by
    calc
      ∑ j ∈ Finset.univ.erase j₀, (S.filter (fun p ↦ p.2 = j)).card
        ≥ ∑ _j ∈ Finset.univ.erase j₀, 2 :=
          Finset.sum_le_sum fun j hj ↦ hno j (Finset.mem_erase.mp hj).1
      _ = 2 * n := by simp [mul_comm]
  have hsplit :
      ∑ j : Fin (n + 1), (S.filter (fun p ↦ p.2 = j)).card =
        (S.filter (fun p ↦ p.2 = j₀)).card +
          ∑ j ∈ Finset.univ.erase j₀, (S.filter (fun p ↦ p.2 = j)).card := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  omega

private lemma exists_other_row_card_le_one {n : ℕ} {S : Finset (Fin (n + 1) × Fin (n + 1))}
    (hcard : S.card = 2 * (n + 1)) {i₀ : Fin (n + 1)}
    (hi₀ : 3 ≤ (S.filter (fun p ↦ p.1 = i₀)).card) :
    ∃ i₁ : Fin (n + 1), i₁ ≠ i₀ ∧ (S.filter (fun p ↦ p.1 = i₁)).card ≤ 1 := by
  by_contra hno
  push Not at hno
  have hsum :
      S.card = ∑ i : Fin (n + 1), (S.filter (fun p ↦ p.1 = i)).card :=
    Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.1
  have hge :
      ∑ i ∈ Finset.univ.erase i₀, (S.filter (fun p ↦ p.1 = i)).card ≥ 2 * n := by
    calc
      ∑ i ∈ Finset.univ.erase i₀, (S.filter (fun p ↦ p.1 = i)).card
        ≥ ∑ _i ∈ Finset.univ.erase i₀, 2 :=
          Finset.sum_le_sum fun i hi ↦ hno i (Finset.mem_erase.mp hi).1
      _ = 2 * n := by simp [mul_comm]
  have hsplit :
      ∑ i : Fin (n + 1), (S.filter (fun p ↦ p.1 = i)).card =
        (S.filter (fun p ↦ p.1 = i₀)).card +
          ∑ i ∈ Finset.univ.erase i₀, (S.filter (fun p ↦ p.1 = i)).card := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  omega

private lemma row_or_col_card_le_one_of_min {n : ℕ} {S : Finset (Fin (n + 1) × Fin (n + 1))}
    (hS : IsCSparse (S : Set (Fin (n + 1) × Fin (n + 1))))
    {p₀ : Fin (n + 1) × Fin (n + 1)} (hp₀ : p₀ ∈ S)
    (hmin : ∀ q ∈ S, toLex p₀ ≤ toLex q) :
    (S.filter (fun p ↦ p.1 = p₀.1)).card ≤ 1 ∨ (S.filter (fun p ↦ p.2 = p₀.2)).card ≤ 1 := by
  by_contra hboth
  push Not at hboth
  have hrow : ∃ q₁ ∈ S, q₁.1 = p₀.1 ∧ q₁ ≠ p₀ := by
    have hgt : 1 < (S.filter (fun p ↦ p.1 = p₀.1)).card := hboth.1
    have hp₀_row : p₀ ∈ S.filter (fun p ↦ p.1 = p₀.1) := Finset.mem_filter.mpr ⟨hp₀, rfl⟩
    have hne_sub : ((S.filter (fun p ↦ p.1 = p₀.1)).erase p₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hp₀_row]
      omega
    obtain ⟨q₁, hq₁⟩ := hne_sub
    rw [Finset.mem_erase, Finset.mem_filter] at hq₁
    exact ⟨q₁, hq₁.2.1, hq₁.2.2, hq₁.1⟩
  have hcol : ∃ q₂ ∈ S, q₂.2 = p₀.2 ∧ q₂ ≠ p₀ := by
    have hgt : 1 < (S.filter (fun p ↦ p.2 = p₀.2)).card := hboth.2
    have hp₀_col : p₀ ∈ S.filter (fun p ↦ p.2 = p₀.2) := Finset.mem_filter.mpr ⟨hp₀, rfl⟩
    have hne_sub : ((S.filter (fun p ↦ p.2 = p₀.2)).erase p₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hp₀_col]
      omega
    obtain ⟨q₂, hq₂⟩ := hne_sub
    rw [Finset.mem_erase, Finset.mem_filter] at hq₂
    exact ⟨q₂, hq₂.2.1, hq₂.2.2, hq₂.1⟩
  obtain ⟨q₁, hq₁S, hq₁row, hq₁ne⟩ := hrow
  obtain ⟨q₂, hq₂S, hq₂col, hq₂ne⟩ := hcol
  have hlt1 : toLex p₀ < toLex q₁ :=
    lt_of_le_of_ne (hmin q₁ hq₁S) fun h ↦ hq₁ne (ofLex.injective h).symm
  have hlt2 : toLex p₀ < toLex q₂ :=
    lt_of_le_of_ne (hmin q₂ hq₂S) fun h ↦ hq₂ne (ofLex.injective h).symm
  have hq₁col_ne : q₁.2 ≠ p₀.2 := fun h ↦ hq₁ne (Prod.ext hq₁row h)
  have hq₂row_gt : p₀.1 < q₂.1 := by
    rw [Prod.Lex.toLex_lt_toLex] at hlt2
    rcases hlt2 with hlt | ⟨_, hlt⟩
    · exact hlt
    · exact absurd hq₂col hlt.ne'
  have h12 : toLex q₁ < toLex q₂ := by
    rw [Prod.Lex.toLex_lt_toLex]
    exact .inl (hq₁row ▸ hq₂row_gt)
  exact hq₁col_ne (hS p₀ hp₀ q₂ hq₂S q₁ hq₁S hq₂col.symm hlt1 h12)

/-- **Square checkerboard upper bound**: every `c-sparse` subset of `Fin n × Fin n` (`1 ≤ n`) has
cardinality at most `2 * n - 1`. -/
theorem card_le_two_mul_sub_one_of_isCSparse {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : IsCSparse (S : Set (Fin n × Fin n))) :
    S.card ≤ 2 * n - 1 := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hsub : S.card ≤ Fintype.card (Fin 1 × Fin 1) := Finset.card_le_univ S
      simpa using hsub
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      by_contra hgt
      push Not at hgt
      obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (by omega : 2 * (n + 1) ≤ S.card)
      have hS'sp : IsCSparse (S' : Set (Fin (n + 1) × Fin (n + 1))) :=
        hS.mono (Finset.coe_subset.mpr hS'sub)
      have hS'ne : (S'.image toLex).Nonempty := by
        rw [Finset.image_nonempty, ← Finset.card_pos]
        omega
      let mlex := (S'.image toLex).min' hS'ne
      have hmlex_mem : mlex ∈ S'.image toLex := Finset.min'_mem _ hS'ne
      obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.mem_image.mp hmlex_mem
      have hmin : ∀ q ∈ S', toLex p₀ ≤ toLex q := fun q hq ↦ by
        rw [hp₀_eq]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
      have hreduce :
          ∀ r c : Fin (n + 1),
            (S'.filter (fun p ↦ p.1 = r ∨ p.2 = c)).card ≤ 2 → False := by
        intro r c hdel
        let f := (deleteRowColEmb r c).1
        let g := (deleteRowColEmb r c).2
        let T : Finset (Fin n × Fin n) :=
          Finset.univ.filter (fun q : Fin n × Fin n ↦ (f q.1, g q.2) ∈ S')
        have hTsp : IsCSparse (T : Set (Fin n × Fin n)) := by
          have hpre :
              (T : Set (Fin n × Fin n)) =
                Prod.map f g ⁻¹' (S' : Set (Fin (n + 1) × Fin (n + 1))) := by
            ext q; simp [T, Prod.map]
          rw [hpre]
          exact hS'sp.preimage_prodMap f g
        have hTih := ih hn1 hTsp
        have hTcard :
            T.card = (S'.filter (fun p ↦ p.1 ≠ r ∧ p.2 ≠ c)).card :=
          (card_preimage_deleteRowCol S' r c).symm
        have hpart :
            S'.card =
              (S'.filter (fun p ↦ p.1 ≠ r ∧ p.2 ≠ c)).card +
                (S'.filter (fun p ↦ p.1 = r ∨ p.2 = c)).card := by
          have hsplit :=
            Finset.card_filter_add_card_filter_not (s := S')
              (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≠ r ∧ p.2 ≠ c)
          have hcomp :
              S'.filter (fun p ↦ ¬ (p.1 ≠ r ∧ p.2 ≠ c)) =
                S'.filter (fun p ↦ p.1 = r ∨ p.2 = c) := by
            ext p
            simp only [Finset.mem_filter]
            tauto
          rw [hcomp] at hsplit
          omega
        omega
      have hunion_le :
          ∀ r c : Fin (n + 1),
            (S'.filter (fun p ↦ p.1 = r ∨ p.2 = c)).card ≤
              (S'.filter (fun p ↦ p.1 = r)).card + (S'.filter (fun p ↦ p.2 = c)).card := by
        intro r c
        have hsub_u :
            S'.filter (fun p ↦ p.1 = r ∨ p.2 = c) ⊆
              S'.filter (fun p ↦ p.1 = r) ∪ S'.filter (fun p ↦ p.2 = c) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases hp.2 with h1 | h2
          · exact .inl ⟨hp.1, h1⟩
          · exact .inr ⟨hp.1, h2⟩
        exact (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
      have hunion_le_sub_one :
          (S'.filter (fun p ↦ p.1 = p₀.1 ∨ p.2 = p₀.2)).card ≤
            (S'.filter (fun p ↦ p.1 = p₀.1)).card + (S'.filter (fun p ↦ p.2 = p₀.2)).card - 1 := by
        have hsub_u :
            S'.filter (fun p ↦ p.1 = p₀.1 ∨ p.2 = p₀.2) ⊆
              S'.filter (fun p ↦ p.1 = p₀.1) ∪ S'.filter (fun p ↦ p.2 = p₀.2) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases hp.2 with h1 | h2
          · exact .inl ⟨hp.1, h1⟩
          · exact .inr ⟨hp.1, h2⟩
        have h0 :
            0 < (S'.filter (fun p ↦ p.1 = p₀.1) ∩ S'.filter (fun p ↦ p.2 = p₀.2)).card := by
          rw [Finset.card_pos]
          exact ⟨p₀, Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨hp₀, rfl⟩, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩⟩
        have hunion := Finset.card_union_add_card_inter
          (S'.filter (fun p ↦ p.1 = p₀.1)) (S'.filter (fun p ↦ p.2 = p₀.2))
        have hle := Finset.card_le_card hsub_u
        omega
      rcases row_or_col_card_le_one_of_min hS'sp hp₀ hmin with hrow | hcol
      · by_cases hcol2 : (S'.filter (fun p ↦ p.2 = p₀.2)).card ≤ 2
        · exact hreduce p₀.1 p₀.2 (by omega)
        · obtain ⟨j₁, -, hj₁⟩ :=
            exists_other_col_card_le_one (j₀ := p₀.2) hS'card (by omega)
          have hle1 : (S'.filter (fun p ↦ p.1 = p₀.1 ∨ p.2 = j₁)).card ≤ 2 := by
            have := hunion_le p₀.1 j₁
            omega
          exact hreduce p₀.1 j₁ hle1
      · by_cases hrow2 : (S'.filter (fun p ↦ p.1 = p₀.1)).card ≤ 2
        · exact hreduce p₀.1 p₀.2 (by omega)
        · obtain ⟨i₁, -, hi₁⟩ :=
            exists_other_row_card_le_one (i₀ := p₀.1) hS'card (by omega)
          have hle1 : (S'.filter (fun p ↦ p.1 = i₁ ∨ p.2 = p₀.2)).card ≤ 2 := by
            have := hunion_le i₁ p₀.2
            omega
          exact hreduce i₁ p₀.2 hle1

/-- `Set.ncard` form of `card_le_two_mul_sub_one_of_isCSparse`. -/
theorem ncard_le_two_mul_sub_one_of_isCSparse {n : ℕ} (hn : 1 ≤ n)
    {S : Set (Fin n × Fin n)} (hS : IsCSparse S) : S.ncard ≤ 2 * n - 1 := by
  classical
  have hfin : (S.toFinset : Set (Fin n × Fin n)) = S := Set.coe_toFinset S
  rw [← hfin, Set.ncard_coe_finset]
  exact card_le_two_mul_sub_one_of_isCSparse hn (hfin.symm ▸ hS)

private lemma exists_subset_sum_ge_two_mul {ι : Type*} [Fintype ι]
    (w : ι → ℕ) {n m : ℕ} (hcard : Fintype.card ι = n) (hm : m ≤ n)
    (hsum : ∑ i : ι, w i = n + m) :
    ∃ K : Finset ι, K.card = m ∧ 2 * m ≤ ∑ i ∈ K, w i := by
  classical
  let A : Finset ι := Finset.univ.filter (fun i ↦ 2 ≤ w i)
  by_cases hA : m ≤ A.card
  · obtain ⟨K, hKA, hKcard⟩ := Finset.exists_subset_card_eq hA
    refine ⟨K, hKcard, ?_⟩
    calc
      2 * m = ∑ _i ∈ K, 2 := by simp [hKcard, mul_comm]
      _ ≤ ∑ i ∈ K, w i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp (hKA hi)).2
  · have hB_card : n - m ≤ (Finset.univ \ A).card := by
      have hsub : A ⊆ Finset.univ := Finset.subset_univ A
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard]
      omega
    obtain ⟨Rdel, hRdel_sub, hRdel_card⟩ := Finset.exists_subset_card_eq hB_card
    refine ⟨Finset.univ \ Rdel, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ Rdel), Finset.card_univ, hcard,
        hRdel_card]
      omega
    · have hRdel_sum : ∑ i ∈ Rdel, w i ≤ n - m := by
        calc
          ∑ i ∈ Rdel, w i ≤ ∑ _i ∈ Rdel, 1 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiB := Finset.mem_sdiff.mp (hRdel_sub hi)
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiB
            omega
          _ = n - m := by simp [hRdel_card]
      have hsplit :
          ∑ i ∈ Finset.univ \ Rdel, w i + ∑ i ∈ Rdel, w i = ∑ i : ι, w i :=
        Finset.sum_sdiff (Finset.subset_univ Rdel)
      omega

/-- **General checkerboard upper bound**: every `c-sparse` subset of `Fin n × Fin m`
(`1 ≤ n`, `1 ≤ m`) has cardinality at most `n + m - 1`. -/
theorem card_le_add_sub_one_of_isCSparse {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Finset (Fin n × Fin m)} (hS : IsCSparse (S : Set (Fin n × Fin m))) :
    S.card ≤ n + m - 1 := by
  classical
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · by_contra hgt
    push Not at hgt
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (by omega : n + m ≤ S.card)
    have hS'sp : IsCSparse (S' : Set (Fin n × Fin m)) :=
      hS.mono (Finset.coe_subset.mpr hS'sub)
    let rc : Fin n → ℕ := fun i ↦ (S'.filter (fun p ↦ p.1 = i)).card
    have hrc_sum : ∑ i : Fin n, rc i = n + m := by
      rw [← hS'card]
      exact (Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.1).symm
    obtain ⟨Rkeep, hRkeep_card, hRkeep_sum⟩ :=
      exists_subset_sum_ge_two_mul rc (Fintype.card_fin n) hmn.le hrc_sum
    let f : Fin m ↪o Fin n := Rkeep.orderEmbOfFin hRkeep_card
    let g : Fin m ↪o Fin m := RelEmbedding.refl (· ≤ ·)
    let T : Finset (Fin m × Fin m) := Finset.univ.filter (fun q ↦ (f q.1, g q.2) ∈ S')
    have hTsp : IsCSparse (T : Set (Fin m × Fin m)) := by
      have hpre : (T : Set (Fin m × Fin m)) = Prod.map f g ⁻¹' (S' : Set (Fin n × Fin m)) := by
        ext q; simp [T, Prod.map]
      rw [hpre]
      exact hS'sp.preimage_prodMap f g
    have hTcard : T.card = ∑ i ∈ Rkeep, rc i := by
      have hbij : T.card = (S'.filter (fun p ↦ p.1 ∈ Rkeep)).card := by
        refine Finset.card_bij (fun q _ ↦ (f q.1, g q.2)) ?_ ?_ ?_
        · intro q hq
          rw [Finset.mem_filter] at hq ⊢
          refine ⟨hq.2, ?_⟩
          exact Finset.orderEmbOfFin_mem Rkeep hRkeep_card q.1
        · intro q₁ _ q₂ _ hEq
          exact Prod.ext (f.injective (Prod.ext_iff.mp hEq).1) (g.injective (Prod.ext_iff.mp hEq).2)
        · intro p hp
          rw [Finset.mem_filter] at hp
          have hp_range : p.1 ∈ Set.range f := by
            rw [Finset.range_orderEmbOfFin Rkeep hRkeep_card]
            exact hp.2
          obtain ⟨i, hi⟩ := hp_range
          have hEq_p : (f i, g p.2) = p := Prod.ext hi rfl
          refine ⟨(i, p.2), ?_, hEq_p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
          exact hEq_p.symm ▸ hp.1
      rw [hbij]
      have hfib := Finset.card_eq_sum_card_fiberwise (s := S'.filter (fun p ↦ p.1 ∈ Rkeep))
        (t := Rkeep) (f := Prod.fst) fun p hp ↦ (Finset.mem_filter.mp hp).2
      rw [hfib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      congr 1
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hi⟩, h.2⟩⟩
    have hTih := card_le_two_mul_sub_one_of_isCSparse hm hTsp
    omega
  · simpa [two_mul] using card_le_two_mul_sub_one_of_isCSparse hn hS
  · by_contra hgt
    push Not at hgt
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (by omega : n + m ≤ S.card)
    have hS'sp : IsCSparse (S' : Set (Fin n × Fin m)) :=
      hS.mono (Finset.coe_subset.mpr hS'sub)
    let cc : Fin m → ℕ := fun j ↦ (S'.filter (fun p ↦ p.2 = j)).card
    have hcc_sum : ∑ j : Fin m, cc j = m + n := by
      rw [add_comm, ← hS'card]
      exact (Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.2).symm
    obtain ⟨Ckeep, hCkeep_card, hCkeep_sum⟩ :=
      exists_subset_sum_ge_two_mul cc (Fintype.card_fin m) hnm.le hcc_sum
    let f : Fin n ↪o Fin n := RelEmbedding.refl (· ≤ ·)
    let g : Fin n ↪o Fin m := Ckeep.orderEmbOfFin hCkeep_card
    let T : Finset (Fin n × Fin n) := Finset.univ.filter (fun q ↦ (f q.1, g q.2) ∈ S')
    have hTsp : IsCSparse (T : Set (Fin n × Fin n)) := by
      have hpre : (T : Set (Fin n × Fin n)) = Prod.map f g ⁻¹' (S' : Set (Fin n × Fin m)) := by
        ext q; simp [T, Prod.map]
      rw [hpre]
      exact hS'sp.preimage_prodMap f g
    have hTcard : T.card = ∑ j ∈ Ckeep, cc j := by
      have hbij : T.card = (S'.filter (fun p ↦ p.2 ∈ Ckeep)).card := by
        refine Finset.card_bij (fun q _ ↦ (f q.1, g q.2)) ?_ ?_ ?_
        · intro q hq
          rw [Finset.mem_filter] at hq ⊢
          refine ⟨hq.2, ?_⟩
          exact Finset.orderEmbOfFin_mem Ckeep hCkeep_card q.2
        · intro q₁ _ q₂ _ hEq
          exact Prod.ext (f.injective (Prod.ext_iff.mp hEq).1) (g.injective (Prod.ext_iff.mp hEq).2)
        · intro p hp
          rw [Finset.mem_filter] at hp
          have hp_range : p.2 ∈ Set.range g := by
            rw [Finset.range_orderEmbOfFin Ckeep hCkeep_card]
            exact hp.2
          obtain ⟨j, hj⟩ := hp_range
          have hEq_p : (f p.1, g j) = p := Prod.ext rfl hj
          refine ⟨(p.1, j), ?_, hEq_p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
          exact hEq_p.symm ▸ hp.1
      rw [hbij]
      have hfib := Finset.card_eq_sum_card_fiberwise (s := S'.filter (fun p ↦ p.2 ∈ Ckeep))
        (t := Ckeep) (f := Prod.snd) fun p hp ↦ (Finset.mem_filter.mp hp).2
      rw [hfib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      congr 1
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hj⟩, h.2⟩⟩
    have hTih := card_le_two_mul_sub_one_of_isCSparse hn hTsp
    omega

/-- `Set.ncard` form of `card_le_add_sub_one_of_isCSparse`. -/
theorem ncard_le_add_sub_one_of_isCSparse {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Set (Fin n × Fin m)} (hS : IsCSparse S) : S.ncard ≤ n + m - 1 := by
  classical
  have hfin : (S.toFinset : Set (Fin n × Fin m)) = S := Set.coe_toFinset S
  rw [← hfin, Set.ncard_coe_finset]
  exact card_le_add_sub_one_of_isCSparse hn hm (hfin.symm ▸ hS)

end UpperBounds

section SparsePartition

/-- The `i`-th diagonal `D_i = {(x, y) ∈ Fin n × Fin n | x - y = i}` of the `n × n` checkerboard.
-/
def diagSet (n : ℕ) (d : ℤ) : Set (Fin n × Fin n) :=
  {p | (p.1 : ℤ) - (p.2 : ℤ) = d}

/-- Definitional unfolding of `diagSet`. -/
lemma diagSet_def (n : ℕ) (d : ℤ) : diagSet n d = {p | (p.1 : ℤ) - (p.2 : ℤ) = d} := rfl

@[simp, grind =] theorem mem_diagSet_iff {n : ℕ} {d : ℤ} {p : Fin n × Fin n} :
    p ∈ diagSet n d ↔ (p.1 : ℤ) - (p.2 : ℤ) = d := .rfl

/-- The explicit `4`-diagonal block `S_{2k} = D_{2k} ∪ D_{2k+1} ∪ D_{2k-n} ∪ D_{2k-n-1}` used in
the optimal `c-sparse` partition of `Fin n × Fin n` for odd `n`. -/
def sparseBlock (n k : ℕ) : Set (Fin n × Fin n) :=
  diagSet n (2 * k : ℤ) ∪ diagSet n (2 * k + 1 : ℤ) ∪
    diagSet n (2 * k - n : ℤ) ∪ diagSet n (2 * k - n - 1 : ℤ)

/-- Definitional unfolding of `sparseBlock`. -/
lemma sparseBlock_def (n k : ℕ) :
    sparseBlock n k =
      diagSet n (2 * k : ℤ) ∪ diagSet n (2 * k + 1 : ℤ) ∪
        diagSet n (2 * k - n : ℤ) ∪ diagSet n (2 * k - n - 1 : ℤ) := rfl

@[simp, grind =] theorem mem_sparseBlock_iff {n k : ℕ} {p : Fin n × Fin n} :
    p ∈ sparseBlock n k ↔
      (p.1 : ℤ) - (p.2 : ℤ) = 2 * (k : ℤ) ∨
      (p.1 : ℤ) - (p.2 : ℤ) = 2 * (k : ℤ) + 1 ∨
      (p.1 : ℤ) - (p.2 : ℤ) = 2 * (k : ℤ) - (n : ℤ) ∨
      (p.1 : ℤ) - (p.2 : ℤ) = 2 * (k : ℤ) - (n : ℤ) - 1 := by
  simp only [sparseBlock, Set.mem_union, mem_diagSet_iff]
  tauto

/-- **Diagonal block sparsity lemma**: for odd `n` and `k ≤ (n - 1) / 2`, the `4`-diagonal union
`sparseBlock n k` is `c-sparse`. -/
theorem isCSparse_sparseBlock {n k : ℕ} (hodd : Odd n) (hk : k ≤ (n - 1) / 2) :
    IsCSparse (sparseBlock n k) := by
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ ⟨x', y'⟩ hq hb h1 h2
  dsimp only at hb h1 h2 ⊢
  subst hb
  rw [mem_sparseBlock_iff] at hp₁ hp₂ hq
  dsimp only at hp₁ hp₂ hq
  rw [Prod.Lex.toLex_lt_toLex] at h1 h2
  have hx₁₂ : (x₁ : ℤ) < (x₂ : ℤ) := by
    have hlt : toLex (x₁, y₁) < toLex (x₂, y₁) := lt_trans
      (Prod.Lex.toLex_lt_toLex.mpr h1) (Prod.Lex.toLex_lt_toLex.mpr h2)
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    rcases hlt with h | ⟨_, h⟩
    · exact Int.ofNat_lt.mpr h
    · exact absurd h (lt_irrefl y₁)
  have hx₁_bd : 0 ≤ (x₁ : ℤ) ∧ (x₁ : ℤ) < n := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr x₁.2⟩
  have hx₂_bd : 0 ≤ (x₂ : ℤ) ∧ (x₂ : ℤ) < n := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr x₂.2⟩
  have hy₁_bd : 0 ≤ (y₁ : ℤ) ∧ (y₁ : ℤ) < n := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr y₁.2⟩
  have hy'_bd : 0 ≤ (y' : ℤ) ∧ (y' : ℤ) < n := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr y'.2⟩
  have hnk : 2 * (k : ℤ) < (n : ℤ) := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  by_contra hne
  have hy_ne : (y' : ℤ) ≠ (y₁ : ℤ) := fun h ↦ hne (Fin.ext (Int.ofNat.inj h))
  have hx'_cases : ((x' : ℤ) = (x₁ : ℤ) ∧ (y₁ : ℤ) < (y' : ℤ)) ∨
      ((x' : ℤ) = (x₂ : ℤ) ∧ (y' : ℤ) < (y₁ : ℤ)) ∨
      ((x₁ : ℤ) < (x' : ℤ) ∧ (x' : ℤ) < (x₂ : ℤ)) := by
    rcases h1 with h1a | ⟨h1eq, h1b⟩ <;> rcases h2 with h2a | ⟨h2eq, h2b⟩
    · exact .inr (.inr ⟨Int.ofNat_lt.mpr h1a, Int.ofNat_lt.mpr h2a⟩)
    · exact .inr (.inl ⟨congrArg (fun z : Fin n ↦ (z : ℤ)) h2eq, Int.ofNat_lt.mpr h2b⟩)
    · exact .inl ⟨congrArg (fun z : Fin n ↦ (z : ℤ)) h1eq.symm, Int.ofNat_lt.mpr h1b⟩
    · exact False.elim (hx₁₂.ne (congrArg (fun z : Fin n ↦ (z : ℤ)) (h1eq.trans h2eq)))
  rcases hp₁ with h1d | h1d | h1d | h1d <;>
    rcases hp₂ with h2d | h2d | h2d | h2d <;>
    rcases hx'_cases with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ | ⟨hx'1, hx'2⟩ <;>
    rcases hq with hqd | hqd | hqd | hqd <;>
    omega

/-- A `k`-indexed `c-sparse` partition of the `n × m` checkerboard `Fin n × Fin m`. -/
def IsCSparsePartition (n m : ℕ) {k : ℕ} (P : Fin k → Set (Fin n × Fin m)) : Prop :=
  Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧ ∀ i, IsCSparse (P i)

/-- Definitional unfolding of `IsCSparsePartition`. -/
lemma isCSparsePartition_def (n m : ℕ) {k : ℕ} (P : Fin k → Set (Fin n × Fin m)) :
    IsCSparsePartition n m P =
      (Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧ ∀ i, IsCSparse (P i)) := rfl

/-- The minimum number `σ(G_{n×m})` of disjoint `c-sparse` sets covering `Fin n × Fin m`. -/
noncomputable def cSparsePartitionNumber (n m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ P : Fin k → Set (Fin n × Fin m), IsCSparsePartition n m P}

/-- Definitional unfolding of `cSparsePartitionNumber`. -/
lemma cSparsePartitionNumber_def (n m : ℕ) :
    cSparsePartitionNumber n m =
      sInf {k : ℕ | ∃ P : Fin k → Set (Fin n × Fin m), IsCSparsePartition n m P} := rfl

private lemma exists_cSparsePartition_odd {n : ℕ} (hodd : Odd n) :
    ∃ P : Fin (n / 2 + 1) → Set (Fin n × Fin n), IsCSparsePartition n n P := by
  refine ⟨fun k ↦ sparseBlock n k.1, ?_, ?_, ?_⟩
  · intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_sparseBlock_iff] at hp₁ hp₂
    have hk₁ : (k₁.1 : ℤ) < (n / 2 + 1 : ℕ) := Int.ofNat_lt.mpr k₁.2
    have hk₂ : (k₂.1 : ℤ) < (n / 2 + 1 : ℕ) := Int.ofNat_lt.mpr k₂.2
    have hkne : (k₁.1 : ℤ) ≠ (k₂.1 : ℤ) := fun h ↦ hne (Fin.ext (Int.ofNat.inj h))
    obtain ⟨m, rfl⟩ := hodd
    rcases hp₁ with h1 | h1 | h1 | h1 <;> rcases hp₂ with h2 | h2 | h2 | h2 <;> omega
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨m, rfl⟩ := hodd
    have hx_bd : 0 ≤ (p.1 : ℤ) ∧ (p.1 : ℤ) < 2 * m + 1 :=
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.2⟩
    have hy_bd : 0 ≤ (p.2 : ℤ) ∧ (p.2 : ℤ) < 2 * m + 1 :=
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.2⟩
    let d : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
    by_cases hd : 0 ≤ d
    · refine ⟨⟨d.toNat / 2, by omega⟩, ?_⟩
      rw [mem_sparseBlock_iff]
      dsimp only
      have hd_eq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
      omega
    · refine ⟨⟨((d + (2 * m + 1) + 1).toNat / 2), by omega⟩, ?_⟩
      rw [mem_sparseBlock_iff]
      dsimp only
      have hd_eq : ((d + (2 * m + 1) + 1).toNat : ℤ) = d + (2 * m + 1) + 1 :=
        Int.toNat_of_nonneg (by omega)
      omega
  · intro k
    refine isCSparse_sparseBlock hodd ?_
    obtain ⟨m, rfl⟩ := hodd
    have hk := k.2
    omega

private lemma cSparsePartition_castSucc {n k : ℕ}
    (P : Fin k → Set (Fin (n + 1) × Fin (n + 1))) (hP : IsCSparsePartition (n + 1) (n + 1) P) :
    ∃ Q : Fin k → Set (Fin n × Fin n), IsCSparsePartition n n Q := by
  let f : Fin n ↪o Fin (n + 1) :=
    ⟨Fin.castSuccEmb, fun {_ _} ↦ Fin.castSucc_le_castSucc_iff⟩
  refine ⟨fun i ↦ Prod.map f f ⁻¹' P i, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hP.1 hij).preimage (Prod.map f f)
  · ext p
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have huniv : Prod.map f f p ∈ ⋃ i, P i := hP.2.1.symm ▸ Set.mem_univ _
    exact Set.mem_iUnion.mp huniv
  · intro i
    exact (hP.2.2 i).preimage_prodMap f f

/-- Every `Fin n × Fin n` checkerboard (`1 ≤ n`) admits a `c-sparse` partition of size `n / 2 + 1`.
-/
theorem exists_cSparsePartition_half_add_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : Fin (n / 2 + 1) → Set (Fin n × Fin n), IsCSparsePartition n n P := by
  rcases Nat.even_or_odd n with hev | hodd
  · have hodd1 : Odd (n + 1) := hev.add_one
    obtain ⟨P, hP⟩ := exists_cSparsePartition_odd hodd1
    have hdiv : (n + 1) / 2 + 1 = n / 2 + 1 := by
      obtain ⟨m, rfl⟩ := hev
      omega
    let P' : Fin (n / 2 + 1) → Set (Fin (n + 1) × Fin (n + 1)) := fun i ↦ P (Fin.cast hdiv.symm i)
    refine cSparsePartition_castSucc P' ⟨?_, ?_, fun i ↦ hP.2.2 _⟩
    · intro i j hij
      exact hP.1 ((Fin.cast_injective hdiv.symm).ne hij)
    · ext p
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P']
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.2.1.symm ▸ Set.mem_univ p)
      exact ⟨Fin.cast hdiv i, by simpa using hi⟩
  · exact exists_cSparsePartition_odd hodd

/-- **Optimal sparse partition theorem**: for every `1 ≤ n`, the minimum size `σ(G_{n×n})` of a
`c-sparse` partition of `Fin n × Fin n` equals `n / 2 + 1`, the smallest natural number strictly
greater than `n / 2`. -/
theorem cSparsePartitionNumber_self_eq {n : ℕ} (hn : 1 ≤ n) :
    cSparsePartitionNumber n n = n / 2 + 1 := by
  classical
  have hmem : n / 2 + 1 ∈ {k : ℕ | ∃ P : Fin k → Set (Fin n × Fin n), IsCSparsePartition n n P} :=
    exists_cSparsePartition_half_add_one hn
  refine le_antisymm (Nat.sInf_le hmem) ?_
  refine le_csInf ⟨n / 2 + 1, hmem⟩ ?_
  rintro k ⟨P, hdisj, hcov, hsp⟩
  have hsum :
      Fintype.card (Fin n × Fin n) ≤ k * (2 * n - 1) := by
    have hcard_univ : Fintype.card (Fin n × Fin n) = ∑ i : Fin k, (P i).toFinset.card := by
      have huniv : Finset.univ = Finset.biUnion Finset.univ (fun i : Fin k ↦ (P i).toFinset) := by
        ext p
        simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, Set.mem_toFinset, true_iff]
        exact Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ p)
      rw [← Finset.card_univ, huniv, Finset.card_biUnion]
      intro i _ j _ hij
      exact Finset.disjoint_coe.mp (by simpa [Set.coe_toFinset] using hdisj hij)
    rw [hcard_univ]
    calc
      ∑ i : Fin k, (P i).toFinset.card
        ≤ ∑ _i : Fin k, (2 * n - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcoe : ((P i).toFinset : Set (Fin n × Fin n)) = P i := Set.coe_toFinset (P i)
          exact card_le_two_mul_sub_one_of_isCSparse hn (hcoe.symm ▸ hsp i)
      _ = k * (2 * n - 1) := by simp
  rw [Fintype.card_prod, Fintype.card_fin] at hsum
  by_contra hlt
  have hk_le : k ≤ n / 2 := by omega
  have h2k : 2 * k ≤ n := by omega
  have hlt_bound : k * (2 * n - 1) < n * n := by
    have hmul : 2 * (k * (2 * n - 1)) < 2 * (n * n) := by
      have h1 : 2 * k * (2 * n - 1) ≤ n * (2 * n - 1) := Nat.mul_le_mul_right (2 * n - 1) h2k
      have hsub : 2 * n - 1 + 1 = 2 * n := by omega
      have h2 : n * (2 * n - 1) < 2 * (n * n) := by nlinarith
      linarith
    omega
  omega

/-- Equivalent characterization as the smallest natural number strictly greater than `(n : ℝ) / 2`.
-/
theorem cSparsePartitionNumber_self_eq_sInf_real {n : ℕ} (hn : 1 ≤ n) :
    cSparsePartitionNumber n n = sInf {k : ℕ | (n : ℝ) / 2 < (k : ℝ)} := by
  rw [cSparsePartitionNumber_self_eq hn]
  have hset : {k : ℕ | (n : ℝ) / 2 < (k : ℝ)} = {k : ℕ | n / 2 + 1 ≤ k} := by
    ext k
    change (n : ℝ) / 2 < (k : ℝ) ↔ n / 2 + 1 ≤ k
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    norm_cast
    omega
  rw [hset]
  exact le_antisymm (le_csInf ⟨n / 2 + 1, Set.mem_ofPred.mpr le_rfl⟩ fun _ hk ↦ hk)
    (Nat.sInf_le (Set.mem_ofPred.mpr le_rfl))

end SparsePartition

section WeakCSparseBound

/-- **Weak-c-sparse checkerboard upper bound**: every `weak-c-sparse` subset of `Fin n × Fin m`
(`1 ≤ n`, `1 ≤ m`) has cardinality at most `n + 2 * m - 2`. -/
theorem card_le_add_two_mul_sub_two_of_isWeakCSparse {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Finset (Fin n × Fin m)} (hS : IsWeakCSparse (S : Set (Fin n × Fin m))) :
    S.card ≤ n + 2 * m - 2 := by
  classical
  let M : Finset (Fin n × Fin m) :=
    S.filter (fun p ↦ ∀ q ∈ S, q.2 = p.2 → p.1 ≤ q.1)
  have hM_sub : M ⊆ S := Finset.filter_subset _ S
  have hM_card : M.card ≤ m := by
    have hinj : Set.InjOn Prod.snd (M : Set (Fin n × Fin m)) := by
      intro p₁ hp₁ p₂ hp₂ hcol
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have h12 : p₁.1 ≤ p₂.1 := hp₁.2 p₂ hp₂.1 hcol.symm
      have h21 : p₂.1 ≤ p₁.1 := hp₂.2 p₁ hp₁.1 hcol
      exact Prod.ext (le_antisymm h12 h21) hcol
    calc
      M.card = (M.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  let S' : Finset (Fin n × Fin m) := S \ M
  have hS'_sp : IsCSparse (S' : Set (Fin n × Fin m)) := by
    intro p₁ hp₁_mem p₂ hp₂_mem q hq_mem hb h1 h2
    have hp₁' : p₁ ∈ S' := Finset.mem_coe.mp hp₁_mem
    have hp₂' : p₂ ∈ S' := Finset.mem_coe.mp hp₂_mem
    have hq' : q ∈ S' := Finset.mem_coe.mp hq_mem
    have hp₁ : p₁ ∈ S := (Finset.mem_sdiff.mp hp₁').1
    have hp₂ : p₂ ∈ S := (Finset.mem_sdiff.mp hp₂').1
    have hq : q ∈ S := (Finset.mem_sdiff.mp hq').1
    rw [Prod.Lex.toLex_lt_toLex] at h1 h2
    have hlt1 : p₁.1 < q.1 ∨ (p₁.1 = q.1 ∧ p₁.2 < q.2) := h1
    have hlt2 : q.1 < p₂.1 ∨ (q.1 = p₂.1 ∧ q.2 < p₂.2) := h2
    have hcol_min : ∀ p ∈ S', ∃ m₀ ∈ S, m₀.2 = p.2 ∧ m₀.1 < p.1 := by
      intro p hp
      rw [Finset.mem_sdiff, Finset.mem_filter] at hp
      have hne : ((S.filter (fun r ↦ r.2 = p.2)).image Prod.fst).Nonempty := by
        rw [Finset.image_nonempty]
        exact ⟨p, Finset.mem_filter.mpr ⟨hp.1, rfl⟩⟩
      have hx₀_mem := Finset.min'_mem _ hne
      obtain ⟨m₀, hm₀f, hm₀_eq⟩ := Finset.mem_image.mp hx₀_mem
      rw [Finset.mem_filter] at hm₀f
      have hm₀_le : ∀ r ∈ S, r.2 = m₀.2 → m₀.1 ≤ r.1 := fun r hr hrc ↦ by
        rw [hm₀_eq]
        exact Finset.min'_le _ _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hr, hrc.trans hm₀f.2⟩))
      refine ⟨m₀, hm₀f.1, hm₀f.2, lt_of_le_of_ne (hm₀_le p hp.1 hm₀f.2.symm) fun hEq ↦ ?_⟩
      apply hp.2
      refine ⟨hp.1, fun r hr hrc ↦ ?_⟩
      exact hEq ▸ hm₀_le r hr (hrc.trans hm₀f.2.symm)
    rcases hlt1 with h1a | ⟨h1eq, h1b⟩ <;> rcases hlt2 with h2a | ⟨h2eq, h2b⟩
    · exact hS p₁ hp₁ p₂ hp₂ q hq hb h1a h2a
    · obtain ⟨i_y, hi_yS, hi_y_col, hi_y_lt⟩ := hcol_min q hq'
      obtain ⟨i_b, hi_bS, hi_b_col, hi_b_lt⟩ := hcol_min p₁ hp₁'
      by_cases hcol : q.2 = p₁.2
      · exact hcol
      · exfalso
        rcases lt_trichotomy i_y.1 p₁.1 with hlt_iy | heq_iy | hgt_iy
        · have hne : p₁.2 ≠ i_y.2 := by rw [hi_y_col]; exact Ne.symm hcol
          exact hne (hS i_y hi_yS q hq p₁ hp₁ hi_y_col hlt_iy (h2eq ▸ h1a))
        · have hne : i_y.2 ≠ i_b.2 := by rw [hi_y_col, hi_b_col]; exact hcol
          exact hne (hS i_b hi_bS p₂ hp₂ i_y hi_yS (hi_b_col.trans hb)
            (heq_iy ▸ hi_b_lt) (h2eq ▸ hi_y_lt))
        · exact hcol ((hS p₁ hp₁ p₂ hp₂ i_y hi_yS hb hgt_iy (h2eq ▸ hi_y_lt)).symm.trans
            hi_y_col).symm
    · obtain ⟨i_b, hi_bS, hi_b_col, hi_b_lt⟩ := hcol_min p₁ hp₁'
      exact (hS i_b hi_bS p₂ hp₂ q hq (hi_b_col.trans hb) (h1eq ▸ hi_b_lt) h2a).trans hi_b_col
    · exact absurd (h1b.trans h2b) (hb ▸ lt_irrefl p₁.2)
  have hS'_no_zero : ∀ p ∈ S', p.1.1 ≠ 0 := by
    intro p hp h0
    rw [Finset.mem_sdiff, Finset.mem_filter] at hp
    apply hp.2
    refine ⟨hp.1, fun q _ _ ↦ ?_⟩
    exact Fin.le_def.mpr (by omega)
  have hS_eq : S.card = S'.card + M.card := (Finset.card_sdiff_add_card_eq_card hM_sub).symm
  by_cases hn1 : n = 1
  · subst hn1
    have hS'_empty : S' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      exact hS'_no_zero p hp (Fin.eq_zero p.1 |>.symm ▸ rfl)
    rw [hS'_empty, Finset.card_empty, zero_add] at hS_eq
    omega
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hn'1 : 1 ≤ n' := by omega
    let f : Fin n' ↪o Fin (n' + 1) :=
      ⟨⟨Fin.succ, fun _ _ h ↦ Fin.succ_inj.mp h⟩, fun {_ _} ↦ Fin.succ_le_succ_iff⟩
    let g : Fin m ↪o Fin m := RelEmbedding.refl (· ≤ ·)
    let T : Finset (Fin n' × Fin m) := Finset.univ.filter (fun q ↦ (f q.1, g q.2) ∈ S')
    have hTsp : IsCSparse (T : Set (Fin n' × Fin m)) := by
      have hpre :
          (T : Set (Fin n' × Fin m)) = Prod.map f g ⁻¹' (S' : Set (Fin (n' + 1) × Fin m)) := by
        ext q; simp [T, Prod.map]
      rw [hpre]
      exact hS'_sp.preimage_prodMap f g
    have hTcard : T.card = S'.card := by
      refine Finset.card_bij (fun q _ ↦ (f q.1, g q.2)) ?_ ?_ ?_
      · intro q hq
        exact (Finset.mem_filter.mp hq).2
      · intro q₁ _ q₂ _ hEq
        exact Prod.ext (f.injective (Prod.ext_iff.mp hEq).1) (g.injective (Prod.ext_iff.mp hEq).2)
      · intro p hp
        have hpos : 0 < p.1.1 := Nat.pos_of_ne_zero (hS'_no_zero p hp)
        have hEq_p : (f ⟨p.1.1 - 1, by omega⟩, g p.2) = p := by
          have hf_val : ∀ i : Fin n', (f i).1 = i.1 + 1 := fun _ ↦ rfl
          refine Prod.ext (Fin.ext ?_) rfl
          rw [hf_val]
          dsimp only
          omega
        refine ⟨(⟨p.1.1 - 1, by omega⟩, p.2), ?_, hEq_p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
        exact hEq_p.symm ▸ hp
    have hTle := card_le_add_sub_one_of_isCSparse hn'1 hm hTsp
    omega

/-- `Set.ncard` form of `card_le_add_two_mul_sub_two_of_isWeakCSparse`. -/
theorem ncard_le_add_two_mul_sub_two_of_isWeakCSparse {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Set (Fin n × Fin m)} (hS : IsWeakCSparse S) : S.ncard ≤ n + 2 * m - 2 := by
  classical
  have hfin : (S.toFinset : Set (Fin n × Fin m)) = S := Set.coe_toFinset S
  rw [← hfin, Set.ncard_coe_finset]
  exact card_le_add_two_mul_sub_two_of_isWeakCSparse hn hm (hfin.symm ▸ hS)

end WeakCSparseBound

end Papers.arxiv_2401_00829
