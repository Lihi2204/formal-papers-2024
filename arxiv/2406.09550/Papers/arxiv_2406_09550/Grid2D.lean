module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew C. Brady, "New Strongly Regular
   Graphs Found via Local Search for Partial Difference Sets", arXiv:2406.09550 (v2),
   https://arxiv.org/abs/2406.09550 (DOI: https://doi.org/10.37236/13296). Dedicated to the
   public domain (2024) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod

/-!
# 2D Coordinate-Grid Multiplicity Accumulation

This module implements the fast, kernel-decidable 2D coordinate-grid multiplicity accumulator
and exact counting invariants used to certify partial difference sets in finite groups in
Andrew C. Brady, *New Strongly Regular Graphs Found via Local Search for Partial Difference Sets*
(`arXiv:2406.09550v2`), in Lean with standard Lean axioms:

1. **2D grid operations and chunked multiplicity accumulation (`initGrid2D`, `lookupGrid2D`,
   `incRow2D`, `incGrid2D`, `addRow2D`, `addGrid2D`, `countGridChunk`, `countGrid2D`,
   `checkNodupGrid2D`, `checkNodup2D`, `diffGrid2D`)**:
   Accumulates coordinate counts `(row x, col x)` over `List C` with bounded accumulator depth
   and accumulates pairwise difference multiplicities `(x, y) ↦ mulC x (invC y)` over `S × S`
   in a single `|S|²` grid pass.
2. **Grid shape and exact counting theorems (`IsGridShape`, `lookupGrid2D_countGrid2D`,
   `nodup_of_checkNodup2D`, `card_eq_mul_of_checkNodup2D`, `toFinset_eq_univ_of_checkNodup2D`,
   `lookupGrid2D_diffGrid2D`)**:
   Proves exact correspondence between 2D grid entries and `Finset` filtered pair counts,
   enabling `decide`-based duplicate-freeness, cardinality, and difference-multiplicity proofs.

## Main declarations

- `initGrid2D`, `lookupGrid2D`, `incRow2D`, `incGrid2D`, `addRow2D`, `addGrid2D`,
  `countGridChunk`, `countGrid2D`, `checkNodupGrid2D`, `checkNodup2D`, `diffGrid2D`.
- `IsGridShape`, `isGridShape_nil_eq_zero`, `isGridShape_cons_iff`, `isGridShape_countGrid2D`,
  `isGridShape_diffGrid2D`, `coord_eq_iff`, `pos_lookupGrid2D_countGrid2D_iff`.
- `lookupGrid2D_countGrid2D`, `nodup_of_checkNodup2D`, `card_eq_mul_of_checkNodup2D`,
  `toFinset_eq_univ_of_checkNodup2D`, `lookupGrid2D_diffGrid2D`.

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Section `\label{M}` (group-ring partial difference set characterization and GAP `SmallGrp`
    multiplication tables): `countGrid2D`, `diffGrid2D`, `lookupGrid2D_diffGrid2D`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09550

open Finset

/-! ### 2D coordinate-grid multiplicity accumulation -/

/-- Initializes a `rows × cols` 2D grid of zeros. -/
def initGrid2D (rows cols : ℕ) : List (List ℕ) :=
  List.replicate rows (List.replicate cols 0)

lemma initGrid2D_def (rows cols : ℕ) :
    initGrid2D rows cols = List.replicate rows (List.replicate cols 0) := rfl

/-- Reads entry `(r, c)` of a 2D `ℕ` grid, defaulting to `0` out of bounds. -/
def lookupGrid2D (grid : List (List ℕ)) (r c : ℕ) : ℕ :=
  (grid.getD r []).getD c 0

lemma lookupGrid2D_def (grid : List (List ℕ)) (r c : ℕ) :
    lookupGrid2D grid r c = (grid.getD r []).getD c 0 := rfl

/-- Increments entry `c` of a 1D `ℕ` row by `1` when in bounds. -/
def incRow2D : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: as, 0 => (a + 1) :: as
  | a :: as, c + 1 => a :: incRow2D as c

@[simp, grind =]
lemma incRow2D_nil (c : ℕ) : incRow2D [] c = [] := rfl

@[simp, grind =]
lemma incRow2D_cons_zero (a : ℕ) (as : List ℕ) :
    incRow2D (a :: as) 0 = (a + 1) :: as := rfl

@[simp, grind =]
lemma incRow2D_cons_succ (a : ℕ) (as : List ℕ) (c : ℕ) :
    incRow2D (a :: as) (c + 1) = a :: incRow2D as c := rfl

/-- Increments entry `(r, c)` of a 2D `ℕ` grid by `1` in a single spine pass. -/
def incGrid2D : List (List ℕ) → ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | row :: rs, 0, c => incRow2D row c :: rs
  | row :: rs, r + 1, c => row :: incGrid2D rs r c

@[simp, grind =]
lemma incGrid2D_nil (r c : ℕ) : incGrid2D [] r c = [] := rfl

@[simp, grind =]
lemma incGrid2D_cons_zero (row : List ℕ) (rs : List (List ℕ)) (c : ℕ) :
    incGrid2D (row :: rs) 0 c = incRow2D row c :: rs := rfl

@[simp, grind =]
lemma incGrid2D_cons_succ (row : List ℕ) (rs : List (List ℕ)) (r c : ℕ) :
    incGrid2D (row :: rs) (r + 1) c = row :: incGrid2D rs r c := rfl

/-- Entrywise addition of two 1D `ℕ` rows. -/
def addRow2D : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: addRow2D as bs

@[simp, grind =]
lemma addRow2D_nil_left (bs : List ℕ) : addRow2D [] bs = [] := rfl

@[simp, grind =]
lemma addRow2D_nil_right (as : List ℕ) : addRow2D as [] = [] := by
  cases as <;> rfl

@[simp, grind =]
lemma addRow2D_cons_cons (a b : ℕ) (as bs : List ℕ) :
    addRow2D (a :: as) (b :: bs) = (a + b) :: addRow2D as bs := rfl

/-- Entrywise addition of two 2D `ℕ` grids. -/
def addGrid2D : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], _ => []
  | _, [] => []
  | r₁ :: rs₁, r₂ :: rs₂ => addRow2D r₁ r₂ :: addGrid2D rs₁ rs₂

@[simp, grind =]
lemma addGrid2D_nil_left (g₂ : List (List ℕ)) : addGrid2D [] g₂ = [] := rfl

@[simp, grind =]
lemma addGrid2D_nil_right (g₁ : List (List ℕ)) : addGrid2D g₁ [] = [] := by
  cases g₁ <;> rfl

@[simp, grind =]
lemma addGrid2D_cons_cons (r₁ r₂ : List ℕ) (rs₁ rs₂ : List (List ℕ)) :
    addGrid2D (r₁ :: rs₁) (r₂ :: rs₂) = addRow2D r₁ r₂ :: addGrid2D rs₁ rs₂ := rfl

/-- Chunked accumulator for `countGrid2D`, resetting accumulator nesting depth every 16
elements so kernel `decide` stays shallow on groups of order up to 250. -/
def countGridChunk {C : Type*} (rows cols : ℕ) (row : C → Fin rows) (col : C → Fin cols) :
    ℕ → List (List ℕ) → List C → List (List ℕ)
  | _, cur, [] => cur
  | 0, cur, x :: xs =>
      addGrid2D cur (countGridChunk rows cols row col 15
        (incGrid2D (initGrid2D rows cols) (row x).1 (col x).1) xs)
  | fuel + 1, cur, x :: xs =>
      countGridChunk rows cols row col fuel (incGrid2D cur (row x).1 (col x).1) xs

/-- Counts coordinate occurrences `(row x, col x)` for `x ∈ L` in a `rows × cols` 2D grid. -/
def countGrid2D {C : Type*} (rows cols : ℕ) (row : C → Fin rows) (col : C → Fin cols)
    (L : List C) : List (List ℕ) :=
  countGridChunk rows cols row col 16 (initGrid2D rows cols) L

lemma countGrid2D_def {C : Type*} (rows cols : ℕ) (row : C → Fin rows) (col : C → Fin cols)
    (L : List C) :
    countGrid2D rows cols row col L =
      countGridChunk rows cols row col 16 (initGrid2D rows cols) L := rfl

/-- Checks that every cell of a 2D `ℕ` grid is at most `1`. -/
def checkNodupGrid2D (grid : List (List ℕ)) : Bool :=
  grid.all fun r ↦ r.all fun v ↦ decide (v ≤ 1)

lemma checkNodupGrid2D_def (grid : List (List ℕ)) :
    checkNodupGrid2D grid = grid.all fun r ↦ r.all fun v ↦ decide (v ≤ 1) := rfl

/-- Linear-time `Bool` check that no two elements of `L` share the same `(row, col)`
coordinates. -/
def checkNodup2D {C : Type*} (rows cols : ℕ) (row : C → Fin rows) (col : C → Fin cols)
    (L : List C) : Bool :=
  checkNodupGrid2D (countGrid2D rows cols row col L)

lemma checkNodup2D_def {C : Type*} (rows cols : ℕ) (row : C → Fin rows) (col : C → Fin cols)
    (L : List C) :
    checkNodup2D rows cols row col L = checkNodupGrid2D (countGrid2D rows cols row col L) := rfl

/-- Accumulates pairwise difference multiplicities `(x, y) ↦ mulC x (invC y)` for `(x, y) ∈ S × S`
into a `rows × cols` 2D coordinate grid. -/
def diffGrid2D {C : Type*} (rows cols : ℕ) (row : C → Fin rows) (col : C → Fin cols)
    (mulC : C → C → C) (invC : C → C) (S : List C) : List (List ℕ) :=
  (S.map fun x ↦ countGrid2D rows cols row col (S.map fun y ↦ mulC x (invC y))).foldr
    addGrid2D (initGrid2D rows cols)

lemma diffGrid2D_def {C : Type*} (rows cols : ℕ) (row : C → Fin rows) (col : C → Fin cols)
    (mulC : C → C → C) (invC : C → C) (S : List C) :
    diffGrid2D rows cols row col mulC invC S =
      (S.map fun x ↦ countGrid2D rows cols row col (S.map fun y ↦ mulC x (invC y))).foldr
        addGrid2D (initGrid2D rows cols) := rfl

/-! ### Grid shape and lookup invariants -/

/-- Predicate asserting that `grid` has `rows` rows each of length `cols`. -/
def IsGridShape (rows cols : ℕ) (grid : List (List ℕ)) : Prop :=
  grid.length = rows ∧ ∀ row ∈ grid, row.length = cols

/-- An empty grid satisfies `IsGridShape rows cols []` only when `rows = 0`. -/
lemma isGridShape_nil_eq_zero {rows cols : ℕ} (h : IsGridShape rows cols []) :
    rows = 0 :=
  h.1.symm

private lemma isGridShape_cons_not_zero {cols : ℕ} {r : List ℕ} {rs : List (List ℕ)}
    (h : IsGridShape 0 cols (r :: rs)) : False := by
  have := h.1
  simp at this

/-- Recursive characterization of `IsGridShape` on a non-empty grid. -/
lemma isGridShape_cons_iff {rows cols : ℕ} {r : List ℕ} {rs : List (List ℕ)} :
    IsGridShape (rows + 1) cols (r :: rs) ↔ r.length = cols ∧ IsGridShape rows cols rs := by
  constructor
  · rintro ⟨hrows, hcols⟩
    exact ⟨hcols r List.mem_cons_self, Nat.succ.inj hrows,
      fun u hu ↦ hcols u (List.mem_cons_of_mem r hu)⟩
  · rintro ⟨hr, hrs1, hrs2⟩
    refine ⟨by simp [hrs1], fun u hu ↦ ?_⟩
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact hr
    · exact hrs2 u hmem

private lemma list_getD_eq_getElem {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private lemma isGridShape_initGrid2D (rows cols : ℕ) :
    IsGridShape rows cols (initGrid2D rows cols) := by
  refine ⟨by simp [initGrid2D], fun r hr ↦ ?_⟩
  rw [initGrid2D, List.mem_replicate] at hr
  simp [hr.2]

private lemma lookupGrid2D_initGrid2D (rows cols r c : ℕ) :
    lookupGrid2D (initGrid2D rows cols) r c = 0 := by
  rw [lookupGrid2D_def, initGrid2D_def]
  by_cases hr : r < rows
  · have hlen : r < (List.replicate rows (List.replicate cols 0)).length := by simp [hr]
    rw [list_getD_eq_getElem _ [] hlen, List.getElem_replicate]
    by_cases hc : c < cols
    · have hclen : c < (List.replicate cols 0).length := by simp [hc]
      rw [list_getD_eq_getElem _ 0 hclen, List.getElem_replicate]
    · have hnone : (List.replicate cols 0)[c]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [List.getD, hnone]
  · have hnone : (List.replicate rows (List.replicate cols 0))[r]? = none :=
      List.getElem?_eq_none (by simp; omega)
    simp [List.getD, hnone]

private lemma length_incRow2D (row : List ℕ) (c : ℕ) :
    (incRow2D row c).length = row.length := by
  induction row generalizing c with
  | nil => rfl
  | cons a as ih =>
    cases c with
    | zero => rfl
    | succ c' => simp [ih c']

private lemma getElem_incRow2D (row : List ℕ) (c : ℕ) {j : ℕ} (hj : j < row.length) :
    (incRow2D row c)[j]'(by rw [length_incRow2D]; exact hj) =
      row[j] + if j = c then 1 else 0 := by
  induction row generalizing c j with
  | nil => simp at hj
  | cons a as ih =>
    cases c with
    | zero =>
      cases j with
      | zero => simp
      | succ j' => simp
    | succ c' =>
      cases j with
      | zero => simp
      | succ j' =>
        have hj' : j' < as.length := Nat.lt_of_succ_lt_succ hj
        simpa [Nat.succ_inj] using ih c' hj'

private lemma isGridShape_incGrid2D {rows cols : ℕ} {grid : List (List ℕ)}
    (hg : IsGridShape rows cols grid) (r c : ℕ) :
    IsGridShape rows cols (incGrid2D grid r c) := by
  induction grid generalizing rows r with
  | nil => exact hg
  | cons row rs ih =>
    cases rows with
    | zero => exact False.elim (isGridShape_cons_not_zero hg)
    | succ rows' =>
      obtain ⟨hrow, hrs⟩ := isGridShape_cons_iff.mp hg
      cases r with
      | zero => exact isGridShape_cons_iff.mpr ⟨by rw [length_incRow2D, hrow], hrs⟩
      | succ r' => exact isGridShape_cons_iff.mpr ⟨hrow, ih hrs r'⟩

private lemma lookupGrid2D_incGrid2D {rows cols : ℕ} {grid : List (List ℕ)}
    (hg : IsGridShape rows cols grid) {r c r' c' : ℕ}
    (hr : r < rows) (_hc : c < cols) (hr' : r' < rows) (hc' : c' < cols) :
    lookupGrid2D (incGrid2D grid r c) r' c' =
      lookupGrid2D grid r' c' + if r' = r ∧ c' = c then 1 else 0 := by
  induction grid generalizing rows r r' with
  | nil =>
    have := isGridShape_nil_eq_zero hg
    omega
  | cons row rs ih =>
    cases rows with
    | zero => omega
    | succ rows' =>
      obtain ⟨hrow, hrs⟩ := isGridShape_cons_iff.mp hg
      cases r with
      | zero =>
        cases r' with
        | zero =>
          have hclt : c' < row.length := hrow ▸ hc'
          have hclt' : c' < (incRow2D row c).length := by rw [length_incRow2D]; exact hclt
          rw [incGrid2D_cons_zero, lookupGrid2D_def, lookupGrid2D_def, List.getD_cons_zero,
            List.getD_cons_zero, list_getD_eq_getElem (incRow2D row c) 0 hclt',
            list_getD_eq_getElem row 0 hclt, getElem_incRow2D row c hclt]
          simp
        | succ i' =>
          simp [lookupGrid2D_def]
      | succ i =>
        cases r' with
        | zero =>
          simp [lookupGrid2D_def]
        | succ i' =>
          have hi : i < rows' := Nat.lt_of_succ_lt_succ hr
          have hi' : i' < rows' := Nat.lt_of_succ_lt_succ hr'
          have hstep := ih hrs hi hi'
          simpa [lookupGrid2D_def, Nat.succ_inj] using hstep

private lemma length_addRow2D {r₁ r₂ : List ℕ} {cols : ℕ}
    (h₁ : r₁.length = cols) (h₂ : r₂.length = cols) :
    (addRow2D r₁ r₂).length = cols := by
  induction r₁ generalizing r₂ cols with
  | nil => simpa using h₁
  | cons a as ih =>
    cases r₂ with
    | nil => simp at h₁ h₂; omega
    | cons b bs =>
      cases cols with
      | zero => simp at h₁
      | succ cols' =>
        simp [ih (Nat.succ.inj h₁) (Nat.succ.inj h₂)]

private lemma getElem_addRow2D {r₁ r₂ : List ℕ} {cols : ℕ}
    (h₁ : r₁.length = cols) (h₂ : r₂.length = cols) {c : ℕ} (hc : c < cols) :
    (addRow2D r₁ r₂)[c]'(by rw [length_addRow2D h₁ h₂]; exact hc) =
      r₁[c]'(h₁ ▸ hc) + r₂[c]'(h₂ ▸ hc) := by
  induction r₁ generalizing r₂ cols c with
  | nil => subst h₁; simp at hc
  | cons a as ih =>
    cases r₂ with
    | nil => subst h₂; simp at h₁
    | cons b bs =>
      cases cols with
      | zero => simp at h₁
      | succ cols' =>
        cases c with
        | zero => rfl
        | succ c' =>
          exact ih (Nat.succ.inj h₁) (Nat.succ.inj h₂) (Nat.lt_of_succ_lt_succ hc)

private lemma isGridShape_addGrid2D {rows cols : ℕ} {g₁ g₂ : List (List ℕ)}
    (hg₁ : IsGridShape rows cols g₁) (hg₂ : IsGridShape rows cols g₂) :
    IsGridShape rows cols (addGrid2D g₁ g₂) := by
  induction g₁ generalizing g₂ rows with
  | nil => exact hg₁
  | cons r₁ rs₁ ih =>
    cases rows with
    | zero => exact False.elim (isGridShape_cons_not_zero hg₁)
    | succ rows' =>
      cases g₂ with
      | nil => have := isGridShape_nil_eq_zero hg₂; omega
      | cons r₂ rs₂ =>
        obtain ⟨hr₁, hrs₁⟩ := isGridShape_cons_iff.mp hg₁
        obtain ⟨hr₂, hrs₂⟩ := isGridShape_cons_iff.mp hg₂
        exact isGridShape_cons_iff.mpr ⟨length_addRow2D hr₁ hr₂, ih hrs₁ hrs₂⟩

private lemma lookupGrid2D_addGrid2D {rows cols : ℕ} {g₁ g₂ : List (List ℕ)}
    (hg₁ : IsGridShape rows cols g₁) (hg₂ : IsGridShape rows cols g₂)
    {r c : ℕ} (hr : r < rows) (hc : c < cols) :
    lookupGrid2D (addGrid2D g₁ g₂) r c = lookupGrid2D g₁ r c + lookupGrid2D g₂ r c := by
  induction g₁ generalizing g₂ rows r with
  | nil =>
    have := isGridShape_nil_eq_zero hg₁
    omega
  | cons r₁ rs₁ ih =>
    cases rows with
    | zero => omega
    | succ rows' =>
      cases g₂ with
      | nil => have := isGridShape_nil_eq_zero hg₂; omega
      | cons r₂ rs₂ =>
        obtain ⟨hr₁, hrs₁⟩ := isGridShape_cons_iff.mp hg₁
        obtain ⟨hr₂, hrs₂⟩ := isGridShape_cons_iff.mp hg₂
        cases r with
        | zero =>
          have hadd_len : (addRow2D r₁ r₂).length = cols := length_addRow2D hr₁ hr₂
          rw [addGrid2D_cons_cons, lookupGrid2D_def, lookupGrid2D_def, lookupGrid2D_def,
            List.getD_cons_zero, List.getD_cons_zero, List.getD_cons_zero,
            list_getD_eq_getElem (addRow2D r₁ r₂) 0 (hadd_len ▸ hc),
            list_getD_eq_getElem r₁ 0 (hr₁ ▸ hc), list_getD_eq_getElem r₂ 0 (hr₂ ▸ hc),
            getElem_addRow2D hr₁ hr₂ hc]
        | succ r' =>
          simpa [lookupGrid2D_def] using ih hrs₁ hrs₂ (Nat.lt_of_succ_lt_succ hr)

private lemma isGridShape_countGridChunk {C : Type*} (rows cols : ℕ) (row : C → Fin rows)
    (col : C → Fin cols) (fuel : ℕ) {cur : List (List ℕ)} (hcur : IsGridShape rows cols cur)
    (L : List C) : IsGridShape rows cols (countGridChunk rows cols row col fuel cur L) := by
  induction L generalizing fuel cur with
  | nil => exact hcur
  | cons x xs ih =>
    cases fuel with
    | zero =>
      exact isGridShape_addGrid2D hcur
        (ih 15 (isGridShape_incGrid2D (isGridShape_initGrid2D rows cols) _ _))
    | succ f =>
      exact ih f (isGridShape_incGrid2D hcur _ _)

/-- `countGrid2D rows cols row col L` always has shape `rows × cols`. -/
lemma isGridShape_countGrid2D {C : Type*} (rows cols : ℕ) (row : C → Fin rows)
    (col : C → Fin cols) (L : List C) :
    IsGridShape rows cols (countGrid2D rows cols row col L) :=
  isGridShape_countGridChunk rows cols row col 16 (isGridShape_initGrid2D rows cols) L

private lemma lookupGrid2D_countGridChunk {C : Type*} (rows cols : ℕ) (row : C → Fin rows)
    (col : C → Fin cols) (fuel : ℕ) {cur : List (List ℕ)} (hcur : IsGridShape rows cols cur)
    (L : List C) {r c : ℕ} (hr : r < rows) (hc : c < cols) :
    lookupGrid2D (countGridChunk rows cols row col fuel cur L) r c =
      lookupGrid2D cur r c +
        (L.filter fun x ↦ decide ((row x).1 = r ∧ (col x).1 = c)).length := by
  induction L generalizing fuel cur with
  | nil => simp [countGridChunk]
  | cons x xs ih =>
    have hrx : (row x).1 < rows := (row x).2
    have hcx : (col x).1 < cols := (col x).2
    have hpred : (if r = (row x).1 ∧ c = (col x).1 then 1 else 0) +
        (xs.filter fun y ↦ decide ((row y).1 = r ∧ (col y).1 = c)).length =
        ((x :: xs).filter fun y ↦ decide ((row y).1 = r ∧ (col y).1 = c)).length := by
      rw [List.filter_cons]
      by_cases hrc : (row x).1 = r ∧ (col x).1 = c
      · rcases hrc with ⟨h1, h2⟩
        simp [h1, h2, Nat.add_comm]
      · have hrc' : ¬ (r = (row x).1 ∧ c = (col x).1) := fun ⟨h1, h2⟩ ↦ hrc ⟨h1.symm, h2.symm⟩
        simp [hrc, hrc']
    cases fuel with
    | zero =>
      have hinit := isGridShape_initGrid2D rows cols
      have hinc := isGridShape_incGrid2D hinit (row x).1 (col x).1
      have hchunk := isGridShape_countGridChunk rows cols row col 15 hinc xs
      simp only [countGridChunk]
      rw [lookupGrid2D_addGrid2D hcur hchunk hr hc, ih 15 hinc,
        lookupGrid2D_incGrid2D hinit hrx hcx hr hc, lookupGrid2D_initGrid2D, zero_add, hpred]
    | succ f =>
      have hinc := isGridShape_incGrid2D hcur (row x).1 (col x).1
      simp only [countGridChunk]
      rw [ih f hinc, lookupGrid2D_incGrid2D hcur hrx hcx hr hc, add_assoc, hpred]

/-- Entry `(r, c)` of `countGrid2D rows cols row col L` equals the number of elements
`x ∈ L` with `(row x).1 = r` and `(col x).1 = c`. -/
theorem lookupGrid2D_countGrid2D {C : Type*} (rows cols : ℕ) (row : C → Fin rows)
    (col : C → Fin cols) (L : List C) {r c : ℕ} (hr : r < rows) (hc : c < cols) :
    lookupGrid2D (countGrid2D rows cols row col L) r c =
      (L.filter fun x ↦ decide ((row x).1 = r ∧ (col x).1 = c)).length := by
  rw [countGrid2D_def, lookupGrid2D_countGridChunk rows cols row col 16
    (isGridShape_initGrid2D rows cols) L hr hc, lookupGrid2D_initGrid2D, zero_add]

private lemma checkNodupGrid2D_le_one {rows cols : ℕ} {grid : List (List ℕ)}
    (hg : IsGridShape rows cols grid) (hcheck : checkNodupGrid2D grid = true)
    {r c : ℕ} (hr : r < rows) (hc : c < cols) :
    lookupGrid2D grid r c ≤ 1 := by
  rcases hg with ⟨hrows, hcols⟩
  rw [checkNodupGrid2D_def, List.all_eq_true] at hcheck
  have hrlt : r < grid.length := hrows ▸ hr
  have hrmem : grid[r] ∈ grid := List.getElem_mem hrlt
  have hclt : c < grid[r].length := (hcols grid[r] hrmem) ▸ hc
  have hrall := hcheck grid[r] hrmem
  rw [List.all_eq_true] at hrall
  have hcell := hrall grid[r][c] (List.getElem_mem hclt)
  rw [lookupGrid2D_def, list_getD_eq_getElem grid [] hrlt, list_getD_eq_getElem grid[r] 0 hclt]
  exact of_decide_eq_true hcell

private lemma filter_coord_pos_of_mem {C : Type*} {rows cols : ℕ} (row : C → Fin rows)
    (col : C → Fin cols) {L : List C} {x : C} (hx : x ∈ L) :
    1 ≤ (L.filter fun y ↦ decide ((row y).1 = (row x).1 ∧ (col y).1 = (col x).1)).length := by
  have hmem : x ∈ L.filter fun y ↦ decide ((row y).1 = (row x).1 ∧ (col y).1 = (col x).1) :=
    List.mem_filter.mpr ⟨hx, by simp⟩
  exact List.length_pos_of_mem hmem

/-- Every list passing `checkNodup2D` is duplicate-free (`List.Nodup`). -/
theorem nodup_of_checkNodup2D {C : Type*} {rows cols : ℕ} {row : C → Fin rows}
    {col : C → Fin cols} {L : List C} (h : checkNodup2D rows cols row col L = true) :
    L.Nodup := by
  have hle : ∀ x : C,
      (L.filter fun y ↦ decide ((row y).1 = (row x).1 ∧ (col y).1 = (col x).1)).length ≤ 1 := by
    intro x
    rw [← lookupGrid2D_countGrid2D rows cols row col L (row x).2 (col x).2]
    exact checkNodupGrid2D_le_one (isGridShape_countGrid2D rows cols row col L) h
      (row x).2 (col x).2
  suffices ∀ M : List C,
      (∀ x : C, (M.filter fun y ↦ decide ((row y).1 = (row x).1 ∧ (col y).1 = (col x).1)).length
        ≤ 1) → M.Nodup from this L hle
  intro M hM
  induction M with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons]
    refine ⟨fun hx ↦ ?_, ih fun y ↦ ?_⟩
    · have hge := filter_coord_pos_of_mem row col hx
      have htot := hM x
      rw [List.filter_cons] at htot
      simp only [and_self, decide_true, ↓reduceIte, List.length_cons] at htot
      omega
    · have htot := hM y
      rw [List.filter_cons] at htot
      split_ifs at htot
      · rw [List.length_cons] at htot
        omega
      · exact htot

/-- Coordinate equality equivalence under joint injectivity of `(row, col)`. -/
lemma coord_eq_iff {C : Type*} {rows cols : ℕ} {row : C → Fin rows} {col : C → Fin cols}
    (hinj : ∀ x y : C, row x = row y → col x = col y → x = y) (x z : C) :
    ((row x).1 = (row z).1 ∧ (col x).1 = (col z).1) ↔ x = z := by
  constructor
  · rintro ⟨hr, hc⟩
    exact hinj x z (Fin.ext hr) (Fin.ext hc)
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Positivity of a `countGrid2D` cell characterizes list membership under joint injectivity. -/
lemma pos_lookupGrid2D_countGrid2D_iff {C : Type*} {rows cols : ℕ} {row : C → Fin rows}
    {col : C → Fin cols} (hinj : ∀ x y : C, row x = row y → col x = col y → x = y)
    (L : List C) (z : C) :
    0 < lookupGrid2D (countGrid2D rows cols row col L) (row z).1 (col z).1 ↔ z ∈ L := by
  rw [lookupGrid2D_countGrid2D rows cols row col L (row z).2 (col z).2,
    List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨x, hx⟩
    rw [List.mem_filter, decide_eq_true_eq, coord_eq_iff hinj] at hx
    exact hx.2 ▸ hx.1
  · intro hz
    exact ⟨z, List.mem_filter.mpr ⟨hz, by simp⟩⟩

/-- If `(row, col) : C → Fin rows × Fin cols` is injective and `allC : List C` of length
`rows * cols` passes `checkNodup2D`, then `Fintype.card C = rows * cols`. -/
theorem card_eq_mul_of_checkNodup2D {C : Type*} [Fintype C] {rows cols : ℕ}
    {row : C → Fin rows} {col : C → Fin cols} {allC : List C}
    (hinj : ∀ x y : C, row x = row y → col x = col y → x = y)
    (hlen : allC.length = rows * cols)
    (hnodup : checkNodup2D rows cols row col allC = true) :
    Fintype.card C = rows * cols := by
  classical
  have hle : Fintype.card C ≤ rows * cols := by
    have hinj_prod : Function.Injective (fun x : C ↦ (row x, col x)) :=
      fun x y h ↦ hinj x y (congrArg Prod.fst h) (congrArg Prod.snd h)
    calc
      Fintype.card C ≤ Fintype.card (Fin rows × Fin cols) :=
        Fintype.card_le_of_injective _ hinj_prod
      _ = rows * cols := by simp
  have hall : allC.Nodup := nodup_of_checkNodup2D hnodup
  have hge : rows * cols ≤ Fintype.card C := by
    calc
      rows * cols = allC.length := hlen.symm
      _ = #allC.toFinset := (List.toFinset_card_of_nodup hall).symm
      _ ≤ Fintype.card C := Finset.card_le_univ allC.toFinset
  exact Nat.le_antisymm hle hge

/-- Under the hypotheses of `card_eq_mul_of_checkNodup2D`, `allC.toFinset = Finset.univ`. -/
theorem toFinset_eq_univ_of_checkNodup2D {C : Type*} [Fintype C] [DecidableEq C] {rows cols : ℕ}
    {row : C → Fin rows} {col : C → Fin cols} {allC : List C}
    (hinj : ∀ x y : C, row x = row y → col x = col y → x = y)
    (hlen : allC.length = rows * cols)
    (hnodup : checkNodup2D rows cols row col allC = true) :
    allC.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup (nodup_of_checkNodup2D hnodup), hlen,
    card_eq_mul_of_checkNodup2D hinj hlen hnodup]

private lemma isGridShape_foldr_addGrid2D {rows cols : ℕ} {gs : List (List (List ℕ))}
    (hgs : ∀ g ∈ gs, IsGridShape rows cols g) :
    IsGridShape rows cols (gs.foldr addGrid2D (initGrid2D rows cols)) := by
  induction gs with
  | nil => exact isGridShape_initGrid2D rows cols
  | cons g rest ih =>
    exact isGridShape_addGrid2D (hgs g List.mem_cons_self)
      (ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg'))

/-- `diffGrid2D rows cols row col mulC invC S` always has shape `rows × cols`. -/
lemma isGridShape_diffGrid2D {C : Type*} (rows cols : ℕ) (row : C → Fin rows)
    (col : C → Fin cols) (mulC : C → C → C) (invC : C → C) (S : List C) :
    IsGridShape rows cols (diffGrid2D rows cols row col mulC invC S) := by
  rw [diffGrid2D_def]
  apply isGridShape_foldr_addGrid2D
  intro g hg
  rcases List.mem_map.mp hg with ⟨x, _, rfl⟩
  exact isGridShape_countGrid2D rows cols row col _

private lemma card_singleton_product_filter {C : Type*} (x : C) (B : Finset C)
    (P : C × C → Prop) [DecidablePred P] :
    #((({x} : Finset C) ×ˢ B).filter P) = #(B.filter fun y ↦ P (x, y)) := by
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product, mem_singleton] at hp
    exact mem_filter.mpr ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : b₁ = b₂)
    rw [mem_filter, mem_product, mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) rfl
  · intro b hb
    rw [mem_filter] at hb
    exact ⟨(x, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self x, hb.1⟩, hb.2⟩, rfl⟩

private lemma card_insert_product_filter {C : Type*} [DecidableEq C] {x : C} {A B : Finset C}
    (hx : x ∉ A) (P : C × C → Prop) [DecidablePred P] :
    #(((insert x A) ×ˢ B).filter P) =
      #(B.filter fun y ↦ P (x, y)) + #((A ×ˢ B).filter P) := by
  have hunion : ((insert x A) ×ˢ B).filter P =
      ((({x} : Finset C) ×ˢ B).filter P) ∪ ((A ×ˢ B).filter P) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_insert, mem_union, mem_singleton]
    tauto
  have hdisj : Disjoint ((({x} : Finset C) ×ˢ B).filter P) ((A ×ˢ B).filter P) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    rw [mem_filter, mem_product, mem_singleton] at h1
    rw [mem_filter, mem_product] at h2
    exact hx (h1.1.1 ▸ h2.1.1)
  rw [hunion, card_union_of_disjoint hdisj, card_singleton_product_filter]

/-- Exact 2D-grid counting identity: when `S` is duplicate-free and `(row, col)` is jointly
injective, entry `(row z, col z)` of `diffGrid2D rows cols row col mulC invC S` equals
`#((S.toFinset ×ˢ S.toFinset).filter fun p ↦ mulC p.1 (invC p.2) = z)`. -/
theorem lookupGrid2D_diffGrid2D {C : Type*} [DecidableEq C] {rows cols : ℕ}
    {row : C → Fin rows} {col : C → Fin cols} {mulC : C → C → C} {invC : C → C}
    {S : List C} (hS : S.Nodup) (hinj : ∀ x y : C, row x = row y → col x = col y → x = y)
    (z : C) :
    lookupGrid2D (diffGrid2D rows cols row col mulC invC S) (row z).1 (col z).1 =
      #((S.toFinset ×ˢ S.toFinset).filter fun p ↦ mulC p.1 (invC p.2) = z) := by
  rw [diffGrid2D_def]
  suffices ∀ A : List C, A.Nodup →
      lookupGrid2D ((A.map fun x ↦
        countGrid2D rows cols row col (S.map fun y ↦ mulC x (invC y))).foldr
        addGrid2D (initGrid2D rows cols)) (row z).1 (col z).1 =
        #((A.toFinset ×ˢ S.toFinset).filter fun p ↦ mulC p.1 (invC p.2) = z) by
    exact this S hS
  intro A hA
  induction A with
  | nil => simp [lookupGrid2D_initGrid2D]
  | cons x xs ih =>
    rw [List.nodup_cons] at hA
    have hg1 := isGridShape_countGrid2D rows cols row col (S.map fun y ↦ mulC x (invC y))
    have hg2 : IsGridShape rows cols ((xs.map fun u ↦
        countGrid2D rows cols row col (S.map fun y ↦ mulC u (invC y))).foldr
        addGrid2D (initGrid2D rows cols)) := by
      apply isGridShape_foldr_addGrid2D
      intro g hg
      rcases List.mem_map.mp hg with ⟨u, _, rfl⟩
      exact isGridShape_countGrid2D rows cols row col _
    simp only [List.map_cons, List.foldr_cons]
    rw [lookupGrid2D_addGrid2D hg1 hg2 (row z).2 (col z).2, ih hA.2, List.toFinset_cons,
      card_insert_product_filter (by simpa using hA.1)]
    congr 1
    rw [lookupGrid2D_countGrid2D rows cols row col _ (row z).2 (col z).2, List.filter_map]
    have hpred : (fun y ↦ decide ((row (mulC x (invC y))).1 = (row z).1 ∧
        (col (mulC x (invC y))).1 = (col z).1)) =
        (fun y ↦ decide (mulC x (invC y) = z)) := by
      funext y
      simp [coord_eq_iff hinj]
    have hlen : (S.filter fun y ↦ decide (mulC x (invC y) = z)).length =
        #(S.toFinset.filter fun y ↦ mulC x (invC y) = z) := by
      have hcard := List.toFinset_card_of_nodup
        (hS.filter fun y ↦ decide (mulC x (invC y) = z))
      rw [List.toFinset_filter] at hcard
      simpa using hcard.symm
    simp only [Function.comp_def]
    rw [hpred, List.length_map]
    exact hlen

end Papers.arxiv_2406_09550
