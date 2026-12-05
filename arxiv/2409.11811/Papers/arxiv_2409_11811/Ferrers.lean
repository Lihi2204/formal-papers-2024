module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Selig and Haoyue Zhu,
"Abelian and stochastic sandpile models on complete bipartite graphs",
arXiv:2409.11811 (v1), https://arxiv.org/abs/2409.11811.
Original paper copyright (c) 2024 Thomas Selig and Haoyue Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2409_11811/README.md.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Papers.arxiv_2409_11811.StochasticRecurrence
public import Papers.arxiv_2409_11811.Polyomino

/-!
# Ferrers Diagrams, Legal `Shift`/`Add` Moves, and Stochastic Compatibility Bijections

Bijective descriptions of sorted and general stochastically recurrent sandpile configurations on
$K_{m, n}^0$ via compatible and compatible labelled pairs of Ferrers diagrams, canonical
equivalence with row-bounded `YoungDiagram`s, and the normal-form decomposition of legal
`Shift`/`Add` move sequences.

## Main declarations

- `FerrersDiagram`, `FerrersDiagram.area`, `FerrersDiagram.cells`,
  `FerrersDiagram.toYoungDiagram`, `FerrersDiagram.equivBoundedYoungDiagram`,
  `FerrersDiagram.card_equivBoundedYoungDiagram`, `FerrersLe`, `FerrersLe.colHeight`,
  `FerrersLe.borderPath`, `Ferrers`, `Ferrers.toFerrersLe`, `ferrersEx014`, `ferrersEx014_area`.
- `FerrersShiftStep`, `FerrersAddStep`, `FerrersLegalStep`, `IsCompatible`,
  `IsStronglyCompatible`, `isStronglyCompatible_iff_forall_le`,
  `isCompatible_iff_forall_prefix_le`, `isCompatible_iff_exists_shift_and_stronglyCompatible`,
  `LegalMoveSeq`, `LegalMoveSeq.addCount`, `LegalMoveSeq.area_eq_add_addCount`.
- `ferrersOfTop`, `topOfFerrers`, `topOfFerrers_eq_card_row_le`, `monotoneTopEquivFerrers`,
  `isStoRecBipartite_iff_isCompatible`, `stoSortedRecFerrersEquiv`,
  `level_eq_area_sub_stoSortedRecFerrersEquiv`, `level_eq_addCount_stoSortedRecFerrersEquiv`,
  `ex33StoSortedRec`, `ex33MoveSeq`, `ex33_properties`, `LabelledFerrersPair`,
  `stoRecLabelledFerrersEquiv`, `ex23LabelledFerrers`.

## Source correspondence

- `SSM_CompBip_ArXiv.tex` (`arXiv:2409.11811v1`):
  `\label{sec:Ferrers}`,
  `\label{def:comp_ASM}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11811

/-! ### 1. Ferrers diagrams `FerrersLe_{m, n}` and `Ferrers_{m, n}` -/

section FerrersDefs

/-- A **Ferrers diagram** with `n` rows (from bottom `0` to top `n - 1`), represented by its
weakly increasing row-length sequence `row : Fin n → ℕ`. -/
@[ext] structure FerrersDiagram (n : ℕ) : Type where
  /-- Number of left-aligned unit cells in row `j` (`0 ≤ j < n`, from bottom to top). -/
  row : Fin n → ℕ
  /-- Row lengths increase weakly from bottom to top. -/
  monotone_row : Monotone row
  deriving DecidableEq

/-- The **area** $\mathrm{Area}(F) = \sum_{j=0}^{n-1} F.\mathrm{row}(j)$ of a Ferrers diagram. -/
def FerrersDiagram.area {n : ℕ} (F : FerrersDiagram n) : ℕ := ∑ j : Fin n, F.row j

theorem FerrersDiagram.area_def {n : ℕ} (F : FerrersDiagram n) : F.area = ∑ j : Fin n, F.row j :=
  rfl

/-- Left-aligned unit grid cells `(x, y) ∈ ℕ × ℕ` (`0 ≤ y < n`, `0 ≤ x < F.row y`) of `F`. -/
def FerrersDiagram.cells {n : ℕ} (F : FerrersDiagram n) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin n)).biUnion fun j ↦
    (Finset.range (F.row j)).map ⟨fun x ↦ (x, j.1), fun _ _ h ↦ (Prod.mk.inj h).1⟩

theorem FerrersDiagram.cells_def {n : ℕ} (F : FerrersDiagram n) :
    F.cells = (Finset.univ : Finset (Fin n)).biUnion fun j ↦
      (Finset.range (F.row j)).map ⟨fun x ↦ (x, j.1), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := rfl

@[simp, grind =] theorem FerrersDiagram.mem_cells {n : ℕ} {F : FerrersDiagram n} {p : ℕ × ℕ} :
    p ∈ F.cells ↔ ∃ hy : p.2 < n, p.1 < F.row ⟨p.2, hy⟩ := by
  rcases p with ⟨x, y⟩
  simp only [FerrersDiagram.cells, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.mem_range]
  refine ⟨fun ⟨j, a, ha, heq⟩ ↦ ?_, fun ⟨hy, hx⟩ ↦ ⟨⟨y, hy⟩, x, hx, rfl⟩⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact ⟨j.2, ha⟩

/-- The cardinality of `F.cells` equals `F.area`. -/
@[simp] theorem FerrersDiagram.card_cells_eq_area {n : ℕ} (F : FerrersDiagram n) :
    F.cells.card = F.area := by
  rw [FerrersDiagram.cells, Finset.card_biUnion]
  · simp [FerrersDiagram.area]
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    rcases Finset.mem_map.mp hp₁ with ⟨_, -, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, -, heq⟩
    exact Fin.ext (Prod.mk.inj heq).2.symm

/-- Cell inclusion `F.cells ⊆ F'.cells` is equivalent to pointwise row dominance. -/
theorem FerrersDiagram.cells_subset_iff {n : ℕ} {F F' : FerrersDiagram n} :
    F.cells ⊆ F'.cells ↔ ∀ j : Fin n, F.row j ≤ F'.row j := by
  refine ⟨fun hsub j ↦ ?_, fun hle p hp ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hmem : (F'.row j, j.1) ∈ F.cells := FerrersDiagram.mem_cells.mpr ⟨j.2, hgt⟩
    rcases FerrersDiagram.mem_cells.mp (hsub hmem) with ⟨hy, hlt⟩
    rw [show (⟨j.1, hy⟩ : Fin n) = j from Fin.ext rfl] at hlt
    exact lt_irrefl _ hlt
  · rcases FerrersDiagram.mem_cells.mp hp with ⟨hy, hx⟩
    exact FerrersDiagram.mem_cells.mpr ⟨hy, hx.trans_le (hle ⟨p.2, hy⟩)⟩

/-- The finite type $\mathrm{Ferrers}_{\le m, n}$ of Ferrers diagrams with `n` rows and at most
`m` columns. -/
def FerrersLe (m n : ℕ) : Type := {F : FerrersDiagram n // ∀ j : Fin n, F.row j ≤ m}
  deriving DecidableEq

@[ext] theorem FerrersLe.ext {m n : ℕ} {F₁ F₂ : FerrersLe m n} (h : F₁.1.row = F₂.1.row) :
    F₁ = F₂ := Subtype.ext (FerrersDiagram.ext h)

/-- Every row of `F : FerrersLe m n` has at most `m` cells. -/
theorem FerrersLe.row_le {m n : ℕ} (F : FerrersLe m n) (j : Fin n) : F.1.row j ≤ m := F.2 j

/-- Equivalence between `FerrersLe m n` and monotone functions `Fin n → Fin (m + 1)`. -/
def ferrersLeEquivMonotoneFin (m n : ℕ) :
    FerrersLe m n ≃ {f : Fin n → Fin (m + 1) // Monotone f} where
  toFun F := ⟨fun j ↦ ⟨F.1.row j, Nat.lt_succ_of_le (F.2 j)⟩,
    fun _ _ hj ↦ Fin.mk_le_of_le_val (F.1.monotone_row hj)⟩
  invFun f := ⟨⟨fun j ↦ (f.1 j).1, fun _ _ hj ↦ f.2 hj⟩, fun j ↦ Nat.le_of_lt_succ (f.1 j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `FerrersLe m n`. -/
instance instFintypeFerrersLe (m n : ℕ) : Fintype (FerrersLe m n) :=
  Fintype.ofEquiv {f : Fin n → Fin (m + 1) // Monotone f} (ferrersLeEquivMonotoneFin m n).symm

/-- Number of cells in column `i : Fin m` of `F : FerrersLe m n`. -/
def FerrersLe.colHeight {m n : ℕ} (F : FerrersLe m n) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ i.1 < F.1.row j).card

theorem FerrersLe.colHeight_def {m n : ℕ} (F : FerrersLe m n) (i : Fin m) :
    F.colHeight i = (Finset.univ.filter fun j : Fin n ↦ i.1 < F.1.row j).card := rfl

/-- South-East border $\{N, E\}$ lattice path from `(0, 0)` to `(m, n)` of `F : FerrersLe m n`. -/
def FerrersLe.borderPath {m n : ℕ} (F : FerrersLe m n) : NEPath m n :=
  NEPath.ofNorthAbscissas F.1.row F.1.monotone_row F.row_le

theorem FerrersLe.borderPath_def {m n : ℕ} (F : FerrersLe m n) :
    F.borderPath = NEPath.ofNorthAbscissas F.1.row F.1.monotone_row F.row_le := rfl

@[simp] theorem FerrersLe.borderPath_northAbscissas {m n : ℕ} (F : FerrersLe m n) :
    F.borderPath.northAbscissas = F.1.row :=
  NEPath.northAbscissas_ofNorthAbscissas F.1.row F.1.monotone_row F.row_le

/-- The finite type $\mathrm{Ferrers}_{m, n}$ of Ferrers diagrams with `n` rows (`n ≥ 1`) and
exactly `m` columns (`row (n - 1) = m`). -/
def Ferrers (m n : ℕ) [NeZero n] : Type :=
  {F : FerrersDiagram n // F.row ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = m}
  deriving DecidableEq

@[ext] theorem Ferrers.ext {m n : ℕ} [NeZero n] {F₁ F₂ : Ferrers m n} (h : F₁.1.row = F₂.1.row) :
    F₁ = F₂ := Subtype.ext (FerrersDiagram.ext h)

/-- The top row `n - 1` of `F : Ferrers m n` has length `m`. -/
theorem Ferrers.row_last {m n : ℕ} [NeZero n] (F : Ferrers m n) :
    F.1.row ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = m := F.2

/-- Every row of `F : Ferrers m n` has at most `m` cells. -/
theorem Ferrers.row_le {m n : ℕ} [NeZero n] (F : Ferrers m n) (j : Fin n) : F.1.row j ≤ m :=
  (F.1.monotone_row (Fin.mk_le_of_le_val (Nat.le_sub_one_of_lt j.2))).trans_eq F.2

/-- Every `F : Ferrers m n` has area at least `m`. -/
theorem Ferrers.area_ge {m n : ℕ} [NeZero n] (F : Ferrers m n) : m ≤ F.1.area :=
  F.row_last.symm.trans_le (Finset.single_le_sum (f := F.1.row) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n)))

/-- Canonical inclusion $\mathrm{Ferrers}_{m, n} \hookrightarrow \mathrm{Ferrers}_{\le m, n}$. -/
def Ferrers.toFerrersLe {m n : ℕ} [NeZero n] (F : Ferrers m n) : FerrersLe m n :=
  ⟨F.1, F.row_le⟩

@[simp, grind =] theorem Ferrers.toFerrersLe_val {m n : ℕ} [NeZero n] (F : Ferrers m n) :
    F.toFerrersLe.1 = F.1 := rfl

/-- `Ferrers.toFerrersLe` is injective. -/
theorem Ferrers.toFerrersLe_injective (m n : ℕ) [NeZero n] :
    Function.Injective (Ferrers.toFerrersLe (m := m) (n := n)) :=
  fun _ _ h ↦ Ferrers.ext (congrArg (fun x ↦ x.1.row) h)

/-- Equivalence between `Ferrers m n` and the subtype of `FerrersLe m n` with top row `m`. -/
def ferrersEquivSubtypeFerrersLe (m n : ℕ) [NeZero n] :
    Ferrers m n ≃
      {F : FerrersLe m n // F.1.row ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = m} where
  toFun F := ⟨F.toFerrersLe, F.2⟩
  invFun F := ⟨F.1.1, F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `Ferrers m n`. -/
instance instFintypeFerrers (m n : ℕ) [NeZero n] : Fintype (Ferrers m n) :=
  Fintype.ofEquiv _ (ferrersEquivSubtypeFerrersLe m n).symm

/-- Concrete Ferrers diagram $F(0, 1, 4) \in \mathrm{Ferrers}_{4, 3}$. -/
def ferrersEx014 : Ferrers 4 3 := ⟨⟨![0, 1, 4], by decide⟩, rfl⟩

/-- The Ferrers diagram $F(0, 1, 4) \in \mathrm{Ferrers}_{4, 3}$ has area `5`. -/
theorem ferrersEx014_area : ferrersEx014.1.area = 5 := by decide

/-- Every `F : FerrersLe m n` has area at most `n * m`. -/
theorem FerrersLe.area_le {m n : ℕ} (F : FerrersLe m n) : F.1.area ≤ n * m := by
  rw [FerrersDiagram.area_def]
  exact (Finset.sum_le_sum fun j _ ↦ F.row_le j).trans_eq (by simp)

/-- Every `F : Ferrers m n` has area at most `n * m`. -/
theorem Ferrers.area_le {m n : ℕ} [NeZero n] (F : Ferrers m n) : F.1.area ≤ n * m :=
  F.toFerrersLe.area_le

/-- Canonical `YoungDiagram` associated to `F : FerrersDiagram n` by reversing the `n` rows from
bottom-to-top (`Fin n`) to top-to-bottom (`0 .. n - 1`). -/
def FerrersDiagram.toYoungDiagram {n : ℕ} (F : FerrersDiagram n) : YoungDiagram where
  cells := (Finset.univ : Finset (Fin n)).biUnion fun i ↦
    ({i.1} : Finset ℕ) ×ˢ Finset.range (F.row i.rev)
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_range] at hmem ⊢
    rcases hmem with ⟨k₂, rfl, hj₂⟩
    exact ⟨⟨i₁, hi.trans_lt k₂.2⟩, rfl,
      lt_of_le_of_lt hj (lt_of_lt_of_le hj₂ (F.monotone_row (Fin.rev_le_rev.mpr hi)))⟩

@[simp, grind =] theorem FerrersDiagram.mem_toYoungDiagram {n : ℕ} (F : FerrersDiagram n)
    {p : ℕ × ℕ} :
    p ∈ F.toYoungDiagram ↔ ∃ hi : p.1 < n, p.2 < F.row ⟨n - 1 - p.1, by omega⟩ := by
  rcases p with ⟨i, j⟩
  rw [← YoungDiagram.mem_cells]
  simp only [FerrersDiagram.toYoungDiagram, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl, hj⟩
    refine ⟨k.2, ?_⟩
    have hrev : (⟨n - 1 - k.1, by omega⟩ : Fin n) = k.rev :=
      Fin.ext (by
        simp only [Fin.val_rev]
        omega)
    rwa [hrev]
  · rintro ⟨hi, hj⟩
    refine ⟨⟨i, hi⟩, rfl, ?_⟩
    have hrev : (⟨i, hi⟩ : Fin n).rev = ⟨n - 1 - i, by omega⟩ :=
      Fin.ext (by
        simp only [Fin.val_rev]
        omega)
    rwa [hrev]

/-- Row lengths of `F.toYoungDiagram` in the first `n` rows reverse `F.row`. -/
theorem FerrersDiagram.rowLen_toYoungDiagram_of_lt {n : ℕ} (F : FerrersDiagram n)
    {i : ℕ} (hi : i < n) : F.toYoungDiagram.rowLen i = F.row ⟨n - 1 - i, by omega⟩ := by
  have hiff : ∀ j : ℕ, j < F.toYoungDiagram.rowLen i ↔ j < F.row ⟨n - 1 - i, by omega⟩ :=
    fun j ↦ by
      rw [← YoungDiagram.mem_iff_lt_rowLen, FerrersDiagram.mem_toYoungDiagram]
      exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨hi, hj⟩⟩
  have h1 := hiff (F.toYoungDiagram.rowLen i)
  have h2 := hiff (F.row ⟨n - 1 - i, by omega⟩)
  omega

/-- Row lengths of `F.toYoungDiagram` vanish at indices `i ≥ n`. -/
theorem FerrersDiagram.rowLen_toYoungDiagram_of_le {n : ℕ} (F : FerrersDiagram n)
    {i : ℕ} (hi : n ≤ i) : F.toYoungDiagram.rowLen i = 0 := by
  by_contra hne
  have hpos : 0 < F.toYoungDiagram.rowLen i := Nat.pos_of_ne_zero hne
  rw [← YoungDiagram.mem_iff_lt_rowLen, FerrersDiagram.mem_toYoungDiagram] at hpos
  rcases hpos with ⟨hlt, -⟩
  omega

/-- The cell cardinality of `F.toYoungDiagram` equals `F.area`. -/
@[simp] theorem FerrersDiagram.card_toYoungDiagram {n : ℕ} (F : FerrersDiagram n) :
    F.toYoungDiagram.card = F.area := by
  change F.toYoungDiagram.cells.card = F.area
  simp only [FerrersDiagram.toYoungDiagram]
  rw [Finset.card_biUnion]
  · simp only [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_range,
      FerrersDiagram.area_def]
    exact Equiv.sum_comp Fin.revPerm F.row
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    simp only [Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Fin.ext (hp₁.1.symm.trans hp₂.1)

/-- Canonical equivalence between `FerrersDiagram n` (`0 .. n - 1` from bottom to top) and
`YoungDiagram`s supported in the first `n` rows (`∀ i, n ≤ i → μ.rowLen i = 0`). -/
def FerrersDiagram.equivBoundedYoungDiagram (n : ℕ) :
    FerrersDiagram n ≃ {μ : YoungDiagram // ∀ i, n ≤ i → μ.rowLen i = 0} where
  toFun F := ⟨F.toYoungDiagram, fun _ hi ↦ F.rowLen_toYoungDiagram_of_le hi⟩
  invFun μ := ⟨fun j ↦ μ.1.rowLen (n - 1 - j.1), fun j₁ j₂ hj ↦ by
    have : j₁.1 ≤ j₂.1 := hj
    exact μ.1.rowLen_anti (n - 1 - j₂.1) (n - 1 - j₁.1) (by omega)⟩
  left_inv F := by
    ext j
    change F.toYoungDiagram.rowLen (n - 1 - j.1) = F.row j
    rw [F.rowLen_toYoungDiagram_of_lt (by
      have := j.2
      omega)]
    congr 1
    ext
    dsimp
    have := j.2
    omega
  right_inv μ := by
    apply Subtype.ext
    apply SetLike.ext
    rintro ⟨i, j⟩
    let G : FerrersDiagram n := ⟨fun k : Fin n ↦ μ.1.rowLen (n - 1 - k.1), fun j₁ j₂ hj ↦ by
      have : j₁.1 ≤ j₂.1 := hj
      exact μ.1.rowLen_anti (n - 1 - j₂.1) (n - 1 - j₁.1) (by omega)⟩
    change (i, j) ∈ G.toYoungDiagram ↔ (i, j) ∈ μ.1
    rw [FerrersDiagram.mem_toYoungDiagram, YoungDiagram.mem_iff_lt_rowLen]
    by_cases hi : i < n
    · refine ⟨?_, ?_⟩
      · rintro ⟨_, hj⟩
        dsimp [G] at hj
        rwa [show n - 1 - (n - 1 - i) = i by omega] at hj
      · intro hj
        refine ⟨hi, ?_⟩
        dsimp [G]
        rwa [show n - 1 - (n - 1 - i) = i by omega]
    · refine ⟨fun ⟨hlt, _⟩ ↦ by omega, fun hj ↦ ?_⟩
      rw [μ.2 i (by omega)] at hj
      omega

theorem FerrersDiagram.equivBoundedYoungDiagram_val {n : ℕ} (F : FerrersDiagram n) :
    (FerrersDiagram.equivBoundedYoungDiagram n F).1 = F.toYoungDiagram := rfl

/-- Area preservation under `FerrersDiagram.equivBoundedYoungDiagram`. -/
@[simp] theorem FerrersDiagram.card_equivBoundedYoungDiagram {n : ℕ} (F : FerrersDiagram n) :
    (FerrersDiagram.equivBoundedYoungDiagram n F).1.card = F.area := F.card_toYoungDiagram

end FerrersDefs

/-! ### 2. Legal `Shift` and `Add` moves, compatibility, and strong compatibility -/

section Compatibility

/-- A legal **`Shift` operation** shifts one cell from row `p` to a lower row `p' < p` while
preserving the Ferrers diagram property. -/
def FerrersShiftStep {n : ℕ} (F F' : FerrersDiagram n) : Prop :=
  ∃ p' p : Fin n, p' < p ∧ 1 ≤ F.row p ∧
    F'.row = Function.update (Function.update F.row p (F.row p - 1)) p' (F.row p' + 1)

theorem ferrersShiftStep_def {n : ℕ} (F F' : FerrersDiagram n) :
    FerrersShiftStep F F' = (∃ p' p : Fin n, p' < p ∧ 1 ≤ F.row p ∧
      F'.row = Function.update (Function.update F.row p (F.row p - 1)) p' (F.row p' + 1)) := rfl

@[grind =] theorem ferrersShiftStep_iff {n : ℕ} {F F' : FerrersDiagram n} :
    FerrersShiftStep F F' ↔ ∃ p' p : Fin n, p' < p ∧ 1 ≤ F.row p ∧
      F'.row = Function.update (Function.update F.row p (F.row p - 1)) p' (F.row p' + 1) :=
  Iff.rfl

/-- A legal **`Add` operation** appends one cell to some row `p` while preserving monotonicity. -/
def FerrersAddStep {n : ℕ} (F F' : FerrersDiagram n) : Prop :=
  ∃ p : Fin n, F'.row = Function.update F.row p (F.row p + 1)

theorem ferrersAddStep_def {n : ℕ} (F F' : FerrersDiagram n) :
    FerrersAddStep F F' = (∃ p : Fin n, F'.row = Function.update F.row p (F.row p + 1)) := rfl

@[grind =] theorem ferrersAddStep_iff {n : ℕ} {F F' : FerrersDiagram n} :
    FerrersAddStep F F' ↔ ∃ p : Fin n, F'.row = Function.update F.row p (F.row p + 1) := Iff.rfl

/-- Combined legal step (`Shift` or `Add`) on `FerrersDiagram n`. -/
def FerrersLegalStep {n : ℕ} (F F' : FerrersDiagram n) : Prop :=
  FerrersShiftStep F F' ∨ FerrersAddStep F F'

theorem ferrersLegalStep_def {n : ℕ} (F F' : FerrersDiagram n) :
    FerrersLegalStep F F' = (FerrersShiftStep F F' ∨ FerrersAddStep F F') := rfl

/-- Every `Shift` step is a `FerrersLegalStep`. -/
theorem FerrersShiftStep.ferrersLegalStep {n : ℕ} {F F' : FerrersDiagram n}
    (h : FerrersShiftStep F F') : FerrersLegalStep F F' := Or.inl h

/-- Every `Add` step is a `FerrersLegalStep`. -/
theorem FerrersAddStep.ferrersLegalStep {n : ℕ} {F F' : FerrersDiagram n}
    (h : FerrersAddStep F F') : FerrersLegalStep F F' := Or.inr h

/-- Ordered pair `(F, F')` is **compatible** if `F'` is reachable from `F` via legal `Shift` and
`Add` moves. -/
def IsCompatible {n : ℕ} (F F' : FerrersDiagram n) : Prop :=
  Relation.ReflTransGen FerrersLegalStep F F'

theorem isCompatible_def {n : ℕ} (F F' : FerrersDiagram n) :
    IsCompatible F F' = Relation.ReflTransGen FerrersLegalStep F F' := rfl

/-- Ordered pair `(F, F')` is **strongly compatible** if `F'` is reachable from `F` via legal
`Add` moves alone. -/
def IsStronglyCompatible {n : ℕ} (F F' : FerrersDiagram n) : Prop :=
  Relation.ReflTransGen FerrersAddStep F F'

theorem isStronglyCompatible_def {n : ℕ} (F F' : FerrersDiagram n) :
    IsStronglyCompatible F F' = Relation.ReflTransGen FerrersAddStep F F' := rfl

private theorem reflTransGen_imp {α : Type*} {r s : α → α → Prop}
    (himp : ∀ a b, r a b → s a b) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (himp _ _ hs)

/-- Every strongly compatible pair of Ferrers diagrams is compatible. -/
theorem IsStronglyCompatible.isCompatible {n : ℕ} {F F' : FerrersDiagram n}
    (h : IsStronglyCompatible F F') : IsCompatible F F' :=
  reflTransGen_imp (fun _ _ ↦ Or.inr) h

private theorem sum_update_shift {n : ℕ} {f : Fin n → ℕ} {p' p : Fin n}
    (hlt : p' < p) (hp : 1 ≤ f p) (S : Finset (Fin n)) (w : Fin n → ℕ) :
    (∑ j ∈ S, Function.update (Function.update f p (f p - 1)) p' (f p' + 1) j * w j) +
        (if p ∈ S then w p else 0) =
      (∑ j ∈ S, f j * w j) + (if p' ∈ S then w p' else 0) := by
  have hpt : ∀ j ∈ S,
      Function.update (Function.update f p (f p - 1)) p' (f p' + 1) j * w j +
          (if j = p then w p else 0) = f j * w j + (if j = p' then w p' else 0) := by
    intro j _
    by_cases hjp' : j = p'
    · rw [hjp']
      simp only [Function.update_self, hlt.ne, ↓reduceIte]
      ring
    · by_cases hjp : j = p
      · rw [hjp]
        simp only [Function.update_of_ne hlt.ne', Function.update_self, hlt.ne',
          ↓reduceIte, add_zero]
        rw [show (f p - 1) * w p + w p = ((f p - 1) + 1) * w p by ring, Nat.sub_add_cancel hp]
      · simp [hjp', hjp]
  have hsum := Finset.sum_congr rfl hpt
  rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    at hsum

/-- A legal `Shift` operation leaves `area` unchanged. -/
theorem area_eq_of_ferrersShiftStep {n : ℕ} {F F' : FerrersDiagram n}
    (h : FerrersShiftStep F F') : F'.area = F.area := by
  rcases h with ⟨p', p, hlt, hp, hrow⟩
  have hbal := sum_update_shift hlt hp Finset.univ (fun _ ↦ 1)
  simp only [← hrow, mul_one, Finset.mem_univ, ↓reduceIte] at hbal
  rw [FerrersDiagram.area_def, FerrersDiagram.area_def]
  omega

/-- A legal `Shift` operation preserves any uniform upper bound `m` on row lengths. -/
theorem row_le_of_ferrersShiftStep {n m : ℕ} {F F' : FerrersDiagram n}
    (h : FerrersShiftStep F F') (hle : ∀ j : Fin n, F.row j ≤ m) (j : Fin n) : F'.row j ≤ m := by
  rcases h with ⟨p', p, hlt, _, hrow⟩
  have hFp : F'.row p = F.row p - 1 := by
    rw [hrow, Function.update_of_ne hlt.ne', Function.update_self]
  by_cases hjp' : j = p'
  · subst hjp'
    exact (F'.monotone_row hlt.le).trans (hFp ▸ (Nat.sub_le _ _).trans (hle p))
  · by_cases hjp : j = p
    · subst hjp
      exact hFp ▸ (Nat.sub_le _ _).trans (hle j)
    · rw [hrow, Function.update_of_ne hjp', Function.update_of_ne hjp]
      exact hle j

/-- A legal `Shift` operation never decreases any bottom-up prefix sum. -/
theorem prefix_sum_le_of_ferrersShiftStep {n : ℕ} {F F' : FerrersDiagram n}
    (h : FerrersShiftStep F F') (j : Fin n) :
    (∑ r ∈ Finset.univ.filter (· ≤ j), F.row r) ≤
      (∑ r ∈ Finset.univ.filter (· ≤ j), F'.row r) := by
  rcases h with ⟨p', p, hlt, hp, hrow⟩
  set S := Finset.univ.filter (fun r : Fin n ↦ r ≤ j)
  have hbal := sum_update_shift hlt hp S (fun _ ↦ 1)
  simp only [← hrow, mul_one] at hbal
  by_cases hpS : p ∈ S
  · have hp'S : p' ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le.trans (Finset.mem_filter.mp hpS).2⟩
    simp only [hpS, hp'S, ↓reduceIte] at hbal
    omega
  · simp only [hpS, ↓reduceIte, add_zero] at hbal
    omega

/-- A legal `Shift` operation strictly decreases $\sum_{j=0}^{n-1} F.\mathrm{row}(j) \cdot j$. -/
theorem moment_lt_of_ferrersShiftStep {n : ℕ} {F F' : FerrersDiagram n}
    (h : FerrersShiftStep F F') :
    (∑ j : Fin n, F'.row j * j.1) < (∑ j : Fin n, F.row j * j.1) := by
  rcases h with ⟨p', p, hlt, hp, hrow⟩
  have hbal := sum_update_shift hlt hp Finset.univ (fun j ↦ j.1)
  simp only [← hrow, Finset.mem_univ, ↓reduceIte] at hbal
  have : p'.1 < p.1 := hlt
  omega

/-- A legal `Add` operation increases `area` by `1`. -/
theorem area_eq_add_one_of_ferrersAddStep {n : ℕ} {F F' : FerrersDiagram n}
    (h : FerrersAddStep F F') : F'.area = F.area + 1 := by
  rcases h with ⟨p, hrow⟩
  have hpt : ∀ j : Fin n, F'.row j = F.row j + if j = p then 1 else 0 := fun j ↦ by
    rw [hrow]
    by_cases hjp : j = p <;> simp [hjp]
  rw [FerrersDiagram.area_def, FerrersDiagram.area_def,
    Finset.sum_congr rfl (fun j _ ↦ hpt j), Finset.sum_add_distrib]
  simp

/-- A legal `Add` operation dominates `F.row` pointwise. -/
theorem row_le_of_ferrersAddStep {n : ℕ} {F F' : FerrersDiagram n}
    (h : FerrersAddStep F F') (j : Fin n) : F.row j ≤ F'.row j := by
  rcases h with ⟨p, hrow⟩
  rw [hrow]
  by_cases hjp : j = p <;> simp [hjp]

/-- A legal `Add` operation never decreases any bottom-up prefix sum. -/
theorem prefix_sum_le_of_ferrersAddStep {n : ℕ} {F F' : FerrersDiagram n}
    (h : FerrersAddStep F F') (j : Fin n) :
    (∑ r ∈ Finset.univ.filter (· ≤ j), F.row r) ≤
      (∑ r ∈ Finset.univ.filter (· ≤ j), F'.row r) :=
  Finset.sum_le_sum fun r _ ↦ row_le_of_ferrersAddStep h r

/-- Bounded `Add`-chain construction: whenever `∀ j, F.row j ≤ F'.row j`, `F'` is reachable from
`F` by legal `Add` steps whose intermediate diagrams satisfy `F.row j ≤ G.row j ≤ F'.row j`. -/
theorem reflTransGen_bounded_add_of_forall_le {n : ℕ} {F F' : FerrersDiagram n}
    (hle : ∀ j : Fin n, F.row j ≤ F'.row j) :
    Relation.ReflTransGen
      (fun G₁ G₂ : FerrersDiagram n ↦
        FerrersAddStep G₁ G₂ ∧ (∀ j, F.row j ≤ G₂.row j) ∧ (∀ j, G₂.row j ≤ F'.row j))
      F F' := by
  suffices ∀ (d : ℕ) (G : FerrersDiagram n),
      (∀ j, F.row j ≤ G.row j) → (∀ j, G.row j ≤ F'.row j) →
      (∑ j : Fin n, (F'.row j - G.row j)) = d →
      Relation.ReflTransGen
        (fun G₁ G₂ : FerrersDiagram n ↦
          FerrersAddStep G₁ G₂ ∧ (∀ j, F.row j ≤ G₂.row j) ∧ (∀ j, G₂.row j ≤ F'.row j))
        G F' from
    this (∑ j : Fin n, (F'.row j - F.row j)) F (fun _ ↦ le_rfl) hle rfl
  intro d
  induction d with
  | zero =>
    intro G _ hGF' hsum
    have hG_eq : G = F' := FerrersDiagram.ext (funext fun j ↦ by
      have h0 := Finset.sum_eq_zero_iff.mp hsum j (Finset.mem_univ j)
      have hj := hGF' j
      omega)
    exact hG_eq ▸ .refl
  | succ d ih =>
    intro G hFG hGF' hsum
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ G.row j < F'.row j)
    have hS : S.Nonempty := by
      by_contra hSe
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hSe
      have h0 : ∑ j : Fin n, (F'.row j - G.row j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have := hSe (Finset.mem_univ j)
          omega
      omega
    let p : Fin n := S.max' hS
    have hp_lt : G.row p < F'.row p := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    let row₁ : Fin n → ℕ := Function.update G.row p (G.row p + 1)
    have hmono₁ : Monotone row₁ := monotone_iff_forall_lt.mpr fun j₁ j₂ hj ↦ by
      by_cases hj₂p : j₂ = p
      · subst hj₂p
        simp only [row₁, Function.update_self, Function.update_of_ne hj.ne]
        exact (G.monotone_row hj.le).trans (Nat.le_succ _)
      · by_cases hj₁p : j₁ = p
        · subst hj₁p
          have hj₂_notS : j₂ ∉ S := fun hmem ↦ not_le_of_gt hj (S.le_max' j₂ hmem)
          have hj₂_eq : G.row j₂ = F'.row j₂ := by
            have h1 := hGF' j₂
            have h2 : ¬ (G.row j₂ < F'.row j₂) :=
              fun hlt ↦ hj₂_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hlt⟩)
            omega
          simp only [row₁, Function.update_self, Function.update_of_ne hj₂p]
          have hF'_mono := F'.monotone_row hj.le
          omega
        · simp only [row₁, Function.update_of_ne hj₁p, Function.update_of_ne hj₂p]
          exact G.monotone_row hj.le
    let G₁ : FerrersDiagram n := ⟨row₁, hmono₁⟩
    have hstep_add : FerrersAddStep G G₁ := ⟨p, rfl⟩
    have hFG₁ : ∀ j, F.row j ≤ G₁.row j :=
      fun j ↦ (hFG j).trans (row_le_of_ferrersAddStep hstep_add j)
    have hG₁F' : ∀ j, G₁.row j ≤ F'.row j := fun j ↦ by
      change Function.update G.row p (G.row p + 1) j ≤ F'.row j
      by_cases hjp : j = p
      · subst j
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hjp]
        exact hGF' j
    have hsum₁ : ∑ j : Fin n, (F'.row j - G₁.row j) = d := by
      have hpt : ∀ j : Fin n,
          (F'.row j - G₁.row j) + (if j = p then 1 else 0) = F'.row j - G.row j := fun j ↦ by
        change (F'.row j - Function.update G.row p (G.row p + 1) j) +
          (if j = p then 1 else 0) = F'.row j - G.row j
        by_cases hjp : j = p
        · subst j
          simp only [Function.update_self, ↓reduceIte]
          omega
        · simp [hjp]
      have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ hpt j
      rw [Finset.sum_add_distrib, Fintype.sum_ite_eq'] at hs
      omega
    exact .head ⟨hstep_add, hFG₁, hG₁F'⟩ (ih G₁ hFG₁ hG₁F' hsum₁)

/-- **Pointwise row-dominance characterisation of strong compatibility**: `(F, F')` is strongly
compatible if and only if `F.row j ≤ F'.row j` for every `j : Fin n`. -/
theorem isStronglyCompatible_iff_forall_le {n : ℕ} (F F' : FerrersDiagram n) :
    IsStronglyCompatible F F' ↔ ∀ j : Fin n, F.row j ≤ F'.row j := by
  refine ⟨fun h ↦ ?_, fun hle ↦ reflTransGen_imp (fun _ _ hs ↦ hs.1)
    (reflTransGen_bounded_add_of_forall_le hle)⟩
  induction h with
  | refl => exact fun _ ↦ le_rfl
  | tail _ hstep ih => exact fun j ↦ (ih j).trans (row_le_of_ferrersAddStep hstep j)

/-- Computable decidability of `IsStronglyCompatible`. -/
instance instDecidableRelIsStronglyCompatible (n : ℕ) :
    DecidableRel (IsStronglyCompatible (n := n)) :=
  fun F F' ↦ decidable_of_iff _ (isStronglyCompatible_iff_forall_le F F').symm

/-- Normal-form `Shift`-phase reduction: whenever $\sum_{r \le j} F.\mathrm{row}(r) \le
\sum_{r \le j} F'.\mathrm{row}(r)$ for all `j`, there exists `G` reachable from `F` using `Shift`
steps alone such that `∀ j, G.row j ≤ F'.row j`. -/
theorem exists_shift_chain_to_le_of_forall_prefix_le {n : ℕ} {F F' : FerrersDiagram n}
    (hpref : ∀ j : Fin n,
      (∑ r ∈ Finset.univ.filter (· ≤ j), F.row r) ≤
        (∑ r ∈ Finset.univ.filter (· ≤ j), F'.row r)) :
    ∃ G : FerrersDiagram n,
      Relation.ReflTransGen FerrersShiftStep F G ∧ ∀ j : Fin n, G.row j ≤ F'.row j := by
  suffices ∀ (M : ℕ) (H : FerrersDiagram n),
      (∑ j : Fin n, H.row j * j.1) = M →
      (∀ j : Fin n,
        (∑ r ∈ Finset.univ.filter (· ≤ j), H.row r) ≤
          (∑ r ∈ Finset.univ.filter (· ≤ j), F'.row r)) →
      ∃ G : FerrersDiagram n,
        Relation.ReflTransGen FerrersShiftStep H G ∧ ∀ j : Fin n, G.row j ≤ F'.row j from
    this (∑ j : Fin n, F.row j * j.1) F rfl hpref
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro H hM hHpref
    by_cases hle : ∀ j : Fin n, H.row j ≤ F'.row j
    · exact ⟨H, .refl, hle⟩
    · let Bad : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ F'.row j < H.row j)
      have hBad : Bad.Nonempty := by
        push Not at hle
        rcases hle with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let p : Fin n := Bad.min' hBad
      have hp_mem : p ∈ Bad := Finset.min'_mem Bad hBad
      have hp_bad : F'.row p < H.row p := (Finset.mem_filter.mp hp_mem).2
      have hlt_p_le : ∀ q : Fin n, q < p → H.row q ≤ F'.row q := fun q hqp ↦ by
        by_contra hgt
        push Not at hgt
        exact not_le_of_gt hqp (Bad.min'_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hgt⟩))
      let Good : Finset (Fin n) := Finset.univ.filter (fun q : Fin n ↦ q < p ∧ H.row q < F'.row q)
      have hGood : Good.Nonempty := by
        by_contra hGe
        rw [Finset.not_nonempty_iff_eq_empty] at hGe
        have hsum_lt : (∑ r ∈ Finset.univ.filter (· ≤ p), F'.row r) <
            (∑ r ∈ Finset.univ.filter (· ≤ p), H.row r) := by
          refine Finset.sum_lt_sum (fun r hr ↦ ?_)
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl⟩, hp_bad⟩
          rcases eq_or_lt_of_le (Finset.mem_filter.mp hr).2 with rfl | hrp
          · exact hp_bad.le
          · have h1 := hlt_p_le r hrp
            have h2 : ¬ (H.row r < F'.row r) := fun hlt ↦ Finset.notMem_empty r
              (hGe ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrp, hlt⟩)
            omega
        exact not_le_of_gt hsum_lt (hHpref p)
      let p' : Fin n := Good.max' hGood
      have hp'_mem : p' ∈ Good := Finset.max'_mem Good hGood
      obtain ⟨hp'_lt_p, hp'_good⟩ := (Finset.mem_filter.mp hp'_mem).2
      have hmid_eq : ∀ q : Fin n, p' < q → q < p → H.row q = F'.row q := fun q hp'q hqp ↦ by
        have h1 := hlt_p_le q hqp
        have h2 : ¬ (H.row q < F'.row q) := fun hlt ↦
          not_le_of_gt hp'q (Good.le_max' q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp, hlt⟩))
        omega
      have hgap : H.row p' + 2 ≤ H.row p := by
        have := F'.monotone_row hp'_lt_p.le
        omega
      let row₁ : Fin n → ℕ :=
        Function.update (Function.update H.row p (H.row p - 1)) p' (H.row p' + 1)
      have hrow₁ : ∀ j : Fin n,
          row₁ j = if j = p' then H.row p' + 1 else if j = p then H.row p - 1 else H.row j := by
        intro j
        by_cases h1 : j = p'
        · subst j
          simp [row₁]
        · by_cases h2 : j = p
          · subst j
            simp [row₁, hp'_lt_p.ne']
          · simp [row₁, h1, h2]
      have hmono₁ : Monotone row₁ := monotone_iff_forall_lt.mpr fun j₁ j₂ hj ↦ by
        rw [hrow₁ j₁, hrow₁ j₂]
        by_cases hj₂p' : j₂ = p'
        · subst j₂
          simp only [↓reduceIte, hj.ne, (hj.trans hp'_lt_p).ne]
          exact (H.monotone_row hj.le).trans (Nat.le_succ _)
        · by_cases hj₁p : j₁ = p
          · subst j₁
            simp only [hp'_lt_p.ne', ↓reduceIte, (hp'_lt_p.trans hj).ne', hj.ne']
            exact (Nat.sub_le _ _).trans (H.monotone_row hj.le)
          · by_cases hj₁p' : j₁ = p'
            · subst j₁
              by_cases hj₂p : j₂ = p
              · subst j₂
                simp only [↓reduceIte, hp'_lt_p.ne']
                omega
              · simp only [↓reduceIte, hj₂p', hj₂p]
                rcases lt_or_gt_of_ne hj₂p with hj₂_lt_p | hp_lt_j₂
                · have := hmid_eq j₂ hj hj₂_lt_p
                  have := F'.monotone_row hj.le
                  omega
                · have := H.monotone_row hp_lt_j₂.le
                  omega
            · by_cases hj₂p : j₂ = p
              · subst j₂
                simp only [hj₁p', hj₁p, hp'_lt_p.ne', ↓reduceIte]
                have := hlt_p_le j₁ hj
                have := F'.monotone_row hj.le
                omega
              · simp only [hj₁p', hj₁p, hj₂p', hj₂p, ↓reduceIte]
                exact H.monotone_row hj.le
      let H₁ : FerrersDiagram n := ⟨row₁, hmono₁⟩
      have hshift : FerrersShiftStep H H₁ := ⟨p', p, hp'_lt_p, by omega, rfl⟩
      have hH₁_pref : ∀ j : Fin n,
          (∑ r ∈ Finset.univ.filter (· ≤ j), H₁.row r) ≤
            (∑ r ∈ Finset.univ.filter (· ≤ j), F'.row r) := fun j ↦ by
        rcases lt_or_ge j p with hjp | hpj
        · refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrp : r < p := (Finset.mem_filter.mp hr).2.trans_lt hjp
          change row₁ r ≤ F'.row r
          rw [hrow₁ r]
          by_cases hrp' : r = p'
          · subst r
            simp only [↓reduceIte]
            omega
          · simp only [hrp', hrp.ne, ↓reduceIte]
            exact hlt_p_le r hrp
        · have hbal := sum_update_shift hp'_lt_p (f := H.row) (by omega)
            (Finset.univ.filter (· ≤ j)) (fun _ ↦ 1)
          have hp_in : p ∈ Finset.univ.filter (· ≤ j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpj⟩
          have hp'_in : p' ∈ Finset.univ.filter (· ≤ j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ p', hp'_lt_p.le.trans hpj⟩
          simp only [mul_one] at hbal
          rw [show (if p ∈ Finset.univ.filter (· ≤ j) then 1 else 0) = 1 by simp [hp_in],
            show (if p' ∈ Finset.univ.filter (· ≤ j) then 1 else 0) = 1 by simp [hp'_in]] at hbal
          change (∑ r ∈ Finset.univ.filter (· ≤ j), row₁ r) + 1 =
            (∑ r ∈ Finset.univ.filter (· ≤ j), H.row r) + 1 at hbal
          change (∑ r ∈ Finset.univ.filter (· ≤ j), row₁ r) ≤ _
          have := hHpref j
          omega
      obtain ⟨G, hHG, hG_le⟩ := ih _ (hM ▸ moment_lt_of_ferrersShiftStep hshift) H₁ rfl hH₁_pref
      exact ⟨G, .head hshift hHG, hG_le⟩

/-- **Prefix-dominance characterisation of Ferrers diagram compatibility**: `(F, F')` is
compatible if and only if $\sum_{r \le j} F.\mathrm{row}(r) \le \sum_{r \le j} F'.\mathrm{row}(r)$
for every `j : Fin n`. -/
theorem isCompatible_iff_forall_prefix_le {n : ℕ} (F F' : FerrersDiagram n) :
    IsCompatible F F' ↔ ∀ j : Fin n,
      (∑ r ∈ Finset.univ.filter (· ≤ j), F.row r) ≤
        (∑ r ∈ Finset.univ.filter (· ≤ j), F'.row r) := by
  constructor
  · intro h
    induction h with
    | refl => exact fun _ ↦ le_rfl
    | tail _ hstep ih =>
      intro j
      rcases hstep with hs | ha
      · exact (ih j).trans (prefix_sum_le_of_ferrersShiftStep hs j)
      · exact (ih j).trans (prefix_sum_le_of_ferrersAddStep ha j)
  · intro hpref
    obtain ⟨G, hFG, hGF'⟩ := exists_shift_chain_to_le_of_forall_prefix_le hpref
    exact (reflTransGen_imp (fun _ _ hs ↦ Or.inl hs) hFG).trans
      (((isStronglyCompatible_iff_forall_le G F').mpr hGF').isCompatible)

/-- **Normal-form decomposition of compatibility (`Shift`-phase followed by `Add`-phase)**:
`(F, F')` is compatible if and only if there exists an intermediate Ferrers diagram `G` obtained
from `F` using `Shift` moves alone such that `(G, F')` is strongly compatible (`Add` moves alone).
-/
theorem isCompatible_iff_exists_shift_and_stronglyCompatible {n : ℕ} (F F' : FerrersDiagram n) :
    IsCompatible F F' ↔
      ∃ G : FerrersDiagram n,
        Relation.ReflTransGen FerrersShiftStep F G ∧ IsStronglyCompatible G F' := by
  constructor
  · intro hcomp
    obtain ⟨G, hFG, hGF'⟩ :=
      exists_shift_chain_to_le_of_forall_prefix_le
        ((isCompatible_iff_forall_prefix_le F F').mp hcomp)
    exact ⟨G, hFG, (isStronglyCompatible_iff_forall_le G F').mpr hGF'⟩
  · rintro ⟨G, hFG, hGF'⟩
    exact (reflTransGen_imp (fun _ _ hs ↦ Or.inl hs) hFG).trans hGF'.isCompatible

/-- Computable decidability of `IsCompatible`. -/
instance instDecidableRelIsCompatible (n : ℕ) : DecidableRel (IsCompatible (n := n)) :=
  fun F F' ↦ decidable_of_iff _ (isCompatible_iff_forall_prefix_le F F').symm

/-- Every compatible pair `(F, F')` satisfies `F.area ≤ F'.area`. -/
theorem area_le_of_isCompatible {n : ℕ} {F F' : FerrersDiagram n} (h : IsCompatible F F') :
    F.area ≤ F'.area := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rcases hstep with hs | ha
    · rw [area_eq_of_ferrersShiftStep hs]
      exact ih
    · rw [area_eq_add_one_of_ferrersAddStep ha]
      omega

/-- No pair of Ferrers diagrams is simultaneously related by a `Shift` step and an `Add` step. -/
theorem not_ferrersShiftStep_and_ferrersAddStep {n : ℕ} {F F' : FerrersDiagram n} :
    ¬ (FerrersShiftStep F F' ∧ FerrersAddStep F F') := by
  rintro ⟨hs, ha⟩
  have := area_eq_of_ferrersShiftStep hs
  have := area_eq_add_one_of_ferrersAddStep ha
  omega

/-- Single tagged legal move (`shift` or `add`) between `F` and `F'`. -/
inductive FerrersMoveStep {n : ℕ} : FerrersDiagram n → FerrersDiagram n → Type
  | shift {F F' : FerrersDiagram n} (h : FerrersShiftStep F F') : FerrersMoveStep F F'
  | add {F F' : FerrersDiagram n} (h : FerrersAddStep F F') : FerrersMoveStep F F'

/-- Typed finite sequence of legal `Shift` and `Add` moves transforming `F` into `F'`. -/
inductive LegalMoveSeq {n : ℕ} : FerrersDiagram n → FerrersDiagram n → Type
  | nil (F : FerrersDiagram n) : LegalMoveSeq F F
  | cons {F₁ F₂ F₃ : FerrersDiagram n} (step : FerrersMoveStep F₁ F₂)
      (rest : LegalMoveSeq F₂ F₃) : LegalMoveSeq F₁ F₃

/-- Number of `Add` operations in `seq : LegalMoveSeq F F'`. -/
def LegalMoveSeq.addCount {n : ℕ} : {F F' : FerrersDiagram n} → LegalMoveSeq F F' → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (.shift _) rest => rest.addCount
  | _, _, .cons (.add _) rest => rest.addCount + 1

/-- Number of `Shift` operations in `seq : LegalMoveSeq F F'`. -/
def LegalMoveSeq.shiftCount {n : ℕ} : {F F' : FerrersDiagram n} → LegalMoveSeq F F' → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (.shift _) rest => rest.shiftCount + 1
  | _, _, .cons (.add _) rest => rest.shiftCount

@[simp] theorem LegalMoveSeq.addCount_nil {n : ℕ} (F : FerrersDiagram n) :
    (LegalMoveSeq.nil F).addCount = 0 := rfl

@[simp] theorem LegalMoveSeq.addCount_cons_shift {n : ℕ} {F₁ F₂ F₃ : FerrersDiagram n}
    (hs : FerrersShiftStep F₁ F₂) (rest : LegalMoveSeq F₂ F₃) :
    (LegalMoveSeq.cons (.shift hs) rest).addCount = rest.addCount := rfl

@[simp] theorem LegalMoveSeq.addCount_cons_add {n : ℕ} {F₁ F₂ F₃ : FerrersDiagram n}
    (ha : FerrersAddStep F₁ F₂) (rest : LegalMoveSeq F₂ F₃) :
    (LegalMoveSeq.cons (.add ha) rest).addCount = rest.addCount + 1 := rfl

/-- Along any legal move sequence `seq : LegalMoveSeq F F'`, `F.area + seq.addCount = F'.area`. -/
theorem LegalMoveSeq.area_add_addCount {n : ℕ} {F F' : FerrersDiagram n}
    (seq : LegalMoveSeq F F') : F.area + seq.addCount = F'.area := by
  induction seq with
  | nil _ => simp [LegalMoveSeq.addCount]
  | cons step _ ih =>
    cases step with
    | shift hs =>
      simp only [LegalMoveSeq.addCount]
      rwa [← area_eq_of_ferrersShiftStep hs]
    | add ha =>
      simp only [LegalMoveSeq.addCount]
      have := area_eq_add_one_of_ferrersAddStep ha
      omega

/-- Along any legal move sequence `seq : LegalMoveSeq F F'`, `F'.area = F.area + seq.addCount`. -/
theorem LegalMoveSeq.area_eq_add_addCount {n : ℕ} {F F' : FerrersDiagram n}
    (seq : LegalMoveSeq F F') : F'.area = F.area + seq.addCount :=
  seq.area_add_addCount.symm

/-- In every legal move sequence `seq : LegalMoveSeq F F'`, `seq.addCount = F'.area - F.area`. -/
theorem LegalMoveSeq.addCount_eq_area_sub {n : ℕ} {F F' : FerrersDiagram n}
    (seq : LegalMoveSeq F F') : seq.addCount = F'.area - F.area := by
  have := seq.area_add_addCount
  omega

/-- Nonemptiness of `LegalMoveSeq F F'` is equivalent to `IsCompatible F F'`. -/
theorem nonempty_legalMoveSeq_iff_isCompatible {n : ℕ} (F F' : FerrersDiagram n) :
    Nonempty (LegalMoveSeq F F') ↔ IsCompatible F F' := by
  constructor
  · rintro ⟨seq⟩
    induction seq with
    | nil _ => exact .refl
    | cons step _ ih =>
      exact match step with
      | .shift hs => .head (Or.inl hs) ih
      | .add ha => .head (Or.inr ha) ih
  · intro h
    have happ : ∀ {G₁ G₂ G₃ : FerrersDiagram n},
        LegalMoveSeq G₁ G₂ → LegalMoveSeq G₂ G₃ → LegalMoveSeq G₁ G₃ := by
      intro _ _ _ s₁ s₂
      induction s₁ with
      | nil _ => exact s₂
      | cons st _ ihs => exact .cons st (ihs s₂)
    induction h with
    | refl => exact ⟨.nil F⟩
    | tail _ hstep ih =>
      rcases ih with ⟨seq⟩
      rcases hstep with hs | ha
      · exact ⟨happ seq (.cons (.shift hs) (.nil _))⟩
      · exact ⟨happ seq (.cons (.add ha) (.nil _))⟩

end Compatibility

/-! ### 3. Bijections with `StoSortedRec_{m, n}` and `StoRec_{m, n}` -/

section StoBijection

/-- Threshold Ferrers diagram $F(k) \in \mathrm{Ferrers}_{m, n}$ of a stable top part `ct`. -/
def ferrersOfTop {m n : ℕ} [NeZero n] (ct : Fin m → ℕ) (h : ∀ i : Fin m, ct i < n) :
    Ferrers m n :=
  ⟨⟨thresholdCount ct n, monotone_thresholdCount ct n⟩, thresholdCount_last_of_lt h⟩

@[simp, grind =] theorem ferrersOfTop_row {m n : ℕ} [NeZero n] (ct : Fin m → ℕ)
    (h : ∀ i : Fin m, ct i < n) (j : Fin n) :
    (ferrersOfTop ct h).1.row j = thresholdCount ct n j := rfl

/-- Bottom Ferrers diagram $F(c^b) \in \mathrm{Ferrers}_{\le m, n}$ of a sorted stable bottom
part. -/
def ferrersLeOfBot {m n : ℕ} (cb : Fin n → ℕ) (hmono : Monotone cb)
    (hle : ∀ j : Fin n, cb j ≤ m) : FerrersLe m n := ⟨⟨cb, hmono⟩, hle⟩

@[simp, grind =] theorem ferrersLeOfBot_row {m n : ℕ} (cb : Fin n → ℕ) (hmono : Monotone cb)
    (hle : ∀ j : Fin n, cb j ≤ m) (j : Fin n) :
    (ferrersLeOfBot cb hmono hle).1.row j = cb j := rfl

/-- Sorted top configuration recovered from `F : Ferrers m n` via East-step heights along the
South-East border `F.toFerrersLe.borderPath`. -/
def topOfFerrers {m n : ℕ} [NeZero n] (F : Ferrers m n) (i : Fin m) : ℕ :=
  F.toFerrersLe.borderPath.eastHeights i

theorem topOfFerrers_def {m n : ℕ} [NeZero n] (F : Ferrers m n) (i : Fin m) :
    topOfFerrers F i = F.toFerrersLe.borderPath.eastHeights i := rfl

/-- Explicit row-count formula `topOfFerrers F i = |{j : Fin n | F.1.row j ≤ i.1}|`. -/
theorem topOfFerrers_eq_card_row_le {m n : ℕ} [NeZero n] (F : Ferrers m n) (i : Fin m) :
    topOfFerrers F i = (Finset.univ.filter fun j : Fin n ↦ F.1.row j ≤ i.1).card := by
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ F.1.row j ≤ i.1) =
      Finset.univ.filter (fun j : Fin n ↦ j.1 < F.toFerrersLe.borderPath.eastHeights i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      F.toFerrersLe.borderPath.lt_eastHeights_iff_northAbscissas_le i j,
      FerrersLe.borderPath_northAbscissas, Ferrers.toFerrersLe_val]
  rw [hfilt, card_fin_filter_lt (F.toFerrersLe.borderPath.eastHeights_monotone_and_le.2 i),
    topOfFerrers_def]

/-- Complementary identity `topOfFerrers F i + F.toFerrersLe.colHeight i = n`. -/
theorem topOfFerrers_add_colHeight {m n : ℕ} [NeZero n] (F : Ferrers m n) (i : Fin m) :
    topOfFerrers F i + F.toFerrersLe.colHeight i = n := by
  rw [topOfFerrers_eq_card_row_le, FerrersLe.colHeight_def, Ferrers.toFerrersLe_val]
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ F.1.row j ≤ i.1)
      (Finset.univ.filter fun j : Fin n ↦ i.1 < F.1.row j) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      not_lt_of_ge (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hun : (Finset.univ.filter fun j : Fin n ↦ F.1.row j ≤ i.1) ∪
      (Finset.univ.filter fun j : Fin n ↦ i.1 < F.1.row j) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt (F.1.row j) i.1
  rw [hun, Finset.card_univ, Fintype.card_fin]

/-- `topOfFerrers F` is monotone and strictly bounded by `n`. -/
theorem topOfFerrers_monotone_and_lt {m n : ℕ} [NeZero n] (F : Ferrers m n) :
    Monotone (topOfFerrers F) ∧ ∀ i : Fin m, topOfFerrers F i < n := by
  refine ⟨F.toFerrersLe.borderPath.eastHeights_monotone_and_le.1, fun i ↦ ?_⟩
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hcol_pos : 1 ≤ F.toFerrersLe.colHeight i := Finset.card_pos.mpr
    ⟨j_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Ferrers.toFerrersLe_val, F.row_last]
      exact i.2⟩⟩
  have := topOfFerrers_add_colHeight F i
  omega

/-- Round-trip `ferrersOfTop (topOfFerrers F) _ = F`. -/
@[simp] theorem ferrersOfTop_topOfFerrers {m n : ℕ} [NeZero n] (F : Ferrers m n) :
    ferrersOfTop (topOfFerrers F) (topOfFerrers_monotone_and_lt F).2 = F := by
  ext j
  rw [ferrersOfTop_row, thresholdCount_apply]
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ topOfFerrers F i < j.1 + 1) =
      Finset.univ.filter (fun i : Fin m ↦ i.1 < F.1.row j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hgal := F.toFerrersLe.borderPath.lt_eastHeights_iff_northAbscissas_le i j
    rw [FerrersLe.borderPath_northAbscissas, Ferrers.toFerrersLe_val, ← topOfFerrers_def] at hgal
    omega
  rw [hfilt, card_fin_filter_lt (F.row_le j)]

/-- Recovering `inc ct` from the South-East border East-step heights of `ferrersOfTop ct h`. -/
@[simp] theorem topOfFerrers_ferrersOfTop {m n : ℕ} [NeZero n] (ct : Fin m → ℕ)
    (h : ∀ i : Fin m, ct i < n) : topOfFerrers (ferrersOfTop ct h) = inc ct := by
  set F := ferrersOfTop ct h
  funext i
  have hmono_lhs := (topOfFerrers_monotone_and_lt F).1
  have hmono_rhs := monotone_inc ct
  have hthresh_eq : thresholdCount (topOfFerrers F) n = thresholdCount (inc ct) n := by
    funext j
    have h1 := congrFun (congrArg (fun G ↦ G.1.row) (ferrersOfTop_topOfFerrers F)) j
    rw [ferrersOfTop_row] at h1
    rw [h1, ferrersOfTop_row, thresholdCount_inc]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let j : Fin n := ⟨topOfFerrers F i, (topOfFerrers_monotone_and_lt F).2 i⟩
    have hi1 := (apply_lt_succ_iff_lt_thresholdCount hmono_lhs i j).mp (Nat.lt_succ_self _)
    rw [hthresh_eq] at hi1
    have hi2 := (apply_lt_succ_iff_lt_thresholdCount hmono_rhs i j).mpr hi1
    dsimp only [j] at hi2
    omega
  · let j : Fin n := ⟨inc ct i, (forall_inc_iff (P := (· < n))).mpr h i⟩
    have hi1 := (apply_lt_succ_iff_lt_thresholdCount hmono_rhs i j).mp (Nat.lt_succ_self _)
    rw [← hthresh_eq] at hi1
    have hi2 := (apply_lt_succ_iff_lt_thresholdCount hmono_lhs i j).mpr hi1
    dsimp only [j] at hi2
    omega

/-- Equivalence between sorted stable top parts `{ct : Fin m → ℕ // Monotone ct ∧ ∀ i, ct i < n}`
and `Ferrers m n`. -/
def monotoneTopEquivFerrers (m n : ℕ) [NeZero n] :
    {ct : Fin m → ℕ // Monotone ct ∧ ∀ i : Fin m, ct i < n} ≃ Ferrers m n where
  toFun ct := ferrersOfTop ct.1 ct.2.2
  invFun F := ⟨topOfFerrers F, topOfFerrers_monotone_and_lt F⟩
  left_inv ct := Subtype.ext ((topOfFerrers_ferrersOfTop ct.1 ct.2.2).trans
    (inc_eq_self_of_monotone ct.2.1))
  right_inv := ferrersOfTop_topOfFerrers

/-- **Compatibility characterisation of `IsStoRecBipartite`**: a stable configuration
$c \in \mathrm{Stable}_{m, n}$ on $K_{m, n}^0$ (`n ≥ 1`) is stochastically recurrent if and only if
$(F(k), F(\mathrm{inc}(c^b)))$ is a compatible pair of Ferrers diagrams. -/
theorem isStoRecBipartite_iff_isCompatible {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    IsStoRecBipartite c ↔
      IsCompatible (ferrersOfTop c.1.top c.top_lt).1 ⟨inc c.1.bot, monotone_inc c.1.bot⟩ := by
  rw [isStoRecBipartite_iff_forall_prefix_le, isCompatible_iff_forall_prefix_le]
  rfl

/-- **Bijection $\Psi$ between `StoSortedRec m n` and compatible Ferrers diagram pairs**
$(F, F') \in \mathrm{Ferrers}_{m, n} \times \mathrm{Ferrers}_{\le m, n}$. -/
def stoSortedRecFerrersEquiv (m n : ℕ) [NeZero n] :
    StoSortedRec m n ≃ {P : Ferrers m n × FerrersLe m n // IsCompatible P.1.1 P.2.1} where
  toFun c := ⟨(ferrersOfTop c.1.1.top c.1.top_lt,
      ferrersLeOfBot c.1.1.bot c.isSorted.2 (fun j ↦ Nat.le_of_lt_succ (c.1.bot_lt j))),
     (isCompatible_iff_forall_prefix_le _ _).mpr c.sum_thresholdCount_le_sum_bot⟩
  invFun P :=
    let raw : BipartiteConfig m n := ⟨topOfFerrers P.1.1, P.1.2.1.row⟩
    have hstab : IsBipartiteStable raw :=
      ⟨(topOfFerrers_monotone_and_lt P.1.1).2, fun j ↦ Nat.lt_succ_of_le (P.1.2.row_le j)⟩
    have hsort : IsSorted raw := ⟨(topOfFerrers_monotone_and_lt P.1.1).1, P.1.2.1.monotone_row⟩
    let cs : StableBipartiteConfig m n := ⟨raw, hstab⟩
    ⟨cs, hsort, by
      rw [isStoRecBipartite_iff_forall_prefix_le_of_isSorted hsort]
      have hF : ferrersOfTop raw.top hstab.1 = P.1.1 := ferrersOfTop_topOfFerrers P.1.1
      intro j
      rw [show thresholdCount raw.top n = P.1.1.1.row from
        funext fun r ↦ congrFun (congrArg (fun G ↦ G.1.row) hF) r]
      exact (isCompatible_iff_forall_prefix_le P.1.1.1 P.1.2.1).mp P.2 j⟩
  left_inv c := by
    apply StoSortedRec.ext
    refine BipartiteConfig.ext ?_ rfl
    exact (topOfFerrers_ferrersOfTop c.1.1.top c.1.top_lt).trans
      (inc_eq_self_of_monotone c.isSorted.1)
  right_inv P := Subtype.ext (Prod.ext (ferrersOfTop_topOfFerrers P.1.1) (FerrersLe.ext rfl))

@[simp] theorem stoSortedRecFerrersEquiv_fst_row {m n : ℕ} [NeZero n] (c : StoSortedRec m n)
    (j : Fin n) :
    (stoSortedRecFerrersEquiv m n c).1.1.1.row j = thresholdCount c.1.1.top n j := rfl

@[simp] theorem stoSortedRecFerrersEquiv_snd_row {m n : ℕ} [NeZero n] (c : StoSortedRec m n)
    (j : Fin n) : (stoSortedRecFerrersEquiv m n c).1.2.1.row j = c.1.1.bot j := rfl

@[simp] theorem stoSortedRecFerrersEquiv_symm_top {m n : ℕ} [NeZero n]
    (P : {P : Ferrers m n × FerrersLe m n // IsCompatible P.1.1 P.2.1}) :
    ((stoSortedRecFerrersEquiv m n).symm P).1.1.top = topOfFerrers P.1.1 := rfl

@[simp] theorem stoSortedRecFerrersEquiv_symm_bot {m n : ℕ} [NeZero n]
    (P : {P : Ferrers m n × FerrersLe m n // IsCompatible P.1.1 P.2.1}) :
    ((stoSortedRecFerrersEquiv m n).symm P).1.1.bot = P.1.2.1.row := rfl

/-- **Level-area identity for $\Psi$ on `StoSortedRec m n`**:
$\mathrm{level}(c) = \mathrm{Area}(F(c^b)) - \mathrm{Area}(F(k))$. -/
theorem level_eq_area_sub_stoSortedRecFerrersEquiv {m n : ℕ} [NeZero n] (c : StoSortedRec m n) :
    level c.1.1 = (((stoSortedRecFerrersEquiv m n c).1.2.1.area : ℤ) -
      ((stoSortedRecFerrersEquiv m n c).1.1.1.area : ℤ)) := by
  rw [level_eq_sum_bot_sub_sum_thresholdCount c.1.2]
  simp [FerrersDiagram.area_def]

/-- Along any legal move sequence `seq` from $F(k)$ to $F(c^b)$, `level c.1.1 = seq.addCount`. -/
theorem level_eq_addCount_stoSortedRecFerrersEquiv {m n : ℕ} [NeZero n] (c : StoSortedRec m n)
    (seq : LegalMoveSeq (stoSortedRecFerrersEquiv m n c).1.1.1
      (stoSortedRecFerrersEquiv m n c).1.2.1) :
    level c.1.1 = (seq.addCount : ℤ) := by
  rw [level_eq_area_sub_stoSortedRecFerrersEquiv c]
  have := seq.area_add_addCount
  omega

/-- Concrete sorted stochastically recurrent configuration $c = (0, 2, 2; 2, 2, 2)$ on
$K_{3, 3}^0$. -/
def ex33StoSortedRec : StoSortedRec 3 3 :=
  let cs : StableBipartiteConfig 3 3 := ⟨⟨![0, 2, 2], ![2, 2, 2]⟩, ⟨by decide, by decide⟩⟩
  have hsort : IsSorted cs.1 := ⟨by decide, by decide⟩
  ⟨cs, hsort, by
    rw [isStoRecBipartite_iff_forall_prefix_le_of_isSorted hsort]
    decide⟩

/-- Intermediate Ferrers diagram $F(1, 2, 2)$ in Figure 3 between $F(1, 1, 3)$ and $F(2, 2, 2)$. -/
def ex33MidFerrers : FerrersDiagram 3 := ⟨![1, 2, 2], by decide⟩

/-- Alternative intermediate Ferrers diagram $F(1, 2, 3)$ for the `Add`-then-`Shift` sequence from
$F(1, 1, 3)$ to $F(2, 2, 2)$ in Example 3.3. -/
def ex33AltMidFerrers : FerrersDiagram 3 := ⟨![1, 2, 3], by decide⟩

/-- Verification on $c = (0, 2, 2; 2, 2, 2) \in \mathrm{StoSortedRec}_{3, 3}$:
$F(k) = F(1, 1, 3)$ has South-East border `ENNEEN` with East-step heights `(0, 2, 2)`,
both $F(1, 1, 3) \xrightarrow{\mathrm{Shift}} F(1, 2, 2) \xrightarrow{\mathrm{Add}} F(2, 2, 2)$ and
$F(1, 1, 3) \xrightarrow{\mathrm{Add}} F(1, 2, 3) \xrightarrow{\mathrm{Shift}} F(2, 2, 2)$ are
legal move sequences, and $\mathrm{level}(c) = 1$. -/
theorem ex33_properties :
    (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.1.1.row = ![1, 1, 3] ∧
    (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.2.1.row = ![2, 2, 2] ∧
    (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.1.toFerrersLe.borderPath.steps =
      ![.east, .north, .north, .east, .east, .north] ∧
    topOfFerrers (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.1 = ![0, 2, 2] ∧
    FerrersShiftStep (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.1.1 ex33MidFerrers ∧
    FerrersAddStep ex33MidFerrers (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.2.1 ∧
    level ex33StoSortedRec.1.1 = 1 ∧
    FerrersLegalStep (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.1.1 ex33MidFerrers ∧
    IsCompatible (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.1.1
      (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.2.1 ∧
    FerrersAddStep (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.1.1 ex33AltMidFerrers ∧
    FerrersShiftStep ex33AltMidFerrers (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.2.1 := by
  have hshift :
      FerrersShiftStep (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.1.1 ex33MidFerrers := by
    refine ⟨1, 2, by decide, by decide, ?_⟩
    funext j
    fin_cases j <;> decide
  have hadd :
      FerrersAddStep ex33MidFerrers (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.2.1 := by
    refine ⟨0, ?_⟩
    funext j
    fin_cases j <;> decide
  have halt_add :
      FerrersAddStep (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.1.1 ex33AltMidFerrers := by
    refine ⟨1, ?_⟩
    funext j
    fin_cases j <;> decide
  have halt_shift :
      FerrersShiftStep ex33AltMidFerrers (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.2.1 := by
    refine ⟨0, 2, by decide, by decide, ?_⟩
    funext j
    fin_cases j <;> decide
  refine ⟨?_, ?_, ?_,
    (topOfFerrers_ferrersOfTop ex33StoSortedRec.1.1.top ex33StoSortedRec.1.top_lt).trans
      (inc_eq_self_of_monotone ex33StoSortedRec.isSorted.1),
    hshift, hadd, by decide, hshift.ferrersLegalStep,
    (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).2, halt_add, halt_shift⟩
  · funext j
    fin_cases j <;> decide
  · funext j
    fin_cases j <;> decide
  · funext t
    fin_cases t <;> decide

/-- Explicit typed `LegalMoveSeq` from $F(1, 1, 3)$ to $F(2, 2, 2)$ in Figure 3. -/
def ex33MoveSeq :
    LegalMoveSeq (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.1.1
      (stoSortedRecFerrersEquiv 3 3 ex33StoSortedRec).1.2.1 :=
  LegalMoveSeq.cons (.shift ex33_properties.2.2.2.2.1)
    (LegalMoveSeq.cons (.add ex33_properties.2.2.2.2.2.1) (.nil _))

@[simp] theorem ex33MoveSeq_counts :
    ex33MoveSeq.shiftCount = 1 ∧ ex33MoveSeq.addCount = 1 := ⟨rfl, rfl⟩

/-- A **compatible labelled Ferrers pair** on $K_{m, n}^0$: a compatible pair
$(F, F') \in \mathrm{Ferrers}_{m, n} \times \mathrm{Ferrers}_{\le m, n}$ with column and row
labellings monotone across equal-height columns of $F$ and equal-length rows of $F'$. -/
@[ext] structure LabelledFerrersPair (m n : ℕ) [NeZero n] : Type where
  /-- First (threshold) Ferrers diagram $F \in \mathrm{Ferrers}_{m, n}$. -/
  first : Ferrers m n
  /-- Second (bottom) Ferrers diagram $F' \in \mathrm{Ferrers}_{\le m, n}$. -/
  second : FerrersLe m n
  /-- Compatibility $F \leadsto F'$. -/
  compatible : IsCompatible first.1 second.1
  /-- Column-index bijection $\sigma : \mathrm{Fin}\ m \simeq \mathrm{Fin}\ m$ on $F$. -/
  colLabel : Equiv.Perm (Fin m)
  /-- Columns of equal height in $F$ are labelled in increasing order from left to right. -/
  colLabel_mono : ∀ ⦃i₁ i₂ : Fin m⦄, i₁ ≤ i₂ →
    first.toFerrersLe.colHeight i₁ = first.toFerrersLe.colHeight i₂ → colLabel i₁ ≤ colLabel i₂
  /-- Row-index bijection $\tau : \mathrm{Fin}\ n \simeq \mathrm{Fin}\ n$ on $F'$. -/
  rowLabel : Equiv.Perm (Fin n)
  /-- Rows of equal length in $F'$ are labelled in increasing order from bottom to top. -/
  rowLabel_mono : ∀ ⦃j₁ j₂ : Fin n⦄, j₁ ≤ j₂ →
    second.1.row j₁ = second.1.row j₂ → rowLabel j₁ ≤ rowLabel j₂
  deriving DecidableEq

/-- **Bijection between all stochastically recurrent configurations $\mathrm{StoRec}_{m, n}$ and
compatible labelled Ferrers pairs**. -/
def stoRecLabelledFerrersEquiv (m n : ℕ) [NeZero n] :
    {c : StableBipartiteConfig m n // IsStoRecBipartite c} ≃ LabelledFerrersPair m n where
  toFun c :=
    { first := ferrersOfTop c.1.1.top c.1.top_lt
      second := ferrersLeOfBot (inc c.1.1.bot) (monotone_inc c.1.1.bot)
        (fun j ↦ Nat.le_of_lt_succ ((forall_inc_iff (P := (· < m + 1))).mpr c.1.bot_lt j))
      compatible := (isCompatible_iff_forall_prefix_le _ _).mpr
        ((isStoRecBipartite_iff_forall_prefix_le c.1).mp c.2)
      colLabel := Tuple.sort c.1.1.top
      colLabel_mono := fun i₁ i₂ hi hcol ↦ by
        have hsum₁ := topOfFerrers_add_colHeight (ferrersOfTop c.1.1.top c.1.top_lt) i₁
        have hsum₂ := topOfFerrers_add_colHeight (ferrersOfTop c.1.1.top c.1.top_lt) i₂
        rw [topOfFerrers_ferrersOfTop] at hsum₁ hsum₂
        exact Tuple.isStable_sort c.1.1.top hi (show inc c.1.1.top i₁ = inc c.1.1.top i₂ by omega)
      rowLabel := Tuple.sort c.1.1.bot
      rowLabel_mono := fun _ _ hj hrow ↦ Tuple.isStable_sort c.1.1.bot hj hrow }
  invFun L :=
    let cs := (stoSortedRecFerrersEquiv m n).symm ⟨(L.first, L.second), L.compatible⟩
    ⟨cs.1.perm L.colLabel.symm L.rowLabel.symm,
      (isStoRecBipartite_perm_iff cs.1 L.colLabel.symm L.rowLabel.symm).mpr cs.isStoRecBipartite⟩
  left_inv c := Subtype.ext (StableBipartiteConfig.ext (BipartiteConfig.ext
    (funext fun i ↦ by simp [inc_apply]) (funext fun j ↦ by simp [inc_apply])))
  right_inv L := by
    let ct : Fin m → ℕ := topOfFerrers L.first ∘ L.colLabel.symm
    let cb : Fin n → ℕ := L.second.1.row ∘ L.rowLabel.symm
    have hct_comp : ct ∘ L.colLabel = topOfFerrers L.first := funext fun i ↦ by simp [ct]
    have hcb_comp : cb ∘ L.rowLabel = L.second.1.row := funext fun j ↦ by simp [cb]
    have hsort_ct : L.colLabel = Tuple.sort ct := Tuple.eq_sort_iff.mpr
      ⟨hct_comp.symm ▸ (topOfFerrers_monotone_and_lt L.first).1, fun i₁ i₂ hi heq ↦ by
        have htf : topOfFerrers L.first i₁ = topOfFerrers L.first i₂ := by simpa [ct] using heq
        have := topOfFerrers_add_colHeight L.first i₁
        have := topOfFerrers_add_colHeight L.first i₂
        exact L.colLabel_mono hi (by omega)⟩
    have hsort_cb : L.rowLabel = Tuple.sort cb := Tuple.eq_sort_iff.mpr
      ⟨hcb_comp.symm ▸ L.second.1.monotone_row,
        fun _ _ hj heq ↦ L.rowLabel_mono hj (by simpa [cb] using heq)⟩
    have hinc_ct : inc ct = topOfFerrers L.first := by rw [inc_def, ← hsort_ct, hct_comp]
    have hinc_cb : inc cb = L.second.1.row := by rw [inc_def, ← hsort_cb, hcb_comp]
    apply LabelledFerrersPair.ext
    · apply Ferrers.ext
      funext j
      simp only [StableBipartiteConfig.perm_top, stoSortedRecFerrersEquiv_symm_top,
        ferrersOfTop_row]
      change thresholdCount ct n j = L.first.1.row j
      rw [← thresholdCount_inc, hinc_ct]
      exact congrFun (congrArg (fun G ↦ G.1.row) (ferrersOfTop_topOfFerrers L.first)) j
    · apply FerrersLe.ext
      funext j
      simp only [StableBipartiteConfig.perm_bot, stoSortedRecFerrersEquiv_symm_bot,
        ferrersLeOfBot_row]
      exact congrFun hinc_cb j
    · simp only [StableBipartiteConfig.perm_top, stoSortedRecFerrersEquiv_symm_top]
      exact hsort_ct.symm
    · simp only [StableBipartiteConfig.perm_bot, stoSortedRecFerrersEquiv_symm_bot]
      exact hsort_cb.symm

/-- Concrete unsorted witness `LabelledFerrersPair 5 4` associated to Example 2.3's unsorted
configuration $c = (3, 1, 3, 2, 3; 2, 0, 4, 3) \in \mathrm{StoRec}_{5, 4}$. -/
def ex23LabelledFerrers : LabelledFerrersPair 5 4 :=
  stoRecLabelledFerrersEquiv 5 4 ⟨ex23Config, ex23Config_properties.2.2.1⟩

end StoBijection

end Papers.arxiv_2409_11811
