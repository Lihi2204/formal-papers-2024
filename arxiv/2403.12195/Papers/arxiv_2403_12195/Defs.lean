module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Marijn J. H. Heule,
   Bernardo Subercaseaux, "PackIt! Gamified Rectangle Packing", arXiv:2403.12195 (v2),
   https://arxiv.org/abs/2403.12195v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntRect
public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.Partition
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for PackIt! (`arXiv:2403.12195v2`)

Defines the PackIt! grid, rectangle placement (`Combinatorics.Grid.GenIntRect 2`), valid move
sequences from arbitrary partially filled boards (`Matrix (Fin m) (Fin n) Bool`), solitaire perfect
packings, the two-player combinatorial game winning predicate, triangular-number arithmetic
(`tri`, `tau`, `K`, `gamma`, `primeGapSet`), and the `SolitairePackItInstance` carrier and binary
turn encoding.

## Main declarations

- **Grid & rectangles**: `mkGridRect`, `gridBoxFinset`, `rectFits`, `matrixUsedCells`,
  `usedAfter`, `IsValidSequenceFrom`, `IsPerfectPackingFrom`, `IsPerfectPacking`,
  `AdmitsPerfectPacking`, `admitsPerfectPacking_comm`.
- **Two-player game**: `FirstPlayerWinsFrom`, `TwoPlayerFirstWins`.
- **Arithmetic quantities**: `tri`, `tau`, `K`, `gamma`, `primeGapSet`, with closed-form
  `tau_eq_iff`, `tri_tau_le`, `lt_tri_tau_succ`, and `gamma_le_K`.
- **Decision problem**: `SolitairePackItInstance`, `encodeSolitairePackIt`,
  `encodeSolitairePackIt_injective`, `solitairePackItLanguage`.

## Source correspondence

- `intro.tex` (lines 4--83): game rules, used cell sets $U_t$,
  perfect packing, and two-player winner rule.
- `results.tex` (lines 20--83, fn. 1): $T_k$, $\tau(r)$, $K(m, n)$,
  gap $\gamma(m, n)$, and prime set $P(m, n)$.
- `complexity.tex` (lines 1--7): `SolitairePackIt!` input
  encoding with $O(n^2)$ matrix bits and binary turn number.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_12195

open Combinatorics.Grid

/-! ### Section 1: Grid Cells, Rectangles, and Game Validity -/

/-- Constructs a 2D integer rectangle `[x, x + w - 1] × [y, y + h - 1]` with `1 ≤ w` and `1 ≤ h`
on canonical `Combinatorics.Grid.GenIntRect 2`. -/
def mkGridRect (x y w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) : GenIntRect 2 where
  lower := ![x, y]
  upper := ![(x + w - 1 : ℕ), (y + h - 1 : ℕ)]
  le := fun i ↦ by fin_cases i <;> simp <;> omega

@[simp, grind =] lemma mkGridRect_lower_zero (x y w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (mkGridRect x y w h hw hh).lower 0 = x := rfl

@[simp, grind =] lemma mkGridRect_lower_one (x y w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (mkGridRect x y w h hw hh).lower 1 = y := rfl

@[simp, grind =] lemma mkGridRect_upper_zero (x y w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (mkGridRect x y w h hw hh).upper 0 = (x + w - 1 : ℕ) := rfl

@[simp, grind =] lemma mkGridRect_upper_one (x y w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (mkGridRect x y w h hw hh).upper 1 = (y + h - 1 : ℕ) := rfl

@[simp, grind =] lemma mkGridRect_sideCard_zero (x y w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (mkGridRect x y w h hw hh).sideCard 0 = w := by
  rw [GenIntRect.sideCard_def, mkGridRect_upper_zero, mkGridRect_lower_zero]; omega

@[simp, grind =] lemma mkGridRect_sideCard_one (x y w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (mkGridRect x y w h hw hh).sideCard 1 = h := by
  rw [GenIntRect.sideCard_def, mkGridRect_upper_one, mkGridRect_lower_one]; omega

/-- Area of `mkGridRect x y w h hw hh` is `w * h`. -/
@[simp, grind =] lemma card_toFinset_mkGridRect (x y w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (mkGridRect x y w h hw hh).toFinset.card = w * h := by
  rw [GenIntRect.card_toFinset, Fin.prod_univ_two, mkGridRect_sideCard_zero,
    mkGridRect_sideCard_one]

/-- Total `m × n` grid `{0, ..., m - 1} × {0, ..., n - 1}` embedded into `Fin 2 → ℤ`. -/
def gridBoxFinset (m n : ℕ) : Finset (Fin 2 → ℤ) :=
  (Finset.univ : Finset (Fin m × Fin n)).image fun p ↦ ![(p.1 : ℤ), (p.2 : ℤ)]

/-- Definitional unfolding of `gridBoxFinset`. -/
lemma gridBoxFinset_def (m n : ℕ) :
    gridBoxFinset m n =
      (Finset.univ : Finset (Fin m × Fin n)).image fun p ↦ ![(p.1 : ℤ), (p.2 : ℤ)] := rfl

private lemma gridCoord_injective {m n : ℕ} :
    Function.Injective (fun p : Fin m × Fin n ↦ ![(p.1 : ℤ), (p.2 : ℤ)]) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj, Fin.val_inj] at h0 h1
  exact Prod.ext h0 h1

/-- Membership characterization for `gridBoxFinset m n`. -/
@[simp, grind =] lemma mem_gridBoxFinset_iff {m n : ℕ} {x : Fin 2 → ℤ} :
    x ∈ gridBoxFinset m n ↔ 0 ≤ x 0 ∧ x 0 < m ∧ 0 ≤ x 1 ∧ x 1 < n := by
  rw [gridBoxFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, _, rfl⟩
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.2, Int.natCast_nonneg _, Int.ofNat_lt.mpr j.2⟩
  · rintro ⟨hx0, hxm, hx1, hxn⟩
    lift x 0 to ℕ using hx0 with a ha
    lift x 1 to ℕ using hx1 with b hb
    have ham : a < m := Int.ofNat_lt.mp hxm
    have hbn : b < n := Int.ofNat_lt.mp hxn
    refine ⟨(⟨a, ham⟩, ⟨b, hbn⟩), Finset.mem_univ _, ?_⟩
    ext k; fin_cases k <;> simp [ha, hb]

/-- The cardinality of `gridBoxFinset m n` is `m * n`. -/
@[simp, grind =] lemma card_gridBoxFinset (m n : ℕ) : (gridBoxFinset m n).card = m * n := by
  rw [gridBoxFinset_def, Finset.card_image_of_injective _ gridCoord_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Predicate asserting that rectangle `R` fits inside the `m × n` grid `gridBoxFinset m n`. -/
def rectFits (m n : ℕ) (R : GenIntRect 2) : Prop := R.toFinset ⊆ gridBoxFinset m n

lemma rectFits_def (m n : ℕ) (R : GenIntRect 2) :
    rectFits m n R = (R.toFinset ⊆ gridBoxFinset m n) := rfl

@[simp, grind =] lemma rectFits_iff {m n : ℕ} {R : GenIntRect 2} :
    rectFits m n R ↔ R.toFinset ⊆ gridBoxFinset m n := Iff.rfl

/-- Decidability of `rectFits`. -/
instance instDecidableRectFits (m n : ℕ) (R : GenIntRect 2) : Decidable (rectFits m n R) :=
  inferInstanceAs (Decidable (R.toFinset ⊆ gridBoxFinset m n))

/-- Coordinate-bound characterization of `rectFits m n R`. -/
lemma rectFits_iff_bounds {m n : ℕ} {R : GenIntRect 2} :
    rectFits m n R ↔ 0 ≤ R.lower 0 ∧ R.upper 0 < m ∧ 0 ≤ R.lower 1 ∧ R.upper 1 < n := by
  rw [rectFits_iff, Finset.subset_iff]
  constructor
  · intro h
    have hlo := mem_gridBoxFinset_iff.mp (h (GenIntRect.mem_toFinset.mpr fun i ↦ ⟨le_rfl, R.le i⟩))
    have hhi := mem_gridBoxFinset_iff.mp (h (GenIntRect.mem_toFinset.mpr fun i ↦ ⟨R.le i, le_rfl⟩))
    exact ⟨hlo.1, hhi.2.1, hlo.2.2.1, hhi.2.2.2⟩
  · rintro ⟨h0l, h0u, h1l, h1u⟩ x hx
    rw [GenIntRect.mem_toFinset] at hx
    rw [mem_gridBoxFinset_iff]
    have hx0 := hx 0; have hx1 := hx 1
    omega

/-- Bound check for `mkGridRect x y w h hw hh` inside an `m × n` grid. -/
lemma rectFits_mkGridRect_iff {m n x y w h : ℕ} (hw : 1 ≤ w) (hh : 1 ≤ h) :
    rectFits m n (mkGridRect x y w h hw hh) ↔ x + w ≤ m ∧ y + h ≤ n := by
  rw [rectFits_iff_bounds]
  simp only [mkGridRect_lower_zero, mkGridRect_lower_one, mkGridRect_upper_zero,
    mkGridRect_upper_one, Int.natCast_nonneg, true_and]
  omega

/-- Any rectangle fitting inside `m × n` has both side cardinalities bounded by `m` and `n`. -/
lemma sideCard_le_of_rectFits {m n : ℕ} {R : GenIntRect 2} (hfit : rectFits m n R) :
    R.sideCard 0 ≤ m ∧ R.sideCard 1 ≤ n := by
  have hb := rectFits_iff_bounds.mp hfit
  have hs0 := R.natCast_sideCard 0
  have hs1 := R.natCast_sideCard 1
  omega

/-- The set of grid cells already occupied in partially filled matrix `G`. -/
def matrixUsedCells {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool) : Finset (Fin 2 → ℤ) :=
  ((Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ G p.1 p.2 = true).image
    fun p ↦ ![(p.1 : ℤ), (p.2 : ℤ)]

lemma matrixUsedCells_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool) :
    matrixUsedCells G =
      ((Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ G p.1 p.2 = true).image
        fun p ↦ ![(p.1 : ℤ), (p.2 : ℤ)] := rfl

lemma matrixUsedCells_subset_gridBoxFinset {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool) :
    matrixUsedCells G ⊆ gridBoxFinset m n := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩

@[simp] lemma matrixUsedCells_false (m n : ℕ) :
    matrixUsedCells (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ false) = ∅ := by
  ext x
  rw [matrixUsedCells_def]
  simp

@[simp] lemma mem_matrixUsedCells_iff {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    (![(i : ℤ), (j : ℤ)] : Fin 2 → ℤ) ∈ matrixUsedCells G ↔ G i j = true := by
  rw [matrixUsedCells_def, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, hpEq⟩
    have : p = (i, j) := gridCoord_injective hpEq
    subst this
    exact (Finset.mem_filter.mp hp).2
  · intro hG
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩, rfl⟩

/-- The set of used cells after placing `moves` onto initial board `G`. -/
def usedAfter {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool) (moves : List (GenIntRect 2)) :
    Finset (Fin 2 → ℤ) :=
  moves.foldl (fun U R ↦ U ∪ R.toFinset) (matrixUsedCells G)

lemma usedAfter_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool)
    (moves : List (GenIntRect 2)) :
    usedAfter G moves = moves.foldl (fun U R ↦ U ∪ R.toFinset) (matrixUsedCells G) := rfl

@[simp] lemma usedAfter_nil {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool) :
    usedAfter G [] = matrixUsedCells G := rfl

lemma usedAfter_cons_step (U : Finset (Fin 2 → ℤ)) (R : GenIntRect 2)
    (moves : List (GenIntRect 2)) :
    moves.foldl (fun V S ↦ V ∪ S.toFinset) (U ∪ R.toFinset) =
      (moves.foldl (fun V S ↦ V ∪ S.toFinset) U) ∪ R.toFinset := by
  induction moves generalizing U with
  | nil => rfl
  | cons S ms ih =>
    simp only [List.foldl_cons]
    have hu : (U ∪ R.toFinset) ∪ S.toFinset = (U ∪ S.toFinset) ∪ R.toFinset := by
      ext x; simp [or_comm, or_assoc]
    rw [hu, ih]

lemma usedAfter_cons {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool) (R : GenIntRect 2)
    (moves : List (GenIntRect 2)) :
    usedAfter G (R :: moves) = usedAfter G moves ∪ R.toFinset := by
  rw [usedAfter_def, List.foldl_cons, usedAfter_cons_step, ← usedAfter_def]

lemma usedAfter_append_eq {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool)
    (ms₁ ms₂ : List (GenIntRect 2)) :
    usedAfter G (ms₁ ++ ms₂) =
      ms₂.foldl (fun U R ↦ U ∪ R.toFinset) (usedAfter G ms₁) := by
  rw [usedAfter_def, List.foldl_append, ← usedAfter_def]

lemma mem_usedAfter_iff {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool)
    (moves : List (GenIntRect 2)) (x : Fin 2 → ℤ) :
    x ∈ usedAfter G moves ↔ x ∈ matrixUsedCells G ∨ ∃ R ∈ moves, x ∈ R.toFinset := by
  induction moves with
  | nil => simp
  | cons R rs ih =>
    rw [usedAfter_cons, Finset.mem_union, ih, or_assoc]
    refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨S, hS, hxS⟩ | hxR
      · exact ⟨S, List.mem_cons_of_mem _ hS, hxS⟩
      · exact ⟨R, List.mem_cons_self, hxR⟩
    · rcases h with ⟨S, hS, hxS⟩
      rcases List.mem_cons.mp hS with rfl | hS'
      · exact Or.inr hxS
      · exact Or.inl ⟨S, hS', hxS⟩

lemma usedAfter_subset_gridBoxFinset {m n : ℕ} (G : Matrix (Fin m) (Fin n) Bool)
    (moves : List (GenIntRect 2)) (hfit : ∀ R ∈ moves, rectFits m n R) :
    usedAfter G moves ⊆ gridBoxFinset m n := by
  intro x hx
  rcases (mem_usedAfter_iff G moves x).mp hx with hG | ⟨R, hRm, hxR⟩
  · exact matrixUsedCells_subset_gridBoxFinset G hG
  · exact hfit R hRm hxR

/-- Validity of a sequence of PackIt! rectangle placements `moves` on board `G` starting from turn
`startTurn` (`≥ 1`). Turn `t = startTurn + i` must place rectangle `moves[i]` fitting in `m × n`,
having area `t` or `t + 1`, and disjoint from all previously occupied cells `U_{t-1}`. -/
def IsValidSequenceFrom (m n : ℕ) (G : Matrix (Fin m) (Fin n) Bool) (startTurn : ℕ)
    (moves : List (GenIntRect 2)) : Prop :=
  ∀ i (hi : i < moves.length),
    let t := startTurn + i
    let R := moves[i]'hi
    1 ≤ t ∧ rectFits m n R ∧
      (R.toFinset.card = t ∨ R.toFinset.card = t + 1) ∧
      Disjoint R.toFinset (usedAfter G (moves.take i))

lemma isValidSequenceFrom_def (m n : ℕ) (G : Matrix (Fin m) (Fin n) Bool) (startTurn : ℕ)
    (moves : List (GenIntRect 2)) :
    IsValidSequenceFrom m n G startTurn moves =
      (∀ i (hi : i < moves.length),
        let t := startTurn + i
        let R := moves[i]'hi
        1 ≤ t ∧ rectFits m n R ∧
          (R.toFinset.card = t ∨ R.toFinset.card = t + 1) ∧
          Disjoint R.toFinset (usedAfter G (moves.take i))) := rfl

lemma isValidSequenceFrom_nil (m n : ℕ) (G : Matrix (Fin m) (Fin n) Bool) (startTurn : ℕ) :
    IsValidSequenceFrom m n G startTurn [] := fun _ hi ↦ (Nat.not_lt_zero _ hi).elim

lemma isValidSequenceFrom_take {m n : ℕ} {G : Matrix (Fin m) (Fin n) Bool} {startTurn : ℕ}
    {moves : List (GenIntRect 2)} (h : IsValidSequenceFrom m n G startTurn moves) (k : ℕ) :
    IsValidSequenceFrom m n G startTurn (moves.take k) := by
  intro i hi
  have hik : i < k := by
    have := hi
    rw [List.length_take] at this
    omega
  have him : i < moves.length := by
    have := hi
    rw [List.length_take] at this
    omega
  have hi' := h i him
  simp only [List.getElem_take, List.take_take, min_eq_left hik.le]
  exact hi'

/-- Cardinality of `usedAfter G moves` equals initial occupied cells plus sum of rectangle areas. -/
lemma card_usedAfter_of_valid {m n : ℕ} {G : Matrix (Fin m) (Fin n) Bool} {startTurn : ℕ}
    {moves : List (GenIntRect 2)} (h : IsValidSequenceFrom m n G startTurn moves) :
    (usedAfter G moves).card =
      (matrixUsedCells G).card + ∑ i : Fin moves.length, (moves[i.1]).toFinset.card := by
  induction moves using List.reverseRecOn with
  | nil => simp
  | append_singleton ms R ih =>
    have hms : IsValidSequenceFrom m n G startTurn ms := by
      simpa using isValidSequenceFrom_take h ms.length
    have hlast := h ms.length (by simp)
    have hR : (ms ++ [R])[ms.length] = R := by simp
    have htake : (ms ++ [R]).take ms.length = ms := by simp
    rw [hR, htake] at hlast
    have hdisj := hlast.2.2.2
    have hfold : usedAfter G (ms ++ [R]) = usedAfter G ms ∪ R.toFinset := by
      rw [usedAfter_append_eq, List.foldl_cons, List.foldl_nil]
    rw [hfold, Finset.card_union_of_disjoint hdisj.symm, ih hms]
    have hlen : (ms ++ [R]).length = ms.length + 1 := by simp
    let e : Fin (ms ++ [R]).length ≃ Fin (ms.length + 1) := Fin.castOrderIso hlen |>.toEquiv
    have hsum : (∑ i : Fin (ms ++ [R]).length, ((ms ++ [R])[i.1]).toFinset.card) =
        (∑ i : Fin ms.length, (ms[i.1]).toFinset.card) + R.toFinset.card := by
      rw [← Equiv.sum_comp e.symm]
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [e, List.getElem_append_left i.2]
      · simp [e]
    omega

/-- Completing a perfect packing of `m × n` starting from partially filled board `G` at turn
`startTurn`. -/
def IsPerfectPackingFrom (m n : ℕ) (G : Matrix (Fin m) (Fin n) Bool) (startTurn : ℕ)
    (moves : List (GenIntRect 2)) : Prop :=
  IsValidSequenceFrom m n G startTurn moves ∧ usedAfter G moves = gridBoxFinset m n

lemma isPerfectPackingFrom_def (m n : ℕ) (G : Matrix (Fin m) (Fin n) Bool) (startTurn : ℕ)
    (moves : List (GenIntRect 2)) :
    IsPerfectPackingFrom m n G startTurn moves =
      (IsValidSequenceFrom m n G startTurn moves ∧ usedAfter G moves = gridBoxFinset m n) := rfl

@[simp, grind =] lemma isPerfectPackingFrom_iff {m n : ℕ} {G : Matrix (Fin m) (Fin n) Bool}
    {startTurn : ℕ} {moves : List (GenIntRect 2)} :
    IsPerfectPackingFrom m n G startTurn moves ↔
      IsValidSequenceFrom m n G startTurn moves ∧ usedAfter G moves = gridBoxFinset m n := Iff.rfl

/-- Perfect packing of an initially empty `m × n` grid starting from turn `1`. -/
def IsPerfectPacking (m n : ℕ) (moves : List (GenIntRect 2)) : Prop :=
  IsPerfectPackingFrom m n (Matrix.of fun _ _ ↦ false) 1 moves

lemma isPerfectPacking_def (m n : ℕ) (moves : List (GenIntRect 2)) :
    IsPerfectPacking m n moves =
      IsPerfectPackingFrom m n (Matrix.of fun _ _ ↦ false) 1 moves := rfl

@[simp, grind =] lemma isPerfectPacking_iff {m n : ℕ} {moves : List (GenIntRect 2)} :
    IsPerfectPacking m n moves ↔
      IsPerfectPackingFrom m n (Matrix.of fun _ _ ↦ false) 1 moves := Iff.rfl

/-- Existence of a perfect PackIt! packing of the `m × n` grid. -/
def AdmitsPerfectPacking (m n : ℕ) : Prop := ∃ moves, IsPerfectPacking m n moves

lemma admitsPerfectPacking_def (m n : ℕ) :
    AdmitsPerfectPacking m n = ∃ moves, IsPerfectPacking m n moves := rfl

@[simp, grind =] lemma admitsPerfectPacking_iff {m n : ℕ} :
    AdmitsPerfectPacking m n ↔ ∃ moves, IsPerfectPacking m n moves := Iff.rfl

/-- Transpose of a 2D integer rectangle swaps the two coordinate axes. -/
def swapRect (R : GenIntRect 2) : GenIntRect 2 where
  lower := ![R.lower 1, R.lower 0]
  upper := ![R.upper 1, R.upper 0]
  le := fun i ↦ by fin_cases i <;> simp [R.le 0, R.le 1]

@[simp] lemma swapRect_swapRect (R : GenIntRect 2) : swapRect (swapRect R) = R := by
  ext i <;> fin_cases i <;> simp [swapRect]

private lemma mem_swapRect_iff {R : GenIntRect 2} {x : Fin 2 → ℤ} :
    x ∈ (swapRect R).toFinset ↔ (![x 1, x 0] : Fin 2 → ℤ) ∈ R.toFinset := by
  simp only [GenIntRect.mem_toFinset, swapRect, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  tauto

/-- Symmetry of perfect packings under grid transposition (`m × n` vs `n × m`). -/
theorem admitsPerfectPacking_comm (m n : ℕ) :
    AdmitsPerfectPacking m n ↔ AdmitsPerfectPacking n m := by
  suffices h : ∀ a b, AdmitsPerfectPacking a b → AdmitsPerfectPacking b a from
    ⟨h m n, h n m⟩
  intro a b ⟨moves, hval, hcov⟩
  let swapPt (x : Fin 2 → ℤ) : Fin 2 → ℤ := ![x 1, x 0]
  have hswapPt_inv : ∀ x, swapPt (swapPt x) = x := fun x ↦ by
    ext i; fin_cases i <;> rfl
  have hswap_inj : Function.Injective swapPt := fun x y hxy ↦ by
    rw [← hswapPt_inv x, ← hswapPt_inv y, hxy]
  have hbox : gridBoxFinset b a = (gridBoxFinset a b).image swapPt := by
    ext x; simp only [Finset.mem_image, mem_gridBoxFinset_iff]
    constructor
    · intro hx
      refine ⟨swapPt x, ?_, hswapPt_inv x⟩
      simp [swapPt, hx]
    · rintro ⟨y, hy, rfl⟩
      simp [swapPt, hy]
  have himg_rect : ∀ R : GenIntRect 2, (swapRect R).toFinset = R.toFinset.image swapPt := fun R ↦ by
    ext x; simp only [Finset.mem_image, mem_swapRect_iff]
    exact ⟨fun hx ↦ ⟨swapPt x, hx, hswapPt_inv x⟩, fun ⟨y, hy, hyx⟩ ↦ by
      have : swapPt x = y := by rw [← hyx, hswapPt_inv]
      change swapPt x ∈ R.toFinset
      rwa [this]⟩
  have hused : ∀ ms : List (GenIntRect 2),
      usedAfter (Matrix.of fun (_ : Fin b) (_ : Fin a) ↦ false) (ms.map swapRect) =
        (usedAfter (Matrix.of fun (_ : Fin a) (_ : Fin b) ↦ false) ms).image swapPt := by
    intro ms
    induction ms with
    | nil =>
      rw [List.map_nil, usedAfter_nil, usedAfter_nil, matrixUsedCells_false,
        matrixUsedCells_false, Finset.image_empty]
    | cons R rs ih =>
      rw [List.map_cons]
      have h1 := usedAfter_cons (Matrix.of fun (_ : Fin b) (_ : Fin a) ↦ false)
        (swapRect R) (rs.map swapRect)
      have h2 := usedAfter_cons (Matrix.of fun (_ : Fin a) (_ : Fin b) ↦ false) R rs
      rw [h1, h2, ih, himg_rect, Finset.image_union]
  refine ⟨moves.map swapRect, fun i hi ↦ ?_, ?_⟩
  · have him : i < moves.length := by simpa using hi
    have hv := hval i him
    rw [List.getElem_map, ← List.map_take]
    change 1 ≤ 1 + i ∧ rectFits b a (swapRect moves[i]) ∧
      ((swapRect moves[i]).toFinset.card = 1 + i ∨
        (swapRect moves[i]).toFinset.card = 1 + i + 1) ∧
      Disjoint (swapRect moves[i]).toFinset
        (usedAfter (Matrix.of fun (_ : Fin b) (_ : Fin a) ↦ false)
          ((moves.take i).map swapRect))
    rw [hused, himg_rect, Finset.card_image_of_injective _ hswap_inj]
    refine ⟨hv.1, ?_, hv.2.2.1, ?_⟩
    · rw [rectFits_iff, hbox, himg_rect]
      exact Finset.image_subset_image hv.2.1
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨y₂, hy₂, heq⟩
      have hy : y₁ = y₂ := hswap_inj heq.symm
      subst hy
      exact Finset.disjoint_left.mp hv.2.2.2 hy₁ hy₂
  · change usedAfter (Matrix.of fun (_ : Fin b) (_ : Fin a) ↦ false) (moves.map swapRect) =
      gridBoxFinset b a
    rw [hused, hcov, hbox]

/-! ### Section 2: Two-Player PackIt! Game -/

private lemma sdiff_union_card_lt {m n : ℕ} {U : Finset (Fin 2 → ℤ)} {R : GenIntRect 2}
    (hfit : rectFits m n R) (hdisj : Disjoint R.toFinset U) :
    (gridBoxFinset m n \ (U ∪ R.toFinset)).card < (gridBoxFinset m n \ U).card := by
  have hsub : gridBoxFinset m n \ (U ∪ R.toFinset) ⊂ gridBoxFinset m n \ U := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun hxU ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hxU)⟩, fun h ↦ ?_⟩
    obtain ⟨x, hxR⟩ := R.nonempty_toFinset
    have hxU : x ∈ gridBoxFinset m n \ U :=
      Finset.mem_sdiff.mpr ⟨hfit hxR, Finset.disjoint_left.mp hdisj hxR⟩
    rw [← h] at hxU
    exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_union_right _ hxR)
  exact Finset.card_lt_card hsub

/-- Winning-position predicate for the two-player alternating PackIt! game (`intro.tex:82`,
`conclusion.tex:11`) on `m × n`: starting with occupied cells `U` at turn `t`, the current player
has a forced win iff some legal turn-`t` rectangle placement leaves the opponent without a winning
strategy from `(U ∪ R.toFinset, t + 1)`. Defined by well-founded recursion on remaining empty
cells `(gridBoxFinset m n \ U).card`. -/
def FirstPlayerWinsFrom (m n : ℕ) (U : Finset (Fin 2 → ℤ)) (t : ℕ) : Prop :=
  1 ≤ t ∧ ∃ R : GenIntRect 2, ∃ (_ : rectFits m n R), ∃ (_ : Disjoint R.toFinset U),
    (R.toFinset.card = t ∨ R.toFinset.card = t + 1) ∧
    ¬ FirstPlayerWinsFrom m n (U ∪ R.toFinset) (t + 1)
termination_by (gridBoxFinset m n \ U).card
decreasing_by
  exact sdiff_union_card_lt ‹_› ‹_›

/-- Unfolding characterization of `FirstPlayerWinsFrom`. -/
lemma firstPlayerWinsFrom_iff (m n : ℕ) (U : Finset (Fin 2 → ℤ)) (t : ℕ) :
    FirstPlayerWinsFrom m n U t ↔
      1 ≤ t ∧ ∃ R : GenIntRect 2, rectFits m n R ∧
        (R.toFinset.card = t ∨ R.toFinset.card = t + 1) ∧
        Disjoint R.toFinset U ∧ ¬ FirstPlayerWinsFrom m n (U ∪ R.toFinset) (t + 1) := by
  rw [FirstPlayerWinsFrom]
  simp only [exists_prop]
  constructor
  · rintro ⟨ht, R, hfit, hdisj, hcard, hwin⟩
    exact ⟨ht, R, hfit, hcard, hdisj, hwin⟩
  · rintro ⟨ht, R, hfit, hcard, hdisj, hwin⟩
    exact ⟨ht, R, hfit, hdisj, hcard, hwin⟩

/-- In two-player PackIt! on an initially empty `m × n` grid starting at turn `1`, the first
player has a winning strategy. -/
def TwoPlayerFirstWins (m n : ℕ) : Prop := FirstPlayerWinsFrom m n ∅ 1

lemma twoPlayerFirstWins_def (m n : ℕ) :
    TwoPlayerFirstWins m n = FirstPlayerWinsFrom m n ∅ 1 := rfl

/-! ### Section 3: Triangular Numbers, `tau`, `K`, `gamma`, and `primeGapSet` -/

/-- The `k`-th triangular number $T_k = \sum_{i=1}^k i = k(k + 1)/2$. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

lemma tri_def (k : ℕ) : tri k = k * (k + 1) / 2 := rfl

@[simp] lemma tri_zero : tri 0 = 0 := rfl

lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  rw [tri_def]
  have hev : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m * (2 * m + 1), ?_⟩; ring
    · refine ⟨(2 * m + 1) * (m + 1), ?_⟩; ring
  exact Nat.mul_div_cancel' hev

@[simp] lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  have h1 := two_mul_tri (k + 1)
  have h2 := two_mul_tri k
  have hm : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  linarith

lemma tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [tri_succ]; omega

lemma tri_eq_sum_range (k : ℕ) : tri k = ∑ i ∈ Finset.range k, (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← ih, tri_succ]

lemma tri_eq_sum_Icc (k : ℕ) : tri k = ∑ i ∈ Finset.Icc 1 k, i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← ih, tri_succ]

/-- The largest `k` with $T_k \le r$, given explicitly by
$\lfloor (\sqrt{8r + 1} - 1)/2 \rfloor$. -/
def tau (r : ℕ) : ℕ := (Nat.sqrt (8 * r + 1) - 1) / 2

lemma tau_def (r : ℕ) : tau r = (Nat.sqrt (8 * r + 1) - 1) / 2 := rfl

/-- Characterization `tri k ≤ r ↔ k ≤ tau r`. -/
lemma tri_le_iff_le_tau (k r : ℕ) : tri k ≤ r ↔ k ≤ tau r := by
  rw [tau_def]
  have h2t := two_mul_tri k
  have h1 : tri k ≤ r ↔ (2 * k + 1) * (2 * k + 1) ≤ 8 * r + 1 := by
    constructor <;> intro h <;> nlinarith
  rw [h1, ← Nat.le_sqrt]
  have hpos : 1 ≤ Nat.sqrt (8 * r + 1) := Nat.le_sqrt.mpr (by omega)
  omega

/-- Lower bound `tri (tau r) ≤ r`. -/
lemma tri_tau_le (r : ℕ) : tri (tau r) ≤ r := (tri_le_iff_le_tau _ _).mpr le_rfl

/-- Strict upper bound `r < tri (tau r + 1)`. -/
lemma lt_tri_tau_succ (r : ℕ) : r < tri (tau r + 1) := by
  by_contra h
  have hle : tri (tau r + 1) ≤ r := Nat.not_lt.mp h
  have := (tri_le_iff_le_tau _ _).mp hle
  omega

/-- Uniqueness characterization `tau r = k ↔ tri k ≤ r ∧ r < tri (k + 1)`. -/
theorem tau_eq_iff (r k : ℕ) : tau r = k ↔ tri k ≤ r ∧ r < tri (k + 1) := by
  constructor
  · rintro rfl; exact ⟨tri_tau_le r, lt_tri_tau_succ r⟩
  · rintro ⟨hle, hlt⟩
    have h1 : k ≤ tau r := (tri_le_iff_le_tau _ _).mp hle
    have h2 : tau r < k + 1 := by
      by_contra hge
      have hk1 : k + 1 ≤ tau r := Nat.not_lt.mp hge
      have := (tri_le_iff_le_tau _ _).mpr hk1
      omega
    omega

/-- Exact rectangle count $K(m, n) := \tau(m \cdot n)$ for an `m × n` grid. -/
def K (m n : ℕ) : ℕ := tau (m * n)

lemma K_def (m n : ℕ) : K m n = tau (m * n) := rfl

lemma tri_K_le (m n : ℕ) : tri (K m n) ≤ m * n := tri_tau_le (m * n)

lemma lt_tri_K_succ (m n : ℕ) : m * n < tri (K m n + 1) := lt_tri_tau_succ (m * n)

/-- Gap $\gamma(m, n) := m \cdot n - T_{K(m, n)}$, representing the forced number of expansion
turns in any perfect packing of an `m × n` grid. -/
def gamma (m n : ℕ) : ℕ := m * n - tri (K m n)

lemma gamma_def (m n : ℕ) : gamma m n = m * n - tri (K m n) := rfl

lemma tri_K_add_gamma (m n : ℕ) : tri (K m n) + gamma m n = m * n := by
  rw [gamma_def]; exact Nat.add_sub_of_le (tri_K_le m n)

lemma gamma_le_K (m n : ℕ) : gamma m n ≤ K m n := by
  have h1 := tri_K_add_gamma m n
  have h2 := lt_tri_K_succ m n
  rw [tri_succ] at h2
  omega

/-- Set of prime turn indices $P(m, n) = \{p \text{ prime} \mid n < p \le K(m, n)\}$. -/
def primeGapSet (m n : ℕ) : Finset ℕ := (Finset.Ioc n (K m n)).filter Nat.Prime

lemma primeGapSet_def (m n : ℕ) :
    primeGapSet m n = (Finset.Ioc n (K m n)).filter Nat.Prime := rfl

@[simp, grind =] lemma mem_primeGapSet_iff {m n p : ℕ} :
    p ∈ primeGapSet m n ↔ n < p ∧ p ≤ K m n ∧ p.Prime := by
  rw [primeGapSet_def, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

/-! ### Section 4: `SolitairePackIt!` Decision Problem -/

/-- Canonical instance of `SolitairePackIt!`: an `n × n` partially filled Boolean grid together
with a starting turn number `turn`. -/
structure SolitairePackItInstance where
  /-- Grid dimension `n`. -/
  n : ℕ
  /-- Partially filled `n × n` board (`true` = occupied). -/
  grid : Matrix (Fin n) (Fin n) Bool
  /-- Starting turn number (`1 ≤ turn` for valid instances). -/
  turn : ℕ
  deriving DecidableEq

/-- Extensionality for `SolitairePackItInstance`. -/
@[ext] theorem SolitairePackItInstance.ext {x y : SolitairePackItInstance}
    (hn : x.n = y.n) (hg : HEq x.grid y.grid) (ht : x.turn = y.turn) : x = y := by
  cases x; cases y; simp only at hn hg ht; subst hn ht; cases hg; rfl

/-- Flattened row-major bit-list of a Boolean `n × n` matrix. -/
def flattenGrid {n : ℕ} (G : Matrix (Fin n) (Fin n) Bool) : List Bool :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ G i j

@[simp] lemma length_flattenGrid {n : ℕ} (G : Matrix (Fin n) (Fin n) Bool) :
    (flattenGrid G).length = n * n := by
  rw [flattenGrid, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
    smul_eq_mul]

private lemma length_flatMap_const {α : Type*} (L : List α) (f : α → List Bool) (n : ℕ)
    (hf : ∀ r ∈ L, (f r).length = n) : (L.flatMap f).length = L.length * n := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (List.mem_cons_self ..), ih (fun r hr ↦ hf r (List.mem_cons_of_mem _ hr))]
    ring

private lemma getElem_flatMap_const {α : Type*} (L : List α) (f : α → List Bool) (n : ℕ)
    (hf : ∀ r ∈ L, (f r).length = n) (i j : ℕ) (hi : i < L.length) (hj : j < n) :
    (L.flatMap f)[i * n + j]'(by
      rw [length_flatMap_const L f n hf]
      calc i * n + j < i * n + n := Nat.add_lt_add_left hj _
        _ = (i + 1) * n := by ring
        _ ≤ L.length * n := Nat.mul_le_mul_right n hi) =
      (f (L[i]'hi))[j]'(by rw [hf _ (List.getElem_mem hi)]; exact hj) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hf a (List.mem_cons_self ..)]; exact hj)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have ha_len : (f a).length = n := hf a (List.mem_cons_self ..)
      have hge : (f a).length ≤ (i' + 1) * n + j := by
        rw [ha_len]
        exact le_trans (Nat.le_mul_of_pos_left n (Nat.succ_pos i')) (Nat.le_add_right _ _)
      rw [List.getElem_append_right hge]
      have hsub : (i' + 1) * n + j - (f a).length = i' * n + j := by
        rw [ha_len]
        have : (i' + 1) * n = i' * n + n := by ring
        omega
      simp only [hsub]
      exact ih (fun r hr ↦ hf r (List.mem_cons_of_mem _ hr)) i' (by simpa using hi)

private lemma getElem_flattenGrid {n : ℕ} (G : Matrix (Fin n) (Fin n) Bool)
    (i j : Fin n) :
    (flattenGrid G)[i.1 * n + j.1]'(by
      rw [length_flattenGrid]
      calc i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.2) = G i j := by
  let f : Fin n → List Bool := fun r ↦ (List.finRange n).map fun c ↦ G r c
  have hf : ∀ r ∈ List.finRange n, (f r).length = n := fun r _ ↦ by simp [f]
  have h1 := getElem_flatMap_const (List.finRange n) f n hf i.1 j.1 (by simp [i.2]) j.2
  simp only [f, List.getElem_finRange, List.getElem_map, Fin.cast_mk] at h1
  exact h1

/-- Canonical encoding of `SolitairePackItInstance`: unary `n` (`1^n 0`), row-major `n × n` grid
bits (`n^2` bits), and LSB-first binary `turn` (`Computability.encodeBinaryNat`). Has length
`n + 1 + n^2 + (encodeBinaryNat turn).length = O(n^2 + log_2(turn))`. -/
def encodeSolitairePackIt (x : SolitairePackItInstance) : List Bool :=
  Computability.encodeUnaryNat x.n ++ flattenGrid x.grid ++ Computability.encodeBinaryNat x.turn

lemma encodeSolitairePackIt_def (x : SolitairePackItInstance) :
    encodeSolitairePackIt x =
      Computability.encodeUnaryNat x.n ++ flattenGrid x.grid ++
        Computability.encodeBinaryNat x.turn := rfl

@[simp] lemma length_encodeSolitairePackIt (x : SolitairePackItInstance) :
    (encodeSolitairePackIt x).length =
      x.n + 1 + x.n * x.n + (Computability.encodeBinaryNat x.turn).length := by
  simp [encodeSolitairePackIt_def, length_flattenGrid, add_assoc]

/-- Injectivity of `encodeSolitairePackIt`. -/
theorem encodeSolitairePackIt_injective : Function.Injective encodeSolitairePackIt := by
  intro x y heq
  have hn_tok := congrArg (fun L ↦ Computability.nthUnaryToken L 0) heq
  rw [encodeSolitairePackIt_def, encodeSolitairePackIt_def, List.append_assoc, List.append_assoc,
    Computability.nthUnaryToken_encodeUnaryNat_append,
    Computability.nthUnaryToken_encodeUnaryNat_append] at hn_tok
  dsimp only at hn_tok
  rcases x with ⟨nx, Gx, tx⟩
  rcases y with ⟨ny, Gy, ty⟩
  dsimp only at hn_tok
  subst hn_tok
  simp only [encodeSolitairePackIt_def, List.append_assoc] at heq
  have htail := List.append_cancel_left heq
  have hfg : flattenGrid Gx = flattenGrid Gy := by
    have htake := congrArg (List.take (nx * nx)) htail
    rwa [List.take_left' (length_flattenGrid Gx), List.take_left' (length_flattenGrid Gy)] at htake
  have hbin : Computability.encodeBinaryNat tx = Computability.encodeBinaryNat ty := by
    have hdrop := congrArg (List.drop (nx * nx)) htail
    rwa [List.drop_left' (length_flattenGrid Gx), List.drop_left' (length_flattenGrid Gy)] at hdrop
  have ht : tx = ty := Computability.encodeBinaryNat_injective hbin
  have hG : Gx = Gy := by
    ext i j
    have hij := congrArg (fun L : List Bool ↦ L.getD (i.1 * nx + j.1) false) hfg
    have hidx : i.1 * nx + j.1 < nx * nx := by
      calc i.1 * nx + j.1 < i.1 * nx + nx := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * nx := by ring
        _ ≤ nx * nx := Nat.mul_le_mul_right nx i.2
    have hlenx : (flattenGrid Gx).length = nx * nx := length_flattenGrid Gx
    have hleny : (flattenGrid Gy).length = nx * nx := length_flattenGrid Gy
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hlenx ▸ hidx), List.getElem?_eq_getElem (hleny ▸ hidx),
      Option.getD_some, Option.getD_some, getElem_flattenGrid, getElem_flattenGrid] at hij
    exact hij
  rw [hG, ht]

/-- The `SolitairePackIt!` decision language: instances `(n, G, turn)` with `1 ≤ turn` that admit
a sequence of valid rectangle placements completing `G` to a full packing of `n × n`. -/
def solitairePackItLanguage : Set SolitairePackItInstance :=
  {x | 1 ≤ x.turn ∧ ∃ moves, IsPerfectPackingFrom x.n x.n x.grid x.turn moves}

lemma solitairePackItLanguage_def :
    solitairePackItLanguage =
      {x : SolitairePackItInstance |
        1 ≤ x.turn ∧ ∃ moves, IsPerfectPackingFrom x.n x.n x.grid x.turn moves} := rfl

@[simp, grind =] lemma mem_solitairePackItLanguage_iff {x : SolitairePackItInstance} :
    x ∈ solitairePackItLanguage ↔
      1 ≤ x.turn ∧ ∃ moves, IsPerfectPackingFrom x.n x.n x.grid x.turn moves := Iff.rfl

end Papers.arxiv_2403_12195
