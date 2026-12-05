module
/- Source paper attribution (adapted work): "The distilled Vietoris Rips filtration for
   persistent homology and a new memory efficient algorithm" by Musashi Ayrton Koyama, Vanessa
   Robins, Katharine Turner (2024), https://arxiv.org/abs/2412.07805.
   Copyright (c) 2024 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07805/README.md. -/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2412_07805.PersistentHomology

/-!
# Section 2.3: Vietoris-Rips Complexes, Total Simplex Ordering, and Persistence Barcodes

This module formalizes Subsection 2.3 (`Vietoris-Rips complexes and filtrations`, lines 318–456 of
`arxiv_copy.tex`):
- Definition 2.21 (`simplexDiam`),
- Definition 2.22 (`vietorisRipsComplex`, `vietorisRipsAbstractComplex`),
- Remark 2.23 (`IsSemiMetric`),
- Lemma 2.24 (`vietorisRipsComplex_mono`),
- Definition 2.25 (`vietorisRipsFiltration`) & Remark 2.26 (`vietorisRipsTop`),
- Definition 2.27 (`extendVertexLabeling`),
- Definition 2.28 (`OrderedLabelSubsets`, `sortLabels`, `sortSimplex`),
- Definition 2.29 (`simplexLT`),
- Lemma 2.30 (`simplexLT_irrefl`, `simplexLT_trans`, `simplexLT_trichotomous`),
- Definition 2.31 & Remark 2.32 (`simplexWiseVietorisRipsFiltration`),
- Definitions 2.33–2.35 (`vrBirthValue`, `vrDeathValue`, `vrPersistence`, `HasTrivialPersistence`,
  `persistenceBarcode`).
-/

@[expose] public section

namespace Papers.arxiv_2412_07805

open Finset

/-- **Remark 2.23** (`Semi-metric space`, `arxiv_copy.tex` lines 334–336):
A distance function `d : X → X → ℝ` satisfying `d(x, x) = 0`, non-negativity, and symmetry
(without requiring the triangle inequality). -/
structure IsSemiMetric {X : Type*} (d : X → X → ℝ) : Prop where
  /-- Zero self-distance `d(x, x) = 0`. -/
  diag_zero : ∀ x : X, d x x = 0
  /-- Non-negativity `0 ≤ d(x, y)`. -/
  nonneg : ∀ x y : X, 0 ≤ d x y
  /-- Symmetry `d(x, y) = d(y, x)`. -/
  symm : ∀ x y : X, d x y = d y x

/-- Concrete producer: every `PseudoMetricSpace` (and hence every `MetricSpace`) defines a
semi-metric. -/
theorem isSemiMetric_dist (X : Type*) [PseudoMetricSpace X] :
    IsSemiMetric (dist : X → X → ℝ) where
  diag_zero := dist_self
  nonneg := fun _ _ => dist_nonneg
  symm := dist_comm

/-- **Definition 2.21** (`Diameter of a simplex`, `arxiv_copy.tex` lines 323–325):
For a finite point set / simplex `σ ⊆ X`, `diam(σ) = max_{x, y ∈ σ} d(x, y)`. -/
noncomputable def simplexDiam {X : Type*} [PseudoMetricSpace X] (σ : Finset X) : ℝ :=
  Metric.diam (σ : Set X)

theorem simplexDiam_nonneg {X : Type*} [PseudoMetricSpace X] (σ : Finset X) :
    0 ≤ simplexDiam σ :=
  Metric.diam_nonneg

@[simp]
theorem simplexDiam_empty (X : Type*) [PseudoMetricSpace X] :
    simplexDiam (∅ : Finset X) = 0 := by
  simp [simplexDiam]

@[simp]
theorem simplexDiam_singleton {X : Type*} [PseudoMetricSpace X] (x : X) :
    simplexDiam ({x} : Finset X) = 0 := by
  simp [simplexDiam]

theorem simplexDiam_pair {X : Type*} [DecidableEq X] [PseudoMetricSpace X] (x y : X) :
    simplexDiam ({x, y} : Finset X) = dist x y := by
  unfold simplexDiam
  rw [Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair]

theorem dist_le_simplexDiam_of_mem {X : Type*} [PseudoMetricSpace X] {σ : Finset X} {x y : X}
    (hx : x ∈ σ) (hy : y ∈ σ) :
    dist x y ≤ simplexDiam σ :=
  Metric.dist_le_diam_of_mem σ.finite_toSet.isBounded hx hy

theorem simplexDiam_mono {X : Type*} [PseudoMetricSpace X] {σ τ : Finset X} (h : σ ⊆ τ) :
    simplexDiam σ ≤ simplexDiam τ :=
  Metric.diam_mono (Finset.coe_subset.mpr h) τ.finite_toSet.isBounded

theorem simplexDiam_le_iff {X : Type*} [PseudoMetricSpace X] {σ : Finset X} {r : ℝ}
    (hr : 0 ≤ r) :
    simplexDiam σ ≤ r ↔ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r := by
  constructor
  · intro h x hx y hy
    exact le_trans (dist_le_simplexDiam_of_mem hx hy) h
  · intro h
    exact Metric.diam_le_of_forall_dist_le hr h

/-- Any simplex `σ` with `2 ≤ σ.card` achieves its diameter on a pair of distinct vertices in
`σ`. -/
theorem exists_mem_dist_eq_simplexDiam {X : Type*} [PseudoMetricSpace X]
    {σ : Finset X} (hcard : 2 ≤ σ.card) :
    ∃ x ∈ σ, ∃ y ∈ σ, x ≠ y ∧ dist x y = simplexDiam σ := by
  classical
  have h1 : 1 < σ.card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  have hoff_ne : σ.offDiag.Nonempty := ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩⟩
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_max⟩ :=
    Finset.exists_mem_eq_sup' hoff_ne (fun p : X × X => dist p.1 p.2)
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy_mem
  refine ⟨x, hx, y, hy, hne, le_antisymm (dist_le_simplexDiam_of_mem hx hy) ?_⟩
  apply Metric.diam_le_of_forall_dist_le dist_nonneg
  intro a ha b hb
  by_cases hab : a = b
  · subst hab
    rw [dist_self]
    exact dist_nonneg
  · have hab_mem : (a, b) ∈ σ.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
    have hsup := Finset.le_sup' (fun p : X × X => dist p.1 p.2) hab_mem
    simpa [hxy_max] using hsup

/-- **Definition 2.22** (`Vietoris-Rips complex at scale r`, `arxiv_copy.tex` lines 330–332):
`𝒱_r(X)` consists of all nonempty finite subsets `σ ⊆ X` with `diam(σ) ≤ r`. -/
def vietorisRipsComplex (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    PreAbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ simplexDiam σ ≤ r}
  isRelLowerSet_faces := fun {_} hσ =>
    ⟨hσ.1, fun _ hτσ hτne => ⟨hτne, le_trans (simplexDiam_mono hτσ) hσ.2⟩⟩

@[simp]
theorem mem_vietorisRipsComplex_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ} {σ : Finset X} :
    σ ∈ vietorisRipsComplex X r ↔ σ.Nonempty ∧ simplexDiam σ ≤ r :=
  Iff.rfl

/-- For `0 ≤ r`, `𝒱_r(X)` contains all singletons and hence upgrades to an
`AbstractSimplicialComplex X`. -/
def vietorisRipsAbstractComplex (X : Type*) [PseudoMetricSpace X] (r : ℝ) (hr : 0 ≤ r) :
    AbstractSimplicialComplex X :=
  { vietorisRipsComplex X r with
    singleton_mem := fun v => ⟨Finset.singleton_nonempty v, by simpa using hr⟩ }

/-- **Lemma 2.24** (`\label{vr-is-actually-a-filtration}`, `arxiv_copy.tex` lines 340–343):
For `r₁ ≤ r₂`, `𝒱_{r₁}(X) ⊆ 𝒱_{r₂}(X)`. -/
theorem vietorisRipsComplex_mono {X : Type*} [PseudoMetricSpace X] {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    vietorisRipsComplex X r₁ ≤ vietorisRipsComplex X r₂ :=
  fun _ hσ => ⟨hσ.1, le_trans hσ.2 hr⟩

/-- **Definition 2.25** (`Vietoris-Rips filtration`, `arxiv_copy.tex` lines 345–347):
`𝒱_•(X)` is the scale-indexed filtration `r ↦ 𝒱_r(X)`. -/
def vietorisRipsFiltration (X : Type*) [PseudoMetricSpace X] :
    ℝ → PreAbstractSimplicialComplex X :=
  vietorisRipsComplex X

theorem vietorisRipsFiltration_isFiltration (X : Type*) [PseudoMetricSpace X] :
    IsFiltration (vietorisRipsFiltration X) :=
  fun _ _ hr => vietorisRipsComplex_mono hr

/-- **Remark 2.26** (`𝒱_∞(X)`, `arxiv_copy.tex` lines 349–351):
`𝒱_∞(X)` is the full simplicial complex spanning all nonempty subsets of `X`. -/
abbrev vietorisRipsTop (X : Type*) : PreAbstractSimplicialComplex X :=
  ⊤

theorem vietorisRipsComplex_eq_top_of_diam_univ_le {X : Type*} [Fintype X] [PseudoMetricSpace X]
    {r : ℝ} (hr : simplexDiam (Finset.univ : Finset X) ≤ r) :
    vietorisRipsComplex X r = vietorisRipsTop X := by
  ext σ
  change σ ∈ vietorisRipsComplex X r ↔ σ.Nonempty
  rw [mem_vietorisRipsComplex_iff]
  exact ⟨fun h => h.1, fun hne => ⟨hne, le_trans (simplexDiam_mono (Finset.subset_univ σ)) hr⟩⟩

/-- **Definition 2.27** (`Extension of ψ`,
`arxiv_copy.tex` lines 357–360):
Given a vertex indexing bijection `ψ : X ≃ Fin |X|`, extends `ψ` to simplices by mapping a
simplex `σ` to its set of vertex labels. -/
def extendVertexLabeling {X : Type*} [Fintype X] (ψ : X ≃ Fin (Fintype.card X))
    (σ : Finset X) : Finset (Fin (Fintype.card X)) :=
  σ.map ψ.toEmbedding

@[simp]
theorem card_extendVertexLabeling {X : Type*} [Fintype X] (ψ : X ≃ Fin (Fintype.card X))
    (σ : Finset X) :
    (extendVertexLabeling ψ σ).card = σ.card :=
  Finset.card_map ψ.toEmbedding

theorem extendVertexLabeling_injective {X : Type*} [Fintype X]
    (ψ : X ≃ Fin (Fintype.card X)) :
    Function.Injective (extendVertexLabeling ψ) :=
  Finset.map_injective ψ.toEmbedding

/-- **Definition 2.28** (`Ordered subsets A(n) and sort`,
`arxiv_copy.tex` lines 365–372):
`A(n)` is the set of strictly increasing sequences of labels in `Fin n`, and `sortLabels` maps a
finite set of labels to its increasing list. -/
def OrderedLabelSubsets (n : ℕ) : Set (List (Fin n)) :=
  {l : List (Fin n) | l.Pairwise (· < ·)}

/-- Concrete producer: the empty list belongs to `OrderedLabelSubsets n`. -/
theorem nil_mem_orderedLabelSubsets (n : ℕ) : ([] : List (Fin n)) ∈ OrderedLabelSubsets n :=
  List.Pairwise.nil

/-- Sorts a `Finset (Fin n)` into strictly increasing order. -/
def sortLabels {n : ℕ} (S : Finset (Fin n)) : List (Fin n) :=
  S.sort (· ≤ ·)

theorem sortLabels_mem_orderedLabelSubsets {n : ℕ} (S : Finset (Fin n)) :
    sortLabels S ∈ OrderedLabelSubsets n :=
  S.sortedLT_sort.pairwise

/-- Shorthand `sort(σ) := sort(ψ(σ))` (`arxiv_copy.tex` line 370). -/
def sortSimplex {X : Type*} [Fintype X] (ψ : X ≃ Fin (Fintype.card X))
    (σ : Finset X) : List (Fin (Fintype.card X)) :=
  sortLabels (extendVertexLabeling ψ σ)

theorem sortLabels_injective {n : ℕ} : Function.Injective (sortLabels (n := n)) := by
  intro S₁ S₂ h
  ext x
  have hmem := congrArg (x ∈ ·) h
  simpa [sortLabels, Finset.mem_sort] using hmem

theorem sortSimplex_injective {X : Type*} [Fintype X] (ψ : X ≃ Fin (Fintype.card X)) :
    Function.Injective (sortSimplex ψ) :=
  sortLabels_injective.comp (extendVertexLabeling_injective ψ)

/-- Key lexicographic insertion lemma on sorted lists: if `l₁` and `l₂` are strictly increasing
lists representing `insert a T` and `insert b T` with `a ∉ T`, `b ∉ T`, and `a < b`, then
`List.Lex (· < ·) l₁ l₂`. -/
theorem pairwise_lt_lex_of_insert {α : Type*} [LinearOrder α] [DecidableEq α] :
    ∀ {l₁ l₂ : List α} {T : Finset α} {a b : α},
      l₁.Pairwise (· < ·) →
      l₂.Pairwise (· < ·) →
      (∀ z, z ∈ l₁ ↔ z ∈ insert a T) →
      (∀ z, z ∈ l₂ ↔ z ∈ insert b T) →
      a ∉ T →
      b ∉ T →
      a < b →
      List.Lex (· < ·) l₁ l₂
  | [], _, T, a, _, _, _, hmem₁, _, _, _, _ =>
    False.elim (List.not_mem_nil ((hmem₁ a).mpr (Finset.mem_insert_self a T)))
  | _ :: _, [], T, _, b, _, _, _, hmem₂, _, _, _ =>
    False.elim (List.not_mem_nil ((hmem₂ b).mpr (Finset.mem_insert_self b T)))
  | h₁ :: t₁, h₂ :: t₂, T, a, b, hp₁, hp₂, hmem₁, hmem₂, haT, hbT, hab => by
    obtain ⟨hh₁_lt, ht₁_pw⟩ := List.pairwise_cons.mp hp₁
    obtain ⟨hh₂_lt, ht₂_pw⟩ := List.pairwise_cons.mp hp₂
    have hmin₁ : ∀ z ∈ insert a T, h₁ ≤ z := by
      intro z hz
      rcases List.mem_cons.mp ((hmem₁ z).mpr hz) with rfl | hzt
      · exact le_rfl
      · exact le_of_lt (hh₁_lt z hzt)
    have hh₁_le_h₂ : h₁ ≤ h₂ := by
      have hh₂_in : h₂ ∈ insert b T := (hmem₂ h₂).mp (List.mem_cons_self)
      rcases Finset.mem_insert.mp hh₂_in with rfl | hh₂T
      · exact le_trans (hmin₁ a (Finset.mem_insert_self a T)) (le_of_lt hab)
      · exact hmin₁ h₂ (Finset.mem_insert_of_mem hh₂T)
    rcases lt_or_eq_of_le hh₁_le_h₂ with hlt | rfl
    · exact List.Lex.rel hlt
    · have hh₁_ne_a : h₁ ≠ a := by
        intro heq
        subst heq
        have ha_in_b : h₁ ∈ insert b T := (hmem₂ h₁).mp List.mem_cons_self
        rcases Finset.mem_insert.mp ha_in_b with rfl | hT
        · exact lt_irrefl h₁ hab
        · exact haT hT
      have hh₁_ne_b : h₁ ≠ b := by
        intro heq
        subst heq
        have hb_in_a : h₁ ∈ insert a T := (hmem₁ h₁).mp List.mem_cons_self
        rcases Finset.mem_insert.mp hb_in_a with rfl | hT
        · exact lt_irrefl h₁ hab
        · exact hbT hT
      apply List.Lex.cons
      refine pairwise_lt_lex_of_insert (T := T.erase h₁) ht₁_pw ht₂_pw ?_ ?_ ?_ ?_ hab
      · intro z
        constructor
        · intro hzt
          have hzne : z ≠ h₁ := ne_of_gt (hh₁_lt z hzt)
          have hz_in : z ∈ insert a T := (hmem₁ z).mp (List.mem_cons_of_mem h₁ hzt)
          rcases Finset.mem_insert.mp hz_in with hza | hzT
          · rw [hza]
            exact Finset.mem_insert_self a _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzne, hzT⟩)
        · intro hz_in
          have hz_orig : z ∈ insert a T := by
            rcases Finset.mem_insert.mp hz_in with hza | hzT
            · rw [hza]
              exact Finset.mem_insert_self a T
            · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hzT)
          have hzne : z ≠ h₁ := by
            rcases Finset.mem_insert.mp hz_in with hza | hzT
            · rw [hza]
              exact hh₁_ne_a.symm
            · exact (Finset.mem_erase.mp hzT).1
          rcases List.mem_cons.mp ((hmem₁ z).mpr hz_orig) with rfl | hzt
          · exact False.elim (hzne rfl)
          · exact hzt
      · intro z
        constructor
        · intro hzt
          have hzne : z ≠ h₁ := ne_of_gt (hh₂_lt z hzt)
          have hz_in : z ∈ insert b T := (hmem₂ z).mp (List.mem_cons_of_mem h₁ hzt)
          rcases Finset.mem_insert.mp hz_in with hzb | hzT
          · rw [hzb]
            exact Finset.mem_insert_self b _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzne, hzT⟩)
        · intro hz_in
          have hz_orig : z ∈ insert b T := by
            rcases Finset.mem_insert.mp hz_in with hzb | hzT
            · rw [hzb]
              exact Finset.mem_insert_self b T
            · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hzT)
          have hzne : z ≠ h₁ := by
            rcases Finset.mem_insert.mp hz_in with hzb | hzT
            · rw [hzb]
              exact hh₁_ne_b.symm
            · exact (Finset.mem_erase.mp hzT).1
          rcases List.mem_cons.mp ((hmem₂ z).mpr hz_orig) with rfl | hzt
          · exact False.elim (hzne rfl)
          · exact hzt
      · simp [haT]
      · simp [hbT]

/-- Exact characterization of `sortSimplex` order upon inserting `z ∉ σ` vs `x ∉ σ`:
`sortSimplex ψ (insert z σ) <_{lex} sortSimplex ψ (insert x σ) ↔ ψ z < ψ x`. -/
theorem sortSimplex_insert_lex_iff {X : Type*} [Fintype X] [DecidableEq X]
    (ψ : X ≃ Fin (Fintype.card X)) {σ : Finset X} {z x : X} (hz : z ∉ σ) (hx : x ∉ σ) :
    List.Lex (· < ·) (sortSimplex ψ (insert z σ)) (sortSimplex ψ (insert x σ)) ↔
      ψ z < ψ x := by
  have hz_not : ψ z ∉ extendVertexLabeling ψ σ := by
    simp [extendVertexLabeling, hz]
  have hx_not : ψ x ∉ extendVertexLabeling ψ σ := by
    simp [extendVertexLabeling, hx]
  have hmem_z :
      ∀ u, u ∈ sortSimplex ψ (insert z σ) ↔ u ∈ insert (ψ z) (extendVertexLabeling ψ σ) := by
    intro u
    simp [sortSimplex, sortLabels, extendVertexLabeling]
  have hmem_x :
      ∀ u, u ∈ sortSimplex ψ (insert x σ) ↔ u ∈ insert (ψ x) (extendVertexLabeling ψ σ) := by
    intro u
    simp [sortSimplex, sortLabels, extendVertexLabeling]
  constructor
  · intro hlex
    rcases lt_trichotomy (ψ z) (ψ x) with hlt | heq | hgt
    · exact hlt
    · have hzx : z = x := ψ.injective heq
      subst hzx
      exact False.elim (Std.Asymm.asymm _ _ hlex hlex)
    · have hrev :=
        pairwise_lt_lex_of_insert
          (sortLabels_mem_orderedLabelSubsets _)
          (sortLabels_mem_orderedLabelSubsets _)
          hmem_x hmem_z hx_not hz_not hgt
      exact False.elim (Std.Asymm.asymm _ _ hlex hrev)
  · intro hlt
    exact pairwise_lt_lex_of_insert
      (sortLabels_mem_orderedLabelSubsets _)
      (sortLabels_mem_orderedLabelSubsets _)
      hmem_z hmem_x hz_not hx_not hlt

/-- **Definition 2.29** (`Binary relation < on 𝒱_∞(X)`,
`arxiv_copy.tex` lines 376–387):
Compares simplices first by diameter, then by dimension, then by lexicographic order of sorted
vertex labels. -/
def simplexLT {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (σ τ : Finset X) : Prop :=
  simplexDiam σ < simplexDiam τ ∨
    (simplexDiam σ = simplexDiam τ ∧
      (simplexDim σ < simplexDim τ ∨
        (simplexDim σ = simplexDim τ ∧
          List.Lex (· < ·) (sortSimplex ψ σ) (sortSimplex ψ τ))))

/-- For `0`-simplices `{x}` and `{y}`, `simplexLT ψ {x} {y} ↔ ψ x < ψ y`. -/
theorem simplexLT_singleton_iff {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (x y : X) :
    simplexLT ψ {x} {y} ↔ ψ x < ψ y := by
  classical
  unfold simplexLT
  simp only [simplexDiam_singleton, lt_self_iff_false, true_and, false_or]
  have hdim : simplexDim ({x} : Finset X) = 0 := by simp [simplexDim_def]
  have hdim_y : simplexDim ({y} : Finset X) = 0 := by simp [simplexDim_def]
  rw [hdim, hdim_y]
  simp only [lt_self_iff_false, true_and, false_or]
  simpa using sortSimplex_insert_lex_iff ψ (σ := ∅) (Finset.notMem_empty x) (Finset.notMem_empty y)

/-- Nonempty simplices of `𝒱_∞(X)` equipped with a vertex labeling `ψ`. -/
abbrev NonemptySimplex (X : Type*) : Type _ :=
  {σ : Finset X // σ.Nonempty}

/-- Tuple key embedding `NonemptySimplex X` into the lexicographic product
`ℝ ×ₗ (ℕ ×ₗ List (Fin |X|))`. -/
noncomputable def simplexOrderKey {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (σ : NonemptySimplex X) :
    ℝ ×ₗ (ℕ ×ₗ List (Fin (Fintype.card X))) :=
  toLex (simplexDiam σ.1, toLex (simplexDim σ.1, sortSimplex ψ σ.1))

theorem simplexOrderKey_injective {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) :
    Function.Injective (simplexOrderKey ψ) := by
  intro σ τ h
  have h3 : sortSimplex ψ σ.1 = sortSimplex ψ τ.1 := by
    have hp := congrArg ofLex h
    have hp2 := congrArg (ofLex ∘ Prod.snd) hp
    exact congrArg Prod.snd hp2
  exact Subtype.ext (sortSimplex_injective ψ h3)

theorem simplexOrderKey_lt_iff {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (σ τ : NonemptySimplex X) :
    simplexOrderKey ψ σ < simplexOrderKey ψ τ ↔ simplexLT ψ σ.1 τ.1 := by
  unfold simplexOrderKey simplexLT
  rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]
  rfl

/-- **Lemma 2.30** (`arxiv_copy.tex` lines 395–397):
The binary relation `simplexLT ψ` defines a strict total order on `𝒱_∞(X)` (`NonemptySimplex X`):
irreflexive, transitive, and trichotomous. -/
theorem simplexLT_irrefl {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {σ : Finset X} (hσ : σ.Nonempty) :
    ¬ simplexLT ψ σ σ := by
  rw [← simplexOrderKey_lt_iff ψ ⟨σ, hσ⟩ ⟨σ, hσ⟩]
  exact lt_irrefl _

theorem simplexLT_trans {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {σ τ ν : Finset X}
    (hσ : σ.Nonempty) (hτ : τ.Nonempty) (hν : ν.Nonempty)
    (h₁ : simplexLT ψ σ τ) (h₂ : simplexLT ψ τ ν) :
    simplexLT ψ σ ν := by
  rw [← simplexOrderKey_lt_iff ψ ⟨σ, hσ⟩ ⟨ν, hν⟩]
  exact lt_trans
    ((simplexOrderKey_lt_iff ψ ⟨σ, hσ⟩ ⟨τ, hτ⟩).mpr h₁)
    ((simplexOrderKey_lt_iff ψ ⟨τ, hτ⟩ ⟨ν, hν⟩).mpr h₂)

theorem simplexLT_trichotomous {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {σ τ : Finset X}
    (hσ : σ.Nonempty) (hτ : τ.Nonempty) :
    simplexLT ψ σ τ ∨ σ = τ ∨ simplexLT ψ τ σ := by
  rcases lt_trichotomy (simplexOrderKey ψ ⟨σ, hσ⟩) (simplexOrderKey ψ ⟨τ, hτ⟩) with hlt | heq | hgt
  · exact Or.inl ((simplexOrderKey_lt_iff ψ ⟨σ, hσ⟩ ⟨τ, hτ⟩).mp hlt)
  · exact Or.inr (Or.inl (congrArg Subtype.val (simplexOrderKey_injective ψ heq)))
  · exact Or.inr (Or.inr ((simplexOrderKey_lt_iff ψ ⟨τ, hτ⟩ ⟨σ, hσ⟩).mp hgt))

theorem simplexDiam_le_of_simplexLT {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {σ τ : Finset X} (h : simplexLT ψ σ τ) :
    simplexDiam σ ≤ simplexDiam τ := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Any nonempty proper face `τ ⊂ σ` strictly precedes `σ` under `simplexLT ψ`. -/
theorem simplexLT_of_ssubset {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {τ σ : Finset X} (hτ : τ.Nonempty) (hsub : τ ⊂ σ) :
    simplexLT ψ τ σ := by
  have hdle : simplexDiam τ ≤ simplexDiam σ := simplexDiam_mono hsub.subset
  rcases lt_or_eq_of_le hdle with hdlt | hdeq
  · exact Or.inl hdlt
  · refine Or.inr ⟨hdeq, Or.inl ?_⟩
    have hpos : 0 < τ.card := Finset.card_pos.mpr hτ
    have hclt : τ.card < σ.card := Finset.card_lt_card hsub
    rw [simplexDim_def, simplexDim_def]
    omega

/-- Wrapper around `NonemptySimplex X` carrying the `LinearOrder` induced by `simplexLT ψ`. -/
structure OrderedVRSimplex (X : Type*) where
  /-- Underlying vertex `Finset X` of the simplex. -/
  val : Finset X
  /-- Proof that `val` is nonempty. -/
  nonempty : val.Nonempty

/-- Concrete producer: a singleton `{x}` gives an `OrderedVRSimplex X`. -/
def singletonOrderedVRSimplex {X : Type*} (x : X) : OrderedVRSimplex X :=
  ⟨{x}, Finset.singleton_nonempty x⟩

/-- Equivalence between `OrderedVRSimplex X` and `NonemptySimplex X`. -/
def orderedVRSimplexEquivNonempty (X : Type*) : OrderedVRSimplex X ≃ NonemptySimplex X where
  toFun s := ⟨s.val, s.nonempty⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance instFintypeOrderedVRSimplex (X : Type*) [Fintype X] :
    Fintype (OrderedVRSimplex X) :=
  Fintype.ofEquiv (NonemptySimplex X) (orderedVRSimplexEquivNonempty X).symm

instance instDecidableEqOrderedVRSimplex (X : Type*) [DecidableEq X] :
    DecidableEq (OrderedVRSimplex X) :=
  fun a b => decidable_of_iff (a.val = b.val)
    ⟨fun h => by
      cases a
      cases b
      congr, congrArg OrderedVRSimplex.val⟩

/-- Number `m` of nonempty simplices in `𝒱_∞(X)`. -/
def vrSimplexCount (X : Type*) [Fintype X] : ℕ :=
  Fintype.card (OrderedVRSimplex X)

/-- Order-preserving enumeration `ϕ⁻¹ : Fin m ≃ ` of `𝒱_∞(X)` sorted by `simplexLT ψ`. -/
noncomputable def vrSortedSimplex {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) :
    Fin (vrSimplexCount X) ≃ OrderedVRSimplex X := by
  classical
  let key : OrderedVRSimplex X → ℝ ×ₗ (ℕ ×ₗ List (Fin (Fintype.card X))) :=
    fun s => simplexOrderKey ψ ⟨s.val, s.nonempty⟩
  have hinj : Function.Injective key := fun a b h => by
    have heq := simplexOrderKey_injective ψ h
    cases a
    cases b
    exact congrArg (fun p : NonemptySimplex X => OrderedVRSimplex.mk p.1 p.2) heq
  let lo : LinearOrder (OrderedVRSimplex X) := LinearOrder.lift' key hinj
  exact (@Fintype.orderIsoFinOfCardEq (OrderedVRSimplex X) lo _ (vrSimplexCount X) rfl).toEquiv

theorem vrSortedSimplex_lt_iff {X : Type*} [Fintype X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (i j : Fin (vrSimplexCount X)) :
    i < j ↔ simplexLT ψ (vrSortedSimplex ψ i).val (vrSortedSimplex ψ j).val := by
  classical
  let key : OrderedVRSimplex X → ℝ ×ₗ (ℕ ×ₗ List (Fin (Fintype.card X))) :=
    fun s => simplexOrderKey ψ ⟨s.val, s.nonempty⟩
  have hinj : Function.Injective key := fun a b h => by
    have heq := simplexOrderKey_injective ψ h
    cases a
    cases b
    exact congrArg (fun p : NonemptySimplex X => OrderedVRSimplex.mk p.1 p.2) heq
  let lo : LinearOrder (OrderedVRSimplex X) := LinearOrder.lift' key hinj
  let iso := @Fintype.orderIsoFinOfCardEq (OrderedVRSimplex X) lo _ (vrSimplexCount X) rfl
  have hiff : i < j ↔ @LT.lt (OrderedVRSimplex X) lo.toLT (iso i) (iso j) :=
    iso.lt_iff_lt.symm
  exact hiff.trans (simplexOrderKey_lt_iff ψ _ _)

/-- **Definition 2.31 & Remark 2.32** (`Simplex-wise Vietoris-Rips filtration`, `arxiv_copy.tex`
lines 399–406):
Builds the simplex-wise filtration `(K_i)_{i ∈ {0, ..., m}}` with `K_i = ⋃_{j < i} σ_j` ordered
by `simplexLT ψ`. -/
noncomputable def simplexWiseVietorisRipsFiltration (X : Type*) [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) :
    SimplexWiseFiltration X (vrSimplexCount X) where
  complex k :=
    { faces := {σ : Finset X | ∃ j : Fin (vrSimplexCount X), j.succ ≤ k ∧
        (vrSortedSimplex ψ j).val = σ}
      isRelLowerSet_faces := fun {σ} ⟨j, hjk, hjσ⟩ => by
        subst hjσ
        refine ⟨(vrSortedSimplex ψ j).nonempty, fun τ hτσ hτne => ?_⟩
        rcases eq_or_ne τ (vrSortedSimplex ψ j).val with rfl | hne
        · exact ⟨j, hjk, rfl⟩
        · let sτ : OrderedVRSimplex X := ⟨τ, hτne⟩
          let i : Fin (vrSimplexCount X) := (vrSortedSimplex ψ).symm sτ
          have hi_val : (vrSortedSimplex ψ i).val = τ := by
            simp [i, sτ]
          have hlt_s : simplexLT ψ (vrSortedSimplex ψ i).val (vrSortedSimplex ψ j).val := by
            rw [hi_val]
            exact simplexLT_of_ssubset ψ hτne (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, hne⟩)
          have hij : i < j := (vrSortedSimplex_lt_iff ψ i j).mpr hlt_s
          exact ⟨i, le_trans (Fin.succ_le_succ_iff.mpr (le_of_lt hij)) hjk, hi_val⟩ }
  simplex i := (vrSortedSimplex ψ i).val
  complex_zero := by
    ext σ
    change (∃ j : Fin (vrSimplexCount X), j.succ ≤ 0 ∧ (vrSortedSimplex ψ j).val = σ) ↔ False
    simp only [iff_false, not_exists, not_and]
    intro j hj _
    exact Nat.not_succ_le_zero j.1 hj
  simplex_notMem i := by
    rintro ⟨j, hj, heq⟩
    have hji : j = i := by
      apply (vrSortedSimplex ψ).injective
      cases h1 : vrSortedSimplex ψ j
      cases h2 : vrSortedSimplex ψ i
      rw [h1, h2] at heq
      dsimp at heq
      congr
    subst hji
    exact Nat.lt_irrefl j.1 (Fin.succ_le_castSucc_iff.mp hj)
  complex_succ i := by
    ext σ
    change (∃ j : Fin (vrSimplexCount X), j.succ ≤ i.succ ∧ (vrSortedSimplex ψ j).val = σ) ↔
      σ = (vrSortedSimplex ψ i).val ∨
        ∃ j : Fin (vrSimplexCount X), j.succ ≤ i.castSucc ∧ (vrSortedSimplex ψ j).val = σ
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases eq_or_lt_of_le hj with heq | hlt
      · left
        rw [Fin.succ_injective _ heq]
      · right
        exact ⟨j, Fin.le_castSucc_iff.mpr hlt, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, le_rfl, rfl⟩
      · exact ⟨j, le_trans hj (le_of_lt Fin.castSucc_lt_succ), rfl⟩

theorem simplexWiseVietorisRipsFiltration_simplex {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (i : Fin (vrSimplexCount X)) :
    (simplexWiseVietorisRipsFiltration X ψ).simplex i = (vrSortedSimplex ψ i).val :=
  rfl

/-- **Definition 2.33** (`Birth and death values for Vietoris-Rips filtrations`,
`arxiv_copy.tex` lines 409–411):
For indices `(i, j)` in the simplex-wise VR filtration, the birth value is `diam(σ_i)` and the
death value is `diam(σ_j)`. -/
noncomputable def vrBirthValue {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (i : Fin (vrSimplexCount X)) : ℝ :=
  simplexDiam ((simplexWiseVietorisRipsFiltration X ψ).simplex i)

/-- Death scale `diam(σ_j)` of index `j` in the simplex-wise Vietoris-Rips filtration. -/
noncomputable def vrDeathValue {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (j : Fin (vrSimplexCount X)) : ℝ :=
  simplexDiam ((simplexWiseVietorisRipsFiltration X ψ).simplex j)

/-- **Definition 2.34** (`Persistence`, `arxiv_copy.tex` lines 413–417):
The persistence of `(i, j)` is `diam(σ_j) - diam(σ_i)`; trivial persistence means zero
persistence. -/
noncomputable def vrPersistence {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (i j : Fin (vrSimplexCount X)) : ℝ :=
  vrDeathValue ψ j - vrBirthValue ψ i

/-- Predicate stating that the index pair `(i, j)` in the simplex-wise Vietoris-Rips filtration has
zero persistence (`diam(σ_j) - diam(σ_i) = 0`, `arxiv_copy.tex` line 416). -/
def HasTrivialPersistence {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (i j : Fin (vrSimplexCount X)) : Prop :=
  vrPersistence ψ i j = 0

theorem hasTrivialPersistence_iff {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (i j : Fin (vrSimplexCount X)) :
    HasTrivialPersistence ψ i j ↔
      simplexDiam ((simplexWiseVietorisRipsFiltration X ψ).simplex j) -
        simplexDiam ((simplexWiseVietorisRipsFiltration X ψ).simplex i) = 0 :=
  Iff.rfl

/-- Concrete producer: any diagonal index pair `(i, i)` has trivial persistence. -/
theorem hasTrivialPersistence_self {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (i : Fin (vrSimplexCount X)) :
    HasTrivialPersistence ψ i i := by
  simp [HasTrivialPersistence, vrPersistence, vrBirthValue, vrDeathValue]

/-- **Definition 2.35** (`Persistence barcode, PH_q(X)`, `arxiv_copy.tex` lines 419–423):
The multiset of all left-closed, right-open intervals `[diam(σ_i), diam(σ_j))` over degree-`q`
persistence pairs `(i, j)` of the simplex-wise Vietoris-Rips filtration with non-trivial
persistence. -/
noncomputable def persistenceBarcode (X : Type*) [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) :
    Multiset (Set ℝ) := by
  classical
  let F := simplexWiseVietorisRipsFiltration X ψ
  let pairs : Finset (Fin (vrSimplexCount X) × Fin (vrSimplexCount X)) :=
    Finset.univ.filter fun p => IsPersistencePair F q p.1 p.2 ∧ ¬ HasTrivialPersistence ψ p.1 p.2
  exact pairs.val.map fun p => Set.Ico (vrBirthValue ψ p.1) (vrDeathValue ψ p.2)

end Papers.arxiv_2412_07805
