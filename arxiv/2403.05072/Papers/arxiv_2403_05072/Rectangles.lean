module

/- Source paper attribution (adapted work):
Krishna Menon, "Sum of squares of hook lengths and contents", arXiv:2403.05072,
https://arxiv.org/abs/2403.05072 (published in Australasian Journal of Combinatorics,
Volume 92(1) (2025), pp. 70-79). Original paper copyright (c) 2024 Krishna Menon,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original author or licensor is implied. See
Papers/arxiv_2403_05072/README.md. -/

public import Mathlib.Data.Rat.Cast.Defs
public import Papers.arxiv_2403_05072.SquaredIdentity

/-!
# Rectangles in Young Diagrams and Partial Hook Lengths (`arXiv:2403.05072`, Section 3)

This module formalizes Section 3 ("Rectangles in partitions") of Krishna Menon, *Sum of squares of
hook lengths and contents* (`arXiv:2403.05072`, `main.tex`), defining
rectangles, thick rectangles, thin rectangles, and the partial hook length $\tilde{h}(u)$ of a
cell in a Young diagram, and proving the exact rectangle-count formulas in terms of hook lengths
and partial hook lengths.

## Main declarations

- **Rectangles, thick rectangles, and thin rectangles**:
  `YoungDiagram.rectangles`, `YoungDiagram.thickRectangles`, `YoungDiagram.thinRectangles`,
  `YoungDiagram.rectangleCells`, `YoungDiagram.rectangleCells_injOn`, membership characterizations
  (`mem_rectangles`, `mem_thickRectangles`, `mem_thinRectangles`, `rectangleCells_subset_iff_mem`),
  disjointness, and `YoungDiagram.card_rectangles_eq`.
- **Direct cell-coordinate sums**:
  `YoungDiagram.card_rectangles_eq_sum`, `YoungDiagram.card_thickRectangles_eq_sum`,
  `YoungDiagram.card_thinRectangles_eq_sum_hookLength`, together with the direct bijection
  `YoungDiagram.thinRectanglesEquivHookConfigs`.
- **Partial hook length $\tilde{h}(u)$**:
  `YoungDiagram.partialHookLength`, `YoungDiagram.partialHookLength_def`,
  `YoungDiagram.card_filter_hookTriples₂_eq_partialHookLength_sq`,
  `YoungDiagram.card_hookTriples₂_eq_sum_partialHookLength_sq`.
- **Rectangle-count formula via hook lengths and partial hook lengths**:
  `YoungDiagram.two_mul_card_thickRectangles_eq_sum_partialHookLength_sq`,
  `YoungDiagram.card_rectangles_eq_sum_hookLength_add_div_two`,
  `YoungDiagram.two_mul_card_rectangles_eq`, `YoungDiagram.card_rectangles_rat`,
  `Nat.Partition.card_rectangles_rat`,
  `Nat.Partition.card_rectangles_eq_sum_hookLength_add_div_two`.
- **Concrete witnesses**:
  `Nat.Partition.singletonSecondRow_two_rectangles_eq_thin`,
  `Nat.Partition.example5542_rectangles_nonempty_thick`,
  `YoungDiagram.thickRectangles_eq_empty_iff`.

## Source correspondence

All references are to `main.tex`, Section 3 (lines 446–482):
- Thick and thin rectangle definitions (lines 448–451): `YoungDiagram.rectangles`,
  `YoungDiagram.thickRectangles`, `YoungDiagram.thinRectangles`, `YoungDiagram.rectangleCells`,
  `YoungDiagram.rectangleCells_injOn`.
- Direct rectangle formulas (line 453): `YoungDiagram.card_rectangles_eq_sum`,
  `YoungDiagram.card_thickRectangles_eq_sum`.
- Two-to-one correspondence between $N_2(\mu)$ and thick rectangles (lines 456–458):
  `YoungDiagram.cellPairs₂EquivBoolThickRectangles`, `YoungDiagram.card_cellPairs₂_eq_two_mul`.
- Partial hook length $\tilde{h}(u)$ and $H_2(\mu)$ fiber count (lines 460–470):
  `YoungDiagram.partialHookLength`,
  `YoungDiagram.card_filter_hookTriples₂_eq_partialHookLength_sq`,
  `YoungDiagram.card_hookTriples₂_eq_sum_partialHookLength_sq`.
- Thin-rectangle count (line 472): `YoungDiagram.thinRectanglesEquivHookConfigs`,
  `YoungDiagram.card_thinRectangles_eq_sum_hookLength`.
- Rectangle-count formula via hook lengths and partial hook lengths (lines 475–481):
  `YoungDiagram.card_rectangles_rat`,
  `YoungDiagram.card_rectangles_eq_sum_hookLength_add_div_two`,
  `Nat.Partition.card_rectangles_rat`,
  `Nat.Partition.card_rectangles_eq_sum_hookLength_add_div_two`.

## Formalization Notes

None. Note that `Nat.Partition.card_rectangles_rat` and
`Nat.Partition.card_rectangles_eq_sum_hookLength_add_div_two` hold for all `n : ℕ` (including
`n = 0`), generalizing the paper's convention `n ≥ 1`.
-/

@[expose] public section

namespace YoungDiagram

/-! ### Rectangles, thick rectangles, and thin rectangles in a Young diagram -/

/-- The finite set of grid cells `[p.1.1, p.2.1] × [p.1.2, p.2.2]` forming the rectangle with
north-west corner `p.1` and south-east corner `p.2`. -/
def rectangleCells (p : (ℕ × ℕ) × (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  Finset.Icc p.1.1 p.2.1 ×ˢ Finset.Icc p.1.2 p.2.2

/-- Explicit product formula for `YoungDiagram.rectangleCells`. -/
theorem rectangleCells_def (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    rectangleCells p = Finset.Icc p.1.1 p.2.1 ×ˢ Finset.Icc p.1.2 p.2.2 :=
  rfl

@[simp, grind =]
theorem mem_rectangleCells {p : (ℕ × ℕ) × (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ rectangleCells p ↔ (p.1.1 ≤ c.1 ∧ c.1 ≤ p.2.1) ∧ (p.1.2 ≤ c.2 ∧ c.2 ≤ p.2.2) := by
  simp [rectangleCells_def]

/-- When `p.1.1 ≤ p.2.1` and `p.1.2 ≤ p.2.2`, the rectangle with NW corner `p.1` and SE corner
`p.2` lies inside `μ.cells` if and only if its SE corner `p.2` lies in `μ`. -/
theorem rectangleCells_subset_iff_mem {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ)}
    (hr : p.1.1 ≤ p.2.1) (hc : p.1.2 ≤ p.2.2) :
    rectangleCells p ⊆ μ.cells ↔ p.2 ∈ μ := by
  constructor
  · intro hsub
    exact (mem_cells p.2).mp (hsub (mem_rectangleCells.mpr ⟨⟨hr, le_rfl⟩, ⟨hc, le_rfl⟩⟩))
  · intro hp2 c hmem
    rw [mem_rectangleCells] at hmem
    exact (mem_cells c).mpr (μ.up_left_mem hmem.1.2 hmem.2.2 hp2)

/-- The finite set of rectangles contained in `μ`, represented by pairs `(nw, se)` with
`nw.1 ≤ se.1`, `nw.2 ≤ se.2`, and `se ∈ μ`. -/
def rectangles (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (μ.cells ×ˢ μ.cells).filter fun p ↦ p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2

/-- Explicit filter formula for `YoungDiagram.rectangles`. -/
theorem rectangles_def (μ : YoungDiagram) :
    μ.rectangles = (μ.cells ×ˢ μ.cells).filter fun p ↦ p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 :=
  rfl

@[simp, grind =]
theorem mem_rectangles {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.rectangles ↔ p.2 ∈ μ ∧ p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 := by
  rw [rectangles_def, Finset.mem_filter, Finset.mem_product, mem_cells, mem_cells]
  constructor
  · rintro ⟨⟨_, hp2⟩, h1, h2⟩
    exact ⟨hp2, h1, h2⟩
  · rintro ⟨hp2, h1, h2⟩
    exact ⟨⟨μ.up_left_mem h1 h2 hp2, hp2⟩, h1, h2⟩

/-- Membership in `μ.rectangles` expressed directly via cell containment
`rectangleCells p ⊆ μ.cells` and corner ordering `p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2`. -/
theorem mem_rectangles_iff_subset {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.rectangles ↔ p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 ∧ rectangleCells p ⊆ μ.cells := by
  rw [mem_rectangles]
  constructor
  · rintro ⟨hp2, h1, h2⟩
    exact ⟨h1, h2, (rectangleCells_subset_iff_mem h1 h2).mpr hp2⟩
  · rintro ⟨h1, h2, hsub⟩
    exact ⟨(rectangleCells_subset_iff_mem h1 h2).mp hsub, h1, h2⟩

/-- Distinct corner pairs `(nw, se)` in `μ.rectangles` determine distinct cell sets
`rectangleCells p`. -/
theorem rectangleCells_injOn (μ : YoungDiagram) :
    Set.InjOn rectangleCells μ.rectangles := by
  intro p hp q hq heq
  rw [Finset.mem_coe, mem_rectangles] at hp hq
  obtain ⟨_, hp1, hp2⟩ := hp
  obtain ⟨_, hq1, hq2⟩ := hq
  have hp_nw : p.1 ∈ rectangleCells q :=
    heq ▸ mem_rectangleCells.mpr ⟨⟨le_rfl, hp1⟩, ⟨le_rfl, hp2⟩⟩
  have hq_nw : q.1 ∈ rectangleCells p :=
    heq.symm ▸ mem_rectangleCells.mpr ⟨⟨le_rfl, hq1⟩, ⟨le_rfl, hq2⟩⟩
  have hp_se : p.2 ∈ rectangleCells q :=
    heq ▸ mem_rectangleCells.mpr ⟨⟨hp1, le_rfl⟩, ⟨hp2, le_rfl⟩⟩
  have hq_se : q.2 ∈ rectangleCells p :=
    heq.symm ▸ mem_rectangleCells.mpr ⟨⟨hq1, le_rfl⟩, ⟨hq2, le_rfl⟩⟩
  rw [mem_rectangleCells] at hp_nw hq_nw hp_se hq_se
  exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))

/-- The finite set of **thick rectangles** in `μ`: rectangles whose height `se.1 - nw.1 + 1 > 1`
and width `se.2 - nw.2 + 1 > 1` (equivalently `nw.1 < se.1` and `nw.2 < se.2`). -/
def thickRectangles (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  μ.rectangles.filter fun p ↦ p.1.1 < p.2.1 ∧ p.1.2 < p.2.2

/-- Explicit filter formula for `YoungDiagram.thickRectangles`. -/
theorem thickRectangles_def (μ : YoungDiagram) :
    μ.thickRectangles = μ.rectangles.filter fun p ↦ p.1.1 < p.2.1 ∧ p.1.2 < p.2.2 :=
  rfl

@[simp, grind =]
theorem mem_thickRectangles {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.thickRectangles ↔ p.2 ∈ μ ∧ p.1.1 < p.2.1 ∧ p.1.2 < p.2.2 := by
  rw [thickRectangles_def, Finset.mem_filter, mem_rectangles]
  constructor
  · rintro ⟨⟨hp2, _, _⟩, h1, h2⟩
    exact ⟨hp2, h1, h2⟩
  · rintro ⟨hp2, h1, h2⟩
    exact ⟨⟨hp2, h1.le, h2.le⟩, h1, h2⟩

/-- Every thick rectangle is a rectangle. -/
theorem thickRectangles_subset (μ : YoungDiagram) : μ.thickRectangles ⊆ μ.rectangles :=
  Finset.filter_subset _ _

/-- The finite set of **thin rectangles** in `μ`: rectangles in `μ` that are not thick (height
`1` or width `1`). -/
def thinRectangles (μ : YoungDiagram) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  μ.rectangles \ μ.thickRectangles

/-- Explicit difference formula for `YoungDiagram.thinRectangles`. -/
theorem thinRectangles_def (μ : YoungDiagram) :
    μ.thinRectangles = μ.rectangles \ μ.thickRectangles :=
  rfl

@[simp, grind =]
theorem mem_thinRectangles {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ)} :
    p ∈ μ.thinRectangles ↔
      p.2 ∈ μ ∧ p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 ∧ (p.1.1 = p.2.1 ∨ p.1.2 = p.2.2) := by
  rw [thinRectangles_def, Finset.mem_sdiff, mem_rectangles, mem_thickRectangles]
  constructor
  · rintro ⟨⟨hp2, h1, h2⟩, hnot⟩
    refine ⟨hp2, h1, h2, ?_⟩
    by_contra hne
    push Not at hne
    exact hnot ⟨hp2, lt_of_le_of_ne h1 hne.1, lt_of_le_of_ne h2 hne.2⟩
  · rintro ⟨hp2, h1, h2, heq⟩
    refine ⟨⟨hp2, h1, h2⟩, ?_⟩
    rintro ⟨_, hlt1, hlt2⟩
    omega

/-- Every thin rectangle is a rectangle. -/
theorem thinRectangles_subset (μ : YoungDiagram) : μ.thinRectangles ⊆ μ.rectangles :=
  Finset.sdiff_subset

/-- Thick rectangles and thin rectangles are disjoint. -/
theorem disjoint_thickRectangles_thinRectangles (μ : YoungDiagram) :
    Disjoint μ.thickRectangles μ.thinRectangles :=
  disjoint_sdiff_self_right

/-- Thick and thin rectangles partition `μ.rectangles`. -/
theorem thickRectangles_union_thinRectangles (μ : YoungDiagram) :
    μ.thickRectangles ∪ μ.thinRectangles = μ.rectangles :=
  Finset.union_sdiff_of_subset (thickRectangles_subset μ)

/-- Total rectangle count splits as thick rectangles plus thin rectangles. -/
theorem card_rectangles_eq (μ : YoungDiagram) :
    μ.rectangles.card = μ.thickRectangles.card + μ.thinRectangles.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_thickRectangles_thinRectangles μ),
    thickRectangles_union_thinRectangles]

/-- A Young diagram has no thick rectangles if and only if it is a hook diagram. -/
theorem thickRectangles_eq_empty_iff (μ : YoungDiagram) :
    μ.thickRectangles = ∅ ↔ μ.IsHookDiagram := by
  rw [Finset.eq_empty_iff_forall_notMem, isHookDiagram_def]
  constructor
  · intro h h11
    exact h ((0, 0), (1, 1)) (mem_thickRectangles.mpr ⟨h11, Nat.zero_lt_one, Nat.zero_lt_one⟩)
  · intro hnot p hp
    rw [mem_thickRectangles] at hp
    have h1 : 1 ≤ p.2.1 := by omega
    have h2 : 1 ≤ p.2.2 := by omega
    exact hnot (μ.up_left_mem h1 h2 hp.1)

/-! ### Direct rectangle and thick-rectangle counts over `μ.cells` -/

/-- The total number of rectangles in `μ` equals `∑ u ∈ μ.cells, (u.1 + 1) * (u.2 + 1)`
(the 0-indexed version of `∑_{u=(i,j)∈λ} i j`). -/
theorem card_rectangles_eq_sum (μ : YoungDiagram) :
    μ.rectangles.card = ∑ u ∈ μ.cells, (u.1 + 1) * (u.2 + 1) := by
  have hmaps : ∀ p ∈ μ.rectangles, p.2 ∈ μ.cells := fun _ hp ↦ (mem_rectangles.mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hfib : μ.rectangles.filter (fun p ↦ p.2 = u) =
      (Finset.range (u.1 + 1) ×ˢ Finset.range (u.2 + 1)) ×ˢ {u} := by
    ext ⟨⟨i₁, j₁⟩, se⟩
    simp only [Finset.mem_filter, mem_rectangles, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨⟨hu, by omega, by omega⟩, rfl⟩
  rw [hfib, Finset.card_product, Finset.card_product, Finset.card_singleton, mul_one,
    Finset.card_range, Finset.card_range]

/-- The number of thick rectangles in `μ` equals `∑ u ∈ μ.cells, u.1 * u.2`
(the 0-indexed version of `∑_{u=(i,j)∈λ} (i - 1)(j - 1)`). -/
theorem card_thickRectangles_eq_sum (μ : YoungDiagram) :
    μ.thickRectangles.card = ∑ u ∈ μ.cells, u.1 * u.2 := by
  have hmaps : ∀ p ∈ μ.thickRectangles, p.2 ∈ μ.cells := fun _ hp ↦ (mem_thickRectangles.mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hfib : μ.thickRectangles.filter (fun p ↦ p.2 = u) =
      (Finset.range u.1 ×ˢ Finset.range u.2) ×ˢ {u} := by
    ext ⟨⟨i₁, j₁⟩, se⟩
    simp only [Finset.mem_filter, mem_thickRectangles, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨⟨hu, h1, h2⟩, rfl⟩
  rw [hfib, Finset.card_product, Finset.card_product, Finset.card_singleton, mul_one,
    Finset.card_range, Finset.card_range]

/-! ### Bijection between thin rectangles and `H¹(μ)` -/

/-- Direct bijection between thin rectangles in `μ` and 1-labeled hook configurations `H¹(μ)`,
sending a thin rectangle `(nw, se)` to `(nw, fun _ ↦ se)`. -/
def thinRectanglesEquivHookConfigs (μ : YoungDiagram) :
    ↥μ.thinRectangles ≃ ↥(μ.hookConfigs 1) where
  toFun p :=
    ⟨(p.1.1, fun _ ↦ p.1.2), by
      have hp := mem_thinRectangles.mp p.2
      rw [mem_hookConfigs]
      refine ⟨μ.up_left_mem hp.2.1 hp.2.2.1 hp.1, fun _ ↦ ?_⟩
      rw [mem_hook]
      rcases hp.2.2.2 with hr | hc
      · rcases eq_or_lt_of_le hp.2.2.1 with hc_eq | hc_lt
        · exact Or.inl (Prod.ext hr.symm hc_eq.symm)
        · exact Or.inr (Or.inl ⟨hp.1, hr.symm, hc_lt⟩)
      · rcases eq_or_lt_of_le hp.2.1 with hr_eq | hr_lt
        · exact Or.inl (Prod.ext hr_eq.symm hc.symm)
        · exact Or.inr (Or.inr ⟨hp.1, hc.symm, hr_lt⟩)⟩
  invFun q :=
    ⟨(q.1.1, q.1.2 0), by
      have hq := mem_hookConfigs.mp q.2
      have hhook := hq.2 0
      rw [mem_hook] at hhook
      rw [mem_thinRectangles]
      rcases hhook with heq | ⟨hv, hr, hc⟩ | ⟨hv, hc, hr⟩
      · exact ⟨heq ▸ hq.1, by rw [heq], by rw [heq], Or.inl (congrArg Prod.fst heq).symm⟩
      · exact ⟨hv, hr.ge, hc.le, Or.inl hr.symm⟩
      · exact ⟨hv, hr.le, hc.ge, Or.inr hc.symm⟩⟩
  left_inv p := Subtype.ext rfl
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i ↦ ?_)
    rw [Fin.eq_zero i]

@[simp]
theorem thinRectanglesEquivHookConfigs_apply (μ : YoungDiagram) (p : ↥μ.thinRectangles) :
    (thinRectanglesEquivHookConfigs μ p : (ℕ × ℕ) × (Fin 1 → ℕ × ℕ)) = (p.1.1, fun _ ↦ p.1.2) :=
  rfl

@[simp]
theorem thinRectanglesEquivHookConfigs_symm_apply (μ : YoungDiagram)
    (q : ↥(μ.hookConfigs 1)) :
    ((thinRectanglesEquivHookConfigs μ).symm q : (ℕ × ℕ) × (ℕ × ℕ)) = (q.1.1, q.1.2 0) :=
  rfl

/-- The number of thin rectangles in `μ` equals `∑ u ∈ μ.cells, μ.hookLength u`
(`arXiv:2403.05072`, Section 3). -/
theorem card_thinRectangles_eq_sum_hookLength (μ : YoungDiagram) :
    μ.thinRectangles.card = ∑ u ∈ μ.cells, μ.hookLength u := by
  have hcard := Fintype.card_congr (thinRectanglesEquivHookConfigs μ)
  simp only [Fintype.card_coe, card_hookConfigs, pow_one] at hcard
  exact hcard

/-! ### Two-to-one correspondence between `N₂(μ)` and thick rectangles -/

/-- Canonical two-to-one bijection `N₂(μ) ≃ Bool × thickRectangles μ` (`arXiv:2403.05072`,
Section 3): pairs `((i₁, j₁), (i₂, j₂))` with `i₁ < i₂, j₁ < j₂` map to `false` paired with the
rectangle, and swapped pairs `((i₂, j₂), (i₁, j₁))` map to `true`. -/
def cellPairs₂EquivBoolThickRectangles (μ : YoungDiagram) :
    ↥μ.cellPairs₂ ≃ Bool × ↥μ.thickRectangles where
  toFun p :=
    if h : p.1.1.1 < p.1.2.1 then
      (false, ⟨p.1, by
        have hp := mem_cellPairs₂.mp p.2
        have hp2 := (mem_cellPairs.mp hp.1).2
        rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact mem_thickRectangles.mpr ⟨hp2, h1, h2⟩
        · omega⟩)
    else
      (true, ⟨(p.1.2, p.1.1), by
        have hp := mem_cellPairs₂.mp p.2
        have hp1 := (mem_cellPairs.mp hp.1).1
        rcases hp.2 with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact absurd h1 h
        · exact mem_thickRectangles.mpr ⟨hp1, h1, h2⟩⟩)
  invFun
    | (false, r) =>
      ⟨r.1, by
        have hr := mem_thickRectangles.mp r.2
        exact mem_cellPairs₂.mpr
          ⟨mem_cellPairs.mpr ⟨μ.up_left_mem hr.2.1.le hr.2.2.le hr.1, hr.1⟩,
            Or.inl ⟨hr.2.1, hr.2.2⟩⟩⟩
    | (true, r) =>
      ⟨(r.1.2, r.1.1), by
        have hr := mem_thickRectangles.mp r.2
        exact mem_cellPairs₂.mpr
          ⟨mem_cellPairs.mpr ⟨hr.1, μ.up_left_mem hr.2.1.le hr.2.2.le hr.1⟩,
            Or.inr ⟨hr.2.1, hr.2.2⟩⟩⟩
  left_inv p := by
    dsimp only
    by_cases h : p.1.1.1 < p.1.2.1
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
  right_inv q := by
    rcases q with ⟨b, ⟨⟨u, v⟩, hr⟩⟩
    have hlt : u.1 < v.1 := (mem_thickRectangles.mp hr).2.1
    cases b
    · dsimp only
      rw [dite_eq_left hlt]
    · dsimp only
      rw [dite_eq_right (Nat.not_lt.mpr hlt.le)]

@[simp]
theorem cellPairs₂EquivBoolThickRectangles_symm_false (μ : YoungDiagram)
    (r : ↥μ.thickRectangles) :
    ((cellPairs₂EquivBoolThickRectangles μ).symm (false, r) : (ℕ × ℕ) × (ℕ × ℕ)) = r.1 :=
  rfl

@[simp]
theorem cellPairs₂EquivBoolThickRectangles_symm_true (μ : YoungDiagram)
    (r : ↥μ.thickRectangles) :
    ((cellPairs₂EquivBoolThickRectangles μ).symm (true, r) : (ℕ × ℕ) × (ℕ × ℕ)) = (r.1.2, r.1.1) :=
  rfl

/-- `N₂(μ)` has cardinality twice the number of thick rectangles in `μ`. -/
theorem card_cellPairs₂_eq_two_mul (μ : YoungDiagram) :
    μ.cellPairs₂.card = 2 * μ.thickRectangles.card := by
  have hcard := Fintype.card_congr (cellPairs₂EquivBoolThickRectangles μ)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool] using hcard

/-! ### Partial hook length $\tilde{h}(u)$ and fiberwise count of $H_2(\mu)$ -/

/-- The **partial hook length** $\tilde{h}(u)$ of cell $u = (i, j)$ in `μ`: `0` on the main
diagonal ($i = j$), the arm length `μ.armLength u` ($\lambda_i - j$ in 1-based coordinates) below
the diagonal ($i > j$), and the leg length `μ.legLength u` ($\lambda'_j - i$ in 1-based
coordinates) above the diagonal ($i < j$). -/
def partialHookLength (μ : YoungDiagram) (u : ℕ × ℕ) : ℕ :=
  if u.1 = u.2 then 0
  else if u.2 < u.1 then μ.armLength u
  else μ.legLength u

/-- Definitional formula for `YoungDiagram.partialHookLength`. -/
theorem partialHookLength_def (μ : YoungDiagram) (u : ℕ × ℕ) :
    μ.partialHookLength u =
      if u.1 = u.2 then 0
      else if u.2 < u.1 then μ.armLength u
      else μ.legLength u :=
  rfl

/-- On the main diagonal, `partialHookLength` vanishes. -/
@[simp, grind =]
theorem partialHookLength_diag (μ : YoungDiagram) {i : ℕ} :
    μ.partialHookLength (i, i) = 0 := by
  simp [partialHookLength_def]

/-- Strictly above the main diagonal (`u.1 < u.2`), `partialHookLength` equals `legLength`. -/
theorem partialHookLength_of_lt (μ : YoungDiagram) {u : ℕ × ℕ} (h : u.1 < u.2) :
    μ.partialHookLength u = μ.legLength u := by
  rw [partialHookLength_def, ite_eq_right h.ne, ite_eq_right (Nat.not_lt.mpr h.le)]

/-- Strictly below the main diagonal (`u.2 < u.1`), `partialHookLength` equals `armLength`. -/
theorem partialHookLength_of_gt (μ : YoungDiagram) {u : ℕ × ℕ} (h : u.2 < u.1) :
    μ.partialHookLength u = μ.armLength u := by
  rw [partialHookLength_def, ite_eq_right h.ne', ite_eq_left h]

/-- Transposing a Young diagram preserves `partialHookLength` at the swapped cell. -/
@[simp]
theorem partialHookLength_transpose (μ : YoungDiagram) (u : ℕ × ℕ) :
    μ.transpose.partialHookLength u = μ.partialHookLength u.swap := by
  rw [partialHookLength_def, partialHookLength_def, Prod.fst_swap, Prod.snd_swap,
    armLength_transpose, legLength_transpose]
  rcases lt_trichotomy u.1 u.2 with hlt | heq | hgt
  · rw [ite_eq_right hlt.ne, ite_eq_right (Nat.not_lt.mpr hlt.le), ite_eq_right hlt.ne',
      ite_eq_left hlt]
  · rw [ite_eq_left heq, ite_eq_left heq.symm]
  · rw [ite_eq_right hgt.ne', ite_eq_left hgt, ite_eq_right hgt.ne,
      ite_eq_right (Nat.not_lt.mpr hgt.le)]

/-- For every cell `u ∈ μ`, the number of triples in `H₂(μ)` with starred cell `u` equals
`μ.partialHookLength u ^ 2` (`arXiv:2403.05072`, Section 3). -/
theorem card_filter_hookTriples₂_eq_partialHookLength_sq {μ : YoungDiagram} {u : ℕ × ℕ}
    (hu : u ∈ μ) :
    (μ.hookTriples₂.filter fun p ↦ p.1 = u).card = μ.partialHookLength u ^ 2 := by
  rcases lt_trichotomy u.1 u.2 with hlt | heq | hgt
  · rw [partialHookLength_of_lt μ hlt, ← card_leg, sq]
    have hfib : μ.hookTriples₂.filter (fun p ↦ p.1 = u) = {u} ×ˢ (μ.leg u ×ˢ μ.leg u) := by
      ext ⟨a, v₁, v₂⟩
      simp only [Finset.mem_filter, mem_hookTriples₂, Finset.mem_product, Finset.mem_singleton,
        mem_leg]
      constructor
      · rintro ⟨⟨_, hv1, hv2, hcases⟩, rfl⟩
        rcases hcases with ⟨_, _, _, _, hgt'⟩ | ⟨h1c, h2c, h1r, h2r, _⟩
        · omega
        · exact ⟨rfl, ⟨hv1, h1c, h1r⟩, ⟨hv2, h2c, h2r⟩⟩
      · rintro ⟨rfl, ⟨hv1, h1c, h1r⟩, ⟨hv2, h2c, h2r⟩⟩
        exact ⟨⟨hu, hv1, hv2, Or.inr ⟨h1c, h2c, h1r, h2r, hlt⟩⟩, rfl⟩
    rw [hfib, Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul]
  · rw [partialHookLength_def, ite_eq_left heq, zero_pow two_ne_zero]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, v₁, v₂⟩ hp
    rw [Finset.mem_filter, mem_hookTriples₂] at hp
    rcases hp with ⟨⟨_, _, _, ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩, rfl⟩ <;> omega
  · rw [partialHookLength_of_gt μ hgt, ← card_arm, sq]
    have hfib : μ.hookTriples₂.filter (fun p ↦ p.1 = u) = {u} ×ˢ (μ.arm u ×ˢ μ.arm u) := by
      ext ⟨a, v₁, v₂⟩
      simp only [Finset.mem_filter, mem_hookTriples₂, Finset.mem_product, Finset.mem_singleton,
        mem_arm]
      constructor
      · rintro ⟨⟨_, hv1, hv2, hcases⟩, rfl⟩
        rcases hcases with ⟨h1r, h2r, h1c, h2c, _⟩ | ⟨_, _, _, _, hlt'⟩
        · exact ⟨rfl, ⟨hv1, h1r, h1c⟩, ⟨hv2, h2r, h2c⟩⟩
        · omega
      · rintro ⟨rfl, ⟨hv1, h1r, h1c⟩, ⟨hv2, h2r, h2c⟩⟩
        exact ⟨⟨hu, hv1, hv2, Or.inl ⟨h1r, h2r, h1c, h2c, hgt⟩⟩, rfl⟩
    rw [hfib, Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul]

/-- The cardinality of `H₂(μ)` is `∑ u ∈ μ.cells, μ.partialHookLength u ^ 2`. -/
@[simp, grind =]
theorem card_hookTriples₂_eq_sum_partialHookLength_sq (μ : YoungDiagram) :
    μ.hookTriples₂.card = ∑ u ∈ μ.cells, μ.partialHookLength u ^ 2 := by
  have hmaps : ∀ p ∈ μ.hookTriples₂, p.1 ∈ μ.cells := fun _ hp ↦ (mem_hookTriples₂.mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun _ hu ↦ card_filter_hookTriples₂_eq_partialHookLength_sq hu

/-! ### Number of rectangles in `μ` via hook lengths and partial hook lengths -/

/-- Twice the number of thick rectangles in `μ` equals `∑ u ∈ μ.cells, μ.partialHookLength u ^ 2`,
obtained via the bijection `φ₂ : H₂(μ) ≃ N₂(μ)` (`arXiv:2403.05072`, Section 3). -/
theorem two_mul_card_thickRectangles_eq_sum_partialHookLength_sq (μ : YoungDiagram) :
    2 * μ.thickRectangles.card = ∑ u ∈ μ.cells, μ.partialHookLength u ^ 2 := by
  have hphi2 := Fintype.card_congr μ.phi2Equiv
  simp only [Fintype.card_coe] at hphi2
  rw [← card_cellPairs₂_eq_two_mul, ← hphi2, card_hookTriples₂_eq_sum_partialHookLength_sq]

/-- Evenness divisibility: `2 ∣ ∑ u ∈ μ.cells, μ.partialHookLength u ^ 2`. -/
theorem two_dvd_sum_partialHookLength_sq (μ : YoungDiagram) :
    2 ∣ ∑ u ∈ μ.cells, μ.partialHookLength u ^ 2 :=
  ⟨μ.thickRectangles.card, (two_mul_card_thickRectangles_eq_sum_partialHookLength_sq μ).symm⟩

/-- Exact `ℕ`-division rectangle-count formula (`arXiv:2403.05072`, Section 3): the number of
rectangles in `μ` equals
`∑ u ∈ μ.cells, μ.hookLength u + (∑ u ∈ μ.cells, μ.partialHookLength u ^ 2) / 2`. -/
theorem card_rectangles_eq_sum_hookLength_add_div_two (μ : YoungDiagram) :
    μ.rectangles.card =
      ∑ u ∈ μ.cells, μ.hookLength u + (∑ u ∈ μ.cells, μ.partialHookLength u ^ 2) / 2 := by
  rw [card_rectangles_eq, add_comm μ.thickRectangles.card,
    card_thinRectangles_eq_sum_hookLength,
    ← two_mul_card_thickRectangles_eq_sum_partialHookLength_sq,
    Nat.mul_div_right _ (by decide)]

/-- Natural-number double form of the rectangle-count formula (`arXiv:2403.05072`, Section 3). -/
theorem two_mul_card_rectangles_eq (μ : YoungDiagram) :
    2 * μ.rectangles.card =
      2 * (∑ u ∈ μ.cells, μ.hookLength u) + ∑ u ∈ μ.cells, μ.partialHookLength u ^ 2 := by
  rw [card_rectangles_eq, mul_add, add_comm (2 * μ.thickRectangles.card),
    card_thinRectangles_eq_sum_hookLength, two_mul_card_thickRectangles_eq_sum_partialHookLength_sq]

/-- Rectangle-count formula over `ℚ` (`arXiv:2403.05072`, Section 3): the number of rectangles in
the Young diagram `μ` is
`∑ u ∈ μ.cells, μ.hookLength u + (1 / 2) * ∑ u ∈ μ.cells, μ.partialHookLength u ^ 2`. -/
theorem card_rectangles_rat (μ : YoungDiagram) :
    (μ.rectangles.card : ℚ) =
      ∑ u ∈ μ.cells, (μ.hookLength u : ℚ) +
        (1 / 2 : ℚ) * ∑ u ∈ μ.cells, (μ.partialHookLength u : ℚ) ^ 2 := by
  have h := congrArg ((↑) : ℕ → ℚ) μ.two_mul_card_rectangles_eq
  push_cast at h
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0)
  have h2 : (2 : ℚ) * (1 / 2) = 1 := by
    rw [one_div, mul_inv_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0)]
  rw [h, mul_add, ← mul_assoc 2 (1 / 2), h2, one_mul]

end YoungDiagram

namespace Nat.Partition

/-- Direct coordinate formula for the number of rectangles in the Young diagram of a partition
`lam : n.Partition`: `∑ u ∈ (ofPartition lam).cells, (u.1 + 1) * (u.2 + 1)`. -/
theorem card_rectangles_eq_sum {n : ℕ} (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).rectangles.card =
      ∑ u ∈ (YoungDiagram.ofPartition lam).cells, (u.1 + 1) * (u.2 + 1) :=
  (YoungDiagram.ofPartition lam).card_rectangles_eq_sum

/-- Direct coordinate formula for the number of thick rectangles in the Young diagram of a
partition `lam : n.Partition`: `∑ u ∈ (ofPartition lam).cells, u.1 * u.2`. -/
theorem card_thickRectangles_eq_sum {n : ℕ} (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).thickRectangles.card =
      ∑ u ∈ (YoungDiagram.ofPartition lam).cells, u.1 * u.2 :=
  (YoungDiagram.ofPartition lam).card_thickRectangles_eq_sum

/-- Number of thin rectangles in `YoungDiagram.ofPartition lam`:
`∑ u ∈ (ofPartition lam).cells, (ofPartition lam).hookLength u`. -/
theorem card_thinRectangles_eq_sum_hookLength {n : ℕ} (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).thinRectangles.card =
      ∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.ofPartition lam).hookLength u :=
  (YoungDiagram.ofPartition lam).card_thinRectangles_eq_sum_hookLength

/-- Exact `ℕ`-division rectangle-count formula for any partition `lam : n.Partition`
(`arXiv:2403.05072`, Section 3). -/
theorem card_rectangles_eq_sum_hookLength_add_div_two {n : ℕ} (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).rectangles.card =
      ∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.ofPartition lam).hookLength u +
        (∑ u ∈ (YoungDiagram.ofPartition lam).cells,
          (YoungDiagram.ofPartition lam).partialHookLength u ^ 2) / 2 :=
  (YoungDiagram.ofPartition lam).card_rectangles_eq_sum_hookLength_add_div_two

/-- Rectangle-count formula for partitions over `ℚ` (`arXiv:2403.05072`, Section 3, generalizing
`1 ≤ n` to all `n : ℕ`): the number of rectangles in `YoungDiagram.ofPartition lam` is
`∑ u, h(u) + (1 / 2) * ∑ u, partialHookLength(u)^2` over `ℚ`. -/
theorem card_rectangles_rat {n : ℕ} (lam : n.Partition) :
    ((YoungDiagram.ofPartition lam).rectangles.card : ℚ) =
      ∑ u ∈ (YoungDiagram.ofPartition lam).cells,
        ((YoungDiagram.ofPartition lam).hookLength u : ℚ) +
        (1 / 2 : ℚ) *
          ∑ u ∈ (YoungDiagram.ofPartition lam).cells,
            ((YoungDiagram.ofPartition lam).partialHookLength u : ℚ) ^ 2 :=
  (YoungDiagram.ofPartition lam).card_rectangles_rat

/-! ### Concrete Section 3 witnesses -/

/-- For the hook partition `(3, 1) ⊢ 4`, there are no thick rectangles, so every rectangle is thin
and the number of rectangles equals the sum of hook lengths. -/
theorem singletonSecondRow_two_rectangles_eq_thin :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).thickRectangles = ∅ ∧
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).rectangles.card =
        ∑ u ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).cells,
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).hookLength u := by
  have h0 := (YoungDiagram.thickRectangles_eq_empty_iff _).mpr
    (isHookDiagram_singletonSecondRow 2)
  have h1 :=
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).card_rectangles_eq
  rw [h0, Finset.card_empty, zero_add, card_thinRectangles_eq_sum_hookLength] at h1
  exact ⟨h0, h1⟩

/-- For the non-hook partition `(5, 5, 4, 2) ⊢ 16`, there is at least one thick rectangle and the
rational rectangle-count formula holds. -/
theorem example5542_rectangles_nonempty_thick :
    ((0, 0), (1, 1)) ∈ (YoungDiagram.ofPartition example5542).thickRectangles ∧
      ((YoungDiagram.ofPartition example5542).rectangles.card : ℚ) =
        ∑ u ∈ (YoungDiagram.ofPartition example5542).cells,
          ((YoungDiagram.ofPartition example5542).hookLength u : ℚ) +
          (1 / 2 : ℚ) *
            ∑ u ∈ (YoungDiagram.ofPartition example5542).cells,
              ((YoungDiagram.ofPartition example5542).partialHookLength u : ℚ) ^ 2 := by
  have h11 : (1, 1) ∈ YoungDiagram.ofPartition example5542 := by
    by_contra hnot
    rw [← YoungDiagram.isHookDiagram_def, ← isHookDiagram_iff] at hnot
    exact not_isHookDiagram_example5542 hnot
  exact ⟨YoungDiagram.mem_thickRectangles.mpr ⟨h11, Nat.zero_lt_one, Nat.zero_lt_one⟩,
    card_rectangles_rat example5542⟩

end Nat.Partition
