module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan F. Pulido, José L. Ramírez, Andrés R.
   Vindas-Meléndez, "Generating Trees and Fibonacci Polyominoes", arXiv:2411.17812,
   https://arxiv.org/abs/2411.17812v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.Compact

/-!
# Bargraph Polyominoes: Lattice Parameters, Planar Geometry, and Pick's Theorem

This module formalizes the planar lattice geometry and Euclidean region theory of bargraph
polyominoes used throughout Pulido–Ramírez–Vindas-Meléndez,
*Generating Trees and Fibonacci Polyominoes* (`arXiv:2411.17812v1`).

## Main declarations

- `Papers.arxiv_2411_17812.polyominoArea`, `Papers.arxiv_2411_17812.even_polyominoPerimeter`,
  `Papers.arxiv_2411_17812.polyominoSper`,
  `Papers.arxiv_2411_17812.two_mul_polyominoSper`,
  `Papers.arxiv_2411_17812.polyominoSper_add_internalEdges`: cell area, evenness of exposed
  perimeter, semi-perimeter, and the handshaking identity $\mathrm{sper}(P) + e(P) = 2|P|$.
- `Papers.arxiv_2411_17812.surroundingCells`,
  `Papers.arxiv_2411_17812.polyominoVertexFinset`,
  `Papers.arxiv_2411_17812.innerPointFinset`, `Papers.arxiv_2411_17812.polyominoInn`,
  `Papers.arxiv_2411_17812.boundaryPointFinset`: lattice vertices of unit cells, inner points
  belonging to four surrounding cells, and boundary lattice points.
- `Papers.arxiv_2411_17812.unitCellSquare`, `Papers.arxiv_2411_17812.polyominoRegion`,
  `Papers.arxiv_2411_17812.volume_real_polyominoRegion`,
  `Papers.arxiv_2411_17812.intCast_mem_polyominoRegion_iff`,
  `Papers.arxiv_2411_17812.intCast_mem_interior_polyominoRegion_iff`,
  `Papers.arxiv_2411_17812.intCast_mem_frontier_polyominoRegion_iff`: Euclidean planar region
  $\bigcup_{c \in P} [c_1, c_1 + 1] \times [c_2, c_2 + 1]$, Lebesgue area equals `polyominoArea`,
  and topological interior/frontier characterizations of lattice points.
- `Papers.arxiv_2411_17812.bargraphCells`, `Papers.arxiv_2411_17812.isPolyomino_bargraphCells`,
  `Papers.arxiv_2411_17812.bargraphCells_eq_iff`: bargraph cell configurations associated to
  positive integer column lists, grid connectivity, and injectivity.
- `Papers.arxiv_2411_17812.polyominoArea_bargraphCells_append_singleton`,
  `Papers.arxiv_2411_17812.polyominoSper_bargraphCells_append_singleton`,
  `Papers.arxiv_2411_17812.polyominoInn_bargraphCells_append_singleton`,
  `Papers.arxiv_2411_17812.polyominoSper_bargraphCells`,
  `Papers.arxiv_2411_17812.polyominoInn_bargraphCells`: column-append recurrences and closed
  sums for area, semi-perimeter, and inner points.
- `Papers.arxiv_2411_17812.card_boundaryPointFinset_bargraphCells`,
  `Papers.arxiv_2411_17812.polyominoArea_bargraphCells_add_one`,
  `Papers.arxiv_2411_17812.volume_real_polyominoRegion_bargraphCells_eq_pick`: boundary lattice
  point count, combinatorial Pick's identity, and Euclidean planar Pick's theorem for bargraphs.

## Source correspondence

- `main.tex` (`arXiv:2411.17812v1`):
  - Section 1, bargraphs (lines 173–175): `bargraphCells`, `isPolyomino_bargraphCells`,
    `bargraphCells_eq_iff`.
  - Section 2, polyomino parameters (lines 193–200): `polyominoArea`, `even_polyominoPerimeter`,
    `polyominoSper`, `surroundingCells`, `polyominoVertexFinset`, `innerPointFinset`,
    `polyominoInn`, `boundaryPointFinset`, benchmark `[4, 3, 2, 1, 4, 3, 2, 4]`.
  - Section 2, Euclidean planar region & Pick's theorem (lines 197, 210–219): `unitCellSquare`,
    `polyominoRegion`, `volume_real_polyominoRegion`, `intCast_mem_interior_polyominoRegion_iff`,
    `intCast_mem_frontier_polyominoRegion_iff`, `card_boundaryPointFinset_bargraphCells`,
    `polyominoArea_bargraphCells_add_one`, `volume_real_polyominoRegion_bargraphCells_eq_pick`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

namespace Papers.arxiv_2411_17812

section LatticeParameters

/-- The area $\mathrm{area}(P)$ of a finite lattice cell configuration
$P \subseteq \mathbb{Z} \times \mathbb{Z}$, defined as the number of unit cells in $P$. -/
def polyominoArea (P : Finset (ℤ × ℤ)) : ℕ := P.card

/-- Definitional unfolding of `polyominoArea`. -/
lemma polyominoArea_def (P : Finset (ℤ × ℤ)) : polyominoArea P = P.card := rfl

/-- The empty lattice configuration has area $0$. -/
@[simp, grind =]
lemma polyominoArea_empty : polyominoArea ∅ = 0 := Finset.card_empty

/-- The exposed boundary perimeter of any finite lattice configuration
$P \subseteq \mathbb{Z} \times \mathbb{Z}$ is even. -/
theorem even_polyominoPerimeter (P : Finset (ℤ × ℤ)) :
    Even (Combinatorics.Grid.polyominoPerimeter P) := by
  have h := Combinatorics.Grid.two_mul_internalEdges_add_polyominoPerimeter P
  refine ⟨2 * P.card - Combinatorics.Grid.internalEdges P, ?_⟩
  omega

/-- The semi-perimeter $\mathrm{sper}(P) = \mathrm{perim}(P) / 2$ of a finite lattice cell
configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def polyominoSper (P : Finset (ℤ × ℤ)) : ℕ := Combinatorics.Grid.polyominoPerimeter P / 2

/-- Definitional unfolding of `polyominoSper`. -/
lemma polyominoSper_def (P : Finset (ℤ × ℤ)) :
    polyominoSper P = Combinatorics.Grid.polyominoPerimeter P / 2 := rfl

/-- The empty lattice configuration has semi-perimeter $0$. -/
@[simp, grind =]
lemma polyominoSper_empty : polyominoSper ∅ = 0 := by
  simp [polyominoSper_def, Combinatorics.Grid.polyominoPerimeter_empty]

/-- Twice the semi-perimeter equals the exposed boundary perimeter for any finite lattice cell
configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
lemma two_mul_polyominoSper (P : Finset (ℤ × ℤ)) :
    2 * polyominoSper P = Combinatorics.Grid.polyominoPerimeter P := by
  rw [polyominoSper_def]
  obtain ⟨k, hk⟩ := even_polyominoPerimeter P
  omega

/-- The semi-perimeter and internal shared-side count satisfy
$\mathrm{sper}(P) + e(P) = 2\,\mathrm{area}(P)$. -/
theorem polyominoSper_add_internalEdges (P : Finset (ℤ × ℤ)) :
    polyominoSper P + Combinatorics.Grid.internalEdges P = 2 * polyominoArea P := by
  have h1 := Combinatorics.Grid.two_mul_internalEdges_add_polyominoPerimeter P
  have h2 := two_mul_polyominoSper P
  rw [polyominoArea_def]
  omega

/-- The four unit lattice cells incident to a lattice vertex $z = (x, y) \in \mathbb{Z}^2$:
$(x-1, y-1)$, $(x, y-1)$, $(x-1, y)$, and $(x, y)$. -/
def surroundingCells (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(z.1 - 1, z.2 - 1), (z.1, z.2 - 1), (z.1 - 1, z.2), (z.1, z.2)}

/-- Definitional unfolding of `surroundingCells`. -/
lemma surroundingCells_def (z : ℤ × ℤ) :
    surroundingCells z = {(z.1 - 1, z.2 - 1), (z.1, z.2 - 1), (z.1 - 1, z.2), (z.1, z.2)} := rfl

/-- Explicit four-element membership characterization for `surroundingCells`. -/
lemma mem_surroundingCells {z c : ℤ × ℤ} :
    c ∈ surroundingCells z ↔
      c = (z.1 - 1, z.2 - 1) ∨ c = (z.1, z.2 - 1) ∨ c = (z.1 - 1, z.2) ∨ c = (z.1, z.2) := by
  simp only [surroundingCells_def, Finset.mem_insert, Finset.mem_singleton]

/-- Every lattice vertex $z \in \mathbb{Z} \times \mathbb{Z}$ is incident to exactly $4$ distinct
unit lattice cells in `surroundingCells z`. -/
@[simp, grind =]
lemma card_surroundingCells (z : ℤ × ℤ) : (surroundingCells z).card = 4 := by
  rw [surroundingCells_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega

/-- The finite set of all lattice vertices belonging to at least one unit cell of $P$. -/
def polyominoVertexFinset (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.biUnion fun c ↦ {(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)}

/-- Definitional unfolding of `polyominoVertexFinset`. -/
lemma polyominoVertexFinset_def (P : Finset (ℤ × ℤ)) :
    polyominoVertexFinset P =
      P.biUnion fun c ↦ {(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)} := rfl

/-- The empty configuration has no lattice vertices. -/
@[simp, grind =]
lemma polyominoVertexFinset_empty : polyominoVertexFinset ∅ = ∅ := rfl

/-- A lattice point $z$ belongs to `polyominoVertexFinset P` if and only if at least one of its
four surrounding cells belongs to $P$. -/
@[simp, grind =]
lemma mem_polyominoVertexFinset {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    z ∈ polyominoVertexFinset P ↔ (surroundingCells z ∩ P).Nonempty := by
  simp only [polyominoVertexFinset_def, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, Finset.Nonempty, Finset.mem_inter, mem_surroundingCells]
  constructor
  · rintro ⟨c, hcP, hcz⟩
    refine ⟨c, ?_, hcP⟩
    rcases hcz with rfl | rfl | rfl | rfl <;> simp [Prod.ext_iff]
  · rintro ⟨c, hcz, hcP⟩
    refine ⟨c, hcP, ?_⟩
    rcases hcz with rfl | rfl | rfl | rfl <;> simp [Prod.ext_iff]

/-- The finite set of inner lattice points of $P$: lattice points belonging to all four
surrounding unit cells in $P$. -/
def innerPointFinset (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (polyominoVertexFinset P).filter fun z ↦ surroundingCells z ⊆ P

/-- Definitional unfolding of `innerPointFinset`. -/
lemma innerPointFinset_def (P : Finset (ℤ × ℤ)) :
    innerPointFinset P = (polyominoVertexFinset P).filter fun z ↦ surroundingCells z ⊆ P := rfl

/-- The empty configuration has no inner lattice points. -/
@[simp, grind =]
lemma innerPointFinset_empty : innerPointFinset ∅ = ∅ := by
  simp [innerPointFinset_def]

/-- A lattice point $z$ is an inner point of $P$ if and only if all four surrounding cells of $z$
belong to $P$. -/
@[simp, grind =]
lemma mem_innerPointFinset {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    z ∈ innerPointFinset P ↔ surroundingCells z ⊆ P := by
  simp only [innerPointFinset_def, Finset.mem_filter, mem_polyominoVertexFinset,
    and_iff_right_iff_imp]
  intro hsub
  refine ⟨(z.1, z.2), Finset.mem_inter.mpr ⟨?_, hsub ?_⟩⟩
  · exact mem_surroundingCells.mpr (Or.inr (Or.inr (Or.inr rfl)))
  · exact mem_surroundingCells.mpr (Or.inr (Or.inr (Or.inr rfl)))

/-- A lattice point $z$ is an inner point of $P$ if and only if exactly $4$ cells of
`surroundingCells z` lie in $P$. -/
lemma mem_innerPointFinset_iff_card {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    z ∈ innerPointFinset P ↔ (surroundingCells z ∩ P).card = 4 := by
  rw [mem_innerPointFinset]
  constructor
  · intro hsub
    have hinter : surroundingCells z ∩ P = surroundingCells z :=
      Finset.inter_eq_left.mpr hsub
    rw [hinter, card_surroundingCells]
  · intro hcard
    have hsub : surroundingCells z ∩ P = surroundingCells z := by
      refine Finset.eq_of_subset_of_card_le Finset.inter_subset_left ?_
      rw [hcard, card_surroundingCells]
    exact fun c hc ↦ (Finset.mem_inter.mp (hsub ▸ hc)).2

/-- The inner-point count $\mathrm{inn}(P)$ of a finite lattice cell configuration
$P \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
def polyominoInn (P : Finset (ℤ × ℤ)) : ℕ := (innerPointFinset P).card

/-- Definitional unfolding of `polyominoInn`. -/
lemma polyominoInn_def (P : Finset (ℤ × ℤ)) : polyominoInn P = (innerPointFinset P).card := rfl

/-- The empty lattice configuration has $0$ inner points. -/
@[simp, grind =]
lemma polyominoInn_empty : polyominoInn ∅ = 0 := by
  rw [polyominoInn_def, innerPointFinset_empty, Finset.card_empty]

/-- The finite set of boundary lattice points of $P$, consisting of lattice vertices of $P$ that
are not inner points. -/
def boundaryPointFinset (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  polyominoVertexFinset P \ innerPointFinset P

/-- Definitional unfolding of `boundaryPointFinset`. -/
lemma boundaryPointFinset_def (P : Finset (ℤ × ℤ)) :
    boundaryPointFinset P = polyominoVertexFinset P \ innerPointFinset P := rfl

/-- The empty configuration has no boundary lattice points. -/
@[simp, grind =]
lemma boundaryPointFinset_empty : boundaryPointFinset ∅ = ∅ := by
  simp [boundaryPointFinset_def]

/-- Membership characterization for `boundaryPointFinset`. -/
@[simp, grind =]
lemma mem_boundaryPointFinset {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    z ∈ boundaryPointFinset P ↔ z ∈ polyominoVertexFinset P ∧ z ∉ innerPointFinset P :=
  Finset.mem_sdiff

end LatticeParameters

section PlanarGeometry

/-- The closed unit square $[c_1, c_1 + 1] \times [c_2, c_2 + 1] \subseteq \mathbb{R}^2$
associated to a lattice cell $c \in \mathbb{Z} \times \mathbb{Z}$. -/
def unitCellSquare (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Set.Icc (c.2 : ℝ) (c.2 + 1)

/-- Definitional unfolding of `unitCellSquare`. -/
lemma unitCellSquare_def (c : ℤ × ℤ) :
    unitCellSquare c = Set.Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Set.Icc (c.2 : ℝ) (c.2 + 1) := rfl

/-- Membership characterization for `unitCellSquare`. -/
@[simp, grind =]
lemma mem_unitCellSquare {c : ℤ × ℤ} {x : ℝ × ℝ} :
    x ∈ unitCellSquare c ↔
      ((c.1 : ℝ) ≤ x.1 ∧ x.1 ≤ (c.1 : ℝ) + 1) ∧ ((c.2 : ℝ) ≤ x.2 ∧ x.2 ≤ (c.2 : ℝ) + 1) :=
  Iff.rfl

/-- Every `unitCellSquare c` is compact in $\mathbb{R}^2$. -/
lemma isCompact_unitCellSquare (c : ℤ × ℤ) : IsCompact (unitCellSquare c) :=
  isCompact_Icc.prod isCompact_Icc

/-- Every `unitCellSquare c` is closed in $\mathbb{R}^2$. -/
lemma isClosed_unitCellSquare (c : ℤ × ℤ) : IsClosed (unitCellSquare c) :=
  isClosed_Icc.prod isClosed_Icc

/-- Every `unitCellSquare c` is Borel measurable in $\mathbb{R}^2$. -/
lemma measurableSet_unitCellSquare (c : ℤ × ℤ) : MeasurableSet (unitCellSquare c) :=
  measurableSet_Icc.prod measurableSet_Icc

private def openUnitCellSquare (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Ioo (c.1 : ℝ) (c.1 + 1) ×ˢ Set.Ioo (c.2 : ℝ) (c.2 + 1)

private lemma openUnitCellSquare_ae_eq (c : ℤ × ℤ) :
    openUnitCellSquare c =ᵐ[MeasureTheory.volume] unitCellSquare c := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.Measure.set_prod_ae_eq MeasureTheory.Ioo_ae_eq_Icc
    MeasureTheory.Ioo_ae_eq_Icc

private lemma volume_real_unitCellSquare (c : ℤ × ℤ) :
    MeasureTheory.volume.real (unitCellSquare c) = 1 := by
  rw [MeasureTheory.measureReal_def, unitCellSquare_def, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num

private lemma aeDisjoint_unitCellSquare {c₁ c₂ : ℤ × ℤ} (hne : c₁ ≠ c₂) :
    MeasureTheory.AEDisjoint MeasureTheory.volume (unitCellSquare c₁) (unitCellSquare c₂) := by
  have hdisj : Disjoint (openUnitCellSquare c₁) (openUnitCellSquare c₂) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨hx1a, hx1b⟩, ⟨hy1a, hy1b⟩⟩ ⟨⟨hx2a, hx2b⟩, ⟨hy2a, hy2b⟩⟩
    have hlt1 : c₁.1 < c₂.1 + 1 := by exact_mod_cast hx1a.trans hx2b
    have hlt2 : c₂.1 < c₁.1 + 1 := by exact_mod_cast hx2a.trans hx1b
    have hlt3 : c₁.2 < c₂.2 + 1 := by exact_mod_cast hy1a.trans hy2b
    have hlt4 : c₂.2 < c₁.2 + 1 := by exact_mod_cast hy2a.trans hy1b
    exact hne (Prod.ext (by omega) (by omega))
  exact hdisj.aedisjoint.congr (openUnitCellSquare_ae_eq c₁).symm (openUnitCellSquare_ae_eq c₂).symm

/-- The closed Euclidean planar region $\bigcup_{c \in P} [c_1, c_1 + 1] \times [c_2, c_2 + 1]
\subseteq \mathbb{R}^2$ associated to a finite lattice configuration $P$. -/
def polyominoRegion (P : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  ⋃ c ∈ P, unitCellSquare c

/-- Definitional unfolding of `polyominoRegion`. -/
lemma polyominoRegion_def (P : Finset (ℤ × ℤ)) :
    polyominoRegion P = ⋃ c ∈ P, unitCellSquare c := rfl

/-- The Euclidean region of the empty configuration is empty. -/
@[simp, grind =]
lemma polyominoRegion_empty : polyominoRegion ∅ = ∅ := by
  simp [polyominoRegion_def]

/-- Membership characterization for `polyominoRegion`. -/
@[simp, grind =]
lemma mem_polyominoRegion {P : Finset (ℤ × ℤ)} {x : ℝ × ℝ} :
    x ∈ polyominoRegion P ↔ ∃ c ∈ P, x ∈ unitCellSquare c := by
  simp only [polyominoRegion_def, Set.mem_iUnion, exists_prop]

/-- The Euclidean planar region `polyominoRegion P` is compact. -/
theorem isCompact_polyominoRegion (P : Finset (ℤ × ℤ)) : IsCompact (polyominoRegion P) :=
  P.isCompact_biUnion fun c _ ↦ isCompact_unitCellSquare c

/-- The Euclidean planar region `polyominoRegion P` is closed. -/
theorem isClosed_polyominoRegion (P : Finset (ℤ × ℤ)) : IsClosed (polyominoRegion P) :=
  (isCompact_polyominoRegion P).isClosed

/-- The two-dimensional Lebesgue measure of `polyominoRegion P` equals `polyominoArea P`. -/
theorem volume_real_polyominoRegion (P : Finset (ℤ × ℤ)) :
    MeasureTheory.volume.real (polyominoRegion P) = (polyominoArea P : ℝ) := by
  have hfin : ∀ c ∈ P, MeasureTheory.volume (unitCellSquare c) ≠ ⊤ := fun c _ ↦ by
    rw [unitCellSquare_def, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  rw [polyominoRegion_def, MeasureTheory.measureReal_biUnion_finset₀
    (fun _ _ _ _ hne ↦ aeDisjoint_unitCellSquare hne)
    (fun c _ ↦ (measurableSet_unitCellSquare c).nullMeasurableSet) hfin]
  simp [volume_real_unitCellSquare, polyominoArea_def]

private lemma mem_unitCellSquare_intCast_iff {c z : ℤ × ℤ} :
    ((z.1 : ℝ), (z.2 : ℝ)) ∈ unitCellSquare c ↔ c ∈ surroundingCells z := by
  simp only [mem_unitCellSquare, mem_surroundingCells]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hx1' : c.1 ≤ z.1 := by exact_mod_cast hx1
    have hx2' : z.1 ≤ c.1 + 1 := by exact_mod_cast hx2
    have hy1' : c.2 ≤ z.2 := by exact_mod_cast hy1
    have hy2' : z.2 ≤ c.2 + 1 := by exact_mod_cast hy2
    rcases (by omega : c.1 = z.1 - 1 ∨ c.1 = z.1) with h1 | h1 <;>
      rcases (by omega : c.2 = z.2 - 1 ∨ c.2 = z.2) with h2 | h2
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

/-- A lattice point $z \in \mathbb{Z}^2$ lies in `polyominoRegion P` if and only if
$z \in \mathrm{polyominoVertexFinset}(P)$. -/
theorem intCast_mem_polyominoRegion_iff {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    ((z.1 : ℝ), (z.2 : ℝ)) ∈ polyominoRegion P ↔ z ∈ polyominoVertexFinset P := by
  simp only [mem_polyominoRegion, mem_unitCellSquare_intCast_iff, mem_polyominoVertexFinset,
    Finset.Nonempty, Finset.mem_inter]
  exact ⟨fun ⟨c, hcP, hcz⟩ ↦ ⟨c, hcz, hcP⟩, fun ⟨c, hcz, hcP⟩ ↦ ⟨c, hcP, hcz⟩⟩

private lemma openCross_subset_surroundingCells (z : ℤ × ℤ) :
    Set.Ioo (z.1 - 1 : ℝ) (z.1 + 1) ×ˢ Set.Ioo (z.2 - 1 : ℝ) (z.2 + 1) ⊆
      ⋃ c ∈ surroundingCells z, unitCellSquare c := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  simp only [Set.mem_iUnion, mem_surroundingCells, exists_prop, mem_unitCellSquare]
  by_cases hx : x ≤ (z.1 : ℝ) <;> by_cases hy : y ≤ (z.2 : ℝ)
  · refine ⟨(z.1 - 1, z.2 - 1), Or.inl rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith
  · refine ⟨(z.1 - 1, z.2), Or.inr (Or.inr (Or.inl rfl)), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      push_cast <;> linarith
  · refine ⟨(z.1, z.2 - 1), Or.inr (Or.inl rfl), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith
  · refine ⟨(z.1, z.2), Or.inr (Or.inr (Or.inr rfl)), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith

private lemma eq_of_mem_unitCellSquare_open {z c : ℤ × ℤ} {x y : ℝ}
    (h1 : (z.1 : ℝ) - 1 < x) (h2 : x < (z.1 : ℝ) + 1)
    (h3 : (z.2 : ℝ) - 1 < y) (h4 : y < (z.2 : ℝ) + 1)
    (hc : (x, y) ∈ unitCellSquare c) : c ∈ surroundingCells z := by
  rw [mem_unitCellSquare] at hc
  rcases hc with ⟨⟨hc1a, hc1b⟩, ⟨hc2a, hc2b⟩⟩
  have hlt1 : c.1 < z.1 + 1 := by exact_mod_cast hc1a.trans_lt h2
  have hlt2 : z.1 - 1 < c.1 + 1 := by exact_mod_cast h1.trans_le hc1b
  have hlt3 : c.2 < z.2 + 1 := by exact_mod_cast hc2a.trans_lt h4
  have hlt4 : z.2 - 1 < c.2 + 1 := by exact_mod_cast h3.trans_le hc2b
  rw [mem_surroundingCells]
  rcases (by omega : c.1 = z.1 - 1 ∨ c.1 = z.1) with h1eq | h1eq <;>
    rcases (by omega : c.2 = z.2 - 1 ∨ c.2 = z.2) with h2eq | h2eq
  · exact Or.inl (Prod.ext h1eq h2eq)
  · exact Or.inr (Or.inr (Or.inl (Prod.ext h1eq h2eq)))
  · exact Or.inr (Or.inl (Prod.ext h1eq h2eq))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext h1eq h2eq)))

private lemma intCast_mem_of_corner_probe {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ}
    {ε δ : ℝ} (hδpos : 0 < δ) (hδlt1 : δ < 1) (hδltε : δ < ε)
    (hball : Metric.ball ((z.1 : ℝ), (z.2 : ℝ)) ε ⊆ polyominoRegion P)
    (sx sy : ℤ) (hsx : sx = -1 ∨ sx = 1) (hsy : sy = -1 ∨ sy = 1) :
    (z.1 + if sx = -1 then -1 else 0, z.2 + if sy = -1 then -1 else 0) ∈ P := by
  set px : ℝ := (z.1 : ℝ) + (sx : ℝ) * δ
  set py : ℝ := (z.2 : ℝ) + (sy : ℝ) * δ
  have hsx_abs : |(sx : ℝ)| = 1 := by rcases hsx with rfl | rfl <;> norm_num
  have hsy_abs : |(sy : ℝ)| = 1 := by rcases hsy with rfl | rfl <;> norm_num
  have hp_ball : (px, py) ∈ Metric.ball ((z.1 : ℝ), (z.2 : ℝ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hx : |px - (z.1 : ℝ)| = δ := by
      simp [px, abs_mul, hsx_abs, abs_of_pos hδpos]
    have hy : |py - (z.2 : ℝ)| = δ := by
      simp [py, abs_mul, hsy_abs, abs_of_pos hδpos]
    rw [hx, hy, max_self]
    exact hδltε
  obtain ⟨d, hdP, hpd⟩ := mem_polyominoRegion.mp (hball hp_ball)
  have hdz : d ∈ surroundingCells z := by
    refine eq_of_mem_unitCellSquare_open ?_ ?_ ?_ ?_ hpd
    · rcases hsx with rfl | rfl <;> simp [px] <;> linarith
    · rcases hsx with rfl | rfl <;> simp [px] <;> linarith
    · rcases hsy with rfl | rfl <;> simp [py] <;> linarith
    · rcases hsy with rfl | rfl <;> simp [py] <;> linarith
  have hp_sq : ((d.1 : ℝ) ≤ px ∧ px ≤ (d.1 : ℝ) + 1) ∧
      ((d.2 : ℝ) ≤ py ∧ py ≤ (d.2 : ℝ) + 1) := mem_unitCellSquare.mp hpd
  have hd1 : d.1 = z.1 + if sx = -1 then -1 else 0 := by
    rcases hsx with rfl | rfl
    · have ha : (d.1 : ℝ) ≤ (z.1 : ℝ) - δ := by
        have := hp_sq.1.1; simp only [px, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          ← sub_eq_add_neg] at this; exact this
      have hb : (z.1 : ℝ) - δ ≤ (d.1 : ℝ) + 1 := by
        have := hp_sq.1.2; simp only [px, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          ← sub_eq_add_neg] at this; exact this
      rcases mem_surroundingCells.mp hdz with rfl | rfl | rfl | rfl <;> simp at ha hb ⊢ <;>
        linarith
    · have ha : (d.1 : ℝ) ≤ (z.1 : ℝ) + δ := by
        have := hp_sq.1.1; simp only [px, Int.cast_one, one_mul] at this; exact this
      have hb : (z.1 : ℝ) + δ ≤ (d.1 : ℝ) + 1 := by
        have := hp_sq.1.2; simp only [px, Int.cast_one, one_mul] at this; exact this
      rcases mem_surroundingCells.mp hdz with rfl | rfl | rfl | rfl <;>
        simp at ha hb ⊢ <;> linarith
  have hd2 : d.2 = z.2 + if sy = -1 then -1 else 0 := by
    rcases hsy with rfl | rfl
    · have ha : (d.2 : ℝ) ≤ (z.2 : ℝ) - δ := by
        have := hp_sq.2.1; simp only [py, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          ← sub_eq_add_neg] at this; exact this
      have hb : (z.2 : ℝ) - δ ≤ (d.2 : ℝ) + 1 := by
        have := hp_sq.2.2; simp only [py, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          ← sub_eq_add_neg] at this; exact this
      rcases mem_surroundingCells.mp hdz with rfl | rfl | rfl | rfl <;> simp at ha hb ⊢ <;>
        linarith
    · have ha : (d.2 : ℝ) ≤ (z.2 : ℝ) + δ := by
        have := hp_sq.2.1; simp only [py, Int.cast_one, one_mul] at this; exact this
      have hb : (z.2 : ℝ) + δ ≤ (d.2 : ℝ) + 1 := by
        have := hp_sq.2.2; simp only [py, Int.cast_one, one_mul] at this; exact this
      rcases mem_surroundingCells.mp hdz with rfl | rfl | rfl | rfl <;>
        simp at ha hb ⊢ <;> linarith
  have hdeq : (z.1 + if sx = -1 then -1 else 0, z.2 + if sy = -1 then -1 else 0) = d :=
    Prod.ext hd1.symm hd2.symm
  rwa [hdeq]

/-- A lattice point $z \in \mathbb{Z}^2$ lies in the topological interior of `polyominoRegion P` if
and only if $z \in \mathrm{innerPointFinset}(P)$. -/
theorem intCast_mem_interior_polyominoRegion_iff {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    ((z.1 : ℝ), (z.2 : ℝ)) ∈ interior (polyominoRegion P) ↔ z ∈ innerPointFinset P := by
  rw [mem_innerPointFinset]
  constructor
  · intro hz c hcz
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨ε, hεpos, hball⟩ := hz
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (half_pos hεpos) (by norm_num)
    have hδlt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδltε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hεpos)
    rcases mem_surroundingCells.mp hcz with rfl | rfl | rfl | rfl
    · simpa [sub_eq_add_neg] using intCast_mem_of_corner_probe hδpos hδlt1 hδltε hball (-1) (-1)
        (Or.inl rfl) (Or.inl rfl)
    · simpa [sub_eq_add_neg] using intCast_mem_of_corner_probe hδpos hδlt1 hδltε hball 1 (-1)
        (Or.inr rfl) (Or.inl rfl)
    · simpa [sub_eq_add_neg] using intCast_mem_of_corner_probe hδpos hδlt1 hδltε hball (-1) 1
        (Or.inl rfl) (Or.inr rfl)
    · simpa using intCast_mem_of_corner_probe hδpos hδlt1 hδltε hball 1 1
        (Or.inr rfl) (Or.inr rfl)
  · intro hsub
    rw [mem_interior]
    refine ⟨Set.Ioo (z.1 - 1 : ℝ) (z.1 + 1) ×ˢ Set.Ioo (z.2 - 1 : ℝ) (z.2 + 1), ?_,
      isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    refine (openCross_subset_surroundingCells z).trans ?_
    exact Set.iUnion₂_subset fun c hc ↦ Set.subset_biUnion_of_mem (hsub hc)

/-- A lattice point $z \in \mathbb{Z}^2$ lies in the topological frontier of `polyominoRegion P` if
and only if $z \in \mathrm{boundaryPointFinset}(P)$. -/
theorem intCast_mem_frontier_polyominoRegion_iff {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    ((z.1 : ℝ), (z.2 : ℝ)) ∈ frontier (polyominoRegion P) ↔ z ∈ boundaryPointFinset P := by
  rw [(isClosed_polyominoRegion P).frontier_eq, Set.mem_sdiff,
    intCast_mem_polyominoRegion_iff, intCast_mem_interior_polyominoRegion_iff,
    mem_boundaryPointFinset]

end PlanarGeometry

section BargraphCells

/-- The finite set of lattice cells of the bargraph polyomino associated to a list `u : List ℕ`
of column heights: for $0 \le k < |u|$ and $0 \le y < u_k$, it contains the cell $(k, y)$. -/
def bargraphCells (u : List ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range u.length).attach.biUnion fun ⟨k, hk⟩ ↦
    (Finset.range (u[k]'(Finset.mem_range.mp hk))).image fun y : ℕ ↦ ((k : ℤ), (y : ℤ))

/-- Definitional unfolding of `bargraphCells`. -/
lemma bargraphCells_def (u : List ℕ) :
    bargraphCells u =
      (Finset.range u.length).attach.biUnion fun ⟨k, hk⟩ ↦
        (Finset.range (u[k]'(Finset.mem_range.mp hk))).image fun y : ℕ ↦ ((k : ℤ), (y : ℤ)) := rfl

/-- The empty list induces the empty lattice cell configuration. -/
@[simp, grind =]
lemma bargraphCells_nil : bargraphCells [] = ∅ := by
  simp [bargraphCells_def]

/-- Membership characterization for `bargraphCells`: a lattice cell $p$ belongs to
`bargraphCells u` if and only if $p = (k, y)$ for some $0 \le k < |u|$ and $0 \le y < u_k$. -/
@[simp, grind =]
lemma mem_bargraphCells {u : List ℕ} {p : ℤ × ℤ} :
    p ∈ bargraphCells u ↔
      ∃ (k : ℕ) (hk : k < u.length), p.1 = (k : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (u[k] : ℤ) := by
  simp only [bargraphCells_def, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Finset.mem_image, Finset.mem_range, Subtype.exists]
  constructor
  · rintro ⟨k, hk, y, hy, hpy⟩
    have h1 : p.1 = (k : ℤ) := congrArg Prod.fst hpy.symm
    have h2 : p.2 = (y : ℤ) := congrArg Prod.snd hpy.symm
    refine ⟨k, hk, h1, ?_, ?_⟩ <;> omega
  · rintro ⟨k, hk, hk1, hy0, hyk⟩
    refine ⟨k, hk, p.2.toNat, ?_, Prod.ext ?_ ?_⟩
    · exact_mod_cast (by omega : (p.2.toNat : ℤ) < (u[k] : ℤ))
    · exact hk1.symm
    · exact Int.toNat_of_nonneg hy0

private lemma mem_bargraphCells_append_singleton {u : List ℕ} {a : ℕ} {p : ℤ × ℤ} :
    p ∈ bargraphCells (u ++ [a]) ↔
      p ∈ bargraphCells u ∨
        (p.1 = (u.length : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (a : ℤ)) := by
  simp only [mem_bargraphCells, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨k, hk, hp1, hy0, hyk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · left
      rw [List.getElem_append_left hlt] at hyk
      exact ⟨k, hlt, hp1, hy0, hyk⟩
    · right
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hyk
      exact ⟨hp1, hy0, hyk⟩
  · rintro (⟨k, hk, hp1, hy0, hyk⟩ | ⟨hp1, hy0, hya⟩)
    · refine ⟨k, Nat.lt_succ_of_lt hk, hp1, hy0, ?_⟩
      rwa [List.getElem_append_left hk]
    · refine ⟨u.length, Nat.lt_succ_self _, hp1, hy0, ?_⟩
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      exact hya

private lemma bargraphCells_append_singleton_eq (u : List ℕ) (a : ℕ) :
    bargraphCells (u ++ [a]) =
      bargraphCells u ∪ (Finset.range a).image fun y : ℕ ↦ ((u.length : ℤ), (y : ℤ)) := by
  ext p
  rw [Finset.mem_union, Finset.mem_image, mem_bargraphCells_append_singleton]
  simp only [Finset.mem_range]
  constructor
  · rintro (hp | ⟨hp1, hy0, hya⟩)
    · exact Or.inl hp
    · refine Or.inr ⟨p.2.toNat, ?_, Prod.ext ?_ ?_⟩
      · exact_mod_cast (by omega : (p.2.toNat : ℤ) < (a : ℤ))
      · exact hp1.symm
      · exact Int.toNat_of_nonneg hy0
  · rintro (hp | ⟨y, hy, rfl⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨rfl, by omega, by omega⟩

private lemma disjoint_bargraphCells_append_col (u : List ℕ) (a : ℕ) :
    Disjoint (bargraphCells u)
      ((Finset.range a).image fun y : ℕ ↦ ((u.length : ℤ), (y : ℤ))) := by
  rw [Finset.disjoint_left]
  intro p hp hcol
  obtain ⟨k, hk, hp1, _, _⟩ := mem_bargraphCells.mp hp
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hcol
  simp only at hp1
  omega

private lemma isPolyomino_col_aux (x : ℤ) :
    ∀ h : ℕ, 1 ≤ h →
      Combinatorics.Grid.IsPolyomino ((Finset.range h).image fun y : ℕ ↦ (x, (y : ℤ)))
  | 0, hh => by omega
  | 1, _ => by
    have heq : (Finset.range 1).image (fun y : ℕ ↦ (x, (y : ℤ))) = {(x, (0 : ℤ))} := by
      ext p; simp
    rw [heq]
    exact Combinatorics.Grid.isPolyomino_singleton (x, 0)
  | h + 2, _ => by
    have ih := isPolyomino_col_aux x (h + 1) (by omega)
    have hsplit : (Finset.range (h + 2)).image (fun y : ℕ ↦ (x, (y : ℤ))) =
        insert (x, ((h + 1 : ℕ) : ℤ))
          ((Finset.range (h + 1)).image fun y : ℕ ↦ (x, (y : ℤ))) := by
      rw [Finset.range_add_one, Finset.image_insert]
    rw [hsplit]
    refine ih.insert_of_adj (Finset.mem_image.mpr ⟨h, Finset.mem_range.mpr (by omega), rfl⟩) ?_
    rw [Combinatorics.Grid.gridGraphZ2_adj]
    omega

private lemma isPolyomino_bargraph_step {P : Finset (ℤ × ℤ)} (hP : Combinatorics.Grid.IsPolyomino P)
    (x : ℤ) (hzero : (x, (0 : ℤ)) ∈ P) :
    ∀ k : ℕ,
      Combinatorics.Grid.IsPolyomino (P ∪ (Finset.range k).image fun y : ℕ ↦ (x + 1, (y : ℤ)))
  | 0 => by simpa using hP
  | 1 => by
    have heq : P ∪ (Finset.range 1).image (fun y : ℕ ↦ (x + 1, (y : ℤ))) =
        insert (x + 1, (0 : ℤ)) P := by
      ext p; simp [or_comm]
    rw [heq]
    refine hP.insert_of_adj hzero ?_
    rw [Combinatorics.Grid.gridGraphZ2_adj]
    omega
  | k + 2 => by
    have ih := isPolyomino_bargraph_step hP x hzero (k + 1)
    have heq : P ∪ (Finset.range (k + 2)).image (fun y : ℕ ↦ (x + 1, (y : ℤ))) =
        insert (x + 1, ((k + 1 : ℕ) : ℤ))
          (P ∪ (Finset.range (k + 1)).image fun y : ℕ ↦ (x + 1, (y : ℤ))) := by
      rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    rw [heq]
    refine ih.insert_of_adj
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)) ?_
    rw [Combinatorics.Grid.gridGraphZ2_adj]
    omega

/-- Every nonempty list `u : List ℕ` of positive column heights induces a connected polyomino
`bargraphCells u`. -/
theorem isPolyomino_bargraphCells {u : List ℕ} (hne : u ≠ []) (hpos : ∀ c ∈ u, 1 ≤ c) :
    Combinatorics.Grid.IsPolyomino (bargraphCells u) := by
  induction u using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton u a ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    rw [bargraphCells_append_singleton_eq]
    by_cases hu : u = []
    · subst hu
      simp only [bargraphCells_nil, Finset.empty_union, List.length_nil, Nat.cast_zero]
      exact isPolyomino_col_aux 0 a ha
    · have ihu := ih hu fun c hc ↦ hpos c (by simp [hc])
      have hulen : 1 ≤ u.length := List.length_pos_of_ne_nil hu
      have hmem : (((u.length - 1 : ℕ) : ℤ), (0 : ℤ)) ∈ bargraphCells u := by
        rw [mem_bargraphCells]
        refine ⟨u.length - 1, by omega, rfl, le_rfl, ?_⟩
        have hpos_last : 1 ≤ u[u.length - 1]'(by omega) := hpos _ (by
          exact List.mem_append_left [a] (List.getElem_mem _))
        exact Nat.cast_pos.mpr hpos_last
      have hstep := isPolyomino_bargraph_step ihu ((u.length - 1 : ℕ) : ℤ) hmem a
      have hx : (((u.length - 1 : ℕ) : ℤ) + 1) = (u.length : ℤ) := by omega
      simpa [hx] using hstep

private lemma filter_fst_bargraphCells {u : List ℕ} {k : ℕ} (hk : k < u.length) :
    ((bargraphCells u).filter fun p ↦ p.1 = (k : ℤ)).card = u[k] := by
  have heq : (bargraphCells u).filter (fun p ↦ p.1 = (k : ℤ)) =
      (Finset.range u[k]).image fun y : ℕ ↦ ((k : ℤ), (y : ℤ)) := by
    ext p
    simp only [Finset.mem_filter, mem_bargraphCells, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨k', hk', hp1, hy0, hyk⟩, hpk⟩
      have hkk' : k' = k := by omega
      subst hkk'
      refine ⟨p.2.toNat, ?_, Prod.ext ?_ ?_⟩
      · exact_mod_cast (by omega : (p.2.toNat : ℤ) < (u[k'] : ℤ))
      · exact hpk.symm
      · exact Int.toNat_of_nonneg hy0
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨k, hk, rfl, by omega, by omega⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ by
    have h2 := congrArg Prod.snd h
    omega, Finset.card_range]

private lemma filter_fst_bargraphCells_eq_empty {u : List ℕ} {k : ℕ} (hk : u.length ≤ k) :
    (bargraphCells u).filter (fun p ↦ p.1 = (k : ℤ)) = ∅ := by
  ext p
  simp only [Finset.mem_filter, mem_bargraphCells, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨k', hk', hp1, _, _⟩
  omega

/-- The map `u ↦ bargraphCells u` is injective on lists of positive column heights. -/
theorem bargraphCells_eq_iff {u v : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) (hv : ∀ c ∈ v, 1 ≤ c) :
    bargraphCells u = bargraphCells v ↔ u = v := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hlen : u.length = v.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := filter_fst_bargraphCells (u := v) hlt
      rw [← heq, filter_fst_bargraphCells_eq_empty (by omega), Finset.card_empty] at h1
      have hpos : 1 ≤ v[u.length] := hv _ (List.getElem_mem _)
      omega
    · have h1 := filter_fst_bargraphCells (u := u) hlt
      rw [heq, filter_fst_bargraphCells_eq_empty (by omega), Finset.card_empty] at h1
      have hpos : 1 ≤ u[v.length] := hu _ (List.getElem_mem _)
      omega
  refine List.ext_getElem hlen fun k hk1 hk2 ↦ ?_
  have h1 := filter_fst_bargraphCells hk1
  have h2 := filter_fst_bargraphCells hk2
  rw [← heq] at h2
  exact h1.symm.trans h2

end BargraphCells

section BargraphParameters

/-- The area of `bargraphCells u` equals `u.sum`. -/
@[simp, grind =]
theorem polyominoArea_bargraphCells (u : List ℕ) : polyominoArea (bargraphCells u) = u.sum := by
  rw [polyominoArea_def]
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [bargraphCells_append_singleton_eq, Finset.card_union_of_disjoint
      (disjoint_bargraphCells_append_col u a), ih, Finset.card_image_of_injective _
      (fun _ _ h ↦ by have h2 := congrArg Prod.snd h; omega), Finset.card_range,
      List.sum_append, List.sum_singleton]

/-- A single column of height `c` has area `c`. -/
lemma polyominoArea_bargraphCells_singleton (c : ℕ) :
    polyominoArea (bargraphCells [c]) = c := by
  simp

/-- Appending a column of height `a` adds `a` to the bargraph area. -/
lemma polyominoArea_bargraphCells_append_singleton (u : List ℕ) (a : ℕ) :
    polyominoArea (bargraphCells (u ++ [a])) = polyominoArea (bargraphCells u) + a := by
  simp

private lemma internalEdges_col_aux (x : ℤ) :
    ∀ h : ℕ, 1 ≤ h →
      Combinatorics.Grid.internalEdges ((Finset.range h).image fun y : ℕ ↦ (x, (y : ℤ))) = h - 1
  | 0, hh => by omega
  | 1, _ => by
    have heq : (Finset.range 1).image (fun y : ℕ ↦ (x, (y : ℤ))) = {(x, (0 : ℤ))} := by
      ext p; simp
    rw [heq]
    have h1 := Combinatorics.Grid.two_mul_internalEdges_add_polyominoPerimeter {(x, (0 : ℤ))}
    have h2 : Combinatorics.Grid.polyominoPerimeter {(x, (0 : ℤ))} = 4 := by
      rw [Combinatorics.Grid.polyominoPerimeter_eq_sum, Finset.sum_singleton]
      have hsub : (Combinatorics.Grid.gridNeighbors (x, (0 : ℤ))).filter
          (· ∉ ({(x, (0 : ℤ))} : Finset (ℤ × ℤ))) =
          Combinatorics.Grid.gridNeighbors (x, (0 : ℤ)) := by
        refine Finset.filter_true_of_mem fun w hw ↦ ?_
        rw [Combinatorics.Grid.mem_gridNeighbors, Combinatorics.Grid.gridGraphZ2_adj] at hw
        simp only [Finset.mem_singleton, Prod.ext_iff]
        omega
      rw [hsub, Combinatorics.Grid.card_gridNeighbors]
    rw [Finset.card_singleton, h2] at h1
    omega
  | h + 2, _ => by
    have ih := internalEdges_col_aux x (h + 1) (by omega)
    have hsplit : (Finset.range (h + 2)).image (fun y : ℕ ↦ (x, (y : ℤ))) =
        insert (x, ((h + 1 : ℕ) : ℤ))
          ((Finset.range (h + 1)).image fun y : ℕ ↦ (x, (y : ℤ))) := by
      rw [Finset.range_add_one, Finset.image_insert]
    have hnot : (x, ((h + 1 : ℕ) : ℤ)) ∉
        (Finset.range (h + 1)).image (fun y : ℕ ↦ (x, (y : ℤ))) := by
      simp only [Finset.mem_image, Finset.mem_range, Prod.ext_iff, not_exists, not_and]
      intro y hy _ h2; omega
    have hfilt : (Combinatorics.Grid.gridNeighbors (x, ((h + 1 : ℕ) : ℤ))).filter
        (· ∈ (Finset.range (h + 1)).image (fun y : ℕ ↦ (x, (y : ℤ)))) =
        {(x, (h : ℤ))} := by
      ext w
      simp only [Finset.mem_filter, Combinatorics.Grid.mem_gridNeighbors_iff, Finset.mem_image,
        Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, y, hy, hwy⟩
        rcases hw with rfl | rfl | rfl | rfl <;> have h1 := congrArg Prod.fst hwy <;>
          have h2 := congrArg Prod.snd hwy <;> simp at h1 h2 <;> try omega
        exact Prod.ext rfl (by omega)
      · rintro rfl
        refine ⟨Or.inr (Or.inr (Or.inr (Prod.ext rfl (by omega)))), h, by omega, rfl⟩
    rw [hsplit, Combinatorics.Grid.internalEdges_insert hnot, ih, hfilt, Finset.card_singleton]
    omega

private lemma internalEdges_bargraph_step {u : List ℕ} (hne : u ≠ [])
    (hu : ∀ c ∈ u, 1 ≤ c) (a : ℕ) :
    ∀ k : ℕ, k ≤ a →
      Combinatorics.Grid.internalEdges
        (bargraphCells u ∪ (Finset.range k).image fun y : ℕ ↦ ((u.length : ℤ), (y : ℤ))) =
      Combinatorics.Grid.internalEdges (bargraphCells u) + (k - 1) + min (u.getLast hne) k
  | 0, _ => by simp
  | 1, _ => by
    have heq :
        bargraphCells u ∪ (Finset.range 1).image (fun y : ℕ ↦ ((u.length : ℤ), (y : ℤ))) =
          insert ((u.length : ℤ), (0 : ℤ)) (bargraphCells u) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro (hp | ⟨y, hy, rfl⟩)
        · exact Or.inr hp
        · have : y = 0 := by omega
          subst this; exact Or.inl rfl
      · rintro (rfl | hp)
        · exact Or.inr ⟨0, by omega, rfl⟩
        · exact Or.inl hp
    have hnot : ((u.length : ℤ), (0 : ℤ)) ∉ bargraphCells u := by
      rw [mem_bargraphCells]
      rintro ⟨k, hk, h1, _, _⟩
      omega
    have hfilt : (Combinatorics.Grid.gridNeighbors ((u.length : ℤ), (0 : ℤ))).filter
        (· ∈ bargraphCells u) = {(((u.length - 1 : ℕ) : ℤ), (0 : ℤ))} := by
      have hulen : 1 ≤ u.length := List.length_pos_of_ne_nil hne
      have hlast : 1 ≤ u.getLast hne := hu _ (List.getLast_mem hne)
      ext w
      simp only [Finset.mem_filter, Combinatorics.Grid.mem_gridNeighbors_iff, mem_bargraphCells,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hw, k, hk, hw1, hw2, hwk⟩
        rcases hw with rfl | rfl | rfl | rfl <;> simp only at hw1 hw2 hwk <;> try omega
        exact Prod.ext (by omega) rfl
      · rintro rfl
        refine ⟨Or.inr (Or.inl (Prod.ext (by omega) rfl)), u.length - 1, by omega, rfl, le_rfl, ?_⟩
        rw [← List.getLast_eq_getElem hne]
        exact Nat.cast_pos.mpr hlast
    rw [heq, Combinatorics.Grid.internalEdges_insert hnot, hfilt, Finset.card_singleton]
    have hlast : 1 ≤ u.getLast hne := hu _ (List.getLast_mem hne)
    omega
  | k + 2, hk => by
    have ih := internalEdges_bargraph_step hne hu a (k + 1) (by omega)
    have hsplit : bargraphCells u ∪
        (Finset.range (k + 2)).image (fun y : ℕ ↦ ((u.length : ℤ), (y : ℤ))) =
        insert ((u.length : ℤ), ((k + 1 : ℕ) : ℤ))
          (bargraphCells u ∪
            (Finset.range (k + 1)).image fun y : ℕ ↦ ((u.length : ℤ), (y : ℤ))) := by
      rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    have hnot : ((u.length : ℤ), ((k + 1 : ℕ) : ℤ)) ∉
        bargraphCells u ∪
          (Finset.range (k + 1)).image (fun y : ℕ ↦ ((u.length : ℤ), (y : ℤ))) := by
      simp only [Finset.mem_union, mem_bargraphCells, Finset.mem_image, Finset.mem_range,
        Prod.ext_iff, not_or, not_exists, not_and]
      refine ⟨fun j hj hj1 _ _ ↦ by omega, fun y hy _ h2 ↦ by omega⟩
    have hulen : 1 ≤ u.length := List.length_pos_of_ne_nil hne
    have hleft_mem : (((u.length - 1 : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ)) ∈ bargraphCells u ↔
        k + 1 < u.getLast hne := by
      rw [mem_bargraphCells]
      constructor
      · rintro ⟨j, hj, h1, _, hjk⟩
        have hj_eq : j = u.length - 1 := by omega
        subst hj_eq
        rw [← List.getLast_eq_getElem hne] at hjk
        exact Nat.cast_lt.mp hjk
      · intro hlt
        refine ⟨u.length - 1, by omega, rfl, by omega, ?_⟩
        rw [← List.getLast_eq_getElem hne]
        exact Nat.cast_lt.mpr hlt
    have hfilt_card :
        ((Combinatorics.Grid.gridNeighbors ((u.length : ℤ), ((k + 1 : ℕ) : ℤ))).filter
          (· ∈ bargraphCells u ∪
            (Finset.range (k + 1)).image fun y : ℕ ↦ ((u.length : ℤ), (y : ℤ)))).card =
          1 + if k + 1 < u.getLast hne then 1 else 0 := by
      set S := bargraphCells u ∪
        (Finset.range (k + 1)).image fun y : ℕ ↦ ((u.length : ℤ), (y : ℤ))
      have hdown : ((u.length : ℤ), (k : ℤ)) ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
      have hright_not : ((u.length : ℤ) + 1, ((k + 1 : ℕ) : ℤ)) ∉ S := by
        simp only [S, Finset.mem_union, mem_bargraphCells, Finset.mem_image, Finset.mem_range,
          Prod.ext_iff, not_or, not_exists, not_and]
        refine ⟨fun j hj h1 _ _ ↦ by omega, fun y _ h1 _ ↦ by omega⟩
      have hup_not : ((u.length : ℤ), ((k + 1 : ℕ) : ℤ) + 1) ∉ S := by
        simp only [S, Finset.mem_union, mem_bargraphCells, Finset.mem_image, Finset.mem_range,
          Prod.ext_iff, not_or, not_exists, not_and]
        refine ⟨fun j hj h1 _ _ ↦ by omega, fun y hy _ h2 ↦ by omega⟩
      have hleft_eq :
          (((u.length : ℤ) - 1, ((k + 1 : ℕ) : ℤ)) ∈ S) ↔ k + 1 < u.getLast hne := by
        have hlen_eq : (u.length : ℤ) - 1 = ((u.length - 1 : ℕ) : ℤ) := by omega
        rw [hlen_eq]
        dsimp only [S]
        rw [Finset.mem_union, hleft_mem]
        constructor
        · rintro (h | h)
          · exact h
          · obtain ⟨y, _, h1⟩ := Finset.mem_image.mp h
            have hfst := congrArg Prod.fst h1
            simp only at hfst
            omega
        · exact Or.inl
      by_cases hlt : k + 1 < u.getLast hne
      · have hfilt : (Combinatorics.Grid.gridNeighbors ((u.length : ℤ), ((k + 1 : ℕ) : ℤ))).filter
            (· ∈ S) = {((u.length : ℤ) - 1, ((k + 1 : ℕ) : ℤ)), ((u.length : ℤ), (k : ℤ))} := by
          ext w
          simp only [Finset.mem_filter, Combinatorics.Grid.mem_gridNeighbors_iff, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hw, hwS⟩
            rcases hw with rfl | rfl | rfl | rfl
            · exact False.elim (hright_not hwS)
            · exact Or.inl rfl
            · exact False.elim (hup_not hwS)
            · exact Or.inr (Prod.ext rfl (by omega))
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hleft_eq.mpr hlt⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Prod.ext rfl (by omega)))), hdown⟩
        have hpair : ((u.length : ℤ) - 1, ((k + 1 : ℕ) : ℤ)) ≠ ((u.length : ℤ), (k : ℤ)) :=
          fun h ↦ by have h2 := congrArg Prod.fst h; simp at h2
        rw [hfilt, Finset.card_pair hpair]
        split_ifs
        rfl
      · have hfilt : (Combinatorics.Grid.gridNeighbors ((u.length : ℤ), ((k + 1 : ℕ) : ℤ))).filter
            (· ∈ S) = {((u.length : ℤ), (k : ℤ))} := by
          ext w
          simp only [Finset.mem_filter, Combinatorics.Grid.mem_gridNeighbors_iff,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hw, hwS⟩
            rcases hw with rfl | rfl | rfl | rfl
            · exact False.elim (hright_not hwS)
            · exact False.elim (hlt (hleft_eq.mp hwS))
            · exact False.elim (hup_not hwS)
            · exact Prod.ext rfl (by omega)
          · rintro rfl
            exact ⟨Or.inr (Or.inr (Or.inr (Prod.ext rfl (by omega)))), hdown⟩
        rw [hfilt, Finset.card_singleton]
        split_ifs
        rfl
    rw [hsplit, Combinatorics.Grid.internalEdges_insert hnot, ih, hfilt_card]
    split_ifs <;> omega

/-- A single column of positive height `c` has semi-perimeter `c + 1`. -/
lemma polyominoSper_bargraphCells_singleton {c : ℕ} (hc : 1 ≤ c) :
    polyominoSper (bargraphCells [c]) = c + 1 := by
  have heq : bargraphCells [c] = (Finset.range c).image fun y : ℕ ↦ ((0 : ℤ), (y : ℤ)) := by
    ext p
    simp only [mem_bargraphCells, List.length_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, hp1, hy0, hyk⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getElem_cons_zero] at hyk
      refine ⟨p.2.toNat, ?_, Prod.ext ?_ ?_⟩
      · exact_mod_cast (by omega : (p.2.toNat : ℤ) < (c : ℤ))
      · exact hp1.symm
      · exact Int.toNat_of_nonneg hy0
    · rintro ⟨y, hy, rfl⟩
      exact ⟨0, by omega, rfl, by omega, by simpa using (by omega : (y : ℤ) < (c : ℤ))⟩
  have h1 := polyominoSper_add_internalEdges (bargraphCells [c])
  have h2 := internalEdges_col_aux 0 c hc
  rw [← heq] at h2
  rw [polyominoArea_bargraphCells_singleton, h2] at h1
  omega

/-- Appending a column of height `a ≥ 1` to a nonempty positive bargraph `u` increases the
semi-perimeter by `a + 1 - min (u.getLast hne) a`. -/
theorem polyominoSper_bargraphCells_append_singleton {u : List ℕ} (hne : u ≠ [])
    (hu : ∀ c ∈ u, 1 ≤ c) {a : ℕ} (ha : 1 ≤ a) :
    polyominoSper (bargraphCells (u ++ [a])) =
      polyominoSper (bargraphCells u) + (a + 1 - min (u.getLast hne) a) := by
  have h1 := polyominoSper_add_internalEdges (bargraphCells (u ++ [a]))
  have h2 := polyominoSper_add_internalEdges (bargraphCells u)
  have h3 := internalEdges_bargraph_step hne hu a a le_rfl
  rw [← bargraphCells_append_singleton_eq] at h3
  rw [polyominoArea_bargraphCells_append_singleton] at h1
  have hlast : 1 ≤ u.getLast hne := hu _ (List.getLast_mem hne)
  have hmin_le : min (u.getLast hne) a ≤ a := min_le_right _ _
  omega

private def adjMinSum (v : List ℕ) : ℕ :=
  (Finset.range (v.length - 1)).attach.sum fun ⟨k, hk⟩ ↦
    min (v[k]'(by have := Finset.mem_range.mp hk; omega))
        (v[k + 1]'(by have := Finset.mem_range.mp hk; omega))

private lemma adjMinSum_eq_sum (v : List ℕ) :
    adjMinSum v =
      ∑ k ∈ Finset.range (v.length - 1),
        min (v.getD k 0) (v.getD (k + 1) 0) := by
  rw [adjMinSum, ← Finset.sum_attach (Finset.range (v.length - 1))
    (fun k ↦ min (v.getD k 0) (v.getD (k + 1) 0))]
  refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
  have hk' := Finset.mem_range.mp hk
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < v.length),
    List.getElem?_eq_getElem (by omega : k + 1 < v.length)]

private lemma adjMinSum_append_singleton {u : List ℕ} (hne : u ≠ []) (a : ℕ) :
    adjMinSum (u ++ [a]) = adjMinSum u + min (u.getLast hne) a := by
  rw [adjMinSum_eq_sum, adjMinSum_eq_sum]
  have hulen : 1 ≤ u.length := List.length_pos_of_ne_nil hne
  have hsplit : (u ++ [a]).length - 1 = (u.length - 1) + 1 := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [hsplit, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < u.length - 1 := Finset.mem_range.mp hk
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : k < u.length),
      List.getElem?_append_left (by omega : k + 1 < u.length)]
  · simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : u.length - 1 < u.length),
      List.getElem?_append_right (by omega : u.length ≤ u.length - 1 + 1),
      show u.length - 1 + 1 - u.length = 0 by omega,
      List.getElem?_eq_getElem (by omega : u.length - 1 < u.length),
      List.getElem?_eq_getElem (by simp : 0 < [a].length),
      Option.getD_some, List.getElem_singleton, List.getLast_eq_getElem hne]

private lemma adjMinSum_le_sum (v : List ℕ) : adjMinSum v ≤ v.sum := by
  rw [adjMinSum_eq_sum]
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v b ihv =>
    by_cases hv : v = []
    · subst hv; simp
    · have hvlen : 1 ≤ v.length := List.length_pos_of_ne_nil hv
      have hsplit : (v ++ [b]).length - 1 = (v.length - 1) + 1 := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [hsplit, Finset.sum_range_succ, List.sum_append, List.sum_singleton]
      have hcongr :
          (∑ k ∈ Finset.range (v.length - 1),
            min ((v ++ [b]).getD k 0) ((v ++ [b]).getD (k + 1) 0)) =
          ∑ k ∈ Finset.range (v.length - 1), min (v.getD k 0) (v.getD (k + 1) 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < v.length - 1 := Finset.mem_range.mp hk
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : k < v.length),
          List.getElem?_append_left (by omega : k + 1 < v.length)]
      rw [hcongr]
      have hlastb : (v ++ [b]).getD (v.length - 1 + 1) 0 = b := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : v.length ≤ v.length - 1 + 1),
          show v.length - 1 + 1 - v.length = 0 by omega]
      rw [hlastb]
      have hminb : min ((v ++ [b]).getD (v.length - 1) 0) b ≤ b := min_le_right _ _
      omega

/-- Closed-form sum formula for the semi-perimeter of a nonempty positive bargraph:
$\mathrm{sper}(P_u) = |u| + \sum_k u_k - \sum_{k=0}^{|u|-2} \min(u_k, u_{k+1})$. -/
theorem polyominoSper_bargraphCells {u : List ℕ} (hne : u ≠ []) (hu : ∀ c ∈ u, 1 ≤ c) :
    polyominoSper (bargraphCells u) =
      u.length + u.sum -
        ∑ k ∈ Finset.range (u.length - 1), min (u.getD k 0) (u.getD (k + 1) 0) := by
  rw [← adjMinSum_eq_sum]
  induction u using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton u a ih =>
    have ha : 1 ≤ a := hu a (by simp)
    by_cases hnil : u = []
    · subst hnil
      simp only [List.nil_append, List.length_singleton, List.sum_singleton,
        polyominoSper_bargraphCells_singleton ha, adjMinSum_eq_sum, Nat.sub_self,
        Finset.range_zero, Finset.sum_empty, Nat.sub_zero]
      omega
    · have hu' : ∀ c ∈ u, 1 ≤ c := fun c hc ↦ hu c (by simp [hc])
      have ihu := ih hnil hu'
      have hs := polyominoSper_bargraphCells_append_singleton hnil hu' ha
      have hstep := adjMinSum_append_singleton hnil a
      have hle_sum := adjMinSum_le_sum u
      have hmin_le : min (u.getLast hnil) a ≤ a := min_le_right _ _
      rw [hs, ihu, hstep, List.length_append, List.length_singleton, List.sum_append,
        List.sum_singleton]
      omega

private lemma mem_innerPointFinset_bargraphCells_iff {u : List ℕ}
    {z : ℤ × ℤ} :
    z ∈ innerPointFinset (bargraphCells u) ↔
      ∃ (k : ℕ) (hk : k + 1 < u.length),
        z.1 = ((k + 1 : ℕ) : ℤ) ∧ 1 ≤ z.2 ∧ z.2 < (min u[k] u[k + 1] : ℤ) := by
  rw [mem_innerPointFinset]
  constructor
  · intro hsub
    have h00 : (z.1, z.2) ∈ bargraphCells u :=
      hsub (mem_surroundingCells.mpr (Or.inr (Or.inr (Or.inr rfl))))
    have h10 : (z.1 - 1, z.2) ∈ bargraphCells u :=
      hsub (mem_surroundingCells.mpr (Or.inr (Or.inr (Or.inl rfl))))
    have h01 : (z.1, z.2 - 1) ∈ bargraphCells u :=
      hsub (mem_surroundingCells.mpr (Or.inr (Or.inl rfl)))
    obtain ⟨k₁, hk₁, hz1, _, hzk₁⟩ := mem_bargraphCells.mp h00
    obtain ⟨k₀, hk₀, hzm1, _, hzk₀⟩ := mem_bargraphCells.mp h10
    obtain ⟨k₂, hk₂, hz2, hy2, _⟩ := mem_bargraphCells.mp h01
    have hk1_eq : k₁ = k₀ + 1 := by omega
    have hk2_eq : k₂ = k₁ := by omega
    subst hk1_eq hk2_eq
    refine ⟨k₀, hk₁, hz1, by omega, ?_⟩
    exact_mod_cast lt_min (by omega : z.2 < u[k₀]) (by omega : z.2 < u[k₀ + 1])
  · rintro ⟨k, hk, hz1, hz2_pos, hz2_lt⟩
    intro c hc
    rw [mem_surroundingCells] at hc
    rw [mem_bargraphCells]
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨k, by omega, by omega, by omega, by omega⟩
    · exact ⟨k + 1, hk, by omega, by omega, by omega⟩
    · exact ⟨k, by omega, by omega, by omega, by omega⟩
    · exact ⟨k + 1, hk, by omega, by omega, by omega⟩

private lemma innerPointFinset_bargraphCells_eq (u : List ℕ) :
    innerPointFinset (bargraphCells u) =
      (Finset.range (u.length - 1)).attach.biUnion fun ⟨k, hk⟩ ↦
        (Finset.range (min (u[k]'(by have := Finset.mem_range.mp hk; omega))
          (u[k + 1]'(by have := Finset.mem_range.mp hk; omega)) - 1)).image
          fun y : ℕ ↦ (((k + 1 : ℕ) : ℤ), ((y + 1 : ℕ) : ℤ)) := by
  ext z
  rw [mem_innerPointFinset_bargraphCells_iff, Finset.mem_biUnion]
  simp only [Finset.mem_attach, true_and, Finset.mem_image, Finset.mem_range, Subtype.exists]
  constructor
  · rintro ⟨k, hk, hz1, hz2a, hz2b⟩
    refine ⟨k, by omega, (z.2 - 1).toNat, ?_, Prod.ext ?_ ?_⟩
    · exact_mod_cast (by omega : ((z.2 - 1).toNat : ℤ) <
        ((min u[k] u[k + 1] - 1 : ℕ) : ℤ))
    · exact hz1.symm
    · omega
  · rintro ⟨k, hk, y, hy, rfl⟩
    refine ⟨k, by omega, rfl, by omega, ?_⟩
    change ((y + 1 : ℕ) : ℤ) < (min u[k] u[k + 1] : ℤ)
    exact_mod_cast (by omega : y + 1 < min u[k] u[k + 1])

/-- A single column of any height has $0$ inner points. -/
lemma polyominoInn_bargraphCells_singleton (c : ℕ) :
    polyominoInn (bargraphCells [c]) = 0 := by
  rw [polyominoInn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [mem_innerPointFinset] at hz
  have h1 := hz (mem_surroundingCells.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have h2 := hz (mem_surroundingCells.mpr (Or.inr (Or.inr (Or.inr rfl))))
  rw [mem_bargraphCells] at h1 h2
  obtain ⟨k₁, hk₁, h1x, _, _⟩ := h1
  obtain ⟨k₂, hk₂, h2x, _, _⟩ := h2
  simp only [List.length_singleton] at hk₁ hk₂
  omega

/-- Closed-form sum formula for the inner-point count of a nonempty positive bargraph:
$\mathrm{inn}(P_u) = \sum_{k=0}^{|u|-2} (\min(u_k, u_{k+1}) - 1)$. -/
theorem polyominoInn_bargraphCells {u : List ℕ} :
    polyominoInn (bargraphCells u) =
      ∑ k ∈ Finset.range (u.length - 1), (min (u.getD k 0) (u.getD (k + 1) 0) - 1) := by
  rw [polyominoInn_def, innerPointFinset_bargraphCells_eq, Finset.card_biUnion]
  · rw [← Finset.sum_attach (Finset.range (u.length - 1))
      (fun k ↦ min (u.getD k 0) (u.getD (k + 1) 0) - 1)]
    refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ by
      have h2 := congrArg Prod.snd h
      omega), Finset.card_range]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < u.length),
      List.getElem?_eq_getElem (by omega : k + 1 < u.length)]
  · rintro ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ hne'
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨y₂, _, h₂⟩ := Finset.mem_image.mp hz₂
    have h1 := congrArg Prod.fst h₂
    have hk12 : k₁ = k₂ := by
      have h1' : ((k₁ + 1 : ℕ) : ℤ) = ((k₂ + 1 : ℕ) : ℤ) := h1.symm
      exact_mod_cast (by omega : (k₁ : ℤ) = (k₂ : ℤ))
    exact hne' (Subtype.ext hk12)

/-- Appending a column of height `a ≥ 1` to a nonempty positive bargraph `u` increases the
inner-point count by `min (u.getLast hne) a - 1`. -/
theorem polyominoInn_bargraphCells_append_singleton {u : List ℕ} (hne : u ≠ []) (a : ℕ) :
    polyominoInn (bargraphCells (u ++ [a])) =
      polyominoInn (bargraphCells u) + (min (u.getLast hne) a - 1) := by
  rw [polyominoInn_bargraphCells, polyominoInn_bargraphCells]
  have hulen : 1 ≤ u.length := List.length_pos_of_ne_nil hne
  have hsplit : (u ++ [a]).length - 1 = (u.length - 1) + 1 := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [hsplit, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < u.length - 1 := Finset.mem_range.mp hk
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : k < u.length),
      List.getElem?_append_left (by omega : k + 1 < u.length)]
  · simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : u.length - 1 < u.length),
      List.getElem?_append_right (by omega : u.length ≤ u.length - 1 + 1),
      show u.length - 1 + 1 - u.length = 0 by omega,
      List.getElem?_eq_getElem (by omega : u.length - 1 < u.length),
      List.getElem?_eq_getElem (by simp : 0 < [a].length),
      Option.getD_some, List.getElem_singleton, List.getLast_eq_getElem hne]

end BargraphParameters

section PicksTheorem

/-- Combinatorial Pick's identity for nonempty positive bargraphs:
$\mathrm{area}(P_u) + 1 = \mathrm{inn}(P_u) + \mathrm{sper}(P_u)$. -/
theorem polyominoArea_bargraphCells_add_one {u : List ℕ} (hne : u ≠ [])
    (hu : ∀ c ∈ u, 1 ≤ c) :
    polyominoArea (bargraphCells u) + 1 =
      polyominoInn (bargraphCells u) + polyominoSper (bargraphCells u) := by
  rw [polyominoArea_bargraphCells, polyominoInn_bargraphCells, polyominoSper_bargraphCells hne hu]
  have hulen : 1 ≤ u.length := List.length_pos_of_ne_nil hne
  have hsum_eq :
      (∑ k ∈ Finset.range (u.length - 1), (min (u.getD k 0) (u.getD (k + 1) 0) - 1)) +
      (u.length - 1) =
      ∑ k ∈ Finset.range (u.length - 1), min (u.getD k 0) (u.getD (k + 1) 0) := by
    have hcongr :
        (∑ k ∈ Finset.range (u.length - 1), ((min (u.getD k 0) (u.getD (k + 1) 0) - 1) + 1)) =
        ∑ k ∈ Finset.range (u.length - 1), min (u.getD k 0) (u.getD (k + 1) 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < u.length - 1 := Finset.mem_range.mp hk
      have h1 : 1 ≤ u[k]'(by omega) := hu _ (List.getElem_mem _)
      have h2 : 1 ≤ u[k + 1]'(by omega) := hu _ (List.getElem_mem _)
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : k < u.length),
        List.getElem?_eq_getElem (by omega : k + 1 < u.length), Option.getD_some]
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      at hcongr
    exact hcongr
  have hsum_le :
      (∑ k ∈ Finset.range (u.length - 1), min (u.getD k 0) (u.getD (k + 1) 0)) ≤ u.sum := by
    rw [← adjMinSum_eq_sum]
    exact adjMinSum_le_sum u
  omega

/-- Signed integer version of combinatorial Pick's identity for nonempty positive bargraphs:
$\mathrm{area}(P_u) = \mathrm{inn}(P_u) + \mathrm{sper}(P_u) - 1$. -/
theorem polyominoArea_bargraphCells_int_eq {u : List ℕ} (hne : u ≠ [])
    (hu : ∀ c ∈ u, 1 ≤ c) :
    (polyominoArea (bargraphCells u) : ℤ) =
      (polyominoInn (bargraphCells u) : ℤ) + (polyominoSper (bargraphCells u) : ℤ) - 1 := by
  have h := polyominoArea_bargraphCells_add_one hne hu
  omega

private lemma card_polyominoVertexFinset_bargraphCells_singleton (c : ℕ) (hc : 1 ≤ c) :
    (polyominoVertexFinset (bargraphCells [c])).card = 2 * (c + 1) := by
  have heq : polyominoVertexFinset (bargraphCells [c]) =
      ({0, 1} : Finset ℤ) ×ˢ (Finset.range (c + 1)).image (fun y : ℕ ↦ (y : ℤ)) := by
    ext z
    simp only [mem_polyominoVertexFinset, Finset.Nonempty, Finset.mem_inter, mem_surroundingCells,
      mem_bargraphCells, List.length_singleton, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨d, hdz, k, hk, hd1, hd2, hdk⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getElem_cons_zero] at hdk
      rcases hdz with rfl | rfl | rfl | rfl
      · refine ⟨Or.inr (by omega), z.2.toNat, ?_, ?_⟩ <;> omega
      · refine ⟨Or.inl (by omega), z.2.toNat, ?_, ?_⟩ <;> omega
      · refine ⟨Or.inr (by omega), z.2.toNat, ?_, ?_⟩ <;> omega
      · refine ⟨Or.inl (by omega), z.2.toNat, ?_, ?_⟩ <;> omega
    · rintro ⟨hz1, y, hy, hyz⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | hy_eq
      · rcases hz1 with h0 | h1
        · refine ⟨(0, (y : ℤ)), Or.inr (Or.inr (Or.inr ?_)), 0, by omega, rfl, by omega, ?_⟩
          · exact Prod.ext h0.symm hyz
          · simpa using (by omega : (y : ℤ) < (c : ℤ))
        · refine ⟨(0, (y : ℤ)), Or.inr (Or.inr (Or.inl ?_)), 0, by omega, rfl, by omega, ?_⟩
          · exact Prod.ext (by omega) hyz
          · simpa using (by omega : (y : ℤ) < (c : ℤ))
      · rcases hz1 with h0 | h1
        · refine ⟨(0, ((c - 1 : ℕ) : ℤ)), Or.inr (Or.inl ?_), 0, by omega, rfl, by omega, ?_⟩
          · exact Prod.ext h0.symm (by omega)
          · simp only [List.getElem_cons_zero]
            exact_mod_cast (by omega : c - 1 < c)
        · refine ⟨(0, ((c - 1 : ℕ) : ℤ)), Or.inl ?_, 0, by omega, rfl, by omega, ?_⟩
          · exact Prod.ext (by omega) (by omega)
          · simp only [List.getElem_cons_zero]
            exact_mod_cast (by omega : c - 1 < c)
  rw [heq, Finset.card_product, Finset.card_pair (by decide),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]

private lemma card_boundaryPointFinset_eq_two_mul_sper_aux {u : List ℕ} (hne : u ≠ [])
    (hu : ∀ c ∈ u, 1 ≤ c) :
    (boundaryPointFinset (bargraphCells u)).card = 2 * polyominoSper (bargraphCells u) := by
  induction u using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton u a ih =>
    have ha : 1 ≤ a := hu a (by simp)
    by_cases hu0 : u = []
    · subst hu0
      rw [List.nil_append, boundaryPointFinset_def,
        show innerPointFinset (bargraphCells [a]) = ∅ from by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have := polyominoInn_bargraphCells_singleton a
          rw [polyominoInn_def, Finset.card_eq_zero] at this
          rw [this] at hz
          simp at hz,
        Finset.sdiff_empty, card_polyominoVertexFinset_bargraphCells_singleton a ha,
        polyominoSper_bargraphCells_singleton ha]
    · have hu' : ∀ c ∈ u, 1 ≤ c := fun c hc ↦ hu c (by simp [hc])
      have ihu := ih hu0 hu'
      set P := bargraphCells u
      set Q := bargraphCells (u ++ [a])
      have hsub_inn : innerPointFinset P ⊆ polyominoVertexFinset P := Finset.filter_subset _ _
      have hcard_P : (polyominoVertexFinset P).card =
          (boundaryPointFinset P).card + (innerPointFinset P).card := by
        rw [boundaryPointFinset_def]
        exact (Finset.card_sdiff_add_card_inter _ _).symm.trans (by
          rw [Finset.inter_eq_right.mpr hsub_inn])
      have hsub_innQ : innerPointFinset Q ⊆ polyominoVertexFinset Q := Finset.filter_subset _ _
      have hcard_Q : (polyominoVertexFinset Q).card =
          (boundaryPointFinset Q).card + (innerPointFinset Q).card := by
        rw [boundaryPointFinset_def]
        exact (Finset.card_sdiff_add_card_inter _ _).symm.trans (by
          rw [Finset.inter_eq_right.mpr hsub_innQ])
      have hnew_verts :
          polyominoVertexFinset Q =
            polyominoVertexFinset P ∪
              ({(u.length : ℤ), (u.length : ℤ) + 1} ×ˢ
                (Finset.range (a + 1)).image (fun y : ℕ ↦ (y : ℤ))) := by
        ext z
        simp only [mem_polyominoVertexFinset, Finset.Nonempty, Finset.mem_inter,
          mem_surroundingCells, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨d, hdz, hdQ⟩
          rcases mem_bargraphCells_append_singleton.mp hdQ with hdP | ⟨hd1, hd2a, hd2b⟩
          · exact Or.inl ⟨d, hdz, hdP⟩
          · right
            rcases hdz with rfl | rfl | rfl | rfl <;> simp only at hd1 hd2a hd2b
            · refine ⟨Or.inr (by omega), z.2.toNat, ?_, by omega⟩
              exact_mod_cast (by omega : (z.2.toNat : ℤ) < (a : ℤ) + 1)
            · refine ⟨Or.inl (by omega), z.2.toNat, ?_, by omega⟩
              exact_mod_cast (by omega : (z.2.toNat : ℤ) < (a : ℤ) + 1)
            · refine ⟨Or.inr (by omega), z.2.toNat, ?_, by omega⟩
              exact_mod_cast (by omega : (z.2.toNat : ℤ) < (a : ℤ) + 1)
            · refine ⟨Or.inl (by omega), z.2.toNat, ?_, by omega⟩
              exact_mod_cast (by omega : (z.2.toNat : ℤ) < (a : ℤ) + 1)
        · rintro (⟨d, hdz, hdP⟩ | ⟨hz1, y, hy, hyz⟩)
          · exact ⟨d, hdz, mem_bargraphCells_append_singleton.mpr (Or.inl hdP)⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | hy_eq
            · rcases hz1 with h0 | h1
              · refine ⟨((u.length : ℤ), (y : ℤ)), Or.inr (Or.inr (Or.inr ?_)), ?_⟩
                · exact Prod.ext h0.symm hyz
                · exact mem_bargraphCells_append_singleton.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
              · refine ⟨((u.length : ℤ), (y : ℤ)), Or.inr (Or.inr (Or.inl ?_)), ?_⟩
                · exact Prod.ext (by omega) hyz
                · exact mem_bargraphCells_append_singleton.mpr (Or.inr ⟨rfl, by omega, by omega⟩)
            · rcases hz1 with h0 | h1
              · refine ⟨((u.length : ℤ), ((a - 1 : ℕ) : ℤ)), Or.inr (Or.inl ?_), ?_⟩
                · exact Prod.ext h0.symm (by omega)
                · refine mem_bargraphCells_append_singleton.mpr (Or.inr ⟨rfl, by omega, ?_⟩)
                  dsimp only
                  exact_mod_cast (by omega : a - 1 < a)
              · refine ⟨((u.length : ℤ), ((a - 1 : ℕ) : ℤ)), Or.inl ?_, ?_⟩
                · exact Prod.ext (by omega) (by omega)
                · refine mem_bargraphCells_append_singleton.mpr (Or.inr ⟨rfl, by omega, ?_⟩)
                  dsimp only
                  exact_mod_cast (by omega : a - 1 < a)
      have hinter_verts :
          polyominoVertexFinset P ∩
            ({(u.length : ℤ), (u.length : ℤ) + 1} ×ˢ
              (Finset.range (a + 1)).image (fun y : ℕ ↦ (y : ℤ))) =
            {(u.length : ℤ)} ×ˢ
              (Finset.range (min (u.getLast hu0) a + 1)).image (fun y : ℕ ↦ (y : ℤ)) := by
        have hulen : 1 ≤ u.length := List.length_pos_of_ne_nil hu0
        ext z
        simp only [Finset.mem_inter, mem_polyominoVertexFinset, Finset.Nonempty,
          mem_surroundingCells, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨d, hdz, hdP⟩, hz1, y, hy, hyz⟩
          obtain ⟨k, hk, hd1, hd2a, hd2b⟩ := mem_bargraphCells.mp hdP
          have hz1_eq : z.1 = (u.length : ℤ) := by
            rcases hdz with rfl | rfl | rfl | rfl <;> simp only at hd1 <;> rcases hz1 with h | h <;>
              omega
          refine ⟨hz1_eq, y, ?_, hyz⟩
          have hd_k : k = u.length - 1 := by
            rcases hdz with rfl | rfl | rfl | rfl <;> simp only at hd1 <;> omega
          subst hd_k
          rw [← List.getLast_eq_getElem hu0] at hd2b
          rcases hdz with rfl | rfl | rfl | rfl <;> simp only at hd2a hd2b <;> omega
        · rintro ⟨hz1, y, hy, hyz⟩
          refine ⟨?_, Or.inl hz1, y, by omega, hyz⟩
          by_cases hy0 : y = 0
          · subst hy0
            refine ⟨(((u.length - 1 : ℕ) : ℤ), 0), Or.inr (Or.inr (Or.inl ?_)), ?_⟩
            · exact Prod.ext (by omega) (by omega)
            · rw [mem_bargraphCells]
              refine ⟨u.length - 1, by omega, rfl, le_rfl, ?_⟩
              rw [← List.getLast_eq_getElem hu0]
              have hlast_pos : 1 ≤ u.getLast hu0 := hu' _ (List.getLast_mem hu0)
              change (0 : ℤ) < (u.getLast hu0 : ℤ)
              exact_mod_cast (by omega : 0 < u.getLast hu0)
          · refine ⟨(((u.length - 1 : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ)), Or.inl ?_, ?_⟩
            · exact Prod.ext (by omega) (by omega)
            · rw [mem_bargraphCells]
              refine ⟨u.length - 1, by omega, rfl, by omega, ?_⟩
              rw [← List.getLast_eq_getElem hu0]
              change ((y - 1 : ℕ) : ℤ) < (u.getLast hu0 : ℤ)
              exact_mod_cast (by omega : y - 1 < u.getLast hu0)
      have hcard_new :
          ({(u.length : ℤ), (u.length : ℤ) + 1} ×ˢ
            (Finset.range (a + 1)).image (fun y : ℕ ↦ (y : ℤ))).card = 2 * (a + 1) := by
        rw [Finset.card_product, Finset.card_pair (by omega),
          Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
      have hcard_inter :
          ({(u.length : ℤ)} ×ˢ
            (Finset.range (min (u.getLast hu0) a + 1)).image (fun y : ℕ ↦ (y : ℤ))).card =
            min (u.getLast hu0) a + 1 := by
        rw [Finset.card_product, Finset.card_singleton, one_mul,
          Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
      have hcard_union := Finset.card_union_add_card_inter (polyominoVertexFinset P)
        ({(u.length : ℤ), (u.length : ℤ) + 1} ×ˢ
          (Finset.range (a + 1)).image (fun y : ℕ ↦ (y : ℤ)))
      rw [← hnew_verts, hinter_verts, hcard_new, hcard_inter] at hcard_union
      have hsper := polyominoSper_bargraphCells_append_singleton hu0 hu' ha
      have hinn := polyominoInn_bargraphCells_append_singleton hu0 a
      change polyominoInn Q = polyominoInn P + (min (u.getLast hu0) a - 1) at hinn
      rw [polyominoInn_def, polyominoInn_def] at hinn
      have hlast : 1 ≤ u.getLast hu0 := hu' _ (List.getLast_mem hu0)
      have hmin_ge : 1 ≤ min (u.getLast hu0) a := le_min hlast ha
      have hmin_le : min (u.getLast hu0) a ≤ a := min_le_right _ _
      change polyominoSper Q = polyominoSper P + (a + 1 - min (u.getLast hu0) a) at hsper
      omega

/-- For every nonempty positive bargraph `u`, the number of boundary lattice points equals the
exposed boundary perimeter `Combinatorics.Grid.polyominoPerimeter (bargraphCells u)`. -/
theorem card_boundaryPointFinset_bargraphCells {u : List ℕ} (hne : u ≠ [])
    (hu : ∀ c ∈ u, 1 ≤ c) :
    (boundaryPointFinset (bargraphCells u)).card =
      Combinatorics.Grid.polyominoPerimeter (bargraphCells u) := by
  rw [card_boundaryPointFinset_eq_two_mul_sper_aux hne hu, two_mul_polyominoSper]

/-- For every nonempty positive bargraph `u`, the number of boundary lattice points equals twice
the semi-perimeter `2 * polyominoSper (bargraphCells u)`. -/
lemma card_boundaryPointFinset_bargraphCells_eq_two_mul_sper {u : List ℕ} (hne : u ≠ [])
    (hu : ∀ c ∈ u, 1 ≤ c) :
    (boundaryPointFinset (bargraphCells u)).card = 2 * polyominoSper (bargraphCells u) :=
  card_boundaryPointFinset_eq_two_mul_sper_aux hne hu

/-- **Euclidean Planar Pick's Theorem for Bargraphs**: for every nonempty list `u` of positive
column heights, the planar Lebesgue measure of `polyominoRegion (bargraphCells u)` equals
$\mathrm{int}(T) + \mathrm{ext}(T)/2 - 1$, where $\mathrm{int}(T)$ and $\mathrm{ext}(T)$ are the
numbers of integer lattice points in the topological interior and frontier of the planar region. -/
theorem volume_real_polyominoRegion_bargraphCells_eq_pick {u : List ℕ} (hne : u ≠ [])
    (hu : ∀ c ∈ u, 1 ≤ c) :
    MeasureTheory.volume.real (polyominoRegion (bargraphCells u)) =
      ({ z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈
        interior (polyominoRegion (bargraphCells u)) }.ncard : ℝ) +
      ({ z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈
        frontier (polyominoRegion (bargraphCells u)) }.ncard : ℝ) / 2 - 1 := by
  have hint_set :
      { z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈ interior (polyominoRegion (bargraphCells u)) } =
        (innerPointFinset (bargraphCells u) : Set (ℤ × ℤ)) := by
    ext z
    simp [intCast_mem_interior_polyominoRegion_iff]
  have hfr_set :
      { z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈ frontier (polyominoRegion (bargraphCells u)) } =
        (boundaryPointFinset (bargraphCells u) : Set (ℤ × ℤ)) := by
    ext z
    simp [intCast_mem_frontier_polyominoRegion_iff]
  rw [hint_set, hfr_set, Set.ncard_coe_finset, Set.ncard_coe_finset,
    volume_real_polyominoRegion, card_boundaryPointFinset_bargraphCells_eq_two_mul_sper hne hu]
  have hpick := polyominoArea_bargraphCells_add_one hne hu
  rw [polyominoInn_def] at hpick
  have hpick_real :
      (polyominoArea (bargraphCells u) : ℝ) + 1 =
        ((innerPointFinset (bargraphCells u)).card : ℝ) +
        (polyominoSper (bargraphCells u) : ℝ) := by
    exact_mod_cast hpick
  push_cast
  linarith

end PicksTheorem

section Benchmark

private lemma benchmark_heights : ∀ c ∈ [4, 3, 2, 1, 4, 3, 2, 4], 1 ≤ c := by
  decide

/-- Concrete geometric benchmark: the 4-Fibonacci bargraph with column heights
`[4, 3, 2, 1, 4, 3, 2, 4]` has area $23$, semi-perimeter $17$, and $7$ inner points. -/
theorem benchmark_polyomino_43214324 :
    let P := bargraphCells [4, 3, 2, 1, 4, 3, 2, 4]
    polyominoArea P = 23 ∧ polyominoSper P = 17 ∧ polyominoInn P = 7 := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · simp [P]
  · rw [polyominoSper_bargraphCells (by decide) benchmark_heights]
    decide
  · rw [polyominoInn_bargraphCells]
    decide

end Benchmark

end Papers.arxiv_2411_17812
