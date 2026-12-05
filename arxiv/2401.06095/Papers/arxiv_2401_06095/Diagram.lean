module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Yi-Heng Liu, "On the Structure and
   Generators of the $n$th-order Chromatic Algebra", arXiv:2401.06095 (v1),
   https://arxiv.org/abs/2401.06095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.LaurentSeries

import TauCeti.Order.Partition.Finpartition

/-!
# Chromatic Diagrams, Boundary Partitions, and Basis Predicates

This module formalizes the foundational diagram carriers for Ethan Yi-Heng Liu, *On the Structure
and Generators of the $n$th-order Chromatic Algebra* (`arXiv:2401.06095v1`), under standard Lean
axioms.

## Main declarations

* `ChromaticField` and `chromaticQ`: the base field $\mathbb{C}((Q))$ and indeterminate $Q$.
* `bottomPt`, `topPt`, and `boundarySideEquiv`: counterclockwise `Fin (2 * n)` boundary indexing.
* `augRibbonGraphAux`, `PreDiagram`, `PreDiagram.augRibbonGraph`, and
  `PreDiagram.innerRibbonGraph`: concrete planar embeddings inside the rectangle (allowing
  self-loops, multi-edges, zero-valent isolated vertices, and vertexless circles).
* `PreDiagram.Iso` and `ChromaticDiagram`: isotopy equivalence fixing all $2n$ boundary points and
  its quotient carrier $\mathcal{G}_n$, together with inner vertices, valency, inner/outer/loop
  darts, `boundaryPartition`, `verticalIdentity`, `addIsolatedVertex`, and
  `instInfiniteChromaticDiagram`.
* `ChromaticDiagram.HasNoInnerEdges`, `ChromaticDiagram.IsBasisDiagram`, and
  `ChromaticBasisDiagram`: both the literal no-inner-edges predicate and the chromatic basis
  carrier $B_n$.

## Source correspondence

* `arXiv:2401.06095v1`, Section 2 (`sec:background`): graph valency, plane isotopy, chromatic
  diagrams, $\mathcal{G}_n$, $\mathbb{C}((Q))$, and infiniteness of $\mathcal{G}_n$.
* `arXiv:2401.06095v1`, Section 3 (`sec:chromatic-algebra`): inner/outer/loop edges and $B_n$.
* `arXiv:2401.06095v1`, Section 4 (`sec:dimension`, `fig:vertex-labeling-order`): counterclockwise
  boundary point indexing and component partition $\alpha$.

## Formalization Notes

* Definition 3.5 defines $B_n \subset \mathcal{G}_n$ literally as diagrams without inner edges
  (`ChromaticDiagram.HasNoInnerEdges`), whereas Proposition 3.6 and Section 4 require excluding
  zero-valent isolated inner vertices, vertexless circles, and $1$- and $2$-valent inner vertices
  (`ChromaticDiagram.IsBasisDiagram` / `ChromaticBasisDiagram`). Both predicates are formalized.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv

/-! ### 1. Base Field $\mathbb{C}((Q))$ -/

/-- The base field $\mathbb{C}((Q))$ of complex Laurent series in the indeterminate $Q$. -/
abbrev ChromaticField : Type := LaurentSeries ℂ

/-- The indeterminate $Q \in \mathbb{C}((Q))$, represented as `HahnSeries.single 1 1`. -/
noncomputable def chromaticQ : ChromaticField := HahnSeries.single (1 : ℤ) (1 : ℂ)

theorem chromaticQ_def : chromaticQ = HahnSeries.single (1 : ℤ) (1 : ℂ) := by rfl
@[simp] theorem chromaticQ_ne_zero : chromaticQ ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

/-! ### 2. Counterclockwise Boundary Point Indexing -/

/-- The `i`th bottom boundary point from left to right in counterclockwise `Fin (2 * n)` order. -/
def bottomPt (n : ℕ) (i : Fin n) : Fin (2 * n) := ⟨i.val, by omega⟩

theorem bottomPt_def (n : ℕ) (i : Fin n) : bottomPt n i = ⟨i.val, by omega⟩ := by rfl
@[simp] theorem bottomPt_val (n : ℕ) (i : Fin n) : (bottomPt n i).val = i.val := by rfl
theorem bottomPt_lt (n : ℕ) (i : Fin n) : (bottomPt n i).val < n := i.isLt
theorem bottomPt_strictMono (n : ℕ) : StrictMono (bottomPt n) := fun _ _ hij ↦ hij
theorem bottomPt_injective (n : ℕ) : Function.Injective (bottomPt n) :=
  (bottomPt_strictMono n).injective
@[simp] theorem bottomPt_inj (n : ℕ) {i j : Fin n} : bottomPt n i = bottomPt n j ↔ i = j :=
  (bottomPt_injective n).eq_iff

/-- The `i`th top boundary point from left to right, numbered `2 * n - 1 - i` in counterclockwise
`Fin (2 * n)` order. -/
def topPt (n : ℕ) (i : Fin n) : Fin (2 * n) := ⟨2 * n - 1 - i.val, by omega⟩

theorem topPt_def (n : ℕ) (i : Fin n) : topPt n i = ⟨2 * n - 1 - i.val, by omega⟩ := by rfl
@[simp] theorem topPt_val (n : ℕ) (i : Fin n) : (topPt n i).val = 2 * n - 1 - i.val := by rfl
theorem le_topPt (n : ℕ) (i : Fin n) : n ≤ (topPt n i).val := by
  have hi := i.isLt; simp only [topPt_val]; omega
theorem topPt_strictAnti (n : ℕ) : StrictAnti (topPt n) := fun i j hij ↦ by
  change (topPt n j).val < (topPt n i).val
  have hi := i.isLt; have hj := j.isLt; have hlt : i.val < j.val := hij
  simp only [topPt_val]; omega
theorem topPt_injective (n : ℕ) : Function.Injective (topPt n) := (topPt_strictAnti n).injective
@[simp] theorem topPt_inj (n : ℕ) {i j : Fin n} : topPt n i = topPt n j ↔ i = j :=
  (topPt_injective n).eq_iff
@[simp] theorem bottomPt_ne_topPt (n : ℕ) (i j : Fin n) : bottomPt n i ≠ topPt n j := fun h ↦ by
  have hi := bottomPt_lt n i; have hj := le_topPt n j; have hv := congrArg Fin.val h; omega
@[simp] theorem topPt_ne_bottomPt (n : ℕ) (i j : Fin n) : topPt n i ≠ bottomPt n j :=
  (bottomPt_ne_topPt n j i).symm

/-- Equivalence between `Fin n ⊕ Fin n` (`Sum.inl` bottom left-to-right, `Sum.inr` top
left-to-right) and counterclockwise boundary indices `Fin (2 * n)`. -/
def boundarySideEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (bottomPt n) (topPt n)
  invFun k :=
    if hk : k.val < n then Sum.inl ⟨k.val, hk⟩ else Sum.inr ⟨2 * n - 1 - k.val, by omega⟩
  left_inv x := by
    rcases x with i | j <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with hk
    · rfl
    · exact absurd (bottomPt_lt n i) hk
    · exact absurd hk (not_lt.mpr (le_topPt n j))
    · congr 1; ext; simp; have := j.isLt; omega
  right_inv k := by
    dsimp only; split_ifs with hk
    · ext; simp
    · ext; simp; omega

@[simp] theorem boundarySideEquiv_inl (n : ℕ) (i : Fin n) :
    boundarySideEquiv n (Sum.inl i) = bottomPt n i := by rfl
@[simp] theorem boundarySideEquiv_inr (n : ℕ) (i : Fin n) :
    boundarySideEquiv n (Sum.inr i) = topPt n i := by rfl
@[simp] theorem boundarySideEquiv_symm_bottomPt (n : ℕ) (i : Fin n) :
    (boundarySideEquiv n).symm (bottomPt n i) = Sum.inl i :=
  (boundarySideEquiv n).symm_apply_apply (Sum.inl i)
@[simp] theorem boundarySideEquiv_symm_topPt (n : ℕ) (i : Fin n) :
    (boundarySideEquiv n).symm (topPt n i) = Sum.inr i :=
  (boundarySideEquiv n).symm_apply_apply (Sum.inr i)
theorem boundarySideEquiv_symm_apply (n : ℕ) (k : Fin (2 * n)) :
    (boundarySideEquiv n).symm k =
      if hk : k.val < n then Sum.inl ⟨k.val, hk⟩
      else Sum.inr ⟨2 * n - 1 - k.val, by omega⟩ := by rfl

/-! ### 3. Planar Chromatic Pre-Diagrams -/

/-- Auxiliary augmented ribbon graph on boundary darts `Fin (2 * n)` and interior darts `D`,
assigning the inverse counterclockwise cycle `(finRotate (2 * n))⁻¹` to the exterior boundary. -/
@[expose] def augRibbonGraphAux (n : ℕ) (D : Type) [Fintype D] [DecidableEq D]
    (rot : Perm D) (edgeRev : Perm (Fin (2 * n) ⊕ D))
    (hpm : TauCeti.IsPerfectMatching edgeRev) : PaperLib.RibbonGraph.{0} where
  D := Fin (2 * n) ⊕ D
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := (finRotate (2 * n))⁻¹.sumCongr rot
  edgeRev := edgeRev
  isPerfectMatching_edgeRev := hpm

/-- Concrete planar pre-diagram of order `n`, consisting of finite interior darts `D` with cyclic
vertex rotation `rot`, a fixed-point-free edge-reversal involution `edgeRev` on `Fin (2 * n) ⊕ D`,
finite zero-valent isolated inner vertices and vertexless circles, and disk planarity. -/
structure PreDiagram (n : ℕ) : Type 1 where
  /-- Interior darts attached to active inner vertices. -/
  D : Type
  /-- Finiteness of interior darts. -/
  fintypeD : Fintype D
  /-- Decidable equality on interior darts. -/
  decidableEqD : DecidableEq D
  /-- Cyclic rotation of interior darts around active inner vertices. -/
  rot : Perm D
  /-- Edge-reversal involution pairing darts across boundary points and active inner vertices. -/
  edgeRev : Perm (Fin (2 * n) ⊕ D)
  /-- Fixed-point-free involution property of `edgeRev`. -/
  isPerfectMatching_edgeRev : TauCeti.IsPerfectMatching edgeRev
  /-- Zero-valent isolated inner vertices in the interior of the rectangle. -/
  isolatedVertices : Type
  /-- Finiteness of isolated inner vertices. -/
  fintypeIsolated : Fintype isolatedVertices
  /-- Decidable equality on isolated inner vertices. -/
  decidableEqIsolated : DecidableEq isolatedVertices
  /-- Closed vertexless circular components in the interior of the rectangle. -/
  circles : Type
  /-- Finiteness of vertexless circles. -/
  fintypeCircles : Fintype circles
  /-- Decidable equality on vertexless circles. -/
  decidableEqCircles : DecidableEq circles
  /-- Planar embedding condition inside the rectangle (`eulerChar = 2 * componentCount`). -/
  isPlanar :
    (augRibbonGraphAux n D rot edgeRev isPerfectMatching_edgeRev).eulerChar =
      2 * ((augRibbonGraphAux n D rot edgeRev isPerfectMatching_edgeRev).componentCount : ℤ)

instance instFintypePreDiagramD {n : ℕ} (G : PreDiagram n) :
    Fintype G.D := G.fintypeD
instance instDecidableEqPreDiagramD {n : ℕ} (G : PreDiagram n) :
    DecidableEq G.D := G.decidableEqD
instance instFintypePreDiagramIsolated {n : ℕ} (G : PreDiagram n) :
    Fintype G.isolatedVertices := G.fintypeIsolated
instance instDecidableEqPreDiagramIsolated {n : ℕ} (G : PreDiagram n) :
    DecidableEq G.isolatedVertices := G.decidableEqIsolated
instance instFintypePreDiagramCircles {n : ℕ} (G : PreDiagram n) :
    Fintype G.circles := G.fintypeCircles
instance instDecidableEqPreDiagramCircles {n : ℕ} (G : PreDiagram n) :
    DecidableEq G.circles := G.decidableEqCircles

namespace PreDiagram

/-- Boundary-augmented ribbon graph of `G`, merging the `2 * n` boundary darts into the exterior
boundary cycle `(finRotate (2 * n))⁻¹` to witness disk planarity. -/
@[expose] def augRibbonGraph {n : ℕ} (G : PreDiagram n) : PaperLib.RibbonGraph.{0} :=
  augRibbonGraphAux n G.D G.rot G.edgeRev G.isPerfectMatching_edgeRev

theorem augRibbonGraph_def {n : ℕ} (G : PreDiagram n) :
    G.augRibbonGraph = augRibbonGraphAux n G.D G.rot G.edgeRev G.isPerfectMatching_edgeRev := by
  rfl
@[simp] theorem augRibbonGraph_D {n : ℕ} (G : PreDiagram n) :
    G.augRibbonGraph.D = (Fin (2 * n) ⊕ G.D) := by rfl
@[simp] theorem augRibbonGraph_rot {n : ℕ} (G : PreDiagram n) :
    G.augRibbonGraph.rot = (finRotate (2 * n))⁻¹.sumCongr G.rot := by rfl
@[simp] theorem augRibbonGraph_edgeRev {n : ℕ} (G : PreDiagram n) :
    G.augRibbonGraph.edgeRev = G.edgeRev := by rfl
theorem isPlanar_augRibbonGraph {n : ℕ} (G : PreDiagram n) :
    G.augRibbonGraph.eulerChar = 2 * (G.augRibbonGraph.componentCount : ℤ) := G.isPlanar

/-- Underlying graph ribbon structure of `G`, where each boundary point `Sum.inl k` is a distinct
1-valent leaf vertex (`rot (Sum.inl k) = Sum.inl k`). -/
@[expose] def innerRibbonGraph {n : ℕ} (G : PreDiagram n) : PaperLib.RibbonGraph.{0} where
  D := Fin (2 * n) ⊕ G.D
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := (1 : Perm (Fin (2 * n))).sumCongr G.rot
  edgeRev := G.edgeRev
  isPerfectMatching_edgeRev := G.isPerfectMatching_edgeRev

@[simp] theorem innerRibbonGraph_D {n : ℕ} (G : PreDiagram n) :
    G.innerRibbonGraph.D = (Fin (2 * n) ⊕ G.D) := by rfl
@[simp] theorem innerRibbonGraph_rot {n : ℕ} (G : PreDiagram n) :
    G.innerRibbonGraph.rot = (1 : Perm (Fin (2 * n))).sumCongr G.rot := by rfl
@[simp] theorem innerRibbonGraph_edgeRev {n : ℕ} (G : PreDiagram n) :
    G.innerRibbonGraph.edgeRev = G.edgeRev := by rfl

/-! ### 4. Isotopy Equivalence and Quotient Carrier `ChromaticDiagram` -/

/-- Isotopy isomorphism between two pre-diagrams of order `n`, fixing all `2 * n` marked boundary
points and intertwining vertex rotations, edge reversals, isolated inner vertices, and circles. -/
@[ext] structure Iso {n : ℕ} (G₁ G₂ : PreDiagram n) where
  /-- Bijection between active interior darts. -/
  dartEquiv : G₁.D ≃ G₂.D
  /-- Bijection between zero-valent isolated inner vertices. -/
  isolatedEquiv : G₁.isolatedVertices ≃ G₂.isolatedVertices
  /-- Bijection between closed vertexless circles. -/
  circleEquiv : G₁.circles ≃ G₂.circles
  /-- Compatibility with interior vertex rotation `rot`. -/
  map_rot : ∀ d, dartEquiv (G₁.rot d) = G₂.rot (dartEquiv d)
  /-- Compatibility with `edgeRev` while fixing every boundary point `Sum.inl k`. -/
  map_edgeRev :
    ∀ x, ((Equiv.refl (Fin (2 * n))).sumCongr dartEquiv) (G₁.edgeRev x) =
      G₂.edgeRev (((Equiv.refl (Fin (2 * n))).sumCongr dartEquiv) x)

namespace Iso

/-- Identity isotopy of a pre-diagram. -/
def refl {n : ℕ} (G : PreDiagram n) : G.Iso G where
  dartEquiv := Equiv.refl G.D
  isolatedEquiv := Equiv.refl G.isolatedVertices
  circleEquiv := Equiv.refl G.circles
  map_rot _ := rfl
  map_edgeRev x := by
    have h : (Equiv.refl (Fin (2 * n))).sumCongr (Equiv.refl G.D) = Equiv.refl _ := by
      ext z; rcases z with k | d <;> rfl
    simp [h]

/-- Inverse of an isotopy between pre-diagrams. -/
def symm {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) : G₂.Iso G₁ where
  dartEquiv := e.dartEquiv.symm
  isolatedEquiv := e.isolatedEquiv.symm
  circleEquiv := e.circleEquiv.symm
  map_rot d := e.dartEquiv.injective (by simp [e.map_rot])
  map_edgeRev x := by
    let φ := (Equiv.refl (Fin (2 * n))).sumCongr e.dartEquiv
    have hsymm : (Equiv.refl (Fin (2 * n))).sumCongr e.dartEquiv.symm = φ.symm := by
      ext z; rcases z with k | d <;> rfl
    rw [hsymm]; exact φ.injective (by simpa [φ] using (e.map_edgeRev (φ.symm x)).symm)

/-- Composition of isotopies between pre-diagrams. -/
def trans {n : ℕ} {G₁ G₂ G₃ : PreDiagram n} (e₁ : G₁.Iso G₂) (e₂ : G₂.Iso G₃) :
    G₁.Iso G₃ where
  dartEquiv := e₁.dartEquiv.trans e₂.dartEquiv
  isolatedEquiv := e₁.isolatedEquiv.trans e₂.isolatedEquiv
  circleEquiv := e₁.circleEquiv.trans e₂.circleEquiv
  map_rot d := by simp [e₁.map_rot, e₂.map_rot]
  map_edgeRev x := by
    have htrans : (Equiv.refl (Fin (2 * n))).sumCongr (e₁.dartEquiv.trans e₂.dartEquiv) =
        ((Equiv.refl (Fin (2 * n))).sumCongr e₁.dartEquiv).trans
          ((Equiv.refl (Fin (2 * n))).sumCongr e₂.dartEquiv) := by
      ext z; rcases z with k | d <;> rfl
    rw [htrans]; simp only [Equiv.trans_apply, e₁.map_edgeRev, e₂.map_edgeRev]

/-- Induced ribbon-graph isomorphism on `augRibbonGraph`, fixing `Sum.inl k`. -/
def augIso {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) :
    G₁.augRibbonGraph.Iso G₂.augRibbonGraph where
  dart := (Equiv.refl (Fin (2 * n))).sumCongr e.dartEquiv
  map_rot := fun | Sum.inl _ => rfl | Sum.inr d => congrArg Sum.inr (e.map_rot d)
  map_edgeRev x := e.map_edgeRev x

@[simp] theorem augIso_dart_inl {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) (k : Fin (2 * n)) :
    e.augIso.dart (Sum.inl k) = Sum.inl k := by rfl
@[simp] theorem augIso_dart_inr {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) (d : G₁.D) :
    e.augIso.dart (Sum.inr d) = Sum.inr (e.dartEquiv d) := by rfl

/-- Induced ribbon-graph isomorphism on `innerRibbonGraph`, fixing `Sum.inl k`. -/
def innerIso {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) :
    G₁.innerRibbonGraph.Iso G₂.innerRibbonGraph where
  dart := (Equiv.refl (Fin (2 * n))).sumCongr e.dartEquiv
  map_rot := fun | Sum.inl _ => rfl | Sum.inr d => congrArg Sum.inr (e.map_rot d)
  map_edgeRev x := e.map_edgeRev x

@[simp] theorem innerIso_dart_inl {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂)
    (k : Fin (2 * n)) : e.innerIso.dart (Sum.inl k) = Sum.inl k := by rfl
@[simp] theorem innerIso_dart_inr {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) (d : G₁.D) :
    e.innerIso.dart (Sum.inr d) = Sum.inr (e.dartEquiv d) := by rfl

end Iso

/-- Setoid of isotopy equivalence on `PreDiagram n`. -/
instance instSetoid (n : ℕ) : Setoid (PreDiagram n) where
  r G₁ G₂ := Nonempty (G₁.Iso G₂)
  iseqv := ⟨fun G ↦ ⟨Iso.refl G⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp] theorem setoid_rel_iff {n : ℕ} {G₁ G₂ : PreDiagram n} : G₁ ≈ G₂ ↔ Nonempty (G₁.Iso G₂) :=
  by rfl

end PreDiagram

/-- The carrier $\mathcal{G}_n$ of $n$th-order chromatic diagrams up to isotopy. -/
def ChromaticDiagram (n : ℕ) : Type 1 := Quotient (PreDiagram.instSetoid n)

namespace ChromaticDiagram

/-- Isotopy class of a concrete pre-diagram `G` in `ChromaticDiagram n`. -/
def mk {n : ℕ} (G : PreDiagram n) : ChromaticDiagram n :=
  Quotient.mk (PreDiagram.instSetoid n) G

@[elab_as_elim] theorem ind {n : ℕ} {motive : ChromaticDiagram n → Prop}
    (h : ∀ G : PreDiagram n, motive (mk G)) (x : ChromaticDiagram n) : motive x :=
  Quotient.inductionOn x h

/-- Lift an isotopy-invariant function from `PreDiagram n` to `ChromaticDiagram n`. -/
def lift {n : ℕ} {α : Sort*} (f : PreDiagram n → α)
    (hf : ∀ G₁ G₂ : PreDiagram n, G₁.Iso G₂ → f G₁ = f G₂) : ChromaticDiagram n → α :=
  Quotient.lift f fun G₁ G₂ ⟨e⟩ ↦ hf G₁ G₂ e

@[simp] theorem lift_mk {n : ℕ} {α : Sort*} (f : PreDiagram n → α)
    (hf : ∀ G₁ G₂ : PreDiagram n, G₁.Iso G₂ → f G₁ = f G₂) (G : PreDiagram n) :
    lift f hf (mk G) = f G := by rfl

/-- Lift a two-argument isotopy-invariant function to `ChromaticDiagram`. -/
def lift₂ {n m : ℕ} {α : Sort*} (f : PreDiagram n → PreDiagram m → α)
    (hf : ∀ (G₁ G₂ : PreDiagram n) (H₁ H₂ : PreDiagram m),
      G₁.Iso G₂ → H₁.Iso H₂ → f G₁ H₁ = f G₂ H₂) :
    ChromaticDiagram n → ChromaticDiagram m → α :=
  Quotient.lift₂ f fun G₁ H₁ G₂ H₂ ⟨eG⟩ ⟨eH⟩ ↦ hf G₁ G₂ H₁ H₂ eG eH

@[simp] theorem lift₂_mk {n m : ℕ} {α : Sort*} (f : PreDiagram n → PreDiagram m → α)
    (hf : ∀ (G₁ G₂ : PreDiagram n) (H₁ H₂ : PreDiagram m),
      G₁.Iso G₂ → H₁.Iso H₂ → f G₁ H₁ = f G₂ H₂)
    (G : PreDiagram n) (H : PreDiagram m) : lift₂ f hf (mk G) (mk H) = f G H := by rfl

theorem sound {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) : mk G₁ = mk G₂ :=
  Quotient.sound ⟨e⟩
theorem exact {n : ℕ} {G₁ G₂ : PreDiagram n} (h : mk G₁ = mk G₂) : Nonempty (G₁.Iso G₂) :=
  Quotient.exact h
@[simp] theorem mk_eq_mk_iff {n : ℕ} {G₁ G₂ : PreDiagram n} :
    mk G₁ = mk G₂ ↔ Nonempty (G₁.Iso G₂) := Quotient.eq

end ChromaticDiagram

/-! ### 5. Vertices, Valency, Inner/Outer Edges, Boundary Partition, and Infiniteness -/

private theorem iso_componentOf_eq_iff {M N : PaperLib.RibbonGraph.{0}} (f : M.Iso N)
    (x y : M.D) :
    M.componentOf x = M.componentOf y ↔ N.componentOf (f.dart x) = N.componentOf (f.dart y) := by
  rw [M.componentOf_eq_componentOf_iff, N.componentOf_eq_componentOf_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨f.monodromyGroupEquiv g, ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨f.monodromyGroupEquiv.symm g, f.dart.injective ?_⟩⟩
  · have hc := congrArg (fun σ : Perm N.D ↦ σ (f.dart y)) (f.coe_monodromyGroupEquiv_apply g)
    exact hc.trans (by simp [Equiv.permCongr_apply, hg])
  · have hc := congrArg (fun σ : Perm N.D ↦ σ (f.dart y))
      (f.coe_monodromyGroupEquiv_apply (f.monodromyGroupEquiv.symm g))
    rw [MulEquiv.apply_symm_apply] at hc
    simpa [Equiv.permCongr_apply] using hc.symm.trans hg

private theorem iso_componentCount_eq {M N : PaperLib.RibbonGraph.{0}} (f : M.Iso N) :
    M.componentCount = N.componentCount := by
  rw [M.componentCount_def, N.componentCount_def]
  refine Fintype.card_congr (Equiv.ofBijective
    (Quotient.map f.dart fun x y h ↦
      Quotient.exact ((iso_componentOf_eq_iff f x y).mp (Quotient.sound h)))
    ⟨Quotient.ind₂ fun x y h ↦
      (iso_componentOf_eq_iff f x y).mpr (Quotient.sound (Quotient.exact h)),
      Quotient.ind fun y ↦ ⟨M.componentOf (f.dart.symm y),
        by change N.componentOf (f.dart (f.dart.symm y)) = N.componentOf y; simp⟩⟩)

namespace PreDiagram

/-- Active (positive-valency) inner vertices of `G`, defined as `G.rot`-cycles on `G.D`. -/
@[expose] def ActiveInnerVertex {n : ℕ} (G : PreDiagram n) : Type :=
  Quotient (Perm.SameCycle.setoid G.rot)

/-- Computable finiteness of `G.ActiveInnerVertex`. -/
instance instFintypeActiveInnerVertex {n : ℕ} (G : PreDiagram n) : Fintype G.ActiveInnerVertex :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Perm.SameCycle G.rot)))

/-- Computable decidable equality on `G.ActiveInnerVertex`. -/
instance instDecidableEqActiveInnerVertex {n : ℕ} (G : PreDiagram n) :
    DecidableEq G.ActiveInnerVertex :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Perm.SameCycle G.rot)))

/-- All inner vertices of `G`, combining active inner vertices and zero-valent isolated vertices. -/
@[expose] def InnerVertex {n : ℕ} (G : PreDiagram n) : Type :=
  G.ActiveInnerVertex ⊕ G.isolatedVertices

/-- Computable finiteness of `G.InnerVertex`. -/
instance instFintypeInnerVertex {n : ℕ} (G : PreDiagram n) : Fintype G.InnerVertex :=
  inferInstanceAs (Fintype (G.ActiveInnerVertex ⊕ G.isolatedVertices))

/-- Computable decidable equality on `G.InnerVertex`. -/
instance instDecidableEqInnerVertex {n : ℕ} (G : PreDiagram n) : DecidableEq G.InnerVertex :=
  inferInstanceAs (DecidableEq (G.ActiveInnerVertex ⊕ G.isolatedVertices))

/-- Valency (degree) of an inner vertex of `G`, counting incident half-edges (`0` on isolated). -/
def valency {n : ℕ} (G : PreDiagram n) : G.InnerVertex → ℕ
  | Sum.inl v =>
    Quotient.lift (fun d : G.D ↦ (G.rot.permOrbit d).card)
      (fun _ _ h ↦ congrArg Finset.card (Perm.permOrbit_eq_permOrbit_iff.mpr h)) v
  | Sum.inr _ => 0

@[simp] theorem valency_inl_mk {n : ℕ} (G : PreDiagram n) (d : G.D) :
    G.valency (Sum.inl (Quotient.mk (Perm.SameCycle.setoid G.rot) d)) =
      (G.rot.permOrbit d).card := by rfl
@[simp] theorem valency_inr {n : ℕ} (G : PreDiagram n) (v₀ : G.isolatedVertices) :
    G.valency (Sum.inr v₀) = 0 := by rfl
theorem one_le_valency_inl {n : ℕ} (G : PreDiagram n) (v : G.ActiveInnerVertex) :
    1 ≤ G.valency (Sum.inl v) := by
  induction v using Quotient.inductionOn with
  | _ d => exact Finset.card_pos.mpr (G.rot.permOrbit_nonempty d)

/-- An interior dart `d` belongs to an inner edge when its opposite dart is also interior. -/
def IsInnerDart {n : ℕ} (G : PreDiagram n) (d : G.D) : Prop := (G.edgeRev (Sum.inr d)).isRight

/-- Decidability of `PreDiagram.IsInnerDart`. -/
instance instDecidablePredIsInnerDart {n : ℕ} (G : PreDiagram n) : DecidablePred G.IsInnerDart :=
  fun d ↦ inferInstanceAs (Decidable ((G.edgeRev (Sum.inr d)).isRight = true))

@[simp] theorem isInnerDart_iff {n : ℕ} (G : PreDiagram n) (d : G.D) :
    G.IsInnerDart d ↔ ∃ d' : G.D, G.edgeRev (Sum.inr d) = Sum.inr d' := Sum.isRight_iff
theorem not_isInnerDart_iff {n : ℕ} (G : PreDiagram n) (d : G.D) :
    ¬ G.IsInnerDart d ↔ ∃ k : Fin (2 * n), G.edgeRev (Sum.inr d) = Sum.inl k := by
  rw [isInnerDart_iff]; rcases G.edgeRev (Sum.inr d) with k | d' <;> simp

/-- An interior dart `d` belongs to a self-loop when its opposite dart lies in the same `G.rot`
cycle. -/
def IsLoopDart {n : ℕ} (G : PreDiagram n) (d : G.D) : Prop :=
  ∃ d' : G.D, G.edgeRev (Sum.inr d) = Sum.inr d' ∧ G.rot.SameCycle d d'

@[simp] theorem isLoopDart_iff {n : ℕ} (G : PreDiagram n) (d : G.D) :
    G.IsLoopDart d ↔ ∃ d' : G.D, G.edgeRev (Sum.inr d) = Sum.inr d' ∧ G.rot.SameCycle d d' := by
  rfl

/-- An interior dart `d` belongs to a non-loop inner edge when its opposite dart lies in a
distinct `G.rot` cycle. -/
def IsNonLoopInnerDart {n : ℕ} (G : PreDiagram n) (d : G.D) : Prop :=
  ∃ d' : G.D, G.edgeRev (Sum.inr d) = Sum.inr d' ∧ ¬ G.rot.SameCycle d d'

@[simp] theorem isNonLoopInnerDart_iff {n : ℕ} (G : PreDiagram n) (d : G.D) :
    G.IsNonLoopInnerDart d ↔
      ∃ d' : G.D, G.edgeRev (Sum.inr d) = Sum.inr d' ∧ ¬ G.rot.SameCycle d d' := by rfl

/-- An edge of `G.innerRibbonGraph` is an outer edge if at least one endpoint is `Sum.inl k`. -/
def IsOuterEdge {n : ℕ} (G : PreDiagram n) (e : G.innerRibbonGraph.Edge) : Prop :=
  ∃ k : Fin (2 * n), G.innerRibbonGraph.edgeOf (Sum.inl k) = e

theorem isOuterEdge_iff {n : ℕ} (G : PreDiagram n) (e : G.innerRibbonGraph.Edge) :
    G.IsOuterEdge e ↔ ∃ k : Fin (2 * n), G.innerRibbonGraph.edgeOf (Sum.inl k) = e := by rfl
@[simp] theorem isOuterEdge_edgeOf_inl {n : ℕ} (G : PreDiagram n) (k : Fin (2 * n)) :
    G.IsOuterEdge (G.innerRibbonGraph.edgeOf (Sum.inl k)) := ⟨k, rfl⟩
@[simp] theorem isOuterEdge_edgeOf_inr_iff {n : ℕ} (G : PreDiagram n) (d : G.D) :
    G.IsOuterEdge (G.innerRibbonGraph.edgeOf (Sum.inr d)) ↔ ¬ G.IsInnerDart d := by
  rw [isOuterEdge_iff, not_isInnerDart_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · exact (G.innerRibbonGraph.edgeOf_eq_edgeOf_iff.mp hk).elim (fun h ↦ by cases h) Eq.symm
  · rw [← hk]; exact G.innerRibbonGraph.edgeOf_edgeRev (Sum.inr d)

/-- Partition of `Fin (2 * n)` induced by the connected components of `G.innerRibbonGraph`. -/
noncomputable def boundaryPartition {n : ℕ} (G : PreDiagram n) :
    Finpartition (Finset.univ : Finset (Fin (2 * n))) :=
  let r := Setoid.ker fun k : Fin (2 * n) ↦ G.innerRibbonGraph.componentOf (Sum.inl k)
  @Finpartition.ofSetoid (Fin (2 * n)) inferInstance inferInstance r (Classical.decRel r.r)

@[simp] theorem mem_part_boundaryPartition_iff {n : ℕ} (G : PreDiagram n) {k₁ k₂ : Fin (2 * n)} :
    k₁ ∈ G.boundaryPartition.part k₂ ↔
      G.innerRibbonGraph.componentOf (Sum.inl k₁) =
        G.innerRibbonGraph.componentOf (Sum.inl k₂) := by
  classical rw [boundaryPartition, Finpartition.mem_part_ofSetoid_iff_rel]; exact eq_comm

theorem Iso.boundaryPartition_eq {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) :
    G₁.boundaryPartition = G₂.boundaryPartition :=
  Finpartition.ext_of_part fun k₂ _ ↦ Finset.ext fun k₁ ↦ by
    rw [mem_part_boundaryPartition_iff, mem_part_boundaryPartition_iff]
    exact iso_componentOf_eq_iff e.innerIso (Sum.inl k₁) (Sum.inl k₂)

/-- Induced bijection on active inner vertices from a pre-diagram isotopy. -/
def Iso.activeInnerVertexEquiv {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) :
    G₁.ActiveInnerVertex ≃ G₂.ActiveInnerVertex := by
  have hpow : ∀ (m : ℤ) (d : G₁.D),
      e.dartEquiv ((G₁.rot ^ m) d) = (G₂.rot ^ m) (e.dartEquiv d) := fun m ↦ by
    induction m using Int.induction_on with
    | zero => intro d; simp
    | succ m ih =>
      intro d; rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
        Perm.mul_apply, Perm.mul_apply, e.map_rot, ih]
    | pred m ih =>
      intro d; rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one,
        zpow_add, zpow_neg_one, Perm.mul_apply, Perm.mul_apply]
      exact G₂.rot.injective (by simpa [← e.map_rot] using ih d)
  have hsc : ∀ d₁ d₂ : G₁.D,
      G₁.rot.SameCycle d₁ d₂ ↔ G₂.rot.SameCycle (e.dartEquiv d₁) (e.dartEquiv d₂) :=
    fun d₁ d₂ ↦ ⟨fun ⟨m, hm⟩ ↦ ⟨m, by rw [← hpow, hm]⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, e.dartEquiv.injective (by rw [hpow, hm])⟩⟩
  exact
    { toFun := Quotient.map e.dartEquiv fun _ _ h ↦ (hsc _ _).mp h
      invFun := Quotient.map e.dartEquiv.symm fun x y (h : G₂.rot.SameCycle x y) ↦
        (hsc _ _).mpr (by simpa using h)
      left_inv := Quotient.ind fun d ↦ Quotient.sound (by simp)
      right_inv := Quotient.ind fun d ↦ Quotient.sound (by simp) }

theorem Iso.card_permOrbit_eq {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) (d : G₁.D) :
    (G₂.rot.permOrbit (e.dartEquiv d)).card = (G₁.rot.permOrbit d).card := by
  have hsc : ∀ x : G₁.D,
      G₁.rot.SameCycle d x ↔ G₂.rot.SameCycle (e.dartEquiv d) (e.dartEquiv x) := fun x ↦ by
    have hq := e.activeInnerVertexEquiv.apply_eq_iff_eq
      (x := Quotient.mk (Perm.SameCycle.setoid G₁.rot) d)
      (y := Quotient.mk (Perm.SameCycle.setoid G₁.rot) x)
    exact (Quotient.eq.symm.trans hq.symm).trans Quotient.eq
  have himg : G₂.rot.permOrbit (e.dartEquiv d) =
      (G₁.rot.permOrbit d).map e.dartEquiv.toEmbedding := by
    ext y; simp only [Perm.permOrbit_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun hy ↦ ⟨e.dartEquiv.symm y, (hsc _).mpr (by simpa using hy), by simp⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩; exact (hsc x).mp hx
  rw [himg, Finset.card_map]

theorem Iso.isInnerDart_iff {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) (d : G₁.D) :
    G₂.IsInnerDart (e.dartEquiv d) ↔ G₁.IsInnerDart d := by
  rw [PreDiagram.isInnerDart_iff, PreDiagram.isInnerDart_iff]
  have he := e.map_edgeRev (Sum.inr d)
  change ((Equiv.refl (Fin (2 * n))).sumCongr e.dartEquiv) (G₁.edgeRev (Sum.inr d)) =
    G₂.edgeRev (Sum.inr (e.dartEquiv d)) at he
  rw [← he]; rcases G₁.edgeRev (Sum.inr d) with k | d' <;> simp

end PreDiagram

namespace ChromaticDiagram

/-- Number of zero-valent isolated inner vertices in a chromatic diagram. -/
def isolatedVertexCount {n : ℕ} : ChromaticDiagram n → ℕ :=
  lift (fun G ↦ Fintype.card G.isolatedVertices) fun _ _ e ↦ Fintype.card_congr e.isolatedEquiv
@[simp] theorem isolatedVertexCount_mk {n : ℕ} (G : PreDiagram n) :
    (mk G).isolatedVertexCount = Fintype.card G.isolatedVertices := by rfl

/-- Number of closed vertexless circles in a chromatic diagram. -/
def circleCount {n : ℕ} : ChromaticDiagram n → ℕ :=
  lift (fun G ↦ Fintype.card G.circles) fun _ _ e ↦ Fintype.card_congr e.circleEquiv
@[simp] theorem circleCount_mk {n : ℕ} (G : PreDiagram n) :
    (mk G).circleCount = Fintype.card G.circles := by rfl

/-- Number of active (positive-valency) inner vertices in a chromatic diagram. -/
def activeInnerVertexCount {n : ℕ} : ChromaticDiagram n → ℕ :=
  lift (fun G ↦ Fintype.card G.ActiveInnerVertex) fun _ _ e ↦
    Fintype.card_congr e.activeInnerVertexEquiv
@[simp] theorem activeInnerVertexCount_mk {n : ℕ} (G : PreDiagram n) :
    (mk G).activeInnerVertexCount = Fintype.card G.ActiveInnerVertex := by rfl

/-- Total number of inner vertices (active plus isolated) in a chromatic diagram. -/
def innerVertexCount {n : ℕ} (G : ChromaticDiagram n) : ℕ :=
  G.activeInnerVertexCount + G.isolatedVertexCount
theorem innerVertexCount_def {n : ℕ} (G : ChromaticDiagram n) :
    G.innerVertexCount = G.activeInnerVertexCount + G.isolatedVertexCount := by rfl
@[simp] theorem innerVertexCount_mk {n : ℕ} (G : PreDiagram n) :
    (mk G).innerVertexCount = Fintype.card G.ActiveInnerVertex + Fintype.card G.isolatedVertices :=
  by rfl

/-- Number of interior darts belonging to inner edges in a chromatic diagram. -/
def innerDartCount {n : ℕ} : ChromaticDiagram n → ℕ :=
  lift (fun G ↦ (Finset.univ.filter G.IsInnerDart).card) fun G₁ G₂ e ↦ by
    have himg : Finset.univ.filter G₂.IsInnerDart =
        (Finset.univ.filter G₁.IsInnerDart).map e.dartEquiv.toEmbedding := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      refine ⟨fun hy ↦ ⟨e.dartEquiv.symm y, (e.isInnerDart_iff _).mp (by simpa using hy),
        by simp⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩; exact (e.isInnerDart_iff x).mpr hx
    rw [himg, Finset.card_map]
@[simp] theorem innerDartCount_mk {n : ℕ} (G : PreDiagram n) :
    (mk G).innerDartCount = (Finset.univ.filter G.IsInnerDart).card := by rfl

/-- The number of inner darts in any chromatic diagram is even. -/
theorem even_innerDartCount {n : ℕ} (G : ChromaticDiagram n) : Even G.innerDartCount := by
  induction G using ChromaticDiagram.ind with
  | h G =>
    have hrev2 : ∀ x : Fin (2 * n) ⊕ G.D, G.edgeRev (G.edgeRev x) = x :=
      G.innerRibbonGraph.edgeRev_apply_apply
    have hopp : ∀ d : {x : G.D // G.IsInnerDart x},
        ∃ d' : {x : G.D // G.IsInnerDart x}, G.edgeRev (Sum.inr d.1) = Sum.inr d'.1 := fun d ↦ by
      obtain ⟨d', hd'⟩ := (G.isInnerDart_iff d.1).mp d.2
      exact ⟨⟨d', (G.isInnerDart_iff d').mpr ⟨d.1, hd' ▸ hrev2 (Sum.inr d.1)⟩⟩, hd'⟩
    let revFun : {x : G.D // G.IsInnerDart x} → {x : G.D // G.IsInnerDart x} :=
      fun d ↦ (hopp d).choose
    have hspec : ∀ d, G.edgeRev (Sum.inr d.1) = Sum.inr (revFun d).1 :=
      fun d ↦ (hopp d).choose_spec
    have hinv : Function.Involutive revFun := fun d ↦ Subtype.ext <| Sum.inr.inj <| by
      rw [← hspec (revFun d), ← hspec d, hrev2]
    let M : PaperLib.RibbonGraph.{0} :=
      { D := {x : G.D // G.IsInnerDart x}, fintypeD := inferInstance,
        decidableEqD := inferInstance, rot := 1, edgeRev := hinv.toPerm,
        isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr ⟨hinv, fun d h ↦
          G.innerRibbonGraph.edgeRev_ne (Sum.inr d.1)
            ((hspec d).trans (congrArg (Sum.inr ∘ Subtype.val) h))⟩ }
    rw [innerDartCount_mk, ← Fintype.card_subtype]; exact M.even_card_D

/-- Number of inner edges in a chromatic diagram (`innerDartCount / 2`). -/
def innerEdgeCount {n : ℕ} (G : ChromaticDiagram n) : ℕ := G.innerDartCount / 2
theorem innerEdgeCount_def {n : ℕ} (G : ChromaticDiagram n) :
    G.innerEdgeCount = G.innerDartCount / 2 := by rfl
theorem two_mul_innerEdgeCount {n : ℕ} (G : ChromaticDiagram n) :
    2 * G.innerEdgeCount = G.innerDartCount := by
  obtain ⟨k, hk⟩ := G.even_innerDartCount; rw [innerEdgeCount_def, hk]; omega
@[simp] theorem innerEdgeCount_eq_zero_iff {n : ℕ} (G : ChromaticDiagram n) :
    G.innerEdgeCount = 0 ↔ G.innerDartCount = 0 := by
  have h := G.two_mul_innerEdgeCount; omega

/-- Predicate that a chromatic diagram contains a 1-valent inner vertex (`rot d = d`). -/
def hasOneValentInnerVertex {n : ℕ} : ChromaticDiagram n → Prop :=
  lift (fun G ↦ ∃ d : G.D, G.rot d = d) fun G₁ G₂ e ↦ propext
    ⟨fun ⟨d, hd⟩ ↦ ⟨e.dartEquiv d, by rw [← e.map_rot, hd]⟩,
      fun ⟨d, hd⟩ ↦ ⟨e.dartEquiv.symm d, e.dartEquiv.injective (by simp [e.map_rot, hd])⟩⟩
@[simp] theorem hasOneValentInnerVertex_mk {n : ℕ} (G : PreDiagram n) :
    (mk G).hasOneValentInnerVertex ↔ ∃ d : G.D, G.rot d = d := by rfl

/-- Noncrossing partition of `Fin (2 * n)` induced by the connected components of a diagram. -/
noncomputable def boundaryPartition {n : ℕ} :
    ChromaticDiagram n → Finpartition (Finset.univ : Finset (Fin (2 * n))) :=
  lift PreDiagram.boundaryPartition fun _ _ e ↦ e.boundaryPartition_eq
@[simp] theorem boundaryPartition_mk {n : ℕ} (G : PreDiagram n) :
    (mk G).boundaryPartition = G.boundaryPartition := by rfl

end ChromaticDiagram

private def verticalBoundaryRev (n : ℕ) : Perm (Fin (2 * n)) where
  toFun k := ⟨2 * n - 1 - k.val, by omega⟩
  invFun k := ⟨2 * n - 1 - k.val, by omega⟩
  left_inv k := by ext; simp; omega
  right_inv k := by ext; simp; omega

private theorem isPerfectMatching_verticalBoundaryRev (n : ℕ) :
    TauCeti.IsPerfectMatching ((verticalBoundaryRev n).sumCongr (1 : Perm PEmpty.{1})) := by
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨fun | Sum.inl k => ?_ | Sum.inr d => d.elim,
    fun | Sum.inl k, h => ?_ | Sum.inr d, _ => d.elim⟩
  · refine congrArg Sum.inl ?_; ext; simp [verticalBoundaryRev]; omega
  · have hv : 2 * n - 1 - k.val = k.val := congrArg Fin.val (Sum.inl.inj h); omega

private theorem finRotate_pow_zero :
    ∀ {m : ℕ} (hm : 0 < m) (j : ℕ) (hj : j < m), (finRotate m ^ j) ⟨0, hm⟩ = ⟨j, hj⟩
  | _, _, 0, _ => rfl
  | _ + 1, hm, j + 1, hj => by
    rw [pow_succ', Perm.mul_apply, finRotate_pow_zero hm j (by omega)]
    exact finRotate_of_lt (by omega)

/-- The vertical-strand identity pre-diagram of order `n`, connecting `bottomPt n i` directly to
`topPt n i` with zero inner vertices and zero circles. -/
def PreDiagram.verticalIdentity (n : ℕ) : PreDiagram n where
  D := PEmpty
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := 1
  edgeRev := (verticalBoundaryRev n).sumCongr (1 : Perm PEmpty.{1})
  isPerfectMatching_edgeRev := isPerfectMatching_verticalBoundaryRev n
  isolatedVertices := PEmpty
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := PEmpty
  fintypeCircles := inferInstance
  decidableEqCircles := inferInstance
  isPlanar := by
    let M₀ : PaperLib.RibbonGraph.{0} :=
      { D := Fin (2 * n), fintypeD := inferInstance, decidableEqD := inferInstance,
        rot := (finRotate (2 * n))⁻¹, edgeRev := verticalBoundaryRev n,
        isPerfectMatching_edgeRev := TauCeti.isPerfectMatching_iff.mpr
          ⟨fun k ↦ by ext; simp [verticalBoundaryRev]; omega,
            fun k h ↦ by have hv : 2 * n - 1 - k.val = k.val := congrArg Fin.val h; omega⟩ }
    let iso : (augRibbonGraphAux n PEmpty.{1} 1
        ((verticalBoundaryRev n).sumCongr (1 : Perm PEmpty.{1}))
        (isPerfectMatching_verticalBoundaryRev n)).Iso M₀ :=
      { dart := Equiv.sumEmpty (Fin (2 * n)) PEmpty.{1}
        map_rot := fun | Sum.inl _ => rfl | Sum.inr d => d.elim
        map_edgeRev := fun | Sum.inl _ => rfl | Sum.inr d => d.elim }
    rw [iso.eulerChar_eq, iso_componentCount_eq iso]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hempty : IsEmpty M₀.D := by change IsEmpty (Fin 0); infer_instance
      have hV : M₀.vertexCount = 0 := @Fintype.card_eq_zero _ _ ⟨Quotient.ind hempty.elim⟩
      have hE : M₀.edgeCount = 0 := @Fintype.card_eq_zero _ _ ⟨Quotient.ind hempty.elim⟩
      have hF : M₀.faceCount = 0 := @Fintype.card_eq_zero _ _ ⟨Quotient.ind hempty.elim⟩
      have hC : M₀.componentCount = 0 := by
        rw [M₀.componentCount_def]; exact @Fintype.card_eq_zero _ _ ⟨Quotient.ind hempty.elim⟩
      rw [M₀.eulerChar_def, hV, hE, hF, hC]; rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 0 < 2 * (m + 1) := by omega
      have hsc0 : ∀ k : Fin (2 * (m + 1)), M₀.rot.SameCycle ⟨0, hm⟩ k := fun k ↦
        ⟨-(k.val : ℤ), by
          change (((finRotate (2 * (m + 1)))⁻¹ ^ (-(k.val : ℤ))) ⟨0, hm⟩) = k
          rw [inv_zpow, zpow_neg, inv_inv, zpow_natCast]
          exact finRotate_pow_zero hm k.val k.isLt⟩
      have hV : M₀.vertexCount = 1 := by
        rw [M₀.vertexCount_def, Fintype.card_eq_one_iff]
        exact ⟨M₀.vertexOf ⟨0, hm⟩, fun v ↦ by
          obtain ⟨k, rfl⟩ := M₀.vertexOf_surjective v
          exact (M₀.vertexOf_eq_vertexOf_iff.mpr (hsc0 k)).symm⟩
      have hE : M₀.edgeCount = m + 1 := by
        have h2 := M₀.two_mul_edgeCount
        change 2 * M₀.edgeCount = Fintype.card (Fin (2 * (m + 1))) at h2
        rw [Fintype.card_fin] at h2; omega
      have hC : M₀.componentCount = 1 := by
        rw [← M₀.isConnected_iff_componentCount_eq_one, M₀.isConnected_iff]
        refine ⟨⟨⟨0, hm⟩⟩, ⟨fun x y ↦ ?_⟩⟩
        obtain ⟨a, ha⟩ := (hsc0 x).symm.trans (hsc0 y)
        exact ⟨⟨M₀.rot ^ a, Subgroup.zpow_mem _ M₀.rot_mem_monodromyGroup a⟩, ha⟩
      have hfp_val : ∀ k : Fin (2 * (m + 1)),
          (M₀.facePerm k).val = if k.val = 0 then 0 else 2 * (m + 1) - k.val := fun k ↦ by
        have hf : M₀.facePerm k = finRotate (2 * (m + 1)) (verticalBoundaryRev (m + 1) k) := by
          rw [M₀.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
          change ((finRotate _)⁻¹)⁻¹ (verticalBoundaryRev (m + 1) k) = _; rw [inv_inv]
        rw [hf]
        have hval : (verticalBoundaryRev (m + 1) k).val = 2 * m + 1 - k.val := by
          simp [verticalBoundaryRev]; omega
        change (finRotate ((2 * m + 1).succ) (verticalBoundaryRev (m + 1) k)).val = _
        rw [coe_finRotate]; split_ifs with hlast hk0
        · rfl
        · exfalso; have hl := congrArg Fin.val hlast; simp [hval] at hl; omega
        · exfalso; apply hlast; ext; simp [hval]; omega
        · simp [hval]; omega
      have hfp_inv : ∀ k : Fin (2 * (m + 1)), M₀.facePerm (M₀.facePerm k) = k := fun k ↦ by
        ext; rw [hfp_val, hfp_val]; split_ifs <;> omega
      have hfp_sc : ∀ x y : Fin (2 * (m + 1)),
          M₀.facePerm.SameCycle x y ↔ y = x ∨ y = M₀.facePerm x := fun x y ↦ by
        have hpow : ∀ a : ℤ,
            (M₀.facePerm ^ a) x = x ∨ (M₀.facePerm ^ a) x = M₀.facePerm x := fun a ↦ by
          induction a using Int.induction_on with
          | zero => exact Or.inl rfl
          | succ a ih =>
            rw [add_comm (a : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
            exact ih.elim (fun h ↦ Or.inr (congrArg M₀.facePerm h))
              (fun h ↦ Or.inl ((congrArg M₀.facePerm h).trans (hfp_inv x)))
          | pred a ih =>
            rw [sub_eq_add_neg, add_comm (-a : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
            have hinv_eq : M₀.facePerm⁻¹ = M₀.facePerm := Perm.ext fun z ↦
              M₀.facePerm.injective ((M₀.facePerm.apply_symm_apply z).trans (hfp_inv z).symm)
            rw [hinv_eq]
            exact ih.elim (fun h ↦ Or.inr (congrArg M₀.facePerm h))
              (fun h ↦ Or.inl ((congrArg M₀.facePerm h).trans (hfp_inv x)))
        refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ hpow a, fun h ↦ ?_⟩
        rcases h with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp⟩
      let faceRep : Fin (m + 2) → M₀.Face := fun j ↦ M₀.faceOf ⟨j.val, by omega⟩
      have hbij : Function.Bijective faceRep := by
        refine ⟨fun i j hij ↦ ?_, fun f ↦ ?_⟩
        · rcases (hfp_sc _ _).mp (M₀.faceOf_eq_faceOf_iff.mp hij) with h | h
          · ext; exact (congrArg Fin.val h).symm
          · have hv := (congrArg Fin.val h).trans (hfp_val ⟨i.val, by omega⟩)
            dsimp only at hv; split_ifs at hv <;> (ext; omega)
        · obtain ⟨k, rfl⟩ := M₀.faceOf_surjective f
          by_cases hle : k.val ≤ m + 1
          · exact ⟨⟨k.val, by omega⟩, rfl⟩
          · refine ⟨⟨2 * (m + 1) - k.val, by omega⟩, ?_⟩
            have hfk : M₀.facePerm k = ⟨2 * (m + 1) - k.val, by omega⟩ := by
              ext; rw [hfp_val]; dsimp only; split_ifs <;> omega
            exact (congrArg M₀.faceOf hfk).symm.trans (M₀.faceOf_facePerm k)
      have hF : M₀.faceCount = m + 2 := by
        rw [M₀.faceCount_def, ← Fintype.card_fin (m + 2)]
        exact (Fintype.card_congr (Equiv.ofBijective faceRep hbij)).symm
      rw [M₀.eulerChar_def, hV, hE, hF, hC]; omega

@[simp] theorem PreDiagram.verticalIdentity_edgeRev_bottomPt (n : ℕ) (i : Fin n) :
    (PreDiagram.verticalIdentity n).edgeRev (Sum.inl (bottomPt n i)) = Sum.inl (topPt n i) := by
  rfl
@[simp] theorem PreDiagram.verticalIdentity_edgeRev_topPt (n : ℕ) (i : Fin n) :
    (PreDiagram.verticalIdentity n).edgeRev (Sum.inl (topPt n i)) = Sum.inl (bottomPt n i) := by
  change Sum.inl (verticalBoundaryRev n (topPt n i)) = Sum.inl (bottomPt n i)
  congr 1; ext; have hi := i.isLt; simp [verticalBoundaryRev]; omega

/-- Isotopy class of the vertical-strand identity diagram in `ChromaticDiagram n`. -/
def ChromaticDiagram.verticalIdentity (n : ℕ) : ChromaticDiagram n :=
  ChromaticDiagram.mk (PreDiagram.verticalIdentity n)
theorem ChromaticDiagram.verticalIdentity_def (n : ℕ) :
    ChromaticDiagram.verticalIdentity n = ChromaticDiagram.mk (PreDiagram.verticalIdentity n) :=
  by rfl

/-- Adjoining one zero-valent isolated inner vertex to a pre-diagram. -/
@[expose] def PreDiagram.addIsolatedVertex {n : ℕ} (G : PreDiagram n) : PreDiagram n where
  D := G.D
  fintypeD := G.fintypeD
  decidableEqD := G.decidableEqD
  rot := G.rot
  edgeRev := G.edgeRev
  isPerfectMatching_edgeRev := G.isPerfectMatching_edgeRev
  isolatedVertices := G.isolatedVertices ⊕ Unit
  fintypeIsolated := inferInstance
  decidableEqIsolated := inferInstance
  circles := G.circles
  fintypeCircles := G.fintypeCircles
  decidableEqCircles := G.decidableEqCircles
  isPlanar := G.isPlanar

/-- Adjoining one zero-valent isolated inner vertex to a chromatic diagram. -/
def ChromaticDiagram.addIsolatedVertex {n : ℕ} : ChromaticDiagram n → ChromaticDiagram n :=
  ChromaticDiagram.lift (fun G ↦ ChromaticDiagram.mk G.addIsolatedVertex) fun _ _ e ↦
    ChromaticDiagram.sound ⟨e.dartEquiv, e.isolatedEquiv.sumCongr (Equiv.refl Unit),
      e.circleEquiv, e.map_rot, e.map_edgeRev⟩
@[simp] theorem ChromaticDiagram.addIsolatedVertex_mk {n : ℕ} (G : PreDiagram n) :
    (ChromaticDiagram.mk G).addIsolatedVertex = ChromaticDiagram.mk G.addIsolatedVertex := by rfl
@[simp] theorem ChromaticDiagram.isolatedVertexCount_addIsolatedVertex {n : ℕ}
    (G : ChromaticDiagram n) :
    G.addIsolatedVertex.isolatedVertexCount = G.isolatedVertexCount + 1 := by
  induction G using ChromaticDiagram.ind with
  | h G => simp [PreDiagram.addIsolatedVertex, Fintype.card_sum]

/-- For every order `n`, the set $\mathcal{G}_n$ of chromatic diagrams is infinite, witnessed by
iterated addition of zero-valent isolated inner vertices. -/
instance instInfiniteChromaticDiagram (n : ℕ) : Infinite (ChromaticDiagram n) := by
  refine Infinite.of_injective
    (fun m : ℕ ↦ ChromaticDiagram.addIsolatedVertex^[m] (ChromaticDiagram.verticalIdentity n))
    fun m₁ m₂ hm ↦ ?_
  have hcount : ∀ m : ℕ,
      (ChromaticDiagram.addIsolatedVertex^[m]
        (ChromaticDiagram.verticalIdentity n)).isolatedVertexCount = m := fun m ↦ by
    induction m with
    | zero => simp [ChromaticDiagram.verticalIdentity_def, PreDiagram.verticalIdentity]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ChromaticDiagram.isolatedVertexCount_addIsolatedVertex, ih]
  simpa [hcount] using congrArg ChromaticDiagram.isolatedVertexCount hm

/-! ### 6. Literal `HasNoInnerEdges` vs. Basis Predicate `IsBasisDiagram` and $B_n$ -/

/-- Literal no-inner-edges predicate on `ChromaticDiagram n` (`innerEdgeCount = 0`). -/
def ChromaticDiagram.HasNoInnerEdges {n : ℕ} (G : ChromaticDiagram n) : Prop :=
  G.innerEdgeCount = 0
theorem ChromaticDiagram.hasNoInnerEdges_def {n : ℕ} (G : ChromaticDiagram n) :
    G.HasNoInnerEdges = (G.innerEdgeCount = 0) := by rfl
@[simp] theorem ChromaticDiagram.hasNoInnerEdges_iff {n : ℕ} (G : ChromaticDiagram n) :
    G.HasNoInnerEdges ↔ G.innerEdgeCount = 0 := by rfl
theorem ChromaticDiagram.hasNoInnerEdges_mk_iff {n : ℕ} (G : PreDiagram n) :
    (ChromaticDiagram.mk G).HasNoInnerEdges ↔
      ∀ d : G.D, ∃ k : Fin (2 * n), G.edgeRev (Sum.inr d) = Sum.inl k := by
  simp only [hasNoInnerEdges_iff, innerEdgeCount_eq_zero_iff, innerDartCount_mk,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left,
    PreDiagram.not_isInnerDart_iff]

/-- Concrete basis predicate on `PreDiagram n`: no inner edges, no isolated inner vertices, no
circles, and every active inner vertex has valency at least `3`. -/
def PreDiagram.IsBasisPreDiagram {n : ℕ} (G : PreDiagram n) : Prop :=
  (∀ d : G.D, ¬ G.IsInnerDart d) ∧ IsEmpty G.isolatedVertices ∧ IsEmpty G.circles ∧
    ∀ d : G.D, 3 ≤ (G.rot.permOrbit d).card
theorem PreDiagram.isBasisPreDiagram_iff {n : ℕ} (G : PreDiagram n) :
    G.IsBasisPreDiagram ↔ (∀ d : G.D, ¬ G.IsInnerDart d) ∧ IsEmpty G.isolatedVertices ∧
      IsEmpty G.circles ∧ ∀ d : G.D, 3 ≤ (G.rot.permOrbit d).card := by rfl

theorem PreDiagram.Iso.isBasisPreDiagram_iff {n : ℕ} {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) :
    G₁.IsBasisPreDiagram ↔ G₂.IsBasisPreDiagram := by
  refine ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨fun d ↦ ?_, e.isolatedEquiv.symm.isEmpty,
      e.circleEquiv.symm.isEmpty, fun d ↦ ?_⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨fun d ↦ ?_, e.isolatedEquiv.isEmpty,
      e.circleEquiv.isEmpty, fun d ↦ ?_⟩⟩
  · simpa using (e.isInnerDart_iff (e.dartEquiv.symm d)).not.mpr (h₁ _)
  · have hc := e.card_permOrbit_eq (e.dartEquiv.symm d)
    have h4 := h₄ (e.dartEquiv.symm d); simp only [Equiv.apply_symm_apply] at hc; omega
  · exact (e.isInnerDart_iff d).not.mp (h₁ (e.dartEquiv d))
  · have hc := e.card_permOrbit_eq d; have h4 := h₄ (e.dartEquiv d); omega

/-- Repaired chromatic basis predicate on `ChromaticDiagram n`: no inner edges, zero isolated
inner vertices, zero circles, and every active inner vertex has valency at least `3`. -/
def ChromaticDiagram.IsBasisDiagram {n : ℕ} : ChromaticDiagram n → Prop :=
  ChromaticDiagram.lift PreDiagram.IsBasisPreDiagram fun _ _ e ↦ propext e.isBasisPreDiagram_iff
@[simp] theorem ChromaticDiagram.isBasisDiagram_mk_iff {n : ℕ} (G : PreDiagram n) :
    (ChromaticDiagram.mk G).IsBasisDiagram ↔ G.IsBasisPreDiagram := by rfl

theorem ChromaticDiagram.IsBasisDiagram.hasNoInnerEdges {n : ℕ} {G : ChromaticDiagram n}
    (hG : G.IsBasisDiagram) : G.HasNoInnerEdges := by
  induction G using ChromaticDiagram.ind with
  | h G =>
    rw [ChromaticDiagram.hasNoInnerEdges_mk_iff]
    exact fun d ↦ (G.not_isInnerDart_iff d).mp (hG.1 d)

theorem ChromaticDiagram.IsBasisDiagram.isolatedVertexCount_eq_zero {n : ℕ}
    {G : ChromaticDiagram n} (hG : G.IsBasisDiagram) : G.isolatedVertexCount = 0 := by
  induction G using ChromaticDiagram.ind with | h G => exact @Fintype.card_eq_zero _ _ hG.2.1

theorem ChromaticDiagram.IsBasisDiagram.circleCount_eq_zero {n : ℕ}
    {G : ChromaticDiagram n} (hG : G.IsBasisDiagram) : G.circleCount = 0 := by
  induction G using ChromaticDiagram.ind with | h G => exact @Fintype.card_eq_zero _ _ hG.2.2.1

theorem ChromaticDiagram.IsBasisDiagram.not_hasOneValentInnerVertex {n : ℕ}
    {G : ChromaticDiagram n} (hG : G.IsBasisDiagram) : ¬ G.hasOneValentInnerVertex := by
  induction G using ChromaticDiagram.ind with
  | h G =>
    rintro ⟨d, hd⟩; have h3 := hG.2.2.2 d
    have hpow : ∀ m : ℤ, (G.rot ^ m) d = d := fun m ↦ by
      induction m using Int.induction_on with
      | zero => rfl
      | succ m ih => rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih, hd]
      | pred m ih =>
        rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, ih]
        exact G.rot.injective (by simp [hd])
    have horb : G.rot.permOrbit d = {d} := by
      ext x; simp only [Perm.permOrbit_def, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨m, hm⟩ ↦ hm.symm.trans (hpow m), fun hx ↦ hx ▸ Perm.SameCycle.refl _ _⟩
    rw [horb, Finset.card_singleton] at h3; omega

/-- The chromatic basis carrier $B_n \subset \mathcal{G}_n$. -/
@[expose] def ChromaticBasisDiagram (n : ℕ) : Type 1 :=
  {G : ChromaticDiagram n // G.IsBasisDiagram}

@[simp] theorem PreDiagram.isBasisPreDiagram_verticalIdentity (n : ℕ) :
    (PreDiagram.verticalIdentity n).IsBasisPreDiagram :=
  ⟨fun d ↦ d.elim, inferInstanceAs (IsEmpty PEmpty), inferInstanceAs (IsEmpty PEmpty),
    fun d ↦ d.elim⟩
@[simp] theorem ChromaticDiagram.isBasisDiagram_verticalIdentity (n : ℕ) :
    (ChromaticDiagram.verticalIdentity n).IsBasisDiagram :=
  PreDiagram.isBasisPreDiagram_verticalIdentity n

/-- The vertical-strand identity element in $B_n$. -/
def ChromaticBasisDiagram.verticalIdentity (n : ℕ) : ChromaticBasisDiagram n :=
  ⟨ChromaticDiagram.verticalIdentity n, ChromaticDiagram.isBasisDiagram_verticalIdentity n⟩

/-- The chromatic basis carrier $B_n$ is nonempty for every `n`. -/
instance instNonemptyChromaticBasisDiagram (n : ℕ) : Nonempty (ChromaticBasisDiagram n) :=
  ⟨ChromaticBasisDiagram.verticalIdentity n⟩

end Papers.arxiv_2401_06095
