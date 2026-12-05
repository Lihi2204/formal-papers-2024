module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Corbyn, Lukas Heidemann, Nick Hu,
   Chiara Sarti, Calin Tataru, Jamie Vicary, "homotopy.io: a proof assistant for
   finitely-presented globular $n$-categories", arXiv:2402.13179 (v1),
   https://arxiv.org/abs/2402.13179. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.Scalar
public import PaperLib.CategoryTheory.OmegaCategory.Defs
public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Globular $n$-Diagrams, Zigzag Rewrites, View Control, Collapse, and Eckmann–Hilton

This module formalizes the core algebraic data structures, workspace view-control invariants,
Eckmann–Hilton scalar argument, and graph-collapse equivalence of Sections 1–4 and Subsection 5.1
(`\label{sec:introduction}`, `\label{sec:usingtool}`, `\label{sec:example}`,
`\label{sec:datastructures}`, `\label{subsec:collapse}`) of `arXiv:2402.13179v1`
(*homotopy.io: a proof assistant for finitely-presented globular $n$-categories*):

1. **Globular Boundary Invariant (`\label{sec:introduction}`)**:
   - `IsGlobularPair` and `isGlobularPair_of_isStreetTwoCat`: the globularity law
     `src₀ (src₁ x) = src₀ (tgt₁ x)` and `tgt₀ (src₁ x) = tgt₀ (tgt₁ x)` for higher cells,
     connected to `CategoryTheory.IsStreetTwoCat`.
2. **Workspace View Control (`\label{sec:usingtool}`)**:
   - `SliceStep` and `ViewControl n`: the view-control state corresponding to the regular
     expression $\bigstar (\mathsf{S} \mid \mathsf{T} \mid \mathsf{R} i \mid \mathsf{S} i)^k
     \mathsf{V}^d \mathsf{P}^{n - k - d}$ with $k + d \le n$ and $d \le 4$.
   - `ViewControl.buttonCount_eq`: the view-control bar always contains $n + 1$ buttons.
   - `ViewControl.resetStar`, `ViewControl.resetPrefix`, `ViewControl.clickV`, and
     `ViewControl.clickP`: view-control transitions preserving the dimension invariants.
3. **Eckmann–Hilton Argument on Scalars (`\label{sec:example}`, `\label{fig:ehsignature}`,
   `\label{fig:ehproof1}`, `\label{fig:ehproof2}`)**:
   - `scalarHorizComp`, `scalarHorizComp_eq_end_mul`, `eckmann_hilton_contraction_left`,
     `eckmann_hilton_contraction_right`, `eckmann_hilton_expansion_left`,
     `eckmann_hilton_expansion_right`, and `eckmann_hilton_scalar_comm`: coincidence and
     commutativity of vertical and horizontal composites of scalars
     $\alpha, \beta : \mathbb{1}_{\mathcal{C}} \longrightarrow \mathbb{1}_{\mathcal{C}}$ in any
     monoidal category $\mathcal{C}$.
4. **Core Zigzag Data Structures (`\label{sec:datastructures}`, `\label{fig:core-data-types}`)**:
   - `Frame`, `Generator`, `Rewrite`, `Cone`, `Cospan`, and `Diagram`: the inductive representation
     of globular $n$-diagrams and sparse cone rewrites.
   - `Diagram.height`, `Diagram.numRegularSlices`, `Cone.applyForward`, `Cone.applyBackward`,
     `Diagram.applyRewriteForward`, `Diagram.applyRewriteBackward`,
     `Diagram.applyRewriteForward_append`, `Diagram.applyRewriteBackward_append`,
     `Diagram.regularSlice`, `Diagram.singularSlice`, `Diagram.sourceSlice`, `Diagram.targetSlice`,
     and `monoidMulDiagram`.
5. **Topological Collapse Equivalence (`\label{subsec:collapse}`)**:
   - `ExplodedGraph`, `ExplodedGraph.FramingData`, `ExplodedGraph.CollapseAdj`,
     `ExplodedGraph.CollapseEquiv`, `ExplodedGraph.collapseSetoid`,
     `ExplodedGraph.CollapseQuotient`, `ExplodedGraph.framingData_eq_of_collapseEquiv`, and the
     positive/negative separation benchmark `twoWireExplodedGraph`.

## Main declarations

- `Papers.«arxiv-2402.13179».IsGlobularPair`,
  `Papers.«arxiv-2402.13179».isGlobularPair_of_isStreetTwoCat`
- `Papers.«arxiv-2402.13179».SliceStep`,
  `Papers.«arxiv-2402.13179».ViewControl`,
  `Papers.«arxiv-2402.13179».ViewControl.buttonCount_eq`,
  `Papers.«arxiv-2402.13179».ViewControl.resetStar`,
  `Papers.«arxiv-2402.13179».ViewControl.resetPrefix`,
  `Papers.«arxiv-2402.13179».ViewControl.clickV`,
  `Papers.«arxiv-2402.13179».ViewControl.clickP`
- `Papers.«arxiv-2402.13179».scalarHorizComp`,
  `Papers.«arxiv-2402.13179».scalarHorizComp_eq_end_mul`,
  `Papers.«arxiv-2402.13179».eckmann_hilton_contraction_left`,
  `Papers.«arxiv-2402.13179».eckmann_hilton_expansion_right`,
  `Papers.«arxiv-2402.13179».eckmann_hilton_scalar_comm`
- `Papers.«arxiv-2402.13179».Frame`,
  `Papers.«arxiv-2402.13179».Generator`,
  `Papers.«arxiv-2402.13179».Rewrite`,
  `Papers.«arxiv-2402.13179».Cone`,
  `Papers.«arxiv-2402.13179».Cospan`,
  `Papers.«arxiv-2402.13179».Diagram`,
  `Papers.«arxiv-2402.13179».Cone.applyBackward_applyForward`,
  `Papers.«arxiv-2402.13179».Diagram.applyRewriteForward_append`,
  `Papers.«arxiv-2402.13179».Diagram.applyRewriteBackward_append`,
  `Papers.«arxiv-2402.13179».monoidMulDiagram`
- `Papers.«arxiv-2402.13179».ExplodedGraph`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.FramingData`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.CollapseEquiv`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.collapseSetoid`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.collapseGraph`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.framingData_eq_of_collapseEquiv`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.collapseGraph_framingData`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.collapseGraph_collapseEquiv_iff`,
  `Papers.«arxiv-2402.13179».twoWireExplodedGraph`,
  `Papers.«arxiv-2402.13179».twoWireExplodedGraph_collapse_zero_one`,
  `Papers.«arxiv-2402.13179».twoWireExplodedGraph_not_collapse_zero_two`

## Source correspondence

- `\label{sec:introduction}` (`main.tex:93-117`):
  `Papers.«arxiv-2402.13179».IsGlobularPair`,
  `Papers.«arxiv-2402.13179».isGlobularPair_of_isStreetTwoCat`.
- `\label{sec:usingtool}` (`main.tex:198-218`):
  `Papers.«arxiv-2402.13179».SliceStep`,
  `Papers.«arxiv-2402.13179».ViewControl`,
  `Papers.«arxiv-2402.13179».ViewControl.buttonCount_eq`,
  `Papers.«arxiv-2402.13179».ViewControl.resetStar`,
  `Papers.«arxiv-2402.13179».ViewControl.resetPrefix`,
  `Papers.«arxiv-2402.13179».ViewControl.sliceDepth_resetPrefix`,
  `Papers.«arxiv-2402.13179».ViewControl.clickV`,
  `Papers.«arxiv-2402.13179».ViewControl.clickP`.
- `\label{sec:example}` (`main.tex:227-282`,
  `\label{fig:ehsignature}`, `\label{fig:ehproof1}`, `\label{fig:ehproof2}`):
  `Papers.«arxiv-2402.13179».scalarHorizComp`,
  `Papers.«arxiv-2402.13179».scalarHorizComp_eq_end_mul`,
  `Papers.«arxiv-2402.13179».eckmann_hilton_contraction_left`,
  `Papers.«arxiv-2402.13179».eckmann_hilton_contraction_right`,
  `Papers.«arxiv-2402.13179».eckmann_hilton_expansion_left`,
  `Papers.«arxiv-2402.13179».eckmann_hilton_expansion_right`,
  `Papers.«arxiv-2402.13179».eckmann_hilton_scalar_comm`.
- `\label{sec:datastructures}` (`main.tex:284-391`,
  `\label{fig:core-data-types}`, `\label{fig:cones}`):
  `Papers.«arxiv-2402.13179».Frame`,
  `Papers.«arxiv-2402.13179».Generator`,
  `Papers.«arxiv-2402.13179».Rewrite`,
  `Papers.«arxiv-2402.13179».Cone`,
  `Papers.«arxiv-2402.13179».Cospan`,
  `Papers.«arxiv-2402.13179».Diagram`,
  `Papers.«arxiv-2402.13179».Diagram.height`,
  `Papers.«arxiv-2402.13179».Diagram.numRegularSlices`,
  `Papers.«arxiv-2402.13179».Cone.applyForward`,
  `Papers.«arxiv-2402.13179».Cone.applyBackward`,
  `Papers.«arxiv-2402.13179».Cone.applyBackward_applyForward`,
  `Papers.«arxiv-2402.13179».Cone.applyForward_applyBackward`,
  `Papers.«arxiv-2402.13179».Diagram.applyRewriteForward`,
  `Papers.«arxiv-2402.13179».Diagram.applyRewriteBackward`,
  `Papers.«arxiv-2402.13179».Diagram.applyRewriteForward_append`,
  `Papers.«arxiv-2402.13179».Diagram.applyRewriteBackward_append`,
  `Papers.«arxiv-2402.13179».Diagram.regularSlice`,
  `Papers.«arxiv-2402.13179».Diagram.singularSlice`,
  `Papers.«arxiv-2402.13179».Diagram.sourceSlice`,
  `Papers.«arxiv-2402.13179».Diagram.targetSlice`,
  `Papers.«arxiv-2402.13179».monoidMulDiagram`.
- `\label{subsec:collapse}` (`main.tex:440-453`):
  `Papers.«arxiv-2402.13179».ExplodedGraph`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.FramingData`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.CollapseAdj`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.CollapseEquiv`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.collapseSetoid`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.collapseGraph`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.framingData_eq_of_collapseEquiv`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.collapseGraph_framingData`,
  `Papers.«arxiv-2402.13179».ExplodedGraph.collapseGraph_collapseEquiv_iff`,
  `Papers.«arxiv-2402.13179».twoWireExplodedGraph`,
  `Papers.«arxiv-2402.13179».twoWireExplodedGraph_collapse_zero_one`,
  `Papers.«arxiv-2402.13179».twoWireExplodedGraph_not_collapse_zero_two`.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2402_13179

open CategoryTheory MonoidalCategory

/-! ### 1. Globular Boundary Condition -/

section Globularity

/-- Two pairs of source and target maps `(src₀, tgt₀)` and `(src₁, tgt₁)` on a carrier `α` satisfy
the globularity condition if the source of the source equals the source of the target and the
target of the source equals the target of the target. -/
def IsGlobularPair {α : Type*} (src₀ tgt₀ src₁ tgt₁ : α → α) : Prop :=
  (∀ x : α, src₀ (src₁ x) = src₀ (tgt₁ x)) ∧ (∀ x : α, tgt₀ (src₁ x) = tgt₀ (tgt₁ x))

/-- Unfolding characterization of `IsGlobularPair`. -/
@[simp, grind =]
theorem isGlobularPair_iff {α : Type*} (src₀ tgt₀ src₁ tgt₁ : α → α) :
    IsGlobularPair src₀ tgt₀ src₁ tgt₁ ↔
      (∀ x : α, src₀ (src₁ x) = src₀ (tgt₁ x)) ∧ (∀ x : α, tgt₀ (src₁ x) = tgt₀ (tgt₁ x)) :=
  Iff.rfl

/-- Every single-sorted 2-category pair `CategoryTheory.IsStreetTwoCat D₀ D₁` satisfies the
globularity condition `IsGlobularPair D₀.src D₀.tgt D₁.src D₁.tgt`. -/
theorem isGlobularPair_of_isStreetTwoCat {α : Type*} {D₀ D₁ : StreetOneCat α}
    (h : IsStreetTwoCat D₀ D₁) :
    IsGlobularPair D₀.src D₀.tgt D₁.src D₁.tgt :=
  ⟨fun x ↦ (h.2.1 x).trans (h.2.2.2.2.2.1 x).symm,
   fun x ↦ (h.2.2.2.2.2.2.2.1 x).trans (h.2.2.2.1 x).symm⟩

end Globularity

/-! ### 2. Workspace View Control State -/

section ViewControl

/-- A slice navigation step in the workspace view-control grammar
$\bigstar (\mathsf{S} \mid \mathsf{T} \mid \mathsf{R} i \mid \mathsf{S} i)^k \mathsf{V}^d
\mathsf{P}^{n - k - d}$. -/
inductive SliceStep : Type
  /-- The source slice button $\mathsf{S}$. -/
  | source : SliceStep
  /-- The target slice button $\mathsf{T}$. -/
  | target : SliceStep
  /-- The $i$-th regular slice button $\mathsf{R} i$. -/
  | regular (i : ℕ) : SliceStep
  /-- The $i$-th singular slice button $\mathsf{S} i$. -/
  | singular (i : ℕ) : SliceStep
  deriving DecidableEq, Repr

/-- Default `Inhabited` instance on `SliceStep` selecting the source slice. -/
instance instInhabitedSliceStep : Inhabited SliceStep := ⟨.source⟩

/-- A valid view-control state for an $n$-dimensional workspace diagram, consisting of $k$ slice
navigation buttons, $d \le 4$ viewed dimensions ($\mathsf{V}^d$), and $n - k - d$ projected
dimensions ($\mathsf{P}^{n - k - d}$) satisfying $k + d \le n$. -/
@[ext]
structure ViewControl (n : ℕ) where
  /-- The sequence of $k$ slice selectors descending to an $(n - k)$-subdiagram. -/
  slices : List SliceStep
  /-- The rendering dimension $d$ ($\mathsf{V}^d$). -/
  viewDim : ℕ
  /-- The slice depth $k$ and rendering dimension $d$ satisfy $k + d \le n$. -/
  slice_add_view_le : slices.length + viewDim ≤ n
  /-- The rendering dimension $d$ satisfies $d \le 4$. -/
  viewDim_le_four : viewDim ≤ 4
  deriving DecidableEq, Repr

namespace ViewControl

variable {n : ℕ}

/-- The default top-level view control for an $n$-diagram with $k = 0$ and
$d = \min(n, 4)$. -/
def defaultView (n : ℕ) : ViewControl n where
  slices := []
  viewDim := min n 4
  slice_add_view_le := by simp
  viewDim_le_four := Nat.min_le_right n 4

/-- Default `Inhabited` instance on `ViewControl n` given by `defaultView n`. -/
instance instInhabitedViewControl : Inhabited (ViewControl n) := ⟨defaultView n⟩

/-- The slice depth $k$ of a view-control state. -/
def sliceDepth (v : ViewControl n) : ℕ := v.slices.length

/-- The dimension $n - k$ of the viewed subdiagram after $k$ slice steps. -/
def subdiagramDim (v : ViewControl n) : ℕ := n - v.slices.length

/-- The number $n - k - d$ of projected dimensions ($\mathsf{P}^{n - k - d}$). -/
def projDim (v : ViewControl n) : ℕ := n - v.slices.length - v.viewDim

/-- The total number of buttons displayed in the view-control bar:
$1$ ($\bigstar$) $+ k$ (slices) $+ d$ ($\mathsf{V}^d$) $+ (n - k - d)$
($\mathsf{P}^{n - k - d}$). -/
def buttonCount (v : ViewControl n) : ℕ :=
  1 + v.slices.length + v.viewDim + v.projDim

/-- The view-control bar of an $n$-diagram always consists of $n + 1$ buttons. -/
@[simp, grind =]
theorem buttonCount_eq (v : ViewControl n) : v.buttonCount = n + 1 := by
  have h := v.slice_add_view_le
  dsimp [buttonCount, projDim]
  omega

/-- The viewed dimension $d$ and projected dimension $n - k - d$ sum to the subdiagram dimension
$n - k$. -/
@[simp, grind =]
theorem viewDim_add_projDim (v : ViewControl n) :
    v.viewDim + v.projDim = v.subdiagramDim := by
  have h := v.slice_add_view_le
  dsimp [projDim, subdiagramDim]
  omega

/-- Clicking the $\bigstar$ button resets the slice list to `[]` ($k = 0$) while preserving the
viewed dimension $d$. -/
def resetStar (v : ViewControl n) : ViewControl n where
  slices := []
  viewDim := v.viewDim
  slice_add_view_le := by
    have h := v.slice_add_view_le
    simp only [List.length_nil]
    omega
  viewDim_le_four := v.viewDim_le_four

/-- Clicking the $\bigstar$ button sets `sliceDepth` to `0`. -/
@[simp, grind =]
theorem sliceDepth_resetStar (v : ViewControl n) : v.resetStar.sliceDepth = 0 := rfl

/-- Clicking the $m$-th slice button resets the slice list to its prefix of length $m$. -/
def resetPrefix (v : ViewControl n) (m : ℕ) : ViewControl n where
  slices := v.slices.take m
  viewDim := v.viewDim
  slice_add_view_le := by
    have h := v.slice_add_view_le
    simp only [List.length_take]
    omega
  viewDim_le_four := v.viewDim_le_four

/-- Clicking the $m$-th slice button sets `sliceDepth` to `min m v.sliceDepth`. -/
@[simp, grind =]
theorem sliceDepth_resetPrefix (v : ViewControl n) (m : ℕ) :
    (v.resetPrefix m).sliceDepth = min m v.sliceDepth :=
  List.length_take

/-- Clicking a $\mathsf{V}$ button decrements the rendering dimension $d$ by $1$, to a minimum of
$0$. -/
def clickV (v : ViewControl n) : ViewControl n where
  slices := v.slices
  viewDim := v.viewDim - 1
  slice_add_view_le := by
    have h := v.slice_add_view_le
    omega
  viewDim_le_four := by
    have h := v.viewDim_le_four
    omega

/-- Clicking a $\mathsf{V}$ button reduces `viewDim` to `v.viewDim - 1`. -/
@[simp, grind =]
theorem viewDim_clickV (v : ViewControl n) : v.clickV.viewDim = v.viewDim - 1 := rfl

/-- Clicking a $\mathsf{P}$ button increments the rendering dimension $d$ by $1$ when $d < 4$ and
$k + d < n$. -/
def clickP (v : ViewControl n) : ViewControl n where
  slices := v.slices
  viewDim := min 4 (min (n - v.slices.length) (v.viewDim + 1))
  slice_add_view_le := by
    have h := v.slice_add_view_le
    omega
  viewDim_le_four := Nat.min_le_left 4 _

/-- When $d < 4$ and $k + d < n$, clicking a $\mathsf{P}$ button increments `viewDim` by $1$. -/
@[simp]
theorem viewDim_clickP_of_lt (v : ViewControl n) (hd : v.viewDim < 4)
    (hn : v.slices.length + v.viewDim < n) :
    v.clickP.viewDim = v.viewDim + 1 := by
  dsimp [clickP]
  omega

end ViewControl
end ViewControl

/-! ### 3. Eckmann–Hilton Argument on Scalars -/

section EckmannHilton

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- The horizontal composite of two scalars $\alpha, \beta : \mathbb{1}_{\mathcal{C}}
\longrightarrow \mathbb{1}_{\mathcal{C}}$ in a monoidal category $\mathcal{C}$, placing $\alpha$
and $\beta$ side-by-side via tensor product conjugated by the left unitor of
$\mathbb{1}_{\mathcal{C}}$. -/
def scalarHorizComp (α β : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C :=
  (λ_ (𝟙_ C)).inv ≫ (α ⊗ₘ β) ≫ (λ_ (𝟙_ C)).hom

/-- Definitional unfolding of `scalarHorizComp α β`. -/
theorem scalarHorizComp_def (α β : 𝟙_ C ⟶ 𝟙_ C) :
    scalarHorizComp α β = (λ_ (𝟙_ C)).inv ≫ (α ⊗ₘ β) ≫ (λ_ (𝟙_ C)).hom := rfl

/-- Contraction step of the Eckmann–Hilton argument: the vertical composite $\alpha \gg \beta$
contracts to the horizontal composite `scalarHorizComp α β`. -/
theorem eckmann_hilton_contraction_left (α β : 𝟙_ C ⟶ 𝟙_ C) :
    α ≫ β = scalarHorizComp α β := by
  rw [scalarHorizComp_def, tensorHom_def, Category.assoc, leftUnitor_naturality,
    unitors_inv_equal, ← rightUnitor_inv_naturality_assoc, unitors_equal, Iso.inv_hom_id_assoc]

/-- Contraction with swapped vertical order: $\beta \gg \alpha$ also contracts to the horizontal
composite `scalarHorizComp α β`. -/
theorem eckmann_hilton_contraction_right (α β : 𝟙_ C ⟶ 𝟙_ C) :
    β ≫ α = scalarHorizComp α β := by
  rw [scalarHorizComp_def, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
    unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- Dual expansion step of the Eckmann–Hilton argument: the horizontal composite
`scalarHorizComp α β` expands to $\alpha \gg \beta$. -/
theorem eckmann_hilton_expansion_left (α β : 𝟙_ C ⟶ 𝟙_ C) :
    scalarHorizComp α β = α ≫ β :=
  (eckmann_hilton_contraction_left α β).symm

/-- Dual expansion to the opposite vertical order: `scalarHorizComp α β` expands to
$\beta \gg \alpha$. -/
theorem eckmann_hilton_expansion_right (α β : 𝟙_ C ⟶ 𝟙_ C) :
    scalarHorizComp α β = β ≫ α :=
  (eckmann_hilton_contraction_right α β).symm

/-- Bridge between `scalarHorizComp` and multiplication in the scalar endomorphism monoid
`CategoryTheory.End (𝟙_ C)`. -/
theorem scalarHorizComp_eq_end_mul (α β : 𝟙_ C ⟶ 𝟙_ C) :
    scalarHorizComp α β = (End.of β * End.of α).asHom :=
  eckmann_hilton_expansion_left α β

/-- The Eckmann–Hilton theorem for scalars in a monoidal category $\mathcal{C}$: any two scalars
$\alpha, \beta : \mathbb{1}_{\mathcal{C}} \longrightarrow \mathbb{1}_{\mathcal{C}}$ commute under
vertical composition by contracting $\alpha \gg \beta$ to `scalarHorizComp α β` and expanding to
$\beta \gg \alpha$. -/
theorem eckmann_hilton_scalar_comm (α β : 𝟙_ C ⟶ 𝟙_ C) :
    α ≫ β = β ≫ α := by
  calc
    α ≫ β = scalarHorizComp α β := eckmann_hilton_contraction_left α β
    _ = β ≫ α := eckmann_hilton_expansion_right α β

/-- Horizontal composition of scalars is commutative:
`scalarHorizComp α β = scalarHorizComp β α`. -/
theorem scalarHorizComp_comm (α β : 𝟙_ C ⟶ 𝟙_ C) :
    scalarHorizComp α β = scalarHorizComp β α := by
  rw [eckmann_hilton_expansion_left, eckmann_hilton_expansion_right]

end EckmannHilton

/-! ### 4. Core Zigzag Data Structures -/

section CoreDataStructures

/-- Frame label on a 0-rewrite encoding directionality in the ambient diagram space. -/
abbrev Frame : Type := ℤ

/-- An algebraic generator in a higher-categorical signature, storing its categorical `dimension`
and unique `id`. -/
@[ext]
structure Generator where
  /-- The categorical dimension of the generator. -/
  dimension : ℕ
  /-- The unique identifier of the generator in the signature. -/
  id : ℕ
  deriving DecidableEq, Repr, Inhabited

mutual

/-- Recursive rewrite data structure between combinatorial $n$-diagrams. -/
inductive Rewrite : Type
  /-- The identity 0-rewrite leaving a 0-diagram unchanged. -/
  | rewrite0Identity : Rewrite
  /-- A directed 0-rewrite between 0-dimensional generators carrying an ambient `Frame` label. -/
  | rewrite0 (source target : Generator) (label : Frame) : Rewrite
  /-- A sparse $(n + 1)$-rewrite given by a list of non-identity cones. -/
  | rewriteN (cones : List Cone) : Rewrite
  deriving Repr

/-- A cone in an $(n + 1)$-rewrite replacing a contiguous subsequence of `source` cospans at offset
`index` with a single `target` cospan and providing singular-slice rewrites `slices`. -/
inductive Cone : Type
  /-- Construct a cone at cospan offset `index` with `source` cospans, `target` cospan, and
  singular-slice rewrites `slices`. -/
  | mk (index : ℕ) (source : List Cospan) (target : Cospan) (slices : List Rewrite) : Cone
  deriving Repr

/-- A cospan `(forward, backward)` of rewrites connecting a singular slice $s_i$ to its adjacent
regular slices $r_i \xrightarrow{f_i} s_i \xleftarrow{b_i} r_{i+1}$. -/
inductive Cospan : Type
  /-- Construct a cospan from its `forward` and `backward` rewrites. -/
  | mk (forward : Rewrite) (backward : Rewrite) : Cospan
  deriving Repr

end

/-- Default `Inhabited` instance on `Rewrite` given by `rewrite0Identity`. -/
instance instInhabitedRewrite : Inhabited Rewrite := ⟨.rewrite0Identity⟩

/-- Default `Inhabited` instance on `Cospan` with identity forward and backward 0-rewrites. -/
instance instInhabitedCospan : Inhabited Cospan := ⟨.mk .rewrite0Identity .rewrite0Identity⟩

/-- Default `Inhabited` instance on `Cone` at offset `0` with empty source and slice lists. -/
instance instInhabitedCone : Inhabited Cone := ⟨.mk 0 [] default []⟩

namespace Cospan

/-- The forward rewrite $f_i : r_i \to s_i$ of a cospan. -/
def forward : Cospan → Rewrite
  | .mk f _ => f

/-- The backward rewrite $b_i : r_{i+1} \to s_i$ of a cospan. -/
def backward : Cospan → Rewrite
  | .mk _ b => b

/-- Reversing a cospan swaps its forward and backward rewrites. -/
def reverse (c : Cospan) : Cospan :=
  .mk c.backward c.forward

/-- Reversing a cospan twice recovers the original cospan. -/
@[simp, grind =]
theorem reverse_reverse (c : Cospan) : c.reverse.reverse = c := by
  cases c
  rfl

end Cospan

namespace Cone

/-- The cospan offset index of a cone. -/
def index : Cone → ℕ
  | .mk idx _ _ _ => idx

/-- The source cospan list replaced by a cone. -/
def source : Cone → List Cospan
  | .mk _ src _ _ => src

/-- The replacement target cospan of a cone. -/
def target : Cone → Cospan
  | .mk _ _ tgt _ => tgt

/-- The list of singular-slice rewrites $\ell_j : s_j \to s'$ of a cone. -/
def slices : Cone → List Rewrite
  | .mk _ _ _ sl => sl

/-- Forward action of a single cone on a cospan list: removes `c.source.length` cospans starting at
`c.index` and inserts `c.target`. -/
def applyForward (c : Cone) (cs : List Cospan) : List Cospan :=
  cs.take c.index ++ [c.target] ++ cs.drop (c.index + c.source.length)

/-- Backward action of a single cone on a cospan list: removes the single target cospan at
`c.index` and restores `c.source`. -/
def applyBackward (c : Cone) (cs : List Cospan) : List Cospan :=
  cs.take c.index ++ c.source ++ cs.drop (c.index + 1)

/-- Applying a cone forward and then backward to a cospan list `pre ++ (c.source ++ post)` with
`pre.length = c.index` recovers the original cospan list. -/
@[simp]
theorem applyBackward_applyForward (c : Cone) (pre post : List Cospan)
    (hpre : pre.length = c.index) :
    c.applyBackward (c.applyForward (pre ++ (c.source ++ post))) = pre ++ (c.source ++ post) := by
  rw [applyForward, applyBackward, ← hpre]
  simp [List.append_assoc]

/-- Applying a cone backward and then forward to a cospan list `pre ++ c.target :: post` with
`pre.length = c.index` recovers the original cospan list. -/
@[simp]
theorem applyForward_applyBackward (c : Cone) (pre post : List Cospan)
    (hpre : pre.length = c.index) :
    c.applyForward (c.applyBackward (pre ++ c.target :: post)) = pre ++ c.target :: post := by
  rw [applyBackward, applyForward, ← hpre]
  simp [List.append_assoc]

end Cone

/-- Recursive zigzag diagram data structure: a 0-diagram is a single generator, and an
$(n + 1)$-diagram consists of its first regular slice `source` ($r_0$) and a list of `cospans`. -/
inductive Diagram : Type
  /-- A 0-dimensional diagram labelled by `g : Generator`. -/
  | diagram0 (g : Generator) : Diagram
  /-- An $(n + 1)$-dimensional diagram determined by its first regular slice `source` ($r_0$) and
  its sequence of `cospans`. -/
  | diagramN (source : Diagram) (cospans : List Cospan) : Diagram
  deriving Repr, Inhabited

namespace Diagram

/-- The top-level cospan list of a diagram (`[]` for a 0-diagram). -/
def cospans : Diagram → List Cospan
  | .diagram0 _ => []
  | .diagramN _ cs => cs

/-- The singular height of a diagram is the number of cospans (singular slices) it contains. -/
def height (d : Diagram) : ℕ :=
  d.cospans.length

/-- The number of regular slices of an $(n + 1)$-diagram is one more than its number of singular
slices. -/
def numRegularSlices (d : Diagram) : ℕ :=
  d.height + 1

/-- Every $(n + 1)$-diagram has one more regular slice than singular slices. -/
@[simp, grind =]
theorem numRegularSlices_eq_height_add_one (d : Diagram) :
    d.numRegularSlices = d.height + 1 := rfl

/-- The inductive dimension of a diagram: `0` for `diagram0 g` and `s.dimension + 1` for
`diagramN s cs`. -/
def dimension : Diagram → ℕ
  | .diagram0 _ => 0
  | .diagramN s _ => s.dimension + 1

/-- The identity action raises the dimension of an $n$-diagram `d` by $1$ with an empty cospan list
(singular height $0$). -/
def identity (d : Diagram) : Diagram :=
  .diagramN d []

/-- The identity diagram on `d` has dimension `d.dimension + 1`. -/
@[simp, grind =]
theorem dimension_identity (d : Diagram) : d.identity.dimension = d.dimension + 1 := rfl

/-- The identity diagram on `d` has singular height `0`. -/
@[simp, grind =]
theorem height_identity (d : Diagram) : d.identity.height = 0 := rfl

/-- Construct an $(n + 1)$-diagram of singular height $1$ from a source $n$-diagram `s` and a
single cospan `(f, b)`. -/
def ofCospan (s : Diagram) (f b : Rewrite) : Diagram :=
  .diagramN s [.mk f b]

/-- A single-cospan diagram `ofCospan s f b` has singular height `1`. -/
@[simp, grind =]
theorem height_ofCospan (s : Diagram) (f b : Rewrite) :
    (ofCospan s f b).height = 1 := rfl

/-- Apply a rewrite `r` forward to a diagram `d`. -/
def applyRewriteForward : Diagram → Rewrite → Diagram
  | .diagram0 g, .rewrite0Identity => .diagram0 g
  | .diagram0 _, .rewrite0 _ tgt _ => .diagram0 tgt
  | .diagram0 g, .rewriteN _ => .diagram0 g
  | .diagramN s cs, .rewriteN cones =>
      .diagramN s (cones.foldl (fun acc c ↦ c.applyForward acc) cs)
  | .diagramN s cs, _ => .diagramN s cs

/-- Apply a rewrite `r` backward to a diagram `d`. -/
def applyRewriteBackward : Diagram → Rewrite → Diagram
  | .diagram0 g, .rewrite0Identity => .diagram0 g
  | .diagram0 _, .rewrite0 src _ _ => .diagram0 src
  | .diagram0 g, .rewriteN _ => .diagram0 g
  | .diagramN s cs, .rewriteN cones =>
      .diagramN s (cones.foldr (fun c acc ↦ c.applyBackward acc) cs)
  | .diagramN s cs, _ => .diagramN s cs

/-- Forward then backward application of a 0-rewrite `rewrite0 src tgt f` on `diagram0 src`
recovers `diagram0 src`. -/
@[simp, grind =]
theorem applyRewriteBackward_applyRewriteForward_zero (src tgt : Generator) (f : Frame) :
    ((Diagram.diagram0 src).applyRewriteForward (.rewrite0 src tgt f)).applyRewriteBackward
      (.rewrite0 src tgt f) = .diagram0 src := rfl

/-- Sequential forward composition of cone lists: applying `rewriteN (c₁ ++ c₂)` forward equals
applying `rewriteN c₁` forward followed by `rewriteN c₂` forward. -/
theorem applyRewriteForward_append (s : Diagram) (cs : List Cospan) (c₁ c₂ : List Cone) :
    (Diagram.diagramN s cs).applyRewriteForward (.rewriteN (c₁ ++ c₂)) =
      ((Diagram.diagramN s cs).applyRewriteForward (.rewriteN c₁)).applyRewriteForward
        (.rewriteN c₂) := by
  simp [applyRewriteForward, List.foldl_append]

/-- Contravariant backward composition of cone lists: applying `rewriteN (c₁ ++ c₂)` backward
equals applying `rewriteN c₂` backward followed by `rewriteN c₁` backward. -/
theorem applyRewriteBackward_append (s : Diagram) (cs : List Cospan) (c₁ c₂ : List Cone) :
    (Diagram.diagramN s cs).applyRewriteBackward (.rewriteN (c₁ ++ c₂)) =
      ((Diagram.diagramN s cs).applyRewriteBackward (.rewriteN c₂)).applyRewriteBackward
        (.rewriteN c₁) := by
  simp [applyRewriteBackward, List.foldr_append]

/-- Step from regular slice $r_i$ across cospan $(f_i, b_i)$ to the next regular slice $r_{i+1}$ by
applying $f_i$ forward to obtain $s_i$ and $b_i$ backward to obtain $r_{i+1}$. -/
def stepCospan (r : Diagram) (c : Cospan) : Diagram :=
  (r.applyRewriteForward c.forward).applyRewriteBackward c.backward

/-- Reconstruct the $i$-th regular slice $r_i$ of an $(n + 1)$-diagram by applying the first $i$
cospans forward and backward from $r_0$. -/
def regularSlice : Diagram → ℕ → Diagram
  | .diagram0 g, _ => .diagram0 g
  | .diagramN s cs, i => (cs.take i).foldl stepCospan s

/-- The $0$-th regular slice of `diagramN s cs` is its stored source slice `s`. -/
@[simp, grind =]
theorem regularSlice_zero (s : Diagram) (cs : List Cospan) :
    (Diagram.diagramN s cs).regularSlice 0 = s := rfl

/-- The source slice $r_0$ of a diagram. -/
def sourceSlice (d : Diagram) : Diagram :=
  d.regularSlice 0

/-- The target slice $r_h$ (where $h$ is the diagram height) of a diagram. -/
def targetSlice (d : Diagram) : Diagram :=
  d.regularSlice d.height

/-- Reconstruct the $i$-th singular slice $s_i$ of an $(n + 1)$-diagram by stepping to regular
slice $r_i$ and applying the $i$-th forward rewrite $f_i : r_i \to s_i$. -/
def singularSlice (d : Diagram) (i : ℕ) : Option Diagram :=
  match d with
  | .diagram0 _ => none
  | .diagramN s cs =>
      (cs[i]?).map fun c ↦ ((cs.take i).foldl stepCospan s).applyRewriteForward c.forward

end Diagram

/-- Concrete 2-dimensional zigzag diagram of singular height $1$ representing a binary
multiplication 2-cell $m : f \circ f \to f$ on a 1-cell $f : x \to x$, merging two source cospans
into one target cospan via a single `Cone`. -/
def monoidMulDiagram : Diagram :=
  let x : Generator := ⟨0, 0⟩
  let f : Generator := ⟨1, 1⟩
  let m : Generator := ⟨2, 2⟩
  let wireCospan : Cospan := .mk (.rewrite0 x f 0) (.rewrite0 x f 0)
  let mulCospan : Cospan := .mk (.rewrite0 x m 0) (.rewrite0 x m 0)
  let r0 : Diagram := .diagramN (.diagram0 x) [wireCospan, wireCospan]
  let fwdCone : Cone := .mk 0 [wireCospan, wireCospan] mulCospan
    [.rewrite0 f m (-1), .rewrite0 f m 1]
  let bwdCone : Cone := .mk 0 [wireCospan] mulCospan [.rewrite0 f m 0]
  Diagram.ofCospan r0 (.rewriteN [fwdCone]) (.rewriteN [bwdCone])

/-- `monoidMulDiagram` has dimension `2`, singular height `1`, and target slice height `1`. -/
theorem monoidMulDiagram_spec :
    monoidMulDiagram.dimension = 2 ∧
      monoidMulDiagram.height = 1 ∧
      monoidMulDiagram.sourceSlice.height = 2 ∧
      monoidMulDiagram.targetSlice.height = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

end CoreDataStructures

/-! ### 5. Topological Collapse Equivalence -/

section Collapse

/-- An exploded directed graph of an $n$-diagram, whose nodes `V` are weighted by 0-diagram
generators and whose directed edges are either identity 0-rewrites (`idGraph : Digraph V`) or
non-identity 0-rewrites weighted by `Frame` (`framedGraph : Frame → Digraph V`). -/
structure ExplodedGraph (V : Type*) where
  /-- The generator labelling each node (0-diagram). -/
  label : V → Generator
  /-- Directed graph of identity 0-rewrite edges (`Rewrite0Identity`). -/
  idGraph : Digraph V
  /-- Frame-indexed directed graphs of non-identity 0-rewrite edges (`Rewrite0`). -/
  framedGraph : Frame → Digraph V

namespace ExplodedGraph

variable {V : Type*} (G : ExplodedGraph V)

/-- Directed identity 0-rewrite edge relation from `x` to `y` in `G`. -/
def idEdge (x y : V) : Prop := G.idGraph.Adj x y

/-- Definitional unfolding of `ExplodedGraph.idEdge`. -/
theorem idEdge_def (x y : V) : G.idEdge x y ↔ G.idGraph.Adj x y := Iff.rfl

/-- Directed non-identity 0-rewrite edge relation from `x` to `y` labelled by `f : Frame`
in `G`. -/
def framedEdge (x y : V) (f : Frame) : Prop := (G.framedGraph f).Adj x y

/-- Definitional unfolding of `ExplodedGraph.framedEdge`. -/
theorem framedEdge_def (x y : V) (f : Frame) :
    G.framedEdge x y f ↔ (G.framedGraph f).Adj x y := Iff.rfl

/-- The framing data of a node $x$ in an exploded graph: its generator label together with the set
of incoming frames and the set of outgoing frames in its neighbourhood. -/
@[ext]
structure FramingData where
  /-- The 0-diagram generator at the node. -/
  nodeLabel : Generator
  /-- The set of frames on incoming non-identity 0-rewrites at the node. -/
  incomingFrames : Set Frame
  /-- The set of frames on outgoing non-identity 0-rewrites at the node. -/
  outgoingFrames : Set Frame

/-- Extract the `FramingData` of a node `x : V` in `G`. -/
def framingData (x : V) : FramingData where
  nodeLabel := G.label x
  incomingFrames := {f : Frame | ∃ u : V, G.framedEdge u x f}
  outgoingFrames := {f : Frame | ∃ w : V, G.framedEdge x w f}

/-- Single-step collapsibility adjacency: two nodes $x$ and $y$ are collapsible when they are
adjacent via an identity 0-rewrite edge and admit equal framing data. -/
def CollapseAdj (x y : V) : Prop :=
  (G.idEdge x y ∨ G.idEdge y x) ∧ G.framingData x = G.framingData y

/-- `CollapseAdj` is symmetric. -/
theorem CollapseAdj.symm {x y : V} (h : G.CollapseAdj x y) : G.CollapseAdj y x :=
  ⟨h.1.symm, h.2.symm⟩

/-- The collapse equivalence relation $\sim$ on nodes of an exploded graph, generated as the
equivalence closure of `CollapseAdj`. -/
def CollapseEquiv (x y : V) : Prop :=
  Relation.EqvGen G.CollapseAdj x y

/-- `CollapseEquiv` is an equivalence relation on `V`. -/
theorem equivalence_collapseEquiv : Equivalence G.CollapseEquiv where
  refl := Relation.EqvGen.refl
  symm := fun h ↦ Relation.EqvGen.symm _ _ h
  trans := fun h₁ h₂ ↦ Relation.EqvGen.trans _ _ _ h₁ h₂

/-- The `Setoid V` induced by `CollapseEquiv`. -/
def collapseSetoid : Setoid V where
  r := G.CollapseEquiv
  iseqv := G.equivalence_collapseEquiv

/-- The collapsed quotient vertex type `V / ~`. -/
def CollapseQuotient : Type _ :=
  Quotient G.collapseSetoid

/-- Collapse is frame-preserving: any two collapse-equivalent nodes $x \sim y$ have identical
framing data (and in particular identical generator labels, incoming frame sets, and outgoing frame
sets). -/
theorem framingData_eq_of_collapseEquiv {x y : V} (h : G.CollapseEquiv x y) :
    G.framingData x = G.framingData y := by
  induction h with
  | rel _ _ hadj => exact hadj.2
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Well-defined framing data on the collapsed quotient `G.CollapseQuotient`. -/
def quotientFramingData (q : G.CollapseQuotient) : FramingData :=
  Quotient.liftOn q G.framingData fun _ _ h ↦ G.framingData_eq_of_collapseEquiv h

/-- Evaluating `quotientFramingData` on `⟦x⟧` recovers `G.framingData x`. -/
@[simp, grind =]
theorem quotientFramingData_mk (x : V) :
    G.quotientFramingData (Quotient.mk G.collapseSetoid x) = G.framingData x := rfl

/-- The collapsed quotient graph induced by `CollapseEquiv` on `G.CollapseQuotient`, with induced
generator labels and induced identity and framed edges. -/
def collapseGraph : ExplodedGraph G.CollapseQuotient where
  label q := (G.quotientFramingData q).nodeLabel
  idGraph :=
    { Adj := fun q₁ q₂ ↦
        ∃ x y : V, Quotient.mk G.collapseSetoid x = q₁ ∧
          Quotient.mk G.collapseSetoid y = q₂ ∧ G.idEdge x y }
  framedGraph f :=
    { Adj := fun q₁ q₂ ↦
        ∃ x y : V, Quotient.mk G.collapseSetoid x = q₁ ∧
          Quotient.mk G.collapseSetoid y = q₂ ∧ G.framedEdge x y f }

/-- The collapsed quotient graph `G.collapseGraph` preserves the framing data of every node. -/
@[simp]
theorem collapseGraph_framingData (x : V) :
    G.collapseGraph.framingData (Quotient.mk G.collapseSetoid x) = G.framingData x := by
  refine FramingData.ext rfl ?_ ?_
  · ext f
    constructor
    · rintro ⟨_, u, y, _, hy, hfy⟩
      have hfd : G.framingData y = G.framingData x :=
        G.framingData_eq_of_collapseEquiv (Quotient.exact hy)
      have hmem : f ∈ (G.framingData y).incomingFrames := ⟨u, hfy⟩
      rwa [hfd] at hmem
    · rintro ⟨u, hfx⟩
      exact ⟨Quotient.mk G.collapseSetoid u, u, x, rfl, rfl, hfx⟩
  · ext f
    constructor
    · rintro ⟨_, y, w, hy, _, hfy⟩
      have hfd : G.framingData y = G.framingData x :=
        G.framingData_eq_of_collapseEquiv (Quotient.exact hy)
      have hmem : f ∈ (G.framingData y).outgoingFrames := ⟨w, hfy⟩
      rwa [hfd] at hmem
    · rintro ⟨w, hfx⟩
      exact ⟨Quotient.mk G.collapseSetoid w, x, w, rfl, rfl, hfx⟩

/-- Normal-form idempotency of collapse: on the collapsed quotient graph `G.collapseGraph`, the
collapse equivalence relation reduces to equality. -/
theorem collapseGraph_collapseEquiv_iff (q₁ q₂ : G.CollapseQuotient) :
    G.collapseGraph.CollapseEquiv q₁ q₂ ↔ q₁ = q₂ := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with ⟨hedge | hedge, hfd⟩
      · rcases hedge with ⟨x, y, hx, hy, hxy⟩
        subst hx
        subst hy
        rw [G.collapseGraph_framingData, G.collapseGraph_framingData] at hfd
        exact Quotient.sound (Relation.EqvGen.rel x y ⟨Or.inl hxy, hfd⟩)
      · rcases hedge with ⟨y, x, hy, hx, hyx⟩
        subst hx
        subst hy
        rw [G.collapseGraph_framingData, G.collapseGraph_framingData] at hfd
        exact Quotient.sound (Relation.EqvGen.rel x y ⟨Or.inr hyx, hfd⟩)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact Relation.EqvGen.refl _

end ExplodedGraph

/-- Concrete 3-vertex exploded graph illustrating topological wire collapse: vertices `0` and `1`
represent two wires in sequence connected by an identity 0-rewrite with matching outgoing frame `1`
into vertex `2`, while vertex `2` has distinct generator and framing data. -/
def twoWireExplodedGraph : ExplodedGraph (Fin 3) where
  label i := if i = 2 then ⟨2, 2⟩ else ⟨1, 1⟩
  idGraph := { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) }
  framedGraph f := { Adj := fun i j ↦ (i = 0 ∨ i = 1) ∧ j = 2 ∧ f = 1 }

/-- Positive collapse benchmark: the two wire vertices `0` and `1` of `twoWireExplodedGraph` have
identical framing data and are identified in `CollapseQuotient`. -/
theorem twoWireExplodedGraph_collapse_zero_one :
    Quotient.mk twoWireExplodedGraph.collapseSetoid 0 =
      Quotient.mk twoWireExplodedGraph.collapseSetoid 1 := by
  apply Quotient.sound
  apply Relation.EqvGen.rel
  refine ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), ?_⟩
  ext <;> simp [ExplodedGraph.framingData, ExplodedGraph.framedEdge, twoWireExplodedGraph]

/-- Negative collapse benchmark: even though vertices `1` and `2` are linked by an identity edge in
`twoWireExplodedGraph`, their framing data differ, so `0` and `2` remain distinct in
`CollapseQuotient`. -/
theorem twoWireExplodedGraph_not_collapse_zero_two :
    Quotient.mk twoWireExplodedGraph.collapseSetoid 0 ≠
      Quotient.mk twoWireExplodedGraph.collapseSetoid 2 := by
  intro h
  have hfd := congrArg twoWireExplodedGraph.quotientFramingData h
  simp only [ExplodedGraph.quotientFramingData_mk, ExplodedGraph.framingData,
    twoWireExplodedGraph] at hfd
  have hlbl := congrArg ExplodedGraph.FramingData.nodeLabel hfd
  simp at hlbl

end Collapse

end Papers.arxiv_2402_13179
