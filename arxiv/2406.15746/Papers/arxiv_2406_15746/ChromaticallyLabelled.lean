module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Farr, Kerri Morgan, "Graph
   polynomials: some questions on the edge", arXiv:2406.15746, https://arxiv.org/abs/2406.15746v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15746.PartialColourings

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chromatically Labelled Graphs and Reduction Relations

Formalization of Section 5.4 (`\label{sec:redn-reln-partial-col}`, lines 1458–1603) of Graham
Farr and Kerri Morgan, *Graph polynomials: some questions on the edge* (`arXiv:2406.15746v1`),
under standard Lean axioms.

## Source correspondence

Source file: `gph-polys-qns-on-edge-v3.1.tex`
(Section 5.4, lines 1458–1603).

## Formalization Notes

* **Theorems 5 & 6 (Section 5.4, lines 1549–1575, 1594–1603 of `arXiv:2406.15746v1`)**:
  lines 1546 and 1585 define `EC` and `FC` as joint probabilities, under which the exact
  recurrences are unweighted sums; the printed proofs substitute joint probabilities for conditional
  probabilities (`labeledExtendableColoringFun_printed_weighted_ne`,
  `labeledForcedColoringFun_printed_weighted_ne`). Under `condExtendableColoringFun` and
  `condForcedColoringFun`, the printed $\lambda p / (1 - \lambda p)$ recurrences hold for $q \ge 1$.
-/

public section

open Set Function
open scoped BigOperators

namespace Papers.arxiv_2406_15746

universe u v w

/-! ### 1. Chromatically Labelled Graphs and Labelled Predicates -/

section LabeledGraphs

variable {V : Type u} {Λ : Type v} {q : ℕ}

/-- A chromatically labelled graph $G^{(C, U)}$ with disjoint `colored` ($C$) and `uncolored`
($U$) vertex sets. -/
@[ext]
structure ChromaticallyLabeledGraph (V : Type u) where
  /-- The underlying simple graph. -/
  graph : _root_.SimpleGraph V
  /-- Vertices labelled `C` (must receive a colour). -/
  colored : Set V
  /-- Vertices labelled `U` (must remain uncoloured). -/
  uncolored : Set V
  /-- Disjointness of `colored` and `uncolored`. -/
  disjoint : Disjoint colored uncolored

namespace ChromaticallyLabeledGraph

/-- View an unlabelled simple graph `G` as a chromatically labelled graph with empty labels. -/
def ofGraph (G : _root_.SimpleGraph V) : ChromaticallyLabeledGraph V where
  graph := G; colored := ∅; uncolored := ∅; disjoint := disjoint_empty ∅

/-- Unfolding characterization of `ChromaticallyLabeledGraph.ofGraph`. -/
theorem ofGraph_def (G : _root_.SimpleGraph V) :
    ofGraph G = ⟨G, ∅, ∅, disjoint_empty ∅⟩ := by rfl

/-- Underlying graph of `ofGraph G`. -/
@[simp] theorem graph_ofGraph (G : _root_.SimpleGraph V) : (ofGraph G).graph = G := by rfl

/-- `colored` label set of `ofGraph G`. -/
@[simp] theorem colored_ofGraph (G : _root_.SimpleGraph V) : (ofGraph G).colored = ∅ := by rfl

/-- `uncolored` label set of `ofGraph G`. -/
@[simp] theorem uncolored_ofGraph (G : _root_.SimpleGraph V) :
    (ofGraph G).uncolored = ∅ := by rfl

/-- A chromatically labelled graph is *totally labelled* if $C \cup U = V$ (line 1473). -/
def IsTotallyLabeled (L : ChromaticallyLabeledGraph V) : Prop := L.colored ∪ L.uncolored = Set.univ

/-- Unfolding characterization of `ChromaticallyLabeledGraph.IsTotallyLabeled`. -/
theorem isTotallyLabeled_def (L : ChromaticallyLabeledGraph V) :
    L.IsTotallyLabeled ↔ L.colored ∪ L.uncolored = Set.univ := by rfl

/-- Simp characterization of `ChromaticallyLabeledGraph.IsTotallyLabeled`. -/
@[simp, grind =] theorem isTotallyLabeled_iff {L : ChromaticallyLabeledGraph V} :
    L.IsTotallyLabeled ↔ L.colored ∪ L.uncolored = Set.univ := by rfl

/-- In a totally labelled graph, `L.colored = Set.univ \ L.uncolored`. -/
theorem colored_eq_compl_of_isTotallyLabeled {L : ChromaticallyLabeledGraph V}
    (htot : L.IsTotallyLabeled) : L.colored = Set.univ \ L.uncolored := by
  ext v; have hv : v ∈ L.colored ∪ L.uncolored := htot ▸ mem_univ v
  exact ⟨fun h ↦ ⟨mem_univ v, disjoint_left.mp L.disjoint h⟩, fun ⟨_, hn⟩ ↦ hv.resolve_right hn⟩

/-- In a totally labelled graph, `L.uncolored = Set.univ \ L.colored`. -/
theorem uncolored_eq_compl_of_isTotallyLabeled {L : ChromaticallyLabeledGraph V}
    (htot : L.IsTotallyLabeled) : L.uncolored = Set.univ \ L.colored := by
  ext v; have hv : v ∈ L.colored ∪ L.uncolored := htot ▸ mem_univ v
  exact ⟨fun h ↦ ⟨mem_univ v, disjoint_right.mp L.disjoint h⟩, fun ⟨_, hn⟩ ↦ hv.resolve_left hn⟩

/-- Label an unlabelled vertex `v` with `C` ($G^{(C \cup \{v\}, U)}$). -/
def colorVertex (L : ChromaticallyLabeledGraph V) (v : V) (hv : v ∉ L.colored ∪ L.uncolored) :
    ChromaticallyLabeledGraph V where
  graph := L.graph; colored := insert v L.colored; uncolored := L.uncolored
  disjoint := disjoint_insert_left.mpr ⟨fun h ↦ hv (Or.inr h), L.disjoint⟩

/-- Unfolding characterization of `ChromaticallyLabeledGraph.colorVertex`. -/
theorem colorVertex_def (L : ChromaticallyLabeledGraph V) (v : V)
    (hv : v ∉ L.colored ∪ L.uncolored) :
    L.colorVertex v hv = ⟨L.graph, insert v L.colored, L.uncolored,
      disjoint_insert_left.mpr ⟨fun h ↦ hv (Or.inr h), L.disjoint⟩⟩ := by rfl

/-- Underlying graph of `colorVertex`. -/
@[simp] theorem graph_colorVertex (L : ChromaticallyLabeledGraph V) (v : V)
    (hv : v ∉ L.colored ∪ L.uncolored) : (L.colorVertex v hv).graph = L.graph := by rfl

/-- `colored` label set of `colorVertex`. -/
@[simp] theorem colored_colorVertex (L : ChromaticallyLabeledGraph V) (v : V)
    (hv : v ∉ L.colored ∪ L.uncolored) :
    (L.colorVertex v hv).colored = insert v L.colored := by rfl

/-- `uncolored` label set of `colorVertex`. -/
@[simp] theorem uncolored_colorVertex (L : ChromaticallyLabeledGraph V) (v : V)
    (hv : v ∉ L.colored ∪ L.uncolored) :
    (L.colorVertex v hv).uncolored = L.uncolored := by rfl

/-- Label an unlabelled vertex `v` with `U` ($G^{(C, U \cup \{v\})}$). -/
def uncolorVertex (L : ChromaticallyLabeledGraph V) (v : V) (hv : v ∉ L.colored ∪ L.uncolored) :
    ChromaticallyLabeledGraph V where
  graph := L.graph; colored := L.colored; uncolored := insert v L.uncolored
  disjoint := disjoint_insert_right.mpr ⟨fun h ↦ hv (Or.inl h), L.disjoint⟩

/-- Unfolding characterization of `ChromaticallyLabeledGraph.uncolorVertex`. -/
theorem uncolorVertex_def (L : ChromaticallyLabeledGraph V) (v : V)
    (hv : v ∉ L.colored ∪ L.uncolored) :
    L.uncolorVertex v hv = ⟨L.graph, L.colored, insert v L.uncolored,
      disjoint_insert_right.mpr ⟨fun h ↦ hv (Or.inl h), L.disjoint⟩⟩ := by rfl

/-- Underlying graph of `uncolorVertex`. -/
@[simp] theorem graph_uncolorVertex (L : ChromaticallyLabeledGraph V) (v : V)
    (hv : v ∉ L.colored ∪ L.uncolored) : (L.uncolorVertex v hv).graph = L.graph := by rfl

/-- `colored` label set of `uncolorVertex`. -/
@[simp] theorem colored_uncolorVertex (L : ChromaticallyLabeledGraph V) (v : V)
    (hv : v ∉ L.colored ∪ L.uncolored) :
    (L.uncolorVertex v hv).colored = L.colored := by rfl

/-- `uncolored` label set of `uncolorVertex`. -/
@[simp] theorem uncolored_uncolorVertex (L : ChromaticallyLabeledGraph V) (v : V)
    (hv : v ∉ L.colored ∪ L.uncolored) :
    (L.uncolorVertex v hv).uncolored = insert v L.uncolored := by rfl

end ChromaticallyLabeledGraph

/-- A partial $\Lambda$-assignment `f` of `L` satisfies $C \subseteq \mathrm{dom}\,f \subseteq
V \setminus U$ (line 1476). -/
def IsLabeledAssignment (L : ChromaticallyLabeledGraph V) (f : PartialAssignment V Λ) : Prop :=
  L.colored ⊆ f.dom ∧ f.dom ⊆ Set.univ \ L.uncolored

/-- Unfolding characterization of `IsLabeledAssignment`. -/
theorem isLabeledAssignment_def (L : ChromaticallyLabeledGraph V) (f : PartialAssignment V Λ) :
    IsLabeledAssignment L f ↔ L.colored ⊆ f.dom ∧ f.dom ⊆ Set.univ \ L.uncolored := by rfl

/-- Simp characterization of `IsLabeledAssignment`. -/
@[simp, grind =] theorem isLabeledAssignment_iff {L : ChromaticallyLabeledGraph V}
    {f : PartialAssignment V Λ} :
    IsLabeledAssignment L f ↔ L.colored ⊆ f.dom ∧ f.dom ⊆ Set.univ \ L.uncolored := by rfl

/-- Disjointness characterization of `IsLabeledAssignment`. -/
theorem isLabeledAssignment_iff_disjoint (L : ChromaticallyLabeledGraph V)
    (f : PartialAssignment V Λ) :
    IsLabeledAssignment L f ↔ L.colored ⊆ f.dom ∧ Disjoint f.dom L.uncolored :=
  and_congr_right fun _ ↦ ⟨fun h ↦ disjoint_left.mpr fun _ hx ↦ (h hx).2,
    fun h _ hx ↦ ⟨mem_univ _, disjoint_left.mp h hx⟩⟩

/-- Every partial assignment is a labelled assignment of `ofGraph G`. -/
theorem isLabeledAssignment_ofGraph (G : _root_.SimpleGraph V)
    (f : PartialAssignment V Λ) : IsLabeledAssignment (ChromaticallyLabeledGraph.ofGraph G) f := by
  simp [IsLabeledAssignment]

/-- On a totally labelled graph, `IsLabeledAssignment L f ↔ f.dom = L.colored`. -/
theorem isLabeledAssignment_of_isTotallyLabeled {L : ChromaticallyLabeledGraph V}
    (htot : L.IsTotallyLabeled) (f : PartialAssignment V Λ) :
    IsLabeledAssignment L f ↔ f.dom = L.colored := by
  rw [isLabeledAssignment_iff, ← L.colored_eq_compl_of_isTotallyLabeled htot]
  exact ⟨fun ⟨h1, h2⟩ ↦ Subset.antisymm h2 h1, fun h ↦ ⟨h.symm.subset, h.subset⟩⟩

/-- `colorVertex` adds `v ∈ f.dom` to `IsLabeledAssignment`. -/
theorem isLabeledAssignment_colorVertex_iff {L : ChromaticallyLabeledGraph V} {v : V}
    (hv : v ∉ L.colored ∪ L.uncolored) (f : PartialAssignment V Λ) :
    IsLabeledAssignment (L.colorVertex v hv) f ↔ IsLabeledAssignment L f ∧ v ∈ f.dom := by
  simp only [isLabeledAssignment_iff, ChromaticallyLabeledGraph.colored_colorVertex,
    ChromaticallyLabeledGraph.uncolored_colorVertex, insert_subset_iff]; tauto

/-- `uncolorVertex` adds `v ∉ f.dom` to `IsLabeledAssignment`. -/
theorem isLabeledAssignment_uncolorVertex_iff {L : ChromaticallyLabeledGraph V} {v : V}
    (hv : v ∉ L.colored ∪ L.uncolored) (f : PartialAssignment V Λ) :
    IsLabeledAssignment (L.uncolorVertex v hv) f ↔ IsLabeledAssignment L f ∧ v ∉ f.dom := by
  simp only [isLabeledAssignment_iff, ChromaticallyLabeledGraph.colored_uncolorVertex,
    ChromaticallyLabeledGraph.uncolored_uncolorVertex]
  refine ⟨fun ⟨hc, hu⟩ ↦ ⟨⟨hc, fun x hx ↦ ⟨mem_univ x, fun hxu ↦ (hu hx).2 (Or.inr hxu)⟩⟩,
      fun hvf ↦ (hu hvf).2 (Or.inl rfl)⟩,
    fun ⟨⟨hc, hu⟩, hvnf⟩ ↦ ⟨hc, fun x hx ↦ ⟨mem_univ x, fun hxu ↦
      hxu.elim (fun h ↦ hvnf (h ▸ hx)) (hu hx).2⟩⟩⟩

/-- A partial $\Lambda$-assignment `f` is a partial colouring of `L` (line 1477). -/
def IsLabeledPartialColoring (L : ChromaticallyLabeledGraph V) (f : PartialAssignment V Λ) :
    Prop := SimpleGraph.IsPartialColoring L.graph f ∧ IsLabeledAssignment L f

/-- Unfolding characterization of `IsLabeledPartialColoring`. -/
theorem isLabeledPartialColoring_def (L : ChromaticallyLabeledGraph V)
    (f : PartialAssignment V Λ) : IsLabeledPartialColoring L f ↔
      SimpleGraph.IsPartialColoring L.graph f ∧ IsLabeledAssignment L f := by rfl

/-- Simp characterization of `IsLabeledPartialColoring`. -/
@[simp, grind =] theorem isLabeledPartialColoring_iff {L : ChromaticallyLabeledGraph V}
    {f : PartialAssignment V Λ} : IsLabeledPartialColoring L f ↔
      SimpleGraph.IsPartialColoring L.graph f ∧ IsLabeledAssignment L f := by rfl

/-- On `ofGraph G`, `IsLabeledPartialColoring` reduces to `SimpleGraph.IsPartialColoring G`. -/
theorem isLabeledPartialColoring_ofGraph (G : _root_.SimpleGraph V)
    (f : PartialAssignment V Λ) : IsLabeledPartialColoring (ChromaticallyLabeledGraph.ofGraph G) f ↔
      SimpleGraph.IsPartialColoring G f := by simp [IsLabeledPartialColoring]

/-- A partial $q$-assignment `f` is $q$-extendable in `L` (lines 1538–1546). -/
def IsLabeledExtendable (L : ChromaticallyLabeledGraph V) (f : PartialColorAssignment V q) :
    Prop := IsExtendable L.graph f ∧ IsLabeledAssignment L f

/-- Unfolding characterization of `IsLabeledExtendable`. -/
theorem isLabeledExtendable_def (L : ChromaticallyLabeledGraph V) (f : PartialColorAssignment V q) :
    IsLabeledExtendable L f ↔ IsExtendable L.graph f ∧ IsLabeledAssignment L f := by rfl

/-- Simp characterization of `IsLabeledExtendable`. -/
@[simp, grind =] theorem isLabeledExtendable_iff {L : ChromaticallyLabeledGraph V}
    {f : PartialColorAssignment V q} :
    IsLabeledExtendable L f ↔ IsExtendable L.graph f ∧ IsLabeledAssignment L f := by rfl

/-- On `ofGraph G`, `IsLabeledExtendable` reduces to `IsExtendable G`. -/
theorem isLabeledExtendable_ofGraph (G : _root_.SimpleGraph V)
    (f : PartialColorAssignment V q) :
    IsLabeledExtendable (ChromaticallyLabeledGraph.ofGraph G) f ↔ IsExtendable G f := by
  simp [IsLabeledExtendable]

/-- A partial $q$-assignment `f` forces a $q$-colouring of `L` (lines 1578–1585). -/
def LabeledForcesColoring (L : ChromaticallyLabeledGraph V) (f : PartialColorAssignment V q) :
    Prop := ForcesColoring L.graph f ∧ IsLabeledAssignment L f

/-- Unfolding characterization of `LabeledForcesColoring`. -/
theorem labeledForcesColoring_def (L : ChromaticallyLabeledGraph V)
    (f : PartialColorAssignment V q) :
    LabeledForcesColoring L f ↔ ForcesColoring L.graph f ∧ IsLabeledAssignment L f := by rfl

/-- Simp characterization of `LabeledForcesColoring`. -/
@[simp, grind =] theorem labeledForcesColoring_iff {L : ChromaticallyLabeledGraph V}
    {f : PartialColorAssignment V q} :
    LabeledForcesColoring L f ↔ ForcesColoring L.graph f ∧ IsLabeledAssignment L f := by rfl

/-- On `ofGraph G`, `LabeledForcesColoring` reduces to `ForcesColoring G`. -/
theorem labeledForcesColoring_ofGraph (G : _root_.SimpleGraph V)
    (f : PartialColorAssignment V q) :
    LabeledForcesColoring (ChromaticallyLabeledGraph.ofGraph G) f ↔ ForcesColoring G f := by
  simp [LabeledForcesColoring]

end LabeledGraphs

/-! ### 2. Labelled Functions, Polynomials, Reduction Relations, and Conditional Models -/

section LabeledPolynomials

variable {V : Type u}

/-- Joint-probability partial chromatic function $\mathrm{PC}(L; p, q)$ (line 1482). -/
noncomputable def labeledPartialChromaticFun (L : ChromaticallyLabeledGraph V) (p : ℝ)
    (q : ℕ) : ℝ := weightedSum q (IsLabeledPartialColoring L) p

/-- Unfolding characterization of `labeledPartialChromaticFun`. -/
theorem labeledPartialChromaticFun_def (L : ChromaticallyLabeledGraph V) (p : ℝ) (q : ℕ) :
    labeledPartialChromaticFun L p q = weightedSum q (IsLabeledPartialColoring L) p := by rfl

/-- Univariate integer polynomial $\mathrm{PC}_q(L; X) \in \mathbb{Z}[X]$. -/
noncomputable def labeledPartialChromaticPoly (L : ChromaticallyLabeledGraph V) (q : ℕ) :
    Polynomial ℤ := weightedPoly q (IsLabeledPartialColoring L)

/-- Unfolding characterization of `labeledPartialChromaticPoly`. -/
theorem labeledPartialChromaticPoly_def (L : ChromaticallyLabeledGraph V) (q : ℕ) :
    labeledPartialChromaticPoly L q = weightedPoly q (IsLabeledPartialColoring L) := by rfl

/-- Bivariate integer polynomial $\mathrm{PC}(L; X_0, X_1) \in \mathbb{Z}[X_0, X_1]$. -/
noncomputable def labeledPartialChromaticBivarPoly (L : ChromaticallyLabeledGraph V)
    [Finite V] : MvPolynomial (Fin 2) ℤ :=
  ∑ᶠ D ∈ {D : Set V | L.colored ⊆ D ∧ D ⊆ Set.univ \ L.uncolored},
    Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
        (L.graph.induce D).chromaticPolynomial * (MvPolynomial.X 0) ^ D.ncard *
      (1 - MvPolynomial.X 1 * MvPolynomial.X 0) ^ (Nat.card V - D.ncard)

/-- Unfolding characterization of `labeledPartialChromaticBivarPoly`. -/
theorem labeledPartialChromaticBivarPoly_def (L : ChromaticallyLabeledGraph V) [Finite V] :
    labeledPartialChromaticBivarPoly L =
      ∑ᶠ D ∈ {D : Set V | L.colored ⊆ D ∧ D ⊆ Set.univ \ L.uncolored},
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
            (L.graph.induce D).chromaticPolynomial * (MvPolynomial.X 0) ^ D.ncard *
          (1 - MvPolynomial.X 1 * MvPolynomial.X 0) ^ (Nat.card V - D.ncard) := by rfl

/-- Joint-probability extendable colouring function $\mathrm{EC}(L; p, q)$ (line 1546). -/
noncomputable def labeledExtendableColoringFun (L : ChromaticallyLabeledGraph V) (p : ℝ)
    (q : ℕ) : ℝ := weightedSum q (IsLabeledExtendable L) p

/-- Unfolding characterization of `labeledExtendableColoringFun`. -/
theorem labeledExtendableColoringFun_def (L : ChromaticallyLabeledGraph V) (p : ℝ) (q : ℕ) :
    labeledExtendableColoringFun L p q = weightedSum q (IsLabeledExtendable L) p := by rfl

/-- Univariate integer polynomial $\mathrm{EC}_q(L; X) \in \mathbb{Z}[X]$. -/
noncomputable def labeledExtendableColoringPoly (L : ChromaticallyLabeledGraph V) (q : ℕ) :
    Polynomial ℤ := weightedPoly q (IsLabeledExtendable L)

/-- Unfolding characterization of `labeledExtendableColoringPoly`. -/
theorem labeledExtendableColoringPoly_def (L : ChromaticallyLabeledGraph V) (q : ℕ) :
    labeledExtendableColoringPoly L q = weightedPoly q (IsLabeledExtendable L) := by rfl

/-- Joint-probability forced colouring function $\mathrm{FC}(L; p, q)$ (line 1585). -/
noncomputable def labeledForcedColoringFun (L : ChromaticallyLabeledGraph V) (p : ℝ) (q : ℕ) :
    ℝ := weightedSum q (LabeledForcesColoring L) p

/-- Unfolding characterization of `labeledForcedColoringFun`. -/
theorem labeledForcedColoringFun_def (L : ChromaticallyLabeledGraph V) (p : ℝ) (q : ℕ) :
    labeledForcedColoringFun L p q = weightedSum q (LabeledForcesColoring L) p := by rfl

/-- Univariate integer polynomial $\mathrm{FC}_q(L; X) \in \mathbb{Z}[X]$. -/
noncomputable def labeledForcedColoringPoly (L : ChromaticallyLabeledGraph V) (q : ℕ) :
    Polynomial ℤ := weightedPoly q (LabeledForcesColoring L)

/-- Unfolding characterization of `labeledForcedColoringPoly`. -/
theorem labeledForcedColoringPoly_def (L : ChromaticallyLabeledGraph V) (q : ℕ) :
    labeledForcedColoringPoly L q = weightedPoly q (LabeledForcesColoring L) := by rfl

/-- Evaluating `labeledPartialChromaticPoly L q` at `p : ℝ` yields `labeledPartialChromaticFun`. -/
theorem aeval_labeledPartialChromaticPoly (L : ChromaticallyLabeledGraph V) [Finite V]
    (p : ℝ) (q : ℕ) :
    Polynomial.aeval p (labeledPartialChromaticPoly L q) = labeledPartialChromaticFun L p q :=
  aeval_weightedPoly q (IsLabeledPartialColoring L) p

/-- Evaluating `labeledExtendableColoringPoly L q` at `p : ℝ` yields
`labeledExtendableColoringFun`. -/
theorem aeval_labeledExtendableColoringPoly (L : ChromaticallyLabeledGraph V) [Finite V]
    (p : ℝ) (q : ℕ) :
    Polynomial.aeval p (labeledExtendableColoringPoly L q) =
      labeledExtendableColoringFun L p q := aeval_weightedPoly q (IsLabeledExtendable L) p

/-- Evaluating `labeledForcedColoringPoly L q` at `p : ℝ` yields `labeledForcedColoringFun`. -/
theorem aeval_labeledForcedColoringPoly (L : ChromaticallyLabeledGraph V) [Finite V]
    (p : ℝ) (q : ℕ) :
    Polynomial.aeval p (labeledForcedColoringPoly L q) = labeledForcedColoringFun L p q :=
  aeval_weightedPoly q (LabeledForcesColoring L) p

private theorem aeval_bivar_chromaticPoly (P : Polynomial ℤ) (p : ℝ) (q : ℕ) :
    MvPolynomial.aeval ![p, (q : ℝ)]
        (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) P) =
      ((Polynomial.eval (q : ℤ) P : ℤ) : ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial k a => simp

/-- Evaluating `labeledPartialChromaticBivarPoly L` at `![p, (q : ℝ)]` recovers
`labeledPartialChromaticFun L p q`. -/
theorem aeval_labeledPartialChromaticBivarPoly (L : ChromaticallyLabeledGraph V) [Finite V]
    (p : ℝ) (q : ℕ) :
    MvPolynomial.aeval ![p, (q : ℝ)] (labeledPartialChromaticBivarPoly L) =
      labeledPartialChromaticFun L p q := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  let S : Set (Set V) := {D : Set V | L.colored ⊆ D ∧ D ⊆ Set.univ \ L.uncolored}
  let SF : Finset (Finset V) := Finset.univ.filter fun D : Finset V ↦
    L.colored ⊆ (D : Set V) ∧ (D : Set V) ⊆ Set.univ \ L.uncolored
  have hbij : BijOn ((↑) : Finset V → Set V) (SF : Set (Finset V)) S :=
    ⟨fun _ hD ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hD)).2,
      fun _ _ _ _ h ↦ Finset.coe_inj.mp h, fun D hD ↦ ⟨(Set.toFinite D).toFinset,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change L.colored ⊆ D ∧ D ⊆ Set.univ \ L.uncolored at hD
          simpa [(Set.toFinite D).coe_toFinset] using hD⟩),
        (Set.toFinite D).coe_toFinset⟩⟩
  rw [labeledPartialChromaticBivarPoly_def, ← finsum_mem_eq_of_bijOn _ hbij (fun _ _ ↦ rfl),
    finsum_mem_coe_finset, map_sum, labeledPartialChromaticFun_def, weightedSum_def,
    finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to
      (t := (Finset.univ : Finset (Finset V)))
      (g := fun f : PartialColorAssignment V q ↦ (Set.toFinite f.dom).toFinset)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hzero : (∑ D ∈ Finset.univ, ∑ f ∈ Finset.univ.filter (fun f : PartialColorAssignment V q ↦
      (Set.toFinite f.dom).toFinset = D),
      {f | IsLabeledPartialColoring L f}.indicator (assignWeight (Nat.card V) p q) f) =
      ∑ D ∈ SF, ∑ f ∈ Finset.univ.filter (fun f : PartialColorAssignment V q ↦
        (Set.toFinite f.dom).toFinset = D),
        {f | IsLabeledPartialColoring L f}.indicator (assignWeight (Nat.card V) p q) f := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun D _ hDnSF ↦
      Finset.sum_eq_zero fun f hf ↦ Set.indicator_of_notMem (fun hpc ↦ hDnSF ?_) _
    have hdom : f.dom = (D : Set V) := by
      rw [← (Finset.mem_filter.mp hf).2, (Set.toFinite f.dom).coe_toFinset]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom ▸ hpc.2⟩
  rw [hzero]; refine Finset.sum_congr rfl fun D hDSF ↦ ?_
  have hDS : (D : Set V) ∈ S := (Finset.mem_filter.mp hDSF).2
  have hc : ∀ f ∈ Finset.univ.filter (fun f : PartialColorAssignment V q ↦
      (Set.toFinite f.dom).toFinset = D),
      {f | IsLabeledPartialColoring L f}.indicator (assignWeight (Nat.card V) p q) f =
      if SimpleGraph.IsPartialColoring L.graph f then
        p ^ (D : Set V).ncard * (1 - (q : ℝ) * p) ^ (Nat.card V - (D : Set V).ncard)
      else 0 := fun f hf ↦ by
    have hdom : f.dom = (D : Set V) := by
      rw [← (Finset.mem_filter.mp hf).2, (Set.toFinite f.dom).coe_toFinset]
    by_cases hp : SimpleGraph.IsPartialColoring L.graph f
    · have hLA : IsLabeledAssignment L f := by rw [isLabeledAssignment_iff, hdom]; exact hDS
      have hmem : f ∈ {f | IsLabeledPartialColoring L f} := ⟨hp, hLA⟩
      rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
        assignWeight_def, hdom]
    · have hnmem : f ∉ {f | IsLabeledPartialColoring L f} := fun h ↦ hp h.1
      rw [Set.indicator_of_notMem hnmem, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
  rw [Finset.sum_congr rfl hc, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  have hsub : {f : PartialColorAssignment V q //
      f ∈ (Finset.univ.filter fun f : PartialColorAssignment V q ↦
        (Set.toFinite f.dom).toFinset = D).filter (SimpleGraph.IsPartialColoring L.graph)} ≃
      {f : PartialColorAssignment V q //
        f.dom = (D : Set V) ∧ SimpleGraph.IsPartialColoring L.graph f} :=
    Equiv.subtypeEquivRight fun f ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
      exact fun _ ↦ ⟨fun h ↦ by rw [← h, (Set.toFinite f.dom).coe_toFinset],
        fun h ↦ by ext x; simp [h]⟩
  have hcard : ((Finset.univ.filter fun f : PartialColorAssignment V q ↦
      (Set.toFinite f.dom).toFinset = D).filter (SimpleGraph.IsPartialColoring L.graph)).card =
      Polynomial.eval (q : ℤ) (L.graph.induce (D : Set V)).chromaticPolynomial := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr hsub,
      Nat.card_congr (SimpleGraph.partialColoringWithDomEquiv L.graph (D : Set V) (Fin q)),
      ← _root_.SimpleGraph.eval_chromaticPolynomial_natCast_eq_natCard
        (L.graph.induce (D : Set V)) q]
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, aeval_bivar_chromaticPoly]
  rw [← Int.cast_natCast (Finset.card _), hcard, mul_assoc]

/-- On `ofGraph G`, `labeledPartialChromaticFun` reduces to `partialChromaticFun G`. -/
@[simp] theorem labeledPartialChromaticFun_ofGraph (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) :
    labeledPartialChromaticFun (ChromaticallyLabeledGraph.ofGraph G) p q =
      partialChromaticFun G p q := by
  rw [labeledPartialChromaticFun_def, partialChromaticFun_def]
  exact congr_arg (fun P ↦ weightedSum q P p)
    (funext fun f ↦ propext (isLabeledPartialColoring_ofGraph G f))

/-- On `ofGraph G`, `labeledPartialChromaticPoly` reduces to `partialChromaticPoly G`. -/
@[simp] theorem labeledPartialChromaticPoly_ofGraph (G : _root_.SimpleGraph V) (q : ℕ) :
    labeledPartialChromaticPoly (ChromaticallyLabeledGraph.ofGraph G) q =
      partialChromaticPoly G q := by
  rw [labeledPartialChromaticPoly_def, partialChromaticPoly_def]
  exact congr_arg (weightedPoly q)
    (funext fun f ↦ propext (isLabeledPartialColoring_ofGraph G f))

/-- On `ofGraph G`, `labeledExtendableColoringFun` reduces to `extendableColoringFun G`. -/
@[simp] theorem labeledExtendableColoringFun_ofGraph (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) :
    labeledExtendableColoringFun (ChromaticallyLabeledGraph.ofGraph G) p q =
      extendableColoringFun G p q := by
  rw [labeledExtendableColoringFun_def, extendableColoringFun_def]
  exact congr_arg (fun P ↦ weightedSum q P p)
    (funext fun f ↦ propext (isLabeledExtendable_ofGraph G f))

/-- On `ofGraph G`, `labeledExtendableColoringPoly` reduces to `extendableColoringPoly G`. -/
@[simp] theorem labeledExtendableColoringPoly_ofGraph (G : _root_.SimpleGraph V) (q : ℕ) :
    labeledExtendableColoringPoly (ChromaticallyLabeledGraph.ofGraph G) q =
      extendableColoringPoly G q := by
  rw [labeledExtendableColoringPoly_def, extendableColoringPoly_def]
  exact congr_arg (weightedPoly q)
    (funext fun f ↦ propext (isLabeledExtendable_ofGraph G f))

/-- On `ofGraph G`, `labeledForcedColoringFun` reduces to `forcedColoringFun G`. -/
@[simp] theorem labeledForcedColoringFun_ofGraph (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) :
    labeledForcedColoringFun (ChromaticallyLabeledGraph.ofGraph G) p q =
      forcedColoringFun G p q := by
  rw [labeledForcedColoringFun_def, forcedColoringFun_def]
  exact congr_arg (fun P ↦ weightedSum q P p)
    (funext fun f ↦ propext (labeledForcesColoring_ofGraph G f))

/-- On `ofGraph G`, `labeledForcedColoringPoly` reduces to `forcedColoringPoly G`. -/
@[simp] theorem labeledForcedColoringPoly_ofGraph (G : _root_.SimpleGraph V) (q : ℕ) :
    labeledForcedColoringPoly (ChromaticallyLabeledGraph.ofGraph G) q =
      forcedColoringPoly G q := by
  rw [labeledForcedColoringPoly_def, forcedColoringPoly_def]
  exact congr_arg (weightedPoly q)
    (funext fun f ↦ propext (labeledForcesColoring_ofGraph G f))

/-- Splitting `weightedPoly` over a disjoint two-part predicate partition. -/
theorem weightedPoly_eq_add_of_partition [Finite V] (q : ℕ)
    {P Q R : PartialColorAssignment V q → Prop}
    (hiff : ∀ f, P f ↔ Q f ∨ R f) (hdisj : ∀ f, ¬ (Q f ∧ R f)) :
    weightedPoly q P = weightedPoly q Q + weightedPoly q R := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  simp only [weightedPoly_def, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hQ : Q f <;> by_cases hR : R f
  · exact (hdisj f ⟨hQ, hR⟩).elim
  · rw [Set.indicator_of_mem ((hiff f).mpr (Or.inl hQ)), Set.indicator_of_mem hQ,
      Set.indicator_of_notMem hR, add_zero]
  · rw [Set.indicator_of_mem ((hiff f).mpr (Or.inr hR)), Set.indicator_of_notMem hQ,
      Set.indicator_of_mem hR, zero_add]
  · rw [Set.indicator_of_notMem fun hP ↦ ((hiff f).mp hP).elim hQ hR,
      Set.indicator_of_notMem hQ, Set.indicator_of_notMem hR, add_zero]

private theorem labeled_partition {L : ChromaticallyLabeledGraph V} {v : V}
    (hv : v ∉ L.colored ∪ L.uncolored) {q : ℕ} (P : PartialColorAssignment V q → Prop) :
    (∀ f, (P f ∧ IsLabeledAssignment L f) ↔
      (P f ∧ IsLabeledAssignment (L.colorVertex v hv) f) ∨
      (P f ∧ IsLabeledAssignment (L.uncolorVertex v hv) f)) ∧
    (∀ f, ¬ ((P f ∧ IsLabeledAssignment (L.colorVertex v hv) f) ∧
      (P f ∧ IsLabeledAssignment (L.uncolorVertex v hv) f))) :=
  ⟨fun f ↦ by
      simp only [isLabeledAssignment_colorVertex_iff hv, isLabeledAssignment_uncolorVertex_iff hv]
      by_cases hvf : v ∈ f.dom <;> tauto,
    fun f ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ((isLabeledAssignment_uncolorVertex_iff hv f).mp h2).2
      ((isLabeledAssignment_colorVertex_iff hv f).mp h1).2⟩

/-- Evaluating `weightedPoly` when `P` selects partial colourings of fixed domain `D`. -/
theorem weightedPoly_of_dom_eq_isPartialColoring [Finite V]
    (G : _root_.SimpleGraph V) (D : Set V) (q : ℕ) (P : PartialColorAssignment V q → Prop)
    (hiff : ∀ f, P f ↔ f.dom = D ∧ SimpleGraph.IsPartialColoring G f) :
    weightedPoly q P =
      (1 - Polynomial.C (q : ℤ) * Polynomial.X) ^ (Nat.card V - D.ncard) *
        Polynomial.X ^ D.ncard *
        Polynomial.C (Polynomial.eval (q : ℤ) (G.induce D).chromaticPolynomial) := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  rw [weightedPoly_def, finsum_eq_sum_of_fintype]
  have hterm : ∀ f : PartialColorAssignment V q,
      {f | P f}.indicator (assignPolyWeight (Nat.card V) q) f =
      if f.dom = D ∧ SimpleGraph.IsPartialColoring G f then
        (1 - Polynomial.C (q : ℤ) * Polynomial.X) ^ (Nat.card V - D.ncard) *
          Polynomial.X ^ D.ncard
      else 0 := fun f ↦ by
    by_cases h : f.dom = D ∧ SimpleGraph.IsPartialColoring G f
    · rw [Set.indicator_of_mem ((hiff f).mpr h), ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
        assignPolyWeight_def, h.1, mul_comm]
    · rw [Set.indicator_of_notMem (fun hp ↦ h ((hiff f).mp hp)),
        ite_eq_right_iff.mpr fun hh ↦ (h hh).elim]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hsub : {f : PartialColorAssignment V q //
      f ∈ Finset.univ.filter fun f : PartialColorAssignment V q ↦
        f.dom = D ∧ SimpleGraph.IsPartialColoring G f} ≃
      {f : PartialColorAssignment V q // f.dom = D ∧ SimpleGraph.IsPartialColoring G f} :=
    Equiv.subtypeEquivRight fun f ↦ Finset.mem_filter_univ f
  have hcard : ((Finset.univ.filter fun f : PartialColorAssignment V q ↦
      f.dom = D ∧ SimpleGraph.IsPartialColoring G f).card : ℤ) =
      Polynomial.eval (q : ℤ) (G.induce D).chromaticPolynomial := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr hsub,
      Nat.card_congr (SimpleGraph.partialColoringWithDomEquiv G D (Fin q)),
      ← _root_.SimpleGraph.eval_chromaticPolynomial_natCast_eq_natCard (G.induce D) q]
  rw [← Polynomial.C_eq_natCast, mul_comm]; congr 1
  exact congrArg Polynomial.C (by convert hcard)

/-- Vertex-branching recurrence for `labeledPartialChromaticPoly` at an unlabelled vertex `v`. -/
theorem labeledPartialChromaticPoly_eq_add_color_uncolor (L : ChromaticallyLabeledGraph V)
    [Finite V] {v : V} (hv : v ∉ L.colored ∪ L.uncolored) (q : ℕ) :
    labeledPartialChromaticPoly L q =
      labeledPartialChromaticPoly (L.colorVertex v hv) q +
        labeledPartialChromaticPoly (L.uncolorVertex v hv) q := by
  obtain ⟨hiff, hdisj⟩ := labeled_partition hv (SimpleGraph.IsPartialColoring L.graph)
  exact weightedPoly_eq_add_of_partition q hiff hdisj

/-- Vertex-branching recurrence for `labeledPartialChromaticFun` at an unlabelled vertex `v`. -/
theorem labeledPartialChromaticFun_eq_add_color_uncolor (L : ChromaticallyLabeledGraph V)
    [Finite V] {v : V} (hv : v ∉ L.colored ∪ L.uncolored) (p : ℝ) (q : ℕ) :
    labeledPartialChromaticFun L p q =
      labeledPartialChromaticFun (L.colorVertex v hv) p q +
        labeledPartialChromaticFun (L.uncolorVertex v hv) p q := by
  rw [← aeval_labeledPartialChromaticPoly, labeledPartialChromaticPoly_eq_add_color_uncolor L hv q,
    map_add, aeval_labeledPartialChromaticPoly, aeval_labeledPartialChromaticPoly]

/-- Vertex-branching recurrence for `labeledPartialChromaticBivarPoly` at an unlabelled `v`. -/
theorem labeledPartialChromaticBivarPoly_eq_add_color_uncolor (L : ChromaticallyLabeledGraph V)
    [Finite V] {v : V} (hv : v ∉ L.colored ∪ L.uncolored) :
    labeledPartialChromaticBivarPoly L =
      labeledPartialChromaticBivarPoly (L.colorVertex v hv) +
        labeledPartialChromaticBivarPoly (L.uncolorVertex v hv) := by
  classical
  let term (D : Set V) : MvPolynomial (Fin 2) ℤ :=
    Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
        (L.graph.induce D).chromaticPolynomial * (MvPolynomial.X 0) ^ D.ncard *
      (1 - MvPolynomial.X 1 * MvPolynomial.X 0) ^ (Nat.card V - D.ncard)
  have hfin : ∀ T : Set (Set V), T.Finite := fun T ↦
    (Set.toFinite (Set.univ : Set V)).powerset.subset fun _ _ ↦ Set.subset_univ _
  let S := {D : Set V | L.colored ⊆ D ∧ D ⊆ Set.univ \ L.uncolored}
  let S₁ := {D : Set V | (L.colorVertex v hv).colored ⊆ D ∧
    D ⊆ Set.univ \ (L.colorVertex v hv).uncolored}
  let S₂ := {D : Set V | (L.uncolorVertex v hv).colored ⊆ D ∧
    D ⊆ Set.univ \ (L.uncolorVertex v hv).uncolored}
  have hS : S = S₁ ∪ S₂ := by
    ext D; simp only [S, S₁, S₂, Set.mem_ofPred_eq, mem_union,
      ChromaticallyLabeledGraph.colored_colorVertex,
      ChromaticallyLabeledGraph.uncolored_colorVertex,
      ChromaticallyLabeledGraph.colored_uncolorVertex,
      ChromaticallyLabeledGraph.uncolored_uncolorVertex, insert_subset_iff]
    refine ⟨fun ⟨hc, hu⟩ ↦ if hvD : v ∈ D then Or.inl ⟨⟨hvD, hc⟩, hu⟩
        else Or.inr ⟨hc, fun x hx ↦ ⟨mem_univ x, fun hxu ↦
          hxu.elim (fun h ↦ hvD (h ▸ hx)) (hu hx).2⟩⟩,
      fun h ↦ h.elim (fun ⟨⟨_, hc⟩, hu⟩ ↦ ⟨hc, hu⟩)
        (fun ⟨hc, hu⟩ ↦ ⟨hc, fun x hx ↦ ⟨mem_univ x, fun hxu ↦ (hu hx).2 (Or.inr hxu)⟩⟩)⟩
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun D h1 h2 ↦
    (h2.2 (h1.1 (mem_insert v L.colored))).2 (mem_insert v L.uncolored)
  rw [labeledPartialChromaticBivarPoly_def, labeledPartialChromaticBivarPoly_def,
    labeledPartialChromaticBivarPoly_def]
  change (∑ᶠ D ∈ S, term D) = (∑ᶠ D ∈ S₁, term D) + (∑ᶠ D ∈ S₂, term D)
  rw [hS, finsum_mem_union hdisj (hfin S₁) (hfin S₂)]

/-- **Totally chromatically labelled `PC` polynomial** (line 1526). -/
theorem labeledPartialChromaticPoly_of_isTotallyLabeled (L : ChromaticallyLabeledGraph V)
    [Finite V] (htot : L.IsTotallyLabeled) (q : ℕ) :
    labeledPartialChromaticPoly L q =
      (1 - Polynomial.C (q : ℤ) * Polynomial.X) ^ L.uncolored.ncard *
        Polynomial.X ^ (Nat.card V - L.uncolored.ncard) *
        Polynomial.C (Polynomial.eval (q : ℤ)
          (L.graph.induce (Set.univ \ L.uncolored)).chromaticPolynomial) := by
  have hsplit := ncard_sdiff_add_ncard_of_subset (subset_univ L.uncolored) (Set.toFinite _)
  rw [ncard_univ] at hsplit
  have hU1 : (Set.univ \ L.uncolored).ncard = Nat.card V - L.uncolored.ncard := by omega
  have hU2 : Nat.card V - (Set.univ \ L.uncolored).ncard = L.uncolored.ncard := by omega
  rw [labeledPartialChromaticPoly_def,
    weightedPoly_of_dom_eq_isPartialColoring L.graph (Set.univ \ L.uncolored) q
      (IsLabeledPartialColoring L) (fun f ↦ by
        rw [isLabeledPartialColoring_iff, isLabeledAssignment_of_isTotallyLabeled htot f,
          L.colored_eq_compl_of_isTotallyLabeled htot, and_comm]),
    hU2, hU1]

/-- **Totally chromatically labelled `PC` evaluation** (line 1526). -/
theorem labeledPartialChromaticFun_of_isTotallyLabeled (L : ChromaticallyLabeledGraph V)
    [Finite V] (htot : L.IsTotallyLabeled) (p : ℝ) (q : ℕ) :
    labeledPartialChromaticFun L p q =
      (1 - (q : ℝ) * p) ^ L.uncolored.ncard * p ^ (Nat.card V - L.uncolored.ncard) *
        ((Polynomial.eval (q : ℤ)
          (L.graph.induce (Set.univ \ L.uncolored)).chromaticPolynomial : ℤ) : ℝ) := by
  rw [← aeval_labeledPartialChromaticPoly, labeledPartialChromaticPoly_of_isTotallyLabeled L htot q]
  simp

/-- **Unweighted joint-probability recurrence for `EC` (polynomial form)** (line 1546). -/
theorem labeledExtendableColoringPoly_eq_add_color_uncolor (L : ChromaticallyLabeledGraph V)
    [Finite V] {v : V} (hv : v ∉ L.colored ∪ L.uncolored) (q : ℕ) :
    labeledExtendableColoringPoly L q =
      labeledExtendableColoringPoly (L.colorVertex v hv) q +
        labeledExtendableColoringPoly (L.uncolorVertex v hv) q := by
  obtain ⟨hiff, hdisj⟩ := labeled_partition hv (IsExtendable L.graph)
  exact weightedPoly_eq_add_of_partition q hiff hdisj

/-- **Unweighted joint-probability recurrence for `EC`** (line 1546). -/
theorem labeledExtendableColoringFun_eq_add_color_uncolor (L : ChromaticallyLabeledGraph V)
    [Finite V] {v : V} (hv : v ∉ L.colored ∪ L.uncolored) (p : ℝ) (q : ℕ) :
    labeledExtendableColoringFun L p q =
      labeledExtendableColoringFun (L.colorVertex v hv) p q +
        labeledExtendableColoringFun (L.uncolorVertex v hv) p q := by
  rw [← aeval_labeledExtendableColoringPoly,
    labeledExtendableColoringPoly_eq_add_color_uncolor L hv q, map_add,
    aeval_labeledExtendableColoringPoly, aeval_labeledExtendableColoringPoly]

/-- **Unweighted joint-probability recurrence for `FC` (polynomial form)** (line 1585). -/
theorem labeledForcedColoringPoly_eq_add_color_uncolor (L : ChromaticallyLabeledGraph V)
    [Finite V] {v : V} (hv : v ∉ L.colored ∪ L.uncolored) (q : ℕ) :
    labeledForcedColoringPoly L q =
      labeledForcedColoringPoly (L.colorVertex v hv) q +
        labeledForcedColoringPoly (L.uncolorVertex v hv) q := by
  obtain ⟨hiff, hdisj⟩ := labeled_partition hv (ForcesColoring L.graph)
  exact weightedPoly_eq_add_of_partition q hiff hdisj

/-- **Unweighted joint-probability recurrence for `FC`** (line 1585). -/
theorem labeledForcedColoringFun_eq_add_color_uncolor (L : ChromaticallyLabeledGraph V)
    [Finite V] {v : V} (hv : v ∉ L.colored ∪ L.uncolored) (p : ℝ) (q : ℕ) :
    labeledForcedColoringFun L p q =
      labeledForcedColoringFun (L.colorVertex v hv) p q +
        labeledForcedColoringFun (L.uncolorVertex v hv) p q := by
  rw [← aeval_labeledForcedColoringPoly, labeledForcedColoringPoly_eq_add_color_uncolor L hv q,
    map_add, aeval_labeledForcedColoringPoly, aeval_labeledForcedColoringPoly]

private lemma fin1_opt_fin2_univ :
    (Finset.univ : Finset (Fin 1 → Option (Fin 2))) =
      {fun _ ↦ none, fun _ ↦ some 0, fun _ ↦ some 1} := by
  ext φ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases h : φ 0 with
  | none => left; funext x; fin_cases x; exact h
  | some c =>
    fin_cases c
    · right; left; funext x; fin_cases x; exact h
    · right; right; funext x; fin_cases x; exact h

private theorem finOne_two_partialAssignments_eval
    (P : PartialColorAssignment (Fin 1) 2 → Prop)
    (h0 : ¬ P (PartialAssignment.empty : PartialColorAssignment (Fin 1) 2))
    (h1 : ∀ c : Fin 2, P { dom := Set.univ, assign := fun _ ↦ c }) :
    weightedSum 2 P (1 / 4 : ℝ) = 1 / 2 := by
  classical
  cases nonempty_fintype (PartialColorAssignment (Fin 1) 2)
  let e := PartialAssignment.toOptionEquiv (Fin 1) (Fin 2)
  rw [weightedSum_def, finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.symm, fin1_opt_fin2_univ]
  have he0 : e.symm (fun _ ↦ none) = PartialAssignment.empty :=
    PartialAssignment.ext_assign (by ext x; simp [e]) fun _ hx ↦ by simp [e] at hx
  have he1 : e.symm (fun _ ↦ some 0) = { dom := Set.univ, assign := fun _ ↦ (0 : Fin 2) } :=
    PartialAssignment.ext_assign (by ext x; simp [e]) fun _ _ ↦ rfl
  have he2 : e.symm (fun _ ↦ some 1) = { dom := Set.univ, assign := fun _ ↦ (1 : Fin 2) } :=
    PartialAssignment.ext_assign (by ext x; simp [e]) fun _ _ ↦ rfl
  rw [Finset.sum_insert (by simp [funext_iff]),
    Finset.sum_insert (by simp [funext_iff]),
    Finset.sum_singleton, he0, he1, he2,
    Set.indicator_of_notMem h0, Set.indicator_of_mem (h1 0), Set.indicator_of_mem (h1 1)]
  simp [assignWeight_def]; norm_num

/-- **Counterexample to the printed weighted joint-probability recurrence for `EC`**. -/
theorem labeledExtendableColoringFun_printed_weighted_ne :
    let L := ChromaticallyLabeledGraph.ofGraph (⊥ : _root_.SimpleGraph (Fin 1))
    let hv : (0 : Fin 1) ∉ L.colored ∪ L.uncolored := by simp [L]
    labeledExtendableColoringFun L (1 / 4 : ℝ) 2 ≠
      (2 : ℝ) * (1 / 4 : ℝ) * labeledExtendableColoringFun (L.colorVertex 0 hv) (1 / 4 : ℝ) 2 +
        (1 - (2 : ℝ) * (1 / 4 : ℝ)) *
          labeledExtendableColoringFun (L.uncolorVertex 0 hv) (1 / 4 : ℝ) 2 := by
  intro L hv
  have hC : labeledExtendableColoringFun (L.colorVertex 0 hv) (1 / 4 : ℝ) 2 = 1 / 2 := by
    rw [labeledExtendableColoringFun_def]
    exact finOne_two_partialAssignments_eval _ (fun h ↦ by simp [L] at h) fun c ↦
      ⟨(isExtendable_iff_exists_coloring _ _).mpr
          ⟨_root_.SimpleGraph.Coloring.mk (fun _ ↦ c) (fun h ↦ False.elim h), le_rfl⟩,
        by simp [L]⟩
  have hU : labeledExtendableColoringFun (L.uncolorVertex 0 hv) (1 / 4 : ℝ) 2 = 1 / 2 := by
    classical
    cases nonempty_fintype (PartialColorAssignment (Fin 1) 2)
    rw [labeledExtendableColoringFun_def, weightedSum_def, finsum_eq_sum_of_fintype]
    let e := PartialAssignment.toOptionEquiv (Fin 1) (Fin 2)
    rw [← Equiv.sum_comp e.symm, fin1_opt_fin2_univ]
    have h0 : ∀ c : Fin 2, ¬ IsLabeledExtendable (L.uncolorVertex 0 hv)
        (e.symm (fun _ : Fin 1 ↦ some c)) := fun c h ↦
      (h.2.2 (by simp [e] : (0 : Fin 1) ∈ (e.symm (fun _ : Fin 1 ↦ some c)).dom)).2 (by simp [L])
    have he : IsLabeledExtendable (L.uncolorVertex 0 hv) (e.symm (fun _ : Fin 1 ↦ none)) :=
      ⟨(isExtendable_iff_exists_coloring _ _).mpr
          ⟨_root_.SimpleGraph.Coloring.mk (fun _ ↦ 0) (fun h ↦ False.elim h),
            ⟨by simp [e], fun ⟨x, hx⟩ ↦ by simp [e] at hx⟩⟩, by simp [L, e]⟩
    rw [Finset.sum_insert (by simp [funext_iff]),
      Finset.sum_insert (by simp [funext_iff]),
      Finset.sum_singleton,
      Set.indicator_of_mem he, Set.indicator_of_notMem (h0 0), Set.indicator_of_notMem (h0 1)]
    have hdom : (e.symm (fun _ : Fin 1 ↦ none)).dom = ∅ := by ext x; simp [e]
    simp [assignWeight_def, hdom]; norm_num
  have hL : labeledExtendableColoringFun L (1 / 4 : ℝ) 2 = 1 := by
    rw [labeledExtendableColoringFun_eq_add_color_uncolor L hv (1 / 4 : ℝ) 2, hC, hU]; norm_num
  rw [hL, hC, hU]; norm_num

/-- **Counterexample to the printed weighted joint-probability recurrence for `FC`**. -/
theorem labeledForcedColoringFun_printed_weighted_ne :
    let L := ChromaticallyLabeledGraph.ofGraph (⊥ : _root_.SimpleGraph (Fin 1))
    let hv : (0 : Fin 1) ∉ L.colored ∪ L.uncolored := by simp [L]
    labeledForcedColoringFun L (1 / 4 : ℝ) 2 ≠
      (2 : ℝ) * (1 / 4 : ℝ) * labeledForcedColoringFun (L.colorVertex 0 hv) (1 / 4 : ℝ) 2 +
        (1 - (2 : ℝ) * (1 / 4 : ℝ)) *
          labeledForcedColoringFun (L.uncolorVertex 0 hv) (1 / 4 : ℝ) 2 := by
  intro L hv
  have hL : labeledForcedColoringFun L (1 / 4 : ℝ) 2 = 1 / 2 := by
    rw [labeledForcedColoringFun_ofGraph, forcedColoringFun_bot_fin_of_two_le 1 (1 / 4 : ℝ) le_rfl]
    norm_num
  have hC : labeledForcedColoringFun (L.colorVertex 0 hv) (1 / 4 : ℝ) 2 = 1 / 2 := by
    rw [labeledForcedColoringFun_def]
    exact finOne_two_partialAssignments_eval _ (fun h ↦ by simp [L] at h) fun c ↦
      ⟨⟨{ dom := Set.univ, assign := fun _ ↦ c }, ForcesTo.refl _, rfl,
          SimpleGraph.isPartialColoring_iff_adj_ne.mpr fun _ _ h ↦ False.elim h⟩, by simp [L]⟩
  have hU : labeledForcedColoringFun (L.uncolorVertex 0 hv) (1 / 4 : ℝ) 2 = 0 := by
    have hadd := labeledForcedColoringFun_eq_add_color_uncolor L hv (1 / 4 : ℝ) 2; linarith
  rw [hL, hC, hU]; norm_num

/-- Conditional probability weight of `f : PartialColorAssignment V q` given
$C \subseteq \mathrm{dom}\,f \subseteq V \setminus U$. -/
noncomputable def condAssignWeight (L : ChromaticallyLabeledGraph V) (p : ℝ) (q : ℕ)
    (f : PartialColorAssignment V q) : ℝ :=
  ((q : ℝ)⁻¹) ^ L.colored.ncard * p ^ (f.dom.ncard - L.colored.ncard) *
    (1 - (q : ℝ) * p) ^ (Nat.card V - f.dom.ncard - L.uncolored.ncard)

/-- Unfolding characterization of `condAssignWeight`. -/
theorem condAssignWeight_def (L : ChromaticallyLabeledGraph V) (p : ℝ) (q : ℕ)
    (f : PartialColorAssignment V q) :
    condAssignWeight L p q f = ((q : ℝ)⁻¹) ^ L.colored.ncard *
      p ^ (f.dom.ncard - L.colored.ncard) *
      (1 - (q : ℝ) * p) ^ (Nat.card V - f.dom.ncard - L.uncolored.ncard) := by rfl

/-- On `ofGraph G`, `condAssignWeight` equals `assignWeight (Nat.card V) p q`. -/
@[simp] theorem condAssignWeight_ofGraph (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ)
    (f : PartialColorAssignment V q) :
    condAssignWeight (ChromaticallyLabeledGraph.ofGraph G) p q f =
      assignWeight (Nat.card V) p q f := by simp [condAssignWeight_def, assignWeight_def]

/-- Conditional expectation sum over partial $q$-assignments satisfying `P` and
`IsLabeledAssignment L`. -/
noncomputable def condWeightedSum (L : ChromaticallyLabeledGraph V) (q : ℕ)
    (P : PartialColorAssignment V q → Prop) (p : ℝ) : ℝ :=
  ∑ᶠ f : PartialColorAssignment V q,
    {f | P f ∧ IsLabeledAssignment L f}.indicator (condAssignWeight L p q) f

/-- Unfolding characterization of `condWeightedSum`. -/
theorem condWeightedSum_def (L : ChromaticallyLabeledGraph V) (q : ℕ)
    (P : PartialColorAssignment V q → Prop) (p : ℝ) :
    condWeightedSum L q P p = ∑ᶠ f : PartialColorAssignment V q,
      {f | P f ∧ IsLabeledAssignment L f}.indicator (condAssignWeight L p q) f := by rfl

/-- Conditional extendable colouring function $\mathrm{EC}_{\mathrm{cond}}(L; p, q)$. -/
noncomputable def condExtendableColoringFun (L : ChromaticallyLabeledGraph V) (p : ℝ)
    (q : ℕ) : ℝ := condWeightedSum L q (IsExtendable L.graph) p

/-- Unfolding characterization of `condExtendableColoringFun`. -/
theorem condExtendableColoringFun_def (L : ChromaticallyLabeledGraph V) (p : ℝ) (q : ℕ) :
    condExtendableColoringFun L p q = condWeightedSum L q (IsExtendable L.graph) p := by rfl

/-- On `ofGraph G`, `condExtendableColoringFun` equals `extendableColoringFun G`. -/
@[simp] theorem condExtendableColoringFun_ofGraph (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) :
    condExtendableColoringFun (ChromaticallyLabeledGraph.ofGraph G) p q =
      extendableColoringFun G p q := by
  rw [condExtendableColoringFun_def, condWeightedSum_def, extendableColoringFun_def,
    weightedSum_def]
  refine finsum_congr fun f ↦ ?_
  simp only [ChromaticallyLabeledGraph.graph_ofGraph, isLabeledAssignment_ofGraph, and_true]
  congr 1; exact funext (condAssignWeight_ofGraph G p q)

/-- Conditional forced colouring function $\mathrm{FC}_{\mathrm{cond}}(L; p, q)$. -/
noncomputable def condForcedColoringFun (L : ChromaticallyLabeledGraph V) (p : ℝ) (q : ℕ) : ℝ :=
  condWeightedSum L q (ForcesColoring L.graph) p

/-- Unfolding characterization of `condForcedColoringFun`. -/
theorem condForcedColoringFun_def (L : ChromaticallyLabeledGraph V) (p : ℝ) (q : ℕ) :
    condForcedColoringFun L p q = condWeightedSum L q (ForcesColoring L.graph) p := by rfl

/-- On `ofGraph G`, `condForcedColoringFun` equals `forcedColoringFun G`. -/
@[simp] theorem condForcedColoringFun_ofGraph (G : _root_.SimpleGraph V) (p : ℝ) (q : ℕ) :
    condForcedColoringFun (ChromaticallyLabeledGraph.ofGraph G) p q =
      forcedColoringFun G p q := by
  rw [condForcedColoringFun_def, condWeightedSum_def, forcedColoringFun_def, weightedSum_def]
  refine finsum_congr fun f ↦ ?_
  simp only [ChromaticallyLabeledGraph.graph_ofGraph, isLabeledAssignment_ofGraph, and_true]
  congr 1; exact funext (condAssignWeight_ofGraph G p q)

private theorem scale_mul_condAssignWeight [Finite V] {L : ChromaticallyLabeledGraph V} {q : ℕ}
    {f : PartialColorAssignment V q} (hf : IsLabeledAssignment L f) (p : ℝ) (hq : 1 ≤ q) :
    ((q : ℝ) * p) ^ L.colored.ncard * (1 - (q : ℝ) * p) ^ L.uncolored.ncard *
        condAssignWeight L p q f =
      assignWeight (Nat.card V) p q f := by
  have hC_le : L.colored.ncard ≤ f.dom.ncard := ncard_le_ncard hf.1 (Set.toFinite _)
  have hU_le : L.uncolored.ncard ≤ Nat.card V - f.dom.ncard := by
    have h1 := ncard_le_ncard hf.2 (Set.toFinite _)
    have h2 := ncard_sdiff_add_ncard_of_subset (subset_univ L.uncolored) (Set.toFinite _)
    rw [ncard_univ] at h2; omega
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [condAssignWeight_def, assignWeight_def, mul_pow]
  calc ((q : ℝ) ^ L.colored.ncard * p ^ L.colored.ncard) * (1 - (q : ℝ) * p) ^ L.uncolored.ncard *
        (((q : ℝ)⁻¹) ^ L.colored.ncard * p ^ (f.dom.ncard - L.colored.ncard) *
          (1 - (q : ℝ) * p) ^ (Nat.card V - f.dom.ncard - L.uncolored.ncard))
      = (((q : ℝ) * (q : ℝ)⁻¹) ^ L.colored.ncard) *
          (p ^ L.colored.ncard * p ^ (f.dom.ncard - L.colored.ncard)) *
          ((1 - (q : ℝ) * p) ^ L.uncolored.ncard *
            (1 - (q : ℝ) * p) ^ (Nat.card V - f.dom.ncard - L.uncolored.ncard)) := by
          rw [mul_pow]; ring
    _ = p ^ f.dom.ncard * (1 - (q : ℝ) * p) ^ (Nat.card V - f.dom.ncard) := by
        rw [mul_inv_cancel₀ hq0, one_pow, one_mul, ← pow_add, ← pow_add,
          Nat.add_sub_of_le hC_le, Nat.add_sub_of_le hU_le]

private theorem scale_mul_condWeightedSum [Finite V] (L : ChromaticallyLabeledGraph V) {q : ℕ}
    (P : PartialColorAssignment V q → Prop) (p : ℝ) (hq : 1 ≤ q) :
    ((q : ℝ) * p) ^ L.colored.ncard * (1 - (q : ℝ) * p) ^ L.uncolored.ncard *
        condWeightedSum L q P p =
      weightedSum q (fun f ↦ P f ∧ IsLabeledAssignment L f) p := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  rw [condWeightedSum_def, weightedSum_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases h : P f ∧ IsLabeledAssignment L f
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, scale_mul_condAssignWeight h.2 p hq]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

/-- Scaling connecting `condExtendableColoringFun` and `labeledExtendableColoringFun`. -/
theorem scale_mul_condExtendableColoringFun_eq (L : ChromaticallyLabeledGraph V) [Finite V]
    (p : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ((q : ℝ) * p) ^ L.colored.ncard * (1 - (q : ℝ) * p) ^ L.uncolored.ncard *
        condExtendableColoringFun L p q =
      labeledExtendableColoringFun L p q := scale_mul_condWeightedSum L (IsExtendable L.graph) p hq

/-- Scaling connecting `condForcedColoringFun` and `labeledForcedColoringFun`. -/
theorem scale_mul_condForcedColoringFun_eq (L : ChromaticallyLabeledGraph V) [Finite V]
    (p : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ((q : ℝ) * p) ^ L.colored.ncard * (1 - (q : ℝ) * p) ^ L.uncolored.ncard *
        condForcedColoringFun L p q =
      labeledForcedColoringFun L p q := scale_mul_condWeightedSum L (ForcesColoring L.graph) p hq

private theorem condWeightedSum_eq_weighted_add_color_uncolor [Finite V]
    (L : ChromaticallyLabeledGraph V) {v : V} (hv : v ∉ L.colored ∪ L.uncolored) {q : ℕ}
    (P : PartialColorAssignment V q → Prop) (p : ℝ) (hq : 1 ≤ q) :
    condWeightedSum L q P p = (q : ℝ) * p * condWeightedSum (L.colorVertex v hv) q P p +
      (1 - (q : ℝ) * p) * condWeightedSum (L.uncolorVertex v hv) q P p := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype (PartialColorAssignment V q)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCcard : (L.colorVertex v hv).colored.ncard = L.colored.ncard + 1 := by
    rw [ChromaticallyLabeledGraph.colored_colorVertex,
      ncard_insert_of_notMem (fun h ↦ hv (Or.inl h)) (Set.toFinite _)]
  have hUcard : (L.uncolorVertex v hv).uncolored.ncard = L.uncolored.ncard + 1 := by
    rw [ChromaticallyLabeledGraph.uncolored_uncolorVertex,
      ncard_insert_of_notMem (fun h ↦ hv (Or.inr h)) (Set.toFinite _)]
  rw [condWeightedSum_def, condWeightedSum_def, condWeightedSum_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hPf : P f <;> by_cases hLf : IsLabeledAssignment L f
  · by_cases hvf : v ∈ f.dom
    · have h1 : P f ∧ IsLabeledAssignment (L.colorVertex v hv) f :=
        ⟨hPf, (isLabeledAssignment_colorVertex_iff hv f).mpr ⟨hLf, hvf⟩⟩
      have h2 : ¬ (P f ∧ IsLabeledAssignment (L.uncolorVertex v hv) f) := fun h ↦
        ((isLabeledAssignment_uncolorVertex_iff hv f).mp h.2).2 hvf
      have hC_lt : L.colored.ncard < f.dom.ncard := by
        have := ncard_le_ncard h1.2.1 (Set.toFinite _); rw [hCcard] at this; omega
      have hwt : (q : ℝ) * p * condAssignWeight (L.colorVertex v hv) p q f =
          condAssignWeight L p q f := by
        rw [condAssignWeight_def, condAssignWeight_def, hCcard,
          ChromaticallyLabeledGraph.uncolored_colorVertex, pow_succ',
          show f.dom.ncard - (L.colored.ncard + 1) = f.dom.ncard - L.colored.ncard - 1 by omega]
        calc (q : ℝ) * p * (((q : ℝ)⁻¹ * ((q : ℝ)⁻¹) ^ L.colored.ncard) *
              p ^ (f.dom.ncard - L.colored.ncard - 1) *
              (1 - (q : ℝ) * p) ^ (Nat.card V - f.dom.ncard - L.uncolored.ncard))
            = ((q : ℝ) * (q : ℝ)⁻¹) * ((q : ℝ)⁻¹) ^ L.colored.ncard *
                (p * p ^ (f.dom.ncard - L.colored.ncard - 1)) *
                (1 - (q : ℝ) * p) ^ (Nat.card V - f.dom.ncard - L.uncolored.ncard) := by ring
          _ = condAssignWeight L p q f := by
              rw [condAssignWeight_def, mul_inv_cancel₀ hq0, one_mul, ← pow_succ',
                Nat.sub_add_cancel (Nat.sub_pos_of_lt hC_lt)]
      rw [Set.indicator_of_mem (show f ∈ {f | P f ∧ IsLabeledAssignment L f} from ⟨hPf, hLf⟩),
        Set.indicator_of_mem (show f ∈ {f | P f ∧ IsLabeledAssignment (L.colorVertex v hv) f}
          from h1),
        Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment (L.uncolorVertex v hv) f}
          from h2),
        mul_zero, add_zero, hwt]
    · have h1 : ¬ (P f ∧ IsLabeledAssignment (L.colorVertex v hv) f) := fun h ↦
        hvf ((isLabeledAssignment_colorVertex_iff hv f).mp h.2).2
      have h2 : P f ∧ IsLabeledAssignment (L.uncolorVertex v hv) f :=
        ⟨hPf, (isLabeledAssignment_uncolorVertex_iff hv f).mpr ⟨hLf, hvf⟩⟩
      have hU_lt : L.uncolored.ncard < Nat.card V - f.dom.ncard := by
        have hsub : (L.uncolorVertex v hv).uncolored ⊆ Set.univ \ f.dom := fun x hx ↦
          ⟨mem_univ x, fun hxf ↦ ((isLabeledAssignment_iff.mp h2.2).2 hxf).2 hx⟩
        have := ncard_le_ncard hsub (Set.toFinite _)
        have hsdiff := ncard_sdiff_add_ncard_of_subset (subset_univ f.dom) (Set.toFinite _)
        rw [ncard_univ] at hsdiff; rw [hUcard] at this; omega
      have hwt : (1 - (q : ℝ) * p) * condAssignWeight (L.uncolorVertex v hv) p q f =
          condAssignWeight L p q f := by
        rw [condAssignWeight_def, condAssignWeight_def,
          ChromaticallyLabeledGraph.colored_uncolorVertex, hUcard,
          show Nat.card V - f.dom.ncard - (L.uncolored.ncard + 1) =
            Nat.card V - f.dom.ncard - L.uncolored.ncard - 1 by omega]
        calc (1 - (q : ℝ) * p) * (((q : ℝ)⁻¹) ^ L.colored.ncard *
              p ^ (f.dom.ncard - L.colored.ncard) *
              (1 - (q : ℝ) * p) ^ (Nat.card V - f.dom.ncard - L.uncolored.ncard - 1))
            = ((q : ℝ)⁻¹) ^ L.colored.ncard * p ^ (f.dom.ncard - L.colored.ncard) *
                ((1 - (q : ℝ) * p) *
                  (1 - (q : ℝ) * p) ^ (Nat.card V - f.dom.ncard - L.uncolored.ncard - 1)) := by ring
          _ = condAssignWeight L p q f := by
              rw [condAssignWeight_def, ← pow_succ', Nat.sub_add_cancel (Nat.sub_pos_of_lt hU_lt)]
      rw [Set.indicator_of_mem (show f ∈ {f | P f ∧ IsLabeledAssignment L f} from ⟨hPf, hLf⟩),
        Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment (L.colorVertex v hv) f}
          from h1),
        Set.indicator_of_mem (show f ∈ {f | P f ∧ IsLabeledAssignment (L.uncolorVertex v hv) f}
          from h2),
        mul_zero, zero_add, hwt]
  · rw [Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment L f} from
        fun h ↦ hLf h.2),
      Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment (L.colorVertex v hv) f} from
        fun h ↦ hLf ((isLabeledAssignment_colorVertex_iff hv f).mp h.2).1),
      Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment (L.uncolorVertex v hv) f}
        from fun h ↦ hLf ((isLabeledAssignment_uncolorVertex_iff hv f).mp h.2).1),
      mul_zero, mul_zero, add_zero]
  · simp only [Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment L f} from
        fun h ↦ hPf h.1),
      Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment (L.colorVertex v hv) f} from
        fun h ↦ hPf h.1),
      Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment (L.uncolorVertex v hv) f}
        from fun h ↦ hPf h.1),
      mul_zero, add_zero]
  · simp only [Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment L f} from
        fun h ↦ hPf h.1),
      Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment (L.colorVertex v hv) f} from
        fun h ↦ hPf h.1),
      Set.indicator_of_notMem (show f ∉ {f | P f ∧ IsLabeledAssignment (L.uncolorVertex v hv) f}
        from fun h ↦ hPf h.1),
      mul_zero, add_zero]

/-- Weighted vertex-branching recurrence for conditional extendable colouring `EC_cond` when
`1 ≤ q`. -/
theorem condExtendableColoringFun_eq_weighted_add_color_uncolor
    (L : ChromaticallyLabeledGraph V) [Finite V] {v : V} (hv : v ∉ L.colored ∪ L.uncolored)
    (p : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    condExtendableColoringFun L p q =
      (q : ℝ) * p * condExtendableColoringFun (L.colorVertex v hv) p q +
        (1 - (q : ℝ) * p) * condExtendableColoringFun (L.uncolorVertex v hv) p q := by
  simpa [condExtendableColoringFun_def] using
    condWeightedSum_eq_weighted_add_color_uncolor L hv (IsExtendable L.graph) p hq

/-- Weighted vertex-branching recurrence for conditional forced colouring `FC_cond` when
`1 ≤ q`. -/
theorem condForcedColoringFun_eq_weighted_add_color_uncolor
    (L : ChromaticallyLabeledGraph V) [Finite V] {v : V} (hv : v ∉ L.colored ∪ L.uncolored)
    (p : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    condForcedColoringFun L p q =
      (q : ℝ) * p * condForcedColoringFun (L.colorVertex v hv) p q +
        (1 - (q : ℝ) * p) * condForcedColoringFun (L.uncolorVertex v hv) p q := by
  simpa [condForcedColoringFun_def] using
    condWeightedSum_eq_weighted_add_color_uncolor L hv (ForcesColoring L.graph) p hq

end LabeledPolynomials

end Papers.arxiv_2406_15746
