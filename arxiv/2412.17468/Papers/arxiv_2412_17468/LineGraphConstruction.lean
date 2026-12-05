module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesun Shin, Eunjoo Jeon, Taewon Cho,
   Namkyeong Cho, Youngjune Gwon, "Line Graph Vietoris-Rips Persistence Diagram for Topological
   Graph Representation Learning", arXiv:2412.17468 (v1), https://arxiv.org/abs/2412.17468v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Sym.Sym2

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Logic.Encodable.Basic

/-!
# Line Graph Construction, Injectivity of $t_\phi$, and LGVR Pipeline

This module formalizes the foundational constructions of Sections 5.1–5.3 of Shin, Jeon, Cho,
Cho, and Gwon (*Line Graph Vietoris-Rips Persistence Diagram for Topological Graph Representation
Learning*, `arXiv:2412.17468v1`), under standard Lean axioms:

1. **Line graphs and colored line graphs**: Mathlib's `SimpleGraph.lineGraph` on `G.edgeSet`,
   the colored edge map `coloredEdge`, the colored edge multiset `coloredEdgeMultiset`
   ($E^{\mathcal{C}}(G)$), and the colored line graph node coloring `coloredLineGraphColor`
   ($(L_G, \mathcal{C}^h)$).
2. **Feature map $\phi$ and transformation $t_\phi$**: the symmetric-pair embedding `phiMap`
   mapping $\{\{x, y\}\}$ to $(x + \eta m(x) + y + \eta m(y), |x + \eta m(x) - y - \eta m(y)|)$,
   its concatenated vector form `phiMapVec`, and the induced line graph colorings `tPhi` and
   `tPhiVec`.
3. **Injectivity under a countable feature universe**: `exists_uncountable_eta_phiMap_injOn`,
   `lem_injectivity`, and `lem_injectivity_sym2` show that for every dimension `N : ℕ` and every
   countable node-feature set `χ : Set (Fin N → ℝ)`, there exist `m : (Fin N → ℝ) → (Fin N → ℝ)`
   and uncountably many `η > 0` such that the perturbed feature set $\tilde{\chi}$ is countable
   and `phiMap m η` is injective on unordered pairs of features from `χ`.
4. **Algorithm 1 building blocks**: the line graph embedding `completeLineEmbedding` into
   $L_{K_V}$, zero-padding `zeroPadLineColor` onto virtual edges, the GIN message-passing layer
   `ginNodeLayer`, the end-to-end Algorithm 1 edge filtration pipeline `lgvrEdgeFiltration`, the
   Vietoris–Rips edge filtration matrix `edgeFiltrationMatrix`, and the quadratic classification
   loss `lgvrLoss` together with `lgvrLoss_nonneg` and `lgvrLoss_le_of_bounds`.

## Main declarations

- `Papers.arxiv_2412_17468.lineGraph_adj_iff`,
  `Papers.arxiv_2412_17468.instDecidableRelLineGraphAdj`.
- `Papers.arxiv_2412_17468.coloredEdge`, `Papers.arxiv_2412_17468.coloredEdgeSub`,
  `Papers.arxiv_2412_17468.coloredEdgeMultiset`,
  `Papers.arxiv_2412_17468.coloredLineGraphColor`.
- `Papers.arxiv_2412_17468.phiMap`, `Papers.arxiv_2412_17468.phiMapVec`,
  `Papers.arxiv_2412_17468.tPhi`, `Papers.arxiv_2412_17468.tPhiVec`.
- `Papers.arxiv_2412_17468.exists_uncountable_eta_phiMap_injOn`,
  `Papers.arxiv_2412_17468.lem_injectivity`,
  `Papers.arxiv_2412_17468.lem_injectivity_sym2`.
- `Papers.arxiv_2412_17468.completeLineEmbedding`,
  `Papers.arxiv_2412_17468.zeroPadLineColor`,
  `Papers.arxiv_2412_17468.ginNodeLayer`,
  `Papers.arxiv_2412_17468.lgvrEdgeFiltration`,
  `Papers.arxiv_2412_17468.edgeFiltrationMatrix`,
  `Papers.arxiv_2412_17468.lgvrLoss`,
  `Papers.arxiv_2412_17468.lgvrLoss_nonneg`,
  `Papers.arxiv_2412_17468.lgvrLoss_le_of_bounds`.

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`):

- Section 3 (Notations): $E^{\mathcal{C}}(G)$ formalized as `coloredEdgeMultiset`.
- Section 5.1, Definition of line graph: characterized via `SimpleGraph.lineGraph` and
  `lineGraph_adj_iff`.
- Section 5.1, Definition of colored line graph: `coloredLineGraphColor`.
- Section 5.1, Construction of $t_\phi$: `phiMap`, `phiMapVec`, `tPhi`, `tPhiVec`.
- Section 5.2, Algorithm 1 (Line Graph Vietoris-Rips Persistence Diagram): `completeLineEmbedding`,
  `zeroPadLineColor`, `ginNodeLayer`, `lgvrEdgeFiltration`, `edgeFiltrationMatrix`, `lgvrLoss`.
- Section 5.3, Lemma on injectivity of $\phi$: `exists_uncountable_eta_phiMap_injOn`,
  `lem_injectivity`, `lem_injectivity_sym2`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2412_17468

/-! ### Line Graphs and Colored Line Graphs -/

section ColoredLineGraph

/-- Two edges `s(u₁, u₂)` and `s(v₁, v₂)` of `G` are adjacent in `G.lineGraph` if and only if they
are distinct and share at least one endpoint. -/
theorem lineGraph_adj_iff {V : Type*} (G : SimpleGraph V) {u₁ u₂ v₁ v₂ : V}
    (hu : G.Adj u₁ u₂) (hv : G.Adj v₁ v₂) :
    G.lineGraph.Adj ⟨s(u₁, u₂), hu⟩ ⟨s(v₁, v₂), hv⟩ ↔
      s(u₁, u₂) ≠ s(v₁, v₂) ∧ (u₁ = v₁ ∨ u₁ = v₂ ∨ u₂ = v₁ ∨ u₂ = v₂) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  simp only [ne_eq, Subtype.ext_iff, Sym2.mem_iff]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨w, hw₁, hw₂⟩ ↦ by rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl <;> tauto, ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact ⟨u₁, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨u₁, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨u₂, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨u₂, Or.inr rfl, Or.inr rfl⟩

/-- Computable decidability of adjacency in `G.lineGraph` over a finite vertex type. -/
scoped instance instDecidableRelLineGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : DecidableRel G.lineGraph.Adj := fun e₁ e₂ ↦
  decidable_of_iff (e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) <| by
    simp [SimpleGraph.lineGraph_adj_iff_exists]

/-- Colored unordered pair `s(C u, C v) : Sym2 α` associated to an edge `e : G.edgeSet` under a
vertex coloring `C : V → α`. -/
def coloredEdge {V α : Type*} (G : SimpleGraph V) (C : V → α) (e : G.edgeSet) : Sym2 α :=
  e.1.map C

lemma coloredEdge_def {V α : Type*} (G : SimpleGraph V) (C : V → α) (e : G.edgeSet) :
    coloredEdge G C e = e.1.map C := rfl

@[simp, grind =]
lemma coloredEdge_mk {V α : Type*} (G : SimpleGraph V) (C : V → α) {u v : V} (h : G.Adj u v) :
    coloredEdge G C ⟨s(u, v), h⟩ = s(C u, C v) := rfl

lemma mem_coloredEdge_iff {V α : Type*} {G : SimpleGraph V} {C : V → α} {e : G.edgeSet}
    {a : α} :
    a ∈ coloredEdge G C e ↔ ∃ v ∈ e.1, C v = a :=
  Sym2.mem_map

lemma coloredEdge_subset {V α : Type*} {G : SimpleGraph V} {C : V → α} {χ : Set α}
    (hC : ∀ v, C v ∈ χ) (e : G.edgeSet) :
    ∀ z ∈ coloredEdge G C e, z ∈ χ := by
  intro z hz
  obtain ⟨v, _, rfl⟩ := mem_coloredEdge_iff.mp hz
  exact hC v

/-- Lift `coloredEdge G C e` to `Sym2 χ` when `C` takes values in `χ : Set α`. -/
def coloredEdgeSub {V α : Type*} (G : SimpleGraph V) {χ : Set α} (C : V → α)
    (hC : ∀ v, C v ∈ χ) (e : G.edgeSet) : Sym2 χ :=
  e.1.map fun v ↦ ⟨C v, hC v⟩

lemma coloredEdgeSub_def {V α : Type*} (G : SimpleGraph V) {χ : Set α} (C : V → α)
    (hC : ∀ v, C v ∈ χ) (e : G.edgeSet) :
    coloredEdgeSub G C hC e = e.1.map fun v ↦ ⟨C v, hC v⟩ := rfl

@[simp, grind =]
lemma coloredEdgeSub_mk {V α : Type*} (G : SimpleGraph V) {χ : Set α} (C : V → α)
    (hC : ∀ v, C v ∈ χ) {u v : V} (h : G.Adj u v) :
    coloredEdgeSub G C hC ⟨s(u, v), h⟩ = s(⟨C u, hC u⟩, ⟨C v, hC v⟩) := rfl

@[simp, grind =]
lemma map_subtype_coloredEdgeSub {V α : Type*} (G : SimpleGraph V) {χ : Set α} (C : V → α)
    (hC : ∀ v, C v ∈ χ) (e : G.edgeSet) :
    (coloredEdgeSub G C hC e).map Subtype.val = coloredEdge G C e := by
  simp [coloredEdgeSub, coloredEdge, Sym2.map_map]

/-- Multiset $E^{\mathcal{C}}(G) = \{\{\{\mathcal{C}(u), \mathcal{C}(v)\}
\mid \{u, v\} \in E(G)\}\}$ of colored edges of a graph `G`. -/
def coloredEdgeMultiset {V α : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (C : V → α) :
    Multiset (Sym2 α) :=
  Multiset.map (coloredEdge G C) Finset.univ.val

lemma coloredEdgeMultiset_def {V α : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (C : V → α) :
    coloredEdgeMultiset G C = Multiset.map (coloredEdge G C) Finset.univ.val := rfl

@[simp, grind =]
lemma card_coloredEdgeMultiset {V α : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (C : V → α) :
    (coloredEdgeMultiset G C).card = Fintype.card G.edgeSet := by simp [coloredEdgeMultiset]

lemma mem_coloredEdgeMultiset_iff {V α : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (C : V → α) (p : Sym2 α) :
    p ∈ coloredEdgeMultiset G C ↔ ∃ e : G.edgeSet, coloredEdge G C e = p := by
  simp [coloredEdgeMultiset]

/-- Node coloring $\mathcal{C}^h$ on the line graph $L_G$ induced by a symmetric-pair map
`h : Sym2 α → β`, sending an edge $e = \{u, v\}$ to $h(\{\{\mathcal{C}(u), \mathcal{C}(v)\}\})$. -/
def coloredLineGraphColor {V α β : Type*} (G : SimpleGraph V) (C : V → α)
    (h : Sym2 α → β) (e : G.edgeSet) : β :=
  h (coloredEdge G C e)

lemma coloredLineGraphColor_def {V α β : Type*} (G : SimpleGraph V) (C : V → α) (h : Sym2 α → β) :
    coloredLineGraphColor G C h = fun e ↦ h (coloredEdge G C e) := rfl

@[simp, grind =]
lemma coloredLineGraphColor_apply {V α β : Type*} (G : SimpleGraph V) (C : V → α)
    (h : Sym2 α → β) (e : G.edgeSet) :
    coloredLineGraphColor G C h e = h (coloredEdge G C e) := rfl

@[simp, grind =]
lemma coloredLineGraphColor_mk {V α β : Type*} (G : SimpleGraph V) (C : V → α)
    (h : Sym2 α → β) {u v : V} (hadj : G.Adj u v) :
    coloredLineGraphColor G C h ⟨s(u, v), hadj⟩ = h s(C u, C v) := rfl

end ColoredLineGraph

/-! ### Feature Map $\phi$ and Colored Line Graph Map $t_\phi$ -/

section PhiConstruction

/-- Symmetric-pair feature map
$\phi(\{\{x, y\}\}) = (x + \eta m(x) + y + \eta m(y), |x + \eta m(x) - y - \eta m(y)|)$
from unordered pairs in $\mathbb{R}^N$ to $\mathbb{R}^N \times \mathbb{R}^N$. -/
def phiMap {N : ℕ} (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) :
    Sym2 (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ) :=
  Sym2.lift
    ⟨fun x y ↦ ((x + η • m x) + (y + η • m y),
       fun i ↦ |(x i + η * m x i) - (y i + η * m y i)|),
     fun x y ↦ by ext i; exacts [add_comm _ _, abs_sub_comm _ _]⟩

lemma phiMap_def {N : ℕ} (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) :
    phiMap m η = Sym2.lift
      ⟨fun x y ↦ ((x + η • m x) + (y + η • m y),
         fun i ↦ |(x i + η * m x i) - (y i + η * m y i)|),
       fun x y ↦ by ext i; exacts [add_comm _ _, abs_sub_comm _ _]⟩ := rfl

@[simp, grind =]
lemma phiMap_mk {N : ℕ} (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) (x y : Fin N → ℝ) :
    phiMap m η s(x, y) =
      ((x + η • m x) + (y + η • m y), fun i ↦ |(x i + η * m x i) - (y i + η * m y i)|) :=
  rfl

/-- Concatenated vector form $\phi : \mathrm{Sym}^2(\mathbb{R}^N) \to \mathbb{R}^{2N}$. -/
def phiMapVec {N : ℕ} (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ)
    (p : Sym2 (Fin N → ℝ)) : Fin (2 * N) → ℝ :=
  NeuralNetwork.castVec (Nat.two_mul N) (Fin.append (phiMap m η p).1 (phiMap m η p).2)

lemma phiMapVec_def {N : ℕ} (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) (p : Sym2 (Fin N → ℝ)) :
    phiMapVec m η p =
      NeuralNetwork.castVec (Nat.two_mul N) (Fin.append (phiMap m η p).1 (phiMap m η p).2) := rfl

lemma phiMapVec_fst {N : ℕ} (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ)
    (p : Sym2 (Fin N → ℝ)) (i : Fin N) :
    phiMapVec m η p ((Fin.castAdd N i).cast (Nat.two_mul N).symm) = (phiMap m η p).1 i :=
  Fin.append_left _ _ i

lemma phiMapVec_snd {N : ℕ} (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ)
    (p : Sym2 (Fin N → ℝ)) (i : Fin N) :
    phiMapVec m η p ((Fin.natAdd N i).cast (Nat.two_mul N).symm) = (phiMap m η p).2 i :=
  Fin.append_right _ _ i

@[simp, grind =]
lemma phiMapVec_eq_iff {N : ℕ} (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ)
    (p q : Sym2 (Fin N → ℝ)) :
    phiMapVec m η p = phiMapVec m η q ↔ phiMap m η p = phiMap m η q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [phiMapVec, h]⟩
  ext i
  · have h1 := congrFun h ((Fin.castAdd N i).cast (Nat.two_mul N).symm)
    rwa [phiMapVec_fst, phiMapVec_fst] at h1
  · have h2 := congrFun h ((Fin.natAdd N i).cast (Nat.two_mul N).symm)
    rwa [phiMapVec_snd, phiMapVec_snd] at h2

/-- Line graph node coloring $t_\phi(G, \mathcal{C}) = \mathcal{C}^\phi$ sending each edge
$e$ of $G$ to $\phi(\{\mathcal{C}(u), \mathcal{C}(v)\}) \in \mathbb{R}^N \times \mathbb{R}^N$. -/
def tPhi {V : Type*} {N : ℕ} (G : SimpleGraph V) (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) :
    G.edgeSet → (Fin N → ℝ) × (Fin N → ℝ) :=
  coloredLineGraphColor G C (phiMap m η)

lemma tPhi_def {V : Type*} {N : ℕ} (G : SimpleGraph V) (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) :
    tPhi G C m η = coloredLineGraphColor G C (phiMap m η) := rfl

@[simp, grind =]
lemma tPhi_apply {V : Type*} {N : ℕ} (G : SimpleGraph V) (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) (e : G.edgeSet) :
    tPhi G C m η e = phiMap m η (coloredEdge G C e) := rfl

@[simp, grind =]
lemma tPhi_mk {V : Type*} {N : ℕ} (G : SimpleGraph V) (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) {u v : V} (hadj : G.Adj u v) :
    tPhi G C m η ⟨s(u, v), hadj⟩ = phiMap m η s(C u, C v) := rfl

/-- Vector-valued line graph node coloring $t_\phi : E(G) \to \mathbb{R}^{2N}$. -/
def tPhiVec {V : Type*} {N : ℕ} (G : SimpleGraph V) (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) :
    G.edgeSet → (Fin (2 * N) → ℝ) :=
  coloredLineGraphColor G C (phiMapVec m η)

lemma tPhiVec_def {V : Type*} {N : ℕ} (G : SimpleGraph V) (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) :
    tPhiVec G C m η = coloredLineGraphColor G C (phiMapVec m η) := rfl

@[simp, grind =]
lemma tPhiVec_apply {V : Type*} {N : ℕ} (G : SimpleGraph V) (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) (e : G.edgeSet) :
    tPhiVec G C m η e = phiMapVec m η (coloredEdge G C e) := rfl

@[simp, grind =]
lemma tPhiVec_mk {V : Type*} {N : ℕ} (G : SimpleGraph V) (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ) {u v : V} (hadj : G.Adj u v) :
    tPhiVec G C m η ⟨s(u, v), hadj⟩ = phiMapVec m η s(C u, C v) := rfl

end PhiConstruction

/-! ### Injectivity of $\phi$ Under a Countable Feature Universe -/

section InjectivityLemma

private lemma countable_sym2 {α : Type*} [Countable α] : Countable (Sym2 α) :=
  (Sym2.mk_surjective (α := α)).countable

private lemma injOn_of_sym2_injective {N : ℕ} {χ : Set (Fin N → ℝ)}
    {m : (Fin N → ℝ) → (Fin N → ℝ)} {η : ℝ}
    (hinj : Function.Injective (fun p : Sym2 χ ↦ phiMap m η (p.map Subtype.val))) :
    Set.InjOn (phiMap m η) {p : Sym2 (Fin N → ℝ) | ∀ z ∈ p, z ∈ χ} := by
  intro p hp q hq heq
  refine Sym2.inductionOn₂ p q (fun x₁ y₁ x₂ y₂ hp hq heq ↦ ?_) hp hq heq
  have hx₁ : x₁ ∈ χ := hp x₁ (Sym2.mem_mk_left x₁ y₁)
  have hy₁ : y₁ ∈ χ := hp y₁ (Sym2.mem_mk_right x₁ y₁)
  have hx₂ : x₂ ∈ χ := hq x₂ (Sym2.mem_mk_left x₂ y₂)
  have hy₂ : y₂ ∈ χ := hq y₂ (Sym2.mem_mk_right x₂ y₂)
  let p' : Sym2 χ := s(⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩)
  let q' : Sym2 χ := s(⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩)
  have hpq : p' = q' := hinj (by simpa [p', q'] using heq)
  simpa [p', q'] using congrArg (Sym2.map Subtype.val) hpq

private lemma uncountable_Ioi_diff {S : Set ℝ} (hS : S.Countable) :
    ¬ (Set.Ioi (0 : ℝ) \ S).Countable := by
  intro hdiff
  have hunion : (Set.Ioi (0 : ℝ)).Countable := by
    refine (hdiff.union hS).mono ?_
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · exact Or.inl ⟨hx, hxS⟩
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioi_real] at hunion
  exact Cardinal.aleph0_lt_continuum.not_ge hunion

/-- **Uncountable Choice of $\eta > 0$ for Injectivity of $\phi$**: for any dimension `N : ℕ`
and any countable node-feature set `χ : Set (Fin N → ℝ)`, there exists a map
`m : (Fin N → ℝ) → (Fin N → ℝ)` such that the set of scalars `η > 0` for which `tildeChi` is
countable and `phiMap m η` is injective on unordered pairs from `χ` is uncountable. -/
theorem exists_uncountable_eta_phiMap_injOn {N : ℕ} (χ : Set (Fin N → ℝ)) [Countable χ] :
    ∃ m : (Fin N → ℝ) → (Fin N → ℝ),
      ¬ Set.Countable {η : ℝ | 0 < η ∧
        (Set.range (fun x : χ ↦ x.1 + η • m x.1)).Countable ∧
        Set.InjOn (phiMap m η) {p : Sym2 (Fin N → ℝ) | ∀ z ∈ p, z ∈ χ} ∧
        Set.InjOn (phiMapVec m η) {p : Sym2 (Fin N → ℝ) | ∀ z ∈ p, z ∈ χ} ∧
        Function.Injective (fun p : Sym2 χ ↦ phiMap m η (p.map Subtype.val))} := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ ↦ 0, fun hc ↦ ?_⟩
    have hsub : ∀ η : ℝ,
        Function.Injective (fun p : Sym2 χ ↦ phiMap (fun _ ↦ 0) η (p.map Subtype.val)) :=
      fun η p q _ ↦ Sym2.inductionOn₂ p q (fun a b c d ↦ by
        rw [Subsingleton.elim a c, Subsingleton.elim b d])
    have hsub_set : Set.Ioi (0 : ℝ) ⊆ {η : ℝ | 0 < η ∧
        (Set.range (fun x : χ ↦ x.1 + η • (0 : Fin 0 → ℝ))).Countable ∧
        Set.InjOn (phiMap (fun _ ↦ 0) η) {p : Sym2 (Fin 0 → ℝ) | ∀ z ∈ p, z ∈ χ} ∧
        Set.InjOn (phiMapVec (fun _ ↦ 0) η) {p : Sym2 (Fin 0 → ℝ) | ∀ z ∈ p, z ∈ χ} ∧
        Function.Injective (fun p : Sym2 χ ↦ phiMap (fun _ ↦ 0) η (p.map Subtype.val))} :=
      fun η hη ↦ ⟨hη, Set.countable_range _, injOn_of_sym2_injective (hsub η),
        fun p hp q hq heq ↦ injOn_of_sym2_injective (hsub η) hp hq
          ((phiMapVec_eq_iff _ η p q).mp heq), hsub η⟩
    have hIoi : (Set.Ioi (0 : ℝ)).Countable := hc.mono hsub_set
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioi_real] at hIoi
    exact Cardinal.aleph0_lt_continuum.not_ge hIoi
  · obtain ⟨g, hg⟩ := Countable.exists_injective_nat χ
    let f : χ → ℝ := fun x ↦ (g x : ℝ)
    have hf : Function.Injective f := Nat.cast_injective.comp hg
    let m : (Fin N → ℝ) → (Fin N → ℝ) := fun x ↦ if hx : x ∈ χ then fun _ ↦ f ⟨x, hx⟩ else 0
    have hm_coe : ∀ x : χ, m x.1 = fun _ ↦ f x := fun x ↦ by
      dsimp [m]; split_ifs with h; · rfl
      · exact False.elim (h x.2)
    let i₀ : Fin N := ⟨0, hN⟩
    have : Countable (Sym2 χ) := countable_sym2
    let badRatio : Sym2 χ × Sym2 χ × Fin 3 → ℝ := fun ⟨p, q, idx⟩ ↦
      let x₁ := p.out.1; let y₁ := p.out.2; let x₂ := q.out.1; let y₂ := q.out.2
      match idx with
      | ⟨0, _⟩ => -(x₁.1 i₀ + y₁.1 i₀ - x₂.1 i₀ - y₂.1 i₀) / (f x₁ + f y₁ - f x₂ - f y₂)
      | ⟨1, _⟩ => -(x₁.1 i₀ - y₁.1 i₀ - x₂.1 i₀ + y₂.1 i₀) / (f x₁ - f y₁ - f x₂ + f y₂)
      | ⟨2, _⟩ => -(x₁.1 i₀ - y₁.1 i₀ + x₂.1 i₀ - y₂.1 i₀) / (f x₁ - f y₁ + f x₂ - f y₂)
    refine ⟨m, fun hc ↦ uncountable_Ioi_diff (Set.countable_range badRatio) (hc.mono ?_)⟩
    rintro η ⟨hη_pos, hη_not_bad⟩
    have hinj_sym2 : Function.Injective (fun p : Sym2 χ ↦ phiMap m η (p.map Subtype.val)) := by
      intro p q heq; by_contra hpq
      let x₁ : χ := p.out.1; let y₁ : χ := p.out.2; let x₂ : χ := q.out.1; let y₂ : χ := q.out.2
      have hp_eq : s(x₁, y₁) = p := Quot.out_eq p
      have hq_eq : s(x₂, y₂) = q := Quot.out_eq q
      have heq_mk : phiMap m η s(x₁.1, y₁.1) = phiMap m η s(x₂.1, y₂.1) := by
        have h' := heq; rw [← hp_eq, ← hq_eq] at h'; simpa only [Sym2.map_mk] using h'
      have hfst : (x₁.1 i₀ + η * f x₁) + (y₁.1 i₀ + η * f y₁) =
          (x₂.1 i₀ + η * f x₂) + (y₂.1 i₀ + η * f y₂) := by
        simpa only [phiMap_mk, hm_coe, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun (congrArg Prod.fst heq_mk) i₀
      have hsnd : |(x₁.1 i₀ + η * f x₁) - (y₁.1 i₀ + η * f y₁)| =
          |(x₂.1 i₀ + η * f x₂) - (y₂.1 i₀ + η * f y₂)| := by
        simpa only [phiMap_mk, hm_coe] using congrFun (congrArg Prod.snd heq_mk) i₀
      have hc0 : f x₁ + f y₁ - f x₂ - f y₂ = 0 := by
        by_contra hne; apply hη_not_bad; refine ⟨(p, q, ⟨0, by omega⟩), ?_⟩
        dsimp [badRatio, x₁, y₁, x₂, y₂]; rw [div_eq_iff hne]; linarith
      rcases abs_eq_abs.mp hsnd with habs | habs
      · have hc1 : f x₁ - f y₁ - f x₂ + f y₂ = 0 := by
          by_contra hne; apply hη_not_bad; refine ⟨(p, q, ⟨1, by omega⟩), ?_⟩
          dsimp [badRatio, x₁, y₁, x₂, y₂]; rw [div_eq_iff hne]; linarith
        exact hpq (by rw [← hp_eq, ← hq_eq, hf (by linarith : f x₁ = f x₂),
          hf (by linarith : f y₁ = f y₂)])
      · have hc2 : f x₁ - f y₁ + f x₂ - f y₂ = 0 := by
          by_contra hne; apply hη_not_bad; refine ⟨(p, q, ⟨2, by omega⟩), ?_⟩
          dsimp [badRatio, x₁, y₁, x₂, y₂]; rw [div_eq_iff hne]; linarith
        exact hpq (by rw [← hp_eq, ← hq_eq, hf (by linarith : f x₁ = f y₂),
          hf (by linarith : f y₁ = f x₂), Sym2.eq_swap])
    have hinj_on := injOn_of_sym2_injective hinj_sym2
    refine ⟨hη_pos, Set.countable_range _, hinj_on, ?_, hinj_sym2⟩
    exact fun p hp q hq heq ↦ hinj_on hp hq ((phiMapVec_eq_iff m η p q).mp heq)

private lemma exists_eta_phiMap_injOn {N : ℕ} (χ : Set (Fin N → ℝ)) [Countable χ] :
    ∃ (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ),
      0 < η ∧
      (Set.range (fun x : χ ↦ x.1 + η • m x.1)).Countable ∧
      Set.InjOn (phiMap m η) {p : Sym2 (Fin N → ℝ) | ∀ z ∈ p, z ∈ χ} ∧
      Set.InjOn (phiMapVec m η) {p : Sym2 (Fin N → ℝ) | ∀ z ∈ p, z ∈ χ} ∧
      Function.Injective (fun p : Sym2 χ ↦ phiMap m η (p.map Subtype.val)) := by
  obtain ⟨m, hm⟩ := exists_uncountable_eta_phiMap_injOn χ
  have hne : {η : ℝ | 0 < η ∧
      (Set.range (fun x : χ ↦ x.1 + η • m x.1)).Countable ∧
      Set.InjOn (phiMap m η) {p : Sym2 (Fin N → ℝ) | ∀ z ∈ p, z ∈ χ} ∧
      Set.InjOn (phiMapVec m η) {p : Sym2 (Fin N → ℝ) | ∀ z ∈ p, z ∈ χ} ∧
      Function.Injective (fun p : Sym2 χ ↦ phiMap m η (p.map Subtype.val))}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hm
    exact hm Set.countable_empty
  obtain ⟨η, hη⟩ := hne
  exact ⟨m, η, hη⟩

/-- **Injectivity of $\phi$ under a Countable Universe**: for any `N : ℕ` and any countable
feature space `χ : Set (Fin N → ℝ)`, there exist `m : (Fin N → ℝ) → (Fin N → ℝ)` and `η > 0`
such that $\tilde{\chi} = \{x + \eta m(x) \mid x \in \chi\}$ is countable and `phiMap m η`
(as well as `phiMapVec m η`) is injective on unordered pairs of features from `χ`. -/
theorem lem_injectivity {N : ℕ} (χ : Set (Fin N → ℝ)) [Countable χ] :
    ∃ (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ),
      0 < η ∧
      (Set.range (fun x : χ ↦ x.1 + η • m x.1)).Countable ∧
      Set.InjOn (phiMap m η) {p : Sym2 (Fin N → ℝ) | ∀ z ∈ p, z ∈ χ} ∧
      Set.InjOn (phiMapVec m η) {p : Sym2 (Fin N → ℝ) | ∀ z ∈ p, z ∈ χ} := by
  obtain ⟨m, η, hη_pos, htilde, hinj1, hinj2, _⟩ := exists_eta_phiMap_injOn χ
  exact ⟨m, η, hη_pos, htilde, hinj1, hinj2⟩

/-- Subtype-domain formulation of `lem_injectivity` mapping `Sym2 χ` injectively into the
countable subset `(tildeChi + tildeChi) ×ˢ |tildeChi - tildeChi|` of `ℝ^N × ℝ^N`. -/
theorem lem_injectivity_sym2 {N : ℕ} (χ : Set (Fin N → ℝ)) [Countable χ] :
    ∃ (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ),
      0 < η ∧
      let tildeChi := Set.range (fun x : χ ↦ x.1 + η • m x.1)
      tildeChi.Countable ∧
      Function.Injective (fun p : Sym2 χ ↦ phiMap m η (p.map Subtype.val)) ∧
      ∀ p : Sym2 χ,
        (phiMap m η (p.map Subtype.val)).1 ∈
          {w : Fin N → ℝ | ∃ u ∈ tildeChi, ∃ v ∈ tildeChi, w = u + v} ∧
        (phiMap m η (p.map Subtype.val)).2 ∈
          {w : Fin N → ℝ | ∃ u ∈ tildeChi, ∃ v ∈ tildeChi, w = fun i ↦ |u i - v i|} := by
  obtain ⟨m, η, hη_pos, htilde, _, _, hinj⟩ := exists_eta_phiMap_injOn χ
  refine ⟨m, η, hη_pos, htilde, hinj, fun p ↦ ?_⟩
  refine Sym2.inductionOn p (fun x y ↦ ?_)
  simp only [Sym2.map_mk, phiMap_mk, Set.mem_ofPred_eq]
  exact ⟨⟨x.1 + η • m x.1, ⟨x, rfl⟩, y.1 + η • m y.1, ⟨y, rfl⟩, rfl⟩,
    ⟨x.1 + η • m x.1, ⟨x, rfl⟩, y.1 + η • m y.1, ⟨y, rfl⟩, rfl⟩⟩

end InjectivityLemma

/-! ### Algorithm 1 Building Blocks -/

section AlgorithmOne

/-- Natural line graph embedding $\pi_G : L_G \hookrightarrow L_{K_V}$ induced by `G ≤ ⊤`. -/
def completeLineEmbedding {V : Type*} (G : SimpleGraph V) :
    G.lineGraph ↪g (⊤ : SimpleGraph V).lineGraph :=
  (SimpleGraph.Copy.ofLE G ⊤ le_top).toLineGraphEmbedding

lemma completeLineEmbedding_def {V : Type*} (G : SimpleGraph V) :
    completeLineEmbedding G = (SimpleGraph.Copy.ofLE G ⊤ le_top).toLineGraphEmbedding := rfl

@[simp, grind =]
lemma coe_completeLineEmbedding {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (completeLineEmbedding G e).1 = e.1 := by
  simp [completeLineEmbedding, SimpleGraph.Copy.toLineGraphEmbedding]

lemma completeLineEmbedding_injective {V : Type*} (G : SimpleGraph V) :
    Function.Injective (completeLineEmbedding G) :=
  (completeLineEmbedding G).injective

lemma mem_range_completeLineEmbedding_iff {V : Type*} (G : SimpleGraph V)
    (e : (⊤ : SimpleGraph V).edgeSet) :
    e ∈ Set.range (completeLineEmbedding G) ↔ e.1 ∈ G.edgeSet := by
  constructor
  · rintro ⟨e', rfl⟩
    rw [coe_completeLineEmbedding]
    exact e'.2
  · intro he
    exact ⟨⟨e.1, he⟩, Subtype.ext (coe_completeLineEmbedding G ⟨e.1, he⟩)⟩

/-- Zero-padding of line graph node features `c : G.edgeSet → d` onto the complete line graph
`(⊤ : SimpleGraph V).edgeSet`, assigning `0` to virtual edges outside `G`. -/
def zeroPadLineColor {V d : Type*} [Zero d] (G : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] (c : G.edgeSet → d)
    (e : (⊤ : SimpleGraph V).edgeSet) : d :=
  if h : e.1 ∈ G.edgeSet then c ⟨e.1, h⟩ else 0

lemma zeroPadLineColor_def {V d : Type*} [Zero d] (G : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] (c : G.edgeSet → d)
    (e : (⊤ : SimpleGraph V).edgeSet) :
    zeroPadLineColor G c e = if h : e.1 ∈ G.edgeSet then c ⟨e.1, h⟩ else 0 := rfl

@[simp, grind =]
lemma zeroPadLineColor_completeLineEmbedding {V d : Type*} [Zero d] (G : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] (c : G.edgeSet → d) (e : G.edgeSet) :
    zeroPadLineColor G c (completeLineEmbedding G e) = c e := by
  dsimp [zeroPadLineColor]; split_ifs with h
  · exact congrArg c (Subtype.ext (coe_completeLineEmbedding G e))
  · exact False.elim (h (by simp [e.2]))

@[simp, grind =]
lemma zeroPadLineColor_of_notMem {V d : Type*} [Zero d] (G : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] (c : G.edgeSet → d)
    {e : (⊤ : SimpleGraph V).edgeSet} (he : e.1 ∉ G.edgeSet) :
    zeroPadLineColor G c e = 0 := by
  dsimp [zeroPadLineColor]; split_ifs; rfl

lemma zeroPadLineColor_of_not_mem_range {V d : Type*} [Zero d] (G : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] (c : G.edgeSet → d)
    {e : (⊤ : SimpleGraph V).edgeSet} (he : e ∉ Set.range (completeLineEmbedding G)) :
    zeroPadLineColor G c e = 0 :=
  zeroPadLineColor_of_notMem G c (mt (mem_range_completeLineEmbedding_iff G e).mpr he)

/-- Single Graph Isomorphism Network (GIN) message-passing layer on a finite graph `H`,
updating `X` via $\mathrm{mlp}((1 + \varepsilon) X(v) + \sum_{u \in \mathcal{N}_H(v)} X(u))$. -/
def ginNodeLayer {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {d₁ d₂ : ℕ} (ε : ℝ) (mlp : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (X : W → (Fin d₁ → ℝ)) (v : W) : Fin d₂ → ℝ :=
  mlp ((1 + ε) • X v + ∑ u ∈ H.neighborFinset v, X u)

lemma ginNodeLayer_def {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {d₁ d₂ : ℕ} (ε : ℝ) (mlp : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)) (X : W → (Fin d₁ → ℝ)) :
    ginNodeLayer H ε mlp X = fun v ↦ mlp ((1 + ε) • X v + ∑ u ∈ H.neighborFinset v, X u) := rfl

@[simp, grind =]
lemma ginNodeLayer_apply {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {d₁ d₂ : ℕ} (ε : ℝ) (mlp : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (X : W → (Fin d₁ → ℝ)) (v : W) :
    ginNodeLayer H ε mlp X v = mlp ((1 + ε) • X v + ∑ u ∈ H.neighborFinset v, X u) := rfl

/-- End-to-end Algorithm 1 edge filtration pipeline: maps `(G, C)` through $t_\phi$, a 1-layer
GIN `P₁` on $L_G$, zero-padding to $L_{K_V}$, and a 1-layer GIN `P₂` on $L_{K_V}$ to produce
$\widetilde{\mathcal{C}^\phi} : V(L_{K_V}) \to \mathbb{R}$. -/
def lgvrEdgeFiltration {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N d₁ : ℕ}
    (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ)
    (ε₁ : ℝ) (mlp₁ : (Fin (2 * N) → ℝ) → (Fin d₁ → ℝ))
    (ε₂ : ℝ) (mlp₂ : (Fin d₁ → ℝ) → (Fin 1 → ℝ))
    (e : (⊤ : SimpleGraph V).edgeSet) : ℝ :=
  ginNodeLayer (⊤ : SimpleGraph V).lineGraph ε₂ mlp₂
    (zeroPadLineColor G
      (ginNodeLayer G.lineGraph ε₁ mlp₁ (tPhiVec G C m η))) e 0

lemma lgvrEdgeFiltration_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N d₁ : ℕ} (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η ε₁ : ℝ) (mlp₁ : (Fin (2 * N) → ℝ) → (Fin d₁ → ℝ))
    (ε₂ : ℝ) (mlp₂ : (Fin d₁ → ℝ) → (Fin 1 → ℝ)) :
    lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂ = fun e ↦
      ginNodeLayer (⊤ : SimpleGraph V).lineGraph ε₂ mlp₂
        (zeroPadLineColor G (ginNodeLayer G.lineGraph ε₁ mlp₁ (tPhiVec G C m η))) e 0 := rfl

@[simp, grind =]
lemma lgvrEdgeFiltration_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N d₁ : ℕ}
    (C : V → (Fin N → ℝ))
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ)
    (ε₁ : ℝ) (mlp₁ : (Fin (2 * N) → ℝ) → (Fin d₁ → ℝ))
    (ε₂ : ℝ) (mlp₂ : (Fin d₁ → ℝ) → (Fin 1 → ℝ))
    (e : (⊤ : SimpleGraph V).edgeSet) :
    lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂ e =
      ginNodeLayer (⊤ : SimpleGraph V).lineGraph ε₂ mlp₂
        (zeroPadLineColor G
          (ginNodeLayer G.lineGraph ε₁ mlp₁ (tPhiVec G C m η))) e 0 := rfl

/-- Symmetric `ℝ≥0∞`-valued Vietoris–Rips edge filtration matrix $A_G^{\mathcal{C}}$ constructed
from $\widetilde{\mathcal{C}^\phi}$ with zero diagonal. -/
def edgeFiltrationMatrix {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (u v : V) : ℝ≥0∞ :=
  if huv : u = v then 0
  else ENNReal.ofReal (max 0 (c_tilde ⟨s(u, v), (SimpleGraph.top_adj u v).mpr huv⟩))

lemma edgeFiltrationMatrix_def {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (u v : V) :
    edgeFiltrationMatrix c_tilde u v =
      if huv : u = v then 0
      else ENNReal.ofReal (max 0 (c_tilde ⟨s(u, v), (SimpleGraph.top_adj u v).mpr huv⟩)) := rfl

@[simp, grind =]
lemma edgeFiltrationMatrix_diag {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (u : V) :
    edgeFiltrationMatrix c_tilde u u = 0 := by
  simp [edgeFiltrationMatrix]

lemma edgeFiltrationMatrix_of_ne {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) {u v : V} (huv : u ≠ v) :
    edgeFiltrationMatrix c_tilde u v =
      ENNReal.ofReal (max 0 (c_tilde ⟨s(u, v), (SimpleGraph.top_adj u v).mpr huv⟩)) := by
  simp [edgeFiltrationMatrix, huv]

lemma edgeFiltrationMatrix_symm {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (u v : V) :
    edgeFiltrationMatrix c_tilde u v = edgeFiltrationMatrix c_tilde v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [edgeFiltrationMatrix_of_ne c_tilde huv, edgeFiltrationMatrix_of_ne c_tilde (Ne.symm huv)]
    congr 3; exact Subtype.ext Sym2.eq_swap

lemma edgeFiltrationMatrix_lt_top {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (u v : V) :
    edgeFiltrationMatrix c_tilde u v < ⊤ := by
  by_cases huv : u = v
  · simp [huv]
  · rw [edgeFiltrationMatrix_of_ne c_tilde huv]; exact ENNReal.ofReal_lt_top

/-- Auxiliary LGVR edge-classification loss $\mathcal{L}_{\rm LGVR}(G)$ penalizing squared
deviation from `0` on actual edges of `G` and from `1` on virtual edges outside `G`. -/
noncomputable def lgvrLoss {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) : ℝ :=
  (1 / (Fintype.card (⊤ : SimpleGraph V).edgeSet : ℝ)) *
    ∑ e : (⊤ : SimpleGraph V).edgeSet, (c_tilde e - (if e.1 ∈ G.edgeSet then 0 else 1)) ^ 2

lemma lgvrLoss_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    lgvrLoss G c_tilde =
      (1 / (Fintype.card (⊤ : SimpleGraph V).edgeSet : ℝ)) *
        ∑ e : (⊤ : SimpleGraph V).edgeSet,
          (c_tilde e - (if e.1 ∈ G.edgeSet then 0 else 1)) ^ 2 := rfl

lemma lgvrLoss_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    0 ≤ lgvrLoss G c_tilde :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma lgvrLoss_le_of_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) {δ : ℝ}
    (hact : ∀ e ∈ Set.range (completeLineEmbedding G), |c_tilde e| ≤ δ)
    (hvirt : ∀ e ∉ Set.range (completeLineEmbedding G), |c_tilde e - 1| ≤ δ) :
    lgvrLoss G c_tilde ≤ δ ^ 2 := by
  rw [lgvrLoss_def]
  set M : ℕ := Fintype.card (⊤ : SimpleGraph V).edgeSet
  rcases Nat.eq_zero_or_pos M with hM | hM
  · have hM_real : (M : ℝ) = 0 := by exact_mod_cast hM
    rw [hM_real, div_zero, zero_mul]
    exact sq_nonneg δ
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsum : ∑ e : (⊤ : SimpleGraph V).edgeSet,
        (c_tilde e - (if e.1 ∈ G.edgeSet then 0 else 1)) ^ 2 ≤ (M : ℝ) * δ ^ 2 := by
      calc
        ∑ e : (⊤ : SimpleGraph V).edgeSet, (c_tilde e - (if e.1 ∈ G.edgeSet then 0 else 1)) ^ 2
          ≤ ∑ _e : (⊤ : SimpleGraph V).edgeSet, δ ^ 2 := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            split_ifs with he
            · rw [sub_zero]
              have h1 := hact e ((mem_range_completeLineEmbedding_iff G e).mpr he)
              exact sq_le_sq.mpr (h1.trans (le_abs_self δ))
            · have h1 := hvirt e (mt (mem_range_completeLineEmbedding_iff G e).mp he)
              exact sq_le_sq.mpr (h1.trans (le_abs_self δ))
        _ = (M : ℝ) * δ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      (1 / (M : ℝ)) * ∑ e : (⊤ : SimpleGraph V).edgeSet,
          (c_tilde e - (if e.1 ∈ G.edgeSet then 0 else 1)) ^ 2
        ≤ (1 / (M : ℝ)) * ((M : ℝ) * δ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hM_pos.le)
      _ = δ ^ 2 := by rw [one_div, inv_mul_cancel_left₀ hM_pos.ne']

end AlgorithmOne

/-! ### Benchmark Non-Vacuity Examples -/
section BenchmarkExamples
private def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

private instance : DecidableRel path3Graph.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def path3Colors : Fin 3 → (Fin 2 → ℝ) | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![1, 0]

private lemma benchmark_path3_coloredEdgeMultiset_card :
    (coloredEdgeMultiset path3Graph path3Colors).card = 2 := by
  rw [card_coloredEdgeMultiset]
  change path3Graph.edgeFinset.card = 2
  have hedge : path3Graph.edgeFinset = {s(0, 1), s(1, 2)} := by
    ext e; induction e using Sym2.inductionOn with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      fin_cases i <;> fin_cases j <;> simp [path3Graph]
  rw [hedge, Finset.card_pair (by decide)]

private lemma benchmark_path3_lgvrLoss_zero :
    lgvrLoss path3Graph (fun e ↦ if e.1 ∈ path3Graph.edgeSet then 0 else 1) = 0 := by
  rw [lgvrLoss_def]; simp [sub_self]
end BenchmarkExamples
end Papers.arxiv_2412_17468
