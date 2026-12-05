module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/


public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Relation
public import Papers.arxiv_2407_16766.DiagramCount

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Partial Groupoid Parameters and Repaired Lemma 2.9

Formalizes Section 2 (lines 236--272) of `anotedef.tex`
(`arXiv:2407.16766v1`, 2024-07-23): Definition 2.8 partial groupoid graph $X^*$, candidate $\alpha$
formulas, entry count $\beta$, diagram domain, parameter equivalence closure `paramRel` and
`paramAlpha`, Remark 2.10 interpretation, equivalence invariance, and repaired Lemma 2.9(i)--(v).

## Main declarations

- `Papers.arxiv_2407_16766.partialOpGraph`, `Papers.arxiv_2407_16766.literalAlpha`,
  `Papers.arxiv_2407_16766.unionEdgeAlpha`, `Papers.arxiv_2407_16766.configBeta`,
  `Papers.arxiv_2407_16766.DiagramDomain`, `Papers.arxiv_2407_16766.paramRel`,
  `Papers.arxiv_2407_16766.paramAlpha`, `Papers.arxiv_2407_16766.Config.alpha`,
  `Papers.arxiv_2407_16766.GroupoidDiagram.Equiv.paramAlpha_eq`,
  `Papers.arxiv_2407_16766.Config.alpha_eq_of_equiv`: partial groupoid graphs, candidate $\alpha$
  definitions, diagram domain, parameter equivalence closure, and diagram-equivalence invariance.
- `Papers.arxiv_2407_16766.paramAlpha_le_k_add_c`,
  `Papers.arxiv_2407_16766.Config.alpha_le_k_add_c`,
  `Papers.arxiv_2407_16766.GroupoidDiagram.IsPerfectMatching.paramAlpha_eq`,
  `Papers.arxiv_2407_16766.Config.IsDisjoint.alpha_eq`,
  `Papers.arxiv_2407_16766.configBeta_eq_card_domain`,
  `Papers.arxiv_2407_16766.configBeta_eq_add_diagram_v`,
  `Papers.arxiv_2407_16766.configBeta_eq`,
  `Papers.arxiv_2407_16766.GroupoidDiagram.c_le_k_and_eq_iff`,
  `Papers.arxiv_2407_16766.Config.diagram_c_le_k`,
  `Papers.arxiv_2407_16766.Config.diagram_c_eq_k_iff_isDisjoint`: repaired Lemma 2.9(i)--(v).

## Source correspondence

Source file: `anotedef.tex` (`arXiv:2407.16766v1`):
- Section 2, Definition 2.8 (lines 236--238): `Papers.arxiv_2407_16766.partialOpGraph`.
- Section 2, Lemma 2.9 (`\label{Lemma3}`, lines 240--250) and Remark 2.10 (lines 251--252):
  `Papers.arxiv_2407_16766.paramAlpha`, `Papers.arxiv_2407_16766.Config.alpha`,
  `Papers.arxiv_2407_16766.paramAlpha_le_k_add_c`,
  `Papers.arxiv_2407_16766.Config.IsDisjoint.alpha_eq`, `Papers.arxiv_2407_16766.configBeta_eq`,
  `Papers.arxiv_2407_16766.Config.gamma_eq_diagram_v`,
  `Papers.arxiv_2407_16766.GroupoidDiagram.c_le_k_and_eq_iff`.

## Formalization Notes

See `Papers/arxiv_2407_16766/ConfigAsymptotics.lean` and `README.md#formalization-notes` for
explicit counterexamples to the literal $\alpha$ formula, the union-of-squares variant, and the
spanning-path assumption in the proof of Lemma 2.9.
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Finset
open scoped Nat

/-! ### Private Sym2, order, and pattern helpers -/

private def orderedEndpoints {V : Type*} [LinearOrder V] (e : Sym2 V) : V × V :=
  Sym2.lift ⟨fun x y ↦ (min x y, max x y), fun x y ↦ Prod.ext (min_comm x y) (max_comm x y)⟩ e

private lemma orderedEndpoints_mk {V : Type*} [LinearOrder V] (x y : V) :
    orderedEndpoints s(x, y) = (min x y, max x y) := rfl

private lemma orderedEndpoints_lt {V : Type*} [LinearOrder V] {g : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ g.edgeSet) :
    (orderedEndpoints e).1 < (orderedEndpoints e).2 ∧
      g.Adj (orderedEndpoints e).1 (orderedEndpoints e).2 ∧
      e = s((orderedEndpoints e).1, (orderedEndpoints e).2) := by
  induction e using Sym2.ind with | _ x y =>
  have hadj : g.Adj x y := g.mem_edgeSet.mp he
  rcases lt_or_gt_of_ne (g.ne_of_adj hadj) with hlt | hlt
  · simp [orderedEndpoints_mk, min_eq_left hlt.le, max_eq_right hlt.le, hlt, hadj]
  · simp [orderedEndpoints_mk, min_eq_right hlt.le, max_eq_left hlt.le, hlt, hadj.symm,
      Sym2.eq_swap]

private lemma eq_of_pair_eq_of_lt {A : Type*} [LinearOrder A] {i₁ j₁ i₂ j₂ : A}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (heq : ({i₁, j₁} : Finset A) = {i₂, j₂}) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi₁ : i₁ ∈ ({i₂, j₂} : Finset A) := heq ▸ Finset.mem_insert_self i₁ {j₁}
  have hj₁ : j₁ ∈ ({i₂, j₂} : Finset A) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
  have hi₂ : i₂ ∈ ({i₁, j₁} : Finset A) := heq.symm ▸ Finset.mem_insert_self i₂ {j₂}
  have hj₂ : j₂ ∈ ({i₁, j₁} : Finset A) :=
    heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hj₁ hi₂ hj₂
  rcases hi₁ with rfl | rfl <;> rcases hi₂ with h | h <;> rcases hj₁ with h' | h' <;>
    rcases hj₂ with h'' | h'' <;> exact ⟨by order, by order⟩

private lemma fin2_ne_eq {a b c : Fin 2} (hac : a ≠ c) (hbc : b ≠ c) : a = b := by omega

private lemma exists_pat_ne_diag (t : Fin 7) :
    properTypePattern t 0 1 ≠ properTypePattern t 0 0 ∨
      properTypePattern t 1 0 ≠ properTypePattern t 0 0 ∨
      properTypePattern t 1 1 ≠ properTypePattern t 0 0 := by fin_cases t <;> decide

private def invAB (t : Fin 7) (b : Fin 2) : Fin 2 × Fin 2 :=
  if properTypePattern t 0 0 = b then (0, 0) else if properTypePattern t 0 1 = b then (0, 1)
  else if properTypePattern t 1 0 = b then (1, 0) else (1, 1)

private lemma properTypePattern_invAB (t : Fin 7) (b : Fin 2) :
    properTypePattern t (invAB t b).1 (invAB t b).2 = b := by fin_cases t <;> fin_cases b <;> decide

private lemma exists_pat_eq_zero_and_one (t : Fin 7) :
    (∃ a b : Fin 2, properTypePattern t a b = 0) ∧
      (∃ a b : Fin 2, properTypePattern t a b = 1) := by fin_cases t <;> decide

/-! ### Partial groupoid graphs, candidate $\alpha$ functions, and diagram parameter quotient -/

section PartialGroupoid

/-- The partial groupoid graph $X^* = \{(x, y, x \cdot y) \mid x, y \in X\}$ of a subset `X`
under a binary operation `op`. -/
def partialOpGraph {A : Type*} [DecidableEq A] (op : A → A → A) (X : Finset A) :
    Finset (A × A × A) := (X ×ˢ X).image fun p ↦ (p.1, p.2, op p.1 p.2)

/-- Unfolding identity for `partialOpGraph`. -/
theorem partialOpGraph_def {A : Type*} [DecidableEq A] (op : A → A → A) (X : Finset A) :
    partialOpGraph op X = (X ×ˢ X).image fun p ↦ (p.1, p.2, op p.1 p.2) := rfl

/-- Membership characterization for `partialOpGraph`. -/
@[simp, grind =]
theorem mem_partialOpGraph_iff {A : Type*} [DecidableEq A] (op : A → A → A) {X : Finset A}
    {z : A × A × A} :
    z ∈ partialOpGraph op X ↔ z.1 ∈ X ∧ z.2.1 ∈ X ∧ z.2.2 = op z.1 z.2.1 := by
  simp only [partialOpGraph_def, Finset.mem_image, Finset.mem_product, Prod.ext_iff]
  exact ⟨fun ⟨⟨x, y⟩, ⟨hx, hy⟩, h1, h2, h3⟩ ↦ ⟨h1 ▸ hx, h2 ▸ hy, h3.symm.trans (by rw [h1, h2])⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨(z.1, z.2.1), ⟨h1, h2⟩, rfl, rfl, h3.symm⟩⟩

/-- Cardinality of `partialOpGraph op X` equals $|X|^2$. -/
theorem card_partialOpGraph {A : Type*} [DecidableEq A] (op : A → A → A) (X : Finset A) :
    (partialOpGraph op X).card = X.card ^ 2 := by
  rw [partialOpGraph_def, Finset.card_image_of_injective]
  · rw [Finset.card_product, sq]
  · intro p q h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1

/-- Literal formula $|(\bigcup C) \cdot (\bigcup C)|$ for a configuration `C` and `op`. -/
def literalAlpha {k n : ℕ} (op : Fin n → Fin n → Fin n) (C : Config k n) : ℕ :=
  (opImage op C.support).card

/-- Unfolding identity for `literalAlpha`. -/
theorem literalAlpha_def {k n : ℕ} (op : Fin n → Fin n → Fin n) (C : Config k n) :
    literalAlpha op C = (opImage op C.support).card := rfl

/-- Union-of-squares product-image cardinality $|\bigcup_{D \in C} (D \cdot D)|$ for `C` and
`op`. -/
def unionEdgeAlpha {k n : ℕ} (op : Fin n → Fin n → Fin n) (C : Config k n) : ℕ :=
  (C.edges.biUnion fun D ↦ opImage op D).card

/-- Unfolding identity for `unionEdgeAlpha`. -/
theorem unionEdgeAlpha_def {k n : ℕ} (op : Fin n → Fin n → Fin n) (C : Config k n) :
    unionEdgeAlpha op C = (C.edges.biUnion fun D ↦ opImage op D).card := rfl

/-- Number of Cayley-table entries $\beta(C) = |\bigcup_{D \in C} D^*|$ covered by `C`. -/
def configBeta {k n : ℕ} (op : Fin n → Fin n → Fin n) (C : Config k n) : ℕ :=
  (C.edges.biUnion fun D ↦ partialOpGraph op D).card

/-- Unfolding identity for `configBeta`. -/
theorem configBeta_def {k n : ℕ} (op : Fin n → Fin n → Fin n) (C : Config k n) :
    configBeta op C = (C.edges.biUnion fun D ↦ partialOpGraph op D).card := rfl

/-- The Cayley-table domain of a groupoid diagram `G`: diagonal cells `(v, v)` and adjacent pairs
`(u, v)` with `G.graph.Adj u v`. -/
def DiagramDomain {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) : Set (V × V) :=
  {p | p.1 = p.2 ∨ G.graph.Adj p.1 p.2}

/-- Unfolding identity for `DiagramDomain`. -/
theorem diagramDomain_def {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) :
    DiagramDomain G = {p : V × V | p.1 = p.2 ∨ G.graph.Adj p.1 p.2} := rfl

/-- Membership characterization for `DiagramDomain`. -/
@[simp, grind =]
theorem mem_diagramDomain_iff {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) (p : V × V) :
    p ∈ DiagramDomain G ↔ p.1 = p.2 ∨ G.graph.Adj p.1 p.2 := Iff.rfl

/-- Finiteness of `DiagramDomain G` whenever the vertex set `V` is finite. -/
noncomputable instance instFintypeDiagramDomain {V : Type*} [LinearOrder V] [Fintype V]
    (G : GroupoidDiagram V) : Fintype (DiagramDomain G) := by
  classical
  exact inferInstance

private def diagramDomainSplitEquiv {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) :
    DiagramDomain G ≃ V ⊕ G.graph.edgeSet × Fin 2 where
  toFun p :=
    if h : p.1.1 = p.1.2 then Sum.inl p.1.1
    else Sum.inr (⟨s(p.1.1, p.1.2), ((mem_diagramDomain_iff G p.1).mp p.2).resolve_left h⟩,
      if p.1.1 < p.1.2 then 0 else 1)
  invFun s := match s with
    | Sum.inl v => ⟨(v, v), (mem_diagramDomain_iff G _).mpr (Or.inl rfl)⟩
    | Sum.inr (e, c) =>
      let ij := orderedEndpoints e.1; have hlt := orderedEndpoints_lt e.2
      if c = 0 then ⟨(ij.1, ij.2), (mem_diagramDomain_iff G _).mpr (Or.inr hlt.2.1)⟩
      else ⟨(ij.2, ij.1), (mem_diagramDomain_iff G _).mpr (Or.inr hlt.2.1.symm)⟩
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hp⟩
    apply Subtype.ext
    dsimp only
    split_ifs with hab hlt
    · subst hab; rfl
    · simp [orderedEndpoints_mk, min_eq_left hlt.le, max_eq_right hlt.le]
    · have hlt' : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      simp [orderedEndpoints_mk, min_eq_right hlt'.le, max_eq_left hlt'.le]
  right_inv s := by
    rcases s with v | ⟨⟨e, he⟩, c⟩
    · simp [-mem_diagramDomain_iff]
    · have hlt := orderedEndpoints_lt he
      fin_cases c
      · simp [-mem_diagramDomain_iff, hlt.1.ne, hlt.1, hlt.2.2.symm]
      · simp [-mem_diagramDomain_iff, hlt.1.ne.symm, not_lt.mpr hlt.1.le,
          Sym2.eq_swap.trans hlt.2.2.symm]

/-- Exact cardinality of `DiagramDomain G` using `Nat.card`: $2 k(G) + v(G)$. -/
theorem natCard_diagramDomain {V : Type*} [LinearOrder V] [Finite V] (G : GroupoidDiagram V) :
    Nat.card (DiagramDomain G) = 2 * G.k + G.v := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_congr (diagramDomainSplitEquiv G), Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, G.v_eq_card, G.k_eq_card_edgeSet]; ring

/-- Exact cardinality of `DiagramDomain G` using `Fintype.card`: $2 k(G) + v(G)$. -/
theorem card_diagramDomain {V : Type*} [LinearOrder V] [Fintype V] (G : GroupoidDiagram V) :
    Fintype.card (DiagramDomain G) = 2 * G.k + G.v := by
  rw [← Nat.card_eq_fintype_card, natCard_diagramDomain]

private def configDomainFinset {k n : ℕ} (C : Config k n) : Finset (Fin n × Fin n) :=
  C.edges.biUnion fun D ↦ D ×ˢ D

private lemma mem_configDomainFinset_iff {k n : ℕ} (C : Config k n) {p : Fin n × Fin n} :
    p ∈ configDomainFinset C ↔ ∃ D ∈ C.edges, p.1 ∈ D ∧ p.2 ∈ D := by simp [configDomainFinset]

private lemma mem_configDomainFinset_iff_diagramDomain {k n : ℕ} (C : Config k n)
    {p : Fin n × Fin n} :
    p ∈ configDomainFinset C ↔
      ∃ (h₁ : p.1 ∈ C.support) (h₂ : p.2 ∈ C.support),
        (⟨⟨p.1, h₁⟩, ⟨p.2, h₂⟩⟩ : ↥C.support × ↥C.support) ∈ DiagramDomain C.diagram := by
  rw [mem_configDomainFinset_iff]; constructor
  · rintro ⟨D, hD, hp1, hp2⟩
    refine ⟨Config.mem_support_iff.mpr ⟨D, hD, hp1⟩, Config.mem_support_iff.mpr ⟨D, hD, hp2⟩, ?_⟩
    rw [mem_diagramDomain_iff]; by_cases heq : p.1 = p.2
    · exact Or.inl (Subtype.ext heq)
    · right; rw [Config.diagram_adj_iff]
      have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ D := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hDeq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair heq, C.edge_card_two D hD])
      simpa [hDeq] using hD
  · rintro ⟨h1, h2, hdom⟩; rw [mem_diagramDomain_iff] at hdom
    rcases hdom with heq | hadj
    · obtain ⟨D, hD, hp1⟩ := Config.mem_support_iff.mp h1
      have hpeq : p.1 = p.2 := congrArg Subtype.val heq
      exact ⟨D, hD, hp1, hpeq ▸ hp1⟩
    · rw [Config.diagram_adj_iff] at hadj
      exact ⟨{p.1, p.2}, hadj, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private def configDomainEquivDiagramDomain {k n : ℕ} (C : Config k n) :
    configDomainFinset C ≃ DiagramDomain C.diagram where
  toFun p :=
    have h := (mem_configDomainFinset_iff_diagramDomain C).mp p.2
    ⟨⟨⟨p.1.1, h.1⟩, ⟨p.1.2, h.2.1⟩⟩, h.2.2⟩
  invFun q := ⟨(q.1.1.1, q.1.2.1),
    (mem_configDomainFinset_iff_diagramDomain C).mpr ⟨q.1.1.2, q.1.2.2, q.2⟩⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

/-- For any groupoid operation `op` and configuration `C`, `configBeta op C` depends only on
`C.diagram` and equals `Fintype.card (DiagramDomain C.diagram)`. -/
theorem configBeta_eq_card_domain {k n : ℕ} (op : Fin n → Fin n → Fin n) (C : Config k n) :
    configBeta op C = Fintype.card (DiagramDomain C.diagram) := by
  have him : (C.edges.biUnion fun D ↦ partialOpGraph op D) =
      (configDomainFinset C).image (fun p ↦ (p.1, p.2, op p.1 p.2)) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_biUnion, mem_partialOpGraph_iff, Finset.mem_image,
      mem_configDomainFinset_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨D, hD, ha, hb, hc⟩; exact ⟨(a, b), ⟨D, hD, ha, hb⟩, rfl, rfl, hc.symm⟩
    · rintro ⟨⟨x, y⟩, ⟨D, hD, hx, hy⟩, rfl, rfl, hc⟩; exact ⟨D, hD, hx, hy, hc.symm⟩
  rw [configBeta_def, him, Finset.card_image_of_injective]
  · rw [← Fintype.card_coe, Fintype.card_congr (configDomainEquivDiagramDomain C)]
  · intro p q h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1

/-- Elementary parameter-identification relation on `DiagramDomain G`: two cells `(a, b)` and
`(c, d)` are directly related if an edge `i < j` of `G.graph` contains `a, b, c, d` and gives
`(a, b)` and `(c, d)` the same `properTypePattern` block index under `G.label`. -/
def paramRel {V : Type*} [LinearOrder V] (G : GroupoidDiagram V)
    (p q : DiagramDomain G) : Prop :=
  ∃ (i j : V) (_ : i < j) (hadj : G.graph.Adj i j),
    (p.1.1 = i ∨ p.1.1 = j) ∧ (p.1.2 = i ∨ p.1.2 = j) ∧
    (q.1.1 = i ∨ q.1.1 = j) ∧ (q.1.2 = i ∨ q.1.2 = j) ∧
    properTypePattern (G.label ⟨s(i, j), hadj⟩)
      (if p.1.1 = i then 0 else 1) (if p.1.2 = i then 0 else 1) =
    properTypePattern (G.label ⟨s(i, j), hadj⟩)
      (if q.1.1 = i then 0 else 1) (if q.1.2 = i then 0 else 1)

/-- Unfolding identity for `paramRel`. -/
theorem paramRel_def {V : Type*} [LinearOrder V] (G : GroupoidDiagram V)
    (p q : DiagramDomain G) :
    paramRel G p q ↔
      ∃ (i j : V) (_ : i < j) (hadj : G.graph.Adj i j),
        (p.1.1 = i ∨ p.1.1 = j) ∧ (p.1.2 = i ∨ p.1.2 = j) ∧
        (q.1.1 = i ∨ q.1.1 = j) ∧ (q.1.2 = i ∨ q.1.2 = j) ∧
        properTypePattern (G.label ⟨s(i, j), hadj⟩)
          (if p.1.1 = i then 0 else 1) (if p.1.2 = i then 0 else 1) =
        properTypePattern (G.label ⟨s(i, j), hadj⟩)
          (if q.1.1 = i then 0 else 1) (if q.1.2 = i then 0 else 1) := Iff.rfl

/-- Number of independent parameters $\alpha(G)$ of a finite groupoid diagram `G`, defined as the
number of equivalence classes of `DiagramDomain G` under the equivalence closure of `paramRel G`. -/
noncomputable def paramAlpha {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) :
    ℕ := Nat.card (Quotient (Relation.EqvGen.setoid (paramRel G)))

/-- Unfolding identity for `paramAlpha`. -/
theorem paramAlpha_def {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) :
    paramAlpha G = Nat.card (Quotient (Relation.EqvGen.setoid (paramRel G))) := rfl

/-- Parameter count $\alpha(C) := \alpha(\mathrm{Diagr}(C))$ of a $k$-configuration `C`. -/
noncomputable def Config.alpha {k n : ℕ} (C : Config k n) : ℕ := paramAlpha C.diagram

/-- Unfolding identity for `Config.alpha`. -/
theorem Config.alpha_def {k n : ℕ} (C : Config k n) : C.alpha = paramAlpha C.diagram := rfl

private def mapDiagramDomain {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : GroupoidDiagram V₁} {G₂ : GroupoidDiagram V₂} (eqv : G₁.Equiv G₂)
    (p : DiagramDomain G₁) : DiagramDomain G₂ :=
  ⟨(eqv.toOrderIso p.1.1, eqv.toOrderIso p.1.2), by
    rw [mem_diagramDomain_iff]
    exact ((mem_diagramDomain_iff G₁ p.1).mp p.2).elim
      (fun h ↦ Or.inl (congrArg eqv.toOrderIso h))
      (fun h ↦ Or.inr ((eqv.map_adj_iff p.1.1 p.1.2).mpr h))⟩

private lemma eqvGen_paramRel_map {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : GroupoidDiagram V₁} {G₂ : GroupoidDiagram V₂} (eqv : G₁.Equiv G₂)
    {p q : DiagramDomain G₁} (hpq : Relation.EqvGen (paramRel G₁) p q) :
    Relation.EqvGen (paramRel G₂) (mapDiagramDomain eqv p) (mapDiagramDomain eqv q) := by
  induction hpq with
  | rel p q h =>
    obtain ⟨i, j, hij, hadj, hp1, hp2, hq1, hq2, hpat⟩ := h
    have hadj' : G₂.graph.Adj (eqv.toOrderIso i) (eqv.toOrderIso j) :=
      (eqv.map_adj_iff i j).mpr hadj
    refine Relation.EqvGen.rel _ _ ⟨eqv.toOrderIso i, eqv.toOrderIso j,
      eqv.toOrderIso.strictMono hij, hadj',
      hp1.elim (fun h ↦ Or.inl (congrArg _ h)) (fun h ↦ Or.inr (congrArg _ h)),
      hp2.elim (fun h ↦ Or.inl (congrArg _ h)) (fun h ↦ Or.inr (congrArg _ h)),
      hq1.elim (fun h ↦ Or.inl (congrArg _ h)) (fun h ↦ Or.inr (congrArg _ h)),
      hq2.elim (fun h ↦ Or.inl (congrArg _ h)) (fun h ↦ Or.inr (congrArg _ h)), ?_⟩
    have hlbl : G₂.label ⟨s(eqv.toOrderIso i, eqv.toOrderIso j), hadj'⟩ =
        G₁.label ⟨s(i, j), hadj⟩ := eqv.map_label s(i, j) hadj
    dsimp only [mapDiagramDomain]
    rw [hlbl]; simp only [eqv.toOrderIso.injective.eq_iff]; exact hpat
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Equivalent groupoid diagrams have the same parameter count `paramAlpha`. -/
theorem GroupoidDiagram.Equiv.paramAlpha_eq {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : GroupoidDiagram V₁} {G₂ : GroupoidDiagram V₂}
    (eqv : G₁.Equiv G₂) : paramAlpha G₁ = paramAlpha G₂ := by
  let qEquiv : Quotient (Relation.EqvGen.setoid (paramRel G₁)) ≃
      Quotient (Relation.EqvGen.setoid (paramRel G₂)) :=
    { toFun := Quotient.lift (fun p ↦ Quotient.mk _ (mapDiagramDomain eqv p))
        (fun _ _ h ↦ Quotient.sound (eqvGen_paramRel_map eqv h))
      invFun := Quotient.lift (fun q ↦ Quotient.mk _ (mapDiagramDomain eqv.symm q))
        (fun _ _ h ↦ Quotient.sound (eqvGen_paramRel_map eqv.symm h))
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ congrArg (Quotient.mk _) (Subtype.ext
        (Prod.ext (eqv.toOrderIso.symm_apply_apply _) (eqv.toOrderIso.symm_apply_apply _)))
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ congrArg (Quotient.mk _) (Subtype.ext
        (Prod.ext (eqv.toOrderIso.apply_symm_apply _) (eqv.toOrderIso.apply_symm_apply _))) }
  rw [paramAlpha_def, paramAlpha_def]; exact Nat.card_congr qEquiv

/-- Equivalent configurations have the same parameter count `Config.alpha`. -/
theorem Config.alpha_eq_of_equiv {k n : ℕ} {C₁ C₂ : Config k n}
    (h : configSetoid k n C₁ C₂) : C₁.alpha = C₂.alpha := by
  obtain ⟨eqv⟩ := configSetoid_iff.mp h; exact eqv.paramAlpha_eq

end PartialGroupoid

/-! ### Repaired Lemma 3 (lines 240--250) -/

section Lemma3Repaired

private def graphDomain {V : Type*} (g : SimpleGraph V) : Set (V × V) :=
  {p | p.1 = p.2 ∨ g.Adj p.1 p.2}

private def graphParamRel {V : Type*} [LinearOrder V] (g : SimpleGraph V)
    (lbl : g.edgeSet → Fin 7) (p q : graphDomain g) : Prop :=
  ∃ (i j : V) (_ : i < j) (hadj : g.Adj i j),
    (p.1.1 = i ∨ p.1.1 = j) ∧ (p.1.2 = i ∨ p.1.2 = j) ∧
    (q.1.1 = i ∨ q.1.1 = j) ∧ (q.1.2 = i ∨ q.1.2 = j) ∧
    properTypePattern (lbl ⟨s(i, j), hadj⟩)
      (if p.1.1 = i then 0 else 1) (if p.1.2 = i then 0 else 1) =
    properTypePattern (lbl ⟨s(i, j), hadj⟩)
      (if q.1.1 = i then 0 else 1) (if q.1.2 = i then 0 else 1)

private noncomputable def graphAlpha {V : Type*} [LinearOrder V] (g : SimpleGraph V)
    (lbl : g.edgeSet → Fin 7) : ℕ :=
  Nat.card (Quotient (Relation.EqvGen.setoid (graphParamRel g lbl)))

private lemma graphAlpha_le_add_one_of_cover {V V' : Type*} [LinearOrder V] [LinearOrder V']
    [Finite V'] {g : SimpleGraph V} {g' : SimpleGraph V'}
    {lbl : g.edgeSet → Fin 7} {lbl' : g'.edgeSet → Fin 7}
    (liftSub : graphDomain g' → graphDomain g)
    (hrelSub : ∀ p q : graphDomain g',
      graphParamRel g' lbl' p q → graphParamRel g lbl (liftSub p) (liftSub q))
    (c₀ : graphDomain g)
    (hcov : ∀ p : graphDomain g, Relation.EqvGen (graphParamRel g lbl) p c₀ ∨
      ∃ p' : graphDomain g', Relation.EqvGen (graphParamRel g lbl) p (liftSub p')) :
    graphAlpha g lbl ≤ graphAlpha g' lbl' + 1 := by
  have heqvSub : ∀ p q : graphDomain g', Relation.EqvGen (graphParamRel g' lbl') p q →
      Relation.EqvGen (graphParamRel g lbl) (liftSub p) (liftSub q) := fun _ _ h ↦ by
    induction h with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ (hrelSub _ _ h)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  let f : Option (Quotient (Relation.EqvGen.setoid (graphParamRel g' lbl'))) →
      Quotient (Relation.EqvGen.setoid (graphParamRel g lbl))
    | none => Quotient.mk _ c₀
    | some q' => Quotient.lift (fun p ↦ Quotient.mk _ (liftSub p))
        (fun _ _ h ↦ Quotient.sound (heqvSub _ _ h)) q'
  have hsurj : Function.Surjective f := fun q ↦ Quotient.inductionOn q fun p ↦ by
    rcases hcov p with h | ⟨p', h⟩
    · exact ⟨none, (Quotient.sound h).symm⟩
    · exact ⟨some (Quotient.mk _ p'), (Quotient.sound h).symm⟩
  simpa [graphAlpha, Nat.card_eq_fintype_card, Fintype.card_option] using
    Nat.card_le_card_of_surjective f hsurj

private lemma graphAlpha_le_card_of_isAcyclic {n : ℕ} :
    ∀ {V : Type*} [LinearOrder V] [Fintype V] (_hn : Fintype.card V = n)
      (g : SimpleGraph V) (_hAcyc : g.IsAcyclic) (lbl : g.edgeSet → Fin 7),
      graphAlpha g lbl ≤ n := by
  induction n with
  | zero =>
    intro V _ _ hn g _ lbl; have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have : IsEmpty (Quotient (Relation.EqvGen.setoid (graphParamRel g lbl))) :=
      ⟨fun q ↦ Quotient.inductionOn q fun p ↦ isEmptyElim p.1.1⟩
    simp [graphAlpha]
  | succ m ih =>
    intro V _ _ hn g hAcyc lbl
    classical
    have : Nonempty V := Fintype.card_pos_iff.mp (hn ▸ Nat.succ_pos m)
    obtain ⟨u, hdeg⟩ := hAcyc.exists_degree_le_one
    let V' := {x : V // x ≠ u}; let g' : SimpleGraph V' := g.induce {x : V | x ≠ u}
    let lbl' : g'.edgeSet → Fin 7 := fun e ↦
      lbl ⟨e.1.map Subtype.val, Sym2.ind (fun _ _ h ↦ h) e.1 e.2⟩
    let liftSub : graphDomain g' → graphDomain g := fun p ↦
      ⟨(p.1.1.1, p.1.2.1), p.2.elim (fun h ↦ Or.inl (congrArg Subtype.val h)) Or.inr⟩
    have hrelSub : ∀ p q : graphDomain g',
        graphParamRel g' lbl' p q → graphParamRel g lbl (liftSub p) (liftSub q) := by
      rintro p q ⟨i, j, hij, hadj, hp1, hp2, hq1, hq2, hpat⟩
      refine ⟨i.1, j.1, hij, hadj,
        hp1.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
          (fun h ↦ Or.inr (congrArg Subtype.val h)),
        hp2.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
          (fun h ↦ Or.inr (congrArg Subtype.val h)),
        hq1.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
          (fun h ↦ Or.inr (congrArg Subtype.val h)),
        hq2.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
          (fun h ↦ Or.inr (congrArg Subtype.val h)), ?_⟩
      have hlbl : lbl ⟨s(i.1, j.1), hadj⟩ = lbl' ⟨s(i, j), hadj⟩ := rfl
      rw [hlbl]; dsimp only [liftSub]
      have hijne : (j : V) ≠ (i : V) := Subtype.val_injective.ne hij.ne.symm
      by_cases h1 : p.1.1 = i <;> by_cases h2 : p.1.2 = i <;>
        by_cases h3 : q.1.1 = i <;> by_cases h4 : q.1.2 = i <;>
        simp_all
    have hcard' : Fintype.card V' = m := by rw [Fintype.card_subtype_compl, hn]; simp
    have hIH := ih hcard' g' (hAcyc.induce _) lbl'
    suffices ∃ c₀ : graphDomain g, ∀ p : graphDomain g,
        Relation.EqvGen (graphParamRel g lbl) p c₀ ∨
          ∃ p' : graphDomain g', Relation.EqvGen (graphParamRel g lbl) p (liftSub p') by
      obtain ⟨c₀, hc₀⟩ := this
      exact (graphAlpha_le_add_one_of_cover liftSub hrelSub c₀ hc₀).trans
        (Nat.add_le_add_right hIH 1)
    by_cases hu0 : g.degree u = 0
    · refine ⟨⟨(u, u), Or.inl rfl⟩, fun p ↦ ?_⟩
      by_cases hu : p.1.1 = u ∨ p.1.2 = u
      · have hno : ∀ v, ¬ g.Adj u v := fun v huv ↦ by
          have := g.degree_pos_iff_nonempty.mpr ⟨v, huv⟩; omega
        have heq : p.1.1 = u ∧ p.1.2 = u := by
          rcases p.2 with hab | hadj
          · rcases hu with ha | hb <;> [exact ⟨ha, ha ▸ hab.symm⟩; exact ⟨hb ▸ hab, hb⟩]
          · rcases hu with ha | hb
            · exact False.elim (hno p.1.2 (ha ▸ hadj))
            · exact False.elim (hno p.1.1 (hb ▸ hadj.symm))
        rcases p with ⟨⟨a, b⟩, _⟩; dsimp only at heq
        rcases heq with ⟨rfl, rfl⟩; exact Or.inl (Relation.EqvGen.refl _)
      · push Not at hu
        exact Or.inr ⟨⟨(⟨p.1.1, hu.1⟩, ⟨p.1.2, hu.2⟩),
          p.2.elim (fun h ↦ Or.inl (Subtype.ext h)) Or.inr⟩, Relation.EqvGen.refl _⟩
    · have hdeg1 : g.degree u = 1 := by omega
      obtain ⟨w, hwAdj, hwUniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg1
      have hwu : w ≠ u := hwAdj.ne.symm
      let i := min u w; let j := max u w
      have hij : i < j := by
        rcases lt_or_gt_of_ne hwAdj.ne with h | h
        · simp [i, j, min_eq_left h.le, max_eq_right h.le, h]
        · simp [i, j, min_eq_right h.le, max_eq_left h.le, h]
      have hijAdj : g.Adj i j := by
        rcases lt_or_gt_of_ne hwAdj.ne with h | h
        · simpa [i, j, min_eq_left h.le, max_eq_right h.le] using hwAdj
        · simpa [i, j, min_eq_right h.le, max_eq_left h.le] using hwAdj.symm
      let t := lbl ⟨s(i, j), hijAdj⟩
      let pat (p : graphDomain g) : Fin 2 :=
        properTypePattern t (if p.1.1 = i then 0 else 1) (if p.1.2 = i then 0 else 1)
      let patW := pat ⟨(w, w), Or.inl rfl⟩
      have hmem : ∀ z : graphDomain g, (z.1.1 = u ∨ z.1.2 = u) →
          (z.1.1 = i ∨ z.1.1 = j) ∧ (z.1.2 = i ∨ z.1.2 = j) := fun z hz ↦ by
        have hs : ∀ a b : V, (a = u ∧ b = u) ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u) →
            (a = i ∨ a = j) ∧ (b = i ∨ b = j) := fun a b hab ↦ by
          rcases lt_or_gt_of_ne hwAdj.ne with h | h <;>
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [i, j, h.le]
        apply hs; rcases z.2 with heq | hadj
        · rcases hz with ha | hb <;> [exact Or.inl ⟨ha, ha ▸ heq.symm⟩;
            exact Or.inl ⟨hb ▸ heq, hb⟩]
        · rcases hz with ha | hb
          · exact Or.inr (Or.inl ⟨ha, hwUniq _ (ha ▸ hadj)⟩)
          · exact Or.inr (Or.inr ⟨hwUniq _ (hb ▸ hadj.symm), hb⟩)
      have hwm : w = i ∨ w = j := by
        rcases lt_or_gt_of_ne hwAdj.ne with h | h <;> simp [i, j, h.le]
      by_cases hex : ∃ q : graphDomain g, (q.1.1 = u ∨ q.1.2 = u) ∧ pat q ≠ patW
      · obtain ⟨c₀, hc₀u, hc₀p⟩ := hex; refine ⟨c₀, fun p ↦ ?_⟩
        by_cases hu : p.1.1 = u ∨ p.1.2 = u
        · by_cases hpW : pat p = patW
          · exact Or.inr ⟨⟨(⟨w, hwu⟩, ⟨w, hwu⟩), Or.inl rfl⟩, Relation.EqvGen.rel _ _
              ⟨i, j, hij, hijAdj, (hmem p hu).1, (hmem p hu).2, hwm, hwm, hpW⟩⟩
          · exact Or.inl (Relation.EqvGen.rel _ _ ⟨i, j, hij, hijAdj, (hmem p hu).1,
              (hmem p hu).2, (hmem c₀ hc₀u).1, (hmem c₀ hc₀u).2, fin2_ne_eq hpW hc₀p⟩)
        · push Not at hu
          exact Or.inr ⟨⟨(⟨p.1.1, hu.1⟩, ⟨p.1.2, hu.2⟩),
            p.2.elim (fun h ↦ Or.inl (Subtype.ext h)) Or.inr⟩, Relation.EqvGen.refl _⟩
      · push Not at hex; refine ⟨⟨(u, u), Or.inl rfl⟩, fun p ↦ ?_⟩
        by_cases hu : p.1.1 = u ∨ p.1.2 = u
        · exact Or.inr ⟨⟨(⟨w, hwu⟩, ⟨w, hwu⟩), Or.inl rfl⟩, Relation.EqvGen.rel _ _
            ⟨i, j, hij, hijAdj, (hmem p hu).1, (hmem p hu).2, hwm, hwm, hex p hu⟩⟩
        · push Not at hu
          exact Or.inr ⟨⟨(⟨p.1.1, hu.1⟩, ⟨p.1.2, hu.2⟩),
            p.2.elim (fun h ↦ Or.inl (Subtype.ext h)) Or.inr⟩, Relation.EqvGen.refl _⟩

private def connectedComponentEquivDelete {V : Type*} (g : SimpleGraph V) {e : Sym2 V}
    (hnb : ¬ g.IsBridge e) :
    g.ConnectedComponent ≃ (g.deleteEdges {e}).ConnectedComponent where
  toFun c := Quot.liftOn c (g.deleteEdges {e}).connectedComponentMk fun _ _ h ↦
    SimpleGraph.ConnectedComponent.sound (h.reachable_deleteEdges_of_not_isBridge hnb)
  invFun c := Quot.liftOn c g.connectedComponentMk fun _ _ h ↦
    SimpleGraph.ConnectedComponent.sound (h.mono (SimpleGraph.deleteEdges_le {e}))
  left_inv c := c.ind fun _ ↦ rfl
  right_inv c := c.ind fun _ ↦ rfl

private lemma graphAlpha_le_card_edges_add_card_cc {V : Type*} [LinearOrder V] [Fintype V] :
    ∀ (m : ℕ) (g : SimpleGraph V) [Fintype g.edgeSet], g.cyclomaticNumber = m →
      ∀ (lbl : g.edgeSet → Fin 7),
        graphAlpha g lbl ≤ g.edgeFinset.card + Nat.card g.ConnectedComponent
  | 0, g, _, hm, lbl => by
    have hAcyc := SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hm
    have hle := graphAlpha_le_card_of_isAcyclic rfl g hAcyc lbl
    have hsum := hAcyc.ncard_edgeSet_add_card_connectedComponent
    rw [← g.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card (α := V)] at hsum
    omega
  | m + 1, g, _, hm, lbl => by
    classical
    have hnotAcyc : ¬ g.IsAcyclic := fun h ↦ by
      have := SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr h; omega
    rw [SimpleGraph.isAcyclic_iff_forall_isBridge] at hnotAcyc; push Not at hnotAcyc
    obtain ⟨e, he, hnb⟩ := hnotAcyc
    let g' := g.deleteEdges {e}
    let lbl' : g'.edgeSet → Fin 7 := fun f ↦
      lbl ⟨f.1, SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) f.2⟩
    have hm' : g'.cyclomaticNumber = m := by
      have hcyc := SimpleGraph.cyclomaticNumber_deleteEdges_singleton_of_not_isBridge he hnb
      change (g.deleteEdges {e}).cyclomaticNumber = m; omega
    have hIH := graphAlpha_le_card_edges_add_card_cc m g' hm' lbl'
    have hedge : g'.edgeFinset.card + 1 = g.edgeFinset.card := by
      have hfin : g'.edgeFinset = g.edgeFinset \ {e} := by
        ext x; simp [g', SimpleGraph.edgeSet_deleteEdges]
      rw [hfin]; simpa using Finset.card_sdiff_add_card_eq_card
        (Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr he))
    have hcc : Nat.card g'.ConnectedComponent = Nat.card g.ConnectedComponent :=
      (Nat.card_congr (connectedComponentEquivDelete g hnb)).symm
    obtain ⟨i, j, hij, hadj, heq⟩ :=
      show ∃ i j : V, i < j ∧ g.Adj i j ∧ e = s(i, j) from
        ⟨(orderedEndpoints e).1, (orderedEndpoints e).2, orderedEndpoints_lt he⟩
    let t := lbl ⟨s(i, j), hadj⟩
    let c₀ : graphDomain g :=
      if properTypePattern t 0 1 ≠ properTypePattern t 0 0 then ⟨(i, j), Or.inr hadj⟩
      else ⟨(j, i), Or.inr hadj.symm⟩
    let liftSub : graphDomain g' → graphDomain g := fun p ↦
      ⟨p.1, p.2.elim Or.inl fun h ↦ Or.inr (SimpleGraph.deleteEdges_le _ h)⟩
    have hrelSub : ∀ p q : graphDomain g',
        graphParamRel g' lbl' p q → graphParamRel g lbl (liftSub p) (liftSub q) := by
      rintro p q ⟨a, b, hab, hadj', hp1, hp2, hq1, hq2, hpat⟩
      refine ⟨a, b, hab, SimpleGraph.deleteEdges_le _ hadj', hp1, hp2, hq1, hq2, ?_⟩
      simpa [lbl'] using hpat
    have hcov : ∀ p : graphDomain g, Relation.EqvGen (graphParamRel g lbl) p c₀ ∨
        ∃ p' : graphDomain g', Relation.EqvGen (graphParamRel g lbl) p (liftSub p') := fun p ↦ by
      by_cases hp' : p.1 ∈ graphDomain g'
      · exact Or.inr ⟨⟨p.1, hp'⟩, Relation.EqvGen.refl _⟩
      · have hnot : ¬ (p.1.1 = p.1.2 ∨ g'.Adj p.1.1 p.1.2) := hp'; push Not at hnot
        have hadjp := p.2.resolve_left hnot.1
        have hmem : s(p.1.1, p.1.2) = s(i, j) := by
          have h2 := hnot.2; rw [SimpleGraph.deleteEdges_adj] at h2; push Not at h2
          exact (h2 hadjp).trans heq
        have hpmem : (p.1.1 = i ∨ p.1.1 = j) ∧ (p.1.2 = i ∨ p.1.2 = j) := by
          rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        by_cases hp0 : properTypePattern t
            (if p.1.1 = i then 0 else 1) (if p.1.2 = i then 0 else 1) = properTypePattern t 0 0
        · refine Or.inr ⟨⟨(i, i), Or.inl rfl⟩, Relation.EqvGen.rel _ _
            ⟨i, j, hij, hadj, hpmem.1, hpmem.2, Or.inl rfl, Or.inl rfl, ?_⟩⟩
          simpa [t, liftSub] using hp0
        · by_cases hp1 : properTypePattern t
              (if p.1.1 = i then 0 else 1) (if p.1.2 = i then 0 else 1) = properTypePattern t 1 1
          · refine Or.inr ⟨⟨(j, j), Or.inl rfl⟩, Relation.EqvGen.rel _ _
              ⟨i, j, hij, hadj, hpmem.1, hpmem.2, Or.inr rfl, Or.inr rfl, ?_⟩⟩
            simpa [t, liftSub, hij.ne.symm] using hp1
          · have hc₀mem : (c₀.1.1 = i ∨ c₀.1.1 = j) ∧ (c₀.1.2 = i ∨ c₀.1.2 = j) := by
              dsimp only [c₀]; split_ifs <;> simp
            have hc₀pat : properTypePattern t (if c₀.1.1 = i then 0 else 1)
                (if c₀.1.2 = i then 0 else 1) ≠ properTypePattern t 0 0 := by
              by_cases h01 : properTypePattern t 0 1 ≠ properTypePattern t 0 0
              · have hc₀eq : c₀ = ⟨(i, j), Or.inr hadj⟩ := by dsimp only [c₀]; split_ifs; rfl
                rw [hc₀eq]; simpa [hij.ne.symm] using h01
              · have hc₀eq : c₀ = ⟨(j, i), Or.inr hadj.symm⟩ := by dsimp only [c₀]; split_ifs; rfl
                rw [hc₀eq]; simp only [hij.ne.symm, ↓reduceIte]
                rcases exists_pat_ne_diag t with h | h | h
                · exact False.elim (h01 h)
                · exact h
                · exact False.elim (hp1 (fin2_ne_eq hp0 h))
            exact Or.inl (Relation.EqvGen.rel _ _ ⟨i, j, hij, hadj, hpmem.1, hpmem.2,
              hc₀mem.1, hc₀mem.2, fin2_ne_eq hp0 hc₀pat⟩)
    have hcard := graphAlpha_le_add_one_of_cover liftSub hrelSub c₀ hcov
    omega

/-- For any finite groupoid diagram `G`, `paramAlpha G ≤ G.k + G.c`. -/
theorem paramAlpha_le_k_add_c {V : Type*} [LinearOrder V] [Finite V] (G : GroupoidDiagram V) :
    paramAlpha G ≤ G.k + G.c := by
  classical
  have := Fintype.ofFinite V
  have hle := graphAlpha_le_card_edges_add_card_cc G.graph.cyclomaticNumber G.graph rfl G.label
  change paramAlpha G ≤ G.graph.edgeFinset.card + Nat.card G.graph.ConnectedComponent at hle
  rwa [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card, ← GroupoidDiagram.k_def,
    ← GroupoidDiagram.c_def] at hle

/-- For any $k$-configuration `C`, `C.alpha ≤ k + C.diagram.c`. -/
theorem Config.alpha_le_k_add_c {k n : ℕ} (C : Config k n) : C.alpha ≤ k + C.diagram.c := by
  simpa [Config.alpha_def, C.diagram_k_eq] using paramAlpha_le_k_add_c C.diagram

/-- For any finite perfect-matching groupoid diagram `G`, `paramAlpha G = 2 * G.k`. -/
theorem GroupoidDiagram.IsPerfectMatching.paramAlpha_eq {V : Type*} [LinearOrder V] [Finite V]
    {G : GroupoidDiagram V} (hG : G.IsPerfectMatching) : paramAlpha G = 2 * G.k := by
  classical
  have := Fintype.ofFinite V
  let M := toPerfectMatching G hG
  let cellEdge : DiagramDomain G → G.graph.edgeSet := fun p ↦
    ⟨s(p.1.1, M.val p.1.1),
      G.graph.mem_edgeSet.mpr ((toPerfectMatching_val_eq_iff G hG p.1.1 (M.val p.1.1)).mp rfl)⟩
  let cellPat : DiagramDomain G → Fin 2 := fun p ↦
    let ij := orderedEndpoints (cellEdge p).1
    properTypePattern (G.label (cellEdge p))
      (if p.1.1 = ij.1 then 0 else 1) (if p.1.2 = ij.1 then 0 else 1)
  have hwdEqv : ∀ p q : DiagramDomain G,
      Relation.EqvGen (paramRel G) p q → (cellEdge p, cellPat p) = (cellEdge q, cellPat q) := by
    intro p q hpq
    induction hpq with
    | rel p q h =>
      obtain ⟨i, j, hij, hadj, hp1, _, hq1, _, hpat⟩ := h
      have hm1 : M.val i = j := (toPerfectMatching_val_eq_iff G hG i j).mpr hadj
      have hm2 : M.val j = i := (toPerfectMatching_val_eq_iff G hG j i).mpr hadj.symm
      have hpE : s(p.1.1, M.val p.1.1) = s(i, j) := by
        rcases hp1 with rfl | rfl; · rw [hm1]
        · rw [hm2, Sym2.eq_swap]
      have hqE : s(q.1.1, M.val q.1.1) = s(i, j) := by
        rcases hq1 with rfl | rfl; · rw [hm1]
        · rw [hm2, Sym2.eq_swap]
      have hce : cellEdge p = cellEdge q := Subtype.ext (hpE.trans hqE.symm)
      refine Prod.ext hce ?_
      have hijP : orderedEndpoints (cellEdge p).1 = (i, j) := by
        change orderedEndpoints s(p.1.1, M.val p.1.1) = (i, j)
        rw [hpE, orderedEndpoints_mk, min_eq_left hij.le, max_eq_right hij.le]
      have hijQ : orderedEndpoints (cellEdge q).1 = (i, j) := by
        change orderedEndpoints s(q.1.1, M.val q.1.1) = (i, j)
        rw [hqE, orderedEndpoints_mk, min_eq_left hij.le, max_eq_right hij.le]
      have hlbl : G.label (cellEdge p) = G.label ⟨s(i, j), hadj⟩ :=
        congrArg G.label (Subtype.ext hpE)
      dsimp only [cellPat]; rw [← hce, hijP, hlbl]
      simpa [hijQ, hce, hlbl] using hpat
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let invCell : G.graph.edgeSet × Fin 2 → DiagramDomain G := fun ⟨e, b⟩ ↦
    let ij := orderedEndpoints e.1; let ab := invAB (G.label e) b
    ⟨(if ab.1 = 0 then ij.1 else ij.2, if ab.2 = 0 then ij.1 else ij.2), by
      have hlt := orderedEndpoints_lt e.2; rw [mem_diagramDomain_iff]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr hlt.2.1;
        exact Or.inr hlt.2.1.symm; exact Or.inl rfl]⟩
  have hInvPat : ∀ (e : G.graph.edgeSet) (b : Fin 2),
      cellEdge (invCell (e, b)) = e ∧ cellPat (invCell (e, b)) = b := fun e b ↦ by
    have hlt := orderedEndpoints_lt e.2
    have hm1 : M.val (orderedEndpoints e.1).1 = (orderedEndpoints e.1).2 :=
      (toPerfectMatching_val_eq_iff G hG _ _).mpr hlt.2.1
    have hm2 : M.val (orderedEndpoints e.1).2 = (orderedEndpoints e.1).1 :=
      (toPerfectMatching_val_eq_iff G hG _ _).mpr hlt.2.1.symm
    have hce : cellEdge (invCell (e, b)) = e := Subtype.ext (by
      change s((invCell (e, b)).1.1, M.val (invCell (e, b)).1.1) = e.1
      dsimp only [invCell]; split_ifs
      · rw [hm1]; exact hlt.2.2.symm
      · rw [hm2, Sym2.eq_swap]; exact hlt.2.2.symm)
    refine ⟨hce, ?_⟩
    dsimp only [cellPat]; rw [hce]
    dsimp only [invCell]
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by omega
    have hinv := properTypePattern_invAB (G.label e) b
    rcases h01 (invAB (G.label e) b).1 with h1 | h1 <;>
      rcases h01 (invAB (G.label e) b).2 with h2 | h2 <;>
      simp [h1, h2, hlt.1.ne.symm] <;> simpa [h1, h2] using hinv
  let qEquiv : Quotient (Relation.EqvGen.setoid (paramRel G)) ≃ G.graph.edgeSet × Fin 2 :=
    { toFun := Quotient.lift (fun p ↦ (cellEdge p, cellPat p)) hwdEqv
      invFun := fun eb ↦ Quotient.mk _ (invCell eb)
      left_inv := fun q ↦ Quotient.inductionOn q fun p ↦ Quotient.sound (by
        let e := cellEdge p; let b := cellPat p
        obtain ⟨hce, hcp⟩ := hInvPat e b; have hlt := orderedEndpoints_lt e.2
        let i := (orderedEndpoints e.1).1; let j := (orderedEndpoints e.1).2
        have hsub1 : ∀ z : DiagramDomain G, cellEdge z = e → z.1.1 = i ∨ z.1.1 = j := fun z hz ↦ by
          have hz1 : s(z.1.1, M.val z.1.1) = s(i, j) := (congrArg Subtype.val hz).trans hlt.2.2
          have hmem : z.1.1 ∈ (s(i, j) : Sym2 V) := by
            rw [← hz1]; exact Sym2.mem_mk_left _ _
          simpa [Sym2.mem_iff] using hmem
        have hsub2 : ∀ z : DiagramDomain G, cellEdge z = e → z.1.2 = i ∨ z.1.2 = j := fun z hz ↦ by
          rcases (mem_diagramDomain_iff G z.1).mp z.2 with heq | hadj
          · rw [← heq]; exact hsub1 z hz
          · have hz1 : s(z.1.1, M.val z.1.1) = s(i, j) := (congrArg Subtype.val hz).trans hlt.2.2
            have hz2 := (toPerfectMatching_val_eq_iff G hG z.1.1 z.1.2).mpr hadj
            have hmem : z.1.2 ∈ (s(i, j) : Sym2 V) := by
              rw [← hz1, ← hz2]; exact Sym2.mem_mk_right _ _
            simpa [Sym2.mem_iff] using hmem
        refine Relation.EqvGen.rel _ _ ⟨i, j, hlt.1, hlt.2.1,
          hsub1 _ hce, hsub2 _ hce, hsub1 p rfl, hsub2 p rfl, ?_⟩
        have h1 : cellPat (invCell (e, b)) = properTypePattern (G.label ⟨s(i, j), hlt.2.1⟩)
            (if (invCell (e, b)).1.1 = i then 0 else 1)
            (if (invCell (e, b)).1.2 = i then 0 else 1) := by
          dsimp only [cellPat]; rw [hce]
          exact congrArg (fun x ↦ properTypePattern (G.label x) _ _) (Subtype.ext hlt.2.2)
        have h2 : b = properTypePattern (G.label ⟨s(i, j), hlt.2.1⟩)
            (if p.1.1 = i then 0 else 1) (if p.1.2 = i then 0 else 1) := by
          dsimp only [b, cellPat]
          exact congrArg (fun x ↦ properTypePattern (G.label x) _ _) (Subtype.ext hlt.2.2)
        exact h1.symm.trans (hcp.trans h2))
      right_inv := fun ⟨e, b⟩ ↦ Prod.ext (hInvPat e b).1 (hInvPat e b).2 }
  rw [paramAlpha_def, Nat.card_congr qEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, ← Nat.card_eq_fintype_card, ← GroupoidDiagram.k_def, mul_comm]

/-- For any disjoint $k$-configuration `C`, `C.alpha = 2 * k`. -/
theorem Config.IsDisjoint.alpha_eq {k n : ℕ} {C : Config k n} (h : C.IsDisjoint) :
    C.alpha = 2 * k := by
  rw [Config.alpha_def, (C.diagram_isPerfectMatching_iff_isDisjoint.mpr h).paramAlpha_eq,
    C.diagram_k_eq]

/-- Entry count identity `configBeta op C = 2 * C.diagram.k + C.diagram.v` in terms of the
configuration diagram. -/
theorem configBeta_eq_add_diagram_v {k n : ℕ} (op : Fin n → Fin n → Fin n) (C : Config k n) :
    configBeta op C = 2 * C.diagram.k + C.diagram.v := by
  rw [configBeta_eq_card_domain, card_diagramDomain]

/-- Entry count identity `configBeta op C = 2 * k + C.gamma` for any $k$-configuration `C`. -/
theorem configBeta_eq {k n : ℕ} (op : Fin n → Fin n → Fin n) (C : Config k n) :
    configBeta op C = 2 * k + C.gamma := by
  rw [configBeta_eq_add_diagram_v, C.diagram_k_eq, C.gamma_eq_diagram_v]

private lemma compMk_orderedEndpoints {V : Type*} [LinearOrder V] {g : SimpleGraph V}
    {x y : V} (hxy : g.Adj x y) :
    g.connectedComponentMk (orderedEndpoints s(x, y)).1 = g.connectedComponentMk x := by
  rcases lt_or_gt_of_ne hxy.ne with h | h
  · simp [orderedEndpoints_mk, min_eq_left h.le]
  · simpa [orderedEndpoints_mk, min_eq_right h.le] using
      SimpleGraph.ConnectedComponent.sound hxy.symm.reachable

private lemma compMap_surjective {V : Type*} [LinearOrder V] (G : GroupoidDiagram V) :
    Function.Surjective (fun e : G.graph.edgeSet ↦
      G.graph.connectedComponentMk (orderedEndpoints e.1).1) := fun c ↦ by
  obtain ⟨u, hu⟩ := c.nonempty_supp; obtain ⟨v, huv⟩ := G.no_isolated u
  exact ⟨⟨s(u, v), huv⟩, (compMk_orderedEndpoints huv).trans ((c.mem_supp_iff u).mp hu)⟩

private lemma reachable_of_isPerfectMatching {V : Type*} [LinearOrder V] {G : GroupoidDiagram V}
    (hG : G.IsPerfectMatching) {u w : V} (hreach : G.graph.Reachable u w) :
    w = u ∨ G.graph.Adj u w := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Or.inl rfl
  | @cons a b c hab q ih =>
    rcases ih with rfl | hbc
    · exact Or.inr hab
    · obtain ⟨_, _, hu⟩ := hG b; exact Or.inl ((hu a hab.symm).trans (hu c hbc).symm).symm

/-- Every finite groupoid diagram satisfies `G.c ≤ G.k`. -/
theorem GroupoidDiagram.c_le_k {V : Type*} [LinearOrder V] [Finite V] (G : GroupoidDiagram V) :
    G.c ≤ G.k := by
  rw [GroupoidDiagram.c_def, GroupoidDiagram.k_def]
  exact Nat.card_le_card_of_surjective _ (compMap_surjective G)

/-- For any finite groupoid diagram `G`, `G.c = G.k ↔ G.IsPerfectMatching`. -/
theorem GroupoidDiagram.c_eq_k_iff_isPerfectMatching {V : Type*} [LinearOrder V] [Finite V]
    (G : GroupoidDiagram V) : G.c = G.k ↔ G.IsPerfectMatching := by
  classical
  have := Fintype.ofFinite V
  let g : G.graph.edgeSet → G.graph.ConnectedComponent := fun e ↦
    G.graph.connectedComponentMk (orderedEndpoints e.1).1
  constructor
  · intro hck x
    have hcard : Fintype.card G.graph.edgeSet = Fintype.card G.graph.ConnectedComponent := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← GroupoidDiagram.k_def,
        ← GroupoidDiagram.c_def, hck]
    have hinj := ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨compMap_surjective G, hcard⟩).1
    obtain ⟨y, hxy⟩ := G.no_isolated x
    refine ⟨y, hxy, fun z hxz ↦ ?_⟩
    have heq : g ⟨s(x, z), hxz⟩ = g ⟨s(x, y), hxy⟩ :=
      (compMk_orderedEndpoints hxz).trans (compMk_orderedEndpoints hxy).symm
    rcases Sym2.eq_iff.mp (congrArg Subtype.val (hinj heq)) with ⟨_, rfl⟩ | ⟨hxz', _⟩
    · rfl
    · exact False.elim (hxy.ne hxz')
  · intro hpm
    have hinj : Function.Injective g := fun e₁ e₂ hge ↦ by
      have h1 := orderedEndpoints_lt e₁.2; have h2 := orderedEndpoints_lt e₂.2
      rcases reachable_of_isPerfectMatching hpm (SimpleGraph.ConnectedComponent.exact hge) with
        heq | hadj
      · obtain ⟨_, _, hu⟩ := hpm (orderedEndpoints e₁.1).1
        have hsnd := (hu _ h1.2.1).trans (hu _ (heq ▸ h2.2.1)).symm
        exact Subtype.ext (h1.2.2.trans (by rw [← heq, hsnd, ← h2.2.2]))
      · obtain ⟨_, _, hu1⟩ := hpm (orderedEndpoints e₁.1).1
        obtain ⟨_, _, hu2⟩ := hpm (orderedEndpoints e₂.1).1
        have h1' := (hu1 _ h1.2.1).trans (hu1 _ hadj).symm
        have h2' := (hu2 _ h2.2.1).trans (hu2 _ hadj.symm).symm
        exact Subtype.ext (h1.2.2.trans (by rw [h1', ← h2', Sym2.eq_swap, ← h2.2.2]))
    exact le_antisymm G.c_le_k
      (by
        rw [GroupoidDiagram.c_def, GroupoidDiagram.k_def]
        exact Nat.card_le_card_of_injective g hinj)

/-- Combined component-count bound `G.c ≤ G.k` and equality characterization
`G.c = G.k ↔ G.IsPerfectMatching`. -/
theorem GroupoidDiagram.c_le_k_and_eq_iff {V : Type*} [LinearOrder V] [Finite V]
    (G : GroupoidDiagram V) : G.c ≤ G.k ∧ (G.c = G.k ↔ G.IsPerfectMatching) :=
  ⟨G.c_le_k, G.c_eq_k_iff_isPerfectMatching⟩

/-- Component bound `C.diagram.c ≤ k` for every $k$-configuration `C`. -/
theorem Config.diagram_c_le_k {k n : ℕ} (C : Config k n) : C.diagram.c ≤ k := by
  simpa [C.diagram_k_eq] using C.diagram.c_le_k

/-- Equality `C.diagram.c = k` holds if and only if `C` is disjoint. -/
theorem Config.diagram_c_eq_k_iff_isDisjoint {k n : ℕ} (C : Config k n) :
    C.diagram.c = k ↔ C.IsDisjoint := by
  have h1 : C.diagram.c = C.diagram.k ↔ C.diagram.IsPerfectMatching :=
    C.diagram.c_eq_k_iff_isPerfectMatching
  rw [C.diagram_k_eq] at h1
  exact h1.trans C.diagram_isPerfectMatching_iff_isDisjoint

/-- Strict inequality `C.diagram.c < k` for every non-disjoint $k$-configuration `C`. -/
theorem Config.diagram_c_lt_k_of_not_isDisjoint {k n : ℕ} {C : Config k n}
    (h : ¬ C.IsDisjoint) : C.diagram.c < k :=
  lt_of_le_of_ne C.diagram_c_le_k fun heq ↦ h (C.diagram_c_eq_k_iff_isDisjoint.mp heq)

end Lemma3Repaired

end Papers.arxiv_2407_16766
