module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Giang Trinh, Belaid Benhamou, "Static
   Analysis of Logic Programs via Boolean Networks", arXiv:2407.09015,
   https://arxiv.org/abs/2407.09015. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09015.FixpointSemantics
public import Papers.arxiv_2407_09015.PolyTimeTwoModels
import Mathlib.Tactic.FinCases
import Papers.arxiv_2407_09015.SignedCycleGraph

/-!
# Paper Examples and Non-Degenerate Joint Witnesses

This module formalizes all three worked examples from `arXiv:2407.09015` ("Static Analysis of
Logic Programs via Boolean Networks" by Van-Giang Trinh and Belaid Benhamou), together with
non-degenerate joint non-vacuity witnesses for every headline theorem in the paper:

* **Example 1 (`example:stable-supported`, Fig. 1)**:
  `P = {a ← b, a ← ~b, b ← c, c ← b}` over `Fin 3` (`0 = a, 1 = b, 2 = c`), proving
  `ig(f) < dg(P)` (strict subgraph), `supp(P) = {{a}, {a, b, c}}`, and `sm(P) = {{a}}`.
* **Example 2 (`example:pos-neg-cycle`, Fig. 2)**:
  `P₁ = {a ← ~b, b ← ~c, c ← a}` (positive 3-cycle with two negative arcs, `NoFacts`,
  `sm(P₁) = {{a, c}, {b}}`) and `P₂ = {a ← b, b ← ~c, c ← a}` (negative 3-cycle, `NoFacts`,
  `EveryAtomInHead`, `sm(P₂) = ∅`).
* **Example 3 (`example:two-stable-models`)**:
  `P = {a ← ~b, b ← ~a, b ← ~c, c ← ~b}` (strongly connected, has arc, no negative cycle,
  acyclic `dg⁺`, `NoFacts`, `sm(P) = {{b}, {a, c}}`), including exact evaluation of the
  polynomial-time Word-RAM coloring algorithm `parityColorList`.
* **Non-degenerate witnesses** for Proposition `proposition:acyclic-program`,
  Proposition `proposition:positive-cycle` (both branches),
  Proposition `proposition:negative-cycle`, Theorem `theorem:no-positive-cycle`,
  Proposition `proposition:ubound-pfvs`, Theorem `theorem:neg-model-existence`,
  Theorem `theorem:locally-stratified-lp`, and Theorem `theorem:one-scc-two-stable-models`.
-/

public section

namespace Papers.arxiv_2407_09015

open LogicProgram

private theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-! ### Example 1 (`example:stable-supported`, `main.tex:280–288`, Fig. 1) -/

/-- Example 1 (`example:stable-supported`): `a ← b; a ← ~b; b ← c; c ← b` over `Fin 3`
(`0 = a`, `1 = b`, `2 = c`). -/
def example1LP : LogicProgram (Fin 3) where
  rules := {⟨0, {1}, ∅⟩, ⟨0, ∅, {1}⟩, ⟨1, {2}, ∅⟩, ⟨2, {1}, ∅⟩}

theorem example1LP_atoms : example1LP.atoms = Finset.univ := by
  ext a
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp [example1LP, LogicProgram.mem_atoms, Rule.mem_atoms]

/-- In Example 1, `ig(f) < dg(P)` strictly: `(b, a, +)` and `(b, a, -)` belong to `dg(P)` but
not to `ig(f)`, because `f_a(x) = x_b ∨ ¬x_b = true` is constant. -/
theorem example1_ig_lt_dg :
    example1LP.bnEncoding.influenceGraph < example1LP.depGraph := by
  rw [lt_iff_le_and_ne]
  refine ⟨example1LP.theorem_ig_dg, ?_⟩
  intro heq
  have h0 : (0 : Fin 3) ∈ example1LP.atoms := by rw [example1LP_atoms]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ example1LP.atoms := by rw [example1LP_atoms]; exact Finset.mem_univ _
  let a0 : example1LP.Atom := ⟨0, h0⟩
  let a1 : example1LP.Atom := ⟨1, h1⟩
  have hdg : example1LP.depGraph.Adj a1 a0 .pos := by
    rw [SignedDigraph.adj_pos, depGraph_pos_adj]
    exact ⟨⟨0, {1}, ∅⟩, by simp [example1LP], rfl, by simp [a1]⟩
  rw [← heq] at hdg
  obtain ⟨x, h0x, h1x⟩ := (BooleanNetwork.influenceGraph_pos_iff_update _ a1 a0).mp hdg
  have hconst : ∀ z : example1LP.Atom → Bool, example1LP.bnEncoding.eval a0 z = true := by
    intro z
    rw [example1LP.bnEncoding_eval_eq_true_iff]
    cases hz : z a1 with
    | true =>
      refine ⟨⟨0, {1}, ∅⟩, by simp [example1LP], rfl, ?_, by simp⟩
      rw [Finset.singleton_subset_iff]
      exact (example1LP.mem_stateToInterp_iff z a1).mpr hz
    | false =>
      refine ⟨⟨0, ∅, {1}⟩, by simp [example1LP], rfl, by simp, ?_⟩
      rw [Finset.disjoint_singleton_left]
      intro hmem
      have := (example1LP.mem_stateToInterp_iff z a1).mp hmem
      rw [hz] at this; cases this
  rw [hconst] at h0x
  cases h0x

/-- In Example 1, the supported models are `{a}` (`{0}`) and `{a, b, c}` (`{0, 1, 2}`). -/
theorem example1_supportedModels :
    example1LP.supportedModels = {{(0 : Fin 3)}, {(0 : Fin 3), 1, 2}} := by
  have h0 : (0 : Fin 3) ∈ example1LP.atoms := by rw [example1LP_atoms]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ example1LP.atoms := by rw [example1LP_atoms]; exact Finset.mem_univ _
  have h2 : (2 : Fin 3) ∈ example1LP.atoms := by rw [example1LP_atoms]; exact Finset.mem_univ _
  ext I
  simp only [mem_supportedModels, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [isSupportedModel_iff_isClarkModel, isClarkModel_iff]
  constructor
  · rintro ⟨_, hiff⟩
    have h0in : (0 : Fin 3) ∈ I := by
      rw [hiff 0 h0]
      by_cases h1in : (1 : Fin 3) ∈ I
      · exact ⟨⟨0, {1}, ∅⟩, by simp [example1LP], rfl, by simp [h1in], by simp⟩
      · exact ⟨⟨0, ∅, {1}⟩, by simp [example1LP], rfl, by simp, by simp [h1in]⟩
    have h12 : (1 : Fin 3) ∈ I ↔ (2 : Fin 3) ∈ I := by
      constructor
      · intro h1in
        obtain ⟨r, hr, hrhead, hpos, _⟩ := (hiff 1 h1).mp h1in
        simp only [example1LP, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · cases hrhead
        · cases hrhead
        · exact hpos (Finset.mem_singleton_self 2)
        · cases hrhead
      · intro h2in
        obtain ⟨r, hr, hrhead, hpos, _⟩ := (hiff 2 h2).mp h2in
        simp only [example1LP, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · cases hrhead
        · cases hrhead
        · cases hrhead
        · exact hpos (Finset.mem_singleton_self 1)
    by_cases h1in : (1 : Fin 3) ∈ I
    · right
      have h2in : (2 : Fin 3) ∈ I := h12.mp h1in
      ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [h0in, h1in, h2in]
    · left
      have h2not : (2 : Fin 3) ∉ I := fun h2in ↦ h1in (h12.mpr h2in)
      ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [h0in, h1in, h2not]
  · rintro (rfl | rfl)
    · refine ⟨by rw [example1LP_atoms]; exact Finset.subset_univ _, ?_⟩
      intro a _
      rcases fin3_cases a with rfl | rfl | rfl
      · simp only [Finset.mem_singleton, true_iff]
        exact ⟨⟨0, ∅, {1}⟩, by simp [example1LP], rfl, by simp, by decide⟩
      · constructor
        · intro h; simp at h
        · rintro ⟨r, hr, hrhead, hpos, _⟩
          simp only [example1LP, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · cases hrhead
          · cases hrhead
          · have := hpos (Finset.mem_singleton_self 2); simp at this
          · cases hrhead
      · constructor
        · intro h; simp at h
        · rintro ⟨r, hr, hrhead, hpos, _⟩
          simp only [example1LP, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · cases hrhead
          · cases hrhead
          · cases hrhead
          · have := hpos (Finset.mem_singleton_self 1); simp at this
    · refine ⟨by rw [example1LP_atoms]; exact Finset.subset_univ _, ?_⟩
      intro a _
      rcases fin3_cases a with rfl | rfl | rfl
      · exact iff_of_true (by simp)
          ⟨⟨0, {1}, ∅⟩, by simp [example1LP], rfl, by decide, by simp⟩
      · exact iff_of_true (by simp)
          ⟨⟨1, {2}, ∅⟩, by simp [example1LP], rfl, by decide, by simp⟩
      · exact iff_of_true (by simp)
          ⟨⟨2, {1}, ∅⟩, by simp [example1LP], rfl, by decide, by simp⟩

/-- In Example 1, `{a}` (`{0}`) is the unique stable model (`{a, b, c}` is supported but not
stable). -/
theorem example1_stableModels : example1LP.stableModels = {{(0 : Fin 3)}} := by
  ext I
  rw [mem_stableModels, Set.mem_singleton_iff]
  constructor
  · intro hI
    have hsupp : I ∈ example1LP.supportedModels :=
      mem_supportedModels.mpr hI.isSupportedModel
    rw [example1_supportedModels, Set.mem_insert_iff, Set.mem_singleton_iff] at hsupp
    rcases hsupp with rfl | rfl
    · rfl
    · exfalso
      have hher : (example1LP.reduct {(0 : Fin 3), 1, 2}).IsHerbrandModel {(0 : Fin 3)} := by
        rw [isHerbrandModel_iff]
        refine ⟨?_, ?_⟩
        · rw [Finset.singleton_subset_iff]
          exact (example1LP.reduct {(0 : Fin 3), 1, 2}).head_mem_atoms
            (mem_reduct_rules.mpr ⟨⟨0, {1}, ∅⟩, by simp [example1LP], by simp, rfl⟩)
        · intro r' hr' hpos _
          obtain ⟨r, hr, hdisj, rfl⟩ := mem_reduct_rules.mp hr'
          simp only [example1LP, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact Finset.mem_singleton_self 0
          · exact (Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self 1) (by simp)).elim
          · have := hpos (Finset.mem_singleton_self 2); simp at this
          · have := hpos (Finset.mem_singleton_self 1); simp at this
      have hsub := leastModel_subset_of_isHerbrandModel
        (example1LP.reduct_isPositive {(0 : Fin 3), 1, 2}) hher
      have h1in : (1 : Fin 3) ∈ (example1LP.reduct {(0 : Fin 3), 1, 2}).leastModel := by
        rw [← (isStableModel_iff.mp hI).2]; simp
      have := hsub h1in
      simp at this
  · rintro rfl
    rw [isStableModel_iff]
    refine ⟨by rw [example1LP_atoms]; exact Finset.subset_univ _, ?_⟩
    apply Finset.Subset.antisymm
    · rw [Finset.singleton_subset_iff]
      have hmod := (example1LP.reduct {(0 : Fin 3)}).leastModel_isHerbrandModel
      exact (isHerbrandModel_iff.mp hmod).2 ⟨0, ∅, ∅⟩
        (mem_reduct_rules.mpr ⟨⟨0, ∅, {1}⟩, by simp [example1LP], by decide, rfl⟩)
        (Finset.empty_subset _) (by simp)
    · apply leastModel_subset_of_isHerbrandModel (example1LP.reduct_isPositive {(0 : Fin 3)})
      rw [isHerbrandModel_iff]
      refine ⟨?_, ?_⟩
      · rw [Finset.singleton_subset_iff]
        exact (example1LP.reduct {(0 : Fin 3)}).head_mem_atoms
          (mem_reduct_rules.mpr ⟨⟨0, ∅, {1}⟩, by simp [example1LP], by decide, rfl⟩)
      · intro r' hr' hpos _
        obtain ⟨r, hr, _, rfl⟩ := mem_reduct_rules.mp hr'
        simp only [example1LP, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact Finset.mem_singleton_self 0
        · exact Finset.mem_singleton_self 0
        · have := hpos (Finset.mem_singleton_self 2); simp at this
        · have := hpos (Finset.mem_singleton_self 1); simp at this

/-! ### Example 2 (`example:pos-neg-cycle`, `main.tex:383–391`, Fig. 2) -/

/-- Example 2, `P₁`: `a ← ~b; b ← ~c; c ← a` over `Fin 3` (`0 = a`, `1 = b`, `2 = c`). -/
def example2P1 : LogicProgram (Fin 3) where
  rules := {⟨0, ∅, {1}⟩, ⟨1, ∅, {2}⟩, ⟨2, {0}, ∅⟩}

theorem example2P1_atoms : example2P1.atoms = Finset.univ := by
  ext a
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp [example2P1, LogicProgram.mem_atoms, Rule.mem_atoms]

private theorem example2P1_depGraph_adj (u v : example2P1.Atom) (s : Sign) :
    example2P1.depGraph.Adj u v s ↔
      (u.1 = 1 ∧ v.1 = 0 ∧ s = .neg) ∨
      (u.1 = 2 ∧ v.1 = 1 ∧ s = .neg) ∨
      (u.1 = 0 ∧ v.1 = 2 ∧ s = .pos) := by
  cases s with
  | pos =>
    simp only [SignedDigraph.adj_pos, depGraph_pos_adj, reduceCtorEq, and_false, false_or, and_true]
    constructor
    · rintro ⟨r, hr, hrhead, hu⟩
      simp only [example2P1, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · simp at hu
      · simp at hu
      · exact ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩
    · rintro ⟨hu, hv⟩
      exact ⟨⟨2, {0}, ∅⟩, by simp [example2P1], hv.symm, by simp [hu]⟩
  | neg =>
    simp only [SignedDigraph.adj_neg, depGraph_neg_adj, reduceCtorEq, and_false, or_false, and_true]
    constructor
    · rintro ⟨r, hr, hrhead, hu⟩
      simp only [example2P1, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inl ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩
      · exact Or.inr ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩
      · simp at hu
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact ⟨⟨0, ∅, {1}⟩, by simp [example2P1], hv.symm, by simp [hu]⟩
      · exact ⟨⟨1, ∅, {2}⟩, by simp [example2P1], hv.symm, by simp [hu]⟩

/-- `example2P1` has a positive 3-cycle dependence graph with two negative arcs and no facts
(joint non-vacuity witness for Proposition `proposition:positive-cycle` negative-arc branch,
Lemma `lemma:distinct-stable-model-positive-cycle`, Proposition `proposition:ubound-pfvs`, and
Theorem `theorem:neg-model-existence`). -/
theorem example2P1_hypotheses :
    example2P1.depGraph.IsPosCycleGraph ∧
    example2P1.depGraph.HasNegArc ∧
    example2P1.NoFacts := by
  have h0 : (0 : Fin 3) ∈ example2P1.atoms := by rw [example2P1_atoms]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ example2P1.atoms := by rw [example2P1_atoms]; exact Finset.mem_univ _
  have h2 : (2 : Fin 3) ∈ example2P1.atoms := by rw [example2P1_atoms]; exact Finset.mem_univ _
  let a0 : example2P1.Atom := ⟨0, h0⟩
  let a1 : example2P1.Atom := ⟨1, h1⟩
  let a2 : example2P1.Atom := ⟨2, h2⟩
  have h02 : example2P1.depGraph.Adj a0 a2 .pos :=
    (example2P1_depGraph_adj a0 a2 .pos).mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have h21 : example2P1.depGraph.Adj a2 a1 .neg :=
    (example2P1_depGraph_adj a2 a1 .neg).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have h10 : example2P1.depGraph.Adj a1 a0 .neg :=
    (example2P1_depGraph_adj a1 a0 .neg).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hsc : example2P1.depGraph.IsStronglyConnected := by
    rw [SignedDigraph.isStronglyConnected_iff]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl
    · exact ⟨.nil⟩
    · exact ⟨.cons h02 (.cons h21 .nil)⟩
    · exact ⟨.cons h02 .nil⟩
    · exact ⟨.cons h10 .nil⟩
    · exact ⟨.nil⟩
    · exact ⟨.cons h10 (.cons h02 .nil)⟩
    · exact ⟨.cons h21 (.cons h10 .nil)⟩
    · exact ⟨.cons h21 .nil⟩
    · exact ⟨.nil⟩
  have hdeg : ∀ v : example2P1.Atom, ∃! p : example2P1.Atom × Sign,
      example2P1.depGraph.Adj p.1 v p.2 := by
    rintro ⟨v, hv⟩
    rcases fin3_cases v with rfl | rfl | rfl
    · refine ⟨(a1, .neg), h10, ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      rcases (example2P1_depGraph_adj ⟨u, hu⟩ ⟨0, hv⟩ s).mp hus with
        ⟨hu1, _, hs⟩ | ⟨_, hv1, _⟩ | ⟨_, hv2, _⟩
      · exact Prod.ext (Subtype.ext hu1) hs
      · cases hv1
      · cases hv2
    · refine ⟨(a2, .neg), h21, ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      rcases (example2P1_depGraph_adj ⟨u, hu⟩ ⟨1, hv⟩ s).mp hus with
        ⟨_, hv0, _⟩ | ⟨hu2, _, hs⟩ | ⟨_, hv2, _⟩
      · cases hv0
      · exact Prod.ext (Subtype.ext hu2) hs
      · cases hv2
    · refine ⟨(a0, .pos), h02, ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      rcases (example2P1_depGraph_adj ⟨u, hu⟩ ⟨2, hv⟩ s).mp hus with
        ⟨_, hv0, _⟩ | ⟨_, hv1, _⟩ | ⟨hu0, _, hs⟩
      · cases hv0
      · cases hv1
      · exact Prod.ext (Subtype.ext hu0) hs
  have hcyc : example2P1.depGraph.IsCycleGraph :=
    SignedDigraph.isCycleGraph_iff.mpr ⟨⟨a0⟩, hsc, hdeg⟩
  have hposCyc : example2P1.depGraph.HasPosCycle := by
    rw [SignedDigraph.hasPosCycle_iff]
    refine ⟨a0, .cons h02 (.cons h21 (.cons h10 .nil)), ?_, rfl⟩
    rw [SignedDigraph.SignedWalk.isSimpleCycle_iff]
    refine ⟨Nat.succ_pos _, ?_⟩
    simp [a0, a1, a2]
  have hnf : example2P1.NoFacts := by
    rw [noFacts_iff]
    intro r hr hfact
    simp only [example2P1, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · have := (Rule.isFact_iff _).mp hfact; simp at this
    · have := (Rule.isFact_iff _).mp hfact; simp at this
    · have := (Rule.isFact_iff _).mp hfact; simp at this
  exact ⟨SignedDigraph.isPosCycleGraph_iff.mpr ⟨hcyc, hposCyc⟩,
    SignedDigraph.hasNegArc_iff.mpr ⟨a1, a0, h10⟩, hnf⟩

/-- In Example 2, `sm(P₁) = {{a, c}, {b}}` (`{{0, 2}, {1}}`), disjoint and covering `{a, b, c}`. -/
theorem example2P1_stableModels :
    example2P1.stableModels = {{(0 : Fin 3), 2}, {(1 : Fin 3)}} ∧
    Disjoint ({(0 : Fin 3), 2} : Finset (Fin 3)) {(1 : Fin 3)} ∧
    ({(0 : Fin 3), 2} : Finset (Fin 3)) ∪ {(1 : Fin 3)} = example2P1.atoms := by
  obtain ⟨hpos, hnegArc, _⟩ := example2P1_hypotheses
  have hnoPos : ¬example2P1.depGraph.PosHasCycle :=
    (SignedDigraph.isPosCycleGraph_iff.mp hpos).1.not_posHasCycle_of_hasNegArc hnegArc
  have h0 : (0 : Fin 3) ∈ example2P1.atoms := by rw [example2P1_atoms]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ example2P1.atoms := by rw [example2P1_atoms]; exact Finset.mem_univ _
  have h2 : (2 : Fin 3) ∈ example2P1.atoms := by rw [example2P1_atoms]; exact Finset.mem_univ _
  refine ⟨?_, by decide, by rw [example2P1_atoms]; decide⟩
  rw [example2P1.theorem_fages hnoPos]
  ext I
  simp only [mem_supportedModels, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [isSupportedModel_iff_isClarkModel, isClarkModel_iff]
  constructor
  · rintro ⟨_, hiff⟩
    have h0_iff : (0 : Fin 3) ∈ I ↔ (1 : Fin 3) ∉ I := by
      rw [hiff 0 h0]
      constructor
      · rintro ⟨r, hr, hrhead, _, hneg⟩
        simp only [example2P1, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact Finset.disjoint_singleton_left.mp hneg
        · cases hrhead
        · cases hrhead
      · intro h1not
        exact ⟨⟨0, ∅, {1}⟩, by simp [example2P1], rfl, by simp,
          Finset.disjoint_singleton_left.mpr h1not⟩
    have h1_iff : (1 : Fin 3) ∈ I ↔ (2 : Fin 3) ∉ I := by
      rw [hiff 1 h1]
      constructor
      · rintro ⟨r, hr, hrhead, _, hneg⟩
        simp only [example2P1, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · cases hrhead
        · exact Finset.disjoint_singleton_left.mp hneg
        · cases hrhead
      · intro h2not
        exact ⟨⟨1, ∅, {2}⟩, by simp [example2P1], rfl, by simp,
          Finset.disjoint_singleton_left.mpr h2not⟩
    have h2_iff : (2 : Fin 3) ∈ I ↔ (0 : Fin 3) ∈ I := by
      rw [hiff 2 h2]
      constructor
      · rintro ⟨r, hr, hrhead, hpos', _⟩
        simp only [example2P1, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · cases hrhead
        · cases hrhead
        · exact hpos' (Finset.mem_singleton_self 0)
      · intro h0in
        exact ⟨⟨2, {0}, ∅⟩, by simp [example2P1], rfl,
          Finset.singleton_subset_iff.mpr h0in, by simp⟩
    by_cases h1in : (1 : Fin 3) ∈ I
    · right
      have h0not : (0 : Fin 3) ∉ I := fun h ↦ h0_iff.mp h h1in
      have h2not : (2 : Fin 3) ∉ I := h1_iff.mp h1in
      ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [h0not, h1in, h2not]
    · left
      have h0in : (0 : Fin 3) ∈ I := h0_iff.mpr h1in
      have h2in : (2 : Fin 3) ∈ I := h2_iff.mpr h0in
      ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [h0in, h1in, h2in]
  · rintro (rfl | rfl)
    · refine ⟨by rw [example2P1_atoms]; exact Finset.subset_univ _, ?_⟩
      intro a _
      rcases fin3_cases a with rfl | rfl | rfl
      · exact iff_of_true (by simp)
          ⟨⟨0, ∅, {1}⟩, by simp [example2P1], rfl, by simp, by decide⟩
      · refine iff_of_false (by decide) ?_
        rintro ⟨r, hr, hrhead, _, hneg⟩
        simp only [example2P1, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · cases hrhead
        · exact Finset.disjoint_left.mp hneg (Finset.mem_singleton_self 2) (by simp)
        · cases hrhead
      · exact iff_of_true (by simp)
          ⟨⟨2, {0}, ∅⟩, by simp [example2P1], rfl, by decide, by simp⟩
    · refine ⟨by rw [example2P1_atoms]; exact Finset.subset_univ _, ?_⟩
      intro a _
      rcases fin3_cases a with rfl | rfl | rfl
      · refine iff_of_false (by decide) ?_
        rintro ⟨r, hr, hrhead, _, hneg⟩
        simp only [example2P1, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hneg (Finset.mem_singleton_self 1) (by simp)
        · cases hrhead
        · cases hrhead
      · exact iff_of_true (by simp)
          ⟨⟨1, ∅, {2}⟩, by simp [example2P1], rfl, by simp, by decide⟩
      · refine iff_of_false (by decide) ?_
        rintro ⟨r, hr, hrhead, hpos', _⟩
        simp only [example2P1, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · cases hrhead
        · cases hrhead
        · have := hpos' (Finset.mem_singleton_self 0); simp at this

/-- Example 2, `P₂`: `a ← b; b ← ~c; c ← a` over `Fin 3` (`0 = a`, `1 = b`, `2 = c`). -/
def example2P2 : LogicProgram (Fin 3) where
  rules := {⟨0, {1}, ∅⟩, ⟨1, ∅, {2}⟩, ⟨2, {0}, ∅⟩}

theorem example2P2_atoms : example2P2.atoms = Finset.univ := by
  ext a
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp [example2P2, LogicProgram.mem_atoms, Rule.mem_atoms]

private theorem example2P2_depGraph_adj (u v : example2P2.Atom) (s : Sign) :
    example2P2.depGraph.Adj u v s ↔
      (u.1 = 1 ∧ v.1 = 0 ∧ s = .pos) ∨
      (u.1 = 2 ∧ v.1 = 1 ∧ s = .neg) ∨
      (u.1 = 0 ∧ v.1 = 2 ∧ s = .pos) := by
  cases s with
  | pos =>
    simp only [SignedDigraph.adj_pos, depGraph_pos_adj, reduceCtorEq, and_false, false_or, and_true]
    constructor
    · rintro ⟨r, hr, hrhead, hu⟩
      simp only [example2P2, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inl ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩
      · simp at hu
      · exact Or.inr ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact ⟨⟨0, {1}, ∅⟩, by simp [example2P2], hv.symm, by simp [hu]⟩
      · exact ⟨⟨2, {0}, ∅⟩, by simp [example2P2], hv.symm, by simp [hu]⟩
  | neg =>
    simp only [SignedDigraph.adj_neg, depGraph_neg_adj, reduceCtorEq, and_false, false_or,
      or_false, and_true]
    constructor
    · rintro ⟨r, hr, hrhead, hu⟩
      simp only [example2P2, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · simp at hu
      · exact ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩
      · simp at hu
    · rintro ⟨hu, hv⟩
      exact ⟨⟨1, ∅, {2}⟩, by simp [example2P2], hv.symm, by simp [hu]⟩

/-- `example2P2` has a negative 3-cycle dependence graph, no facts, every atom in a head, and
nonempty atom set (joint non-vacuity witness for Proposition `proposition:negative-cycle` and
Theorem `theorem:no-positive-cycle` Part 2). -/
theorem example2P2_hypotheses :
    example2P2.depGraph.IsNegCycleGraph ∧
    ¬example2P2.depGraph.HasPosCycle ∧
    example2P2.atoms.Nonempty ∧
    example2P2.NoFacts ∧
    example2P2.EveryAtomInHead := by
  have h0 : (0 : Fin 3) ∈ example2P2.atoms := by rw [example2P2_atoms]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ example2P2.atoms := by rw [example2P2_atoms]; exact Finset.mem_univ _
  have h2 : (2 : Fin 3) ∈ example2P2.atoms := by rw [example2P2_atoms]; exact Finset.mem_univ _
  let a0 : example2P2.Atom := ⟨0, h0⟩
  let a1 : example2P2.Atom := ⟨1, h1⟩
  let a2 : example2P2.Atom := ⟨2, h2⟩
  have h02 : example2P2.depGraph.Adj a0 a2 .pos :=
    (example2P2_depGraph_adj a0 a2 .pos).mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have h21 : example2P2.depGraph.Adj a2 a1 .neg :=
    (example2P2_depGraph_adj a2 a1 .neg).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have h10 : example2P2.depGraph.Adj a1 a0 .pos :=
    (example2P2_depGraph_adj a1 a0 .pos).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hsc : example2P2.depGraph.IsStronglyConnected := by
    rw [SignedDigraph.isStronglyConnected_iff]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl
    · exact ⟨.nil⟩
    · exact ⟨.cons h02 (.cons h21 .nil)⟩
    · exact ⟨.cons h02 .nil⟩
    · exact ⟨.cons h10 .nil⟩
    · exact ⟨.nil⟩
    · exact ⟨.cons h10 (.cons h02 .nil)⟩
    · exact ⟨.cons h21 (.cons h10 .nil)⟩
    · exact ⟨.cons h21 .nil⟩
    · exact ⟨.nil⟩
  have hdeg : ∀ v : example2P2.Atom, ∃! p : example2P2.Atom × Sign,
      example2P2.depGraph.Adj p.1 v p.2 := by
    rintro ⟨v, hv⟩
    rcases fin3_cases v with rfl | rfl | rfl
    · refine ⟨(a1, .pos), h10, ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      rcases (example2P2_depGraph_adj ⟨u, hu⟩ ⟨0, hv⟩ s).mp hus with
        ⟨hu1, _, hs⟩ | ⟨_, hv1, _⟩ | ⟨_, hv2, _⟩
      · exact Prod.ext (Subtype.ext hu1) hs
      · cases hv1
      · cases hv2
    · refine ⟨(a2, .neg), h21, ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      rcases (example2P2_depGraph_adj ⟨u, hu⟩ ⟨1, hv⟩ s).mp hus with
        ⟨_, hv0, _⟩ | ⟨hu2, _, hs⟩ | ⟨_, hv2, _⟩
      · cases hv0
      · exact Prod.ext (Subtype.ext hu2) hs
      · cases hv2
    · refine ⟨(a0, .pos), h02, ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      rcases (example2P2_depGraph_adj ⟨u, hu⟩ ⟨2, hv⟩ s).mp hus with
        ⟨_, hv0, _⟩ | ⟨_, hv1, _⟩ | ⟨hu0, _, hs⟩
      · cases hv0
      · cases hv1
      · exact Prod.ext (Subtype.ext hu0) hs
  have hcyc : example2P2.depGraph.IsCycleGraph :=
    SignedDigraph.isCycleGraph_iff.mpr ⟨⟨a0⟩, hsc, hdeg⟩
  have hnegCyc : example2P2.depGraph.HasNegCycle := by
    rw [SignedDigraph.hasNegCycle_iff]
    refine ⟨a0, .cons h02 (.cons h21 (.cons h10 .nil)), ?_, rfl⟩
    rw [SignedDigraph.SignedWalk.isSimpleCycle_iff]
    refine ⟨Nat.succ_pos _, ?_⟩
    simp [a0, a1, a2]
  have hnegGraph : example2P2.depGraph.IsNegCycleGraph :=
    SignedDigraph.isNegCycleGraph_iff.mpr ⟨hcyc, hnegCyc⟩
  have hnf : example2P2.NoFacts := by
    rw [noFacts_iff]
    intro r hr hfact
    simp only [example2P2, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · have := (Rule.isFact_iff _).mp hfact; simp at this
    · have := (Rule.isFact_iff _).mp hfact; simp at this
    · have := (Rule.isFact_iff _).mp hfact; simp at this
  have hhead : example2P2.EveryAtomInHead := by
    rw [everyAtomInHead_iff]
    intro a _
    rcases fin3_cases a with rfl | rfl | rfl
    · exact ⟨⟨0, {1}, ∅⟩, by simp [example2P2], rfl⟩
    · exact ⟨⟨1, ∅, {2}⟩, by simp [example2P2], rfl⟩
    · exact ⟨⟨2, {0}, ∅⟩, by simp [example2P2], rfl⟩
  exact ⟨hnegGraph, hnegGraph.not_hasPosCycle, ⟨0, h0⟩, hnf, hhead⟩

/-- In Example 2, `P₂` has no stable model (`sm(P₂) = ∅`), directly by
Proposition `proposition:negative-cycle`. -/
theorem example2P2_stableModels : example2P2.stableModels = ∅ :=
  example2P2.proposition_negative_cycle example2P2_hypotheses.1 example2P2_hypotheses.2.2.2.1

/-! ### Example 3 (`example:two-stable-models`, `main.tex:627–634`) -/

/-- Example 3 (`example:two-stable-models`) as a `FlatLP`:
`a ← ~b; b ← ~a; b ← ~c; c ← ~b` over `Fin 3` (`0 = a`, `1 = b`, `2 = c`). -/
def example3FlatLP : FlatLP where
  numAtoms := 3
  rules := [⟨0, [], [1]⟩, ⟨1, [], [0]⟩, ⟨1, [], [2]⟩, ⟨2, [], [1]⟩]

/-- Example 3 (`example:two-stable-models`) as a `LogicProgram (Fin 3)`. -/
def example3LP : LogicProgram (Fin 3) :=
  example3FlatLP.toLogicProgram

private theorem example3LP_rules :
    example3LP.rules =
      {⟨0, ∅, {1}⟩, ⟨1, ∅, {0}⟩, ⟨1, ∅, {2}⟩, ⟨2, ∅, {1}⟩} := by
  ext r
  change r ∈ (([⟨0, [], [1]⟩, ⟨1, [], [0]⟩, ⟨1, [], [2]⟩, ⟨2, [], [1]⟩] :
      List (FlatRule 3)).map FlatRule.toRule).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_map]
  simp only [List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r0, rfl | rfl | rfl | rfl, rfl⟩
    · left; simp [FlatRule.toRule_eq]
    · right; left; simp [FlatRule.toRule_eq]
    · right; right; left; simp [FlatRule.toRule_eq]
    · right; right; right; simp [FlatRule.toRule_eq]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨0, [], [1]⟩, Or.inl rfl, by simp [FlatRule.toRule_eq]⟩
    · exact ⟨⟨1, [], [0]⟩, Or.inr (Or.inl rfl), by simp [FlatRule.toRule_eq]⟩
    · exact ⟨⟨1, [], [2]⟩, Or.inr (Or.inr (Or.inl rfl)), by simp [FlatRule.toRule_eq]⟩
    · exact ⟨⟨2, [], [1]⟩, Or.inr (Or.inr (Or.inr rfl)), by simp [FlatRule.toRule_eq]⟩

theorem example3LP_atoms : example3LP.atoms = Finset.univ := by
  ext a
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp [LogicProgram.mem_atoms, example3LP_rules, Rule.mem_atoms]

private theorem example3LP_depGraph_adj (u v : example3LP.Atom) (s : Sign) :
    example3LP.depGraph.Adj u v s ↔
      s = .neg ∧
        ((u.1 = 1 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 1) ∨
         (u.1 = 2 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 2)) := by
  cases s with
  | pos =>
    simp only [SignedDigraph.adj_pos, depGraph_pos_adj, reduceCtorEq, false_and, iff_false]
    rintro ⟨r, hr, _, hu⟩
    rw [example3LP_rules] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at hu
  | neg =>
    simp only [SignedDigraph.adj_neg, depGraph_neg_adj, true_and]
    constructor
    · rintro ⟨r, hr, hrhead, hu⟩
      rw [example3LP_rules] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩
      · exact Or.inr (Or.inl ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩))
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact ⟨⟨0, ∅, {1}⟩, by simp [example3LP_rules], hv.symm, by simp [hu]⟩
      · exact ⟨⟨1, ∅, {0}⟩, by simp [example3LP_rules], hv.symm, by simp [hu]⟩
      · exact ⟨⟨1, ∅, {2}⟩, by simp [example3LP_rules], hv.symm, by simp [hu]⟩
      · exact ⟨⟨2, ∅, {1}⟩, by simp [example3LP_rules], hv.symm, by simp [hu]⟩

/-- `example3LP` satisfies all hypotheses of Theorem `theorem:one-scc-two-stable-models`
(strongly connected, has an arc, no negative cycle, acyclic `dg⁺`, and no facts) and
Lemma `lemma:sign-definite-graph-scc`. -/
theorem example3_hypotheses :
    example3LP.depGraph.IsStronglyConnected ∧
    example3LP.depGraph.HasArc ∧
    ¬example3LP.depGraph.HasNegCycle ∧
    ¬example3LP.depGraph.PosHasCycle ∧
    example3LP.NoFacts := by
  have h0 : (0 : Fin 3) ∈ example3LP.atoms := by rw [example3LP_atoms]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ example3LP.atoms := by rw [example3LP_atoms]; exact Finset.mem_univ _
  have h2 : (2 : Fin 3) ∈ example3LP.atoms := by rw [example3LP_atoms]; exact Finset.mem_univ _
  let a0 : example3LP.Atom := ⟨0, h0⟩
  let a1 : example3LP.Atom := ⟨1, h1⟩
  let a2 : example3LP.Atom := ⟨2, h2⟩
  have h01 : example3LP.depGraph.Adj a0 a1 .neg :=
    (example3LP_depGraph_adj a0 a1 .neg).mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have h10 : example3LP.depGraph.Adj a1 a0 .neg :=
    (example3LP_depGraph_adj a1 a0 .neg).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h12 : example3LP.depGraph.Adj a1 a2 .neg :=
    (example3LP_depGraph_adj a1 a2 .neg).mpr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have h21 : example3LP.depGraph.Adj a2 a1 .neg :=
    (example3LP_depGraph_adj a2 a1 .neg).mpr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hsc : example3LP.depGraph.IsStronglyConnected := by
    rw [SignedDigraph.isStronglyConnected_iff]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl
    · exact ⟨.nil⟩
    · exact ⟨.cons h01 .nil⟩
    · exact ⟨.cons h01 (.cons h12 .nil)⟩
    · exact ⟨.cons h10 .nil⟩
    · exact ⟨.nil⟩
    · exact ⟨.cons h12 .nil⟩
    · exact ⟨.cons h21 (.cons h10 .nil)⟩
    · exact ⟨.cons h21 .nil⟩
    · exact ⟨.nil⟩
  have hnoNeg : ¬example3LP.depGraph.HasNegCycle := by
    -- Bipartite coloring `c(0) = c(2) = true, c(1) = false`: every arc is negative and flips `c`.
    let col : example3LP.Atom → Bool := fun v ↦ decide (v.1 ≠ 1)
    have hwalk_col : ∀ {u v : example3LP.Atom} (w : example3LP.depGraph.SignedWalk u v),
        col v = match w.sign with | .pos => col u | .neg => !col u := by
      intro u v w
      induction w with
      | nil => rfl
      | @cons a b d s hab rest ih =>
        obtain ⟨rfl, hcases⟩ := (example3LP_depGraph_adj a b s).mp hab
        have hflip : col b = !col a := by
          rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [col, ha, hb]
        rw [ih, hflip]
        cases hr : rest.sign <;> simp [hr]
    rw [SignedDigraph.hasNegCycle_iff]
    rintro ⟨u, w, _, hneg⟩
    have := hwalk_col w
    rw [hneg] at this
    cases hcu : col u <;> simp [hcu] at this
  have hnoPos : ¬example3LP.depGraph.PosHasCycle := by
    rw [SignedDigraph.posHasCycle_iff, SignedDigraph.hasCycle_iff]
    rintro ⟨u, w, hw⟩
    cases w with
    | nil => exact Nat.lt_irrefl 0 (SignedDigraph.SignedWalk.isSimpleCycle_iff.mp hw).1
    | @cons _ v _ s h _ =>
      cases s with
      | pos =>
        have hadj : example3LP.depGraph.Adj u v .pos := h
        have := ((example3LP_depGraph_adj u v .pos).mp hadj).1
        cases this
      | neg => exact h
  have hnf : example3LP.NoFacts := by
    rw [noFacts_iff]
    intro r hr hfact
    rw [example3LP_rules] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      · have := (Rule.isFact_iff _).mp hfact; simp at this
  exact ⟨hsc, SignedDigraph.hasArc_iff.mpr ⟨a0, a1, .neg, h01⟩, hnoNeg, hnoPos, hnf⟩

/-- In Example 3, `sm(P) = {{b}, {a, c}}` (`{{1}, {0, 2}}`), complementary and covering
`{a, b, c}`. -/
theorem example3_stableModels :
    example3LP.stableModels = {{(1 : Fin 3)}, {(0 : Fin 3), 2}} ∧
    Disjoint ({(1 : Fin 3)} : Finset (Fin 3)) {(0 : Fin 3), 2} ∧
    ({(1 : Fin 3)} : Finset (Fin 3)) ∪ {(0 : Fin 3), 2} = example3LP.atoms := by
  have hnoPos := example3_hypotheses.2.2.2.1
  have h0 : (0 : Fin 3) ∈ example3LP.atoms := by rw [example3LP_atoms]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ example3LP.atoms := by rw [example3LP_atoms]; exact Finset.mem_univ _
  have h2 : (2 : Fin 3) ∈ example3LP.atoms := by rw [example3LP_atoms]; exact Finset.mem_univ _
  refine ⟨?_, by decide, by rw [example3LP_atoms]; decide⟩
  rw [example3LP.theorem_fages hnoPos]
  ext I
  simp only [mem_supportedModels, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [isSupportedModel_iff_isClarkModel, isClarkModel_iff]
  constructor
  · rintro ⟨_, hiff⟩
    have h0_iff : (0 : Fin 3) ∈ I ↔ (1 : Fin 3) ∉ I := by
      rw [hiff 0 h0]
      constructor
      · rintro ⟨r, hr, hrhead, _, hneg⟩
        rw [example3LP_rules] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact Finset.disjoint_singleton_left.mp hneg
        · cases hrhead
        · cases hrhead
        · cases hrhead
      · intro h1not
        exact ⟨⟨0, ∅, {1}⟩, by simp [example3LP_rules],
          rfl, by simp, Finset.disjoint_singleton_left.mpr h1not⟩
    have h2_iff : (2 : Fin 3) ∈ I ↔ (1 : Fin 3) ∉ I := by
      rw [hiff 2 h2]
      constructor
      · rintro ⟨r, hr, hrhead, _, hneg⟩
        rw [example3LP_rules] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · cases hrhead
        · cases hrhead
        · cases hrhead
        · exact Finset.disjoint_singleton_left.mp hneg
      · intro h1not
        exact ⟨⟨2, ∅, {1}⟩, by simp [example3LP_rules],
          rfl, by simp, Finset.disjoint_singleton_left.mpr h1not⟩
    by_cases h1in : (1 : Fin 3) ∈ I
    · left
      have h0not : (0 : Fin 3) ∉ I := fun h ↦ h0_iff.mp h h1in
      have h2not : (2 : Fin 3) ∉ I := fun h ↦ h2_iff.mp h h1in
      ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [h0not, h1in, h2not]
    · right
      have h0in : (0 : Fin 3) ∈ I := h0_iff.mpr h1in
      have h2in : (2 : Fin 3) ∈ I := h2_iff.mpr h1in
      ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [h0in, h1in, h2in]
  · rintro (rfl | rfl)
    · refine ⟨by rw [example3LP_atoms]; exact Finset.subset_univ _, ?_⟩
      intro a _
      rcases fin3_cases a with rfl | rfl | rfl
      · refine iff_of_false (by decide) ?_
        rintro ⟨r, hr, hrhead, _, hneg⟩
        rw [example3LP_rules] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hneg (Finset.mem_singleton_self 1) (by simp)
        · cases hrhead
        · cases hrhead
        · cases hrhead
      · exact iff_of_true (by simp)
          ⟨⟨1, ∅, {0}⟩, by simp [example3LP_rules], rfl, by simp, by decide⟩
      · refine iff_of_false (by decide) ?_
        rintro ⟨r, hr, hrhead, _, hneg⟩
        rw [example3LP_rules] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · cases hrhead
        · cases hrhead
        · cases hrhead
        · exact Finset.disjoint_left.mp hneg (Finset.mem_singleton_self 1) (by simp)
    · refine ⟨by rw [example3LP_atoms]; exact Finset.subset_univ _, ?_⟩
      intro a _
      rcases fin3_cases a with rfl | rfl | rfl
      · exact iff_of_true (by simp)
          ⟨⟨0, ∅, {1}⟩, by simp [example3LP_rules], rfl, by simp, by decide⟩
      · refine iff_of_false (by decide) ?_
        rintro ⟨r, hr, hrhead, _, hneg⟩
        rw [example3LP_rules] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · cases hrhead
        · exact Finset.disjoint_left.mp hneg (Finset.mem_singleton_self 0) (by simp)
        · exact Finset.disjoint_left.mp hneg (Finset.mem_singleton_self 2) (by simp)
        · cases hrhead
      · exact iff_of_true (by simp)
          ⟨⟨2, ∅, {1}⟩, by simp [example3LP_rules], rfl, by simp, by decide⟩

/-- Concrete evaluation of the polynomial-time Word-RAM algorithm `parityColorList` on Example 3
returns `[1, 2, 1]`, yielding `{a, c}` and `{b}`. -/
theorem example3_polytime_output :
    parityColorList example3FlatLP = [1, 2, 1] ∧
    evenModelOfList 3 (parityColorList example3FlatLP) = {(0 : Fin 3), 2} ∧
    oddModelOfList 3 (parityColorList example3FlatLP) = {(1 : Fin 3)} := by
  have hlist : parityColorList example3FlatLP = [1, 2, 1] := by decide
  refine ⟨hlist, ?_, ?_⟩
  · rw [hlist]; ext v; rcases fin3_cases v with rfl | rfl | rfl <;> simp [mem_evenModelOfList]
  · rw [hlist]; ext v; rcases fin3_cases v with rfl | rfl | rfl <;> simp [mem_oddModelOfList]

/-! ### Additional non-degenerate witnesses for remaining headline theorems -/

/-- Non-degenerate acyclic logic program `{0 ←, 1 ← 0, 2 ← ~1}` over `Fin 3`, witnessing
Proposition `proposition:acyclic-program` and Theorem `theorem:no-positive-cycle` Part 1. -/
def acyclicWitnessLP : LogicProgram (Fin 3) where
  rules := {⟨0, ∅, ∅⟩, ⟨1, {0}, ∅⟩, ⟨2, ∅, {1}⟩}

theorem acyclicWitnessLP_not_hasCycle : ¬acyclicWitnessLP.depGraph.HasCycle := by
  -- Every arc strictly increases `v.1.val`.
  have hinc : ∀ u v : acyclicWitnessLP.Atom, ∀ s : Sign,
      acyclicWitnessLP.depGraph.Adj u v s → u.1.val < v.1.val := by
    intro u v s hadj
    cases s with
    | pos =>
      obtain ⟨r, hr, hrhead, hu⟩ := (acyclicWitnessLP.depGraph_pos_adj u v).mp hadj
      simp only [acyclicWitnessLP, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · simp at hu
      · have hu0 := Finset.mem_singleton.mp hu; rw [hu0, ← hrhead]; decide
      · simp at hu
    | neg =>
      obtain ⟨r, hr, hrhead, hu⟩ := (acyclicWitnessLP.depGraph_neg_adj u v).mp hadj
      simp only [acyclicWitnessLP, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · simp at hu
      · simp at hu
      · have hu1 := Finset.mem_singleton.mp hu; rw [hu1, ← hrhead]; decide
  have hwalk_lt : ∀ {u v : acyclicWitnessLP.Atom} (w : acyclicWitnessLP.depGraph.SignedWalk u v),
      0 < w.length → u.1.val < v.1.val := by
    intro u v w hpos
    induction w with
    | nil => simp at hpos
    | @cons a b d s hab rest ih =>
      have h1 : a.1.val < b.1.val := hinc a b s hab
      cases rest with
      | nil => exact h1
      | cons h2 r2 => exact lt_trans h1 (ih (Nat.succ_pos _))
  rw [SignedDigraph.hasCycle_iff]
  rintro ⟨u, w, hw⟩
  exact Nat.lt_irrefl _ (hwalk_lt w (SignedDigraph.SignedWalk.isSimpleCycle_iff.mp hw).1)

/-- Non-degenerate positive 2-cycle with no negative arcs `{0 ← 1, 1 ← 0}` over `Fin 2`,
witnessing Proposition `proposition:positive-cycle` (no-negative-arc branch). -/
def posCycleNoNegWitnessLP : LogicProgram (Fin 2) where
  rules := {⟨0, {1}, ∅⟩, ⟨1, {0}, ∅⟩}

theorem posCycleNoNegWitnessLP_atoms : posCycleNoNegWitnessLP.atoms = Finset.univ := by
  ext a
  rcases fin2_cases a with rfl | rfl <;>
    simp [posCycleNoNegWitnessLP, LogicProgram.mem_atoms, Rule.mem_atoms]

theorem posCycleNoNegWitnessLP_hypotheses :
    posCycleNoNegWitnessLP.depGraph.IsPosCycleGraph ∧
    ¬posCycleNoNegWitnessLP.depGraph.HasNegArc ∧
    posCycleNoNegWitnessLP.NoFacts ∧
    posCycleNoNegWitnessLP.stableModels = {∅} := by
  have h0 : (0 : Fin 2) ∈ posCycleNoNegWitnessLP.atoms := by
    rw [posCycleNoNegWitnessLP_atoms]; exact Finset.mem_univ _
  have h1 : (1 : Fin 2) ∈ posCycleNoNegWitnessLP.atoms := by
    rw [posCycleNoNegWitnessLP_atoms]; exact Finset.mem_univ _
  let a0 : posCycleNoNegWitnessLP.Atom := ⟨0, h0⟩
  let a1 : posCycleNoNegWitnessLP.Atom := ⟨1, h1⟩
  have hadj : ∀ (u v : posCycleNoNegWitnessLP.Atom) (s : Sign),
      posCycleNoNegWitnessLP.depGraph.Adj u v s ↔ s = .pos ∧ u.1 ≠ v.1 := by
    intro u v s
    cases s with
    | neg =>
      simp only [SignedDigraph.adj_neg, depGraph_neg_adj, reduceCtorEq, false_and, iff_false]
      rintro ⟨r, hr, _, hu⟩
      simp only [posCycleNoNegWitnessLP, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp at hu
    | pos =>
      simp only [SignedDigraph.adj_pos, depGraph_pos_adj, true_and]
      constructor
      · rintro ⟨r, hr, hrhead, hu⟩
        simp only [posCycleNoNegWitnessLP, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · have hu1 := Finset.mem_singleton.mp hu; intro h; rw [← hrhead, hu1] at h; cases h
        · have hu0 := Finset.mem_singleton.mp hu; intro h; rw [← hrhead, hu0] at h; cases h
      · intro hne
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
        · exact (hne rfl).elim
        · exact ⟨⟨1, {0}, ∅⟩, by simp [posCycleNoNegWitnessLP], rfl, by simp⟩
        · exact ⟨⟨0, {1}, ∅⟩, by simp [posCycleNoNegWitnessLP], rfl, by simp⟩
        · exact (hne rfl).elim
  have h01 : posCycleNoNegWitnessLP.depGraph.Adj a0 a1 .pos :=
    (hadj a0 a1 .pos).mpr ⟨rfl, by simp [a0, a1]⟩
  have h10 : posCycleNoNegWitnessLP.depGraph.Adj a1 a0 .pos :=
    (hadj a1 a0 .pos).mpr ⟨rfl, by simp [a0, a1]⟩
  have hsc : posCycleNoNegWitnessLP.depGraph.IsStronglyConnected := by
    rw [SignedDigraph.isStronglyConnected_iff]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
    · exact ⟨.nil⟩
    · exact ⟨.cons h01 .nil⟩
    · exact ⟨.cons h10 .nil⟩
    · exact ⟨.nil⟩
  have hdeg : ∀ v : posCycleNoNegWitnessLP.Atom, ∃! p : posCycleNoNegWitnessLP.Atom × Sign,
      posCycleNoNegWitnessLP.depGraph.Adj p.1 v p.2 := by
    rintro ⟨v, hv⟩
    rcases fin2_cases v with rfl | rfl
    · refine ⟨(a1, .pos), h10, ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      obtain ⟨rfl, hne⟩ := (hadj ⟨u, hu⟩ ⟨0, hv⟩ s).mp hus
      rcases fin2_cases u with rfl | rfl
      · exact (hne rfl).elim
      · exact Prod.ext (Subtype.ext rfl) rfl
    · refine ⟨(a0, .pos), h01, ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      obtain ⟨rfl, hne⟩ := (hadj ⟨u, hu⟩ ⟨1, hv⟩ s).mp hus
      rcases fin2_cases u with rfl | rfl
      · exact Prod.ext (Subtype.ext rfl) rfl
      · exact (hne rfl).elim
  have hcyc : posCycleNoNegWitnessLP.depGraph.IsCycleGraph :=
    SignedDigraph.isCycleGraph_iff.mpr ⟨⟨a0⟩, hsc, hdeg⟩
  have hposCyc : posCycleNoNegWitnessLP.depGraph.HasPosCycle := by
    rw [SignedDigraph.hasPosCycle_iff]
    refine ⟨a0, .cons h01 (.cons h10 .nil), ?_, rfl⟩
    rw [SignedDigraph.SignedWalk.isSimpleCycle_iff]
    exact ⟨Nat.succ_pos _, by simp [a0, a1]⟩
  have hposGraph : posCycleNoNegWitnessLP.depGraph.IsPosCycleGraph :=
    SignedDigraph.isPosCycleGraph_iff.mpr ⟨hcyc, hposCyc⟩
  have hnoNeg : ¬posCycleNoNegWitnessLP.depGraph.HasNegArc := by
    rw [SignedDigraph.hasNegArc_iff]
    rintro ⟨u, v, huv⟩
    have := ((hadj u v .neg).mp huv).1
    cases this
  have hnf : posCycleNoNegWitnessLP.NoFacts := by
    rw [noFacts_iff]
    intro r hr hfact
    simp only [posCycleNoNegWitnessLP, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;>
      · have := (Rule.isFact_iff _).mp hfact; simp at this
  exact ⟨hposGraph, hnoNeg, hnf,
    posCycleNoNegWitnessLP.proposition_positive_cycle_unique_empty_of_noFacts hnf hnoNeg⟩

/-- Non-degenerate non-acyclic locally stratified logic program `{0 ← 1, 1 ← 0, 2 ← ~0}` over
`Fin 3`: `dg(P)` contains a positive 2-cycle `0 ↔ 1` and a negative arc `0 →⁻ 2` not on any
cycle, witnessing Theorem `theorem:locally-stratified-lp` with unique stable model `{2}`. -/
def locallyStratifiedWitnessLP : LogicProgram (Fin 3) where
  rules := {⟨0, {1}, ∅⟩, ⟨1, {0}, ∅⟩, ⟨2, ∅, {0}⟩}

theorem locallyStratifiedWitnessLP_atoms : locallyStratifiedWitnessLP.atoms = Finset.univ := by
  ext a
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp [locallyStratifiedWitnessLP, LogicProgram.mem_atoms, Rule.mem_atoms]

theorem locallyStratifiedWitnessLP_hypotheses :
    locallyStratifiedWitnessLP.IsLocallyStratified ∧
    locallyStratifiedWitnessLP.depGraph.HasPosCycle ∧
    locallyStratifiedWitnessLP.depGraph.HasNegArc := by
  have h0 : (0 : Fin 3) ∈ locallyStratifiedWitnessLP.atoms := by
    rw [locallyStratifiedWitnessLP_atoms]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ locallyStratifiedWitnessLP.atoms := by
    rw [locallyStratifiedWitnessLP_atoms]; exact Finset.mem_univ _
  have h2 : (2 : Fin 3) ∈ locallyStratifiedWitnessLP.atoms := by
    rw [locallyStratifiedWitnessLP_atoms]; exact Finset.mem_univ _
  let a0 : locallyStratifiedWitnessLP.Atom := ⟨0, h0⟩
  let a1 : locallyStratifiedWitnessLP.Atom := ⟨1, h1⟩
  let a2 : locallyStratifiedWitnessLP.Atom := ⟨2, h2⟩
  have h01 : locallyStratifiedWitnessLP.depGraph.Adj a0 a1 .pos := by
    rw [SignedDigraph.adj_pos, depGraph_pos_adj]
    exact ⟨⟨1, {0}, ∅⟩, by simp [locallyStratifiedWitnessLP], rfl, by simp [a0]⟩
  have h10 : locallyStratifiedWitnessLP.depGraph.Adj a1 a0 .pos := by
    rw [SignedDigraph.adj_pos, depGraph_pos_adj]
    exact ⟨⟨0, {1}, ∅⟩, by simp [locallyStratifiedWitnessLP], rfl, by simp [a1]⟩
  have h02 : locallyStratifiedWitnessLP.depGraph.Adj a0 a2 .neg := by
    rw [SignedDigraph.adj_neg, depGraph_neg_adj]
    exact ⟨⟨2, ∅, {0}⟩, by simp [locallyStratifiedWitnessLP], rfl, by simp [a0]⟩
  -- Vertex `2` has out-degree 0, and every negative arc ends at `2`, so no cycle has a neg arc.
  have h2_no_out : ∀ v s, ¬locallyStratifiedWitnessLP.depGraph.Adj a2 v s := by
    intro v s hadj
    cases s with
    | pos =>
      obtain ⟨r, hr, _, hu⟩ := (locallyStratifiedWitnessLP.depGraph_pos_adj a2 v).mp hadj
      simp only [locallyStratifiedWitnessLP, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> simp [a2] at hu
    | neg =>
      obtain ⟨r, hr, _, hu⟩ := (locallyStratifiedWitnessLP.depGraph_neg_adj a2 v).mp hadj
      simp only [locallyStratifiedWitnessLP, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> simp [a2] at hu
  have hneg_to2 : ∀ u v, locallyStratifiedWitnessLP.depGraph.Adj u v .neg → v = a2 := by
    intro u v hadj
    obtain ⟨r, hr, hrhead, hu⟩ := (locallyStratifiedWitnessLP.depGraph_neg_adj u v).mp hadj
    simp only [locallyStratifiedWitnessLP, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · simp at hu
    · simp at hu
    · exact Subtype.ext hrhead.symm
  have hwalk_no_neg_closed : ∀ {u v : locallyStratifiedWitnessLP.Atom}
      (w : locallyStratifiedWitnessLP.depGraph.SignedWalk u v),
      0 < w.negCount → v = a2 := by
    intro u v w hpos
    induction w with
    | nil => simp at hpos
    | @cons a b d s hab rest ih =>
      cases s with
      | pos => exact ih hpos
      | neg =>
        have hb : b = a2 := hneg_to2 a b hab
        cases rest with
        | nil => exact hb
        | cons h2 _ => exact (h2_no_out _ _ (hb ▸ h2)).elim
  have hloc : locallyStratifiedWitnessLP.IsLocallyStratified := by
    rw [isLocallyStratified_iff, SignedDigraph.hasNegArcCycle_iff]
    rintro ⟨u, w, hw, hneg⟩
    have hu2 : u = a2 := hwalk_no_neg_closed w hneg
    cases w with
    | nil => exact Nat.lt_irrefl 0 (SignedDigraph.SignedWalk.isSimpleCycle_iff.mp hw).1
    | cons h1 _ => exact h2_no_out _ _ (hu2 ▸ h1)
  have hposCyc : locallyStratifiedWitnessLP.depGraph.HasPosCycle := by
    rw [SignedDigraph.hasPosCycle_iff]
    refine ⟨a0, .cons h01 (.cons h10 .nil), ?_, rfl⟩
    rw [SignedDigraph.SignedWalk.isSimpleCycle_iff]
    exact ⟨Nat.succ_pos _, by simp [a0, a1]⟩
  exact ⟨hloc, hposCyc, SignedDigraph.hasNegArc_iff.mpr ⟨a0, a2, h02⟩⟩

end Papers.arxiv_2407_09015
