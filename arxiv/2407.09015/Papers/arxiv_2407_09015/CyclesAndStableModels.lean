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

public import Papers.arxiv_2407_09015.LogicProgram
import Mathlib.Tactic.FinCases
import Papers.arxiv_2407_09015.SignedCycleGraph

/-!
# Cycles and Stable Models

This module formalizes the cycle-based results of Section 3.2 of `arXiv:2407.09015`
("Static Analysis of Logic Programs via Boolean Networks" by Van-Giang Trinh and Belaid Benhamou):

* **Proposition `proposition:acyclic-program`** (`proposition_acyclic_program`):
  if `dg(P)` has no cycle, then `P` has a unique stable model.
* **Proposition `proposition:positive-cycle`** (`proposition_positive_cycle_of_hasNegArc`,
  `proposition_positive_cycle_of_noNegArc`, `proposition_positive_cycle_counterexample_with_fact`):
  exact stable-model count when `dg(P)` is a positive cycle (with sharp `NoFacts` repair and
  compiling counterexample when facts are allowed).
* **Proposition `proposition:negative-cycle`** (`proposition_negative_cycle`,
  `proposition_negative_cycle_counterexample_with_fact`):
  absence of stable models when `dg(P)` is a negative cycle and `P` has no facts (with compiling
  counterexample when facts are allowed).
* **Lemma `lemma:distinct-stable-model-positive-cycle`**
  (`lemma_distinct_stable_model_positive_cycle`):
  two distinct stable models `A₁ ≠ A₂` yield a positive cycle in `dg(P)` where `A₁` and `A₂`
  disagree on every vertex.
* **Theorem `theorem:no-positive-cycle`** (`theorem_no_positive_cycle_at_most_one`,
  `theorem_no_positive_cycle_no_stable_model`):
  no positive cycle implies at most one stable model, and no stable model if `P` is nonempty,
  has no facts, and every atom appears in some head.
* **Proposition `proposition:ubound-pfvs`** (`proposition_ubound_pfvs`):
  `|sm(P)| ≤ 2 ^ |U⁺|` for any Positive Feedback Vertex Set `U⁺` of `dg(P)`.
* **Theorem `theorem:one-scc-two-stable-models`** (`theorem_one_scc_two_stable_models`,
  `theorem_one_scc_two_stable_models_counterexample_with_fact`):
  strongly connected `dg(P)` with at least one arc, no negative cycle, acyclic `dg⁺(P)`, and
  no facts yields two complementary stable models (with compiling counterexample when facts are
  allowed).
-/

public section

namespace Papers.arxiv_2407_09015

namespace LogicProgram

variable {α : Type*}

/-! ### Proposition `proposition:acyclic-program` -/

/-- **Proposition `proposition:acyclic-program`** (`arXiv:2407.09015`, Section 3.2):
If the dependence graph `dg(P)` has no cycle, then `P` has exactly one stable model. -/
theorem proposition_acyclic_program [DecidableEq α] {P : LogicProgram α}
    (hacyc : ¬P.depGraph.HasCycle) : ∃! I : Finset α, P.IsStableModel I := by
  have hnoPos : ¬P.depGraph.PosHasCycle := fun h ↦ hacyc h.toHasCycle
  have hsm_eq : P.stableModels = P.supportedModels := P.theorem_fages hnoPos
  have hig_acyc : ¬P.bnEncoding.influenceGraph.HasCycle :=
    fun h ↦ hacyc (h.mono P.theorem_ig_dg)
  obtain ⟨x, hx, huniq⟩ := BooleanNetwork.existsUnique_fixedPoint_of_not_hasCycle hig_acyc
  refine ⟨P.stateToInterp x, ?_, ?_⟩
  · dsimp only
    rw [← mem_stableModels, hsm_eq, mem_supportedModels, P.isSupportedModel_stateToInterp_iff]
    exact hx
  · intro I hI
    have hIsupp : P.IsSupportedModel I := by
      rw [← mem_supportedModels, ← hsm_eq, mem_stableModels]
      exact hI
    have hfix : P.bnEncoding.IsFixedPoint (P.interpToState I) := by
      rw [← P.isSupportedModel_stateToInterp_iff, P.stateToInterp_interpToState hIsupp.subset_atoms]
      exact hIsupp
    have heq : P.interpToState I = x := huniq _ hfix
    rw [← P.stateToInterp_interpToState hIsupp.subset_atoms, heq]

/-! ### Propositions `proposition:positive-cycle` and `proposition:negative-cycle` -/

/-- When `dg(P)` is a cycle graph and `P` has no facts, the Boolean network encoding `P.bnEncoding`
evaluates each variable `v` to its unique predecessor literal (`x u` for a positive arc, `!x u`
for a negative arc). -/
private theorem bnEncoding_eval_of_isCycleGraph_noFacts [DecidableEq α] {P : LogicProgram α}
    (hcyc : P.depGraph.IsCycleGraph) (hnf : P.NoFacts)
    (u v : P.Atom) (s : Sign) (x : P.Atom → Bool) :
    P.depGraph.Adj u v s →
      P.bnEncoding.eval v x = match s with | .pos => x u | .neg => !x u := by
  intro huv
  obtain ⟨_, _, hdeg⟩ := SignedDigraph.isCycleGraph_iff.mp hcyc
  have huniq : ∀ {a : P.Atom} {s' : Sign}, P.depGraph.Adj a v s' → a = u ∧ s' = s := by
    intro a s' has'
    obtain ⟨p, _, hp⟩ := hdeg v
    have hEq := (hp (a, s') has').trans (hp (u, s) huv).symm
    exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  -- Every rule `r ∈ P` with head `v.1` must have body exactly `{u.1}` with sign `s`.
  have hrule_shape : ∀ r ∈ P.rules, r.head = v.1 →
      (s = .pos ∧ r.posBody = {u.1} ∧ r.negBody = ∅) ∨
      (s = .neg ∧ r.posBody = ∅ ∧ r.negBody = {u.1}) := by
    intro r hr hrhead
    have hpb_sub : ∀ a ∈ r.posBody, a = u.1 ∧ Sign.pos = s := by
      intro a ha
      have ha_atom : a ∈ P.atoms := P.posBody_subset_atoms hr ha
      have hadj : P.depGraph.Adj ⟨a, ha_atom⟩ v .pos :=
        (P.depGraph_pos_adj ⟨a, ha_atom⟩ v).mpr ⟨r, hr, hrhead, ha⟩
      obtain ⟨h1, h2⟩ := huniq hadj
      exact ⟨congrArg Subtype.val h1, h2⟩
    have hnb_sub : ∀ b ∈ r.negBody, b = u.1 ∧ Sign.neg = s := by
      intro b hb
      have hb_atom : b ∈ P.atoms := P.negBody_subset_atoms hr hb
      have hadj : P.depGraph.Adj ⟨b, hb_atom⟩ v .neg :=
        (P.depGraph_neg_adj ⟨b, hb_atom⟩ v).mpr ⟨r, hr, hrhead, hb⟩
      obtain ⟨h1, h2⟩ := huniq hadj
      exact ⟨congrArg Subtype.val h1, h2⟩
    have hne : r.posBody.Nonempty ∨ r.negBody.Nonempty := by
      by_contra hboth
      push Not at hboth
      exact (noFacts_iff.mp hnf) r hr ((Rule.isFact_iff r).mpr ⟨hboth.1, hboth.2⟩)
    cases s with
    | pos =>
      refine Or.inl ⟨rfl, ?_, ?_⟩
      · have hnb0 : r.negBody = ∅ := by
          ext b; simp only [Finset.notMem_empty, iff_false]
          intro hb; cases (hnb_sub b hb).2
        have hpb_ne : r.posBody.Nonempty := hne.resolve_right (by simp [hnb0])
        ext a
        simp only [Finset.mem_singleton]
        constructor
        · intro ha; exact (hpb_sub a ha).1
        · rintro rfl
          obtain ⟨a0, ha0⟩ := hpb_ne
          rwa [← (hpb_sub a0 ha0).1]
      · ext b; simp only [Finset.notMem_empty, iff_false]
        intro hb; cases (hnb_sub b hb).2
    | neg =>
      refine Or.inr ⟨rfl, ?_, ?_⟩
      · ext a; simp only [Finset.notMem_empty, iff_false]
        intro ha; cases (hpb_sub a ha).2
      · have hpb0 : r.posBody = ∅ := by
          ext a; simp only [Finset.notMem_empty, iff_false]
          intro ha; cases (hpb_sub a ha).2
        have hnb_ne : r.negBody.Nonempty := hne.resolve_left (by simp [hpb0])
        ext b
        simp only [Finset.mem_singleton]
        constructor
        · intro hb; exact (hnb_sub b hb).1
        · rintro rfl
          obtain ⟨b0, hb0⟩ := hnb_ne
          rwa [← (hnb_sub b0 hb0).1]
  -- There exists at least one rule with head `v.1`.
  have hex_rule : ∃ r ∈ P.rules, r.head = v.1 := by
    cases s with
    | pos =>
      obtain ⟨r, hr, hrhead, _⟩ := (P.depGraph_pos_adj u v).mp huv
      exact ⟨r, hr, hrhead⟩
    | neg =>
      obtain ⟨r, hr, hrhead, _⟩ := (P.depGraph_neg_adj u v).mp huv
      exact ⟨r, hr, hrhead⟩
  cases s with
  | pos =>
    cases hxu : x u with
    | true =>
      rw [P.bnEncoding_eval_eq_true_iff]
      obtain ⟨r, hr, hrhead⟩ := hex_rule
      rcases hrule_shape r hr hrhead with ⟨_, hpb, hnb⟩ | ⟨hcontra, _, _⟩
      · refine ⟨r, hr, hrhead, ?_, by simp [hnb]⟩
        rw [hpb, Finset.singleton_subset_iff]
        exact (P.mem_stateToInterp_iff x u).mpr hxu
      · cases hcontra
    | false =>
      cases hfv : P.bnEncoding.eval v x with
      | false => rfl
      | true =>
        obtain ⟨r, hr, hrhead, hpos, _⟩ := (P.bnEncoding_eval_eq_true_iff v x).mp hfv
        rcases hrule_shape r hr hrhead with ⟨_, hpb, _⟩ | ⟨hcontra, _, _⟩
        · have hu_mem : u.1 ∈ P.stateToInterp x :=
            hpos (by rw [hpb]; exact Finset.mem_singleton_self _)
          have := (P.mem_stateToInterp_iff x u).mp hu_mem
          rw [hxu] at this; cases this
        · cases hcontra
  | neg =>
    cases hxu : x u with
    | false =>
      change P.bnEncoding.eval v x = true
      rw [P.bnEncoding_eval_eq_true_iff]
      obtain ⟨r, hr, hrhead⟩ := hex_rule
      rcases hrule_shape r hr hrhead with ⟨hcontra, _, _⟩ | ⟨_, hpb, hnb⟩
      · cases hcontra
      · refine ⟨r, hr, hrhead, by simp [hpb], ?_⟩
        rw [hnb, Finset.disjoint_singleton_left]
        intro hmem
        have := (P.mem_stateToInterp_iff x u).mp hmem
        rw [hxu] at this; cases this
    | true =>
      change P.bnEncoding.eval v x = false
      cases hfv : P.bnEncoding.eval v x with
      | false => rfl
      | true =>
        obtain ⟨r, hr, hrhead, _, hneg⟩ := (P.bnEncoding_eval_eq_true_iff v x).mp hfv
        rcases hrule_shape r hr hrhead with ⟨hcontra, _, _⟩ | ⟨_, _, hnb⟩
        · cases hcontra
        · have hu_mem : u.1 ∈ P.stateToInterp x := (P.mem_stateToInterp_iff x u).mpr hxu
          have := Finset.disjoint_singleton_left.mp (hnb ▸ hneg)
          exact (this hu_mem).elim

/-- **Proposition `proposition:positive-cycle` (negative-arc case, with sharp `NoFacts` repair)**
(`arXiv:2407.09015`, Section 3.2):
If `dg(P)` is a positive cycle with at least one negative arc and `P` has no facts, then `P` has
exactly two stable models `A` and `B`, which moreover partition `atom(P)` (`Disjoint A B` and
`A ∪ B = P.atoms`). -/
theorem proposition_positive_cycle_of_hasNegArc [DecidableEq α] {P : LogicProgram α}
    (hpos : P.depGraph.IsPosCycleGraph) (hnf : P.NoFacts) (hnegArc : P.depGraph.HasNegArc) :
    ∃ A B : Finset α, A ≠ B ∧ Disjoint A B ∧ A ∪ B = P.atoms ∧ P.stableModels = {A, B} := by
  obtain ⟨hcyc, _⟩ := SignedDigraph.isPosCycleGraph_iff.mp hpos
  have hnoPosCyc : ¬P.depGraph.PosHasCycle := hcyc.not_posHasCycle_of_hasNegArc hnegArc
  have hsm_eq : P.stableModels = P.supportedModels := P.theorem_fages hnoPosCyc
  obtain ⟨x, y, hxy_ne, hcompl, hfix⟩ :=
    BooleanNetwork.fixedPoints_of_cycle_bn_pos hpos
      (fun u v s x huv ↦ bnEncoding_eval_of_isCycleGraph_noFacts hcyc hnf u v s x huv)
  refine ⟨P.stateToInterp x, P.stateToInterp y, ?_, ?_, ?_, ?_⟩
  · exact fun heq ↦ hxy_ne (P.stateToInterp_injective heq)
  · rw [Finset.disjoint_left]
    intro a haA haB
    have ha : a ∈ P.atoms := P.stateToInterp_subset_atoms x haA
    have hx : x ⟨a, ha⟩ = true := (P.mem_stateToInterp_iff x ⟨a, ha⟩).mp haA
    have hy : y ⟨a, ha⟩ = true := (P.mem_stateToInterp_iff y ⟨a, ha⟩).mp haB
    have := hcompl ⟨a, ha⟩
    rw [hx, hy] at this; cases this
  · ext a
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact P.stateToInterp_subset_atoms x h
      · exact P.stateToInterp_subset_atoms y h
    · intro ha
      rw [P.mem_stateToInterp_iff x ⟨a, ha⟩, P.mem_stateToInterp_iff y ⟨a, ha⟩]
      have := hcompl ⟨a, ha⟩
      cases hy : y ⟨a, ha⟩ <;> simp_all
  · rw [hsm_eq, P.theorem_supported_fixed_point, hfix, Set.image_pair]

/-- Cardinality corollary of Proposition `proposition:positive-cycle` (negative-arc case). -/
theorem proposition_positive_cycle_card_two [DecidableEq α] {P : LogicProgram α}
    (hpos : P.depGraph.IsPosCycleGraph) (hnf : P.NoFacts) (hnegArc : P.depGraph.HasNegArc) :
    P.stableModels.ncard = 2 := by
  obtain ⟨A, B, hne, _, _, heq⟩ := proposition_positive_cycle_of_hasNegArc hpos hnf hnegArc
  rw [heq, Set.ncard_pair hne]

/-- **Proposition `proposition:positive-cycle` (no-negative-arc case)**
(`arXiv:2407.09015`, Section 3.2):
If `dg(P)` is a positive cycle with no negative arc, then `P` is a positive logic program and
therefore has exactly one stable model (even without `NoFacts`). -/
theorem proposition_positive_cycle_of_noNegArc [DecidableEq α] {P : LogicProgram α}
    (hnoNegArc : ¬P.depGraph.HasNegArc) : ∃! I : Finset α, P.IsStableModel I := by
  have hpos : P.IsPositive := by
    rw [isPositive_iff]
    intro r hr
    ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    have ha_atom : a ∈ P.atoms := P.negBody_subset_atoms hr ha
    have hh_atom : r.head ∈ P.atoms := P.head_mem_atoms hr
    exact hnoNegArc (SignedDigraph.hasNegArc_iff.mpr
      ⟨⟨a, ha_atom⟩, ⟨r.head, hh_atom⟩, (P.depGraph_neg_adj _ _).mpr ⟨r, hr, rfl, ha⟩⟩)
  exact existsUnique_stableModel_of_isPositive hpos

/-- Remark after Proposition `proposition:positive-cycle` (`main.tex`, L366):
when `dg(P)` has no negative arc and `P` has no facts, the unique stable model of `P` is `∅`. -/
theorem proposition_positive_cycle_unique_empty_of_noFacts [DecidableEq α] {P : LogicProgram α}
    (hnf : P.NoFacts) (hnoNegArc : ¬P.depGraph.HasNegArc) : P.stableModels = {∅} := by
  have hpos : P.IsPositive := by
    rw [isPositive_iff]
    intro r hr
    ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    exact hnoNegArc (SignedDigraph.hasNegArc_iff.mpr
      ⟨⟨a, P.negBody_subset_atoms hr ha⟩, ⟨r.head, P.head_mem_atoms hr⟩,
        (P.depGraph_neg_adj _ _).mpr ⟨r, hr, rfl, ha⟩⟩)
  obtain ⟨I, hI, huniq⟩ := existsUnique_stableModel_of_isPositive hpos
  have hI0 : I = ∅ := by
    have h0 : P.IsStableModel ∅ := by
      rw [isStableModel_iff_eq_leastModel, reduct_of_isPositive hpos,
        leastModel_eq_empty_of_isPositive_noFacts hpos hnf]
    exact (huniq ∅ h0).symm
  ext J
  simp only [mem_stableModels, Set.mem_singleton_iff]
  constructor
  · intro hJ; exact (huniq J hJ).trans hI0
  · rintro rfl; exact hI0 ▸ hI

/-- **Proposition `proposition:negative-cycle` (with sharp `NoFacts` repair)**
(`arXiv:2407.09015`, Section 3.2):
If `dg(P)` is a negative cycle and `P` has no facts, then `P` has no stable model. -/
theorem proposition_negative_cycle [DecidableEq α] {P : LogicProgram α}
    (hneg : P.depGraph.IsNegCycleGraph) (hnf : P.NoFacts) : P.stableModels = ∅ := by
  obtain ⟨hcyc, _⟩ := SignedDigraph.isNegCycleGraph_iff.mp hneg
  have hfix : P.bnEncoding.fixedPoints = ∅ :=
    BooleanNetwork.fixedPoints_of_cycle_bn_neg hneg
      (fun u v s x huv ↦ bnEncoding_eval_of_isCycleGraph_noFacts hcyc hnf u v s x huv)
  have hsupp : P.supportedModels = ∅ := by
    rw [P.theorem_supported_fixed_point, hfix, Set.image_empty]
  exact Set.eq_empty_of_subset_empty (hsupp ▸ P.stableModels_subset_supportedModels)

/-! ### Lemma `lemma:distinct-stable-model-positive-cycle` -/

/-- **Lemma `lemma:distinct-stable-model-positive-cycle`** (`arXiv:2407.09015`, Section 3.2):
If `P` has two distinct stable models `A₁` and `A₂`, then `dg(P)` has a positive simple cycle
`C⁺` such that for every vertex `v ∈ C⁺`, `v ∈ A₁ ↔ v ∉ A₂` (in particular, either `v ∈ A₁` or
`v ∈ A₂`). -/
theorem lemma_distinct_stable_model_positive_cycle [DecidableEq α] {P : LogicProgram α}
    {A₁ A₂ : Finset α} (hA₁ : P.IsStableModel A₁) (hA₂ : P.IsStableModel A₂) (hne : A₁ ≠ A₂) :
    ∃ (u : P.Atom) (w : P.depGraph.SignedWalk u u),
      w.IsSimpleCycle ∧ w.sign = .pos ∧ ∀ v ∈ w.support, (v.1 ∈ A₁ ↔ v.1 ∉ A₂) := by
  have hs₁ : P.IsSupportedModel A₁ := hA₁.isSupportedModel
  have hs₂ : P.IsSupportedModel A₂ := hA₂.isSupportedModel
  let x₁ := P.interpToState A₁
  let x₂ := P.interpToState A₂
  have hx₁ : P.bnEncoding.IsFixedPoint x₁ := by
    rw [← P.isSupportedModel_stateToInterp_iff, P.stateToInterp_interpToState hA₁.subset_atoms]
    exact hs₁
  have hx₂ : P.bnEncoding.IsFixedPoint x₂ := by
    rw [← P.isSupportedModel_stateToInterp_iff, P.stateToInterp_interpToState hA₂.subset_atoms]
    exact hs₂
  have hx_ne : x₁ ≠ x₂ := by
    intro heq
    apply hne
    rw [← P.stateToInterp_interpToState hA₁.subset_atoms,
      ← P.stateToInterp_interpToState hA₂.subset_atoms]
    exact congrArg P.stateToInterp heq
  obtain ⟨u, w, hw, hwpos, hdiff⟩ :=
    BooleanNetwork.exists_posCycle_of_two_fixedPoints hx₁ hx₂ hx_ne
  refine ⟨u, w.mapLe P.theorem_ig_dg, hw.mapLe P.theorem_ig_dg, by simpa using hwpos, ?_⟩
  intro v hv
  have hv' : v ∈ w.support := by simpa using hv
  have hd : x₁ v ≠ x₂ v := hdiff v hv'
  have h1iff : x₁ v = true ↔ v.1 ∈ A₁ := by
    rw [← P.mem_stateToInterp_iff x₁ v, P.stateToInterp_interpToState hA₁.subset_atoms]
  have h2iff : x₂ v = true ↔ v.1 ∈ A₂ := by
    rw [← P.mem_stateToInterp_iff x₂ v, P.stateToInterp_interpToState hA₂.subset_atoms]
  cases hx1v : x₁ v <;> cases hx2v : x₂ v <;> simp_all

/-! ### Theorem `theorem:no-positive-cycle` -/

/-- **Theorem `theorem:no-positive-cycle` (Part 1)** (`arXiv:2407.09015`, Section 3.2):
If `dg(P)` has no positive cycle, then `P` has at most one stable model. -/
theorem theorem_no_positive_cycle_at_most_one [DecidableEq α] {P : LogicProgram α}
    (hnoPos : ¬P.depGraph.HasPosCycle) : P.stableModels.Subsingleton := by
  intro A₁ hA₁ A₂ hA₂
  by_contra hne
  obtain ⟨u, w, hw, hwpos, _⟩ :=
    lemma_distinct_stable_model_positive_cycle (mem_stableModels.mp hA₁)
      (mem_stableModels.mp hA₂) hne
  exact hnoPos (SignedDigraph.hasPosCycle_iff.mpr ⟨u, w, hw, hwpos⟩)

/-- **Theorem `theorem:no-positive-cycle` (Part 2)** (`arXiv:2407.09015`, Section 3.2):
If `dg(P)` has no positive cycle, `P` has at least one atom, `P` has no facts, and every atom of
`P` appears in the head of a rule in `P`, then `P` has no stable model. -/
theorem theorem_no_positive_cycle_no_stable_model [DecidableEq α] {P : LogicProgram α}
    (hnoPos : ¬P.depGraph.HasPosCycle) (hne : P.atoms.Nonempty)
    (hnf : P.NoFacts) (hhead : P.EveryAtomInHead) : P.stableModels = ∅ := by
  classical
  obtain ⟨a0, ha0⟩ := hne
  have _ : Nonempty P.Atom := ⟨⟨a0, ha0⟩⟩
  obtain ⟨S, hSne, hSsc, hSclosed⟩ := P.depGraph.exists_source_scc
  have hS_noPos : ¬(P.depGraph.induce S).HasPosCycle :=
    fun h ↦ hnoPos h.of_induce
  have hS_sd : (P.depGraph.induce S).IsSignDefinite :=
    SignedDigraph.lemma_sign_definite_graph_scc hSsc (Or.inr hS_noPos)
  -- Restrict `P.bnEncoding` to `S`.
  let ext (z : S → Bool) : P.Atom → Bool := fun v ↦ if hv : v ∈ S then z ⟨v, hv⟩ else false
  let fStar : BooleanNetwork S := ⟨fun v z ↦ P.bnEncoding.eval v.1 (ext z)⟩
  -- For any `v : S`, `P.bnEncoding.eval v.1 x` depends only on `x` restricted to `S`.
  have heval_eq : ∀ (v : S) (x : P.Atom → Bool),
      P.bnEncoding.eval v.1 x = fStar.eval v (fun w ↦ x w.1) := by
    intro v x
    have hiff : P.bnEncoding.eval v.1 x = true ↔ fStar.eval v (fun w ↦ x w.1) = true := by
      dsimp only [fStar]
      rw [P.bnEncoding_eval_eq_true_iff, P.bnEncoding_eval_eq_true_iff]
      constructor <;>
      · rintro ⟨r, hr, hrhead, hpos, hneg⟩
        refine ⟨r, hr, hrhead, ?_, ?_⟩
        · intro b hb
          have hb_atom : b ∈ P.atoms := P.posBody_subset_atoms hr hb
          have hb_adj : P.depGraph.Adj ⟨b, hb_atom⟩ v.1 .pos :=
            (P.depGraph_pos_adj ⟨b, hb_atom⟩ v.1).mpr ⟨r, hr, hrhead, hb⟩
          have hbS : ⟨b, hb_atom⟩ ∈ S := hSclosed ⟨b, hb_atom⟩ v.1 .pos v.2 hb_adj
          have h1 := (P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mp (hpos hb)
          rw [P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩]
          simpa [ext, hbS] using h1
        · rw [Finset.disjoint_left] at hneg ⊢
          intro b hb hbmem
          have hb_atom : b ∈ P.atoms := P.negBody_subset_atoms hr hb
          have hb_adj : P.depGraph.Adj ⟨b, hb_atom⟩ v.1 .neg :=
            (P.depGraph_neg_adj ⟨b, hb_atom⟩ v.1).mpr ⟨r, hr, hrhead, hb⟩
          have hbS : ⟨b, hb_atom⟩ ∈ S := hSclosed ⟨b, hb_atom⟩ v.1 .neg v.2 hb_adj
          have h1 := (P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mp hbmem
          exact hneg hb ((P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mpr
            (by simpa [ext, hbS] using h1))
    cases h1 : P.bnEncoding.eval v.1 x <;> cases h2 : fStar.eval v (fun w ↦ x w.1) <;>
      simp_all
  have hig_le : fStar.influenceGraph ≤ P.depGraph.induce S := by
    rw [SignedDigraph.le_iff]
    intro u v s huv
    rw [SignedDigraph.induce_adj]
    apply SignedDigraph.le_iff.mp P.theorem_ig_dg u.1 v.1 s
    have hext_upd : ∀ (z : S → Bool) (b : Bool),
        ext (Function.update z u b) = Function.update (ext z) u.1 b := by
      intro z b; funext w
      by_cases hw : w = u.1
      · subst hw; simp [ext, u.2]
      · by_cases hwS : w ∈ S
        · have hne : (⟨w, hwS⟩ : S) ≠ u := fun h ↦ hw (congrArg Subtype.val h)
          simp [ext, hw, hwS, hne]
        · simp [ext, hw, hwS]
    cases s with
    | pos =>
      obtain ⟨z, h0, h1⟩ := (fStar.influenceGraph_pos_iff_update u v).mp huv
      refine (P.bnEncoding.influenceGraph_pos_iff_update u.1 v.1).mpr ⟨ext z, ?_, ?_⟩
      · rw [← hext_upd]; exact h0
      · rw [← hext_upd]; exact h1
    | neg =>
      obtain ⟨z, h0, h1⟩ := (fStar.influenceGraph_neg_iff_update u v).mp huv
      refine (P.bnEncoding.influenceGraph_neg_iff_update u.1 v.1).mpr ⟨ext z, ?_, ?_⟩
      · rw [← hext_upd]; exact h0
      · rw [← hext_upd]; exact h1
  have hfStar_noPos : ¬fStar.influenceGraph.HasPosCycle :=
    fun h ↦ hS_noPos (h.mono hig_le)
  -- No local function of `fStar` is constant.
  have hfStar_nc : ∀ v : S, ¬fStar.IsConstantAt v := by
    intro v hconst
    let z0 : S → Bool := fun u ↦ decide (P.depGraph.neg.Adj u.1 v.1)
    let z1 : S → Bool := fun u ↦ decide (P.depGraph.pos.Adj u.1 v.1)
    have hdisj : ∀ u : S, ¬(P.depGraph.pos.Adj u.1 v.1 ∧ P.depGraph.neg.Adj u.1 v.1) :=
      fun u ↦ (SignedDigraph.isSignDefinite_iff.mp hS_sd) u v
    have hz0 : fStar.eval v z0 = false := by
      cases hv : fStar.eval v z0 with
      | false => rfl
      | true =>
        obtain ⟨r, hr, hrhead, hpos, hneg⟩ := (P.bnEncoding_eval_eq_true_iff v.1 (ext z0)).mp hv
        have hne_body : r.posBody.Nonempty ∨ r.negBody.Nonempty := by
          by_contra hboth
          push Not at hboth
          exact (noFacts_iff.mp hnf) r hr ((Rule.isFact_iff r).mpr ⟨hboth.1, hboth.2⟩)
        rcases hne_body with ⟨b, hb⟩ | ⟨b, hb⟩
        · have hb_atom : b ∈ P.atoms := P.posBody_subset_atoms hr hb
          have hb_pos : P.depGraph.pos.Adj ⟨b, hb_atom⟩ v.1 :=
            (P.depGraph_pos_adj ⟨b, hb_atom⟩ v.1).mpr ⟨r, hr, hrhead, hb⟩
          have hbS : ⟨b, hb_atom⟩ ∈ S := hSclosed ⟨b, hb_atom⟩ v.1 .pos v.2 hb_pos
          have hb_true : ext z0 ⟨b, hb_atom⟩ = true :=
            (P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mp (hpos hb)
          simp only [ext, hbS, ↓reduceDIte, z0, decide_eq_true_eq] at hb_true
          exact (hdisj ⟨⟨b, hb_atom⟩, hbS⟩ ⟨hb_pos, hb_true⟩).elim
        · have hb_atom : b ∈ P.atoms := P.negBody_subset_atoms hr hb
          have hb_neg : P.depGraph.neg.Adj ⟨b, hb_atom⟩ v.1 :=
            (P.depGraph_neg_adj ⟨b, hb_atom⟩ v.1).mpr ⟨r, hr, hrhead, hb⟩
          have hbS : ⟨b, hb_atom⟩ ∈ S := hSclosed ⟨b, hb_atom⟩ v.1 .neg v.2 hb_neg
          have hb_true : ext z0 ⟨b, hb_atom⟩ = true := by
            simp [ext, hbS, z0, hb_neg]
          have hb_mem : b ∈ P.stateToInterp (ext z0) :=
            (P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mpr hb_true
          exact (Finset.disjoint_left.mp hneg hb hb_mem).elim
    have hz1 : fStar.eval v z1 = true := by
      rw [show fStar.eval v z1 = P.bnEncoding.eval v.1 (ext z1) from rfl,
        P.bnEncoding_eval_eq_true_iff]
      obtain ⟨r, hr, hrhead⟩ := (everyAtomInHead_iff.mp hhead) v.1.1 v.1.2
      refine ⟨r, hr, hrhead, ?_, ?_⟩
      · intro b hb
        have hb_atom : b ∈ P.atoms := P.posBody_subset_atoms hr hb
        have hb_pos : P.depGraph.pos.Adj ⟨b, hb_atom⟩ v.1 :=
          (P.depGraph_pos_adj ⟨b, hb_atom⟩ v.1).mpr ⟨r, hr, hrhead, hb⟩
        have hbS : ⟨b, hb_atom⟩ ∈ S := hSclosed ⟨b, hb_atom⟩ v.1 .pos v.2 hb_pos
        rw [P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩]
        simp [ext, hbS, z1, hb_pos]
      · rw [Finset.disjoint_left]
        intro b hb hbmem
        have hb_atom : b ∈ P.atoms := P.negBody_subset_atoms hr hb
        have hb_neg : P.depGraph.neg.Adj ⟨b, hb_atom⟩ v.1 :=
          (P.depGraph_neg_adj ⟨b, hb_atom⟩ v.1).mpr ⟨r, hr, hrhead, hb⟩
        have hbS : ⟨b, hb_atom⟩ ∈ S := hSclosed ⟨b, hb_atom⟩ v.1 .neg v.2 hb_neg
        have hb_true := (P.mem_stateToInterp_iff _ ⟨b, hb_atom⟩).mp hbmem
        simp only [ext, hbS, ↓reduceDIte, z1, decide_eq_true_eq] at hb_true
        exact hdisj ⟨⟨b, hb_atom⟩, hbS⟩ ⟨hb_true, hb_neg⟩
    have := (BooleanNetwork.isConstantAt_iff fStar v).mp hconst z0 z1
    rw [hz0, hz1] at this
    cases this
  have _ : Nonempty S := hSne.to_subtype
  have hfStar_empty : fStar.fixedPoints = ∅ :=
    BooleanNetwork.fixedPoints_eq_empty_of_not_hasPosCycle hfStar_noPos hfStar_nc
  ext I
  simp only [mem_stableModels, Set.mem_empty_iff_false, iff_false]
  intro hI
  have hIsupp := hI.isSupportedModel
  have hfix : P.bnEncoding.IsFixedPoint (P.interpToState I) := by
    rw [← P.isSupportedModel_stateToInterp_iff, P.stateToInterp_interpToState hI.subset_atoms]
    exact hIsupp
  have hfixStar : fStar.IsFixedPoint (fun w : S ↦ P.interpToState I w.1) := by
    rw [BooleanNetwork.isFixedPoint_iff]
    intro v
    rw [← heval_eq v (P.interpToState I)]
    exact (BooleanNetwork.isFixedPoint_iff _ _).mp hfix v.1
  have hmem : (fun w : S ↦ P.interpToState I w.1) ∈ fStar.fixedPoints :=
    (BooleanNetwork.mem_fixedPoints _ _).mpr hfixStar
  rw [hfStar_empty] at hmem
  exact hmem

/-! ### Proposition `proposition:ubound-pfvs` -/

/-- **Proposition `proposition:ubound-pfvs`** (`arXiv:2407.09015`, Section 3.2):
For any Positive Feedback Vertex Set `U⁺` of `dg(P)`, `|sm(P)| ≤ 2 ^ |U⁺|`. -/
theorem proposition_ubound_pfvs [DecidableEq α] {P : LogicProgram α}
    {U : Finset P.Atom} (hpfvs : P.depGraph.IsPFVS (U : Set P.Atom)) :
    P.stableModels.ncard ≤ 2 ^ U.card := by
  have hig_pfvs : P.bnEncoding.influenceGraph.IsPFVS (U : Set P.Atom) :=
    hpfvs.anti P.theorem_ig_dg
  have hbn := BooleanNetwork.ncard_fixedPoints_le_two_pow_pfvs hig_pfvs
  have hsupp_fin : P.supportedModels.Finite := by
    rw [P.theorem_supported_fixed_point]
    exact (Set.toFinite P.bnEncoding.fixedPoints).image _
  calc P.stableModels.ncard
      ≤ P.supportedModels.ncard :=
        Set.ncard_le_ncard P.stableModels_subset_supportedModels hsupp_fin
    _ = (P.stateToInterp '' P.bnEncoding.fixedPoints).ncard := by
        rw [P.theorem_supported_fixed_point]
    _ = P.bnEncoding.fixedPoints.ncard :=
        Set.ncard_image_of_injective _ P.stateToInterp_injective
    _ ≤ 2 ^ U.card := hbn

/-! ### Theorem `theorem:one-scc-two-stable-models` (structural existence) -/

/-- Any non-trivial walk `u ⇝ v` (`u ≠ v`) provides an incoming arc into `v`. -/
private theorem exists_in_arc_of_walk_ne {V : Type*} {G : SignedDigraph V} {u v : V}
    (p : G.SignedWalk u v) (hne : u ≠ v) : ∃ a s, G.Adj a v s := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c s h q ih =>
    by_cases hbc : b = c
    · subst hbc; exact ⟨a, s, h⟩
    · exact ih hbc

/-- Under the hypotheses of Theorem `theorem:one-scc-two-stable-models`, any balance 2-coloring
`c : P.Atom → Bool` of `dg(P)` produces two complementary distinct stable models
`P.stateToInterp c` and `P.stateToInterp (fun v ↦ !c v)`. -/
theorem complementary_stableModels_of_balance_coloring [DecidableEq α] {P : LogicProgram α}
    (hsc : P.depGraph.IsStronglyConnected) (harc : P.depGraph.HasArc)
    (hnoPosCyc : ¬P.depGraph.PosHasCycle) (hnf : P.NoFacts)
    (c : P.Atom → Bool)
    (hpos_c : ∀ u v, P.depGraph.pos.Adj u v → c u = c v)
    (hneg_c : ∀ u v, P.depGraph.neg.Adj u v → c u = !c v) :
    P.IsStableModel (P.stateToInterp c) ∧
    P.IsStableModel (P.stateToInterp (fun v ↦ !c v)) ∧
    P.stateToInterp c ≠ P.stateToInterp (fun v ↦ !c v) ∧
    Disjoint (P.stateToInterp c) (P.stateToInterp (fun v ↦ !c v)) ∧
    P.stateToInterp c ∪ P.stateToInterp (fun v ↦ !c v) = P.atoms := by
  obtain ⟨u0, v0, s0, h0⟩ := SignedDigraph.hasArc_iff.mp harc
  -- Every vertex in `dg(P)` has an incoming arc, hence appears in the head of some rule.
  have hhead : ∀ v : P.Atom, ∃ r ∈ P.rules, r.head = v.1 := by
    intro v
    have hin : ∃ a s, P.depGraph.Adj a v s := by
      by_cases hv : v = v0
      · subst hv; exact ⟨u0, s0, h0⟩
      · obtain ⟨p⟩ := SignedDigraph.isStronglyConnected_iff.mp hsc v0 v
        exact exists_in_arc_of_walk_ne p (Ne.symm hv)
    obtain ⟨a, s, has⟩ := hin
    cases s with
    | pos => obtain ⟨r, hr, hrhead, _⟩ := (P.depGraph_pos_adj a v).mp has; exact ⟨r, hr, hrhead⟩
    | neg => obtain ⟨r, hr, hrhead, _⟩ := (P.depGraph_neg_adj a v).mp has; exact ⟨r, hr, hrhead⟩
  -- Any balance 2-coloring `b` is a fixed point of `P.bnEncoding`.
  have isFix_of_balance : ∀ b : P.Atom → Bool,
      (∀ u v, P.depGraph.pos.Adj u v → b u = b v) →
      (∀ u v, P.depGraph.neg.Adj u v → b u = !b v) →
      P.bnEncoding.IsFixedPoint b := by
    intro b hpb hnb
    rw [BooleanNetwork.isFixedPoint_iff]
    intro v
    cases hbv : b v with
    | true =>
      rw [P.bnEncoding_eval_eq_true_iff]
      obtain ⟨r, hr, hrhead⟩ := hhead v
      refine ⟨r, hr, hrhead, ?_, ?_⟩
      · intro a ha
        have ha_atom : a ∈ P.atoms := P.posBody_subset_atoms hr ha
        rw [P.mem_stateToInterp_iff b ⟨a, ha_atom⟩]
        exact (hpb ⟨a, ha_atom⟩ v ((P.depGraph_pos_adj _ _).mpr ⟨r, hr, hrhead, ha⟩)).trans hbv
      · rw [Finset.disjoint_left]
        intro a ha hamem
        have ha_atom : a ∈ P.atoms := P.negBody_subset_atoms hr ha
        have hat := (P.mem_stateToInterp_iff b ⟨a, ha_atom⟩).mp hamem
        have hfalse := hnb ⟨a, ha_atom⟩ v ((P.depGraph_neg_adj _ _).mpr ⟨r, hr, hrhead, ha⟩)
        rw [hbv, hat] at hfalse; cases hfalse
    | false =>
      cases hfv : P.bnEncoding.eval v b with
      | false => rfl
      | true =>
        obtain ⟨r, hr, hrhead, hpos, hneg⟩ := (P.bnEncoding_eval_eq_true_iff v b).mp hfv
        have hne_body : r.posBody.Nonempty ∨ r.negBody.Nonempty := by
          by_contra hboth
          push Not at hboth
          exact (noFacts_iff.mp hnf) r hr ((Rule.isFact_iff r).mpr ⟨hboth.1, hboth.2⟩)
        rcases hne_body with ⟨a, ha⟩ | ⟨a, ha⟩
        · have ha_atom : a ∈ P.atoms := P.posBody_subset_atoms hr ha
          have hat := (P.mem_stateToInterp_iff b ⟨a, ha_atom⟩).mp (hpos ha)
          have hfalse :=
            (hpb ⟨a, ha_atom⟩ v ((P.depGraph_pos_adj _ _).mpr ⟨r, hr, hrhead, ha⟩)).trans hbv
          rw [hat] at hfalse; cases hfalse
        · have ha_atom : a ∈ P.atoms := P.negBody_subset_atoms hr ha
          have hat : b ⟨a, ha_atom⟩ = true := by
            rw [hnb ⟨a, ha_atom⟩ v ((P.depGraph_neg_adj _ _).mpr ⟨r, hr, hrhead, ha⟩), hbv]; rfl
          exact (Finset.disjoint_left.mp hneg ha
            ((P.mem_stateToInterp_iff b ⟨a, ha_atom⟩).mpr hat)).elim
  have hfix_c : P.bnEncoding.IsFixedPoint c := isFix_of_balance c hpos_c hneg_c
  have hfix_nc : P.bnEncoding.IsFixedPoint (fun v ↦ !c v) :=
    isFix_of_balance (fun v ↦ !c v)
      (fun u v h ↦ congrArg (!·) (hpos_c u v h))
      (fun u v h ↦ by rw [hneg_c u v h])
  have hsm_eq : P.stableModels = P.supportedModels := P.theorem_fages hnoPosCyc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← mem_stableModels, hsm_eq, mem_supportedModels, P.isSupportedModel_stateToInterp_iff]
    exact hfix_c
  · rw [← mem_stableModels, hsm_eq, mem_supportedModels, P.isSupportedModel_stateToInterp_iff]
    exact hfix_nc
  · intro heq
    have hfn := congrFun (P.stateToInterp_injective heq) u0
    cases hc0 : c u0 <;> simp [hc0] at hfn
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    have ha : a ∈ P.atoms := P.stateToInterp_subset_atoms c ha1
    have h1 := (P.mem_stateToInterp_iff c ⟨a, ha⟩).mp ha1
    have h2 := (P.mem_stateToInterp_iff (fun v ↦ !c v) ⟨a, ha⟩).mp ha2
    rw [h1] at h2; cases h2
  · ext a
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact P.stateToInterp_subset_atoms _ h
      · exact P.stateToInterp_subset_atoms _ h
    · intro ha
      rw [P.mem_stateToInterp_iff c ⟨a, ha⟩, P.mem_stateToInterp_iff (fun v ↦ !c v) ⟨a, ha⟩]
      cases c ⟨a, ha⟩ <;> simp

/-- **Theorem `theorem:one-scc-two-stable-models` (structural part, with sharp `NoFacts` repair)**
(`arXiv:2407.09015`, Section 3.2):
If `dg(P)` is strongly connected, has at least one arc, has no negative cycle, `dg⁺(P)` has no
cycle, and `P` has no facts, then `P` has two complementary (hence distinct) stable models `A`
and `B` (`A ≠ B`, `Disjoint A B`, `A ∪ B = P.atoms`). -/
theorem theorem_one_scc_two_stable_models [DecidableEq α] {P : LogicProgram α}
    (hsc : P.depGraph.IsStronglyConnected) (harc : P.depGraph.HasArc)
    (hnoNeg : ¬P.depGraph.HasNegCycle) (hnoPosCyc : ¬P.depGraph.PosHasCycle)
    (hnf : P.NoFacts) :
    ∃ A B : Finset α, P.IsStableModel A ∧ P.IsStableModel B ∧
      A ≠ B ∧ Disjoint A B ∧ A ∪ B = P.atoms := by
  obtain ⟨c, hpos_c, hneg_c⟩ := SignedDigraph.exists_balance_partition hsc hnoNeg
  exact ⟨P.stateToInterp c, P.stateToInterp (fun v ↦ !c v),
    complementary_stableModels_of_balance_coloring hsc harc hnoPosCyc hnf c hpos_c hneg_c⟩

/-! ### Counterexamples showing necessity of `NoFacts` in Propositions 5, 6 and Theorem 14 -/

/-- Counterexample LP `P = {0 ← ~1, 1 ← ~0, 0 ←}` over `Fin 2`: its dependence graph is a
positive 2-cycle with two negative arcs, strongly connected, with acyclic `dg⁺(P)`, yet `P` has
only one stable model `{0}` because of the fact `0 ←`. -/
def posCycleFactCounterexample : LogicProgram (Fin 2) where
  rules := {⟨0, ∅, {1}⟩, ⟨1, ∅, {0}⟩, ⟨0, ∅, ∅⟩}

private theorem posCycleFactCounterexample_atoms :
    posCycleFactCounterexample.atoms = Finset.univ := by
  ext a
  fin_cases a <;> simp [posCycleFactCounterexample, LogicProgram.mem_atoms, Rule.mem_atoms]

private theorem posCycleFactCounterexample_depGraph_adj (u v : posCycleFactCounterexample.Atom)
    (s : Sign) :
    posCycleFactCounterexample.depGraph.Adj u v s ↔ s = .neg ∧ u.1 ≠ v.1 := by
  cases s with
  | pos =>
    simp only [SignedDigraph.adj_pos, depGraph_pos_adj, reduceCtorEq, false_and, iff_false]
    rintro ⟨r, hr, _, hu⟩
    simp only [posCycleFactCounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> simp at hu
  | neg =>
    simp only [SignedDigraph.adj_neg, depGraph_neg_adj, true_and]
    constructor
    · rintro ⟨r, hr, hrhead, hu⟩
      simp only [posCycleFactCounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · have hu1 : u.1 = 1 := Finset.mem_singleton.mp hu
        intro h; rw [← hrhead, hu1] at h; cases h
      · have hu0 : u.1 = 0 := Finset.mem_singleton.mp hu
        intro h; rw [← hrhead, hu0] at h; cases h
      · simp at hu
    · intro hne
      rcases u with ⟨u, hu⟩
      rcases v with ⟨v, hv⟩
      fin_cases u <;> fin_cases v
      · exact (hne rfl).elim
      · exact ⟨⟨1, ∅, {0}⟩, by simp [posCycleFactCounterexample], rfl, by simp⟩
      · exact ⟨⟨0, ∅, {1}⟩, by simp [posCycleFactCounterexample], rfl, by simp⟩
      · exact (hne rfl).elim

/-- Counterexample showing Proposition `proposition:positive-cycle` (and Theorem
`theorem:one-scc-two-stable-models`) fails without the `NoFacts` hypothesis:
`posCycleFactCounterexample` has a positive-cycle dependence graph with negative arcs (strongly
connected, with at least one arc, no negative cycle, and acyclic `dg⁺`), yet has unique stable
model `{0}` (`ncard = 1 ≠ 2`). -/
theorem proposition_positive_cycle_counterexample_with_fact :
    posCycleFactCounterexample.depGraph.IsPosCycleGraph ∧
    posCycleFactCounterexample.depGraph.HasNegArc ∧
    posCycleFactCounterexample.depGraph.IsStronglyConnected ∧
    posCycleFactCounterexample.depGraph.HasArc ∧
    ¬posCycleFactCounterexample.depGraph.HasNegCycle ∧
    ¬posCycleFactCounterexample.depGraph.PosHasCycle ∧
    posCycleFactCounterexample.stableModels = {{(0 : Fin 2)}} := by
  let P := posCycleFactCounterexample
  have h0_mem : (0 : Fin 2) ∈ P.atoms := by
    rw [posCycleFactCounterexample_atoms]; exact Finset.mem_univ _
  have h1_mem : (1 : Fin 2) ∈ P.atoms := by
    rw [posCycleFactCounterexample_atoms]; exact Finset.mem_univ _
  let a0 : P.Atom := ⟨0, h0_mem⟩
  let a1 : P.Atom := ⟨1, h1_mem⟩
  have h01 : P.depGraph.Adj a0 a1 .neg :=
    (posCycleFactCounterexample_depGraph_adj a0 a1 .neg).mpr ⟨rfl, by simp [a0, a1]⟩
  have h10 : P.depGraph.Adj a1 a0 .neg :=
    (posCycleFactCounterexample_depGraph_adj a1 a0 .neg).mpr ⟨rfl, by simp [a0, a1]⟩
  have hsc : P.depGraph.IsStronglyConnected := by
    rw [SignedDigraph.isStronglyConnected_iff]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    fin_cases u <;> fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨.cons ((posCycleFactCounterexample_depGraph_adj _ _ .neg).mpr ⟨rfl, by simp⟩) .nil⟩
    · exact ⟨.cons ((posCycleFactCounterexample_depGraph_adj _ _ .neg).mpr ⟨rfl, by simp⟩) .nil⟩
    · exact ⟨.nil⟩
  have hdeg : ∀ v : P.Atom, ∃! p : P.Atom × Sign, P.depGraph.Adj p.1 v p.2 := by
    rintro ⟨v, hv⟩
    fin_cases v
    · refine ⟨(a1, .neg),
        (posCycleFactCounterexample_depGraph_adj a1 ⟨0, hv⟩ .neg).mpr ⟨rfl, by simp [a1]⟩, ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      obtain ⟨rfl, hne⟩ := (posCycleFactCounterexample_depGraph_adj ⟨u, hu⟩ ⟨0, hv⟩ s).mp hus
      fin_cases u
      · exact (hne rfl).elim
      · exact Prod.ext (Subtype.ext rfl) rfl
    · refine ⟨(a0, .neg),
        (posCycleFactCounterexample_depGraph_adj a0 ⟨1, hv⟩ .neg).mpr ⟨rfl, by simp [a0]⟩, ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      obtain ⟨rfl, hne⟩ := (posCycleFactCounterexample_depGraph_adj ⟨u, hu⟩ ⟨1, hv⟩ s).mp hus
      fin_cases u
      · exact Prod.ext (Subtype.ext rfl) rfl
      · exact (hne rfl).elim
  have hcyc : P.depGraph.IsCycleGraph :=
    SignedDigraph.isCycleGraph_iff.mpr ⟨⟨a0⟩, hsc, hdeg⟩
  have hposCyc : P.depGraph.HasPosCycle := by
    rw [SignedDigraph.hasPosCycle_iff]
    refine ⟨a0, .cons h01 (.cons h10 .nil), ?_, rfl⟩
    rw [SignedDigraph.SignedWalk.isSimpleCycle_iff]
    refine ⟨Nat.succ_pos _, ?_⟩
    simp [a0, a1]
  have hposGraph : P.depGraph.IsPosCycleGraph :=
    SignedDigraph.isPosCycleGraph_iff.mpr ⟨hcyc, hposCyc⟩
  have hnegArc : P.depGraph.HasNegArc := SignedDigraph.hasNegArc_iff.mpr ⟨a0, a1, h01⟩
  have hnoPos : ¬P.depGraph.PosHasCycle := hcyc.not_posHasCycle_of_hasNegArc hnegArc
  have hsm_eq : P.stableModels = P.supportedModels := P.theorem_fages hnoPos
  have hsupp_eq : P.supportedModels = {{(0 : Fin 2)}} := by
    ext I
    simp only [mem_supportedModels, Set.mem_singleton_iff]
    rw [isSupportedModel_iff_isClarkModel, isClarkModel_iff]
    constructor
    · rintro ⟨_, hiff⟩
      have h0in : (0 : Fin 2) ∈ I :=
        (hiff 0 h0_mem).mpr
          ⟨⟨0, ∅, ∅⟩, by simp [P, posCycleFactCounterexample], rfl, by simp, by simp⟩
      have h1not : (1 : Fin 2) ∉ I := by
        intro h1in
        obtain ⟨r, hr, hrhead, _, hneg⟩ := (hiff 1 h1_mem).mp h1in
        simp only [P, posCycleFactCounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · cases hrhead
        · exact Finset.disjoint_left.mp hneg (Finset.mem_singleton_self 0) h0in
        · cases hrhead
      ext x
      fin_cases x <;> simp [h0in, h1not]
    · rintro rfl
      refine ⟨by rw [posCycleFactCounterexample_atoms]; exact Finset.subset_univ _, ?_⟩
      intro a _
      have ha01 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      rcases ha01 with rfl | rfl
      · simp only [Finset.mem_singleton, true_iff]
        exact ⟨⟨0, ∅, ∅⟩, by simp [P, posCycleFactCounterexample], rfl, by simp, by simp⟩
      · simp only [Finset.mem_singleton, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, false_iff,
          not_exists, not_and]
        intro r hr hrhead _ hneg
        simp only [P, posCycleFactCounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · cases hrhead
        · exact Finset.disjoint_left.mp hneg (Finset.mem_singleton_self 0)
            (Finset.mem_singleton_self 0)
        · cases hrhead
  exact ⟨hposGraph, hnegArc, hsc, hcyc.hasArc, hposGraph.not_hasNegCycle, hnoPos,
    hsm_eq.trans hsupp_eq⟩

/-- Explicit non-existence of two distinct stable models for `posCycleFactCounterexample`,
witnessing necessity of `NoFacts` in Theorem `theorem:one-scc-two-stable-models`. -/
theorem theorem_one_scc_two_stable_models_counterexample_with_fact :
    posCycleFactCounterexample.depGraph.IsStronglyConnected ∧
    posCycleFactCounterexample.depGraph.HasArc ∧
    ¬posCycleFactCounterexample.depGraph.HasNegCycle ∧
    ¬posCycleFactCounterexample.depGraph.PosHasCycle ∧
    ¬∃ A B : Finset (Fin 2),
      posCycleFactCounterexample.IsStableModel A ∧
      posCycleFactCounterexample.IsStableModel B ∧ A ≠ B := by
  obtain ⟨_, _, hsc, harc, hnoneg, hnopos, hsm⟩ :=
    proposition_positive_cycle_counterexample_with_fact
  refine ⟨hsc, harc, hnoneg, hnopos, ?_⟩
  rintro ⟨A, B, hA, hB, hne⟩
  have hA' : A ∈ posCycleFactCounterexample.stableModels := mem_stableModels.mpr hA
  have hB' : B ∈ posCycleFactCounterexample.stableModels := mem_stableModels.mpr hB
  rw [hsm, Set.mem_singleton_iff] at hA' hB'
  exact hne (hA'.trans hB'.symm)

/-- Counterexample LP `P = {0 ← ~1, 1 ← 0, 0 ←}` over `Fin 2`: its dependence graph is a
negative 2-cycle, yet `{0, 1}` is a stable model because of the fact `0 ←`. -/
def negCycleFactCounterexample : LogicProgram (Fin 2) where
  rules := {⟨0, ∅, {1}⟩, ⟨1, {0}, ∅⟩, ⟨0, ∅, ∅⟩}

private theorem negCycleFactCounterexample_atoms :
    negCycleFactCounterexample.atoms = Finset.univ := by
  ext a
  fin_cases a <;> simp [negCycleFactCounterexample, LogicProgram.mem_atoms, Rule.mem_atoms]

private theorem negCycleFactCounterexample_depGraph_adj (u v : negCycleFactCounterexample.Atom)
    (s : Sign) :
    negCycleFactCounterexample.depGraph.Adj u v s ↔
      (u.1 = 1 ∧ v.1 = 0 ∧ s = .neg) ∨ (u.1 = 0 ∧ v.1 = 1 ∧ s = .pos) := by
  cases s with
  | pos =>
    simp only [SignedDigraph.adj_pos, depGraph_pos_adj, reduceCtorEq, and_false, false_or, and_true]
    constructor
    · rintro ⟨r, hr, hrhead, hu⟩
      simp only [negCycleFactCounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · simp at hu
      · exact ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩
      · simp at hu
    · rintro ⟨hu, hv⟩
      exact ⟨⟨1, {0}, ∅⟩, by simp [negCycleFactCounterexample], hv.symm, by simp [hu]⟩
  | neg =>
    simp only [SignedDigraph.adj_neg, depGraph_neg_adj, reduceCtorEq, and_false, or_false, and_true]
    constructor
    · rintro ⟨r, hr, hrhead, hu⟩
      simp only [negCycleFactCounterexample, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨Finset.mem_singleton.mp hu, hrhead.symm⟩
      · simp at hu
      · simp at hu
    · rintro ⟨hu, hv⟩
      exact ⟨⟨0, ∅, {1}⟩, by simp [negCycleFactCounterexample], hv.symm, by simp [hu]⟩

/-- Counterexample showing Proposition `proposition:negative-cycle` fails without the `NoFacts`
hypothesis: `negCycleFactCounterexample` has a negative-cycle dependence graph, yet `{0, 1}` is
a stable model. -/
theorem proposition_negative_cycle_counterexample_with_fact :
    negCycleFactCounterexample.depGraph.IsNegCycleGraph ∧
    negCycleFactCounterexample.IsStableModel {(0 : Fin 2), 1} := by
  let P := negCycleFactCounterexample
  have h0_mem : (0 : Fin 2) ∈ P.atoms := by
    rw [negCycleFactCounterexample_atoms]; exact Finset.mem_univ _
  have h1_mem : (1 : Fin 2) ∈ P.atoms := by
    rw [negCycleFactCounterexample_atoms]; exact Finset.mem_univ _
  let a0 : P.Atom := ⟨0, h0_mem⟩
  let a1 : P.Atom := ⟨1, h1_mem⟩
  have h01 : P.depGraph.Adj a0 a1 .pos :=
    (negCycleFactCounterexample_depGraph_adj a0 a1 .pos).mpr (Or.inr ⟨rfl, rfl, rfl⟩)
  have h10 : P.depGraph.Adj a1 a0 .neg :=
    (negCycleFactCounterexample_depGraph_adj a1 a0 .neg).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hsc : P.depGraph.IsStronglyConnected := by
    rw [SignedDigraph.isStronglyConnected_iff]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    fin_cases u <;> fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨.cons
        ((negCycleFactCounterexample_depGraph_adj _ _ .pos).mpr (Or.inr ⟨rfl, rfl, rfl⟩)) .nil⟩
    · exact ⟨.cons
        ((negCycleFactCounterexample_depGraph_adj _ _ .neg).mpr (Or.inl ⟨rfl, rfl, rfl⟩)) .nil⟩
    · exact ⟨.nil⟩
  have hdeg : ∀ v : P.Atom, ∃! p : P.Atom × Sign, P.depGraph.Adj p.1 v p.2 := by
    rintro ⟨v, hv⟩
    fin_cases v
    · refine ⟨(a1, .neg),
        (negCycleFactCounterexample_depGraph_adj a1 ⟨0, hv⟩ .neg).mpr (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      rcases (negCycleFactCounterexample_depGraph_adj ⟨u, hu⟩ ⟨0, hv⟩ s).mp hus with
        ⟨hu1, _, hs⟩ | ⟨_, hv1, _⟩
      · exact Prod.ext (Subtype.ext hu1) hs
      · cases hv1
    · refine ⟨(a0, .pos),
        (negCycleFactCounterexample_depGraph_adj a0 ⟨1, hv⟩ .pos).mpr (Or.inr ⟨rfl, rfl, rfl⟩), ?_⟩
      rintro ⟨⟨u, hu⟩, s⟩ hus
      rcases (negCycleFactCounterexample_depGraph_adj ⟨u, hu⟩ ⟨1, hv⟩ s).mp hus with
        ⟨_, hv0, _⟩ | ⟨hu0, _, hs⟩
      · cases hv0
      · exact Prod.ext (Subtype.ext hu0) hs
  have hcyc : P.depGraph.IsCycleGraph :=
    SignedDigraph.isCycleGraph_iff.mpr ⟨⟨a0⟩, hsc, hdeg⟩
  have hnegCyc : P.depGraph.HasNegCycle := by
    rw [SignedDigraph.hasNegCycle_iff]
    refine ⟨a0, .cons h01 (.cons h10 .nil), ?_, rfl⟩
    rw [SignedDigraph.SignedWalk.isSimpleCycle_iff]
    refine ⟨Nat.succ_pos _, ?_⟩
    simp [a0, a1]
  have hnegGraph : P.depGraph.IsNegCycleGraph :=
    SignedDigraph.isNegCycleGraph_iff.mpr ⟨hcyc, hnegCyc⟩
  have hnegArc : P.depGraph.HasNegArc := SignedDigraph.hasNegArc_iff.mpr ⟨a1, a0, h10⟩
  have hnoPos : ¬P.depGraph.PosHasCycle := hcyc.not_posHasCycle_of_hasNegArc hnegArc
  have hsm : P.IsStableModel {(0 : Fin 2), 1} := by
    rw [← mem_stableModels, P.theorem_fages hnoPos, mem_supportedModels,
      isSupportedModel_iff_isClarkModel, isClarkModel_iff]
    refine ⟨by rw [negCycleFactCounterexample_atoms]; exact Finset.subset_univ _, ?_⟩
    intro a _
    have ha01 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases ha01 with rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, true_iff]
      exact ⟨⟨0, ∅, ∅⟩, by simp [P, negCycleFactCounterexample], rfl, by simp, by simp⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_iff]
      exact ⟨⟨1, {0}, ∅⟩, by simp [P, negCycleFactCounterexample], rfl, by simp, by simp⟩
  exact ⟨hnegGraph, hsm⟩

end LogicProgram

end Papers.arxiv_2407_09015
