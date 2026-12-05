module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Nikpey, Saswati Sarkar, Shirin Saeedi
   Bidokhti, "Group Testing with General Correlation Using Hypergraphs", arXiv:2412.17751 (v1),
   https://arxiv.org/abs/2412.17751. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17751.Defs
public import Papers.arxiv_2412_17751.Prelims
public import Papers.arxiv_2412_17751.Part1_Sec5
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Appendix A for `arXiv:2412.17751v1`

Formalizes Appendix A (`app:hypmodel`, `main.tex:1426-1446`) of Hesam Nikpey, Saswati Sarkar, and
Shirin Saeedi Bidokhti, *"Group Testing with General Correlation Using Hypergraphs"*
(`arXiv:2412.17751v1`):

1. **Graph-Based Random Subgraph Models (`main.tex:1426-1436`)**:
   - Spanning edge-faulty subgraph model on a base graph $H_0$ (`subgraphOfEdges`,
     `edgeFaultySubgraphPMF`), connected-component infection model of Nikpey et al.
     (`nikpey2022group`, `nikpeyEdgeFaultyPrior`, `appA_nikpey2022_formula`), and single-component
     infection model of Arasli--Ulukus (`arasli2023group`, `arasliSingleCompPrior`,
     `appA_arasli2023_formula`).
2. **General Stochastic Block Infection Model (`ahn2021adaptive`, `main.tex:1437-1439`)**:
   - General SBIM prior (`sbimGeneralPrior`), exact repaired formula
     (`appA_ahn2021_repaired_formula`), explicit counterexample to the literal printed formula
     (`appA_ahn2021_printed_formula_counterexample`), and equivalence with `sbimZeroInterPrior`
     when $q_2 = 0$ (`sbimGeneralPrior_eq_sbimZeroInterPrior`).

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2412_17751

open ProbabilityTheory SimpleGraph

/-! ### Shared Finite-PMF Helpers -/

/-- Uniform probability mass function on a nonempty finite type. -/
noncomputable def uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

private lemma uniformFintypePMF_toReal {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (uniformFintypePMF α a).toReal = 1 / (Fintype.card α : ℝ) := by
  unfold uniformFintypePMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Real-valued probability mass of `PMF.bind` over a finite index type. -/
lemma pmf_bind_toReal {α β : Type*} [Fintype α] (μ : PMF α) (K : α → PMF β) (b : β) :
    (μ.bind K b).toReal = ∑ a : α, (μ a).toReal * (K a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top a) ((K a).apply_ne_top b))]
  exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

private lemma pmf_map_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (μ : PMF α) (f : α → β) (b : β) :
    (μ.map f b).toReal = ∑ a : α, if b = f a then (μ a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [μ.apply_ne_top a])]
  exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp

/-- Real-valued probability mass of a homogeneous independent prior with marginal probability
`p ∈ [0, 1]`. -/
lemma indepPrior_const_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (S : Finset α) :
    (independentPrior (fun _ : α ↦ p) (fun _ ↦ hp) S).toReal =
      p ^ S.card * (1 - p) ^ (Fintype.card α - S.card) := by
  rw [independentPrior_pmf_formula, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
  have h1 : Finset.univ.filter (· ∈ S) = S := by ext x; simp
  have h2 : Finset.univ.filter (· ∉ S) = Finset.univ \ S := by ext x; simp
  rw [h1, h2]
  have hp1 : ∏ x ∈ S, (if x ∈ S then p else 1 - p) = p ^ S.card := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ p) fun x hx ↦ by simp [hx], Finset.prod_const]
  have hp2 : ∏ x ∈ Finset.univ \ S, (if x ∈ S then p else 1 - p) =
      (1 - p) ^ (Fintype.card α - S.card) := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ 1 - p) fun x hx ↦ by simp [(Finset.mem_sdiff.mp hx).2],
      Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  rw [hp1, hp2]

/-! ### Appendix A: Graph-Based Random Subgraph Models (`app:hypmodel`, `main.tex:1426-1436`) -/

/-- Spanning subgraph of `H₀` retaining the edge subset `A ⊆ H₀.edgeFinset` (`main.tex:1430`). -/
def subgraphOfEdges {V : Type*} (H₀ : SimpleGraph V) (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ⊓ H₀

/-- Definitional unfolding of `subgraphOfEdges`. -/
lemma subgraphOfEdges_def {V : Type*} (H₀ : SimpleGraph V) (A : Finset (Sym2 V)) :
    subgraphOfEdges H₀ A = SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ⊓ H₀ := by
  unfold subgraphOfEdges; rfl

/-- Every spanning subgraph `subgraphOfEdges H₀ A` is a subgraph of `H₀`. -/
lemma subgraphOfEdges_le {V : Type*} (H₀ : SimpleGraph V) (A : Finset (Sym2 V)) :
    subgraphOfEdges H₀ A ≤ H₀ := by
  rw [subgraphOfEdges_def]; exact inf_le_right

/-- When `A ⊆ H₀.edgeFinset`, `subgraphOfEdges H₀ A` equals `SimpleGraph.fromEdgeSet A`. -/
lemma subgraphOfEdges_eq_fromEdgeSet {V : Type*} [Fintype V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] {A : Finset (Sym2 V)}
    (hA : A ⊆ H₀.edgeFinset) :
    subgraphOfEdges H₀ A = SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) := by
  ext u v
  simp only [subgraphOfEdges_def, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj,
    Finset.mem_coe, and_iff_left_iff_imp]
  intro h
  have hmem : s(u, v) ∈ H₀.edgeFinset := hA h.1
  rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem

private lemma subgraphOfEdges_edgeSet_card {V : Type*} [Fintype V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] {A : Finset (Sym2 V)}
    (hA : A ⊆ H₀.edgeFinset) :
    Nat.card (subgraphOfEdges H₀ A).edgeSet = A.card := by
  have hset : (subgraphOfEdges H₀ A).edgeSet = (A : Set (Sym2 V)) := by
    rw [subgraphOfEdges_eq_fromEdgeSet H₀ hA, SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
    exact fun he ↦ H₀.not_isDiag_of_mem_edgeFinset (hA he)
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma sum_edgeFaulty_weights {α : Type*} (E : Finset α) (r : ℝ) :
    ∑ A ∈ E.powerset, r ^ A.card * (1 - r) ^ (E.card - A.card) = 1 := by
  classical
  have h := Finset.prod_add (fun _ : α ↦ r) (fun _ : α ↦ 1 - r) E
  rw [show (∏ _x ∈ E, (r + (1 - r))) = (1 : ℝ) by simp] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA)]

/-- Edge-faulty random subgraph PMF on `H₀`: each edge of `H₀` is kept independently with
probability `r ∈ [0, 1]` (`main.tex:1430`). -/
noncomputable def edgeFaultySubgraphPMF {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : PMF (Finset (Sym2 V)) :=
  PMF.ofFintype
    (fun A ↦ ENNReal.ofReal
      (if A ⊆ H₀.edgeFinset then r ^ A.card * (1 - r) ^ (H₀.edgeFinset.card - A.card) else 0))
    (by
      have hnn : ∀ A : Finset (Sym2 V),
          0 ≤ (if A ⊆ H₀.edgeFinset then
            r ^ A.card * (1 - r) ^ (H₀.edgeFinset.card - A.card) else 0) := fun A ↦ by
        split_ifs
        · exact mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (by linarith) _)
        · exact le_rfl
      rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ ↦ hnn A), ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun A : Finset (Sym2 V) ↦ A ⊆ H₀.edgeFinset) =
          H₀.edgeFinset.powerset := by ext A; simp [Finset.mem_powerset]
      rw [hfilt, sum_edgeFaulty_weights, ENNReal.ofReal_one])

/-- Probability mass of `edgeFaultySubgraphPMF` in `ℝ`. -/
lemma edgeFaultySubgraphPMF_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (A : Finset (Sym2 V)) :
    (edgeFaultySubgraphPMF H₀ r hr0 hr1 A).toReal =
      if A ⊆ H₀.edgeFinset then
        r ^ A.card * (1 - r) ^ (H₀.edgeFinset.card - A.card) else 0 := by
  unfold edgeFaultySubgraphPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (by linarith) _)
  · exact le_rfl

/-- Number of edges $E(H_S)$ of `H` in the subgraph induced by `S` (`main.tex:1430`). -/
noncomputable def inducedEdgeCount {V : Type*}
    (H : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (H.induce (S : Set V)).edgeSet

/-- Definitional unfolding of `inducedEdgeCount`. -/
lemma inducedEdgeCount_def {V : Type*}
    (H : SimpleGraph V) (S : Finset V) :
    inducedEdgeCount H S = Nat.card (H.induce (S : Set V)).edgeSet := by
  unfold inducedEdgeCount; rfl

/-- Number of connected components $C(H_S)$ of the subgraph of `H` induced by `S`
(`main.tex:1430`); equals `0` when `S = ∅`. -/
noncomputable def inducedCompCount {V : Type*}
    (H : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (H.induce (S : Set V)).ConnectedComponent

/-- Definitional unfolding of `inducedCompCount`. -/
lemma inducedCompCount_def {V : Type*}
    (H : SimpleGraph V) (S : Finset V) :
    inducedCompCount H S = Nat.card (H.induce (S : Set V)).ConnectedComponent := by
  unfold inducedCompCount; rfl

/-- Predicate stating that `S` has no edges to its complement `V \ S` in `H` (`main.tex:1430`). -/
def IsCutDisconnected {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∉ S, ¬ H.Adj u v

/-- Definitional unfolding of `IsCutDisconnected`. -/
lemma isCutDisconnected_def {V : Type*} (H : SimpleGraph V) (S : Finset V) :
    IsCutDisconnected H S ↔ ∀ u ∈ S, ∀ v ∉ S, ¬ H.Adj u v := by
  unfold IsCutDisconnected; rfl

private lemma IsCutDisconnected.compl {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} (h : IsCutDisconnected H S) :
    IsCutDisconnected H Sᶜ := fun u hu v hv hadj ↦
  h v (by by_contra hnot; exact hv (Finset.mem_compl.mpr hnot)) u (Finset.mem_compl.mp hu) hadj.symm

private lemma IsCutDisconnected.walk_mem {V : Type*} {H : SimpleGraph V} {S : Finset V}
    (hcut : IsCutDisconnected H S) {u v : V} (p : H.Walk u v) (hu : u ∈ S) : v ∈ S := by
  induction p with
  | nil => exact hu
  | @cons a b _ hab _ ih => exact ih (by by_contra hb; exact hcut a hu b hb hab)

private lemma IsCutDisconnected.reachable_mem {V : Type*} {H : SimpleGraph V} {S : Finset V}
    (hcut : IsCutDisconnected H S) {u v : V} (h : H.Reachable u v) (hu : u ∈ S) : v ∈ S :=
  h.elim fun p ↦ hcut.walk_mem p hu

private lemma IsCutDisconnected.walk_induce {V : Type*} {H : SimpleGraph V} {S : Finset V}
    (hcut : IsCutDisconnected H S) {u v : V} (p : H.Walk u v) (hu : u ∈ S) :
    (H.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hcut.walk_mem p hu⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b _ hab _ ih =>
    have hb : b ∈ S := by by_contra hb; exact hcut a hu b hb hab
    exact (show (H.induce (S : Set V)).Adj ⟨a, hu⟩ ⟨b, hb⟩ from hab).reachable.trans (ih hb)

private lemma IsCutDisconnected.reachable_induce {V : Type*} {H : SimpleGraph V} {S : Finset V}
    (hcut : IsCutDisconnected H S) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (h : H.Reachable u v) :
    (H.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  h.elim fun p ↦ hcut.walk_induce p hu

private lemma IsCutDisconnected.edge_count_add {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} (hcut : IsCutDisconnected H S) :
    Nat.card H.edgeSet = inducedEdgeCount H S + inducedEdgeCount H Sᶜ := by
  classical
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card',
    inducedEdgeCount_def, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card',
    inducedEdgeCount_def, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  change H.edgeFinset.card =
    (H.induce (S : Set V)).edgeFinset.card +
      (H.induce ((Sᶜ : Finset V) : Set V)).edgeFinset.card
  rw [← H.card_filter_edgeFinset_toFinset_subset S,
    ← H.card_filter_edgeFinset_toFinset_subset Sᶜ]
  have hdisj : Disjoint
      (H.edgeFinset.filter fun e ↦ e.toFinset ⊆ S)
      (H.edgeFinset.filter fun e ↦ e.toFinset ⊆ Sᶜ) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      have hu1 : u ∈ S := (Finset.mem_filter.mp he1).2 (by simp)
      have hu2 : u ∈ Sᶜ := (Finset.mem_filter.mp he2).2 (by simp)
      exact (Finset.mem_compl.mp hu2) hu1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      by_cases hu : u ∈ S
      · left
        refine ⟨he, fun x hx ↦ ?_⟩
        have hv : v ∈ S := by by_contra hv; exact hcut u hu v hv hadj
        rcases (by simpa [Sym2.mem_iff] using hx : x = u ∨ x = v) with rfl | rfl <;> assumption
      · right
        refine ⟨he, fun x hx ↦ ?_⟩
        have hv : v ∉ S := fun hv ↦ hcut v hv u hu hadj.symm
        rcases (by simpa [Sym2.mem_iff] using hx : x = u ∨ x = v) with rfl | rfl <;>
          exact Finset.mem_compl.mpr (by assumption)
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he

private noncomputable def IsCutDisconnected.compEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} (hcut : IsCutDisconnected H S) :
    H.ConnectedComponent ≃
      (H.induce (S : Set V)).ConnectedComponent ⊕
        (H.induce ((Sᶜ : Finset V) : Set V)).ConnectedComponent where
  toFun := SimpleGraph.ConnectedComponent.lift
    (fun v ↦ if hv : v ∈ S then
      Sum.inl ((H.induce (S : Set V)).connectedComponentMk ⟨v, hv⟩)
    else
      Sum.inr ((H.induce ((Sᶜ : Finset V) : Set V)).connectedComponentMk
        ⟨v, Finset.mem_compl.mpr hv⟩))
    (fun u v p _ ↦ by
      have hreach : H.Reachable u v := ⟨p⟩
      by_cases hu : u ∈ S
      · have hv : v ∈ S := hcut.reachable_mem hreach hu
        simp only [hu, hv, ↓reduceDIte]
        exact congrArg Sum.inl
          (SimpleGraph.ConnectedComponent.eq.mpr (hcut.reachable_induce hu hv hreach))
      · have hv : v ∉ S := fun hv ↦ hu (hcut.reachable_mem hreach.symm hv)
        simp only [hu, hv, ↓reduceDIte]
        exact congrArg Sum.inr
          (SimpleGraph.ConnectedComponent.eq.mpr
            (hcut.compl.reachable_induce (Finset.mem_compl.mpr hu)
              (Finset.mem_compl.mpr hv) hreach)))
  invFun := Sum.elim
    (SimpleGraph.ConnectedComponent.map (SimpleGraph.Embedding.induce (S : Set V)).toHom)
    (SimpleGraph.ConnectedComponent.map
      (SimpleGraph.Embedding.induce ((Sᶜ : Finset V) : Set V)).toHom)
  left_inv := fun c ↦ by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => by_cases hv : v ∈ S <;> simp [hv]
  right_inv := fun x ↦ by
    rcases x with c | c
    · induction c using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        rcases v with ⟨v, hv⟩
        have hv' : v ∈ S := hv
        simp only [Sum.elim_inl, ConnectedComponent.map_mk, Embedding.coe_toHom,
          ConnectedComponent.lift_mk]
        change (if hv₁ : v ∈ S then
          Sum.inl ((H.induce (S : Set V)).connectedComponentMk ⟨v, hv₁⟩)
        else
          Sum.inr ((H.induce ((Sᶜ : Finset V) : Set V)).connectedComponentMk
            ⟨v, Finset.mem_compl.mpr hv₁⟩)) = _
        simp only [hv', ↓reduceDIte]
    · induction c using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        rcases v with ⟨v, hv⟩
        have hv' : v ∉ S := Finset.mem_compl.mp hv
        simp only [Sum.elim_inr, ConnectedComponent.map_mk, Embedding.coe_toHom,
          ConnectedComponent.lift_mk]
        change (if hv₁ : v ∈ S then
          Sum.inl ((H.induce (S : Set V)).connectedComponentMk ⟨v, hv₁⟩)
        else
          Sum.inr ((H.induce ((Sᶜ : Finset V) : Set V)).connectedComponentMk
            ⟨v, Finset.mem_compl.mpr hv₁⟩)) = _
        simp only [hv', ↓reduceDIte]

private lemma IsCutDisconnected.exists_comp_finset {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [Fintype H.ConnectedComponent] {S : Finset V}
    (hcut : IsCutDisconnected H S) :
    ∃ CS : Finset H.ConnectedComponent,
      (∀ v : V, H.connectedComponentMk v ∈ CS ↔ v ∈ S) ∧
      CS.card = inducedCompCount H S ∧
      Fintype.card H.ConnectedComponent - CS.card = inducedCompCount H Sᶜ := by
  classical
  let CS : Finset H.ConnectedComponent :=
    Finset.univ.filter fun c ↦ ∃ v ∈ S, H.connectedComponentMk v = c
  have hmem : ∀ v : V, H.connectedComponentMk v ∈ CS ↔ v ∈ S := fun v ↦ by
    simp only [CS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ hcut.reachable_mem (SimpleGraph.ConnectedComponent.exact heq) hu,
      fun hv ↦ ⟨v, hv, rfl⟩⟩
  have hCS_iff : ∀ c : H.ConnectedComponent, c ∈ CS ↔ (hcut.compEquiv c).isLeft := fun c ↦ by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      rw [hmem v]
      dsimp only [IsCutDisconnected.compEquiv]
      by_cases hv : v ∈ S <;> simp [hv]
  have hcard_CS : CS.card = inducedCompCount H S := by
    rw [inducedCompCount_def, Nat.card_eq_fintype_card]
    let emb := fun c ↦ hcut.compEquiv.symm (Sum.inl c)
    have hemb_inj : Function.Injective emb := hcut.compEquiv.symm.injective.comp Sum.inl_injective
    have hbij : CS = Finset.univ.image emb := by
      ext c
      rw [hCS_iff c, Finset.mem_image]
      constructor
      · intro hleft
        cases hx : hcut.compEquiv c with
        | inl a => exact ⟨a, Finset.mem_univ a, by dsimp [emb]; rw [← hx, Equiv.symm_apply_apply]⟩
        | inr b => simp [hx] at hleft
      · rintro ⟨a, _, rfl⟩; simp [emb]
    rw [hbij, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
  have hcard_tot : Fintype.card H.ConnectedComponent =
      inducedCompCount H S + inducedCompCount H Sᶜ := by
    rw [Fintype.card_congr hcut.compEquiv, Fintype.card_sum,
      inducedCompCount_def, Nat.card_eq_fintype_card,
      inducedCompCount_def, Nat.card_eq_fintype_card]
  exact ⟨CS, hmem, hcard_CS, by omega⟩

/-- Generative prior for the edge-faulty connected-component infection model of Nikpey et al.
(`nikpey2022group`, `main.tex:1430-1432`): sample a spanning subgraph $H_r$ of $H_0$ keeping each
edge independently with probability $r$, then independently infect each connected component of
$H_r$ with probability $p$. -/
noncomputable def nikpeyEdgeFaultyPrior {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] (r p : ℝ)
    (hr : 0 ≤ r ∧ r ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) : HypergraphPrior V :=
  (edgeFaultySubgraphPMF H₀ r hr.1 hr.2).bind fun A ↦
    let H := subgraphOfEdges H₀ A
    (@independentPrior H.ConnectedComponent (Fintype.ofFinite _) (Classical.decEq _)
      (fun _ : H.ConnectedComponent ↦ p) (fun _ ↦ hp)).map
      fun C ↦ @Finset.filter V (fun v : V ↦ H.connectedComponentMk v ∈ C) (Classical.decPred _)
        Finset.univ

/-- Definitional unfolding of `nikpeyEdgeFaultyPrior`. -/
lemma nikpeyEdgeFaultyPrior_def {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] (r p : ℝ)
    (hr : 0 ≤ r ∧ r ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) :
    nikpeyEdgeFaultyPrior H₀ r p hr hp =
      (edgeFaultySubgraphPMF H₀ r hr.1 hr.2).bind fun A ↦
        let H := subgraphOfEdges H₀ A
        (@independentPrior H.ConnectedComponent (Fintype.ofFinite _) (Classical.decEq _)
          (fun _ : H.ConnectedComponent ↦ p) (fun _ ↦ hp)).map
          fun C ↦ @Finset.filter V (fun v : V ↦ H.connectedComponentMk v ∈ C) (Classical.decPred _)
            Finset.univ := by
  unfold nikpeyEdgeFaultyPrior; rfl

/-- Appendix A formula for the Nikpey et al. edge-faulty graph model (`nikpey2022group`,
`main.tex:1430-1432`):
$$\mathcal{D}(S) = \sum_{H \in \mathcal{H}_S} p^{C(H_S)} (1 - p)^{C(H_{V \setminus S})}
  r^{E(H_S) + E(H_{V \setminus S})} (1 - r)^{E(H_V) - E(H_S) - E(H_{V \setminus S})}.$$ -/
theorem appA_nikpey2022_formula {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] (r p : ℝ)
    (hr : 0 ≤ r ∧ r ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) (S : Finset V) :
    (nikpeyEdgeFaultyPrior H₀ r p hr hp S).toReal =
      ∑ A ∈ @Finset.filter _ (fun A ↦ IsCutDisconnected (subgraphOfEdges H₀ A) S)
          (Classical.decPred _) H₀.edgeFinset.powerset,
        p ^ inducedCompCount (subgraphOfEdges H₀ A) S *
          (1 - p) ^ inducedCompCount (subgraphOfEdges H₀ A) Sᶜ *
          r ^ (inducedEdgeCount (subgraphOfEdges H₀ A) S +
            inducedEdgeCount (subgraphOfEdges H₀ A) Sᶜ) *
          (1 - r) ^ (H₀.edgeFinset.card - inducedEdgeCount (subgraphOfEdges H₀ A) S -
            inducedEdgeCount (subgraphOfEdges H₀ A) Sᶜ) := by
  classical
  rw [nikpeyEdgeFaultyPrior_def, pmf_bind_toReal]
  have hK : ∀ A : Finset (Sym2 V),
      (((@independentPrior (subgraphOfEdges H₀ A).ConnectedComponent (Fintype.ofFinite _)
          (Classical.decEq _) (fun _ ↦ p) (fun _ ↦ hp)).map
          fun C ↦ @Finset.filter V
            (fun v : V ↦ (subgraphOfEdges H₀ A).connectedComponentMk v ∈ C)
            (Classical.decPred _) Finset.univ)
        S).toReal =
        if IsCutDisconnected (subgraphOfEdges H₀ A) S then
          p ^ inducedCompCount (subgraphOfEdges H₀ A) S *
            (1 - p) ^ inducedCompCount (subgraphOfEdges H₀ A) Sᶜ
        else 0 := by
    intro A
    let H := subgraphOfEdges H₀ A
    let g : Finset H.ConnectedComponent → Finset V :=
      fun C ↦ @Finset.filter V (fun v : V ↦ H.connectedComponentMk v ∈ C) (Classical.decPred _)
        Finset.univ
    rw [@pmf_map_toReal (Finset H.ConnectedComponent) _ (Fintype.ofFinite _) _]
    change (@Finset.sum (Finset H.ConnectedComponent) ℝ _
        (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
      if S = g C then
        (@independentPrior H.ConnectedComponent (Fintype.ofFinite _) (Classical.decEq _)
          (fun _ ↦ p) (fun _ ↦ hp) C).toReal
      else 0) =
      if IsCutDisconnected H S then
        p ^ inducedCompCount H S * (1 - p) ^ inducedCompCount H Sᶜ
      else 0
    by_cases hcut : IsCutDisconnected H S
    · simp only [hcut, ↓reduceIte]
      obtain ⟨CS, hmem, hcard_S, hcard_Sc⟩ :=
        @IsCutDisconnected.exists_comp_finset _ _ _ H (Fintype.ofFinite _) S hcut
      have hgCS : g CS = S := by ext v; simp [g, hmem v]
      have huniq : ∀ C : Finset H.ConnectedComponent, S = g C → C = CS := fun C hC ↦ by
        ext c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h v => rw [hmem v]; simpa [g] using (show v ∈ S ↔ v ∈ g C by rw [hC]).symm
      rw [Finset.sum_eq_single CS]
      · simp only [hgCS, ↓reduceIte]
        rw [@indepPrior_const_toReal H.ConnectedComponent (Fintype.ofFinite _) (Classical.decEq _),
          hcard_Sc, hcard_S]
      · intro C _ hne
        have hnot : S ≠ g C := fun heq ↦ hne (huniq C heq)
        simp [hnot]
      · intro h; exact (h (@Finset.mem_univ _ (Fintype.ofFinite _) _)).elim
    · simp only [hcut, ↓reduceIte]
      refine Finset.sum_eq_zero fun C _ ↦ ?_
      have hnot : S ≠ g C := fun heq ↦ hcut fun u hu v hv hadj ↦ by
        have hu' : H.connectedComponentMk u ∈ C := by simpa [g] using (heq ▸ hu : u ∈ g C)
        have heqc := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
        exact hv (heq.symm ▸ (by simp [g, ← heqc, hu'] : v ∈ g C))
      simp [hnot]
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun A hA ↦ ?_
    obtain ⟨hA_pow, hcut⟩ := Finset.mem_filter.mp hA
    have hA_sub : A ⊆ H₀.edgeFinset := Finset.mem_powerset.mp hA_pow
    rw [edgeFaultySubgraphPMF_toReal, hK A]
    simp only [hA_sub, hcut, ↓reduceIte]
    have hedge : A.card =
        inducedEdgeCount (subgraphOfEdges H₀ A) S +
          inducedEdgeCount (subgraphOfEdges H₀ A) Sᶜ :=
      (subgraphOfEdges_edgeSet_card H₀ hA_sub).symm.trans hcut.edge_count_add
    rw [hedge, Nat.sub_add_eq]
    ring
  · intro A _ hnot
    rw [edgeFaultySubgraphPMF_toReal, hK A]
    simp only [Finset.mem_filter, Finset.mem_powerset, not_and] at hnot
    by_cases hsub : A ⊆ H₀.edgeFinset <;> simp [hsub, hnot]

/-- Predicate stating that `S` is a single connected component of `H` (`main.tex:1434`). -/
def IsSingleComponent {V : Type*} (H : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ IsCutDisconnected H S ∧ (H.induce (S : Set V)).Connected

/-- Definitional unfolding of `IsSingleComponent`. -/
lemma isSingleComponent_def {V : Type*} (H : SimpleGraph V) (S : Finset V) :
    IsSingleComponent H S ↔
      S.Nonempty ∧ IsCutDisconnected H S ∧ (H.induce (S : Set V)).Connected := by
  unfold IsSingleComponent; rfl

/-- Characterization of `IsSingleComponent`: `S` is a single connected component of `H` if and only
if `S` equals the vertex set of some `c : H.ConnectedComponent`. -/
lemma isSingleComponent_iff_exists_comp {V : Type*} (H : SimpleGraph V) (S : Finset V) :
    IsSingleComponent H S ↔
      ∃ c : H.ConnectedComponent, ∀ v : V, v ∈ S ↔ H.connectedComponentMk v = c := by
  constructor
  · rintro ⟨⟨v₀, hv₀⟩, hcut, hconn⟩
    refine ⟨H.connectedComponentMk v₀, fun v ↦ ⟨fun hv ↦ ?_, fun heq ↦ ?_⟩⟩
    · exact SimpleGraph.ConnectedComponent.eq.mpr
        ((hconn ⟨v, hv⟩ ⟨v₀, hv₀⟩).map (SimpleGraph.Embedding.induce (S : Set V)).toHom)
    · exact hcut.reachable_mem (SimpleGraph.ConnectedComponent.exact heq).symm hv₀
  · rintro ⟨c, hc⟩
    obtain ⟨v₀, hv₀⟩ := c.exists_rep
    have hne : S.Nonempty := ⟨v₀, (hc v₀).mpr hv₀⟩
    have hcut : IsCutDisconnected H S := fun u hu v hv hadj ↦
      hv ((hc v).mpr ((SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
        ((hc u).mp hu)))
    have : Nonempty (S : Set V) := ⟨⟨v₀, (hc v₀).mpr hv₀⟩⟩
    refine ⟨hne, hcut, SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    exact hcut.reachable_induce hu hv
      (SimpleGraph.ConnectedComponent.exact (((hc u).mp hu).trans ((hc v).mp hv).symm))

/-- Generative prior for the single-component random-subgraph model of Arasli--Ulukus
(`arasli2023group`, `main.tex:1434-1435`): sample a spanning subgraph $H_r$ keeping each edge of
$H_0$ independently with probability $r$, then choose one connected component of $H_r$ uniformly at
random and infect all of its vertices. -/
noncomputable def arasliSingleCompPrior {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] (r : ℝ)
    (hr : 0 ≤ r ∧ r ≤ 1) : HypergraphPrior V :=
  (edgeFaultySubgraphPMF H₀ r hr.1 hr.2).bind fun A ↦
    let H := subgraphOfEdges H₀ A
    have hne : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk (Classical.arbitrary V)⟩
    (@uniformFintypePMF H.ConnectedComponent (Fintype.ofFinite _) hne).map
      fun c ↦ @Finset.filter V (fun v : V ↦ H.connectedComponentMk v = c) (Classical.decPred _)
        Finset.univ

/-- Definitional unfolding of `arasliSingleCompPrior`. -/
lemma arasliSingleCompPrior_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] (r : ℝ)
    (hr : 0 ≤ r ∧ r ≤ 1) :
    arasliSingleCompPrior H₀ r hr =
      (edgeFaultySubgraphPMF H₀ r hr.1 hr.2).bind fun A ↦
        let H := subgraphOfEdges H₀ A
        have hne : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk (Classical.arbitrary V)⟩
        (@uniformFintypePMF H.ConnectedComponent (Fintype.ofFinite _) hne).map
          fun c ↦ @Finset.filter V (fun v : V ↦ H.connectedComponentMk v = c)
            (Classical.decPred _) Finset.univ := by
  unfold arasliSingleCompPrior; rfl

/-- Appendix A formula for the Arasli--Ulukus single-component model (`arasli2023group`,
`main.tex:1434-1435`):
$$\mathcal{D}(S) = \sum_{H \in \mathcal{H}_S} \frac{1}{C(H_V)}
  r^{E(H_S) + E(H_{V \setminus S})} (1 - r)^{E(H_V) - E(H_S) - E(H_{V \setminus S})}.$$ -/
theorem appA_arasli2023_formula {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H₀ : SimpleGraph V) [DecidableRel H₀.Adj] (r : ℝ)
    (hr : 0 ≤ r ∧ r ≤ 1) (S : Finset V) :
    (arasliSingleCompPrior H₀ r hr S).toReal =
      ∑ A ∈ @Finset.filter _ (fun A ↦ IsSingleComponent (subgraphOfEdges H₀ A) S)
          (Classical.decPred _) H₀.edgeFinset.powerset,
        (1 / (Nat.card (subgraphOfEdges H₀ A).ConnectedComponent : ℝ)) *
          r ^ (inducedEdgeCount (subgraphOfEdges H₀ A) S +
            inducedEdgeCount (subgraphOfEdges H₀ A) Sᶜ) *
          (1 - r) ^ (H₀.edgeFinset.card - inducedEdgeCount (subgraphOfEdges H₀ A) S -
            inducedEdgeCount (subgraphOfEdges H₀ A) Sᶜ) := by
  classical
  rw [arasliSingleCompPrior_def, pmf_bind_toReal]
  have hK : ∀ A : Finset (Sym2 V),
      (let H := subgraphOfEdges H₀ A
       have hne : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk (Classical.arbitrary V)⟩
       ((@uniformFintypePMF H.ConnectedComponent (Fintype.ofFinite _) hne).map
          (fun c ↦ @Finset.filter V (fun v : V ↦ H.connectedComponentMk v = c)
            (Classical.decPred _) Finset.univ) S).toReal) =
        if IsSingleComponent (subgraphOfEdges H₀ A) S then
          1 / (Nat.card (subgraphOfEdges H₀ A).ConnectedComponent : ℝ)
        else 0 := by
    intro A
    let H := subgraphOfEdges H₀ A
    have hne : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk (Classical.arbitrary V)⟩
    let g : H.ConnectedComponent → Finset V :=
      fun c ↦ @Finset.filter V (fun v : V ↦ H.connectedComponentMk v = c) (Classical.decPred _)
        Finset.univ
    dsimp only
    rw [@pmf_map_toReal H.ConnectedComponent _ (Fintype.ofFinite _) _]
    change (@Finset.sum H.ConnectedComponent ℝ _
        (@Finset.univ _ (Fintype.ofFinite _)) fun c ↦
      if S = g c then
        (@uniformFintypePMF H.ConnectedComponent (Fintype.ofFinite _) hne c).toReal
      else 0) =
      if IsSingleComponent H S then
        1 / (Nat.card H.ConnectedComponent : ℝ)
      else 0
    by_cases hsc : IsSingleComponent H S
    · simp only [hsc, ↓reduceIte]
      obtain ⟨c₀, hc₀⟩ := (isSingleComponent_iff_exists_comp H S).mp hsc
      have hgc₀ : g c₀ = S := by ext v; simp [g, hc₀ v]
      have huniq : ∀ c : H.ConnectedComponent, S = g c → c = c₀ := fun c hc ↦ by
        obtain ⟨v₀, hv₀⟩ := hsc.1
        have h1 : H.connectedComponentMk v₀ = c := by simpa [g] using (hc ▸ hv₀ : v₀ ∈ g c)
        exact h1.symm.trans ((hc₀ v₀).mp hv₀)
      rw [Finset.sum_eq_single c₀]
      · simp only [hgc₀, ↓reduceIte,
          @uniformFintypePMF_toReal H.ConnectedComponent (Fintype.ofFinite _) hne,
          @Nat.card_eq_fintype_card H.ConnectedComponent (Fintype.ofFinite _)]
      · intro c _ hne_c
        have hnot : S ≠ g c := fun heq ↦ hne_c (huniq c heq)
        simp [hnot]
      · intro h; exact (h (@Finset.mem_univ _ (Fintype.ofFinite _) _)).elim
    · simp only [hsc, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hnot : S ≠ g c := fun heq ↦
        hsc ((isSingleComponent_iff_exists_comp H S).mpr ⟨c, fun v ↦ by
          simpa [g] using (show v ∈ S ↔ v ∈ g c by rw [heq])⟩)
      simp [hnot]
  rw [← Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun A hA ↦ ?_
    obtain ⟨hA_pow, hsc⟩ := Finset.mem_filter.mp hA
    have hA_sub : A ⊆ H₀.edgeFinset := Finset.mem_powerset.mp hA_pow
    rw [edgeFaultySubgraphPMF_toReal, hK A]
    simp only [hA_sub, hsc, ↓reduceIte]
    have hedge : A.card =
        inducedEdgeCount (subgraphOfEdges H₀ A) S +
          inducedEdgeCount (subgraphOfEdges H₀ A) Sᶜ :=
      (subgraphOfEdges_edgeSet_card H₀ hA_sub).symm.trans hsc.2.1.edge_count_add
    rw [hedge, Nat.sub_add_eq]
    ring
  · intro A _ hnot
    rw [edgeFaultySubgraphPMF_toReal, hK A]
    simp only [Finset.mem_filter, Finset.mem_powerset, not_and] at hnot
    by_cases hsub : A ⊆ H₀.edgeFinset <;> simp [hsub, hnot]

/-! ### Appendix A: General Stochastic Block Infection Model (`ahn2021adaptive`,
`main.tex:1437-1439`) -/

/-- Number of seeds in `T` belonging to the same community as `v` (`N(v)` in `main.tex:1437`). -/
def sameCommCount {V ι : Type*} [DecidableEq ι] (comm : V → ι) (v : V) (T : Finset V) : ℕ :=
  (T.filter fun w ↦ comm w = comm v).card

/-- Definitional unfolding of `sameCommCount`. -/
lemma sameCommCount_def {V ι : Type*} [DecidableEq ι] (comm : V → ι) (v : V) (T : Finset V) :
    sameCommCount comm v T = (T.filter fun w ↦ comm w = comm v).card := by
  unfold sameCommCount; rfl

private lemma sbim_nonseed_prob_mem_Icc {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1)
    (hq₂ : 0 ≤ q₂ ∧ q₂ ≤ 1) (a b : ℕ) :
    0 ≤ 1 - (1 - q₁) ^ a * (1 - q₂) ^ b ∧ 1 - (1 - q₁) ^ a * (1 - q₂) ^ b ≤ 1 := by
  have h1 : 0 ≤ (1 - q₁) ^ a := pow_nonneg (by linarith [hq₁.2]) a
  have h2 : (1 - q₁) ^ a ≤ 1 := pow_le_one₀ (by linarith [hq₁.2]) (by linarith [hq₁.1])
  have h3 : 0 ≤ (1 - q₂) ^ b := pow_nonneg (by linarith [hq₂.2]) b
  have h4 : (1 - q₂) ^ b ≤ 1 := pow_le_one₀ (by linarith [hq₂.2]) (by linarith [hq₂.1])
  exact ⟨by nlinarith, by nlinarith⟩

/-- General Stochastic Block Infection Model (SBIM) generative prior (`ahn2021adaptive`,
`main.tex:1437-1439`): each node is independently seeded with probability `q`; conditioned on seed
set `T`, every seed `v ∈ T` is infected with probability `1` and each non-seed `v ∉ T` is
independently infected with probability
$1 - (1 - q_1)^{N(v, T)} (1 - q_2)^{|T| - N(v, T)}$. -/
noncomputable def sbimGeneralPrior {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (comm : V → ι) (q q₁ q₂ : ℝ)
    (hq : 0 ≤ q ∧ q ≤ 1) (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1) (hq₂ : 0 ≤ q₂ ∧ q₂ ≤ 1) :
    HypergraphPrior V :=
  (independentPrior (fun _ : V ↦ q) (fun _ ↦ hq)).bind fun T ↦
    independentPrior
      (fun v : V ↦
        if v ∈ T then (1 : ℝ)
        else 1 - (1 - q₁) ^ sameCommCount comm v T *
          (1 - q₂) ^ (T.card - sameCommCount comm v T))
      (fun v ↦ by
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact sbim_nonseed_prob_mem_Icc hq₁ hq₂ _ _)

/-- Definitional unfolding of `sbimGeneralPrior`. -/
lemma sbimGeneralPrior_def {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (comm : V → ι) (q q₁ q₂ : ℝ)
    (hq : 0 ≤ q ∧ q ≤ 1) (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1) (hq₂ : 0 ≤ q₂ ∧ q₂ ≤ 1) :
    sbimGeneralPrior comm q q₁ q₂ hq hq₁ hq₂ =
      (independentPrior (fun _ : V ↦ q) (fun _ ↦ hq)).bind fun T ↦
        independentPrior
          (fun v : V ↦
            if v ∈ T then (1 : ℝ)
            else 1 - (1 - q₁) ^ sameCommCount comm v T *
              (1 - q₂) ^ (T.card - sameCommCount comm v T))
          (fun v ↦ by
            split_ifs
            · exact ⟨zero_le_one, le_rfl⟩
            · exact sbim_nonseed_prob_mem_Icc hq₁ hq₂ _ _) := by
  unfold sbimGeneralPrior; rfl

/-- Exact repaired Appendix A formula for the general SBIM prior (`ahn2021adaptive`,
`main.tex:1437-1439`): for every infected set $S \subseteq V$,
$$\mathcal{D}(S) = \sum_{T \subseteq S} q^{|T|} (1 - q)^{|V| - |T|}
  \prod_{v \in S \setminus T} \bigl[1 - (1 - q_1)^{N(v, T)} (1 - q_2)^{|T| - N(v, T)}\bigr]
  \prod_{v \in V \setminus S} (1 - q_1)^{N(v, T)} (1 - q_2)^{|T| - N(v, T)}.$$ -/
theorem appA_ahn2021_repaired_formula {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (comm : V → ι) (q q₁ q₂ : ℝ)
    (hq : 0 ≤ q ∧ q ≤ 1) (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1) (hq₂ : 0 ≤ q₂ ∧ q₂ ≤ 1)
    (S : Finset V) :
    (sbimGeneralPrior comm q q₁ q₂ hq hq₁ hq₂ S).toReal =
      ∑ T ∈ S.powerset,
        q ^ T.card * (1 - q) ^ (Fintype.card V - T.card) *
          (∏ v ∈ S \ T,
            (1 - (1 - q₁) ^ sameCommCount comm v T *
              (1 - q₂) ^ (T.card - sameCommCount comm v T))) *
          (∏ v ∈ Finset.univ \ S,
            ((1 - q₁) ^ sameCommCount comm v T *
              (1 - q₂) ^ (T.card - sameCommCount comm v T))) := by
  rw [sbimGeneralPrior_def, pmf_bind_toReal]
  let pCond : Finset V → V → ℝ := fun T v ↦
    if v ∈ T then (1 : ℝ)
    else 1 - (1 - q₁) ^ sameCommCount comm v T *
      (1 - q₂) ^ (T.card - sameCommCount comm v T)
  let K : Finset V → HypergraphPrior V := fun T ↦
    independentPrior (pCond T) (fun v ↦ by
      dsimp only [pCond]; split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact sbim_nonseed_prob_mem_Icc hq₁ hq₂ _ _)
  rw [← Finset.sum_subset (Finset.subset_univ S.powerset)]
  · refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hsub : T ⊆ S := Finset.mem_powerset.mp hT
    rw [indepPrior_const_toReal, independentPrior_pmf_formula]
    have huniv : (Finset.univ : Finset V) = (T ∪ (S \ T)) ∪ (Finset.univ \ S) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
      by_cases hvS : v ∈ S
      · by_cases hvT : v ∈ T
        · exact Or.inl (Or.inl hvT)
        · exact Or.inl (Or.inr ⟨hvS, hvT⟩)
      · exact Or.inr hvS
    have hdisj2 : Disjoint (T ∪ (S \ T)) (Finset.univ \ S) := by
      rw [Finset.union_sdiff_of_subset hsub]; exact disjoint_sdiff_self_right
    have hprod : (∏ v : V, if v ∈ S then pCond T v else 1 - pCond T v) =
        (∏ v ∈ T, if v ∈ S then pCond T v else 1 - pCond T v) *
          (∏ v ∈ S \ T, if v ∈ S then pCond T v else 1 - pCond T v) *
          (∏ v ∈ Finset.univ \ S, if v ∈ S then pCond T v else 1 - pCond T v) := by
      conv_lhs => rw [huniv]
      rw [Finset.prod_union hdisj2, Finset.prod_union disjoint_sdiff_self_right]
    have hP1 : ∏ v ∈ T, (if v ∈ S then pCond T v else 1 - pCond T v) = 1 :=
      Finset.prod_eq_one fun v hv ↦ by simp [hsub hv, pCond, hv]
    have hP2 : ∏ v ∈ S \ T, (if v ∈ S then pCond T v else 1 - pCond T v) =
        ∏ v ∈ S \ T, (1 - (1 - q₁) ^ sameCommCount comm v T *
          (1 - q₂) ^ (T.card - sameCommCount comm v T)) :=
      Finset.prod_congr rfl fun v hv ↦ by
        obtain ⟨hvS, hvT⟩ := Finset.mem_sdiff.mp hv; simp [hvS, pCond, hvT]
    have hP3 : ∏ v ∈ Finset.univ \ S, (if v ∈ S then pCond T v else 1 - pCond T v) =
        ∏ v ∈ Finset.univ \ S, ((1 - q₁) ^ sameCommCount comm v T *
          (1 - q₂) ^ (T.card - sameCommCount comm v T)) :=
      Finset.prod_congr rfl fun v hv ↦ by
        have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
        simp [hvS, pCond, show v ∉ T from fun h ↦ hvS (hsub h)]
    change q ^ T.card * (1 - q) ^ (Fintype.card V - T.card) *
        (∏ v : V, if v ∈ S then pCond T v else 1 - pCond T v) = _
    rw [hprod, hP1, one_mul, hP2, hP3]; ring
  · intro T _ hnot
    rw [Finset.mem_powerset, Finset.not_subset] at hnot
    obtain ⟨v₀, hv₀T, hv₀S⟩ := hnot
    have hK0 : (K T S).toReal = 0 := by
      rw [independentPrior_pmf_formula]
      exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀S, pCond, hv₀T])
    change _ * (K T S).toReal = 0
    rw [hK0, mul_zero]

/-- Literal printed Appendix A formula for `ahn2021adaptive` (`main.tex:1439`), with the product
indexed over `T \ S` and omitting the non-infection factor over `V \ S`. -/
noncomputable def ahn2021PrintedFormula {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (comm : V → ι) (q q₁ q₂ : ℝ) (S : Finset V) : ℝ :=
  ∑ T ∈ S.powerset,
    q ^ T.card * (1 - q) ^ (Fintype.card V - T.card) *
      ∏ v ∈ T \ S,
        (1 - (1 - q₁) ^ sameCommCount comm v T *
          (1 - q₂) ^ (T.card - sameCommCount comm v T))

/-- Definitional unfolding of `ahn2021PrintedFormula`. -/
lemma ahn2021PrintedFormula_def {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (comm : V → ι) (q q₁ q₂ : ℝ) (S : Finset V) :
    ahn2021PrintedFormula comm q q₁ q₂ S =
      ∑ T ∈ S.powerset,
        q ^ T.card * (1 - q) ^ (Fintype.card V - T.card) *
          ∏ v ∈ T \ S,
            (1 - (1 - q₁) ^ sameCommCount comm v T *
              (1 - q₂) ^ (T.card - sameCommCount comm v T)) := by
  unfold ahn2021PrintedFormula; rfl

/-- Partially repaired Appendix A formula replacing `T \ S` by `S \ T` while still omitting the
`V \ S` non-infection product. -/
noncomputable def ahn2021NoComplFormula {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (comm : V → ι) (q q₁ q₂ : ℝ) (S : Finset V) : ℝ :=
  ∑ T ∈ S.powerset,
    q ^ T.card * (1 - q) ^ (Fintype.card V - T.card) *
      ∏ v ∈ S \ T,
        (1 - (1 - q₁) ^ sameCommCount comm v T *
          (1 - q₂) ^ (T.card - sameCommCount comm v T))

/-- Definitional unfolding of `ahn2021NoComplFormula`. -/
lemma ahn2021NoComplFormula_def {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (comm : V → ι) (q q₁ q₂ : ℝ) (S : Finset V) :
    ahn2021NoComplFormula comm q q₁ q₂ S =
      ∑ T ∈ S.powerset,
        q ^ T.card * (1 - q) ^ (Fintype.card V - T.card) *
          ∏ v ∈ S \ T,
            (1 - (1 - q₁) ^ sameCommCount comm v T *
              (1 - q₂) ^ (T.card - sameCommCount comm v T)) := by
  unfold ahn2021NoComplFormula; rfl

/-- Case-1 disproof of the literal printed SBIM formula in Appendix A (`main.tex:1439`): on
$V = \mathrm{Fin}\, 2$ with a single community and $q = q_1 = 1/2$, $q_2 = 0$, the true probability
of $S = \{0\}$ is $1/8$, whereas the literal printed formula evaluates to $1/2$ (and sums to
$9/4 \neq 1$ over all $S \subseteq V$), and even replacing $T \setminus S$ by $S \setminus T$
without the $V \setminus S$ non-infection product evaluates to $1/4 \neq 1/8$. -/
theorem appA_ahn2021_printed_formula_counterexample :
    let comm : Fin 2 → Unit := fun _ ↦ ()
    let hq : 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
    let hq₁ : 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
    let hq₂ : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
    let 𝒟 := sbimGeneralPrior comm (1 / 2) (1 / 2) 0 hq hq₁ hq₂
    (𝒟 ({0} : Finset (Fin 2))).toReal = 1 / 8 ∧
    ahn2021PrintedFormula comm (1 / 2) (1 / 2) 0 ({0} : Finset (Fin 2)) = 1 / 2 ∧
    (∑ S : Finset (Fin 2), ahn2021PrintedFormula comm (1 / 2) (1 / 2) 0 S) = 9 / 4 ∧
    ahn2021NoComplFormula comm (1 / 2) (1 / 2) 0 ({0} : Finset (Fin 2)) = 1 / 4 ∧
    ahn2021PrintedFormula comm (1 / 2) (1 / 2) 0 ({0} : Finset (Fin 2)) ≠
      (𝒟 ({0} : Finset (Fin 2))).toReal ∧
    ahn2021NoComplFormula comm (1 / 2) (1 / 2) 0 ({0} : Finset (Fin 2)) ≠
      (𝒟 ({0} : Finset (Fin 2))).toReal := by
  intro comm hq hq₁ hq₂ 𝒟
  have hpow0 : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
  have hdiff0 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have htrue : (𝒟 ({0} : Finset (Fin 2))).toReal = 1 / 8 := by
    rw [appA_ahn2021_repaired_formula, hpow0, Finset.sum_pair (by decide), hdiff0]
    simp [sameCommCount_def, comm]; norm_num
  have hprint_simp : ∀ S : Finset (Fin 2),
      ahn2021PrintedFormula comm (1 / 2) (1 / 2) 0 S = (S.powerset.card : ℝ) / 4 := fun S ↦ by
    rw [ahn2021PrintedFormula_def]
    have hterm : ∀ T ∈ S.powerset,
        (1 / 2 : ℝ) ^ T.card * (1 - 1 / 2) ^ (Fintype.card (Fin 2) - T.card) *
          (∏ v ∈ T \ S, (1 - (1 - 1 / 2) ^ sameCommCount comm v T *
            (1 - 0) ^ (T.card - sameCommCount comm v T))) = 1 / 4 := fun T hT ↦ by
      have hTS : T \ S = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.mem_powerset.mp hT)
      have hcard : T.card ≤ 2 := (Finset.card_le_univ T).trans_eq (Fintype.card_fin 2)
      rw [hTS, Finset.prod_empty, mul_one, Fintype.card_fin]
      interval_cases T.card <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  have hprint0 : ahn2021PrintedFormula comm (1 / 2) (1 / 2) 0 ({0} : Finset (Fin 2)) = 1 / 2 := by
    rw [hprint_simp, show ({0} : Finset (Fin 2)).powerset.card = 2 by decide]; norm_num
  have hprint_sum :
      (∑ S : Finset (Fin 2), ahn2021PrintedFormula comm (1 / 2) (1 / 2) 0 S) = 9 / 4 := by
    simp_rw [hprint_simp]
    rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      show (∅ : Finset (Fin 2)).powerset.card = 1 by decide,
      show ({0} : Finset (Fin 2)).powerset.card = 2 by decide,
      show ({1} : Finset (Fin 2)).powerset.card = 2 by decide,
      show ({0, 1} : Finset (Fin 2)).powerset.card = 4 by decide]
    norm_num
  have hnocompl0 :
      ahn2021NoComplFormula comm (1 / 2) (1 / 2) 0 ({0} : Finset (Fin 2)) = 1 / 4 := by
    rw [ahn2021NoComplFormula_def, hpow0, Finset.sum_pair (by decide)]
    simp [sameCommCount_def, comm]; norm_num
  exact ⟨htrue, hprint0, hprint_sum, hnocompl0, by rw [htrue, hprint0]; norm_num,
    by rw [htrue, hnocompl0]; norm_num⟩

private lemma disjoint_image_prod_mk {m k : ℕ} (F : Fin m → Finset (Fin k))
    {i j : Fin m} (hij : i ≠ j) :
    Disjoint ((F i).image (i, ·)) ((F j).image (j, ·)) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases Finset.mem_image.mp hxi with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp hxj with ⟨_, _, hEq⟩
  exact hij (Prod.mk.inj hEq).1.symm

/-- Explicit probability mass formula for a single SBIM community `sbimSingleCommunityPMF`. -/
lemma sbimSingleCommunityPMF_toReal_formula (k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (S : Finset (Fin k)) :
    (sbimSingleCommunityPMF k p q hp hq S).toReal =
      ∑ T ∈ S.powerset,
        p ^ T.card * (1 - p) ^ (k - T.card) *
          (∏ _v ∈ S \ T, (1 - (1 - q) ^ T.card)) *
          (∏ _v ∈ Finset.univ \ S, (1 - q) ^ T.card) := by
  have heq : sbimSingleCommunityPMF k p q hp hq =
      sbimGeneralPrior (fun _ : Fin k ↦ ()) p q 0 hp hq ⟨le_rfl, zero_le_one⟩ := by
    rw [sbimSingleCommunityPMF_def, sbimGeneralPrior_def]
    congr 1; funext T; congr 1; funext v; simp [sameCommCount_def]
  rw [heq, appA_ahn2021_repaired_formula]
  exact Finset.sum_congr rfl fun T _ ↦ by simp [sameCommCount_def]

/-- Glue a family of per-community subsets `Fin m → Finset (Fin k)` into a subset of
`Fin m × Fin k`. -/
def sbimGlue {m k : ℕ} (f : Fin m → Finset (Fin k)) : Finset (Fin m × Fin k) :=
  Finset.univ.biUnion fun i : Fin m ↦ (f i).image (i, ·)

/-- Extract the `i`-th community slice of a subset of `Fin m × Fin k`. -/
def sbimSlice {m k : ℕ} (A : Finset (Fin m × Fin k)) (i : Fin m) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k ↦ (i, j) ∈ A

/-- Membership characterization for `sbimGlue`. -/
@[simp]
lemma mem_sbimGlue {m k : ℕ} (f : Fin m → Finset (Fin k)) (x : Fin m × Fin k) :
    x ∈ sbimGlue f ↔ x.2 ∈ f x.1 := by
  rcases x with ⟨i, j⟩
  simp [sbimGlue]

/-- Membership characterization for `sbimSlice`. -/
@[simp]
lemma mem_sbimSlice {m k : ℕ} (A : Finset (Fin m × Fin k)) (i : Fin m) (j : Fin k) :
    j ∈ sbimSlice A i ↔ (i, j) ∈ A := by
  simp [sbimSlice]

/-- Gluing the community slices of `A` recovers `A`. -/
lemma sbimGlue_slice {m k : ℕ} (A : Finset (Fin m × Fin k)) :
    sbimGlue (sbimSlice A) = A := by ext ⟨i, j⟩; simp

/-- Slicing a glued family `sbimGlue f` recovers `f`. -/
lemma sbimSlice_glue {m k : ℕ} (f : Fin m → Finset (Fin k)) :
    sbimSlice (sbimGlue f) = f := by funext i; ext j; simp

/-- Cardinality of `sbimGlue f` is the sum of per-community cardinalities. -/
lemma sbimGlue_card {m k : ℕ} (f : Fin m → Finset (Fin k)) :
    (sbimGlue f).card = ∑ i : Fin m, (f i).card := by
  rw [sbimGlue, Finset.card_biUnion (fun i _ j _ hij ↦ disjoint_image_prod_mk _ hij)]
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2

/-- Factorization of `sbimZeroInterPrior` into a product of single-community PMF values. -/
lemma sbimZeroInterPrior_toReal_eq_prod (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (S : Finset (Fin m × Fin k)) :
    (sbimZeroInterPrior m k p q hp hq S).toReal =
      ∏ i : Fin m, (sbimSingleCommunityPMF k p q hp hq (sbimSlice S i)).toReal := by
  rw [sbimZeroInterPrior_def, pmf_map_toReal]
  change (∑ f : Fin m → Finset (Fin k),
      if S = sbimGlue f then (PMF.pi (fun _ : Fin m ↦ sbimSingleCommunityPMF k p q hp hq) f).toReal
      else 0) = _
  rw [Finset.sum_eq_single (sbimSlice S)]
  · rw [sbimGlue_slice S]; simp [PMF.pi_apply, ENNReal.toReal_prod]
  · intro f _ hne
    have hnot : S ≠ sbimGlue f := fun h ↦ hne (by rw [← sbimSlice_glue f, ← h])
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- On `Fin m × Fin k` with community assignment `Prod.fst` and zero inter-community infection
probability `q₂ = 0`, `sbimGeneralPrior` coincides identically with `sbimZeroInterPrior` from
Section 5. -/
theorem sbimGeneralPrior_eq_sbimZeroInterPrior (m k : ℕ) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    sbimGeneralPrior (Prod.fst : Fin m × Fin k → Fin m) p q 0 hp hq ⟨le_rfl, zero_le_one⟩ =
      sbimZeroInterPrior m k p q hp hq := by
  ext S
  have htoReal :
      (sbimGeneralPrior (Prod.fst : Fin m × Fin k → Fin m) p q 0 hp hq
        ⟨le_rfl, zero_le_one⟩ S).toReal =
      (sbimZeroInterPrior m k p q hp hq S).toReal := by
    rw [appA_ahn2021_repaired_formula, sbimZeroInterPrior_toReal_eq_prod]
    simp_rw [sbimSingleCommunityPMF_toReal_formula]
    conv_lhs => rw [← Finset.sum_coe_sort]
    conv_rhs => arg 2; ext i; rw [← Finset.sum_coe_sort]
    rw [Fintype.prod_sum]
    let e : (∀ i : Fin m, (sbimSlice S i).powerset) ≃ S.powerset :=
      { toFun := fun f ↦ ⟨sbimGlue (fun i ↦ (f i).1), Finset.mem_powerset.mpr fun ⟨i, j⟩ hij ↦ by
          simpa using Finset.mem_powerset.mp (f i).2 (by simpa using hij)⟩
        invFun := fun T i ↦ ⟨sbimSlice T.1 i, Finset.mem_powerset.mpr fun j hj ↦ by
          simpa using Finset.mem_powerset.mp T.2 (by simpa using hj)⟩
        left_inv := fun f ↦ by funext i; ext j; simp
        right_inv := fun T ↦ by ext ⟨i, j⟩; simp }
    symm
    refine Fintype.sum_equiv e _ _ fun f ↦ ?_
    let T : Finset (Fin m × Fin k) := sbimGlue (fun i ↦ (f i).1)
    have hcardT : T.card = ∑ i : Fin m, (f i).1.card := sbimGlue_card _
    have hcard_compl : Fintype.card (Fin m × Fin k) - T.card =
        ∑ i : Fin m, (k - (f i).1.card) := by
      have htot : ∑ i : Fin m, ((f i).1.card + (k - (f i).1.card)) =
          Fintype.card (Fin m × Fin k) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ k) fun i _ ↦
          Nat.add_sub_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))]
        simp
      rw [Finset.sum_add_distrib, ← hcardT] at htot; omega
    have hsc : ∀ (i : Fin m) (j : Fin k), sameCommCount Prod.fst (i, j) T = (f i).1.card := by
      intro i j
      rw [sameCommCount_def]
      have hfilt : T.filter (fun w : Fin m × Fin k ↦ w.1 = i) = (f i).1.image (i, ·) := by
        ext ⟨i', j'⟩
        simp only [Finset.mem_filter, Finset.mem_image, T, mem_sbimGlue]
        exact ⟨fun ⟨hmem, rfl⟩ ↦ ⟨j', hmem, rfl⟩,
          fun ⟨b, hb, hEq⟩ ↦ by rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨hb, rfl⟩⟩
      rw [hfilt, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
    have hprod_ST :
        (∏ v ∈ S \ T, (1 - (1 - q) ^ sameCommCount Prod.fst v T *
          (1 - (0 : ℝ)) ^ (T.card - sameCommCount Prod.fst v T))) =
        ∏ i : Fin m, ∏ _j ∈ sbimSlice S i \ (f i).1, (1 - (1 - q) ^ (f i).1.card) := by
      rw [show S \ T = Finset.univ.biUnion fun i : Fin m ↦ (sbimSlice S i \ (f i).1).image (i, ·) by
          ext ⟨i, j⟩; simp [T],
        Finset.prod_biUnion (fun i _ j _ hij ↦
          disjoint_image_prod_mk (fun i ↦ sbimSlice S i \ (f i).1) hij)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [hsc i j]
    have hprod_compl :
        (∏ v ∈ Finset.univ \ S, ((1 - q) ^ sameCommCount Prod.fst v T *
          (1 - (0 : ℝ)) ^ (T.card - sameCommCount Prod.fst v T))) =
        ∏ i : Fin m, ∏ _j ∈ Finset.univ \ sbimSlice S i, (1 - q) ^ (f i).1.card := by
      rw [show (Finset.univ : Finset (Fin m × Fin k)) \ S =
            Finset.univ.biUnion fun i : Fin m ↦ (Finset.univ \ sbimSlice S i).image (i, ·) by
          ext ⟨i, j⟩; simp,
        Finset.prod_biUnion (fun i _ j _ hij ↦
          disjoint_image_prod_mk (fun i ↦ Finset.univ \ sbimSlice S i) hij)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [hsc i j]
    change ∏ i : Fin m, _ =
      p ^ T.card * (1 - p) ^ (Fintype.card (Fin m × Fin k) - T.card) *
        (∏ v ∈ S \ T, (1 - (1 - q) ^ sameCommCount Prod.fst v T *
          (1 - (0 : ℝ)) ^ (T.card - sameCommCount Prod.fst v T))) *
        (∏ v ∈ Finset.univ \ S, ((1 - q) ^ sameCommCount Prod.fst v T *
          (1 - (0 : ℝ)) ^ (T.card - sameCommCount Prod.fst v T)))
    rw [hcard_compl, hprod_ST, hprod_compl, hcardT]
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact (ENNReal.toReal_eq_toReal_iff'
    ((sbimGeneralPrior _ _ _ _ _ _ _).apply_ne_top S)
    ((sbimZeroInterPrior _ _ _ _ _ _).apply_ne_top S)).mp htoReal

end Papers.arxiv_2412_17751
