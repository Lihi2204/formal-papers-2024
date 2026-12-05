module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Bocchi, Massimo Ferri, Patrizio
   Frosini, "A novel approach to graph distinction through GENEOs and permutants",
   arXiv:2406.08045 (v1), https://arxiv.org/abs/2406.08045, DOI:
   https://doi.org/10.1038/s41598-025-90152-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08045.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Graph Setting and Subgraph Permutants

Formalization of the second subsection of Methods in Bocchi, Ferri, and Frosini
(`arXiv:2406.08045v1`), representing simple graphs on a finite vertex set `V` as `{0, 1}`-valued
bounded functions on the edge set `EdgeDomain V` of the complete graph `⊤ : SimpleGraph V`.

## Main declarations

- `EdgeDomain`: edge set of the complete graph on `V`, endowed with discrete topology and
  permutation action of `Equiv.Perm V`.
- `graphAdjacency`, `ofBinaryAdj`, `binaryGraphSpace`, `unitIntervalSpace`: representation of
  simple graphs as binary edge functions and output interval functions.
- `naturalPseudoDist_graphAdjacency_eq_zero_iff`, `naturalPseudoDist_graphAdjacency_eq_one_iff`:
  isomorphism characterization via the natural pseudo-distance (`eqn:natsdist` corollary).
- `subgraphPermutant`: strict Subgraph Permutant `H^φ_Λ` induced by graph embeddings `Λ ↪g Γ`
  (`def:SGP`, `eqn:SGP`).
- `subgraphPermutant_isPermutant`: every Subgraph Permutant is a permutant for the trivial
  homomorphism `G_Γ →* Unit` (`prop:SGN`).
- `normConst`, `subgraphCountInComplete_mul_aut_card`, `subgraphPermutant_card_le`:
  orbit-stabilizer identity `n_Λ * |G_Λ| = descFactorial |V| |W|` and cardinality bound.
- `subgraphGeneo`, `subgraphGeneo_isGeneo`: the subgraph GENEO `F_Λ` (`prop:SGPop`,
  `eqn:SGPop`).
- `literalEdgeMapPermutant_counterexample`: counterexample (`Λ = K_3`, `Γ = K_{2,3}`) showing
  why vertex-inducedness is required in `def:SGP` (`sections/methods.tex:70, 83, 101`).

## Source correspondence

- `def:natdist` corollary (`sections/methods.tex:54-59`)
- `def:SGP`, `eqn:SGP` (`sections/methods.tex:65-72`)
- `prop:SGN` (`sections/methods.tex:74-81`)
- `prop:SGPop`, `eqn:SGPop` (`sections/methods.tex:107-145`)
-/

public section

namespace Papers.arxiv_2406_08045

open BoundedContinuousFunction SimpleGraph

universe u v

section EdgeDomain

/-- The edge set `{{v_i, v_j} ⊂ V | i ≠ j}` of the complete graph on `V`, serving as the
function domain `X` for simple graphs on `V` (`sections/methods.tex:41-42`). -/
abbrev EdgeDomain (V : Type u) : Type u :=
  (⊤ : SimpleGraph V).edgeSet

/-- Discrete topological space structure on `EdgeDomain V`. -/
scoped instance (V : Type u) : TopologicalSpace (EdgeDomain V) := ⊥

scoped instance (V : Type u) : DiscreteTopology (EdgeDomain V) := ⟨rfl⟩

/-- Construct an element of `EdgeDomain V` from two distinct vertices. -/
abbrev mkEdge {V : Type u} (u v : V) (h : u ≠ v) : EdgeDomain V :=
  ⟨s(u, v), by simp [h]⟩

/-- Underlying edge permutation map induced by `σ : Equiv.Perm V` on `EdgeDomain V`. -/
@[expose]
def permSmulEdge {V : Type u} (σ : Equiv.Perm V) (e : EdgeDomain V) : EdgeDomain V :=
  ⟨Sym2.map σ e.1, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeSet, top_adj, Sym2.map_mk, ne_eq] at hs ⊢
      exact fun h ↦ hs (σ.injective h)⟩

/-- Action of vertex permutations `Equiv.Perm V` on `EdgeDomain V` via `Sym2.map`
(`sections/methods.tex:44`). -/
scoped instance {V : Type u} : MulAction (Equiv.Perm V) (EdgeDomain V) where
  smul := permSmulEdge
  one_smul e := Subtype.ext (by
    change Sym2.map (1 : Equiv.Perm V) e.1 = e.1
    simp [Equiv.Perm.coe_one])
  mul_smul σ₁ σ₂ e := Subtype.ext (by
    change Sym2.map (σ₁ * σ₂) e.1 = Sym2.map σ₁ (Sym2.map σ₂ e.1)
    simp [Equiv.Perm.coe_mul, Sym2.map_map])

@[simp]
theorem perm_smul_edge_coe {V : Type u} (σ : Equiv.Perm V) (e : EdgeDomain V) :
    ((σ • e : EdgeDomain V) : Sym2 V) = Sym2.map σ e.1 := rfl

end EdgeDomain

section GraphRepresentation

variable {V : Type u}

/-- The `{0, 1}`-valued adjacency indicator function `φ_Γ : EdgeDomain V →ᵇ ℝ` of a simple
graph `Γ` on `V` (`sections/methods.tex:42`). -/
@[expose]
noncomputable def graphAdjacency (Γ : SimpleGraph V) : EdgeDomain V →ᵇ ℝ :=
  mkOfDiscrete (fun e ↦ @ite _ (e.1 ∈ Γ.edgeSet) (Classical.propDecidable _) (1 : ℝ) 0) 1
    fun e₁ e₂ ↦ by
      split_ifs <;> simp [Real.dist_eq]

@[simp]
theorem graphAdjacency_apply (Γ : SimpleGraph V) (e : EdgeDomain V) :
    graphAdjacency Γ e =
      @ite _ (e.1 ∈ Γ.edgeSet) (Classical.propDecidable _) (1 : ℝ) 0 := rfl

/-- The space `Φ = {φ : X → {0, 1}}` of binary edge functions representing simple graphs on `V`
(`sections/methods.tex:42`). -/
@[expose]
def binaryGraphSpace (V : Type u) : Set (EdgeDomain V →ᵇ ℝ) :=
  {φ | ∀ e : EdgeDomain V, φ e = 0 ∨ φ e = 1}

/-- The output space `Ψ = {ψ : Y → [0, 1]}` of `[0, 1]`-valued edge functions on `W`
(`sections/methods.tex:61`). -/
@[expose]
def unitIntervalSpace (W : Type u) : Set (EdgeDomain W →ᵇ ℝ) :=
  {ψ | ∀ e : EdgeDomain W, ψ e ∈ Set.Icc (0 : ℝ) 1}

theorem graphAdjacency_mem_binaryGraphSpace (Γ : SimpleGraph V) :
    graphAdjacency Γ ∈ binaryGraphSpace V := by
  classical
  intro e
  by_cases h : e.1 ∈ Γ.edgeSet <;> simp [h]

theorem binaryGraphSpace_actionInvariant (V : Type u) :
    IsActionInvariant (Equiv.Perm V) (binaryGraphSpace V) := by
  intro σ φ hφ e
  exact hφ (σ • e)

/-- Recover a simple graph on `V` from a binary edge function `φ : EdgeDomain V →ᵇ ℝ` by declaring
distinct vertices `u ≠ v` adjacent iff `φ ⟨s(u, v), _⟩ = 1`. -/
@[expose]
noncomputable def ofBinaryAdj (φ : EdgeDomain V →ᵇ ℝ) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, φ (mkEdge u v h) = 1
  symm := ⟨fun {u v} ⟨h, hφ⟩ ↦ by
    refine ⟨h.symm, ?_⟩
    have heq : mkEdge v u h.symm = mkEdge u v h := Subtype.ext Sym2.eq_swap
    rwa [heq]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem ofBinaryAdj_adj (φ : EdgeDomain V →ᵇ ℝ) (u v : V) :
    (ofBinaryAdj φ).Adj u v ↔ ∃ h : u ≠ v, φ (mkEdge u v h) = 1 := Iff.rfl

@[simp]
theorem ofBinaryAdj_graphAdjacency (Γ : SimpleGraph V) :
    ofBinaryAdj (graphAdjacency Γ) = Γ := by
  classical
  ext a b
  simp only [ofBinaryAdj_adj, graphAdjacency_apply, mem_edgeSet]
  by_cases hadj : Γ.Adj a b
  · simp [hadj, Γ.ne_of_adj hadj]
  · simp [hadj]

theorem graphAdjacency_ofBinaryAdj {φ : EdgeDomain V →ᵇ ℝ} (hφ : φ ∈ binaryGraphSpace V) :
    graphAdjacency (ofBinaryAdj φ) = φ := by
  classical
  ext e
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using hs
    simp only [graphAdjacency_apply, mem_edgeSet, ofBinaryAdj_adj]
    rcases hφ (mkEdge a b hab) with h0 | h1
    · have hnot : ¬∃ h : a ≠ b, φ (mkEdge a b h) = 1 := by
        rintro ⟨_, h'⟩
        rw [h0] at h'
        norm_num at h'
      simp [h0]
    · simp [h1, hab]

theorem graphAdjacency_injective : Function.Injective (graphAdjacency (V := V)) := by
  intro Γ₁ Γ₂ h
  have h' := congr_arg ofBinaryAdj h
  simpa using h'

/-- The subgroup `G_Γ ≤ Equiv.Perm V` of self-isomorphisms (automorphisms) of `Γ`
(`sections/methods.tex:61`). -/
@[expose]
def graphIsoGroup (Γ : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ a b : V, Γ.Adj (σ a) (σ b) ↔ Γ.Adj a b}
  mul_mem' {σ₁ σ₂} h₁ h₂ a b := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact (h₁ (σ₂ a) (σ₂ b)).trans (h₂ a b)
  one_mem' _ _ := Iff.rfl
  inv_mem' {σ} h a b := by
    have h' := h (σ⁻¹ a) (σ⁻¹ b)
    simpa using h'.symm

@[simp]
theorem mem_graphIsoGroup_iff (Γ : SimpleGraph V) (σ : Equiv.Perm V) :
    σ ∈ graphIsoGroup Γ ↔ ∀ a b : V, Γ.Adj (σ a) (σ b) ↔ Γ.Adj a b := Iff.rfl

/-- Convert an element `σ ∈ graphIsoGroup Γ` to a bundled `SimpleGraph.Iso` `Γ ≃g Γ`. -/
@[expose]
def graphIsoGroupToIso {Γ : SimpleGraph V} (σ : graphIsoGroup Γ) : Γ ≃g Γ where
  toEquiv := σ.1
  map_rel_iff' := σ.2 _ _

/-- Convert a bundled self-isomorphism `e : Γ ≃g Γ` to an element of `graphIsoGroup Γ`. -/
@[expose]
def isoToGraphIsoGroup {Γ : SimpleGraph V} (e : Γ ≃g Γ) : graphIsoGroup Γ :=
  ⟨e.toEquiv, fun _ _ ↦ e.map_rel_iff⟩

/-- Equivalence between `graphIsoGroup Γ` and the automorphism type `Γ ≃g Γ`. -/
def graphIsoGroupEquivIso (Γ : SimpleGraph V) : graphIsoGroup Γ ≃ (Γ ≃g Γ) where
  toFun := graphIsoGroupToIso
  invFun := isoToGraphIsoGroup
  left_inv _ := Subtype.ext rfl
  right_inv _ := RelIso.ext fun _ ↦ rfl

theorem pullbackAction_graphAdjacency_eq_iff (σ : Equiv.Perm V) (Γ₁ Γ₂ : SimpleGraph V) :
    pullbackAction σ (graphAdjacency Γ₁) = graphAdjacency Γ₂ ↔
      ∀ a b : V, Γ₁.Adj (σ a) (σ b) ↔ Γ₂.Adj a b := by
  classical
  constructor
  · intro h a b
    by_cases hab : a = b
    · subst hab
      simp
    · have he := DFunLike.congr_fun h (mkEdge a b hab)
      simp only [pullbackAction_apply, graphAdjacency_apply, perm_smul_edge_coe, Sym2.map_mk,
        mem_edgeSet] at he
      by_cases h1 : Γ₁.Adj (σ a) (σ b) <;> by_cases h2 : Γ₂.Adj a b <;>
        simp [h1, h2] at he ⊢
  · intro hadj
    ext e
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      simp only [pullbackAction_apply, graphAdjacency_apply, perm_smul_edge_coe, Sym2.map_mk,
        mem_edgeSet]
      by_cases h1 : Γ₁.Adj (σ a) (σ b)
      · have h2 : Γ₂.Adj a b := (hadj a b).mp h1
        simp [h1, h2]
      · have h2 : ¬Γ₂.Adj a b := fun h ↦ h1 ((hadj a b).mpr h)
        simp [h1, h2]

theorem graphIsoGroup_stabilizes_adjacency (Γ : SimpleGraph V) (σ : graphIsoGroup Γ) :
    pullbackAction (σ : Equiv.Perm V) (graphAdjacency Γ) = graphAdjacency Γ :=
  (pullbackAction_graphAdjacency_eq_iff (σ : Equiv.Perm V) Γ Γ).mpr σ.2

private lemma norm_sub_graphAdjacency_eq_zero_or_one (Γ₁ Γ₂ : SimpleGraph V)
    (σ : Equiv.Perm V) :
    ‖graphAdjacency Γ₁ - pullbackAction σ (graphAdjacency Γ₂)‖ = 0 ∨
      ‖graphAdjacency Γ₁ - pullbackAction σ (graphAdjacency Γ₂)‖ = 1 := by
  classical
  by_cases heq : graphAdjacency Γ₁ = pullbackAction σ (graphAdjacency Γ₂)
  · left
    rw [heq, sub_self, norm_zero]
  · right
    apply le_antisymm
    · rw [norm_le zero_le_one]
      intro e
      simp only [sub_apply, graphAdjacency_apply, pullbackAction_apply, Real.norm_eq_abs]
      split_ifs <;> norm_num
    · have hex : ∃ e : EdgeDomain V,
          graphAdjacency Γ₁ e ≠ pullbackAction σ (graphAdjacency Γ₂) e := by
        by_contra hall
        push Not at hall
        exact heq (BoundedContinuousFunction.ext hall)
      rcases hex with ⟨e, hne⟩
      have h1 : |(graphAdjacency Γ₁ - pullbackAction σ (graphAdjacency Γ₂)) e| = 1 := by
        simp only [sub_apply, graphAdjacency_apply, pullbackAction_apply] at hne ⊢
        split_ifs at hne ⊢ <;> simp at hne ⊢
      calc
        (1 : ℝ) = |(graphAdjacency Γ₁ - pullbackAction σ (graphAdjacency Γ₂)) e| := h1.symm
        _ ≤ ‖graphAdjacency Γ₁ - pullbackAction σ (graphAdjacency Γ₂)‖ :=
          norm_coe_le_norm (graphAdjacency Γ₁ - pullbackAction σ (graphAdjacency Γ₂)) e

/-- Two graphs `Γ₁, Γ₂` on a finite vertex type `V` are isomorphic if and only if their natural
pseudo-distance with respect to `G = Equiv.Perm V` is `0` (`sections/methods.tex:56`). -/
theorem naturalPseudoDist_graphAdjacency_eq_zero_iff [Finite V] (Γ₁ Γ₂ : SimpleGraph V) :
    naturalPseudoDist (⊤ : Subgroup (Equiv.Perm V)) (graphAdjacency Γ₁) (graphAdjacency Γ₂) = 0 ↔
      Nonempty (Γ₁ ≃g Γ₂) := by
  constructor
  · intro hd
    have hfin : (Set.range fun g : (⊤ : Subgroup (Equiv.Perm V)) ↦
        ‖graphAdjacency Γ₁ - pullbackAction (g : Equiv.Perm V) (graphAdjacency Γ₂)‖).Finite :=
      Set.finite_range _
    have hmem : naturalPseudoDist (⊤ : Subgroup (Equiv.Perm V))
        (graphAdjacency Γ₁) (graphAdjacency Γ₂) ∈
        Set.range fun g : (⊤ : Subgroup (Equiv.Perm V)) ↦
          ‖graphAdjacency Γ₁ - pullbackAction (g : Equiv.Perm V) (graphAdjacency Γ₂)‖ :=
      Set.Nonempty.csInf_mem ⟨_, ⟨1, rfl⟩⟩ hfin
    rw [hd] at hmem
    rcases hmem with ⟨⟨σ, _⟩, hσ⟩
    have heq : graphAdjacency Γ₁ = pullbackAction σ (graphAdjacency Γ₂) :=
      sub_eq_zero.mp (norm_eq_zero.mp hσ)
    have hadj := (pullbackAction_graphAdjacency_eq_iff σ Γ₂ Γ₁).mp heq.symm
    exact ⟨{ toEquiv := σ, map_rel_iff' := hadj _ _ }⟩
  · rintro ⟨iso⟩
    refine le_antisymm ?_ (naturalPseudoDist_nonneg _ _ _)
    let g : (⊤ : Subgroup (Equiv.Perm V)) := ⟨iso.toEquiv, Subgroup.mem_top _⟩
    have hle := naturalPseudoDist_le_norm_sub_action (⊤ : Subgroup (Equiv.Perm V))
      (graphAdjacency Γ₁) (graphAdjacency Γ₂) g
    have heq : pullbackAction iso.toEquiv (graphAdjacency Γ₂) = graphAdjacency Γ₁ :=
      (pullbackAction_graphAdjacency_eq_iff iso.toEquiv Γ₂ Γ₁).mpr fun _ _ ↦ iso.map_rel_iff
    have h0 : ‖graphAdjacency Γ₁ - pullbackAction (g : Equiv.Perm V) (graphAdjacency Γ₂)‖ = 0 := by
      change ‖graphAdjacency Γ₁ - pullbackAction iso.toEquiv (graphAdjacency Γ₂)‖ = 0
      rw [heq, sub_self, norm_zero]
    exact hle.trans_eq h0

/-- Two graphs `Γ₁, Γ₂` on a finite vertex type `V` are non-isomorphic if and only if their
natural pseudo-distance with respect to `G = Equiv.Perm V` is `1` (`sections/methods.tex:57`). -/
theorem naturalPseudoDist_graphAdjacency_eq_one_iff [Finite V] (Γ₁ Γ₂ : SimpleGraph V) :
    naturalPseudoDist (⊤ : Subgroup (Equiv.Perm V)) (graphAdjacency Γ₁) (graphAdjacency Γ₂) = 1 ↔
      IsEmpty (Γ₁ ≃g Γ₂) := by
  constructor
  · intro hd
    by_contra hne
    rw [not_isEmpty_iff] at hne
    have h0 := (naturalPseudoDist_graphAdjacency_eq_zero_iff Γ₁ Γ₂).mpr hne
    linarith
  · intro hemp
    apply le_antisymm
    · have hle := naturalPseudoDist_le_norm_sub (⊤ : Subgroup (Equiv.Perm V))
        (graphAdjacency Γ₁) (graphAdjacency Γ₂)
      rcases norm_sub_graphAdjacency_eq_zero_or_one Γ₁ Γ₂ 1 with h0 | h1
      · exfalso
        simp only [pullbackAction_one] at h0
        have hd0 : naturalPseudoDist (⊤ : Subgroup (Equiv.Perm V))
            (graphAdjacency Γ₁) (graphAdjacency Γ₂) = 0 :=
          le_antisymm (hle.trans_eq h0) (naturalPseudoDist_nonneg _ _ _)
        exact hemp.false ((naturalPseudoDist_graphAdjacency_eq_zero_iff Γ₁ Γ₂).mp hd0).some
      · simp only [pullbackAction_one] at h1
        exact hle.trans_eq h1
    · refine le_csInf ⟨_, ⟨1, rfl⟩⟩ ?_
      rintro _ ⟨⟨σ, _⟩, rfl⟩
      rcases norm_sub_graphAdjacency_eq_zero_or_one Γ₁ Γ₂ σ with h0 | h1
      · exfalso
        have heq : graphAdjacency Γ₁ = pullbackAction σ (graphAdjacency Γ₂) :=
          sub_eq_zero.mp (norm_eq_zero.mp h0)
        have hadj := (pullbackAction_graphAdjacency_eq_iff σ Γ₂ Γ₁).mp heq.symm
        exact hemp.false { toEquiv := σ, map_rel_iff' := hadj _ _ }
      · exact h1.ge

end GraphRepresentation

section SubgraphPermutants

variable {W : Type u} {V : Type v}

/-- The edge map `EdgeDomain W → EdgeDomain V` induced by a strict (induced-subgraph) graph
embedding `ι : Λ ↪g Γ` (`sections/methods.tex:70, 83`). -/
@[expose]
def embToEdgeMap {Λ : SimpleGraph W} {Γ : SimpleGraph V} (ι : Λ ↪g Γ) :
    EdgeDomain W → EdgeDomain V :=
  fun e ↦ ⟨Sym2.map ι e.1, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeSet, top_adj, Sym2.map_mk, ne_eq] at hs ⊢
      exact fun h ↦ hs (ι.injective h)⟩

@[simp]
theorem embToEdgeMap_apply_coe {Λ : SimpleGraph W} {Γ : SimpleGraph V} (ι : Λ ↪g Γ)
    (e : EdgeDomain W) :
    ((embToEdgeMap ι e : EdgeDomain V) : Sym2 V) = Sym2.map ι e.1 := rfl

theorem embToEdgeMap_injective_on_edges {Λ : SimpleGraph W} {Γ : SimpleGraph V} (ι : Λ ↪g Γ) :
    Function.Injective (embToEdgeMap ι) := by
  intro e₁ e₂ h
  apply Subtype.ext
  have h' : Sym2.map ι e₁.1 = Sym2.map ι e₂.1 := congr_arg Subtype.val h
  exact Sym2.map.injective ι.injective h'

theorem embToEdgeMap_preserves_adjacency {Λ : SimpleGraph W} {Γ : SimpleGraph V} (ι : Λ ↪g Γ)
    (e : EdgeDomain W) :
    graphAdjacency Γ (embToEdgeMap ι e) = 1 ↔ graphAdjacency Λ e = 1 := by
  classical
  simp only [graphAdjacency_apply, embToEdgeMap_apply_coe]
  by_cases h : e.1 ∈ Λ.edgeSet
  · have h' : Sym2.map ι e.1 ∈ Γ.edgeSet := ι.map_mem_edgeSet_iff.mpr h
    simp [h, h']
  · have h' : Sym2.map ι e.1 ∉ Γ.edgeSet := fun hm ↦ h (ι.map_mem_edgeSet_iff.mp hm)
    simp [h, h']

/-- The Subgraph Permutant `H^φ_Λ` associated with searching for `Λ` as an induced subgraph of
`Γ` (`def:SGP`, `eqn:SGP`, `sections/methods.tex:65-72, 83`). -/
noncomputable def subgraphPermutant [Fintype W] [Fintype V]
    (Λ : SimpleGraph W) (Γ : SimpleGraph V) :
    Finset (EdgeDomain W → EdgeDomain V) := by
  classical
  exact Finset.univ.image (embToEdgeMap (Λ := Λ) (Γ := Γ))

theorem mem_subgraphPermutant_iff [Fintype W] [Fintype V]
    {Λ : SimpleGraph W} {Γ : SimpleGraph V}
    {h : EdgeDomain W → EdgeDomain V} :
    h ∈ subgraphPermutant Λ Γ ↔ ∃ ι : Λ ↪g Γ, embToEdgeMap ι = h := by
  classical
  simp [subgraphPermutant]

/-- Every element of `subgraphPermutant Λ Γ` is injective and preserves both edges (`1`) and
non-edges (`0`) from `Λ` to `Γ` (`def:SGP`, `eqn:SGP`). -/
theorem mem_subgraphPermutant_strict [Fintype W] [Fintype V]
    {Λ : SimpleGraph W} {Γ : SimpleGraph V}
    {h : EdgeDomain W → EdgeDomain V} (hh : h ∈ subgraphPermutant Λ Γ) :
    Function.Injective h ∧
      ∀ e : EdgeDomain W, graphAdjacency Γ (h e) = 1 ↔ graphAdjacency Λ e = 1 := by
  rcases mem_subgraphPermutant_iff.mp hh with ⟨ι, rfl⟩
  exact ⟨embToEdgeMap_injective_on_edges ι, embToEdgeMap_preserves_adjacency ι⟩

/-- Every Subgraph Permutant `H^φ_Λ` is a permutant for the trivial homomorphism
`1 : graphIsoGroup Γ →* Unit` (`prop:SGN`, `sections/methods.tex:74-81`). -/
theorem subgraphPermutant_isPermutant [Fintype W] [Fintype V]
    (Λ : SimpleGraph W) (Γ : SimpleGraph V) :
    IsPermutant (1 : graphIsoGroup Γ →* Unit) (subgraphPermutant Λ Γ) := by
  intro σ h hh
  rcases mem_subgraphPermutant_iff.mp hh with ⟨ι, rfl⟩
  rw [mem_subgraphPermutant_iff]
  let σEmb : Γ ↪g Γ := (graphIsoGroupToIso σ).toEmbedding
  refine ⟨ι.trans σEmb, ?_⟩
  funext e
  apply Subtype.ext
  rcases e with ⟨s, _⟩
  induction s using Sym2.ind
  rfl

/-- Conjugation by `σ : Equiv.Perm V` gives a bijection between `subgraphPermutant Λ (Γ.comap σ)`
and `subgraphPermutant Λ Γ` (`sections/methods.tex:120`). -/
theorem subgraphPermutant_comap_card [Fintype W] [Fintype V]
    (Λ : SimpleGraph W) (Γ : SimpleGraph V) (σ : Equiv.Perm V) :
    (subgraphPermutant Λ (Γ.comap σ)).card = (subgraphPermutant Λ Γ).card := by
  refine Finset.card_bij (fun h _ ↦ fun e ↦ σ • h e) ?_ ?_ ?_
  · intro h hh
    rcases mem_subgraphPermutant_iff.mp hh with ⟨ι, rfl⟩
    rw [mem_subgraphPermutant_iff]
    refine ⟨ι.trans (SimpleGraph.Embedding.comap σ.toEmbedding Γ), ?_⟩
    funext e
    apply Subtype.ext
    rcases e with ⟨s, _⟩
    induction s using Sym2.ind
    rfl
  · intro h₁ _ h₂ _ heq
    funext e
    have he := congr_fun heq e
    exact MulAction.injective σ he
  · intro h' hh'
    rcases mem_subgraphPermutant_iff.mp hh' with ⟨ι', rfl⟩
    let σInvEmb : Γ ↪g Γ.comap σ :=
      { toEmbedding := σ⁻¹.toEmbedding
        map_rel_iff' := by
          intro a b
          simp }
    refine ⟨embToEdgeMap (ι'.trans σInvEmb), ?_, ?_⟩
    · rw [mem_subgraphPermutant_iff]
      exact ⟨ι'.trans σInvEmb, rfl⟩
    · funext e
      apply Subtype.ext
      rcases e with ⟨s, _⟩
      induction s using Sym2.ind
      simp [embToEdgeMap, σInvEmb]

/-- The normalizing constant `Ĉ = n_Λ |G_Λ| = |V|! / (|V| - |W|)!`
(`sections/methods.tex:114, 145`). -/
def normConst (W : Type u) (V : Type v) [Fintype W] [Fintype V] : ℝ :=
  (Nat.descFactorial (Fintype.card V) (Fintype.card W) : ℝ)

theorem normConst_pos [Fintype W] [Fintype V] (hWV : Fintype.card W ≤ Fintype.card V) :
    0 < normConst W V := by
  rw [normConst, Nat.cast_pos]
  exact Nat.descFactorial_pos.mpr hWV

/-- The set of (not necessarily induced) subgraphs of the complete graph on `V` isomorphic to `Λ`,
represented by pairs `(vertexSet, edgeSet)` (`sections/methods.tex:114`). -/
noncomputable def subgraphImagesInComplete [Fintype W]
    (Λ : SimpleGraph W) (V : Type v) [Fintype V] :
    Finset (Finset V × Finset (Sym2 V)) := by
  classical
  exact (Finset.univ : Finset (W ↪ V)).image fun ι : W ↪ V ↦
    (Finset.univ.image ι, Λ.edgeFinset.image (Sym2.map ι))

/-- The number `n_Λ` of occurrences of `Λ` as a subgraph of the complete graph on `V`
(`sections/methods.tex:114`). -/
noncomputable def subgraphCountInComplete [Fintype W]
    (Λ : SimpleGraph W) (V : Type v) [Fintype V] : ℕ :=
  (subgraphImagesInComplete Λ V).card

/-- Orbit-Stabilizer identity `n_Λ * |G_Λ| = descFactorial |V| |W|`, proving that
`Ĉ = n_Λ |G_Λ| = N! / (N - k)!` (`sections/methods.tex:114, 145`). -/
theorem subgraphCountInComplete_mul_aut_card [Fintype W]
    (Λ : SimpleGraph W) (V : Type v) [Fintype V] :
    subgraphCountInComplete Λ V * Nat.card (Λ ≃g Λ) =
      Nat.descFactorial (Fintype.card V) (Fintype.card W) := by
  classical
  have : Finite (Λ ≃g Λ) :=
    Finite.of_injective (fun e : Λ ≃g Λ ↦ e.toEquiv) fun _ _ h ↦
      RelIso.ext fun x ↦ DFunLike.congr_fun h x
  let _ : Fintype (Λ ≃g Λ) := Fintype.ofFinite (Λ ≃g Λ)
  rw [Nat.card_eq_fintype_card, ← Fintype.card_embedding_eq, subgraphCountInComplete,
    subgraphImagesInComplete]
  have hfiber : ∀ p ∈ (Finset.univ : Finset (W ↪ V)).image (fun ι : W ↪ V ↦
      (Finset.univ.image ι, Λ.edgeFinset.image (Sym2.map ι))),
      ((Finset.univ : Finset (W ↪ V)).filter fun ι : W ↪ V ↦
        (Finset.univ.image ι, Λ.edgeFinset.image (Sym2.map ι)) = p).card =
        Fintype.card (Λ ≃g Λ) := by
    rintro p hp
    rcases Finset.mem_image.mp hp with ⟨ι₀, _, rfl⟩
    refine Finset.card_bij (fun ι hι ↦ ?_) ?_ ?_ ?_
    · have hp' : (Finset.univ.image ι, Λ.edgeFinset.image (Sym2.map ι)) =
          (Finset.univ.image ι₀, Λ.edgeFinset.image (Sym2.map ι₀)) :=
        (Finset.mem_filter.mp hι).2
      have hv : Finset.univ.image ι = Finset.univ.image ι₀ := congr_arg Prod.fst hp'
      have he : Λ.edgeFinset.image (Sym2.map ι) = Λ.edgeFinset.image (Sym2.map ι₀) :=
        congr_arg Prod.snd hp'
      have hsurj : ∀ w : W, ∃ u : W, ι₀ u = ι w := by
        intro w
        have hw : ι w ∈ Finset.univ.image ι₀ :=
          hv ▸ Finset.mem_image_of_mem ι (Finset.mem_univ w)
        rcases Finset.mem_image.mp hw with ⟨u, _, hu⟩
        exact ⟨u, hu⟩
      let f : W → W := fun w ↦ Classical.choose (hsurj w)
      have hf_spec : ∀ w : W, ι₀ (f w) = ι w := fun w ↦ Classical.choose_spec (hsurj w)
      have hf_inj : Function.Injective f := by
        intro w₁ w₂ h
        have h' : ι₀ (f w₁) = ι₀ (f w₂) := congr_arg ι₀ h
        rw [hf_spec, hf_spec] at h'
        exact ι.injective h'
      let σ : Equiv.Perm W := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, rfl⟩)
      exact
        { toEquiv := σ
          map_rel_iff' := by
            intro a b
            by_cases hab : a = b
            · subst hab
              simp
            · have hmem : s(a, b) ∈ Λ.edgeFinset ↔ s(σ a, σ b) ∈ Λ.edgeFinset := by
                have h1 : Sym2.map ι s(a, b) ∈ Λ.edgeFinset.image (Sym2.map ι) ↔
                    s(a, b) ∈ Λ.edgeFinset := by
                  simp only [Finset.mem_image]
                  exact ⟨fun ⟨s', hs', heq'⟩ ↦ (Sym2.map.injective ι.injective heq') ▸ hs',
                    fun h ↦ ⟨s(a, b), h, rfl⟩⟩
                have h2 : Sym2.map ι₀ s(σ a, σ b) ∈ Λ.edgeFinset.image (Sym2.map ι₀) ↔
                    s(σ a, σ b) ∈ Λ.edgeFinset := by
                  simp only [Finset.mem_image]
                  exact ⟨fun ⟨s', hs', heq'⟩ ↦ (Sym2.map.injective ι₀.injective heq') ▸ hs',
                    fun h ↦ ⟨s(σ a, σ b), h, rfl⟩⟩
                have hpair : Sym2.map ι₀ s(σ a, σ b) = Sym2.map ι s(a, b) := by
                  simp only [Sym2.map_mk]
                  change s(ι₀ (f a), ι₀ (f b)) = s(ι a, ι b)
                  rw [hf_spec, hf_spec]
                rw [← h2, hpair, ← he, h1]
              simpa [mem_edgeFinset] using hmem.symm }
    · intro _ _
      exact Finset.mem_univ _
    · intro ι₁ hι₁ ι₂ hι₂ heq
      have hp₁ := (Finset.mem_filter.mp hι₁).2
      have hp₂ := (Finset.mem_filter.mp hι₂).2
      have hsurj₁ : ∀ w : W, ∃ u : W, ι₀ u = ι₁ w := fun w ↦ by
        have hv : Finset.univ.image ι₁ = Finset.univ.image ι₀ := congr_arg Prod.fst hp₁
        have hw : ι₁ w ∈ Finset.univ.image ι₀ :=
          hv ▸ Finset.mem_image_of_mem ι₁ (Finset.mem_univ w)
        rcases Finset.mem_image.mp hw with ⟨u, _, hu⟩
        exact ⟨u, hu⟩
      have hsurj₂ : ∀ w : W, ∃ u : W, ι₀ u = ι₂ w := fun w ↦ by
        have hv : Finset.univ.image ι₂ = Finset.univ.image ι₀ := congr_arg Prod.fst hp₂
        have hw : ι₂ w ∈ Finset.univ.image ι₀ :=
          hv ▸ Finset.mem_image_of_mem ι₂ (Finset.mem_univ w)
        rcases Finset.mem_image.mp hw with ⟨u, _, hu⟩
        exact ⟨u, hu⟩
      ext w
      have h1 : ι₀ (Classical.choose (hsurj₁ w)) = ι₁ w := Classical.choose_spec (hsurj₁ w)
      have h2 : ι₀ (Classical.choose (hsurj₂ w)) = ι₂ w := Classical.choose_spec (hsurj₂ w)
      have hσ : Classical.choose (hsurj₁ w) = Classical.choose (hsurj₂ w) :=
        DFunLike.congr_fun heq w
      rw [← h1, ← h2, hσ]
    · intro σ _
      let ι : W ↪ V := Function.Embedding.trans σ.toEquiv.toEmbedding ι₀
      refine ⟨ι, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
        · ext v
          simp only [Finset.mem_image, Finset.mem_univ, true_and, ι, Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding]
          exact ⟨fun ⟨w, hw⟩ ↦ ⟨σ w, hw⟩, fun ⟨u, hu⟩ ↦ ⟨σ.symm u, by simpa using hu⟩⟩
        · ext e
          simp only [Finset.mem_image, mem_edgeFinset, ι, Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨s, hs, rfl⟩
            exact ⟨Sym2.map σ s, σ.map_mem_edgeSet_iff.mpr hs, by simp [Sym2.map_map]⟩
          · rintro ⟨s, hs, rfl⟩
            refine ⟨Sym2.map σ.symm s, σ.symm.map_mem_edgeSet_iff.mpr hs, ?_⟩
            simp [Sym2.map_map]
      · ext w
        apply ι₀.injective
        simp [ι]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun ι : W ↪ V ↦ (Finset.univ.image ι, Λ.edgeFinset.image (Sym2.map ι)))
    (s := Finset.univ)
    (t := subgraphImagesInComplete Λ V)
    fun ι _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ ι)
  rw [Finset.card_univ, subgraphImagesInComplete] at hsum
  convert hsum.symm using 2
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- The cardinality of any Subgraph Permutant `H^φ_Λ` is bounded above by
`Ĉ = descFactorial |V| |W|` (`sections/methods.tex:133-136, 145`). -/
theorem subgraphPermutant_card_le [Fintype W] [Fintype V]
    (Λ : SimpleGraph W) (Γ : SimpleGraph V) :
    (subgraphPermutant Λ Γ).card ≤ Nat.descFactorial (Fintype.card V) (Fintype.card W) := by
  classical
  calc
    (subgraphPermutant Λ Γ).card ≤ (Finset.univ : Finset (Λ ↪g Γ)).card :=
      Finset.card_image_le
    _ = Fintype.card (Λ ↪g Γ) := Finset.card_univ
    _ ≤ Fintype.card (W ↪ V) :=
      Fintype.card_le_of_injective (fun ι : Λ ↪g Γ ↦ ι.toEmbedding) fun _ _ h ↦
        RelEmbedding.ext fun x ↦ DFunLike.congr_fun h x
    _ = Nat.descFactorial (Fintype.card V) (Fintype.card W) := Fintype.card_embedding_eq

/-- For `|W| ≥ 3`, `embToEdgeMap` is injective, so `|H^φ_Λ| = |Λ ↪g Γ|`
(`sections/methods.tex:101`). -/
theorem embToEdgeMap_injective [Fintype W] {Λ : SimpleGraph W} {Γ : SimpleGraph V}
    (hW : 3 ≤ Fintype.card W) :
    Function.Injective (embToEdgeMap (Λ := Λ) (Γ := Γ)) := by
  classical
  intro ι₁ ι₂ heq
  ext w
  have hex : ∃ u v : W, u ≠ w ∧ v ≠ w ∧ u ≠ v := by
    have hcard : 1 < (Finset.univ.erase w : Finset W).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
      omega
    rcases Finset.one_lt_card.mp hcard with ⟨u, hu, v, hv, huv⟩
    rw [Finset.mem_erase] at hu hv
    exact ⟨u, v, hu.1, hv.1, huv⟩
  rcases hex with ⟨u, v, huw, hvw, huv⟩
  have h1 : s(ι₁ w, ι₁ u) = s(ι₂ w, ι₂ u) := by
    have h := congr_arg Subtype.val (congr_fun heq (mkEdge w u huw.symm))
    simpa [embToEdgeMap, Sym2.map_mk] using h
  have h2 : s(ι₁ w, ι₁ v) = s(ι₂ w, ι₂ v) := by
    have h := congr_arg Subtype.val (congr_fun heq (mkEdge w v hvw.symm))
    simpa [embToEdgeMap, Sym2.map_mk] using h
  rcases Sym2.eq_iff.mp h1 with ⟨h1', _⟩ | ⟨h1', _⟩
  · exact h1'
  · rcases Sym2.eq_iff.mp h2 with ⟨h2', _⟩ | ⟨h2', _⟩
    · exact h2'
    · exact absurd (ι₂.injective (h1'.symm.trans h2')) huv

theorem subgraphPermutant_card_eq_emb [Fintype W] [Fintype V]
    (Λ : SimpleGraph W) (Γ : SimpleGraph V) (hW : 3 ≤ Fintype.card W) :
    (subgraphPermutant Λ Γ).card = Nat.card (Λ ↪g Γ) := by
  classical
  rw [Nat.card_eq_fintype_card, subgraphPermutant,
    Finset.card_image_of_injective _ (embToEdgeMap_injective hW), Finset.card_univ]

/-- The subgraph operator `F_Λ(φ) = (1 / Ĉ) ∑_{h ∈ H^φ_Λ} φ ∘ h` (`eqn:SGPop`), instantiated
on `φ : EdgeDomain V →ᵇ ℝ` via `Γ = ofBinaryAdj φ`. -/
noncomputable def subgraphGeneo [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (φ : EdgeDomain V →ᵇ ℝ) : EdgeDomain W →ᵇ ℝ :=
  permutantOperator (subgraphPermutant Λ (ofBinaryAdj φ)) (normConst W V) φ

/-- Variant of `subgraphGeneo` normalized by an arbitrary upper bound `C ≥ descFactorial |V| |W|`
(`sections/methods.tex:145`). -/
noncomputable def subgraphGeneoWithConst [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (C : ℝ) (φ : EdgeDomain V →ᵇ ℝ) : EdgeDomain W →ᵇ ℝ :=
  permutantOperator (subgraphPermutant Λ (ofBinaryAdj φ)) C φ

theorem subgraphGeneoWithConst_apply [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (C : ℝ) {φ : EdgeDomain V →ᵇ ℝ} (hφ : φ ∈ binaryGraphSpace V) (e : EdgeDomain W) :
    subgraphGeneoWithConst Λ V C φ e =
      @ite _ (e.1 ∈ Λ.edgeSet) (Classical.propDecidable _)
        (((subgraphPermutant Λ (ofBinaryAdj φ)).card : ℝ) / C) 0 := by
  classical
  rw [subgraphGeneoWithConst, permutantOperator_apply]
  have hadj_eq : graphAdjacency (ofBinaryAdj φ) = φ := graphAdjacency_ofBinaryAdj hφ
  have hterm : ∀ h ∈ subgraphPermutant Λ (ofBinaryAdj φ),
      φ (h e) = if e.1 ∈ Λ.edgeSet then (1 : ℝ) else 0 := by
    intro h hh
    rcases mem_subgraphPermutant_strict hh with ⟨_, hpres⟩
    rw [← hadj_eq]
    have hiff := hpres e
    simp only [graphAdjacency_apply] at hiff ⊢
    by_cases he : e.1 ∈ Λ.edgeSet
    · have h1 : @ite _ ((h e).1 ∈ (ofBinaryAdj φ).edgeSet) (Classical.propDecidable _) (1 : ℝ) 0 =
          1 := hiff.mpr (by simp [he])
      simp only [he, ↓reduceIte]
      convert h1
    · have h0 : @ite _ ((h e).1 ∈ (ofBinaryAdj φ).edgeSet) (Classical.propDecidable _) (1 : ℝ) 0 ≠
          1 := by
        intro h1
        exact he (by simpa using hiff.mp h1)
      simp only [he, ↓reduceIte]
      split_ifs at h0 ⊢
      · exact absurd rfl h0
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  by_cases he : e.1 ∈ Λ.edgeSet <;> simp [he, div_eq_mul_inv, mul_comm]

theorem subgraphGeneo_apply [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    {φ : EdgeDomain V →ᵇ ℝ} (hφ : φ ∈ binaryGraphSpace V) (e : EdgeDomain W) :
    subgraphGeneo Λ V φ e =
      @ite _ (e.1 ∈ Λ.edgeSet) (Classical.propDecidable _)
        (((subgraphPermutant Λ (ofBinaryAdj φ)).card : ℝ) / normConst W V) 0 :=
  subgraphGeneoWithConst_apply Λ V (normConst W V) hφ e

private lemma ofBinaryAdj_pullbackAction {φ : EdgeDomain V →ᵇ ℝ} (σ : Equiv.Perm V) :
    ofBinaryAdj (pullbackAction σ φ) = (ofBinaryAdj φ).comap σ.toEmbedding := by
  ext a b
  simp only [ofBinaryAdj_adj, pullbackAction_apply, comap_adj, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hab, h1⟩
    have hσab : σ a ≠ σ b := σ.injective.ne hab
    refine ⟨hσab, ?_⟩
    have heq : (σ • mkEdge a b hab : EdgeDomain V) = mkEdge (σ a) (σ b) hσab :=
      Subtype.ext rfl
    rwa [← heq]
  · rintro ⟨hσab, h1⟩
    have hab : a ≠ b := fun h ↦ hσab (congr_arg σ h)
    refine ⟨hab, ?_⟩
    have heq : (σ • mkEdge a b hab : EdgeDomain V) = mkEdge (σ a) (σ b) hσab :=
      Subtype.ext rfl
    rwa [heq]

private lemma norm_sub_binaryGraphSpace_eq_one_of_ne
    {φ₁ φ₂ : EdgeDomain V →ᵇ ℝ} (hφ₁ : φ₁ ∈ binaryGraphSpace V) (hφ₂ : φ₂ ∈ binaryGraphSpace V)
    (hne : φ₁ ≠ φ₂) :
    ‖φ₁ - φ₂‖ = 1 := by
  apply le_antisymm
  · rw [norm_le zero_le_one]
    intro e
    simp only [sub_apply, Real.norm_eq_abs]
    rcases hφ₁ e with h1 | h1 <;> rcases hφ₂ e with h2 | h2 <;> simp [h1, h2]
  · have hex : ∃ e : EdgeDomain V, φ₁ e ≠ φ₂ e := by
      by_contra hall
      push Not at hall
      exact hne (BoundedContinuousFunction.ext hall)
    rcases hex with ⟨e, he⟩
    have h1 : |(φ₁ - φ₂) e| = 1 := by
      simp only [sub_apply]
      rcases hφ₁ e with h1 | h1 <;> rcases hφ₂ e with h2 | h2 <;> simp [h1, h2] at he ⊢
    calc
      (1 : ℝ) = |(φ₁ - φ₂) e| := h1.symm
      _ ≤ ‖φ₁ - φ₂‖ := norm_coe_le_norm (φ₁ - φ₂) e

/-- For any `C ≥ descFactorial |V| |W|` with `|W| ≤ |V|`, `subgraphGeneoWithConst Λ V C` is a
GENEO from `(binaryGraphSpace V, Equiv.Perm V)` to `(unitIntervalSpace W, Unit)` with respect to
the trivial homomorphism `1 : Equiv.Perm V →* Unit` (`prop:SGPop`, `sections/methods.tex:145`). -/
theorem subgraphGeneoWithConst_isGeneo [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (hWV : Fintype.card W ≤ Fintype.card V) {C : ℝ}
    (hC : (Nat.descFactorial (Fintype.card V) (Fintype.card W) : ℝ) ≤ C) :
    IsGeneo (binaryGraphSpace V) (unitIntervalSpace W)
      (1 : Equiv.Perm V →* Unit) (subgraphGeneoWithConst Λ V C) where
  maps_to φ hφ e := by
    classical
    have hC_pos : 0 < C := lt_of_lt_of_le
      (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hWV)) hC
    rw [subgraphGeneoWithConst_apply Λ V C hφ e]
    split_ifs with he
    · refine ⟨div_nonneg (Nat.cast_nonneg _) hC_pos.le, ?_⟩
      rw [div_le_one hC_pos]
      exact (Nat.cast_le.mpr (subgraphPermutant_card_le Λ (ofBinaryAdj φ))).trans hC
    · exact ⟨le_rfl, zero_le_one⟩
  equivariant σ φ hφ := by
    ext e
    have hσφ : pullbackAction σ φ ∈ binaryGraphSpace V :=
      binaryGraphSpace_actionInvariant V σ φ hφ
    simp only [pullbackAction_apply]
    rw [subgraphGeneoWithConst_apply Λ V C hσφ e,
      subgraphGeneoWithConst_apply Λ V C hφ ((1 : Equiv.Perm V →* Unit) σ • e)]
    simp [ofBinaryAdj_pullbackAction σ, subgraphPermutant_comap_card]
  nonexpansive φ₁ hφ₁ φ₂ hφ₂ := by
    classical
    by_cases heq : φ₁ = φ₂
    · subst heq
      simp
    · have hnorm : ‖φ₁ - φ₂‖ = 1 := norm_sub_binaryGraphSpace_eq_one_of_ne hφ₁ hφ₂ heq
      rw [hnorm, norm_le zero_le_one]
      intro e
      have hC_pos : 0 < C := lt_of_lt_of_le
        (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hWV)) hC
      simp only [sub_apply, Real.norm_eq_abs]
      rw [subgraphGeneoWithConst_apply Λ V C hφ₁ e, subgraphGeneoWithConst_apply Λ V C hφ₂ e]
      split_ifs with he
      · have h0_1 : (0 : ℝ) ≤ ((subgraphPermutant Λ (ofBinaryAdj φ₁)).card : ℝ) / C :=
          div_nonneg (Nat.cast_nonneg _) hC_pos.le
        have h1_1 : ((subgraphPermutant Λ (ofBinaryAdj φ₁)).card : ℝ) / C ≤ 1 :=
          (div_le_one hC_pos).mpr
            ((Nat.cast_le.mpr (subgraphPermutant_card_le Λ (ofBinaryAdj φ₁))).trans hC)
        have h0_2 : (0 : ℝ) ≤ ((subgraphPermutant Λ (ofBinaryAdj φ₂)).card : ℝ) / C :=
          div_nonneg (Nat.cast_nonneg _) hC_pos.le
        have h1_2 : ((subgraphPermutant Λ (ofBinaryAdj φ₂)).card : ℝ) / C ≤ 1 :=
          (div_le_one hC_pos).mpr
            ((Nat.cast_le.mpr (subgraphPermutant_card_le Λ (ofBinaryAdj φ₂))).trans hC)
        rw [abs_sub_le_iff]
        constructor <;> linarith
      · simp

/-- The subgraph operator `F_Λ` with normalizing constant `Ĉ = n_Λ |G_Λ| = descFactorial |V| |W|`
is a GENEO from `(binaryGraphSpace V, Equiv.Perm V)` to `(unitIntervalSpace W, Unit)` with
respect to the trivial homomorphism (`prop:SGPop`, `sections/methods.tex:107-143`). -/
theorem subgraphGeneo_isGeneo [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (hWV : Fintype.card W ≤ Fintype.card V) :
    IsGeneo (binaryGraphSpace V) (unitIntervalSpace W)
      (1 : Equiv.Perm V →* Unit) (subgraphGeneo Λ V) :=
  subgraphGeneoWithConst_isGeneo Λ V hWV le_rfl

section ErrataCounterexample

/-- Complete bipartite graph `K_{2, 3}` on `Fin 5` with parts `{0, 1}` and `{2, 3, 4}`, which has
`6` edges and contains no triangle `K_3`. -/
def counterexampleBipartite : SimpleGraph (Fin 5) where
  Adj a b := (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)
  symm := ⟨fun {_ _} h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance : DecidableRel counterexampleBipartite.Adj :=
  fun a b ↦ inferInstanceAs (Decidable ((a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)))

/-- Literal edge-map permutant from `eqn:SGP` (`sections/methods.tex:70`) without the vertex-induced
embedding requirement (`sections/methods.tex:83, 101`). -/
noncomputable def literalEdgeMapSet [Fintype W] [Fintype V]
    (Λ : SimpleGraph W) (Γ : SimpleGraph V) :
    Finset (EdgeDomain W → EdgeDomain V) := by
  classical
  exact {h : EdgeDomain W → EdgeDomain V |
    Function.Injective h ∧
      ∀ e : EdgeDomain W, graphAdjacency Γ (h e) = 1 ↔ graphAdjacency Λ e = 1}.toFinset

theorem mem_literalEdgeMapSet_iff [Fintype W] [Fintype V]
    {Λ : SimpleGraph W} {Γ : SimpleGraph V} {h : EdgeDomain W → EdgeDomain V} :
    h ∈ literalEdgeMapSet Λ Γ ↔
      Function.Injective h ∧
        ∀ e : EdgeDomain W, graphAdjacency Γ (h e) = 1 ↔ graphAdjacency Λ e = 1 := by
  classical
  exact Set.mem_toFinset

/-- Without requiring `h` to be induced by a vertex embedding, for `Λ = ⊤ : SimpleGraph (Fin 3)`
(`K_3`) and `Γ = counterexampleBipartite` (`K_{2, 3}` on `Fin 5`), `Ĉ = 60` and the induced
Subgraph Permutant has size `0`, whereas the literal edge-map set has size `120 > 60`, violating
`|H^φ_Λ| ≤ Ĉ` and non-expansiveness in `prop:SGPop`. -/
theorem literalEdgeMapPermutant_counterexample :
    normConst (Fin 3) (Fin 5) = 60 ∧
      (subgraphPermutant (⊤ : SimpleGraph (Fin 3)) counterexampleBipartite).card = 0 ∧
      (literalEdgeMapSet (⊤ : SimpleGraph (Fin 3)) counterexampleBipartite).card = 120 := by
  refine ⟨by norm_num [normConst, Nat.descFactorial], ?_, ?_⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro h hh
    rcases mem_subgraphPermutant_iff.mp hh with ⟨ι, _⟩
    have h01 : counterexampleBipartite.Adj (ι 0) (ι 1) := ι.map_rel_iff.mpr (by decide)
    have h12 : counterexampleBipartite.Adj (ι 1) (ι 2) := ι.map_rel_iff.mpr (by decide)
    have h02 : counterexampleBipartite.Adj (ι 0) (ι 2) := ι.map_rel_iff.mpr (by decide)
    simp only [counterexampleBipartite] at h01 h12 h02
    omega
  · have hecard : Fintype.card counterexampleBipartite.edgeSet = 6 := by
      have hset : counterexampleBipartite.edgeFinset =
          {s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4)} := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [counterexampleBipartite,
            Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          fin_cases a <;> fin_cases b <;> decide
      rw [← Set.toFinset_card, ← edgeFinset, hset]
      decide
    have hdomcard : Fintype.card (EdgeDomain (Fin 3)) = 3 := by
      have hset : (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_edgeFinset, mem_edgeSet, top_adj,
            Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, ne_eq]
          fin_cases a <;> fin_cases b <;> decide
      change Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3
      rw [← Set.toFinset_card, ← edgeFinset, hset]
      decide
    classical
    have hbij : (literalEdgeMapSet (⊤ : SimpleGraph (Fin 3)) counterexampleBipartite).card =
        Fintype.card (EdgeDomain (Fin 3) ↪ counterexampleBipartite.edgeSet) := by
      refine Finset.card_bij (fun h hh ↦
        ⟨fun e ↦ ⟨(h e).1, by
          have hp := (mem_literalEdgeMapSet_iff.mp hh).2 e
          simp only [graphAdjacency_apply] at hp
          have he : e.1 ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := e.2
          simp only [he, ↓reduceIte] at hp
          have h1 := hp.mpr trivial
          split_ifs at h1 with hmem
          · exact hmem
          · norm_num at h1⟩,
         fun e₁ e₂ h ↦ (mem_literalEdgeMapSet_iff.mp hh).1
           (Subtype.ext (congr_arg (fun x : counterexampleBipartite.edgeSet ↦ x.1) h))⟩)
        ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro h₁ _ h₂ _ heq
        funext e
        exact Subtype.ext (congr_arg (fun f ↦ (f e).1) heq)
      · intro emb _
        let f : EdgeDomain (Fin 3) → EdgeDomain (Fin 5) :=
          fun e ↦ ⟨(emb e).1, (edgeSet_mono (le_top : counterexampleBipartite ≤ ⊤)) (emb e).2⟩
        refine ⟨f, ?_, ?_⟩
        · rw [mem_literalEdgeMapSet_iff]
          refine ⟨fun e₁ e₂ h ↦ emb.injective
            (Subtype.ext (congr_arg (Subtype.val : EdgeDomain (Fin 5) → Sym2 (Fin 5)) h)), ?_⟩
          intro e
          simp only [graphAdjacency_apply, f]
          have hmem : (emb e).1 ∈ counterexampleBipartite.edgeSet := (emb e).2
          have he : ¬e.1.IsDiag := by simpa using e.2
          simp [hmem, he]
        · ext e
          rfl
    rw [hbij, Fintype.card_embedding_eq, hecard, hdomcard]
    norm_num [Nat.descFactorial]

end ErrataCounterexample

end SubgraphPermutants

end Papers.arxiv_2406_08045
