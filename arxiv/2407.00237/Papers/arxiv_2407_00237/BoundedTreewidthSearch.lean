module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.BoundedTreewidthDPTP
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

import Papers.arxiv_2407_00237.SeparatorProfileComplete
import Papers.arxiv_2407_00237.MSOCharacterization
import Papers.arxiv_2407_00237.SearchToDecision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Section 3.2 (Part 1b): Binary Graph Pullback, Polynomial-Time `3-DPTP` Search, and Witness

Completes `Lemma lem:3dpp` (Part 1, `main.tex:1008-1021` and Appendix `app:3dpp_btw`,
`main.tex:1639-1728`) on bounded-treewidth digraphs:
1. Pulls back `lem_3dpp_btw_decision_mem_P` to canonical binary-encoded `Cslib.Complexity.Graph`
   instances (`encGraph`, binary vertex labels `encNat`), placing `boundedTWGraphThreeDPTPLang w`
   directly in `Cslib.Complexity.P`.
2. Defines an executable arc-pruning polynomial-time search algorithm `searchThreeDPTP w`, proving
   both exact correctness (`lem_3dpp_btw_search_correct`) and `ComputableInPolyTime`
   (`lem_3dpp_btw_search_polyTime`), alongside an instantiation of the vertex-deletion reduction
   `findThreeDPTP` (`lem_3dpp_btw_findThreeDPTP_bridge`).
3. Provides an unconditional concrete non-vacuity witness on a 4-vertex treewidth-`≤ 1` directed
   path (`btwThreeDPTP_nonvacuous_witness`).

## Main definitions

* `Papers.arxiv_2407_00237.inducedDigraph`, `Papers.arxiv_2407_00237.GraphThreeDPTPQuery`,
  `Papers.arxiv_2407_00237.BoundedTWGraphThreeDPTP`,
  `Papers.arxiv_2407_00237.boundedTWGraphThreeDPTPLang`,
  `Papers.arxiv_2407_00237.graphQueryToThreeDPTP`: canonical binary-encoded graph formulation.
* `Papers.arxiv_2407_00237.pruneArcs`, `Papers.arxiv_2407_00237.traceStep`,
  `Papers.arxiv_2407_00237.searchThreeDPTP`: polynomial-time arc-pruning `3-DPTP` search.
* `Papers.arxiv_2407_00237.path4Inst`: concrete 4-vertex treewidth-`≤ 1` directed-path instance.

## Main results

* `Papers.arxiv_2407_00237.lem_3dpp_btw_graph_mem_P`: `boundedTWGraphThreeDPTPLang w ∈ P`.
* `Papers.arxiv_2407_00237.lem_3dpp_btw_search_correct`: exact search soundness and completeness.
* `Papers.arxiv_2407_00237.lem_3dpp_btw_search_polyTime`: `searchThreeDPTP w` is polytime.
* `Papers.arxiv_2407_00237.lem_3dpp_btw_findThreeDPTP_bridge`: `findThreeDPTP` oracle bridge.
* `Papers.arxiv_2407_00237.btwThreeDPTP_nonvacuous_witness`: concrete non-vacuity witness.
-/

public section

namespace Papers.arxiv_2407_00237

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

section BoundedTreewidthSearch

private theorem cpt_ite_prop' {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : α → Prop} [∀ x, Decidable (P x)] {f g : α → β}
    (hP : ComputableInPolyTime (fun x ↦ decide (P x)) encA encBool)
    (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x ↦ if P x then f x else g x) encA encB := by
  simpa only [decide_eq_true_eq] using ite' hP hf hg

private theorem cpt_and' {α : Type} {encA : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encA encBool) (hg : ComputableInPolyTime g encA encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) encA encBool :=
  bool_and.comp (hf.prod hg)

/-! ### 1. Canonical binary-encoded `Cslib.Complexity.Graph` formulation -/

/-- Directed graph induced by a `Cslib.Complexity.Graph` on its declared vertex subtype: an arc
`u → v` exists iff `(u.val, v.val) ∈ G.edges`. -/
@[expose] def inducedDigraph (G : Cslib.Complexity.Graph) : Digraph {v // v ∈ G.vertices} where
  Adj u v := (u.val, v.val) ∈ G.edges

/-- The underlying undirected graph of `inducedDigraph G` is identical to `G.induced`. -/
theorem underlyingGraph_inducedDigraph (G : Cslib.Complexity.Graph) :
    underlyingGraph (inducedDigraph G) = G.induced := by
  ext u v
  simp only [underlyingGraph_adj, inducedDigraph, Cslib.Complexity.Graph.induced_adj,
    Cslib.Complexity.Graph.toSimpleGraph_adj, ne_eq, Subtype.ext_iff]

/-- Tuple type for a `3-DPTP` query on a binary-encoded `Cslib.Complexity.Graph`. -/
abbrev GraphThreeDPTPQuery : Type :=
  (Cslib.Complexity.Graph × ((ℕ × ℕ) × (ℕ × ℕ))) × Bool

/-- Standard binary encoding of `GraphThreeDPTPQuery` using `encGraph`, `encNat`, and `encBool`. -/
@[expose] def encGraphThreeDPTPQuery : GraphThreeDPTPQuery ↪ List Bool :=
  encPair
    (encPair Cslib.Complexity.encGraph
      (encPair (encPair encNat encNat) (encPair encNat encNat)))
    encBool

/-- Subtype of `GraphThreeDPTPQuery` whose underlying graph `G.induced` has treewidth `≤ w`. -/
@[expose] def BoundedTWGraphThreeDPTP (w : ℕ) : Type :=
  {q : GraphThreeDPTPQuery // q.1.1.induced.HasTreewidthLe w}

/-- Binary encoding of `BoundedTWGraphThreeDPTP w`. -/
@[expose] def encBoundedTWGraphThreeDPTP (w : ℕ) : BoundedTWGraphThreeDPTP w ↪ List Bool :=
  (Function.Embedding.subtype _).trans encGraphThreeDPTPQuery

/-- Decision language for `3-DPTP` on binary-encoded bounded-treewidth `Cslib.Complexity.Graph`s. -/
@[expose] def boundedTWGraphThreeDPTPLang (w : ℕ) : Set (BoundedTWGraphThreeDPTP w) :=
  {q | ∃ (h₁ : q.1.1.2.1.1 ∈ q.1.1.1.vertices) (h₂ : q.1.1.2.1.2 ∈ q.1.1.1.vertices)
         (h₃ : q.1.1.2.2.1 ∈ q.1.1.1.vertices) (h₄ : q.1.1.2.2.2 ∈ q.1.1.1.vertices),
      HasThreeDPTP (inducedDigraph q.1.1.1)
        ⟨q.1.1.2.1.1, h₁⟩ ⟨q.1.1.2.1.2, h₂⟩ ⟨q.1.1.2.2.1, h₃⟩ ⟨q.1.1.2.2.2, h₄⟩
        (if q.1.2 then 1 else 0)}

/-- Polynomial-time reduction from binary `GraphThreeDPTPQuery` to `ThreeDPTPInstance`. -/
@[expose] def graphQueryToThreeDPTP (q : GraphThreeDPTPQuery) : ThreeDPTPInstance :=
  let G := q.1.1
  let vs := G.distinctVertices
  let n := vs.length
  let adj := (List.range (n * n)).map fun idx ↦
    G.edges.any fun e ↦ decide (e = (vs.getD (idx / n) 0, vs.getD (idx % n) 0))
  { n := n
    adj := adj
    v₁ := vs.idxOf q.1.2.1.1
    v₂ := vs.idxOf q.1.2.1.2
    v₃ := vs.idxOf q.1.2.2.1
    v₄ := vs.idxOf q.1.2.2.2
    parity := q.2 }

private theorem cpt_graphQueryToThreeDPTP :
    ComputableInPolyTime graphQueryToThreeDPTP encGraphThreeDPTPQuery encThreeDPTP := by
  unfold graphQueryToThreeDPTP
  dsimp only
  let h0 : ComputableInPolyTime (id : GraphThreeDPTPQuery → GraphThreeDPTPQuery)
      encGraphThreeDPTPQuery encGraphThreeDPTPQuery := id'
  have hG := h0.fst'.fst'
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG
  have hn := (length (enc := encNat)).comp hvs
  have hedges := Cslib.Complexity.encGraph_edges_polyTime hG
  have hadj : ComputableInPolyTime
      (fun q : GraphThreeDPTPQuery ↦
        (List.range (q.1.1.distinctVertices.length * q.1.1.distinctVertices.length)).map fun idx ↦
          q.1.1.edges.any fun e ↦
            decide (e = (q.1.1.distinctVertices.getD (idx / q.1.1.distinctVertices.length) 0,
              q.1.1.distinctVertices.getD (idx % q.1.1.distinctVertices.length) 0)))
      encGraphThreeDPTPQuery encBits := by
    refine mapToBitsWithInput (range.comp (unary_mul' hn hn)) ?_
    let hq := fst encGraphThreeDPTPQuery encUnary
    let hidx := snd encGraphThreeDPTPQuery encUnary
    refine anyWithInput (hedges.comp hq) ?_
    let hp := fst (encPair encGraphThreeDPTPQuery encUnary) (encPair encNat encNat)
    let he := snd (encPair encGraphThreeDPTPQuery encUnary) (encPair encNat encNat)
    have hvs' := hvs.comp (hq.comp hp)
    have hn' := hn.comp (hq.comp hp)
    have hu := listGetDWithInput hvs' (unary_div' (hidx.comp hp) hn') 0
    have hv := listGetDWithInput hvs' (unary_mod' (hidx.comp hp) hn') 0
    exact decide_eq' he (hu.prod hv)
  exact encThreeDPTP_mk hn hadj
    (idxOfWithInput hvs h0.fst'.snd'.fst'.fst')
    (idxOfWithInput hvs h0.fst'.snd'.fst'.snd')
    (idxOfWithInput hvs h0.fst'.snd'.snd'.fst')
    (idxOfWithInput hvs h0.fst'.snd'.snd'.snd')
    h0.snd'

/-- Transport `IsDipath` across a digraph-preserving equivalence `e : V ≃ W`. -/
private theorem isDipath_map_equiv {V W : Type*} {G : Digraph V} {H : Digraph W} (e : V ≃ W)
    (he : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) {s t : V} {P : List V}
    (hP : G.IsDipath s t P) : H.IsDipath (e s) (e t) (P.map e) := by
  refine ⟨hP.1.map e.injective, ?_, ?_, ?_⟩
  · rw [List.head?_map, hP.2.1]; rfl
  · rw [List.getLast?_map, hP.2.2.1]; rfl
  · rw [List.isChain_map]; exact hP.2.2.2.imp fun a b hab ↦ (he a b).mp hab

private theorem hasThreeDPTP_equiv_iff {V W : Type*} {G : Digraph V} {H : Digraph W} (e : V ≃ W)
    (he : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (v₁ v₂ v₃ v₄ : V) (p : ZMod 2) :
    HasThreeDPTP G v₁ v₂ v₃ v₄ p ↔ HasThreeDPTP H (e v₁) (e v₂) (e v₃) (e v₄) p := by
  constructor
  · rintro ⟨P₁, P₂, P₃, h1, h2, h3, h12, h23, h13, hpar⟩
    refine ⟨P₁.map e, P₂.map e, P₃.map e, isDipath_map_equiv e he h1,
      isDipath_map_equiv e he h2, isDipath_map_equiv e he h3, ?_, ?_, ?_, ?_⟩
    · intro x hx1 hx2
      obtain ⟨a, ha1, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨b, hb2, hba⟩ := List.mem_map.mp hx2
      exact congrArg e (h12 a ha1 (e.injective hba ▸ hb2))
    · intro x hx2 hx3
      obtain ⟨a, ha2, rfl⟩ := List.mem_map.mp hx2
      obtain ⟨b, hb3, hba⟩ := List.mem_map.mp hx3
      exact congrArg e (h23 a ha2 (e.injective hba ▸ hb3))
    · intro x hx1 hx3
      obtain ⟨a, ha1, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨b, hb3, hba⟩ := List.mem_map.mp hx3
      exact h13 a ha1 (e.injective hba ▸ hb3)
    · simpa [pathParity_eq_length] using hpar
  · intro h
    have he' : ∀ u v, H.Adj u v ↔ G.Adj (e.symm u) (e.symm v) := fun u v ↦ by
      have := he (e.symm u) (e.symm v)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
    obtain ⟨P₁, P₂, P₃, h1, h2, h3, h12, h23, h13, hpar⟩ := h
    refine ⟨P₁.map e.symm, P₂.map e.symm, P₃.map e.symm,
      by simpa using isDipath_map_equiv e.symm he' h1,
      by simpa using isDipath_map_equiv e.symm he' h2,
      by simpa using isDipath_map_equiv e.symm he' h3, ?_, ?_, ?_, ?_⟩
    · intro x hx1 hx2
      obtain ⟨a, ha1, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨b, hb2, hba⟩ := List.mem_map.mp hx2
      have := h12 a ha1 (e.symm.injective hba ▸ hb2)
      simpa using congrArg e.symm this
    · intro x hx2 hx3
      obtain ⟨a, ha2, rfl⟩ := List.mem_map.mp hx2
      obtain ⟨b, hb3, hba⟩ := List.mem_map.mp hx3
      have := h23 a ha2 (e.symm.injective hba ▸ hb3)
      simpa using congrArg e.symm this
    · intro x hx1 hx3
      obtain ⟨a, ha1, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨b, hb3, hba⟩ := List.mem_map.mp hx3
      exact h13 a ha1 (e.symm.injective hba ▸ hb3)
    · simpa [pathParity_eq_length] using hpar

/-- **`Lemma lem:3dpp` (Part 1 on canonical binary `Cslib.Complexity.Graph`)**: for every fixed
treewidth bound `w : ℕ`, `3-DPTP` on binary-encoded `Cslib.Complexity.Graph` instances whose
underlying graph has treewidth at most `w` lies in `Cslib.Complexity.P`. -/
theorem lem_3dpp_btw_graph_mem_P (w : ℕ) :
    boundedTWGraphThreeDPTPLang w ∈ Cslib.Complexity.P (encBoundedTWGraphThreeDPTP w) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨fun q ↦ decideThreeDPTPInst w (graphQueryToThreeDPTP q.1),
    (computableInPolyTime_decideThreeDPTP w).comp
      (cpt_graphQueryToThreeDPTP.comp (of_eq fun _ ↦ rfl)), fun q ↦ ?_⟩
  let G := q.1.1.1
  let vs := G.distinctVertices
  let n := vs.length
  let inst := graphQueryToThreeDPTP q.1
  have hadj_equiv : ∀ i j : Fin n,
      inst.toDigraph.Adj i j ↔ (inducedDigraph G).Adj (G.vertexEquiv i) (G.vertexEquiv j) := by
    intro i j
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hidx : i.val * n + j.val < n * n := by
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt,
        Nat.zero_add]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    change (((List.range (n * n)).map fun idx ↦
      G.edges.any fun e ↦ decide (e = (vs.getD (idx / n) 0, vs.getD (idx % n) 0))).getD
      (i.val * n + j.val) false = true) ↔ ((G.vertexEquiv i : ℕ), (G.vertexEquiv j : ℕ)) ∈ G.edges
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx, Option.map_some,
      Option.getD_some, hdiv, hmod, List.any_eq_true, G.vertexEquiv_apply, G.vertexEquiv_apply]
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ h2 ▸ h1, fun h ↦ ⟨_, h, rfl⟩⟩
  have hiso : underlyingGraph inst.toDigraph ≃g G.induced := by
    rw [← underlyingGraph_inducedDigraph G]
    refine ⟨G.vertexEquiv, ?_⟩
    intro i j
    simp only [underlyingGraph_adj]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg _ h),
      h2.imp (hadj_equiv i j).mpr (hadj_equiv j i).mpr⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (G.vertexEquiv.injective h),
      h2.imp (hadj_equiv i j).mp (hadj_equiv j i).mp⟩⟩
  have htw : (underlyingGraph inst.toDigraph).HasTreewidthLe w :=
    (SimpleGraph.Iso.hasTreewidthLe_iff hiso).mpr q.2
  change q ∈ boundedTWGraphThreeDPTPLang w ↔ decideThreeDPTPInst w inst = true
  rw [decideThreeDPTPInst_eq, decideThreeDPTP_eq_true_iff htw]
  have hmem_idx : ∀ v : ℕ, (v ∈ G.vertices ↔ vs.idxOf v < n) := fun v ↦ by
    rw [← Cslib.Complexity.Graph.mem_distinctVertices, List.idxOf_lt_length_iff]
  have hval_idx : ∀ {v : ℕ} (h : vs.idxOf v < n),
      (G.vertexEquiv ⟨vs.idxOf v, h⟩ : ℕ) = v := fun {v} h ↦ by
    rw [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, Option.getD_some, List.getElem_idxOf]
  constructor
  · rintro ⟨h1, h2, h3, h4, hsol⟩
    have hi1 : vs.idxOf q.1.1.2.1.1 < n := (hmem_idx _).mp h1
    have hi2 : vs.idxOf q.1.1.2.1.2 < n := (hmem_idx _).mp h2
    have hi3 : vs.idxOf q.1.1.2.2.1 < n := (hmem_idx _).mp h3
    have hi4 : vs.idxOf q.1.1.2.2.2 < n := (hmem_idx _).mp h4
    refine ⟨hi1, hi2, hi3, hi4, (hasThreeDPTP_equiv_iff G.vertexEquiv hadj_equiv
      ⟨_, hi1⟩ ⟨_, hi2⟩ ⟨_, hi3⟩ ⟨_, hi4⟩ _).mpr ?_⟩
    have e1 : G.vertexEquiv ⟨_, hi1⟩ = ⟨q.1.1.2.1.1, h1⟩ := Subtype.ext (hval_idx hi1)
    have e2 : G.vertexEquiv ⟨_, hi2⟩ = ⟨q.1.1.2.1.2, h2⟩ := Subtype.ext (hval_idx hi2)
    have e3 : G.vertexEquiv ⟨_, hi3⟩ = ⟨q.1.1.2.2.1, h3⟩ := Subtype.ext (hval_idx hi3)
    have e4 : G.vertexEquiv ⟨_, hi4⟩ = ⟨q.1.1.2.2.2, h4⟩ := Subtype.ext (hval_idx hi4)
    rw [e1, e2, e3, e4]
    exact hsol
  · rintro ⟨hi1, hi2, hi3, hi4, hsol⟩
    have h1 : q.1.1.2.1.1 ∈ G.vertices := (hmem_idx _).mpr hi1
    have h2 : q.1.1.2.1.2 ∈ G.vertices := (hmem_idx _).mpr hi2
    have h3 : q.1.1.2.2.1 ∈ G.vertices := (hmem_idx _).mpr hi3
    have h4 : q.1.1.2.2.2 ∈ G.vertices := (hmem_idx _).mpr hi4
    refine ⟨h1, h2, h3, h4, ?_⟩
    have hsol' := (hasThreeDPTP_equiv_iff G.vertexEquiv hadj_equiv
      ⟨_, hi1⟩ ⟨_, hi2⟩ ⟨_, hi3⟩ ⟨_, hi4⟩ _).mp hsol
    have e1 : G.vertexEquiv ⟨_, hi1⟩ = ⟨q.1.1.2.1.1, h1⟩ := Subtype.ext (hval_idx hi1)
    have e2 : G.vertexEquiv ⟨_, hi2⟩ = ⟨q.1.1.2.1.2, h2⟩ := Subtype.ext (hval_idx hi2)
    have e3 : G.vertexEquiv ⟨_, hi3⟩ = ⟨q.1.1.2.2.1, h3⟩ := Subtype.ext (hval_idx hi3)
    have e4 : G.vertexEquiv ⟨_, hi4⟩ = ⟨q.1.1.2.2.2, h4⟩ := Subtype.ext (hval_idx hi4)
    rw [e1, e2, e3, e4] at hsol'
    exact hsol'

/-! ### 2. Polynomial-time `3-DPTP` search on bounded-treewidth digraphs -/

/-- Greedily delete arcs one by one while `decideThreeDPTP w` remains `true`, yielding an
arc-minimal length-`n * n` adjacency bitmask that still admits a `3-DPTP` solution. -/
@[expose] def pruneArcs (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ : ℕ) (p : Bool) : List Bool :=
  let adj₀ := (List.range (n * n)).map fun j ↦ adj.getD j false
  (List.range (n * n)).foldl
    (fun cur k ↦
      let cand := (List.range (n * n)).map fun j ↦ decide (j ≠ k) && cur.getD j false
      if decideThreeDPTP w n cand v₁ v₂ v₃ v₄ p then cand else cur)
    adj₀

/-- One forward step tracing the unique outgoing arc from the head of `acc` until `v₄` is hit. -/
@[expose] def traceStep (n : ℕ) (adj : List Bool) (v₄ : ℕ) (acc : List ℕ) : List ℕ :=
  if acc.isEmpty then acc
  else
    let cur := acc.headD 0
    if cur = v₄ then acc
    else
      ((List.range n).find? fun nxt ↦
        decide (cur ≠ nxt) && adj.getD (cur * n + nxt) false).elim acc fun nxt ↦ nxt :: acc

/-- Executable polynomial-time `3-DPTP` search algorithm on bounded-treewidth instances: prunes the
digraph to a minimal witnessing simple path, traces it from `v₁` to `v₄`, and splits at `v₂, v₃`. -/
@[expose] def searchThreeDPTP (w : ℕ) (inst : ThreeDPTPInstance) :
    Option ((List ℕ × List ℕ) × List ℕ) :=
  if decideThreeDPTPInst w inst then
    let adjMin := pruneArcs w inst.n inst.adj inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity
    let path := ((traceStep inst.n adjMin inst.v₄)^[inst.n] [inst.v₁]).reverse
    let i₂ := path.idxOf inst.v₂
    let i₃ := path.idxOf inst.v₃
    some ((path.take (i₂ + 1), (path.drop i₂).take (i₃ - i₂ + 1)), path.drop i₃)
  else none

/-- Consecutive vertex pair `(a, b)` occurs adjacent in a vertex list `P`. -/
private def IsConsecEdge {V : Type*} (a b : V) : List V → Prop
  | [] => False
  | [_] => False
  | x :: y :: rest => (x = a ∧ y = b) ∨ IsConsecEdge a b (y :: rest)

private theorem isChain_of_not_consec {V : Type*} {R R' : V → V → Prop} {a b : V}
    (hsub : ∀ x y, R x y → (x = a ∧ y = b) ∨ R' x y) :
    ∀ {P : List V}, P.IsChain R → ¬ IsConsecEdge a b P → P.IsChain R' := by
  intro P
  induction P with
  | nil => intro _ _; exact List.isChain_nil
  | cons x rest ih =>
    cases rest with
    | nil => intro _ _; exact List.isChain_singleton x
    | cons y ys =>
      intro hch hnot
      rw [List.isChain_cons_cons] at hch ⊢
      refine ⟨?_, ih hch.2 fun h ↦ hnot (Or.inr h)⟩
      rcases hsub x y hch.1 with ⟨rfl, rfl⟩ | h'
      · exact absurd (Or.inl ⟨rfl, rfl⟩) hnot
      · exact h'

private theorem isConsecEdge_mem {V : Type*} {a b : V} :
    ∀ {P : List V}, IsConsecEdge a b P → a ∈ P ∧ b ∈ P := by
  intro P
  induction P with
  | nil => intro h; cases h
  | cons x rest ih =>
    cases rest with
    | nil => intro h; cases h
    | cons y ys =>
      rintro (⟨rfl, rfl⟩ | h)
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨ha, hb⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

private theorem isConsecEdge_unique_succ {V : Type*} {a b₁ b₂ : V} :
    ∀ {P : List V}, P.Nodup → IsConsecEdge a b₁ P → IsConsecEdge a b₂ P → b₁ = b₂ := by
  intro P
  induction P with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    cases rest with
    | nil => intro _ h; cases h
    | cons y ys =>
      intro hnd h1 h2
      rw [List.nodup_cons] at hnd
      rcases h1 with ⟨rfl, rfl⟩ | h1'
      · rcases h2 with ⟨_, rfl⟩ | h2'
        · rfl
        · exact absurd (isConsecEdge_mem h2').1 hnd.1
      · rcases h2 with ⟨rfl, rfl⟩ | h2'
        · exact absurd (isConsecEdge_mem h1').1 hnd.1
        · exact ih hnd.2 h1' h2'

private theorem isConsecEdge_not_last {V : Type*} {a b t : V} :
    ∀ {P : List V}, P.Nodup → P.getLast? = some t → IsConsecEdge a b P → a ≠ t := by
  intro P
  induction P with
  | nil => intro _ _ h; cases h
  | cons x rest ih =>
    cases rest with
    | nil => intro _ _ h; cases h
    | cons y ys =>
      intro hnd hlast hcon
      rw [List.nodup_cons] at hnd
      have hlast' : (y :: ys).getLast? = some t := by simpa using hlast
      rcases hcon with ⟨rfl, rfl⟩ | hcon'
      · intro h; subst h
        exact hnd.1 (List.mem_of_getLast? hlast')
      · exact ih hnd.2 hlast' hcon'

/-- Tracing a simple directed path `P` whose arcs are the ONLY outgoing arcs in `adj` recovers
`P.map Fin.val` in reverse after `≤ n` steps. -/
private theorem traceStep_recovers_path {n : ℕ} {adj : List Bool} {v₁ v₄ : Fin n}
    {P : List (Fin n)} (hP : (digraphOfBits n adj).IsDipath v₁ v₄ P)
    (honly : ∀ (u w : Fin n), u ≠ w → adj.getD (u.val * n + w.val) false = true →
      IsConsecEdge u w P) :
    ((traceStep n adj v₄.val)^[n] [v₁.val]).reverse = P.map Fin.val := by
  have hstep_cons : ∀ (pre : List (Fin n)) (u w : Fin n) (suf : List (Fin n)),
      P = pre ++ u :: w :: suf →
      traceStep n adj v₄.val ((pre ++ [u]).reverse.map Fin.val) =
        ((pre ++ [u, w]).reverse.map Fin.val) := by
    intro pre u w suf hPeq
    have hhead : ((pre ++ [u]).reverse.map Fin.val) = u.val :: (pre.reverse.map Fin.val) := by
      simp
    have hcon_uw : IsConsecEdge u w P := by
      rw [hPeq]
      clear hP hPeq honly hhead
      induction pre with
      | nil => exact Or.inl ⟨rfl, rfl⟩
      | cons z zs ih =>
        cases zs with
        | nil => exact Or.inr ih
        | cons z' zs' => exact Or.inr ih
    have hu_ne_v4 : u.val ≠ v₄.val := fun h ↦
      isConsecEdge_not_last hP.1 hP.2.2.1 hcon_uw (Fin.ext h)
    have hu_ne_w : u ≠ w := by
      have hnd := hP.1; rw [hPeq] at hnd
      have hnd2 := (List.nodup_append.mp hnd).2.1
      exact fun h ↦ (List.nodup_cons.mp hnd2).1 (h ▸ List.mem_cons_self)
    have hadj_uw : (digraphOfBits n adj).Adj u w := by
      have hch := hP.2.2.2; rw [hPeq] at hch
      have hsub := (List.isChain_append.mp hch).2.1
      exact (List.isChain_cons_cons.mp hsub).1
    have hfind : (List.range n).find?
        (fun nxt ↦ decide (u.val ≠ nxt) && adj.getD (u.val * n + nxt) false) = some w.val := by
      have hpred_w : (decide (u.val ≠ w.val) && adj.getD (u.val * n + w.val) false) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h ↦ hu_ne_w (Fin.ext h), hadj_uw⟩
      cases hf : (List.range n).find?
          (fun nxt ↦ decide (u.val ≠ nxt) && adj.getD (u.val * n + nxt) false) with
      | none =>
        have := List.find?_eq_none.mp hf w.val (List.mem_range.mpr w.isLt)
        rw [hpred_w] at this; exact absurd rfl this
      | some nxt =>
        have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hok := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have hcon_un : IsConsecEdge u ⟨nxt, hmem⟩ P :=
          honly u ⟨nxt, hmem⟩ (fun h ↦ hok.1 (congrArg Fin.val h)) hok.2
        have hweq : (⟨nxt, hmem⟩ : Fin n) = w :=
          isConsecEdge_unique_succ hP.1 hcon_un hcon_uw
        exact congrArg some (congrArg Fin.val hweq)
    rw [hhead]
    unfold traceStep
    dsimp only
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
    simp only [hu_ne_v4, ↓reduceIte]
    change (((List.range n).find? fun nxt ↦
      decide (u.val ≠ nxt) && adj.getD (u.val * n + nxt) false).elim _ _) = _
    rw [hfind, Option.elim_some]
    simp
  have hfixed_end : ∀ k,
      (traceStep n adj v₄.val)^[k] (P.reverse.map Fin.val) = P.reverse.map Fin.val := by
    have hlast : P = P.dropLast ++ [v₄] := by
      have hne := isDipath_ne_nil hP
      have hl := hP.2.2.1; rw [List.getLast?_eq_some_getLast hne] at hl
      have hl' : P.getLast hne = v₄ := Option.some.inj hl
      exact (List.dropLast_append_getLast hne).symm.trans (by rw [hl'])
    have hhd : P.reverse.map Fin.val = v₄.val :: (P.dropLast.reverse.map Fin.val) := by
      conv_lhs => rw [hlast]
      simp
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hhd]
      simp [traceStep]
  have hprefix : ∀ (m : ℕ), m < P.length →
      (traceStep n adj v₄.val)^[m] [v₁.val] = ((P.take (m + 1)).reverse.map Fin.val) := by
    intro m
    induction m with
    | zero =>
      intro _
      rcases hPc : P with _ | ⟨a, rest⟩
      · exact absurd hPc (isDipath_ne_nil hP)
      have ha : a = v₁ := Option.some.inj (by simpa [hPc] using hP.2.1)
      simp [ha]
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', ih (by omega)]
      have htake1 : P.take (m + 1) = P.take m ++ [P[m]] :=
        List.take_succ_eq_append_getElem (by omega)
      have htake2 : P.take (m + 2) = P.take m ++ [P[m], P[m + 1]] := by
        rw [List.take_succ_eq_append_getElem hm, htake1, List.append_assoc]; rfl
      have hPeq : P = P.take m ++ P[m] :: P[m + 1] :: P.drop (m + 2) := by
        conv_lhs => rw [← List.take_append_drop (m + 2) P, htake2]
        simp [List.append_assoc]
      rw [htake1, hstep_cons (P.take m) P[m] P[m + 1] (P.drop (m + 2)) hPeq, htake2]
  have hlen_le : P.length ≤ n := by
    have := hP.1.length_le_card; simpa using this
  have hlen_pos : 1 ≤ P.length := isDipath_one_le_length hP
  have hn_eq : n = (n - (P.length - 1)) + (P.length - 1) := by omega
  have hiter_eq : (traceStep n adj v₄.val)^[n] [v₁.val] =
      (traceStep n adj v₄.val)^[(n - (P.length - 1)) + (P.length - 1)] [v₁.val] :=
    congrArg (fun k ↦ (traceStep n adj v₄.val)^[k] [v₁.val]) hn_eq
  rw [hiter_eq, Function.iterate_add_apply, hprefix (P.length - 1) (by omega)]
  have hfull : P.take (P.length - 1 + 1) = P := by
    rw [show P.length - 1 + 1 = P.length by omega, List.take_length]
  rw [hfull, hfixed_end, ← List.map_reverse, List.reverse_reverse]

/-- **`Lemma lem:3dpp` (Part 1 — Bounded-treewidth `3-DPTP` search correctness)**: on any digraph
whose underlying undirected graph has treewidth at most `w`, `searchThreeDPTP w inst` returns
`some ((P₁, P₂), P₃)` forming an `IsThreeDPTP` solution iff a `3-DPTP` solution exists. -/
theorem lem_3dpp_btw_search_correct {w : ℕ} (inst : ThreeDPTPInstance)
    (htw : (underlyingGraph inst.toDigraph).HasTreewidthLe w) :
    (∃ P₁ P₂ P₃, searchThreeDPTP w inst = some ((P₁, P₂), P₃) ∧
      ∃ (hv₁ : inst.v₁ < inst.n) (hv₂ : inst.v₂ < inst.n)
        (hv₃ : inst.v₃ < inst.n) (hv₄ : inst.v₄ < inst.n)
        (Q₁ Q₂ Q₃ : List (Fin inst.n)),
        Q₁.map Fin.val = P₁ ∧ Q₂.map Fin.val = P₂ ∧ Q₃.map Fin.val = P₃ ∧
        IsThreeDPTP inst.toDigraph ⟨inst.v₁, hv₁⟩ ⟨inst.v₂, hv₂⟩ ⟨inst.v₃, hv₃⟩ ⟨inst.v₄, hv₄⟩
          (if inst.parity then 1 else 0) Q₁ Q₂ Q₃) ↔
    (∃ (hv₁ : inst.v₁ < inst.n) (hv₂ : inst.v₂ < inst.n)
       (hv₃ : inst.v₃ < inst.n) (hv₄ : inst.v₄ < inst.n),
      HasThreeDPTP inst.toDigraph ⟨inst.v₁, hv₁⟩ ⟨inst.v₂, hv₂⟩ ⟨inst.v₃, hv₃⟩ ⟨inst.v₄, hv₄⟩
        (if inst.parity then 1 else 0)) := by
  constructor
  · rintro ⟨_, _, _, _, hv₁, hv₂, hv₃, hv₄, Q₁, Q₂, Q₃, _, _, _, hQ⟩
    exact ⟨hv₁, hv₂, hv₃, hv₄, Q₁, Q₂, Q₃, hQ⟩
  · rintro ⟨hv₁, hv₂, hv₃, hv₄, hsol⟩
    have hdec : decideThreeDPTPInst w inst = true :=
      (decideThreeDPTP_eq_true_iff htw).mpr ⟨hv₁, hv₂, hv₃, hv₄, hsol⟩
    let n := inst.n
    let adj₀ := (List.range (n * n)).map fun j ↦ inst.adj.getD j false
    have hadj0_eq : digraphOfBits n adj₀ = inst.toDigraph := by
      ext u v
      have hidx : u.val * n + v.val < n * n := by
        calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left v.isLt _
          _ = (u.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n u.isLt
      change (adj₀.getD (u.val * n + v.val) false = true) ↔
        (inst.adj.getD (u.val * n + v.val) false = true)
      simp only [adj₀, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hidx, Option.map_some, Option.getD_some]
    let step (cur : List Bool) (k : ℕ) : List Bool :=
      let cand := (List.range (n * n)).map fun j ↦ decide (j ≠ k) && cur.getD j false
      if decideThreeDPTP w n cand inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity then cand else cur
    have hinv : ∀ m ≤ n * n,
        let cur := (List.range m).foldl step adj₀
        (∀ j, cur.getD j false = true → inst.adj.getD j false = true) ∧
        decideThreeDPTP w n cur inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity = true ∧
        (∀ (u v : Fin n), u ≠ v → u.val * n + v.val < m →
          cur.getD (u.val * n + v.val) false = true →
          ∀ (P pre mid suf : List (Fin n)),
            (digraphOfBits n cur).IsDipath ⟨inst.v₁, hv₁⟩ ⟨inst.v₄, hv₄⟩ P →
            pathParity P = (if inst.parity then 1 else 0) →
            P = pre ++ ⟨inst.v₂, hv₂⟩ :: mid ++ ⟨inst.v₃, hv₃⟩ :: suf →
            IsConsecEdge u v P) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨fun j hj ↦ ?_, ?_, fun _ _ _ h ↦ by omega⟩
        · simp only [List.range_zero, List.foldl_nil, adj₀, List.getD_eq_getElem?_getD,
            List.getElem?_map] at hj
          by_cases hjn : j < n * n
          · simpa [List.getElem?_range hjn, List.getD_eq_getElem?_getD] using hj
          · rw [List.getElem?_eq_none (by simp; omega)] at hj; simp at hj
        · have htw0 : (underlyingGraph (digraphOfBits n adj₀)).HasTreewidthLe w := by
            rw [hadj0_eq]; exact htw
          exact (decideThreeDPTP_eq_true_iff htw0).mpr
            ⟨hv₁, hv₂, hv₃, hv₄, hadj0_eq.symm ▸ hsol⟩
      | succ m ih =>
        intro hm
        obtain ⟨hsub, htrue, hreq⟩ := ih (by omega)
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := (List.range m).foldl step adj₀
        let cand := (List.range (n * n)).map fun j ↦ decide (j ≠ m) && cur.getD j false
        have hcand_sub_cur : ∀ j, cand.getD j false = true → cur.getD j false = true := by
          intro j hj
          simp only [cand, List.getD_eq_getElem?_getD, List.getElem?_map] at hj
          by_cases hjn : j < n * n
          · simp only [List.getElem?_range hjn, Option.map_some, Option.getD_some,
              Bool.and_eq_true] at hj
            exact hj.2
          · rw [List.getElem?_eq_none (by simp; omega)] at hj; simp at hj
        have hcand_tw : (underlyingGraph (digraphOfBits n cand)).HasTreewidthLe w := by
          refine htw.anti fun x y hxy ↦ ?_
          simp only [underlyingGraph_adj, ThreeDPTPInstance.toDigraph_adj,
            digraphOfBits_adj] at hxy ⊢
          exact ⟨hxy.1, hxy.2.imp (fun h ↦ hsub _ (hcand_sub_cur _ h))
            (fun h ↦ hsub _ (hcand_sub_cur _ h))⟩
        dsimp only [step]
        by_cases hct : decideThreeDPTP w n cand inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity = true
        · have hstep_eq : (if decideThreeDPTP w n cand inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity =
              true then cand else cur) = cand := by split_ifs; rfl
          change (∀ j, (if decideThreeDPTP w n cand inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity =
              true then cand else cur).getD j false = true → _) ∧ _
          rw [hstep_eq]
          refine ⟨fun j hj ↦ hsub j (hcand_sub_cur j hj), hct,
            fun u v huv hlt hbit P pre mid suf hP hpar hPeq ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · have hP_cur : (digraphOfBits n cur).IsDipath ⟨inst.v₁, hv₁⟩ ⟨inst.v₄, hv₄⟩ P :=
              isDipath_mono (fun _ _ h ↦ hcand_sub_cur _ h) hP
            exact hreq u v huv hlt' (hcand_sub_cur _ hbit) P pre mid suf hP_cur hpar hPeq
          · exfalso
            rw [heq] at hbit
            have hidx : m < n * n := by omega
            simp only [cand, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hidx, Option.map_some, Option.getD_some,
              ne_eq, not_true_eq_false, decide_false, Bool.false_and] at hbit
            cases hbit
        · have hstep_eq : (if decideThreeDPTP w n cand inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity =
              true then cand else cur) = cur := by split_ifs; rfl
          change (∀ j, (if decideThreeDPTP w n cand inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity =
              true then cand else cur).getD j false = true → _) ∧ _
          rw [hstep_eq]
          refine ⟨hsub, htrue, fun u v huv hlt hbit P pre mid suf hP hpar hPeq ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact hreq u v huv hlt' hbit P pre mid suf hP hpar hPeq
          · by_contra hnot
            have hP_cand : (digraphOfBits n cand).IsDipath ⟨inst.v₁, hv₁⟩ ⟨inst.v₄, hv₄⟩ P := by
              refine ⟨hP.1, hP.2.1, hP.2.2.1,
                isChain_of_not_consec (a := u) (b := v) ?_ hP.2.2.2 hnot⟩
              intro x y hxy
              by_cases hxyuv : x = u ∧ y = v
              · exact Or.inl hxyuv
              · right
                have hidx : x.val * n + y.val < n * n := by
                  calc x.val * n + y.val < x.val * n + n := Nat.add_lt_add_left y.isLt _
                    _ = (x.val + 1) * n := by ring
                    _ ≤ n * n := Nat.mul_le_mul_right n x.isLt
                have hne_m : x.val * n + y.val ≠ m := by
                  intro hm_eq
                  rw [← heq] at hm_eq
                  have hx : x.val = u.val := by
                    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
                    have h1 : (x.val * n + y.val) / n = x.val := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn,
                        Nat.div_eq_of_lt y.isLt, Nat.zero_add]
                    have h2 : (u.val * n + v.val) / n = u.val := by
                      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn,
                        Nat.div_eq_of_lt v.isLt, Nat.zero_add]
                    rw [← h1, ← h2, hm_eq]
                  have hy : y.val = v.val := by rw [hx] at hm_eq; omega
                  exact hxyuv ⟨Fin.ext hx, Fin.ext hy⟩
                change cand.getD (x.val * n + y.val) false = true
                simp only [cand, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_range hidx, Option.map_some, Option.getD_some,
                  Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨hne_m, hxy⟩
            have hsol_cand : HasThreeDPTP (digraphOfBits n cand)
                ⟨inst.v₁, hv₁⟩ ⟨inst.v₂, hv₂⟩ ⟨inst.v₃, hv₃⟩ ⟨inst.v₄, hv₄⟩
                (if inst.parity then 1 else 0) :=
              (hasThreeDPTP_iff_ordered_dipath _ _ _ _ _ _).mpr
                ⟨P, pre, mid, suf, hP_cand, hpar, hPeq⟩
            exact hct ((decideThreeDPTP_eq_true_iff hcand_tw).mpr
              ⟨hv₁, hv₂, hv₃, hv₄, hsol_cand⟩)
    obtain ⟨hmin_sub, hmin_true, hmin_req⟩ := hinv (n * n) le_rfl
    set adjMin := pruneArcs w inst.n inst.adj inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity
    obtain ⟨_, _, _, _, hmin_sol⟩ := decideThreeDPTP_sound hmin_true
    obtain ⟨P, pre, mid, suf, hP, hPpar, hPeq⟩ :=
      (hasThreeDPTP_iff_ordered_dipath _ _ _ _ _ _).mp hmin_sol
    have honly : ∀ u v : Fin n, u ≠ v → adjMin.getD (u.val * n + v.val) false = true →
        IsConsecEdge u v P := by
      intro u v huv hbit
      have hidx : u.val * n + v.val < n * n := by
        calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left v.isLt _
          _ = (u.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n u.isLt
      exact hmin_req u v huv hidx hbit P pre mid suf hP hPpar hPeq
    have htrace : ((traceStep n adjMin inst.v₄)^[n] [inst.v₁]).reverse = P.map Fin.val :=
      traceStep_recovers_path hP honly
    have hndP : P.Nodup := hP.1
    have hnd_val : (P.map Fin.val).Nodup := hndP.map Fin.val_injective
    have hP_val : P.map Fin.val =
        pre.map Fin.val ++ inst.v₂ :: mid.map Fin.val ++ inst.v₃ :: suf.map Fin.val := by
      rw [hPeq]; simp [List.append_assoc]
    have hi2_eq : (P.map Fin.val).idxOf inst.v₂ = pre.length := by
      rw [hP_val]
      have hnot : inst.v₂ ∉ pre.map Fin.val := by
        rw [hP_val] at hnd_val
        have := List.nodup_append.mp (by simpa [List.append_assoc] using hnd_val)
        exact fun h ↦ this.2.2 inst.v₂ h inst.v₂ List.mem_cons_self rfl
      have h1 : ∀ l : List ℕ, inst.v₂ ∉ l →
          (l ++ inst.v₂ :: (mid.map Fin.val ++ inst.v₃ :: suf.map Fin.val)).idxOf inst.v₂ =
            l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hnl
          have hne : x ≠ inst.v₂ := fun h ↦ hnl (h ▸ List.mem_cons_self)
          rw [List.cons_append, List.idxOf_cons_ne _ hne,
            ih fun h ↦ hnl (List.mem_cons_of_mem _ h), List.length_cons]
      simpa [List.append_assoc] using h1 (pre.map Fin.val) hnot
    have hi3_eq : (P.map Fin.val).idxOf inst.v₃ = pre.length + 1 + mid.length := by
      rw [hP_val]
      have hnot : inst.v₃ ∉ pre.map Fin.val ++ inst.v₂ :: mid.map Fin.val := by
        rw [hP_val] at hnd_val
        have := List.nodup_append.mp hnd_val
        exact fun h ↦ this.2.2 inst.v₃ h inst.v₃ List.mem_cons_self rfl
      have h1 : ∀ l : List ℕ, inst.v₃ ∉ l →
          (l ++ inst.v₃ :: suf.map Fin.val).idxOf inst.v₃ = l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hnl
          have hne : x ≠ inst.v₃ := fun h ↦ hnl (h ▸ List.mem_cons_self)
          rw [List.cons_append, List.idxOf_cons_ne _ hne,
            ih fun h ↦ hnl (List.mem_cons_of_mem _ h), List.length_cons]
      have h2 := h1 (pre.map Fin.val ++ inst.v₂ :: mid.map Fin.val) hnot
      rw [List.length_append, List.length_cons, List.length_map, List.length_map] at h2
      rw [h2]; omega
    let Q₁ := pre ++ [⟨inst.v₂, hv₂⟩]
    let Q₂ := ⟨inst.v₂, hv₂⟩ :: mid ++ [⟨inst.v₃, hv₃⟩]
    let Q₃ := ⟨inst.v₃, hv₃⟩ :: suf
    have hP_inst : inst.toDigraph.IsDipath ⟨inst.v₁, hv₁⟩ ⟨inst.v₄, hv₄⟩ P :=
      isDipath_mono (fun _ _ h ↦ hmin_sub _ h) hP
    have hQ123 : IsThreeDPTP inst.toDigraph ⟨inst.v₁, hv₁⟩ ⟨inst.v₂, hv₂⟩ ⟨inst.v₃, hv₃⟩
        ⟨inst.v₄, hv₄⟩ (if inst.parity then 1 else 0) Q₁ Q₂ Q₃ := by
      have hnd_all := hP_inst.1
      rw [hPeq] at hnd_all
      have hQ1 : inst.toDigraph.IsDipath ⟨inst.v₁, hv₁⟩ ⟨inst.v₂, hv₂⟩ Q₁ := by
        have hP_split : P = Q₁ ++ (mid ++ ⟨inst.v₃, hv₃⟩ :: suf) := by
          rw [hPeq]; simp [Q₁, List.append_assoc]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (List.nodup_append.mp (hP_split ▸ hP_inst.1)).1
        · have hh := hP_inst.2.1
          rw [hP_split, List.head?_append_of_ne_nil _ (by simp [Q₁])] at hh
          exact hh
        · simp [Q₁]
        · exact (List.isChain_append.mp (hP_split ▸ hP_inst.2.2.2)).1
      have hQ2 : inst.toDigraph.IsDipath ⟨inst.v₂, hv₂⟩ ⟨inst.v₃, hv₃⟩ Q₂ := by
        have hP_split : P = pre ++ (Q₂ ++ suf) := by
          rw [hPeq]; simp [Q₂, List.append_assoc]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (List.nodup_append.mp (List.nodup_append.mp (hP_split ▸ hP_inst.1)).2.1).1
        · simp [Q₂]
        · rw [show Q₂ = (⟨inst.v₂, hv₂⟩ :: mid) ++ [⟨inst.v₃, hv₃⟩] from rfl,
            List.getLast?_append_of_ne_nil _ (by simp)]
          simp
        · exact (List.isChain_append.mp (List.isChain_append.mp (hP_split ▸ hP_inst.2.2.2)).2.1).1
      have hQ3 : inst.toDigraph.IsDipath ⟨inst.v₃, hv₃⟩ ⟨inst.v₄, hv₄⟩ Q₃ := by
        have hP_split : P = (pre ++ ⟨inst.v₂, hv₂⟩ :: mid) ++ Q₃ := by
          rw [hPeq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (List.nodup_append.mp (hP_split ▸ hP_inst.1)).2.1
        · simp [Q₃]
        · have hl := hP_inst.2.2.1
          rw [hP_split, List.getLast?_append_of_ne_nil _ (by simp [Q₃])] at hl
          exact hl
        · exact (List.isChain_append.mp (hP_split ▸ hP_inst.2.2.2)).2.1
      have h12 : ∀ x, x ∈ Q₁ → x ∈ Q₂ → x = ⟨inst.v₂, hv₂⟩ := by
        intro x hx1 hx2
        simp only [Q₁, Q₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with hxp | rfl
        · exfalso
          have hnd1 := List.nodup_append.mp (by simpa [List.append_assoc] using hnd_all)
          rcases hx2 with (rfl | hxm) | rfl
          · exact hnd1.2.2 _ hxp _ List.mem_cons_self rfl
          · exact hnd1.2.2 _ hxp _ (List.mem_cons_of_mem _ (List.mem_append_left _ hxm)) rfl
          · exact hnd1.2.2 _ hxp _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl
        · rfl
      have h23 : ∀ x, x ∈ Q₂ → x ∈ Q₃ → x = ⟨inst.v₃, hv₃⟩ := by
        intro x hx2 hx3
        simp only [Q₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx2
        rcases hx2 with (rfl | hxm) | rfl
        · exfalso
          have hnd2 := List.nodup_append.mp hnd_all
          exact hnd2.2.2 _ (List.mem_append_right _ List.mem_cons_self) _ hx3 rfl
        · exfalso
          have hnd2 := List.nodup_append.mp hnd_all
          exact hnd2.2.2 _ (List.mem_append_right _ (List.mem_cons_of_mem _ hxm)) _ hx3 rfl
        · rfl
      have h13 : ∀ x, x ∈ Q₁ → x ∈ Q₃ → False := by
        intro x hx1 hx3
        have hnd2 := List.nodup_append.mp hnd_all
        have hx_left : x ∈ pre ++ ⟨inst.v₂, hv₂⟩ :: mid := by
          simp only [Q₁, List.mem_append, List.mem_singleton] at hx1
          rcases hx1 with hxp | rfl
          · exact List.mem_append_left _ hxp
          · exact List.mem_append_right _ List.mem_cons_self
        exact hnd2.2.2 x hx_left x hx3 rfl
      have hpar_eq : pathParity Q₁ + pathParity Q₂ + pathParity Q₃ =
          if inst.parity then 1 else 0 := by
        rw [← hPpar, hPeq]
        simp only [Q₁, Q₂, Q₃, pathParity_eq_length, List.length_append, List.length_cons,
          List.length_nil]
        rw [← Nat.cast_add, ← Nat.cast_add]
        exact congrArg (Nat.cast : ℕ → ZMod 2) (by omega)
      exact ⟨hQ1, hQ2, hQ3, h12, h23, h13, hpar_eq⟩
    refine ⟨Q₁.map Fin.val, Q₂.map Fin.val, Q₃.map Fin.val, ?_,
      hv₁, hv₂, hv₃, hv₄, Q₁, Q₂, Q₃, rfl, rfl, rfl, hQ123⟩
    unfold searchThreeDPTP
    dsimp only
    simp only [hdec, ↓reduceIte]
    dsimp only [adjMin] at htrace
    rw [htrace, hi2_eq, hi3_eq]
    refine congrArg some (Prod.ext (Prod.ext ?_ ?_) ?_)
    · rw [hP_val]
      have h1 : (pre.map Fin.val ++ inst.v₂ :: (mid.map Fin.val ++ inst.v₃ :: suf.map Fin.val)).take
          (pre.length + 1) = pre.map Fin.val ++ [inst.v₂] := by
        rw [List.take_append, List.take_of_length_le (by rw [List.length_map]; omega),
          List.length_map]
        simp
      simpa [Q₁, List.append_assoc] using h1
    · rw [hP_val]
      have h1 : (pre.map Fin.val ++ inst.v₂ :: (mid.map Fin.val ++ inst.v₃ :: suf.map Fin.val)).drop
          pre.length = inst.v₂ :: (mid.map Fin.val ++ inst.v₃ :: suf.map Fin.val) := by
        rw [List.drop_append, List.drop_of_length_le (by rw [List.length_map]), List.length_map]
        simp
      have hsub_len : pre.length + 1 + mid.length - pre.length + 1 = mid.length + 2 := by omega
      rw [hsub_len]
      have h2 : (inst.v₂ :: (mid.map Fin.val ++ inst.v₃ :: suf.map Fin.val)).take
          (mid.length + 2) = inst.v₂ :: mid.map Fin.val ++ [inst.v₃] := by
        rw [List.take_succ_cons, List.take_append,
          List.take_of_length_le (by rw [List.length_map]; omega), List.length_map,
          Nat.add_sub_cancel_left]
        simp
      simpa [Q₂, List.append_assoc, h1] using h2
    · rw [hP_val]
      have hlen_l : (pre.map Fin.val ++ inst.v₂ :: mid.map Fin.val).length =
          pre.length + 1 + mid.length := by
        simp only [List.length_append, List.length_cons, List.length_map]
        omega
      have h3 : ((pre.map Fin.val ++ inst.v₂ :: mid.map Fin.val) ++
          inst.v₃ :: suf.map Fin.val).drop (pre.length + 1 + mid.length) =
          inst.v₃ :: suf.map Fin.val := by
        rw [List.drop_append, List.drop_of_length_le (by rw [hlen_l]), hlen_l, Nat.sub_self,
          List.drop_zero, List.nil_append]
      simpa [Q₃, List.append_assoc] using h3

private theorem cpt_pruneArcs (w : ℕ) :
    ComputableInPolyTime
      (fun x : ThreeDPTPInstance ↦ pruneArcs w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄ x.parity)
      encThreeDPTP encBits := by
  unfold pruneArcs
  dsimp only
  have hnn : ComputableInPolyTime (fun x : ThreeDPTPInstance ↦ x.n * x.n)
      encThreeDPTP encUnary := unary_mul' encThreeDPTP_n encThreeDPTP_n
  have hinit : ComputableInPolyTime
      (fun x : ThreeDPTPInstance ↦ (List.range (x.n * x.n)).map fun j ↦ x.adj.getD j false)
      encThreeDPTP encBits := by
    refine mapToBitsWithInput (range.comp hnn) ?_
    exact bitsGetDWithInput (encThreeDPTP_adj.comp (fst encThreeDPTP encUnary))
      (snd encThreeDPTP encUnary) false
  have hstep : ComputableInPolyTime
      (fun p : (ThreeDPTPInstance × List Bool) × ℕ ↦
        let cand := (List.range (p.1.1.n * p.1.1.n)).map fun j ↦
          decide (j ≠ p.2) && p.1.2.getD j false
        if decideThreeDPTP w p.1.1.n cand p.1.1.v₁ p.1.1.v₂ p.1.1.v₃ p.1.1.v₄ p.1.1.parity = true
        then cand else p.1.2)
      (encPair (encPair encThreeDPTP encBits) encUnary) encBits := by
    let encP := encPair (encPair encThreeDPTP encBits) encUnary
    let hp := fst (encPair encThreeDPTP encBits) encUnary
    let hx := hp.fst'
    let hcur := hp.snd'
    let hk := snd (encPair encThreeDPTP encBits) encUnary
    have hcand : ComputableInPolyTime
        (fun p : (ThreeDPTPInstance × List Bool) × ℕ ↦
          (List.range (p.1.1.n * p.1.1.n)).map fun j ↦ decide (j ≠ p.2) && p.1.2.getD j false)
        encP encBits := by
      refine mapToBitsWithInput (range.comp (hnn.comp hx)) ?_
      let hq := fst encP encUnary
      let hj := snd encP encUnary
      exact cpt_and' (decide_ne hj (hk.comp hq)) (bitsGetDWithInput (hcur.comp hq) hj false)
    have hinst' := encThreeDPTP_mk (encThreeDPTP_n.comp hx) hcand
      (encThreeDPTP_v₁.comp hx) (encThreeDPTP_v₂.comp hx)
      (encThreeDPTP_v₃.comp hx) (encThreeDPTP_v₄.comp hx) (encThreeDPTP_parity.comp hx)
    have hdec := (computableInPolyTime_decideThreeDPTP w).comp hinst'
    exact ite' hdec hcand hcur
  refine foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encBits) id' (range.comp hnn) hinit hstep
    (growth := fun x ↦ x.n * x.n) hnn.polyBounded ?_
  intro x state _ _
  simp only [encBits_apply]
  split_ifs <;> simp

private theorem cpt_traceStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × List ℕ ↦ traceStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) encUnary) (encList encUnary))
      (encList encUnary) := by
  unfold traceStep
  dsimp only
  let encPar := encPair (encPair encUnary encBits) encUnary
  let encAll := encPair encPar (encList encUnary)
  let hpar := fst encPar (encList encUnary)
  let hacc := snd encPar (encList encUnary)
  let hn := hpar.fst'.fst'
  let hadj := hpar.fst'.snd'
  let hv4 := hpar.snd'
  have hcur := listHeadDWithInput hacc (const 0)
  refine ite' ((listIsEmpty' encUnary).comp hacc) hacc ?_
  refine cpt_ite_prop' (decide_eq' hcur hv4) hacc ?_
  have hfind : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × List ℕ ↦
        (List.range p.1.1.1).find? fun nxt ↦
          decide (p.2.headD 0 ≠ nxt) && p.1.1.2.getD (p.2.headD 0 * p.1.1.1 + nxt) false)
      encAll (encOption encUnary) := by
    refine findWithInput (range.comp hn) ?_
    let hq := fst encAll encUnary
    let hnxt := snd encAll encUnary
    have hidx := unary_add' (unary_mul' (hcur.comp hq) (hn.comp hq)) hnxt
    exact cpt_and' (decide_ne (hcur.comp hq) hnxt)
      (bitsGetDWithInput (hadj.comp hq) hidx false)
  exact optionElimWithInput hfind hacc
    ((cons encUnary).comp ((snd encAll encUnary).prod (hacc.comp (fst encAll encUnary))))

/-- **`Lemma lem:3dpp` (Part 1 — Bounded-treewidth `3-DPTP` search is polynomial time)**: for every
fixed treewidth bound `w : ℕ`, `searchThreeDPTP w` is computable in polynomial time. -/
theorem lem_3dpp_btw_search_polyTime (w : ℕ) :
    ComputableInPolyTime (searchThreeDPTP w) encThreeDPTP
      (encOption (encPair (encPair (encList encUnary) (encList encUnary)) (encList encUnary))) := by
  unfold searchThreeDPTP
  refine ite' (computableInPolyTime_decideThreeDPTP w) ?_ (const none)
  have hadj := cpt_pruneArcs w
  have htrace_rev : ComputableInPolyTime
      (fun x : ThreeDPTPInstance ↦
        (traceStep x.n (pruneArcs w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄ x.parity) x.v₄)^[x.n] [x.v₁])
      encThreeDPTP (encList encUnary) := by
    have hpar : ComputableInPolyTime
        (fun x : ThreeDPTPInstance ↦
          ((x.n, pruneArcs w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄ x.parity), x.v₄))
        encThreeDPTP (encPair (encPair encUnary encBits) encUnary) :=
      (encThreeDPTP_n.prod hadj).prod encThreeDPTP_v₄
    have hinit : ComputableInPolyTime (fun x : ThreeDPTPInstance ↦ [x.v₁])
        encThreeDPTP (encList encUnary) :=
      (cons encUnary).comp (encThreeDPTP_v₁.prod (const []))
    have hbound_cpt : ComputableInPolyTime
        (fun x : ThreeDPTPInstance ↦ (x.n + 1) * (2 * (x.v₁ + x.n) + 1))
        encThreeDPTP encUnary :=
      unary_mul' (unary_add' encThreeDPTP_n (const 1))
        (unary_add' (unary_mul' (const 2) (unary_add' encThreeDPTP_v₁ encThreeDPTP_n)) (const 1))
    exact iterateWith (α := ThreeDPTPInstance) (β := List ℕ) (π := (ℕ × List Bool) × ℕ)
      (encIn := encThreeDPTP) (encState := encList encUnary)
      (encPar := encPair (encPair encUnary encBits) encUnary)
      (par := fun x : ThreeDPTPInstance ↦
        ((x.n, pruneArcs w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄ x.parity), x.v₄))
      (count := fun x : ThreeDPTPInstance ↦ x.n)
      (init := fun x : ThreeDPTPInstance ↦ [x.v₁])
      (step := fun p : (ℕ × List Bool) × ℕ ↦ traceStep p.1.1 p.1.2 p.2)
      hpar encThreeDPTP_n hinit cpt_traceStep
      (bound := fun x ↦ (x.n + 1) * (2 * (x.v₁ + x.n) + 1)) hbound_cpt.polyBounded fun x i hi ↦ by
      dsimp only
      have hstate : ∀ k,
          let s :=
            (traceStep x.n (pruneArcs w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄ x.parity) x.v₄)^[k] [x.v₁]
          s.length ≤ k + 1 ∧ ∀ a ∈ s, a ≤ x.v₁ + x.n := by
        intro k
        induction k with
        | zero =>
          simp only [Function.iterate_zero_apply]
          exact ⟨le_rfl, fun a ha ↦ by simp only [List.mem_singleton] at ha; omega⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          set s := (traceStep x.n (pruneArcs w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄ x.parity) x.v₄)^[k]
            [x.v₁]
          unfold traceStep
          dsimp only
          split_ifs
          · exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩
          · exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩
          · cases hf : (List.range x.n).find? _ with
            | none => exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩
            | some nxt =>
              have hlt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
              simp only [Option.elim_some, List.length_cons, List.mem_cons]
              exact ⟨Nat.succ_le_succ ih.1, fun a ha ↦ by
                rcases ha with rfl | ha'
                · omega
                · exact ih.2 a ha'⟩
      obtain ⟨hlen, hmem⟩ := hstate i
      refine (length_encList_le encUnary _ (fun a ha ↦ by
        simp only [encUnary_apply, List.length_replicate]; exact hmem a ha)).trans ?_
      exact Nat.mul_le_mul_right _ (by omega)
  have hpath := (listReverse encUnary).comp htrace_rev
  have hi₂ := idxOfWithInput hpath encThreeDPTP_v₂
  have hi₃ := idxOfWithInput hpath encThreeDPTP_v₃
  have hP₁ := listTakeWithInput hpath (unary_add' hi₂ (const 1))
  have hP₂ := listTakeWithInput (listDropWithInput hpath hi₂)
    (unary_add' (unary_sub' hi₃ hi₂) (const 1))
  have hP₃ := listDropWithInput hpath hi₃
  exact (optionSome _).comp ((hP₁.prod hP₂).prod hP₃)

/-- Instantiation of the vertex-deletion search-to-decision reduction `findThreeDPTP`
(`SearchToDecision.lean`) using `decideThreeDPTP w` as the bounded-treewidth decision oracle. -/
theorem lem_3dpp_btw_findThreeDPTP_bridge {w n : ℕ} (G : Digraph (Fin n))
    (v₁ v₂ v₃ v₄ : Fin n) (p : ZMod 2)
    (hsol : HasThreeDPTP G v₁ v₂ v₃ v₄ p) :
    let adjOf (H : Digraph (Fin n)) : List Bool :=
      (List.range (n * n)).map fun idx ↦
        @decide (∃ (h1 : idx / n < n) (h2 : idx % n < n), H.Adj ⟨idx / n, h1⟩ ⟨idx % n, h2⟩)
          (Classical.propDecidable _)
    let oracle3 (H : Digraph (Fin n)) (a b c d : Fin n) (q : ZMod 2) : Bool :=
      @ite _ ((underlyingGraph H).HasTreewidthLe w) (Classical.propDecidable _)
        (decideThreeDPTP w n (adjOf H) a.val b.val c.val d.val (decide (q = 1)))
        (@decide (HasThreeDPTP H a b c d q) (Classical.propDecidable _))
    let oracle2 (H : Digraph (Fin n)) (a b c : Fin n) (q : ZMod 2) : Bool :=
      @decide (HasTwoDPTP H a b c q) (Classical.propDecidable _)
    let oracle1 (H : Digraph (Fin n)) (a b : Fin n) (q : ZMod 2) : Bool :=
      @decide (HasParityPath H a b q) (Classical.propDecidable _)
    ∃ P₁ P₂ P₃,
      findThreeDPTP oracle3 oracle2 oracle1 (List.finRange n) n G v₁ v₂ v₃ v₄ p =
        some (P₁, P₂, P₃) ∧
      IsThreeDPTP G v₁ v₂ v₃ v₄ p P₁ P₂ P₃ := by
  classical
  dsimp only
  refine findThreeDPTP_correct (V := Fin n) ?_ (fun _ _ _ _ _ ↦ decide_eq_true_iff)
    (fun _ _ _ _ ↦ decide_eq_true_iff) (fun v ↦ List.mem_finRange v) n G v₁ v₂ v₃ v₄ p
    (by simp) hsol
  intro H a b c d q
  split_ifs with hHtw
  · let adjH : List Bool := (List.range (n * n)).map fun idx ↦
      @decide (∃ (h1 : idx / n < n) (h2 : idx % n < n), H.Adj ⟨idx / n, h1⟩ ⟨idx % n, h2⟩)
        (Classical.propDecidable _)
    have hH_eq : digraphOfBits n adjH = H := by
      ext u v
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
      have hidx : u.val * n + v.val < n * n := by
        calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left v.isLt _
          _ = (u.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n u.isLt
      have hdiv : (u.val * n + v.val) / n = u.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt v.isLt,
          Nat.zero_add]
      have hmod : (u.val * n + v.val) % n = v.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
      change (adjH.getD (u.val * n + v.val) false = true) ↔ H.Adj u v
      simp only [adjH, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hidx, Option.map_some, Option.getD_some, hdiv, hmod, decide_eq_true_iff]
      exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨u.isLt, v.isLt, hadj⟩⟩
    have htw' : (underlyingGraph (digraphOfBits n adjH)).HasTreewidthLe w := by
      rw [hH_eq]; exact hHtw
    change decideThreeDPTP w n adjH a.val b.val c.val d.val (decide (q = 1)) = true ↔ _
    rw [decideThreeDPTP_eq_true_iff htw', hH_eq]
    have hq_eq : (if decide (q = 1) = true then (1 : ZMod 2) else 0) = q := by
      have hzm2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hzm2 q with rfl | rfl <;> decide
    rw [hq_eq]
    exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨a.isLt, b.isLt, c.isLt, d.isLt, h⟩⟩
  · exact decide_eq_true_iff

/-! ### 3. Non-vacuity witness on a treewidth-`≤ 1` directed path -/

/-- Concrete 4-vertex directed path `0 → 1 → 2 → 3` with target odd parity (`true`). -/
@[expose] def path4Inst : ThreeDPTPInstance where
  n := 4
  adj := (List.range 16).map fun idx ↦
    decide (idx = 1) || decide (idx = 6) || decide (idx = 11)
  v₁ := 0
  v₂ := 1
  v₃ := 2
  v₄ := 3
  parity := true

/-- Unconditional non-vacuity witness for `BoundedTWThreeDPTPInstance 1`,
`boundedTWThreeDPTPLang 1`, `decideThreeDPTPInst 1`, and `searchThreeDPTP 1`: the directed path
`0 → 1 → 2 → 3` has treewidth at most `1`, admits an odd `3-DPTP` solution, and is accepted with an
explicitly reconstructed triple `([0, 1], [1, 2], [2, 3])`. -/
theorem btwThreeDPTP_nonvacuous_witness :
    ∃ x : BoundedTWThreeDPTPInstance 1,
      x.1 = path4Inst ∧
      x ∈ boundedTWThreeDPTPLang 1 ∧
      decideThreeDPTPInst 1 x.1 = true ∧
      searchThreeDPTP 1 x.1 = some (([0, 1], [1, 2]), [2, 3]) := by
  have htw : (underlyingGraph path4Inst.toDigraph).HasTreewidthLe 1 := by
    change (underlyingGraph (digraphOfBits 4 path4Inst.adj)).HasTreewidthLe 1
    have heq : underlyingGraph (digraphOfBits 4 path4Inst.adj) = SimpleGraph.pathGraph 4 := by
      ext u v
      change (u ≠ v ∧ (path4Inst.adj.getD (u.val * 4 + v.val) false = true ∨
        path4Inst.adj.getD (v.val * 4 + u.val) false = true)) ↔ (SimpleGraph.pathGraph 4).Adj u v
      rw [SimpleGraph.pathGraph_adj]
      fin_cases u <;> fin_cases v <;> decide
    rw [heq, ← SimpleGraph.treewidth_le_iff, SimpleGraph.treewidth_le_one_iff_isAcyclic]
    exact SimpleGraph.isAcyclic_pathGraph 4
  have hadj4 : ∀ u v : Fin 4, (digraphOfBits 4 path4Inst.adj).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by
    intro u v
    change (path4Inst.adj.getD (u.val * 4 + v.val) false = true) ↔ _
    fin_cases u <;> fin_cases v <;> decide
  have hsol : HasThreeDPTP (digraphOfBits 4 path4Inst.adj) 0 1 2 3 1 := by
    refine ⟨[0, 1], [1, 2], [2, 3], ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
    · exact isDipath_pair (by decide) ((hadj4 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
    · exact isDipath_pair (by decide) ((hadj4 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact isDipath_pair (by decide) ((hadj4 2 3).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · intro x h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all
    · intro x h2 h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2 h3
      rcases h2 with rfl | rfl <;> rcases h3 with h | h <;> simp_all
    · intro x h1 h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h3
      rcases h1 with rfl | rfl <;> rcases h3 with h | h <;> simp_all
  have hmem : (⟨path4Inst, htw⟩ : BoundedTWThreeDPTPInstance 1) ∈ boundedTWThreeDPTPLang 1 :=
    ⟨(by decide : path4Inst.v₁ < path4Inst.n), (by decide : path4Inst.v₂ < path4Inst.n),
      (by decide : path4Inst.v₃ < path4Inst.n), (by decide : path4Inst.v₄ < path4Inst.n), hsol⟩
  have hdec : decideThreeDPTPInst 1 path4Inst = true :=
    (decideThreeDPTP_eq_true_iff htw).mpr hmem
  obtain ⟨P₁, P₂, P₃, hsearch, _, _, _, _, Q₁, Q₂, Q₃, hQ1m, hQ2m, hQ3m,
      hQ1, hQ2, hQ3, _, _, _, _⟩ :=
    (lem_3dpp_btw_search_correct path4Inst htw).mpr hmem
  let Q₁' : List (Fin 4) := Q₁
  let Q₂' : List (Fin 4) := Q₂
  let Q₃' : List (Fin 4) := Q₃
  have hQ1' : (digraphOfBits 4 path4Inst.adj).IsDipath (0 : Fin 4) 1 Q₁' := hQ1
  have hQ2' : (digraphOfBits 4 path4Inst.adj).IsDipath (1 : Fin 4) 2 Q₂' := hQ2
  have hQ3' : (digraphOfBits 4 path4Inst.adj).IsDipath (2 : Fin 4) 3 Q₃' := hQ3
  have hQ1eq : Q₁' = [0, 1] := by
    have hnd := hQ1'.1; have hh := hQ1'.2.1; have hl := hQ1'.2.2.1; have hc := hQ1'.2.2.2
    rcases Q₁' with _ | ⟨a, rest⟩
    · simp at hh
    have ha : a = 0 := Option.some.inj hh; subst ha
    rcases rest with _ | ⟨b, bs⟩
    · simp at hl
    have hab := (hadj4 0 b).mp (List.isChain_cons_cons.mp hc).1
    have hb : b = 1 := by rcases hab with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | rfl | cases h
    subst hb
    rcases bs with _ | ⟨c, cs⟩
    · rfl
    · exfalso
      have hbc := (hadj4 1 c).mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
      have hc2 : c = 2 := by rcases hbc with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first | rfl | cases h
      subst hc2
      have h1in : (1 : Fin 4) ∈ (2 : Fin 4) :: cs := List.mem_of_getLast? (by simpa using hl)
      exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 h1in
  have hQ2eq : Q₂' = [1, 2] := by
    have hnd := hQ2'.1; have hh := hQ2'.2.1; have hl := hQ2'.2.2.1; have hc := hQ2'.2.2.2
    rcases Q₂' with _ | ⟨a, rest⟩
    · simp at hh
    have ha : a = 1 := Option.some.inj hh; subst ha
    rcases rest with _ | ⟨b, bs⟩
    · simp at hl
    have hab := (hadj4 1 b).mp (List.isChain_cons_cons.mp hc).1
    have hb : b = 2 := by rcases hab with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first | rfl | cases h
    subst hb
    rcases bs with _ | ⟨c, cs⟩
    · rfl
    · exfalso
      have hbc := (hadj4 2 c).mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
      have hc3 : c = 3 := by rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first | rfl | cases h
      subst hc3
      have h2in : (2 : Fin 4) ∈ (3 : Fin 4) :: cs := List.mem_of_getLast? (by simpa using hl)
      exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 h2in
  have hQ3eq : Q₃' = [2, 3] := by
    have hh := hQ3'.2.1; have hl := hQ3'.2.2.1; have hc := hQ3'.2.2.2
    rcases Q₃' with _ | ⟨a, rest⟩
    · simp at hh
    have ha : a = 2 := Option.some.inj hh; subst ha
    rcases rest with _ | ⟨b, bs⟩
    · simp at hl
    have hab := (hadj4 2 b).mp (List.isChain_cons_cons.mp hc).1
    have hb : b = 3 := by rcases hab with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first | rfl | cases h
    subst hb
    rcases bs with _ | ⟨c, _⟩
    · rfl
    · exfalso
      have hbc := (hadj4 3 c).mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
      rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hP1 : P₁ = [0, 1] := by
    have : Q₁'.map Fin.val = P₁ := hQ1m; rw [hQ1eq] at this; exact this.symm
  have hP2 : P₂ = [1, 2] := by
    have : Q₂'.map Fin.val = P₂ := hQ2m; rw [hQ2eq] at this; exact this.symm
  have hP3 : P₃ = [2, 3] := by
    have : Q₃'.map Fin.val = P₃ := hQ3m; rw [hQ3eq] at this; exact this.symm
  rw [hP1, hP2, hP3] at hsearch
  exact ⟨⟨path4Inst, htw⟩, rfl, hmem, hdec, hsearch⟩

end BoundedTreewidthSearch

end Papers.arxiv_2407_00237
