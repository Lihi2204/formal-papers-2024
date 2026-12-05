module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Casteigts, Nils Morawietz, Petra
   Wolf, "Distance to Transitivity: New Parameters for Taming Reachability in Temporal Graphs",
   arXiv:2406.19514, https://arxiv.org/abs/2406.19514. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Papers.arxiv_2406_19514.Defs

import CslibFrontier.Computability.Complexity.Problems.Clique.OfAdj
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Polynomial Parameter Transformations and OR-Cross-Composition into Partite-VC `Clique`

Under standard Lean axioms, this module formalizes the polynomial-parameter-transformation
combinators and the unconditional OR-cross-composition from `Cslib.Complexity.Clique` into
`(k - 1)`-partite-vertex-cover `Clique` (`PartiteVCClique`, `Main-Transitivity.tex:701–704,
738–744`) used to establish the kernelization lower bounds of Section 3.2 of `arXiv:2406.19514`.
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

private theorem headD_mem_of_ne_nil {α : Type*} (d : α) {l : List α} (h : l ≠ []) :
    l.headD d ∈ l := by
  cases l with
  | nil => contradiction
  | cons _ _ => simp

private theorem mem_ofAdj_distinctVertices {V : Type} (vs : List V) (adj : V → V → Bool)
    {i : ℕ} : i ∈ (Graph.ofAdj vs adj).distinctVertices ↔ i < vs.length := by
  rw [Graph.mem_distinctVertices]
  exact List.mem_range

/-! ### Polynomial Parameter Transformations and Cross-Composition Transfer -/

/-- A *polynomial parameter transformation* from `(A, κA)` to `(B, κB)` with parameter bound `g`
(Bodlaender–Thomassé–Yeo 2011; Cygan et al. 2015, Definition 15.13). -/
structure IsPolyParamTransformation {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (A : Set α) (B : Set β) (f : α → β) (g : ℕ → ℕ) : Prop where
  /-- Polynomial-time computability of the reduction. -/
  polyTime : ComputableInPolyTime f encA encB
  /-- Exact preservation of problem membership. -/
  mem_iff : ∀ a, a ∈ A ↔ f a ∈ B
  /-- Parameter bound `κB (f a) ≤ g (κA a)`. -/
  parameter_le : ∀ a, κB (f a) ≤ g (κA a)

/-- Existence of a polynomial parameter transformation with polynomially bounded `g`. -/
@[expose] def PolyParamReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (A : Set α) (B : Set β) : Prop :=
  ∃ (f : α → β) (g : ℕ → ℕ), PolynomiallyBounded g ∧
    IsPolyParamTransformation encA encB κA κB A B f g

/-- Composing an OR-cross-composition into `(B, κB)` with a polynomial parameter transformation into
`(C, κC)` yields an OR-cross-composition into `(C, κC)`. -/
theorem orCrossComposes_trans_polyParamReducible {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {A : Set α} {κB : β → ℕ} {B : Set β} {κC : γ → ℕ} {C : Set γ}
    (hAB : ORCrossComposes encA A encB κB B)
    (hBC : PolyParamReducible encB encC κB κC B C) :
    ORCrossComposes encA A encC κC C := by
  obtain ⟨r, F, g₁, hr, hg₁, hF⟩ := hAB
  obtain ⟨f, g₂, hg₂, hf⟩ := hBC
  obtain ⟨c₁, d₁, hc₁⟩ := polynomiallyBounded_iff_le.mp hg₁
  obtain ⟨c₂, d₂, hc₂⟩ := polynomiallyBounded_iff_le.mp hg₂
  refine ⟨r, f ∘ F, fun m ↦ c₂ * (c₁ * (m + 1) ^ d₁ + 1) ^ d₂, hr, by fun_prop,
    ⟨hf.polyTime.comp hF.polyTime,
      fun l hl hrel ↦ (hf.mem_iff (F l)).symm.trans (hF.mem_iff l hl hrel),
      fun n l hl hrel hlen ↦ ?_⟩⟩
  calc κC (f (F l))
      ≤ g₂ (κB (F l)) := hf.parameter_le (F l)
    _ ≤ c₂ * (κB (F l) + 1) ^ d₂ := hc₂ _
    _ ≤ c₂ * (g₁ (n + Nat.log 2 l.length) + 1) ^ d₂ :=
        Nat.mul_le_mul_left c₂
          (Nat.pow_le_pow_left (Nat.add_le_add_right (hF.parameter_le n l hl hrel hlen) 1) _)
    _ ≤ c₂ * (c₁ * (n + Nat.log 2 l.length + 1) ^ d₁ + 1) ^ d₂ :=
        Nat.mul_le_mul_left c₂
          (Nat.pow_le_pow_left (Nat.add_le_add_right (hc₁ _) 1) _)

/-! ### Partite-Vertex-Cover `Clique` and Unconditional OR-Cross-Composition from `Clique` -/

/-- `Clique` instance equipped with a partition `parts` of a vertex cover into `k - 1` independent
sets (`k > 6`), as in `Main-Transitivity.tex:738–744`. -/
@[ext]
structure PartiteVCCliqueInstance where
  /-- Input undirected graph `G = (V, E)`. -/
  graph : Graph
  /-- Target clique size `k`. -/
  k : ℕ
  /-- `k - 1` vertex lists forming independent sets whose union covers all edges of `graph`. -/
  parts : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `PartiteVCCliqueInstance`. -/
enc_structure encPartiteVCCliqueInstance : PartiteVCCliqueInstance where
  graph : encGraph,
  k : encNat,
  parts : (encList (encList encNat))

attribute [scoped fun_prop] encPartiteVCCliqueInstance_graph_polyTime
  encPartiteVCCliqueInstance_k_polyTime encPartiteVCCliqueInstance_parts_polyTime
  encPartiteVCCliqueInstance_mk_polyTime

/-- Distinct declared vertices of `J.graph` belonging to the union of `J.parts`. -/
def coverVerts (J : PartiteVCCliqueInstance) : List ℕ :=
  J.graph.distinctVertices.filter fun v ↦ J.parts.any fun P ↦ decide (v ∈ P)

theorem coverVerts_sublist (J : PartiteVCCliqueInstance) :
    coverVerts J <+ J.graph.distinctVertices := by
  exact List.filter_sublist

theorem nodup_coverVerts (J : PartiteVCCliqueInstance) : (coverVerts J).Nodup := by
  exact J.graph.nodup_distinctVertices.sublist List.filter_sublist

@[scoped fun_prop]
theorem computableInPolyTime_coverVerts :
    ComputableInPolyTime coverVerts encPartiteVCCliqueInstance (encList encNat) := by
  unfold coverVerts
  apply filterWithInput (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  apply anyWithInput
    (encPartiteVCCliqueInstance_parts_polyTime (fst encPartiteVCCliqueInstance encNat))
  exact decide_mem (snd (encPair encPartiteVCCliqueInstance encNat) (encList encNat))
    ((snd encPartiteVCCliqueInstance encNat).comp
      (fst (encPair encPartiteVCCliqueInstance encNat) (encList encNat)))

/-- Polynomial-time structural check that `J.k > 6`, `J.parts` has length `J.k - 1`, every part in
`J.parts` is independent in `J.graph`, and `coverVerts J` covers all edges of `J.graph`. -/
def isValidPartiteVC (J : PartiteVCCliqueInstance) : Bool :=
  decide (6 < J.k) &&
    decide (J.parts.length = J.k - 1) &&
    (J.parts.all fun P ↦ P.all fun u ↦ P.all fun v ↦ !J.graph.adjBool u v) &&
    VertexCover.isCover J.graph (coverVerts J)

theorem isValidPartiteVC_props {J : PartiteVCCliqueInstance} (h : isValidPartiteVC J = true) :
    6 < J.k ∧ VertexCover.isCover J.graph (coverVerts J) = true := by
  unfold isValidPartiteVC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.2⟩

@[scoped fun_prop]
theorem computableInPolyTime_isValidPartiteVC :
    ComputableInPolyTime isValidPartiteVC encPartiteVCCliqueInstance encBool := by
  unfold isValidPartiteVC
  have h1 : ComputableInPolyTime (fun J : PartiteVCCliqueInstance ↦ decide (6 < J.k))
      encPartiteVCCliqueInstance encBool :=
    binary_lt' (const 6) (encPartiteVCCliqueInstance_k_polyTime id')
  have h2 : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦ decide (J.parts.length = J.k - 1))
      encPartiteVCCliqueInstance encBool :=
    decide_eq'
      (unary_to_binary.comp
        ((length_list (encList encNat)).comp (encPartiteVCCliqueInstance_parts_polyTime id')))
      (binary_sub' (encPartiteVCCliqueInstance_k_polyTime id') (const 1))
  have h3 : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦
        J.parts.all fun P ↦ P.all fun u ↦ P.all fun v ↦ !J.graph.adjBool u v)
      encPartiteVCCliqueInstance encBool := by
    apply allWithInput (encPartiteVCCliqueInstance_parts_polyTime id')
    let encJP := encPair encPartiteVCCliqueInstance (encList encNat)
    apply allWithInput (snd encPartiteVCCliqueInstance (encList encNat))
    let encJPU := encPair encJP encNat
    apply allWithInput ((snd encPartiteVCCliqueInstance (encList encNat)).comp (fst encJP encNat))
    have hG := encPartiteVCCliqueInstance_graph_polyTime
      ((fst encPartiteVCCliqueInstance (encList encNat)).comp
        ((fst encJP encNat).comp (fst encJPU encNat)))
    have hu := (snd encJP encNat).comp (fst encJPU encNat)
    have hv := snd encJPU encNat
    exact bool_not.comp (Graph.computableInPolyTime_adjBool_comp hG hu hv)
  have h4 : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦ VertexCover.isCover J.graph (coverVerts J))
      encPartiteVCCliqueInstance encBool :=
    VertexCover.computableInPolyTime_isCover.comp
      ((encPartiteVCCliqueInstance_graph_polyTime id').prod computableInPolyTime_coverVerts)
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

/-- Parameterized language of valid `(k - 1)`-partite-vertex-cover `Clique` yes-instances. -/
@[expose] def PartiteVCClique : Set PartiteVCCliqueInstance :=
  {J | isValidPartiteVC J = true ∧ (⟨J.graph, J.k⟩ : CliqueInstance) ∈ Clique}

theorem mem_PartiteVCClique_iff {J : PartiteVCCliqueInstance} :
    J ∈ PartiteVCClique ↔
      isValidPartiteVC J = true ∧ (⟨J.graph, J.k⟩ : CliqueInstance) ∈ Clique :=
  Iff.rfl

/-- Parameter `|S| + k` of `PartiteVCCliqueInstance`. -/
@[expose] def partiteVCParam (J : PartiteVCCliqueInstance) : ℕ :=
  (coverVerts J).length + J.k

theorem partiteVCParam_eq (J : PartiteVCCliqueInstance) :
    partiteVCParam J = (coverVerts J).length + J.k :=
  rfl

/-- Binary-encoded list `[0, 1, ..., n - 1]` computed from unary `n`. -/
def rangeBin (n : ℕ) : List ℕ :=
  (List.range n).map id

theorem rangeBin_eq (n : ℕ) : rangeBin n = List.range n :=
  List.map_id _

@[scoped fun_prop]
theorem computableInPolyTime_rangeBin :
    ComputableInPolyTime rangeBin encUnary (encList encNat) := by
  unfold rangeBin
  fun_prop

private def instN (x : CliqueInstance) : ℕ :=
  x.graph.distinctVertices.length

private def instK0 (x : CliqueInstance) : ℕ :=
  ((rangeBin (instN x + 1)).filter fun j ↦ decide (j < x.m)).length

private theorem instK0_eq_min (x : CliqueInstance) :
    instK0 x = min (instN x + 1) x.m := by
  unfold instK0
  rw [rangeBin_eq]
  have hnd : ((List.range (instN x + 1)).filter fun j ↦ decide (j < x.m)).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  rw [← List.toFinset_card_of_nodup hnd]
  have hfin : ((List.range (instN x + 1)).filter fun j ↦ decide (j < x.m)).toFinset =
      Finset.range (min (instN x + 1) x.m) := by
    ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range]
    omega
  rw [hfin, Finset.card_range]

private def cliqueKey (x : CliqueInstance) : ℕ :=
  let s := instN x + instK0 x
  s * (s + 1) + instN x

private theorem cliqueKey_inj {x y : CliqueInstance} (h : cliqueKey x = cliqueKey y) :
    instN x = instN y ∧ instK0 x = instK0 y := by
  unfold cliqueKey at h
  dsimp only at h
  set a₁ := instN x
  set b₁ := instK0 x
  set a₂ := instN y
  set b₂ := instK0 y
  have hs : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      nlinarith [Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)]
    · have hle : a₂ + b₂ + 1 ≤ a₁ + b₁ := hgt
      nlinarith [Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)]
  rw [hs] at h
  omega

private theorem computableInPolyTime_instN :
    ComputableInPolyTime instN encCliqueInstance encUnary := by
  unfold instN
  exact (length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp (encCliqueInstance_graph_polyTime id'))

private theorem computableInPolyTime_instK0 :
    ComputableInPolyTime instK0 encCliqueInstance encUnary := by
  unfold instK0
  apply (length_list encNat).comp
  apply filterWithInput
    (computableInPolyTime_rangeBin.comp
      (unary_add.comp (computableInPolyTime_instN.prod (const 1))))
  exact binary_lt' (snd encCliqueInstance encNat)
    (encCliqueInstance_m_polyTime (fst encCliqueInstance encNat))

private theorem computableInPolyTime_cliqueKey :
    ComputableInPolyTime cliqueKey encCliqueInstance encUnary := by
  unfold cliqueKey
  have hs := unary_add.comp (computableInPolyTime_instN.prod computableInPolyTime_instK0)
  have hs1 := unary_add.comp (hs.prod (const 1))
  exact unary_add.comp ((unary_mul.comp (hs.prod hs1)).prod computableInPolyTime_instN)

/-- Fixed valid yes-instance (`K_7` with `k = 7` and `6` singleton cover parts). -/
def fixedYesPartiteVC : PartiteVCCliqueInstance where
  graph := ⟨List.range 7,
    (List.range 7).flatMap fun u ↦
      ((List.range 7).filter fun v ↦ decide (u ≠ v)).map fun v ↦ (u, v)⟩
  k := 7
  parts := [[0], [1], [2], [3], [4], [5]]

theorem fixedYesPartiteVC_k : fixedYesPartiteVC.k = 7 := by
  rfl

/-- Fixed valid no-instance (edgeless 7-vertex graph with `k = 7` and `6` empty cover parts). -/
def fixedNoPartiteVC : PartiteVCCliqueInstance where
  graph := ⟨List.range 7, []⟩
  k := 7
  parts := [[], [], [], [], [], []]

theorem fixedYesPartiteVC_mem : fixedYesPartiteVC ∈ PartiteVCClique := by
  refine ⟨by decide, ?_⟩
  rw [mem_Clique_iff]
  refine ⟨Finset.range 7, fun v hv ↦ by simpa [fixedYesPartiteVC] using hv, ?_⟩
  rw [SimpleGraph.isNClique_iff]
  refine ⟨fun u hu v hv huv ↦ ?_, Finset.card_range 7⟩
  rw [Graph.toSimpleGraph_adj]
  refine ⟨huv, Or.inl ?_⟩
  simp only [Finset.coe_range, Set.mem_Iio] at hu hv
  simp only [fixedYesPartiteVC, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨u, hu, v, ⟨hv, huv⟩, rfl, rfl⟩

private theorem fixedNoPartiteVC_valid_and_notMem :
    isValidPartiteVC fixedNoPartiteVC = true ∧ fixedNoPartiteVC ∉ PartiteVCClique := by
  refine ⟨by decide, ?_⟩
  rw [PartiteVCClique, Set.mem_ofPred_eq, mem_Clique_iff]
  rintro ⟨_, S, _, hcl⟩
  rw [SimpleGraph.isNClique_iff] at hcl
  have hcard7 : S.card = 7 := hcl.2
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hadj := hcl.1 hu hv huv
  rw [Graph.toSimpleGraph_adj] at hadj
  simp [fixedNoPartiteVC] at hadj

/-- Adjacency of `x` padded with `3` universal apex vertices at indices `N, N + 1, N + 2` over
`0 .. N + 2`. -/
private def paddedAdj (N : ℕ) (x : CliqueInstance) (u v : ℕ) : Bool :=
  decide (u < N + 3) && decide (v < N + 3) && decide (u ≠ v) &&
    (decide (N ≤ u) || decide (N ≤ v) ||
      x.graph.adjBool (x.graph.distinctVertices.getD u 0) (x.graph.distinctVertices.getD v 0))

private theorem paddedAdj_symm (N : ℕ) (x : CliqueInstance) (u v : ℕ) :
    paddedAdj N x u v = paddedAdj N x v u := by
  unfold paddedAdj
  have hsym : x.graph.adjBool (x.graph.distinctVertices.getD u 0)
      (x.graph.distinctVertices.getD v 0) =
      x.graph.adjBool (x.graph.distinctVertices.getD v 0)
      (x.graph.distinctVertices.getD u 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff]
    exact x.graph.toSimpleGraph.adj_comm _ _
  rw [hsym]
  by_cases hu : u < N + 3 <;> by_cases hv : v < N + 3 <;> by_cases hne : u = v
  · subst hne; simp
  · have hor : (decide (N ≤ u) || decide (N ≤ v)) = (decide (N ≤ v) || decide (N ≤ u)) :=
      Bool.or_comm _ _
    have hdec_ne : decide (u ≠ v) = decide (v ≠ u) := by
      rw [decide_eq_true hne, decide_eq_true (Ne.symm hne)]
    rw [hdec_ne, hor]
    simp [hu, hv]
  all_goals simp [hu, hv]

private theorem mem_Clique_iff_padded {x : CliqueInstance} {N k₀ : ℕ}
    (hN : x.graph.distinctVertices.length = N) (hk : x.m = k₀) :
    x ∈ Clique ↔
      ∃ C : Finset ℕ, C.card = k₀ + 3 ∧ (∀ u ∈ C, u < N + 3) ∧
        ∀ u ∈ C, ∀ v ∈ C, u ≠ v → paddedAdj N x u v = true := by
  classical
  set V := x.graph.distinctVertices
  have hnd : V.Nodup := x.graph.nodup_distinctVertices
  constructor
  · intro hx
    rw [mem_Clique_iff] at hx
    obtain ⟨S, hSV, hcl⟩ := hx
    rw [SimpleGraph.isNClique_iff] at hcl
    rcases hcl with ⟨hcl, hScard⟩
    let S_idx : Finset ℕ := S.image V.idxOf
    have hinj : Set.InjOn V.idxOf (S : Set ℕ) := by
      intro a ha b hb hab
      have haV : a ∈ V := Graph.mem_distinctVertices.mpr (hSV a ha)
      have hbV : b ∈ V := Graph.mem_distinctVertices.mpr (hSV b hb)
      exact (List.idxOf_inj haV).mp hab
    have hS_lt : ∀ i ∈ S_idx, i < N := by
      intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      rw [← hN]
      exact List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr (hSV a ha))
    let apex : Finset ℕ := {N, N + 1, N + 2}
    have hapex_card : apex.card = 3 := by
      have h1 : N ∉ ({N + 1, N + 2} : Finset ℕ) := by simp
      have h2 : N + 1 ∉ ({N + 2} : Finset ℕ) := by simp
      dsimp only [apex]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hdisj : Disjoint S_idx apex := by
      rw [Finset.disjoint_left]
      intro i hi hap
      have hlt := hS_lt i hi
      simp only [apex, Finset.mem_insert, Finset.mem_singleton] at hap
      omega
    refine ⟨S_idx ∪ apex, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, hScard, hk,
        hapex_card]
    · intro u hu
      rcases Finset.mem_union.mp hu with huS | huA
      · exact (hS_lt u huS).trans (by omega)
      · simp only [apex, Finset.mem_insert, Finset.mem_singleton] at huA; omega
    · intro u hu v hv huv
      have hu3 : u < N + 3 := by
        rcases Finset.mem_union.mp hu with h1 | h1
        · exact (hS_lt u h1).trans (by omega)
        · simp only [apex, Finset.mem_insert, Finset.mem_singleton] at h1; omega
      have hv3 : v < N + 3 := by
        rcases Finset.mem_union.mp hv with h1 | h1
        · exact (hS_lt v h1).trans (by omega)
        · simp only [apex, Finset.mem_insert, Finset.mem_singleton] at h1; omega
      unfold paddedAdj
      simp only [hu3, hv3, huv, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
        Bool.or_eq_true, decide_eq_true_eq]
      by_cases huN : N ≤ u
      · exact Or.inl (Or.inl huN)
      · by_cases hvN : N ≤ v
        · exact Or.inl (Or.inr hvN)
        · right
          have huS : u ∈ S_idx :=
            (Finset.mem_union.mp hu).resolve_right fun hA ↦ by
              simp only [apex, Finset.mem_insert, Finset.mem_singleton] at hA; omega
          have hvS : v ∈ S_idx :=
            (Finset.mem_union.mp hv).resolve_right fun hA ↦ by
              simp only [apex, Finset.mem_insert, Finset.mem_singleton] at hA; omega
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp huS
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvS
          have haV : a ∈ V := Graph.mem_distinctVertices.mpr (hSV a ha)
          have hbV : b ∈ V := Graph.mem_distinctVertices.mpr (hSV b hb)
          have ha_lt : V.idxOf a < V.length := List.idxOf_lt_length_of_mem haV
          have hb_lt : V.idxOf b < V.length := List.idxOf_lt_length_of_mem hbV
          rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt,
            List.getElem_idxOf ha_lt, List.getElem_idxOf hb_lt, Graph.adjBool_eq_true_iff]
          exact hcl ha hb fun hab ↦ huv (hab ▸ rfl)
  · rintro ⟨C, hCcard, hClt, hCadj⟩
    let C₀ : Finset ℕ := C.filter (· < N)
    let C₁ : Finset ℕ := C.filter (N ≤ ·)
    have hsplit : C.card = C₀.card + C₁.card := by
      have hunion : C₀ ∪ C₁ = C := by
        ext u
        dsimp only [C₀, C₁]
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hu ↦ if h : u < N then Or.inl ⟨hu, h⟩ else Or.inr ⟨hu, by omega⟩⟩
      have hdisj : Disjoint C₀ C₁ := by
        rw [Finset.disjoint_left]
        intro u hu0 hu1
        dsimp only [C₀, C₁] at hu0 hu1
        simp only [Finset.mem_filter] at hu0 hu1
        omega
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hC₁_sub : C₁ ⊆ {N, N + 1, N + 2} := by
      intro u hu
      dsimp only [C₁] at hu
      simp only [Finset.mem_filter] at hu
      have := hClt u hu.1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hC₁_le : C₁.card ≤ 3 :=
      (Finset.card_le_card hC₁_sub).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
    have hC₀_ge : k₀ ≤ C₀.card := by omega
    obtain ⟨D, hDC₀, hDcard⟩ := Finset.exists_subset_card_eq hC₀_ge
    let S : Finset ℕ := D.image fun i ↦ V.getD i 0
    have hinjD : Set.InjOn (fun i ↦ V.getD i 0) (D : Set ℕ) := by
      intro i hi j hj hij
      have hiN : i < V.length := hN ▸ (Finset.mem_filter.mp (hDC₀ hi)).2
      have hjN : j < V.length := hN ▸ (Finset.mem_filter.mp (hDC₀ hj)).2
      dsimp only at hij
      rw [List.getD_eq_getElem _ _ hiN, List.getD_eq_getElem _ _ hjN] at hij
      exact (hnd.getElem_inj_iff (hi := hiN) (hj := hjN)).mp hij
    rw [mem_Clique_iff]
    refine ⟨S, fun a ha ↦ ?_, ?_⟩
    · obtain ⟨i, hiD, rfl⟩ := Finset.mem_image.mp ha
      have hiN : i < V.length := hN ▸ (Finset.mem_filter.mp (hDC₀ hiD)).2
      rw [List.getD_eq_getElem _ _ hiN]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hiN)
    · rw [SimpleGraph.isNClique_iff]
      refine ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_image_of_injOn hinjD, hDcard, hk]⟩
      obtain ⟨i, hiD, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hjD, rfl⟩ := Finset.mem_image.mp hb
      have hiC₀ := Finset.mem_filter.mp (hDC₀ hiD)
      have hjC₀ := Finset.mem_filter.mp (hDC₀ hjD)
      have hij : i ≠ j := fun h ↦ hab (h ▸ rfl)
      have hpad := hCadj i hiC₀.1 j hjC₀.1 hij
      unfold paddedAdj at hpad
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpad
      rcases hpad.2 with (hge | hge) | hadj
      · omega
      · omega
      · exact (Graph.adjBool_eq_true_iff _ _ _).mp hadj

/-- Strictly ordered pairs `(a, b)` with `0 ≤ a < b < p`. -/
private def ordPairs (p : ℕ) : List (ℕ × ℕ) :=
  (rangeBin p).flatMap fun a ↦ ((rangeBin p).filter fun b ↦ decide (a < b)).map fun b ↦ (a, b)

private theorem mem_ordPairs {p : ℕ} {ab : ℕ × ℕ} :
    ab ∈ ordPairs p ↔ ab.1 < ab.2 ∧ ab.2 < p := by
  rcases ab with ⟨a, b⟩
  simp only [ordPairs, rangeBin_eq, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', _, b', ⟨hb, hab⟩, h1, h2⟩
    subst h1; subst h2
    exact ⟨hab, hb⟩
  · rintro ⟨hab, hb⟩
    exact ⟨a, hab.trans hb, b, ⟨hb, hab⟩, rfl, rfl⟩

private theorem nodup_ordPairs (p : ℕ) : (ordPairs p).Nodup := by
  unfold ordPairs
  rw [rangeBin_eq]
  refine List.nodup_flatMap.mpr ⟨fun a _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.sublist List.filter_sublist).map fun x y h ↦ (Prod.mk.inj h).2
  · refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab x hx1 hx2 ↦ ?_
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, heq⟩ := hx2
    exact hab (Prod.mk.inj heq).1.symm

private theorem six_le_length_ordPairs {p : ℕ} (hp : 4 ≤ p) :
    6 ≤ (ordPairs p).length := by
  let S6 : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
  have hcard : S6.card = 6 := by decide
  have hsub : S6 ⊆ (ordPairs p).toFinset := by
    intro ab hab
    rw [List.mem_toFinset, mem_ordPairs]
    simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hab
    rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [← List.toFinset_card_of_nodup (nodup_ordPairs p), ← hcard]
  exact Finset.card_le_card hsub

private theorem length_ordPairs_le (p : ℕ) : (ordPairs p).length ≤ p * p := by
  rw [← List.toFinset_card_of_nodup (nodup_ordPairs p)]
  have hsub : (ordPairs p).toFinset ⊆ Finset.range p ×ˢ Finset.range p := by
    intro ab hab
    rw [List.mem_toFinset, mem_ordPairs] at hab
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨hab.1.trans hab.2, hab.2⟩
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Off-diagonal ordered pairs `(u, v)` with `u, v < M` and `u ≠ v`. -/
private def ordPairsOffDiag (M : ℕ) : List (ℕ × ℕ) :=
  (rangeBin M).flatMap fun u ↦ ((rangeBin M).filter fun v ↦ decide (u ≠ v)).map fun v ↦ (u, v)

private theorem mem_ordPairsOffDiag {M : ℕ} {uv : ℕ × ℕ} :
    uv ∈ ordPairsOffDiag M ↔ uv.1 < M ∧ uv.2 < M ∧ uv.1 ≠ uv.2 := by
  rcases uv with ⟨u, v⟩
  simp only [ordPairsOffDiag, rangeBin_eq, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu, v', ⟨hv, huv⟩, h1, h2⟩
    subst h1; subst h2
    exact ⟨hu, hv, huv⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, hu, v, ⟨hv, huv⟩, rfl, rfl⟩

private theorem nodup_ordPairsOffDiag (M : ℕ) : (ordPairsOffDiag M).Nodup := by
  unfold ordPairsOffDiag
  rw [rangeBin_eq]
  refine List.nodup_flatMap.mpr ⟨fun u _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.sublist List.filter_sublist).map fun x y h ↦ (Prod.mk.inj h).2
  · refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab x hx1 hx2 ↦ ?_
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, heq⟩ := hx2
    exact hab (Prod.mk.inj heq).1.symm

private theorem length_ordPairsOffDiag_le (M : ℕ) :
    (ordPairsOffDiag M).length ≤ M * M := by
  rw [← List.toFinset_card_of_nodup (nodup_ordPairsOffDiag M)]
  have hsub : (ordPairsOffDiag M).toFinset ⊆ Finset.range M ×ˢ Finset.range M := by
    intro uv huv
    rw [List.mem_toFinset, mem_ordPairsOffDiag] at huv
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨huv.1, huv.2.1⟩
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Vertex type `(isSelector, ((a, b), (u, v)))` of the OR-cross-composition graph:
`false` tags edge-assignment cover vertices `((a, b), (u, v))` and `true` tags instance-selector
vertices `((r, 0), (0, 0))`. -/
private abbrev CrossVert : Type :=
  Bool × ((ℕ × ℕ) × (ℕ × ℕ))

private abbrev encCrossVert : CrossVert ↪ List Bool :=
  encPair encBool (encPair (encPair encNat encNat) (encPair encNat encNat))

private def vsCrossS (M p : ℕ) : List CrossVert :=
  (ordPairs p).flatMap fun ab ↦ (ordPairsOffDiag M).map fun uv ↦ (false, (ab, uv))

private def vsCrossW (L : ℕ) : List CrossVert :=
  (rangeBin L).map fun r ↦ (true, ((r, 0), (0, 0)))

private def vsCross (M p L : ℕ) : List CrossVert :=
  vsCrossS M p ++ vsCrossW L

private theorem mem_vsCrossS {M p : ℕ} {q : CrossVert} :
    q ∈ vsCrossS M p ↔
      q.1 = false ∧ q.2.1.1 < q.2.1.2 ∧ q.2.1.2 < p ∧
        q.2.2.1 < M ∧ q.2.2.2 < M ∧ q.2.2.1 ≠ q.2.2.2 := by
  constructor
  · intro h
    simp only [vsCrossS, List.mem_flatMap, mem_ordPairs, List.mem_map, mem_ordPairsOffDiag] at h
    rcases h with ⟨⟨x1, x2⟩, ⟨hx12, hxp⟩, ⟨y1, y2⟩, ⟨hy1, hy2, hyne⟩, rfl⟩
    exact ⟨rfl, hx12, hxp, hy1, hy2, hyne⟩
  · rcases q with ⟨b, ⟨⟨a₁, a₂⟩, ⟨u₁, u₂⟩⟩⟩
    rintro ⟨rfl, ha12, hap, hu1, hu2, hune⟩
    simp only [vsCrossS, List.mem_flatMap, mem_ordPairs, List.mem_map, mem_ordPairsOffDiag]
    exact ⟨(a₁, a₂), ⟨ha12, hap⟩, (u₁, u₂), ⟨hu1, hu2, hune⟩, rfl⟩

private theorem mem_vsCrossW {L : ℕ} {q : CrossVert} :
    q ∈ vsCrossW L ↔ q.1 = true ∧ q.2.1.1 < L ∧ q.2.1.2 = 0 ∧ q.2.2 = (0, 0) := by
  constructor
  · intro h
    simp only [vsCrossW, rangeBin_eq, List.mem_map, List.mem_range] at h
    rcases h with ⟨r', hr', rfl⟩
    exact ⟨rfl, hr', rfl, rfl⟩
  · rcases q with ⟨b, ⟨⟨r, z⟩, uv⟩⟩
    rintro ⟨rfl, hr, rfl, rfl⟩
    simp only [vsCrossW, rangeBin_eq, List.mem_map, List.mem_range]
    exact ⟨r, hr, rfl⟩

private theorem vsCross_false_props {M p L idx : ℕ} (hidx : idx < (vsCross M p L).length)
    (hf : (vsCross M p L)[idx].1 = false) :
    (vsCross M p L)[idx].2.1 ∈ ordPairs p ∧ idx < (vsCrossS M p).length := by
  unfold vsCross at hidx hf ⊢
  by_cases hlt : idx < (vsCrossS M p).length
  · refine ⟨?_, hlt⟩
    have hmem : (vsCrossS M p ++ vsCrossW L)[idx] ∈ vsCrossS M p := by
      rw [List.getElem_append_left hlt]
      exact List.getElem_mem hlt
    obtain ⟨_, h1, h2, _⟩ := mem_vsCrossS.mp hmem
    exact mem_ordPairs.mpr ⟨h1, h2⟩
  · exfalso
    have hge : (vsCrossS M p).length ≤ idx := Nat.le_of_not_lt hlt
    have hidxW : idx - (vsCrossS M p).length < (vsCrossW L).length := by
      rw [List.length_append] at hidx
      omega
    have hmemW : (vsCrossS M p ++ vsCrossW L)[idx] ∈ vsCrossW L := by
      rw [List.getElem_append_right hge]
      exact List.getElem_mem hidxW
    have htrue := (mem_vsCrossW.mp hmemW).1
    rw [hf] at htrue
    exact Bool.false_ne_true htrue

private def crossParts (vs : List CrossVert) (p : ℕ) : List (List ℕ) :=
  (ordPairs p).map fun ab ↦
    (vs.zipIdx.filter fun q ↦ (!q.1.1) && decide (q.1.2.1 = ab)).map Prod.snd

private theorem mem_coverVerts_ofAdj_iff (vs : List CrossVert)
    (adj : CrossVert → CrossVert → Bool) (k p idx : ℕ) :
    idx ∈ coverVerts ⟨Graph.ofAdj vs adj, k, crossParts vs p⟩ ↔
      ∃ (hidx : idx < vs.length), vs[idx].1 = false ∧ vs[idx].2.1 ∈ ordPairs p := by
  unfold coverVerts crossParts
  rw [List.mem_filter, mem_ofAdj_distinctVertices, List.any_eq_true]
  constructor
  · rintro ⟨hidx, P, hP, hidxP⟩
    rw [decide_eq_true_eq] at hidxP
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hP
    simp only [List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hidxP
    obtain ⟨pq, ⟨hget, hqf, hqab⟩, rfl⟩ := hidxP
    rcases pq with ⟨q, idx'⟩
    dsimp only at hget hqf hqab ⊢
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hget
    exact ⟨hidx, hqf, hqab ▸ hab⟩
  · rintro ⟨hidx, hqf, hab⟩
    refine ⟨hidx,
      (vs.zipIdx.filter fun q ↦ (!q.1.1) && decide (q.1.2.1 = vs[idx].2.1)).map Prod.snd,
      List.mem_map.mpr ⟨vs[idx].2.1, hab, rfl⟩, ?_⟩
    rw [decide_eq_true_eq, List.mem_map]
    refine ⟨(vs[idx], idx), ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hidx, rfl⟩),
      by simp [hqf]⟩

private theorem length_vsCrossS_le (M p : ℕ) :
    (vsCrossS M p).length ≤ (p * p) * (M * M) := by
  have hnd : (vsCrossS M p).Nodup := by
    unfold vsCrossS
    refine List.nodup_flatMap.mpr ⟨fun ab _ ↦ ?_, ?_⟩
    · exact (nodup_ordPairsOffDiag M).map fun x y h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2
    · refine (nodup_ordPairs p).pairwise_of_forall_ne fun a _ b _ hab x hx1 hx2 ↦ ?_
      simp only [List.mem_map] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, heq⟩ := hx2
      exact hab (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  rw [← List.toFinset_card_of_nodup hnd]
  let box := ((ordPairs p).toFinset ×ˢ (ordPairsOffDiag M).toFinset).map
    ⟨fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ (false, x), fun x y h ↦ (Prod.mk.inj h).2⟩
  have hsub : (vsCrossS M p).toFinset ⊆ box := by
    intro q hq
    rw [List.mem_toFinset, mem_vsCrossS] at hq
    rcases q with ⟨b, ⟨ab, uv⟩⟩
    rcases hq with ⟨rfl, hab1, hab2, huv1, huv2, huv3⟩
    simp only [box, Finset.mem_map, Finset.mem_product, List.mem_toFinset, mem_ordPairs,
      mem_ordPairsOffDiag]
    exact ⟨(ab, uv), ⟨⟨hab1, hab2⟩, ⟨huv1, huv2, huv3⟩⟩, rfl⟩
  calc (vsCrossS M p).toFinset.card
      ≤ box.card := Finset.card_le_card hsub
    _ = (ordPairs p).toFinset.card * (ordPairsOffDiag M).toFinset.card := by simp [box]
    _ = (ordPairs p).length * (ordPairsOffDiag M).length := by
        rw [List.toFinset_card_of_nodup (nodup_ordPairs p),
          List.toFinset_card_of_nodup (nodup_ordPairsOffDiag M)]
    _ ≤ (p * p) * (M * M) := Nat.mul_le_mul (length_ordPairs_le p) (length_ordPairsOffDiag_le M)

/-- Compatibility of two edge-assignment vertices in `vsCrossS`. -/
private def pairConsistent (ab₁ uv₁ ab₂ uv₂ : ℕ × ℕ) : Bool :=
  decide (ab₁ ≠ ab₂) &&
    (!decide (ab₁.1 = ab₂.1) || decide (uv₁.1 = uv₂.1)) &&
    (!decide (ab₁.1 = ab₂.2) || decide (uv₁.1 = uv₂.2)) &&
    (!decide (ab₁.2 = ab₂.1) || decide (uv₁.2 = uv₂.1)) &&
    (!decide (ab₁.2 = ab₂.2) || decide (uv₁.2 = uv₂.2))

private theorem pairConsistent_symm (ab₁ uv₁ ab₂ uv₂ : ℕ × ℕ) :
    pairConsistent ab₁ uv₁ ab₂ uv₂ = pairConsistent ab₂ uv₂ ab₁ uv₁ := by
  unfold pairConsistent
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  tauto

/-- Adjacency predicate of the OR-cross-composition graph. -/
private def crossAdj (l : List CliqueInstance) (N : ℕ) (q₁ q₂ : CrossVert) : Bool :=
  if q₁.1 then
    if q₂.1 then false
    else paddedAdj N (l.getD q₁.2.1.1 default) q₂.2.2.1 q₂.2.2.2
  else
    if q₂.1 then paddedAdj N (l.getD q₂.2.1.1 default) q₁.2.2.1 q₁.2.2.2
    else pairConsistent q₁.2.1 q₁.2.2 q₂.2.1 q₂.2.2

private theorem crossAdj_irrefl (l : List CliqueInstance) (N : ℕ) (q : CrossVert) :
    crossAdj l N q q = false := by
  rcases q with ⟨b, ⟨ab, uv⟩⟩
  cases b <;> simp [crossAdj, pairConsistent]

private theorem crossAdj_symm (l : List CliqueInstance) (N : ℕ) (q₁ q₂ : CrossVert) :
    crossAdj l N q₁ q₂ = crossAdj l N q₂ q₁ := by
  rcases q₁ with ⟨b₁, ⟨ab₁, uv₁⟩⟩
  rcases q₂ with ⟨b₂, ⟨ab₂, uv₂⟩⟩
  cases b₁ <;> cases b₂ <;> simp [crossAdj, pairConsistent_symm]

/-- Explicit OR-cross-composition from `Clique` to `PartiteVCClique`. -/
def crossComposeClique (l : List CliqueInstance) : PartiteVCCliqueInstance :=
  if l.isEmpty then fixedNoPartiteVC
  else
    let x₀ := l.headD default
    let N := instN x₀
    let k₀ := instK0 x₀
    if decide (k₀ = 0) then fixedYesPartiteVC
    else if decide (N < k₀) then fixedNoPartiteVC
    else
      let M := N + 3
      let p := k₀ + 3
      let vs := vsCross M p l.length
      let G := Graph.ofAdj vs (crossAdj l N)
      ⟨G, (ordPairs p).length + 1, crossParts vs p⟩

private theorem computableInPolyTime_ordPairs :
    ComputableInPolyTime ordPairs encUnary (encList (encPair encNat encNat)) := by
  unfold ordPairs
  apply flatMapWithInput computableInPolyTime_rangeBin
  apply mapWithInput
  · apply filterWithInput (computableInPolyTime_rangeBin.comp (fst encUnary encNat))
    exact binary_lt' ((snd encUnary encNat).comp (fst (encPair encUnary encNat) encNat))
      (snd (encPair encUnary encNat) encNat)
  · exact ((snd encUnary encNat).comp (fst (encPair encUnary encNat) encNat)).prod
      (snd (encPair encUnary encNat) encNat)

private theorem computableInPolyTime_ordPairsOffDiag :
    ComputableInPolyTime ordPairsOffDiag encUnary (encList (encPair encNat encNat)) := by
  unfold ordPairsOffDiag
  apply flatMapWithInput computableInPolyTime_rangeBin
  apply mapWithInput
  · apply filterWithInput (computableInPolyTime_rangeBin.comp (fst encUnary encNat))
    exact bool_not.comp
      (decide_eq' ((snd encUnary encNat).comp (fst (encPair encUnary encNat) encNat))
        (snd (encPair encUnary encNat) encNat))
  · exact ((snd encUnary encNat).comp (fst (encPair encUnary encNat) encNat)).prod
      (snd (encPair encUnary encNat) encNat)

private theorem computableInPolyTime_vsCross :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ vsCross t.1.1 t.1.2 t.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encCrossVert) := by
  unfold vsCross vsCrossS vsCrossW
  let encMP := encPair encUnary encUnary
  let encIn := encPair encMP encUnary
  have hM := (fst encUnary encUnary).comp (fst encMP encUnary)
  have hp := (snd encUnary encUnary).comp (fst encMP encUnary)
  have hL := snd encMP encUnary
  have hS : ComputableInPolyTime
      (fun t : (ℕ × ℕ) × ℕ ↦
        (ordPairs t.1.2).flatMap fun ab ↦ (ordPairsOffDiag t.1.1).map fun uv ↦ (false, (ab, uv)))
      encIn (encList encCrossVert) := by
    apply flatMapWithInput (computableInPolyTime_ordPairs.comp hp)
    let enc1 := encPair encIn (encPair encNat encNat)
    apply mapWithInput (computableInPolyTime_ordPairsOffDiag.comp (hM.comp (fst encIn _)))
    have hab := (snd encIn (encPair encNat encNat)).comp (fst enc1 (encPair encNat encNat))
    have huv := snd enc1 (encPair encNat encNat)
    exact (const false).prod (hab.prod huv)
  have hW : ComputableInPolyTime
      (fun t : (ℕ × ℕ) × ℕ ↦ (rangeBin t.2).map fun r ↦ (true, ((r, 0), (0, 0))))
      encIn (encList encCrossVert) := by
    apply mapWithInput (computableInPolyTime_rangeBin.comp hL)
    have hr := snd encIn encNat
    exact (const true).prod ((hr.prod (const 0)).prod ((const 0).prod (const 0)))
  exact listAppend' hS hW

private theorem computableInPolyTime_crossAdj :
    ComputableInPolyTime
      (fun p : (List CliqueInstance × ℕ) × (CrossVert × CrossVert) ↦
        crossAdj p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encCliqueInstance) encUnary) (encPair encCrossVert encCrossVert))
      encBool := by
  let encLN := encPair (encList encCliqueInstance) encUnary
  let encVV := encPair encCrossVert encCrossVert
  let encIn := encPair encLN encVV
  have hl := (fst (encList encCliqueInstance) encUnary).comp (fst encLN encVV)
  have hN_bin := unary_to_binary.comp
    ((snd (encList encCliqueInstance) encUnary).comp (fst encLN encVV))
  have hq1 := (fst encCrossVert encCrossVert).comp (snd encLN encVV)
  have hq2 := (snd encCrossVert encCrossVert).comp (snd encLN encVV)
  have hpad12 : ComputableInPolyTime
      (fun p : (List CliqueInstance × ℕ) × (CrossVert × CrossVert) ↦
        paddedAdj p.1.2 (p.1.1.getD p.2.1.2.1.1 default) p.2.2.2.2.1 p.2.2.2.2.2)
      encIn encBool := by
    unfold paddedAdj
    have hr1 : ComputableInPolyTime (fun p : (List CliqueInstance × ℕ) × (CrossVert × CrossVert) ↦
        p.2.1.2.1.1) encIn encNat := by unfold encIn encVV encCrossVert; fun_prop
    have hu : ComputableInPolyTime (fun p : (List CliqueInstance × ℕ) × (CrossVert × CrossVert) ↦
        p.2.2.2.2.1) encIn encNat := by unfold encIn encVV encCrossVert; fun_prop
    have hv : ComputableInPolyTime (fun p : (List CliqueInstance × ℕ) × (CrossVert × CrossVert) ↦
        p.2.2.2.2.2) encIn encNat := by unfold encIn encVV encCrossVert; fun_prop
    have hx := listGetD_binary (encA := encCliqueInstance) default hl hr1
    have hG := encCliqueInstance_graph_polyTime hx
    have hV := Graph.computableInPolyTime_distinctVertices.comp hG
    have hVu := listGetD_binary (encA := encNat) 0 hV hu
    have hVv := listGetD_binary (encA := encNat) 0 hV hv
    have hN3 := binary_add' hN_bin (const 3)
    exact bool_and'
      (bool_and' (bool_and' (binary_lt' hu hN3) (binary_lt' hv hN3))
        (bool_not.comp (decide_eq' hu hv)))
      (bool_or' (bool_or' (binary_le' hN_bin hu) (binary_le' hN_bin hv))
        (Graph.computableInPolyTime_adjBool_comp hG hVu hVv))
  have hpad21 : ComputableInPolyTime
      (fun p : (List CliqueInstance × ℕ) × (CrossVert × CrossVert) ↦
        paddedAdj p.1.2 (p.1.1.getD p.2.2.2.1.1 default) p.2.1.2.2.1 p.2.1.2.2.2)
      encIn encBool := by
    unfold paddedAdj
    have hr2 : ComputableInPolyTime (fun p : (List CliqueInstance × ℕ) × (CrossVert × CrossVert) ↦
        p.2.2.2.1.1) encIn encNat := by unfold encIn encVV encCrossVert; fun_prop
    have hu : ComputableInPolyTime (fun p : (List CliqueInstance × ℕ) × (CrossVert × CrossVert) ↦
        p.2.1.2.2.1) encIn encNat := by unfold encIn encVV encCrossVert; fun_prop
    have hv : ComputableInPolyTime (fun p : (List CliqueInstance × ℕ) × (CrossVert × CrossVert) ↦
        p.2.1.2.2.2) encIn encNat := by unfold encIn encVV encCrossVert; fun_prop
    have hx := listGetD_binary (encA := encCliqueInstance) default hl hr2
    have hG := encCliqueInstance_graph_polyTime hx
    have hV := Graph.computableInPolyTime_distinctVertices.comp hG
    have hVu := listGetD_binary (encA := encNat) 0 hV hu
    have hVv := listGetD_binary (encA := encNat) 0 hV hv
    have hN3 := binary_add' hN_bin (const 3)
    exact bool_and'
      (bool_and' (bool_and' (binary_lt' hu hN3) (binary_lt' hv hN3))
        (bool_not.comp (decide_eq' hu hv)))
      (bool_or' (bool_or' (binary_le' hN_bin hu) (binary_le' hN_bin hv))
        (Graph.computableInPolyTime_adjBool_comp hG hVu hVv))
  have hcons : ComputableInPolyTime
      (fun p : (List CliqueInstance × ℕ) × (CrossVert × CrossVert) ↦
        pairConsistent p.2.1.2.1 p.2.1.2.2 p.2.2.2.1 p.2.2.2.2)
      encIn encBool := by
    unfold pairConsistent encIn encLN encVV encCrossVert
    fun_prop
  have hb1 := (fst encBool _).comp hq1
  have hb2 := (fst encBool _).comp hq2
  convert hb1.ite (hb2.ite (const false) hpad12) (hb2.ite hpad21 hcons) using 1
  funext _
  rfl

private def crossComposeCore (l : List CliqueInstance) : PartiteVCCliqueInstance :=
  let x₀ := l.headD default
  let N := instN x₀
  let k₀ := instK0 x₀
  let M := N + 3
  let p := k₀ + 3
  let vs := vsCross M p l.length
  let G := Graph.ofAdj vs (crossAdj l N)
  ⟨G, (ordPairs p).length + 1, crossParts vs p⟩

private theorem computableInPolyTime_crossComposeCore :
    ComputableInPolyTime crossComposeCore (encList encCliqueInstance)
      encPartiteVCCliqueInstance := by
  have hx0 := headD (encA := encCliqueInstance) (encL := encList encCliqueInstance) default
  have hN := computableInPolyTime_instN.comp hx0
  have hk0 := computableInPolyTime_instK0.comp hx0
  have hM := unary_add.comp (hN.prod (const 3))
  have hp := unary_add.comp (hk0.prod (const 3))
  have hL := length_list encCliqueInstance
  have hvs := computableInPolyTime_vsCross.comp ((hM.prod hp).prod hL)
  have hG : ComputableInPolyTime
      (fun l : List CliqueInstance ↦
        Graph.ofAdj (vsCross (instN (l.headD default) + 3) (instK0 (l.headD default) + 3) l.length)
          (crossAdj l (instN (l.headD default))))
      (encList encCliqueInstance) encGraph := by
    refine Graph.computableInPolyTime_ofAdj hvs ?_
    let encVV := encPair encCrossVert encCrossVert
    have hl_in := fst (encList encCliqueInstance) encVV
    have hvv_in := snd (encList encCliqueInstance) encVV
    exact computableInPolyTime_crossAdj.comp ((hl_in.prod (hN.comp hl_in)).prod hvv_in)
  have hk_out : ComputableInPolyTime
      (fun l : List CliqueInstance ↦ (ordPairs (instK0 (l.headD default) + 3)).length + 1)
      (encList encCliqueInstance) encNat :=
    binary_add'
      (unary_to_binary.comp
        ((length_list (encPair encNat encNat)).comp (computableInPolyTime_ordPairs.comp hp)))
      (const 1)
  have hparts : ComputableInPolyTime
      (fun l : List CliqueInstance ↦
        (ordPairs (instK0 (l.headD default) + 3)).map fun ab ↦
          ((vsCross (instN (l.headD default) + 3) (instK0 (l.headD default) + 3)
            l.length).zipIdx.filter
            fun q ↦ (!q.1.1) && decide (q.1.2.1 = ab)).map Prod.snd)
      (encList encCliqueInstance) (encList (encList encNat)) := by
    apply mapWithInput (computableInPolyTime_ordPairs.comp hp)
    let enc1 := encPair (encList encCliqueInstance) (encPair encNat encNat)
    apply mapWithInput
    · apply filterWithInput
        ((zipIdx encCrossVert).comp (hvs.comp (fst (encList encCliqueInstance) _)))
      have hq := (fst encCrossVert encUnary).comp (snd enc1 (encPair encCrossVert encUnary))
      have hab := (snd (encList encCliqueInstance) (encPair encNat encNat)).comp
        (fst enc1 (encPair encCrossVert encUnary))
      have hq_tag := (fst encBool _).comp hq
      have hq_ab := (fst (encPair encNat encNat) (encPair encNat encNat)).comp
        ((snd encBool _).comp hq)
      exact bool_and' (bool_not.comp hq_tag) (decide_eq' hq_ab hab)
    · exact unary_to_binary.comp
        ((snd encCrossVert encUnary).comp (snd enc1 (encPair encCrossVert encUnary)))
  convert encPartiteVCCliqueInstance_mk_polyTime hG hk_out hparts using 1
  funext _
  rfl

private theorem computableInPolyTime_crossComposeClique :
    ComputableInPolyTime crossComposeClique (encList encCliqueInstance)
      encPartiteVCCliqueInstance := by
  unfold crossComposeClique
  have hempty : ComputableInPolyTime (fun l : List CliqueInstance ↦ l.isEmpty)
      (encList encCliqueInstance) encBool := by fun_prop
  have hx0 := headD (encA := encCliqueInstance) (encL := encList encCliqueInstance) default
  have hN := unary_to_binary.comp (computableInPolyTime_instN.comp hx0)
  have hk0 := unary_to_binary.comp (computableInPolyTime_instK0.comp hx0)
  exact hempty.ite (const fixedNoPartiteVC)
    ((decide_eq' hk0 (const 0)).ite (const fixedYesPartiteVC)
      ((binary_lt' hN hk0).ite (const fixedNoPartiteVC) computableInPolyTime_crossComposeCore))

private theorem crossComposeAux_valid (l : List CliqueInstance) (N k₀ : ℕ) (hk1 : 1 ≤ k₀) :
    isValidPartiteVC
      ⟨Graph.ofAdj (vsCross (N + 3) (k₀ + 3) l.length) (crossAdj l N),
        (ordPairs (k₀ + 3)).length + 1,
        crossParts (vsCross (N + 3) (k₀ + 3) l.length) (k₀ + 3)⟩ = true := by
  have hp4 : 4 ≤ k₀ + 3 := by omega
  have hP6 : 6 ≤ (ordPairs (k₀ + 3)).length := six_le_length_ordPairs hp4
  unfold isValidPartiteVC
  dsimp only
  have hind : ((crossParts (vsCross (N + 3) (k₀ + 3) l.length) (k₀ + 3)).all fun P ↦
      P.all fun u ↦ P.all fun v ↦
        !(Graph.ofAdj (vsCross (N + 3) (k₀ + 3) l.length) (crossAdj l N)).adjBool u v) = true := by
    unfold crossParts
    rw [List.all_eq_true]
    intro P hP
    obtain ⟨ab, _, rfl⟩ := List.mem_map.mp hP
    rw [List.all_eq_true]
    intro i hi
    rw [List.all_eq_true]
    intro j hj
    simp only [List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hi hj
    obtain ⟨p₁, ⟨hi_get, hq₁_b, hq₁_ab⟩, rfl⟩ := hi
    obtain ⟨p₂, ⟨hj_get, hq₂_b, hq₂_ab⟩, rfl⟩ := hj
    rcases p₁ with ⟨q₁, i'⟩
    rcases p₂ with ⟨q₂, j'⟩
    dsimp only at hi_get hj_get hq₁_b hq₁_ab hq₂_b hq₂_ab ⊢
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hi_get
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hj_get
    rw [Bool.not_eq_true', Graph.adjBool_eq_false_iff]
    intro hadj
    obtain ⟨_, _, _, hor⟩ := (Graph.ofAdj_adj (vs := vsCross (N + 3) (k₀ + 3) l.length)
      (adj := crossAdj l N)).mp hadj
    have hc1 : crossAdj l N (vsCross (N + 3) (k₀ + 3) l.length)[i']
        (vsCross (N + 3) (k₀ + 3) l.length)[j'] = false := by
      simp [crossAdj, hq₁_b, hq₂_b, pairConsistent, hq₁_ab, hq₂_ab]
    have hc2 : crossAdj l N (vsCross (N + 3) (k₀ + 3) l.length)[j']
        (vsCross (N + 3) (k₀ + 3) l.length)[i'] = false := by
      simp [crossAdj, hq₁_b, hq₂_b, pairConsistent, hq₁_ab, hq₂_ab]
    simp [hc1, hc2] at hor
  have hcov : VertexCover.isCover
      (Graph.ofAdj (vsCross (N + 3) (k₀ + 3) l.length) (crossAdj l N))
      (coverVerts ⟨Graph.ofAdj (vsCross (N + 3) (k₀ + 3) l.length) (crossAdj l N),
        (ordPairs (k₀ + 3)).length + 1,
        crossParts (vsCross (N + 3) (k₀ + 3) l.length) (k₀ + 3)⟩) = true := by
    rw [VertexCover.isCover_eq_true_iff]
    intro i _ j _ hadj
    obtain ⟨_, hi_lt, hj_lt, hor⟩ := (Graph.ofAdj_adj (vs := vsCross (N + 3) (k₀ + 3) l.length)
      (adj := crossAdj l N)).mp hadj
    have hnot_both_W : (vsCross (N + 3) (k₀ + 3) l.length)[i].1 = false ∨
        (vsCross (N + 3) (k₀ + 3) l.length)[j].1 = false := by
      by_contra hboth
      push Not at hboth
      have hb1 := Bool.eq_true_of_not_eq_false hboth.1
      have hb2 := Bool.eq_true_of_not_eq_false hboth.2
      simp [crossAdj, hb1, hb2] at hor
    rcases hnot_both_W with hfi | hfj
    · left
      rw [mem_coverVerts_ofAdj_iff]
      exact ⟨hi_lt, hfi, (vsCross_false_props hi_lt hfi).1⟩
    · right
      rw [mem_coverVerts_ofAdj_iff]
      exact ⟨hj_lt, hfj, (vsCross_false_props hj_lt hfj).1⟩
  rw [hind, hcov]
  simp only [crossParts, List.length_map, add_tsub_cancel_right, decide_true, Bool.and_true,
    decide_eq_true_eq]
  omega

private theorem crossComposeCore_valid {l : List CliqueInstance}
    (hk1 : 1 ≤ instK0 (l.headD default)) :
    isValidPartiteVC (crossComposeCore l) = true :=
  crossComposeAux_valid l (instN (l.headD default)) (instK0 (l.headD default)) hk1

private theorem crossComposeCore_clique_iff {l : List CliqueInstance} (hne : l ≠ [])
    (hrel : ∀ a ∈ l, ∀ b ∈ l, decide (cliqueKey a = cliqueKey b) = true)
    (hk1 : 1 ≤ instK0 (l.headD default))
    (hkN : instK0 (l.headD default) ≤ instN (l.headD default)) :
    (⟨(crossComposeCore l).graph, (crossComposeCore l).k⟩ : CliqueInstance) ∈ Clique ↔
      ∃ x ∈ l, x ∈ Clique := by
  classical
  set x₀ := l.headD default
  have hx₀_mem : x₀ ∈ l := headD_mem_of_ne_nil default hne
  set N := instN x₀
  set k₀ := instK0 x₀
  set M := N + 3
  set p := k₀ + 3
  set vs := vsCross M p l.length
  have hp4 : 4 ≤ p := by omega
  have h_same : ∀ x ∈ l, x.graph.distinctVertices.length = N ∧ x.m = k₀ := by
    intro x hx
    obtain ⟨hN_eq, hk0_eq⟩ := cliqueKey_inj (of_decide_eq_true (hrel x hx x₀ hx₀_mem))
    refine ⟨hN_eq, ?_⟩
    have hmin : min (instN x + 1) x.m = k₀ := (instK0_eq_min x).symm.trans hk0_eq
    rw [hN_eq] at hmin
    omega
  change (⟨Graph.ofAdj vs (crossAdj l N), (ordPairs p).length + 1⟩ : CliqueInstance) ∈ Clique ↔ _
  rw [Graph.mem_Clique_ofAdj_iff_entries (crossAdj_irrefl l N)]
  constructor
  · rintro ⟨T, hTcard, hTvs, hTadj⟩
    let TW : Finset CrossVert := T.filter fun q ↦ q.1 = true
    let TS : Finset CrossVert := T.filter fun q ↦ q.1 = false
    have hT_split : T.card = TS.card + TW.card := by
      have hunion : TS ∪ TW = T := by
        ext q
        dsimp only [TS, TW]
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hq ↦ by cases q.1 <;> simp [hq]⟩
      have hdisj : Disjoint TS TW := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        dsimp only [TS, TW] at h1 h2
        simp only [Finset.mem_filter] at h1 h2
        rw [h1.2] at h2
        exact Bool.false_ne_true h2.2
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hTW_le : TW.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_
      by_contra hne_q
      dsimp only [TW] at hq₁ hq₂
      simp only [Finset.mem_filter] at hq₁ hq₂
      have hor := hTadj q₁ hq₁.1 q₂ hq₂.1 hne_q
      simp [crossAdj, hq₁.2, hq₂.2] at hor
    have hTS_inj : Set.InjOn (fun q : CrossVert ↦ q.2.1) (TS : Set CrossVert) := by
      intro q₁ hq₁ q₂ hq₂ heq_ab
      by_contra hne_q
      dsimp only [TS] at hq₁ hq₂
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq₁ hq₂
      have hor := hTadj q₁ hq₁.1 q₂ hq₂.1 hne_q
      dsimp only at heq_ab
      simp [crossAdj, hq₁.2, hq₂.2, pairConsistent, heq_ab] at hor
    have hTS_maps : TS.image (fun q ↦ q.2.1) ⊆ (ordPairs p).toFinset := by
      intro ab hab
      obtain ⟨q, hqTS, rfl⟩ := Finset.mem_image.mp hab
      obtain ⟨hqT, hqf⟩ := Finset.mem_filter.mp hqTS
      rcases List.mem_append.mp (hTvs q hqT) with hmemS | hmemW
      · obtain ⟨_, h1, h2, _⟩ := mem_vsCrossS.mp hmemS
        exact List.mem_toFinset.mpr (mem_ordPairs.mpr ⟨h1, h2⟩)
      · have htrue := (mem_vsCrossW.mp hmemW).1
        rw [hqf] at htrue
        exact absurd htrue Bool.false_ne_true
    have hP_card : (ordPairs p).toFinset.card = (ordPairs p).length :=
      List.toFinset_card_of_nodup (nodup_ordPairs p)
    have hTS_le : TS.card ≤ (ordPairs p).length := by
      rw [← Finset.card_image_of_injOn hTS_inj, ← hP_card]
      exact Finset.card_le_card hTS_maps
    have hTW_eq : TW.card = 1 := by omega
    have hTS_eq : TS.card = (ordPairs p).length := by omega
    have hTS_onto : TS.image (fun q ↦ q.2.1) = (ordPairs p).toFinset :=
      Finset.eq_of_subset_of_card_le hTS_maps
        (by rw [Finset.card_image_of_injOn hTS_inj, hP_card, hTS_eq])
    obtain ⟨qW, hqW_eq⟩ := Finset.card_eq_one.mp hTW_eq
    have hqW_mem : qW ∈ TW := hqW_eq ▸ Finset.mem_singleton_self qW
    obtain ⟨hqW_T, hqW_true⟩ := Finset.mem_filter.mp hqW_mem
    have hqW_inW : qW ∈ vsCrossW l.length :=
      (List.mem_append.mp (hTvs qW hqW_T)).resolve_left fun hS ↦ by
        rw [(mem_vsCrossS.mp hS).1] at hqW_true; exact Bool.false_ne_true hqW_true
    obtain ⟨_, hr_lt, _, _⟩ := mem_vsCrossW.mp hqW_inW
    set r := qW.2.1.1
    refine ⟨l[r]'hr_lt, List.getElem_mem hr_lt, ?_⟩
    obtain ⟨hN_r, hk_r⟩ := h_same l[r] (List.getElem_mem hr_lt)
    rw [mem_Clique_iff_padded hN_r hk_r]
    have hex_uv : ∀ a b, a < b → b < p →
        ∃ uv : ℕ × ℕ, (false, ((a, b), uv)) ∈ TS := by
      intro a b hab hbp
      have hmem_im : (a, b) ∈ TS.image (fun q ↦ q.2.1) := by
        rw [hTS_onto, List.mem_toFinset, mem_ordPairs]; exact ⟨hab, hbp⟩
      obtain ⟨⟨tag, ab', uv⟩, hqTS, rfl⟩ := Finset.mem_image.mp hmem_im
      have htag := (Finset.mem_filter.mp hqTS).2
      subst htag
      exact ⟨uv, hqTS⟩
    have huniq_uv : ∀ {ab uv₁ uv₂}, (false, (ab, uv₁)) ∈ TS → (false, (ab, uv₂)) ∈ TS →
        uv₁ = uv₂ := by
      intro ab uv₁ uv₂ h1 h2
      have heq := hTS_inj h1 h2 rfl
      exact (Prod.mk.inj (Prod.mk.inj heq).2).2
    have hcons_TS : ∀ {ab₁ uv₁ ab₂ uv₂},
        (false, (ab₁, uv₁)) ∈ TS → (false, (ab₂, uv₂)) ∈ TS → ab₁ ≠ ab₂ →
        (ab₁.1 = ab₂.1 → uv₁.1 = uv₂.1) ∧ (ab₁.1 = ab₂.2 → uv₁.1 = uv₂.2) ∧
          (ab₁.2 = ab₂.1 → uv₁.2 = uv₂.1) ∧ (ab₁.2 = ab₂.2 → uv₁.2 = uv₂.2) := by
      intro ab₁ uv₁ ab₂ uv₂ h1 h2 hne_ab
      have hne_q : ((false, (ab₁, uv₁)) : CrossVert) ≠ (false, (ab₂, uv₂)) :=
        fun h ↦ hne_ab (Prod.mk.inj (Prod.mk.inj h).2).1
      have hor := hTadj _ (Finset.mem_filter.mp h1).1 _ (Finset.mem_filter.mp h2).1 hne_q
      rw [crossAdj_symm l N (false, (ab₂, uv₂)), Bool.or_self] at hor
      simp only [crossAdj, Bool.false_eq_true, ↓reduceIte, pairConsistent, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hor
      rcases hor with ⟨⟨⟨⟨_, c1⟩, c2⟩, c3⟩, c4⟩
      exact ⟨fun h ↦ c1.resolve_left (not_not.mpr h),
        fun h ↦ c2.resolve_left (not_not.mpr h),
        fun h ↦ c3.resolve_left (not_not.mpr h),
        fun h ↦ c4.resolve_left (not_not.mpr h)⟩
    obtain ⟨uv01, huv01⟩ := hex_uv 0 1 (by omega) (by omega)
    let phi : ℕ → ℕ := fun a ↦
      if ha0 : a = 0 then uv01.1
      else if ha : a < p then (hex_uv 0 a (Nat.pos_of_ne_zero ha0) ha).choose.2
      else 0
    have hphi_pair : ∀ a b (hab : a < b) (hbp : b < p),
        (false, ((a, b), (phi a, phi b))) ∈ TS := by
      intro a b hab hbp
      obtain ⟨uv, huv⟩ := hex_uv a b hab hbp
      suffices heq : uv = (phi a, phi b) by rwa [← heq]
      by_cases ha0 : a = 0
      · subst ha0
        by_cases hb1 : b = 1
        · subst hb1
          have heq01 : uv = uv01 := huniq_uv huv huv01
          have hchoose : (hex_uv 0 1 (by omega) (by omega)).choose = uv01 :=
            huniq_uv (hex_uv 0 1 (by omega) (by omega)).choose_spec huv01
          have h1p : 1 < p := by omega
          ext <;> simp [phi, heq01, hchoose, h1p]
        · have hc := hcons_TS huv huv01 (fun h ↦ hb1 (Prod.mk.inj h).2)
          have hchoose : (hex_uv 0 b (by omega) hbp).choose = uv :=
            huniq_uv (hex_uv 0 b (by omega) hbp).choose_spec huv
          have h1 : uv.1 = phi 0 := by simp [phi, hc.1 rfl]
          have h2 : uv.2 = phi b := by simp [phi, show b ≠ 0 by omega, hbp, hchoose]
          exact Prod.ext h1 h2
      · have hap : a < p := hab.trans hbp
        have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        have hb_pos : 0 < b := ha_pos.trans hab
        have h0a := (hex_uv 0 a ha_pos hap).choose_spec
        have h0b := (hex_uv 0 b hb_pos hbp).choose_spec
        have hca := hcons_TS huv h0a (fun h ↦ ha0 (Prod.mk.inj h).1)
        have hcb := hcons_TS huv h0b (fun h ↦ ha0 (Prod.mk.inj h).1)
        have h1 : uv.1 = phi a := by simp [phi, ha0, hap, hca.2.1 rfl]
        have h2 : uv.2 = phi b := by simp [phi, show b ≠ 0 by omega, hbp, hcb.2.2.2 rfl]
        exact Prod.ext h1 h2
    have hphi_props : ∀ a b, a < b → b < p →
        phi a < M ∧ phi b < M ∧ phi a ≠ phi b ∧ paddedAdj N l[r] (phi a) (phi b) = true := by
      intro a b hab hbp
      have hmemTS := hphi_pair a b hab hbp
      have hmemT := (Finset.mem_filter.mp hmemTS).1
      have hmemS : (false, ((a, b), (phi a, phi b))) ∈ vsCrossS M p :=
        (List.mem_append.mp (hTvs _ hmemT)).resolve_right fun hW ↦
          Bool.false_ne_true (mem_vsCrossW.mp hW).1
      obtain ⟨_, _, _, huM, hvM, hne_uv⟩ := mem_vsCrossS.mp hmemS
      have hne_qW : ((false, ((a, b), (phi a, phi b))) : CrossVert) ≠ qW :=
        fun h ↦ by rw [← h] at hqW_true; exact Bool.false_ne_true hqW_true
      have hor := hTadj _ hmemT qW hqW_T hne_qW
      rw [crossAdj_symm l N qW, Bool.or_self] at hor
      simp only [crossAdj, Bool.false_eq_true, ↓reduceIte, hqW_true] at hor
      rw [List.getD_eq_getElem _ _ hr_lt] at hor
      exact ⟨huM, hvM, hne_uv, hor⟩
    have hphi_inj : Set.InjOn phi (Finset.range p : Set ℕ) := by
      intro a ha b hb heq
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      by_contra hne_ab
      rcases lt_or_gt_of_ne hne_ab with hlt | hgt
      · exact (hphi_props a b hlt hb).2.2.1 heq
      · exact (hphi_props b a hgt ha).2.2.1 heq.symm
    refine ⟨(Finset.range p).image phi,
      by rw [Finset.card_image_of_injOn hphi_inj, Finset.card_range], ?_, ?_⟩
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_range] at ha
      by_cases ha0 : a = 0
      · subst ha0; exact (hphi_props 0 1 (by omega) (by omega)).1
      · exact (hphi_props 0 a (Nat.pos_of_ne_zero ha0) ha).2.1
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_range] at ha hb
      have hab_ne : a ≠ b := fun h ↦ huv (h ▸ rfl)
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · exact (hphi_props a b hlt hb).2.2.2
      · rw [paddedAdj_symm]
        exact (hphi_props b a hgt ha).2.2.2
  · rintro ⟨x, hx_mem, hx_cl⟩
    obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hx_mem
    obtain ⟨hN_r, hk_r⟩ := h_same l[r] hx_mem
    obtain ⟨C, hCcard, hClt, hCadj⟩ := (mem_Clique_iff_padded hN_r hk_r).mp hx_cl
    let L_C := C.sort (· ≤ ·)
    have hLC_len : L_C.length = p := by rw [Finset.length_sort, hCcard]
    have hLC_nd : L_C.Nodup := C.sort_nodup (· ≤ ·)
    have hLC_mem : ∀ a (ha : a < p), L_C[a]'(hLC_len ▸ ha) ∈ C :=
      fun a ha ↦ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (hLC_len ▸ ha))
    let f : ℕ → ℕ := fun a ↦ L_C.getD a 0
    have hf_mem : ∀ a < p, f a ∈ C := by
      intro a ha
      dsimp only [f]
      rw [List.getD_eq_getElem _ _ (hLC_len ▸ ha)]
      exact hLC_mem a ha
    have hf_ne : ∀ a b, a < b → b < p → f a ≠ f b := by
      intro a b hab hbp heq
      dsimp only [f] at heq
      rw [List.getD_eq_getElem _ _ (hLC_len ▸ (hab.trans hbp)),
        List.getD_eq_getElem _ _ (hLC_len ▸ hbp)] at heq
      have := (hLC_nd.getElem_inj_iff).mp heq
      omega
    let qW : CrossVert := (true, ((r, 0), (0, 0)))
    let tsFn : ℕ × ℕ → CrossVert := fun ab ↦ (false, (ab, (f ab.1, f ab.2)))
    have hts_inj : Set.InjOn tsFn ((ordPairs p).toFinset : Set (ℕ × ℕ)) :=
      fun _ _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1
    let TS : Finset CrossVert := (ordPairs p).toFinset.image tsFn
    have hqW_notMem : qW ∉ TS := by
      intro hmem
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hmem
      exact Bool.false_ne_true (Prod.mk.inj heq).1
    refine ⟨insert qW TS, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hqW_notMem, Finset.card_image_of_injOn hts_inj,
        List.toFinset_card_of_nodup (nodup_ordPairs p), add_comm]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqTS
      · exact List.mem_append_right _ (mem_vsCrossW.mpr ⟨rfl, hr_lt, rfl, rfl⟩)
      · obtain ⟨⟨a, b⟩, hab_mem, rfl⟩ := Finset.mem_image.mp hqTS
        dsimp only [tsFn]
        obtain ⟨hab, hbp⟩ := mem_ordPairs.mp (List.mem_toFinset.mp hab_mem)
        exact List.mem_append_left _ (mem_vsCrossS.mpr
          ⟨rfl, hab, hbp, hClt _ (hf_mem a (hab.trans hbp)), hClt _ (hf_mem b hbp),
            hf_ne a b hab hbp⟩)
    · intro q₁ hq₁ q₂ hq₂ hne_q
      rw [crossAdj_symm l N q₂ q₁, Bool.or_self]
      rcases Finset.mem_insert.mp hq₁ with rfl | hq₁TS <;>
        rcases Finset.mem_insert.mp hq₂ with rfl | hq₂TS
      · exact absurd rfl hne_q
      · obtain ⟨⟨a, b⟩, hab_mem, rfl⟩ := Finset.mem_image.mp hq₂TS
        obtain ⟨hab, hbp⟩ := mem_ordPairs.mp (List.mem_toFinset.mp hab_mem)
        dsimp only [tsFn, crossAdj, qW]
        rw [List.getD_eq_getElem _ _ hr_lt]
        exact hCadj _ (hf_mem a (hab.trans hbp)) _ (hf_mem b hbp) (hf_ne a b hab hbp)
      · obtain ⟨⟨a, b⟩, hab_mem, rfl⟩ := Finset.mem_image.mp hq₁TS
        obtain ⟨hab, hbp⟩ := mem_ordPairs.mp (List.mem_toFinset.mp hab_mem)
        dsimp only [tsFn, crossAdj, qW]
        rw [List.getD_eq_getElem _ _ hr_lt]
        exact hCadj _ (hf_mem a (hab.trans hbp)) _ (hf_mem b hbp) (hf_ne a b hab hbp)
      · obtain ⟨ab₁, hab₁, rfl⟩ := Finset.mem_image.mp hq₁TS
        obtain ⟨ab₂, hab₂, rfl⟩ := Finset.mem_image.mp hq₂TS
        have hne_ab : ab₁ ≠ ab₂ := fun h ↦ hne_q (h ▸ rfl)
        change pairConsistent ab₁ (f ab₁.1, f ab₁.2) ab₂ (f ab₂.1, f ab₂.2) = true
        unfold pairConsistent
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq]
        refine ⟨⟨⟨⟨hne_ab, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · exact if h : ab₁.1 = ab₂.1 then Or.inr (congrArg f h) else Or.inl h
        · exact if h : ab₁.1 = ab₂.2 then Or.inr (congrArg f h) else Or.inl h
        · exact if h : ab₁.2 = ab₂.1 then Or.inr (congrArg f h) else Or.inl h
        · exact if h : ab₁.2 = ab₂.2 then Or.inr (congrArg f h) else Or.inl h

/-- **Unconditional OR-Cross-Composition from `Clique` to `PartiteVCClique`** parameterized by
`|S| + k` (`partiteVCParam`). -/
theorem orCrossComposes_Clique_PartiteVCClique :
    ORCrossComposes encCliqueInstance Clique encPartiteVCCliqueInstance partiteVCParam
      PartiteVCClique := by
  refine ⟨fun p ↦ decide (cliqueKey p.1 = cliqueKey p.2), crossComposeClique,
    fun m ↦ (m + 4) ^ 4 + (m + 4) ^ 2 + 14,
    IsPolyEquivalence.of_key computableInPolyTime_cliqueKey, by fun_prop,
    ⟨computableInPolyTime_crossComposeClique, fun l hl hrel ↦ ?_, fun n l hl hrel hlen ↦ ?_⟩⟩
  · have hemp : l.isEmpty = false := List.isEmpty_eq_false_iff.mpr hl
    unfold crossComposeClique
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    set x₀ := l.headD default
    have hx₀_mem : x₀ ∈ l := headD_mem_of_ne_nil default hl
    by_cases hk0 : instK0 x₀ = 0
    · simp only [hk0, decide_true, ↓reduceIte]
      refine iff_of_true fixedYesPartiteVC_mem ⟨x₀, hx₀_mem, ?_⟩
      have hm0 : x₀.m = 0 := by
        have hmin := (instK0_eq_min x₀).symm.trans hk0
        omega
      rw [mem_Clique_iff, hm0]
      refine ⟨∅, by simp, ?_⟩
      rw [SimpleGraph.isNClique_iff]
      exact ⟨by simp, rfl⟩
    · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : instN x₀ < instK0 x₀
      · simp only [hgt, decide_true, ↓reduceIte]
        refine iff_of_false fixedNoPartiteVC_valid_and_notMem.2 ?_
        rintro ⟨x, hx_mem, hx_cl⟩
        obtain ⟨hN_eq, hk0_eq⟩ := cliqueKey_inj (of_decide_eq_true (hrel x hx_mem x₀ hx₀_mem))
        dsimp only at hN_eq hk0_eq
        have hle_card : x.m ≤ instN x := by
          unfold instN
          rw [Graph.length_distinctVertices]
          exact Graph.le_card_of_mem_Clique hx_cl
        have hmin_x := instK0_eq_min x
        rw [hN_eq] at hle_card hmin_x
        rw [hk0_eq] at hmin_x
        omega
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hk1 : 1 ≤ instK0 x₀ := by omega
        have hkN : instK0 x₀ ≤ instN x₀ := by omega
        change crossComposeCore l ∈ PartiteVCClique ↔ _
        simp only [PartiteVCClique, Set.mem_ofPred_eq, crossComposeCore_valid hk1, true_and]
        exact crossComposeCore_clique_iff hl hrel hk1 hkN
  · have hemp : l.isEmpty = false := List.isEmpty_eq_false_iff.mpr hl
    unfold crossComposeClique
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    set x₀ := l.headD default
    have hx₀_mem : x₀ ∈ l := headD_mem_of_ne_nil default hl
    have hN_le : instN x₀ ≤ n := by
      calc instN x₀
          ≤ (encGraph x₀.graph).length := x₀.graph.length_distinctVertices_le
        _ ≤ (encCliqueInstance x₀).length := by rw [encCliqueInstance_apply]; enc_len
        _ ≤ n := hlen x₀ hx₀_mem
    by_cases hk0 : instK0 x₀ = 0
    · simp only [hk0, decide_true, ↓reduceIte]
      have hp_val : partiteVCParam fixedYesPartiteVC ≤ 14 := by decide
      exact hp_val.trans (Nat.le_add_left _ _)
    · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : instN x₀ < instK0 x₀
      · simp only [hgt, decide_true, ↓reduceIte]
        have hp_val : partiteVCParam fixedNoPartiteVC ≤ 14 := by decide
        exact hp_val.trans (Nat.le_add_left _ _)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        change partiteVCParam (crossComposeCore l) ≤ _
        set N := instN x₀
        set k₀ := instK0 x₀
        have hkN : k₀ ≤ N := by omega
        set m := n + Nat.log 2 l.length
        have hNm : N ≤ m := hN_le.trans (Nat.le_add_right _ _)
        have hp_m : k₀ + 3 ≤ m + 4 := by omega
        have hM_m : N + 3 ≤ m + 4 := by omega
        have hcov_le : (coverVerts (crossComposeCore l)).length ≤ (m + 4) ^ 4 := by
          have hlt_S : ∀ i ∈ coverVerts (crossComposeCore l),
              i < (vsCrossS (N + 3) (k₀ + 3)).length := by
            intro i hi
            have hcore_eq : crossComposeCore l =
                ⟨Graph.ofAdj (vsCross (N + 3) (k₀ + 3) l.length) (crossAdj l N),
                  (ordPairs (k₀ + 3)).length + 1,
                  crossParts (vsCross (N + 3) (k₀ + 3) l.length) (k₀ + 3)⟩ := rfl
            rw [hcore_eq, mem_coverVerts_ofAdj_iff] at hi
            obtain ⟨hi_lt, hfalse, _⟩ := hi
            exact (vsCross_false_props hi_lt hfalse).2
          have hnd_cov : (coverVerts (crossComposeCore l)).Nodup :=
            (crossComposeCore l).graph.nodup_distinctVertices.sublist List.filter_sublist
          have hcov_card : ∀ (cov : List ℕ) (B : ℕ), cov.Nodup →
              (∀ i ∈ cov, i < B) → cov.length ≤ B := by
            intro cov B hnd hc
            rw [← List.toFinset_card_of_nodup hnd]
            have hsr : cov.toFinset ⊆ Finset.range B :=
              fun i hi ↦ Finset.mem_range.mpr (hc i (List.mem_toFinset.mp hi))
            exact (Finset.card_le_card hsr).trans (Finset.card_range _).le
          calc (coverVerts (crossComposeCore l)).length
              ≤ (vsCrossS (N + 3) (k₀ + 3)).length := hcov_card _ _ hnd_cov hlt_S
            _ ≤ ((k₀ + 3) * (k₀ + 3)) * ((N + 3) * (N + 3)) := length_vsCrossS_le _ _
            _ ≤ ((m + 4) * (m + 4)) * ((m + 4) * (m + 4)) :=
                Nat.mul_le_mul (Nat.mul_le_mul hp_m hp_m) (Nat.mul_le_mul hM_m hM_m)
            _ = (m + 4) ^ 4 := by ring
        have hk_le : (crossComposeCore l).k ≤ (m + 4) ^ 2 + 1 := by
          change (ordPairs (k₀ + 3)).length + 1 ≤ (m + 4) ^ 2 + 1
          calc (ordPairs (k₀ + 3)).length + 1
              ≤ (k₀ + 3) * (k₀ + 3) + 1 := Nat.add_le_add_right (length_ordPairs_le _) 1
            _ ≤ (m + 4) * (m + 4) + 1 := Nat.add_le_add_right (Nat.mul_le_mul hp_m hp_m) 1
            _ = (m + 4) ^ 2 + 1 := by rw [sq]
        have hsum_le := Nat.add_le_add hcov_le hk_le
        change (coverVerts (crossComposeCore l)).length + (crossComposeCore l).k ≤ _
        exact hsum_le.trans (by clear *- ; omega)

end Papers.arxiv_2406_19514
