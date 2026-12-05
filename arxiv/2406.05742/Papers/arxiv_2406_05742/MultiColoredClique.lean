module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Multi-Colored Clique and Its NP-Completeness

This module defines the **Multi-Colored Clique** problem from Section 2 of
*A Little Aggression Goes a Long Way* (`arXiv:2406.05742`) and proves its `NP`-completeness
directly by polynomial-time reduction from `Cslib.Complexity.Clique`.

## Main definitions

* `Papers.arxiv_2406_05742.MultiColoredCliqueInstance`: a `k`-partite graph with `k` color
  classes of equal size `n` (vertex `i * n + j` is the `j`-th vertex of color class `V_i`) and
  an edge list `edges`.
* `Papers.arxiv_2406_05742.encMultiColoredCliqueInstance`: polynomial-time binary/unary encoding.
* `Papers.arxiv_2406_05742.MultiColoredClique`: the set of instances admitting a multi-colored
  clique (one vertex from each color class, pairwise adjacent).

## Main results

* `Papers.arxiv_2406_05742.polyTimeReducible_Clique_MultiColoredClique`: polynomial-time
  reduction from `Cslib.Complexity.Clique` to `MultiColoredClique`.
* `Papers.arxiv_2406_05742.multiColoredClique_npHard`,
  `Papers.arxiv_2406_05742.multiColoredClique_npComplete`: `MultiColoredClique` is
  `NP`-complete.

## References

* J. Krishnan, N. Misra, S. G. Nanoti, *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`,
  2024.
* M. Cygan et al., *Parameterized Algorithms*, Springer, 2015.
-/

public section

namespace Papers.arxiv_2406_05742

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of **Multi-Colored Clique**: `numColors` color classes `V_0, ..., V_{k-1}` each of
size `classSize`, where vertex `i * classSize + j` (`i < numColors`, `j < classSize`) represents
the `j`-th vertex of `V_i`, together with an undirected edge list `edges`. -/
@[ext]
structure MultiColoredCliqueInstance where
  /-- Number of color classes `k`. -/
  numColors : ℕ
  /-- Number of vertices `n` in each color class. -/
  classSize : ℕ
  /-- Undirected edge list on `{0, ..., numColors * classSize - 1}`. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `MultiColoredCliqueInstance`: `numColors` and `classSize` in unary (matching
explicit color-class vertex sets `V_1 ⊎ ... ⊎ V_k` in the input) and `edges` as binary pairs. -/
enc_structure encMultiColoredCliqueInstance : MultiColoredCliqueInstance where
  numColors : encUnary,
  classSize : encUnary,
  edges : (encList (encPair encNat encNat))

attribute [local fun_prop] encMultiColoredCliqueInstance_numColors_polyTime
  encMultiColoredCliqueInstance_classSize_polyTime
  encMultiColoredCliqueInstance_edges_polyTime
  encMultiColoredCliqueInstance_mk_polyTime

/-- Cross-color adjacency relation of a `MultiColoredCliqueInstance`: two vertices in distinct
color classes joined by an edge in `x.edges` in either direction. -/
@[expose]
def MultiColoredCliqueInstance.adj (x : MultiColoredCliqueInstance) (u v : ℕ) : Prop :=
  u < x.numColors * x.classSize ∧ v < x.numColors * x.classSize ∧
    u / x.classSize ≠ v / x.classSize ∧ ((u, v) ∈ x.edges ∨ (v, u) ∈ x.edges)

/-- The **Multi-Colored Clique** decision problem: there is a selection of one vertex from each of
the `k` color classes forming a pairwise adjacent clique. -/
@[expose]
def MultiColoredClique : Set MultiColoredCliqueInstance :=
  {x | ∃ f : Fin x.numColors → Fin x.classSize,
    ∀ i j : Fin x.numColors, i ≠ j →
      x.adj (i.1 * x.classSize + (f i).1) (j.1 * x.classSize + (f j).1)}

private theorem vertex_lt_mul {k n i j : ℕ} (hi : i < k) (hj : j < n) :
    i * n + j < k * n := by
  have h1 : (i + 1) * n ≤ k * n := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem div_eq_color {n i j : ℕ} (hj : j < n) :
    (i * n + j) / n = i := by
  rw [Nat.mul_comm i n, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero]

private theorem mod_eq_index {n i j : ℕ} (hj : j < n) :
    (i * n + j) % n = j := by
  rw [Nat.mul_comm i n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- Adjacency pairs of indices `(j, j')` in `G.distinctVertices`. -/
private def adjIndexPairs (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  (List.range n).flatMap fun j =>
    ((List.range n).filter fun j' => G.adjBool (vs.getD j 0) (vs.getD j' 0)).map fun j' =>
      (j, j')

/-- Distinct color pairs `(i, i')` with `i, i' < k` and `i ≠ i'`. -/
private def distinctColorPairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i =>
    ((List.range k).filter fun i' => decide (i ≠ i')).map fun i' => (i, i')

/-- Edges of the reduced multi-colored clique graph: all cross-color lifts of adjacent index pairs.
-/
private def cliqueToMCCEdges (G : Cslib.Complexity.Graph) (k : ℕ) : List (ℕ × ℕ) :=
  let n := G.distinctVertices.length
  let cPairs := distinctColorPairs k
  let ePairs := adjIndexPairs G
  cPairs.flatMap fun cp =>
    ePairs.map fun ep => (cp.1 * n + ep.1, cp.2 * n + ep.2)

/-- Polynomial-time reduction from `Cslib.Complexity.Clique` to `MultiColoredClique`. -/
def cliqueToMCC (c : CliqueInstance) : MultiColoredCliqueInstance :=
  let n := c.graph.distinctVertices.length
  let k := min c.m n
  if decide (c.m ≤ n) then ⟨k, n, cliqueToMCCEdges c.graph k⟩ else ⟨2, 1, []⟩

private theorem mem_adjIndexPairs_iff {G : Cslib.Complexity.Graph} {j j' : ℕ} :
    (j, j') ∈ adjIndexPairs G ↔
      j < G.distinctVertices.length ∧ j' < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD j 0) (G.distinctVertices.getD j' 0) := by
  simp only [adjIndexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Prod.mk.injEq, Cslib.Complexity.Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hadj⟩, rfl, rfl⟩
    exact ⟨ha, hb, hadj⟩
  · rintro ⟨hj, hj', hadj⟩
    exact ⟨j, hj, j', ⟨hj', hadj⟩, rfl, rfl⟩

private theorem mem_distinctColorPairs_iff {k i i' : ℕ} :
    (i, i') ∈ distinctColorPairs k ↔ i < k ∧ i' < k ∧ i ≠ i' := by
  simp only [distinctColorPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hne⟩, rfl, rfl⟩
    exact ⟨ha, hb, hne⟩
  · rintro ⟨hi, hi', hne⟩
    exact ⟨i, hi, i', ⟨hi', hne⟩, rfl, rfl⟩

private theorem mem_cliqueToMCCEdges_iff {G : Cslib.Complexity.Graph} {k i i' j j' : ℕ}
    (hi : i < k) (hi' : i' < k) (hj : j < G.distinctVertices.length)
    (hj' : j' < G.distinctVertices.length) :
    let n := G.distinctVertices.length
    (i * n + j, i' * n + j') ∈ cliqueToMCCEdges G k ↔
      i ≠ i' ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD j 0) (G.distinctVertices.getD j' 0) := by
  set n := G.distinctVertices.length
  simp only [cliqueToMCCEdges, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hcp, ⟨p, q⟩, hep, h1, h2⟩
    rw [mem_distinctColorPairs_iff] at hcp
    rw [mem_adjIndexPairs_iff] at hep
    have ha : a = i := by
      have d := congrArg (· / n) h1
      rw [div_eq_color hep.1, div_eq_color hj] at d
      exact d
    have hp : p = j := by
      have m := congrArg (· % n) h1
      rw [mod_eq_index hep.1, mod_eq_index hj] at m
      exact m
    have hb : b = i' := by
      have d := congrArg (· / n) h2
      rw [div_eq_color hep.2.1, div_eq_color hj'] at d
      exact d
    have hq : q = j' := by
      have m := congrArg (· % n) h2
      rw [mod_eq_index hep.2.1, mod_eq_index hj'] at m
      exact m
    subst ha hp hb hq
    exact ⟨hcp.2.2, hep.2.2⟩
  · rintro ⟨hne, hadj⟩
    exact ⟨(i, i'), mem_distinctColorPairs_iff.mpr ⟨hi, hi', hne⟩,
      (j, j'), mem_adjIndexPairs_iff.mpr ⟨hj, hj', hadj⟩, rfl, rfl⟩

theorem cliqueToMCC_mem_iff (c : CliqueInstance) :
    cliqueToMCC c ∈ MultiColoredClique ↔ c ∈ Clique := by
  set vs := c.graph.distinctVertices
  set n := vs.length
  by_cases hmn : c.m ≤ n
  · have hdef : cliqueToMCC c = ⟨c.m, n, cliqueToMCCEdges c.graph c.m⟩ := by
      simp [cliqueToMCC, vs, n, hmn]
    rw [hdef, mem_Clique_iff]
    constructor
    · rintro ⟨f, hf⟩
      have hfn : ∀ i : Fin c.m, vs.getD (f i).1 0 ∈ c.graph.vertices := by
        intro i
        have hlt : (f i).1 < vs.length := (f i).2
        have hmem : vs.getD (f i).1 0 ∈ vs := by
          rw [List.getD_eq_getElem _ _ hlt]
          exact List.getElem_mem hlt
        exact Cslib.Complexity.Graph.mem_distinctVertices.mp hmem
      have hadj_f : ∀ i j : Fin c.m, i ≠ j →
          c.graph.toSimpleGraph.Adj (vs.getD (f i).1 0) (vs.getD (f j).1 0) := by
        intro i j hij
        obtain ⟨_, _, _, hmem | hmem⟩ := hf i j hij
        · exact ((mem_cliqueToMCCEdges_iff i.2 j.2 (f i).2 (f j).2).mp hmem).2
        · exact (((mem_cliqueToMCCEdges_iff j.2 i.2 (f j).2 (f i).2).mp hmem).2).symm
      have hinj : Function.Injective fun i : Fin c.m => vs.getD (f i).1 0 := by
        intro i j heq
        change vs.getD (f i).1 0 = vs.getD (f j).1 0 at heq
        by_contra hne
        have hadj := hadj_f i j hne
        rw [heq] at hadj
        exact c.graph.toSimpleGraph.loopless.irrefl _ hadj
      let S : Finset ℕ := Finset.univ.image fun i : Fin c.m => vs.getD (f i).1 0
      refine ⟨S, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        exact hfn i
      · intro u hu v hv huv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
        exact hadj_f i j fun h => huv (by rw [h])
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · rintro ⟨S, hSv, hcl, hcard⟩
      have heqS : Fin c.m ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
      let f : Fin c.m → Fin n := fun i =>
        ⟨vs.idxOf (heqS i).1,
          List.idxOf_lt_length_of_mem
            (Cslib.Complexity.Graph.mem_distinctVertices.mpr (hSv _ (heqS i).2))⟩
      refine ⟨f, fun i j hij => ?_⟩
      have hlt_i : (f i).1 < n := (f i).2
      have hlt_j : (f j).1 < n := (f j).2
      have hget_i : vs.getD (f i).1 0 = (heqS i).1 := by
        rw [List.getD_eq_getElem _ _ hlt_i]
        exact List.getElem_idxOf hlt_i
      have hget_j : vs.getD (f j).1 0 = (heqS j).1 := by
        rw [List.getD_eq_getElem _ _ hlt_j]
        exact List.getElem_idxOf hlt_j
      have hne_val : (heqS i).1 ≠ (heqS j).1 := fun h =>
        hij (heqS.injective (Subtype.ext h))
      have hadj : c.graph.toSimpleGraph.Adj (vs.getD (f i).1 0) (vs.getD (f j).1 0) := by
        rw [hget_i, hget_j]
        exact hcl (heqS i).2 (heqS j).2 hne_val
      have hmem : (i.1 * n + (f i).1, j.1 * n + (f j).1) ∈ cliqueToMCCEdges c.graph c.m :=
        (mem_cliqueToMCCEdges_iff i.2 j.2 hlt_i hlt_j).mpr ⟨Fin.val_ne_of_ne hij, hadj⟩
      refine ⟨vertex_lt_mul i.2 hlt_i, vertex_lt_mul j.2 hlt_j, ?_, Or.inl hmem⟩
      rw [div_eq_color hlt_i, div_eq_color hlt_j]
      exact Fin.val_ne_of_ne hij
  · have hdef : cliqueToMCC c = ⟨2, 1, []⟩ := by
      simp [cliqueToMCC, vs, n, hmn]
    rw [hdef, mem_Clique_iff]
    constructor
    · rintro ⟨f, hf⟩
      have h := hf ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      rcases h with ⟨_, _, _, hmem | hmem⟩ <;> simp at hmem
    · rintro ⟨S, hSv, -, hcard⟩
      have hsub : S ⊆ vs.toFinset := by
        intro v hv
        exact List.mem_toFinset.mpr (Cslib.Complexity.Graph.mem_distinctVertices.mpr (hSv v hv))
      have hle : S.card ≤ vs.toFinset.card := Finset.card_le_card hsub
      have hle2 : vs.toFinset.card ≤ n := List.toFinset_card_le vs
      rw [hcard] at hle
      exact (hmn (le_trans hle hle2)).elim

private theorem computableInPolyTime_getD_nat :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 0)
      (encPair (encList encNat) encUnary) encNat := by
  have h : (fun p : List ℕ × ℕ => p.1.getD p.2 0) =
      fun p : List ℕ × ℕ => (p.1.drop p.2).headD 0 := by
    funext ⟨l, i⟩
    induction l generalizing i with
    | nil => simp
    | cons a t ih =>
        cases i with
        | zero => simp
        | succ i => exact ih i
  rw [h]
  fun_prop

private theorem decide_eq_beq (a b : ℕ) : decide (a = b) = (a == b) := by
  by_cases h : a = b <;> simp [h]

private theorem decide_ne_not_beq (a b : ℕ) : decide (a ≠ b) = !(a == b) := by
  by_cases h : a = b <;> simp [h]

private theorem computableInPolyTime_distinctColorPairs :
    ComputableInPolyTime distinctColorPairs encUnary (encList (encPair encUnary encUnary)) := by
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => decide (p.1.2 ≠ p.2))
      (encPair (encPair encUnary encUnary) encUnary) encBool := by
    have heq : (fun p : (ℕ × ℕ) × ℕ => decide (p.1.2 ≠ p.2)) =
        fun p => !(p.1.2 == p.2) := funext fun p => decide_ne_not_beq p.1.2 p.2
    rw [heq]
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop))
  have hstep : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((List.range p.1).filter fun i' => decide (p.2 ≠ i')).map fun i' => (p.2, i'))
      (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
    have h1 : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range p.1).filter fun i' => decide (p.2 ≠ i'))
        (encPair encUnary encUnary) (encList encUnary) :=
      ComputableInPolyTime.filterWith hfilt ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (by fun_prop))
    exact ComputableInPolyTime.mapWith
      (ComputableInPolyTime.id' (encIn := encPair encUnary encUnary))
      (ComputableInPolyTime.snd (enc₁ := encUnary) (enc₂ := encUnary)) h1
  unfold distinctColorPairs
  exact ComputableInPolyTime.flatMapWith hstep ComputableInPolyTime.id'
    ComputableInPolyTime.range

private theorem computableInPolyTime_adjIndexPairs :
    ComputableInPolyTime adjIndexPairs encGraph (encList (encPair encUnary encUnary)) := by
  have hget : ∀ {γ : Type} {enc : γ ↪ List Bool} {l : γ → List ℕ} {i : γ → ℕ},
      ComputableInPolyTime l enc (encList encNat) →
      ComputableInPolyTime i enc encUnary →
      ComputableInPolyTime (fun x => (l x).getD (i x) 0) enc encNat :=
    fun hl hi => computableInPolyTime_getD_nat.comp (hl.prod hi)
  have hfilt : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        p.1.1.adjBool (p.1.1.distinctVertices.getD p.1.2 0)
          (p.1.1.distinctVertices.getD p.2 0))
      (encPair (encPair encGraph encUnary) encUnary) encBool :=
    Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp (by fun_prop)
      (hget (by fun_prop) (by fun_prop)) (hget (by fun_prop) (by fun_prop))
  have hstep : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        ((List.range p.1.distinctVertices.length).filter fun j' =>
          p.1.adjBool (p.1.distinctVertices.getD p.2 0)
            (p.1.distinctVertices.getD j' 0)).map fun j' => (p.2, j'))
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) := by
    have h1 : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          (List.range p.1.distinctVertices.length).filter fun j' =>
            p.1.adjBool (p.1.distinctVertices.getD p.2 0)
              (p.1.distinctVertices.getD j' 0))
        (encPair encGraph encUnary) (encList encUnary) :=
      ComputableInPolyTime.filterWith hfilt ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (by fun_prop))
    exact ComputableInPolyTime.mapWith
      (ComputableInPolyTime.id' (encIn := encPair encUnary encUnary))
      (ComputableInPolyTime.snd (enc₁ := encGraph) (enc₂ := encUnary)) h1
  unfold adjIndexPairs
  exact ComputableInPolyTime.flatMapWith hstep ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (by fun_prop))

private theorem computableInPolyTime_cliqueToMCCEdges :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => cliqueToMCCEdges p.1 p.2)
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
  have hpair : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (q.1.2.1 * q.1.1.1.distinctVertices.length + q.2.1,
         q.1.2.2 * q.1.1.1.distinctVertices.length + q.2.2))
      (encPair (encPair (encPair encGraph encUnary) (encPair encUnary encUnary))
        (encPair encUnary encUnary))
      (encPair encNat encNat) := by
    have hn : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          q.1.1.1.distinctVertices.length)
        (encPair (encPair (encPair encGraph encUnary) (encPair encUnary encUnary))
          (encPair encUnary encUnary)) encUnary := by fun_prop
    have hu : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          q.1.2.1 * q.1.1.1.distinctVertices.length + q.2.1)
        (encPair (encPair (encPair encGraph encUnary) (encPair encUnary encUnary))
          (encPair encUnary encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (by fun_prop) hn) (by fun_prop))
    have hv : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          q.1.2.2 * q.1.1.1.distinctVertices.length + q.2.2)
        (encPair (encPair (encPair encGraph encUnary) (encPair encUnary encUnary))
          (encPair encUnary encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (by fun_prop) hn) (by fun_prop))
    exact hu.prod hv
  have hinner : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ) =>
        (adjIndexPairs q.1.1).map fun ep =>
          (q.2.1 * q.1.1.distinctVertices.length + ep.1,
           q.2.2 * q.1.1.distinctVertices.length + ep.2))
      (encPair (encPair encGraph encUnary) (encPair encUnary encUnary))
      (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWith hpair ComputableInPolyTime.id'
      (computableInPolyTime_adjIndexPairs.comp (by fun_prop))
  unfold cliqueToMCCEdges
  exact ComputableInPolyTime.flatMapWith hinner ComputableInPolyTime.id'
    (computableInPolyTime_distinctColorPairs.comp (by fun_prop))

theorem computableInPolyTime_cliqueToMCC :
    ComputableInPolyTime cliqueToMCC encCliqueInstance encMultiColoredCliqueInstance := by
  have hg : ComputableInPolyTime (fun c : CliqueInstance => c.graph)
      encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime ComputableInPolyTime.id'
  have hm : ComputableInPolyTime (fun c : CliqueInstance => c.m)
      encCliqueInstance encNat :=
    encCliqueInstance_m_polyTime ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun c : CliqueInstance => c.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length encNat).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hg)
  have hk : ComputableInPolyTime
      (fun c : CliqueInstance => min c.m c.graph.distinctVertices.length)
      encCliqueInstance encUnary := by
    have h1 : (fun c : CliqueInstance => min c.m c.graph.distinctVertices.length) =
        fun c => min c.graph.distinctVertices.length c.m := funext fun c => Nat.min_comm _ _
    rw [h1]
    exact ComputableInPolyTime.binary_min_unary' hn hm
  have hcond : ComputableInPolyTime
      (fun c : CliqueInstance => decide (c.m ≤ c.graph.distinctVertices.length))
      encCliqueInstance encBool := by
    have hnb : ComputableInPolyTime
        (fun c : CliqueInstance => c.graph.distinctVertices.length)
        encCliqueInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp hn
    have hlt : ComputableInPolyTime
        (fun c : CliqueInstance => decide (c.graph.distinctVertices.length < c.m))
        encCliqueInstance encBool :=
      ComputableInPolyTime.binary_lt' hnb hm
    have heq : (fun c : CliqueInstance => decide (c.m ≤ c.graph.distinctVertices.length)) =
        fun c => !(decide (c.graph.distinctVertices.length < c.m)) := by
      funext c
      by_cases h : c.m ≤ c.graph.distinctVertices.length <;> simp [h, Nat.lt_of_not_ge]
    rw [heq]
    exact ComputableInPolyTime.bool_not.comp hlt
  have hedges : ComputableInPolyTime
      (fun c : CliqueInstance =>
        cliqueToMCCEdges c.graph (min c.m c.graph.distinctVertices.length))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    have hprod := hg.prod hk
    have hcomp := computableInPolyTime_cliqueToMCCEdges.comp hprod
    have heq : ((fun p : Cslib.Complexity.Graph × ℕ => cliqueToMCCEdges p.1 p.2) ∘
        (fun c : CliqueInstance => (c.graph, min c.m c.graph.distinctVertices.length))) =
        (fun c : CliqueInstance =>
          cliqueToMCCEdges c.graph (min c.m c.graph.distinctVertices.length)) := rfl
    rwa [heq] at hcomp
  have hyes : ComputableInPolyTime
      (fun c : CliqueInstance =>
        MultiColoredCliqueInstance.mk (min c.m c.graph.distinctVertices.length)
          c.graph.distinctVertices.length
          (cliqueToMCCEdges c.graph (min c.m c.graph.distinctVertices.length)))
      encCliqueInstance encMultiColoredCliqueInstance :=
    encMultiColoredCliqueInstance_mk_polyTime hk hn hedges
  have hno :
      ComputableInPolyTime (fun _ : CliqueInstance => (⟨2, 1, []⟩ : MultiColoredCliqueInstance))
        encCliqueInstance encMultiColoredCliqueInstance :=
    encMultiColoredCliqueInstance_mk_polyTime
      (ComputableInPolyTime.const (encIn := encCliqueInstance) (encOut := encUnary) 2)
      (ComputableInPolyTime.const (encIn := encCliqueInstance) (encOut := encUnary) 1)
      (ComputableInPolyTime.const (encIn := encCliqueInstance)
        (encOut := encList (encPair encNat encNat)) [])
  have hres := ComputableInPolyTime.ite' hcond hyes hno
  have hfun : (fun c : CliqueInstance =>
      if decide (c.m ≤ c.graph.distinctVertices.length) then
        MultiColoredCliqueInstance.mk (min c.m c.graph.distinctVertices.length)
          c.graph.distinctVertices.length
          (cliqueToMCCEdges c.graph (min c.m c.graph.distinctVertices.length))
      else ⟨2, 1, []⟩) = cliqueToMCC := by
    funext c
    rfl
  rwa [hfun] at hres

/-- `Clique` reduces to `MultiColoredClique` in polynomial time. -/
theorem polyTimeReducible_Clique_MultiColoredClique :
    PolyTimeReducible encCliqueInstance encMultiColoredCliqueInstance Clique MultiColoredClique :=
  ⟨cliqueToMCC, computableInPolyTime_cliqueToMCC, fun c => (cliqueToMCC_mem_iff c).symm⟩

/-- `MultiColoredClique` is `NP`-hard. -/
theorem multiColoredClique_npHard :
    NPHard encMultiColoredCliqueInstance MultiColoredClique :=
  Clique_npHard.trans polyTimeReducible_Clique_MultiColoredClique

/-- Executable verifier for `MultiColoredClique` given an instance and a certificate listing one
vertex index `j_i < classSize` for each color class `i < numColors`. -/
@[expose]
def mccCheck (p : MultiColoredCliqueInstance × List ℕ) : Bool :=
  let x := p.1
  let w := p.2
  decide (w.length = x.numColors) &&
    (List.range x.numColors).all fun i =>
      let j := w.getD i 0
      decide (j < x.classSize) &&
        (List.range x.numColors).all fun i' =>
          decide (i = i') ||
            let u := i * x.classSize + j
            let v := i' * x.classSize + w.getD i' 0
            decide ((u, v) ∈ x.edges) || decide ((v, u) ∈ x.edges)

theorem mccCheck_sound (x : MultiColoredCliqueInstance) (w : List ℕ)
    (h : mccCheck (x, w) = true) : x ∈ MultiColoredClique := by
  simp only [mccCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨_, hall⟩ := h
  refine ⟨fun i => ⟨w.getD i.1 0, (hall i.1 i.2).1⟩, fun i j hij => ?_⟩
  have hji := (hall i.1 i.2).2 j.1 j.2
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  have hlti : w.getD i.1 0 < x.classSize := (hall i.1 i.2).1
  have hltj : w.getD j.1 0 < x.classSize := (hall j.1 j.2).1
  refine ⟨vertex_lt_mul i.2 hlti, vertex_lt_mul j.2 hltj, ?_, ?_⟩
  · rw [div_eq_color hlti, div_eq_color hltj]
    exact hne
  · rcases hji with heq | hmem
    · exact (hne heq).elim
    · exact hmem

private theorem encUnary_len_eq (m : ℕ) : (encUnary m).length = m :=
  List.length_replicate

theorem mccCheck_complete (x : MultiColoredCliqueInstance) (hx : x ∈ MultiColoredClique) :
    ∃ w : List ℕ, mccCheck (x, w) = true ∧
      (encList encUnary w).length ≤
        (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + 4).eval
          (encMultiColoredCliqueInstance x).length := by
  obtain ⟨f, hf⟩ := hx
  let w : List ℕ := (List.range x.numColors).map fun i =>
    if hi : i < x.numColors then (f ⟨i, hi⟩).1 else 0
  have hlen : w.length = x.numColors := by simp [w]
  have hget : ∀ (i : ℕ) (hi : i < x.numColors), w.getD i 0 = (f ⟨i, hi⟩).1 := by
    intro i hi
    have hlt : i < w.length := by rw [hlen]; exact hi
    rw [List.getD_eq_getElem _ _ hlt]
    simp [w, hi]
  refine ⟨w, ?_, ?_⟩
  · simp only [mccCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    refine ⟨hlen, fun i hi => ⟨?_, fun i' hi' => ?_⟩⟩
    · rw [hget i hi]
      exact (f ⟨i, hi⟩).2
    · by_cases heq : i = i'
      · exact Or.inl heq
      · refine Or.inr ?_
        rw [hget i hi, hget i' hi']
        exact (hf ⟨i, hi⟩ ⟨i', hi'⟩ (fun hEq => heq (congrArg Fin.val hEq))).2.2.2
  · have hbound : ∀ m ∈ w, (encUnary m).length ≤ x.classSize := by
      intro m hm
      simp only [w, List.mem_map, List.mem_range] at hm
      obtain ⟨i, hi, rfl⟩ := hm
      simp only [hi, ↓reduceDIte, encUnary_len_eq]
      exact Nat.le_of_lt (f ⟨i, hi⟩).2
    have hlist_le : ∀ l : List ℕ, (∀ m ∈ l, (encUnary m).length ≤ x.classSize) →
        (encList encUnary l).length ≤ l.length * (2 * x.classSize + 1) := by
      intro l hb
      induction l with
      | nil => simp
      | cons a t ih =>
          have ha : (encUnary a).length ≤ x.classSize := hb a List.mem_cons_self
          have ht := ih fun m hm => hb m (List.mem_cons_of_mem a hm)
          rw [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
            Nat.one_mul]
          omega
    have hlist_w := hlist_le w hbound
    have hk_le : x.numColors ≤ (encMultiColoredCliqueInstance x).length := by
      have h1 : (encUnary x.numColors).length = x.numColors := encUnary_len_eq _
      enc_len [encMultiColoredCliqueInstance_apply]
    have hn_le : x.classSize ≤ (encMultiColoredCliqueInstance x).length := by
      have h1 : (encUnary x.classSize).length = x.classSize := encUnary_len_eq _
      enc_len [encMultiColoredCliqueInstance_apply]
    set L := (encMultiColoredCliqueInstance x).length
    have h1 : w.length * (2 * x.classSize + 1) ≤ L * (2 * L + 1) := by
      rw [hlen]
      exact Nat.mul_le_mul hk_le (by omega)
    have h2 : L * (2 * L + 1) ≤ (Polynomial.C 4 * Polynomial.X ^ 2 +
        Polynomial.C 4 * Polynomial.X + 4).eval L := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      nlinarith
    exact le_trans hlist_w (le_trans h1 h2)

private theorem computableInPolyTime_getD_unary :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 0)
      (encPair (encList encUnary) encUnary) encUnary := by
  have h : (fun p : List ℕ × ℕ => p.1.getD p.2 0) =
      fun p : List ℕ × ℕ => (p.1.drop p.2).headD 0 := by
    funext ⟨l, i⟩
    induction l generalizing i with
    | nil => simp
    | cons a t ih =>
        cases i with
        | zero => simp
        | succ i => exact ih i
  rw [h]
  fun_prop

theorem computableInPolyTime_mccCheck :
    ComputableInPolyTime mccCheck
      (encPair encMultiColoredCliqueInstance (encList encUnary)) encBool := by
  unfold mccCheck
  let encP := encPair encMultiColoredCliqueInstance (encList encUnary)
  let encQ1 := encPair encP encUnary
  let encQ2 := encPair encQ1 encUnary
  have hget : ∀ {γ : Type} {enc : γ ↪ List Bool} {l : γ → List ℕ} {i : γ → ℕ},
      ComputableInPolyTime l enc (encList encUnary) →
      ComputableInPolyTime i enc encUnary →
      ComputableInPolyTime (fun x => (l x).getD (i x) 0) enc encUnary :=
    fun hl hi => computableInPolyTime_getD_unary.comp (hl.prod hi)
  have hlen : ComputableInPolyTime
      (fun p : MultiColoredCliqueInstance × List ℕ => decide (p.2.length = p.1.numColors))
      encP encBool := by
    have heq : (fun p : MultiColoredCliqueInstance × List ℕ =>
        decide (p.2.length = p.1.numColors)) = fun p => p.2.length == p.1.numColors :=
      funext fun p => decide_eq_beq p.2.length p.1.numColors
    rw [heq]
    exact ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop)
  have hinner2 : ComputableInPolyTime
      (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ =>
        let x := q.1.1.1
        let w := q.1.1.2
        let i := q.1.2
        let i' := q.2
        decide (i = i') ||
          let u := i * x.classSize + w.getD i 0
          let v := i' * x.classSize + w.getD i' 0
          decide ((u, v) ∈ x.edges) || decide ((v, u) ∈ x.edges))
      encQ2 encBool := by
    have hw : ComputableInPolyTime
        (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ => q.1.1.2)
        encQ2 (encList encUnary) := by fun_prop
    have hi : ComputableInPolyTime
        (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ => q.1.2)
        encQ2 encUnary := by fun_prop
    have hi' : ComputableInPolyTime
        (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ => q.2)
        encQ2 encUnary := by fun_prop
    have hn : ComputableInPolyTime
        (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ => q.1.1.1.classSize)
        encQ2 encUnary := by fun_prop
    have hedges : ComputableInPolyTime
        (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ => q.1.1.1.edges)
        encQ2 (encList (encPair encNat encNat)) := by fun_prop
    have hu : ComputableInPolyTime
        (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ =>
          q.1.2 * q.1.1.1.classSize + q.1.1.2.getD q.1.2 0) encQ2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi hn) (hget hw hi))
    have hv : ComputableInPolyTime
        (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ =>
          q.2 * q.1.1.1.classSize + q.1.1.2.getD q.2 0) encQ2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi' hn) (hget hw hi'))
    have heq : ComputableInPolyTime
        (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ => decide (q.1.2 = q.2))
        encQ2 encBool := by
      have h : (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ => decide (q.1.2 = q.2)) =
          fun q => q.1.2 == q.2 := funext fun q => decide_eq_beq q.1.2 q.2
      rw [h]
      exact ComputableInPolyTime.unary_beq hi hi'
    have hmem1 : ComputableInPolyTime
        (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ =>
          decide ((q.1.2 * q.1.1.1.classSize + q.1.1.2.getD q.1.2 0,
            q.2 * q.1.1.1.classSize + q.1.1.2.getD q.2 0) ∈ q.1.1.1.edges)) encQ2 encBool :=
      ComputableInPolyTime.decide_mem hedges (hu.prod hv)
    have hmem2 : ComputableInPolyTime
        (fun q : ((MultiColoredCliqueInstance × List ℕ) × ℕ) × ℕ =>
          decide ((q.2 * q.1.1.1.classSize + q.1.1.2.getD q.2 0,
            q.1.2 * q.1.1.1.classSize + q.1.1.2.getD q.1.2 0) ∈ q.1.1.1.edges)) encQ2 encBool :=
      ComputableInPolyTime.decide_mem hedges (hv.prod hu)
    exact ComputableInPolyTime.bool_or' heq (ComputableInPolyTime.bool_or' hmem1 hmem2)
  have hinner1 : ComputableInPolyTime
      (fun q : (MultiColoredCliqueInstance × List ℕ) × ℕ =>
        let x := q.1.1
        let w := q.1.2
        let i := q.2
        decide (w.getD i 0 < x.classSize) &&
          (List.range x.numColors).all fun i' =>
            decide (i = i') ||
              let u := i * x.classSize + w.getD i 0
              let v := i' * x.classSize + w.getD i' 0
              decide ((u, v) ∈ x.edges) || decide ((v, u) ∈ x.edges))
      encQ1 encBool := by
    have hw1 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × List ℕ) × ℕ => q.1.2)
        encQ1 (encList encUnary) := by fun_prop
    have hi1 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × List ℕ) × ℕ => q.2)
        encQ1 encUnary := by fun_prop
    have hn1 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × List ℕ) × ℕ => q.1.1.classSize)
        encQ1 encUnary := by fun_prop
    have hk1 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × List ℕ) × ℕ => q.1.1.numColors)
        encQ1 encUnary := by fun_prop
    have hlt : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × List ℕ) × ℕ =>
          decide (q.1.2.getD q.2 0 < q.1.1.classSize)) encQ1 encBool :=
      ComputableInPolyTime.unary_lt' (hget hw1 hi1) hn1
    have hall2 : ComputableInPolyTime
        (fun q : (MultiColoredCliqueInstance × List ℕ) × ℕ =>
          (List.range q.1.1.numColors).all fun i' =>
            decide (q.2 = i') ||
              let u := q.2 * q.1.1.classSize + q.1.2.getD q.2 0
              let v := i' * q.1.1.classSize + q.1.2.getD i' 0
              decide ((u, v) ∈ q.1.1.edges) || decide ((v, u) ∈ q.1.1.edges)) encQ1 encBool :=
      ComputableInPolyTime.allWith hinner2 ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp hk1)
    exact ComputableInPolyTime.bool_and' hlt hall2
  have hall1 : ComputableInPolyTime
      (fun p : MultiColoredCliqueInstance × List ℕ =>
        (List.range p.1.numColors).all fun i =>
          decide (p.2.getD i 0 < p.1.classSize) &&
            (List.range p.1.numColors).all fun i' =>
              decide (i = i') ||
                let u := i * p.1.classSize + p.2.getD i 0
                let v := i' * p.1.classSize + p.2.getD i' 0
                decide ((u, v) ∈ p.1.edges) || decide ((v, u) ∈ p.1.edges))
      encP encBool :=
    ComputableInPolyTime.allWith hinner1 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (by fun_prop))
  exact ComputableInPolyTime.bool_and' hlen hall1

/-- `MultiColoredClique` belongs to `NP`. -/
theorem multiColoredClique_mem_NP :
    MultiColoredClique ∈ NP encMultiColoredCliqueInstance :=
  mem_NP_of_check (Decoder.list Decoder.unary) computableInPolyTime_mccCheck
    mccCheck_sound mccCheck_complete

/-- **Multi-Colored Clique is NP-complete** (`arXiv:2406.05742`, Section 2). -/
theorem multiColoredClique_npComplete :
    NPComplete encMultiColoredCliqueInstance MultiColoredClique :=
  ⟨multiColoredClique_mem_NP, multiColoredClique_npHard⟩

end Papers.arxiv_2406_05742
