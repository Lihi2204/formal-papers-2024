module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.Basic
public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Graph Primitives & Canonical Normalization (`arXiv:2404.10023`)

This module provides polynomial-time graph primitives on `Cslib.Complexity.Graph` and connects them
to `SimpleGraph` predicates on `G.induced`:

- `normalizeGraph`: reindexes `G.distinctVertices` to `0, ..., n - 1` with deduplicated canonical
  edges, preserving graph isomorphism and bounding `(encGraph (normalizeGraph G)).length` by a
  cubic polynomial in `n = G.distinctVertices.length`.
- `neighborsList`, `degreeNat`, `isCliqueList`, `isClusterBool`, `isUniformClusterBool`:
  polynomial-time executable graph predicates matching `G.induced`.
- `reachableList`, `componentsList`: polynomial-time connected component decomposition.
- `greedyMaximalP3`: polynomial-time maximal vertex-disjoint induced `P_3` packing.
- `allWithInput`: polynomial-time universal quantifier combinator over input-dependent lists.
- `mkVertexKernel`: general helper turning a vertex-bounded polynomial-time graph reduction
  `(G, k) ↦ (G', k')` into a certified `Cslib.Complexity.IsKernelization`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Canonical Graph Normalization -/

/-- Reindex `G.distinctVertices` to `[0, 1, ..., n - 1]` with canonical edges `(i, j)` (`i < j`)
whenever the `i`-th and `j`-th distinct vertices of `G` are adjacent. -/
@[expose] def normalizeGraph (G : Graph) : Graph :=
  let vs := G.distinctVertices
  let n := vs.length
  let es := (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)
  ⟨List.range n, es⟩

theorem normalizeGraph_vertices (G : Graph) :
    (normalizeGraph G).vertices = List.range G.distinctVertices.length := rfl

theorem mem_normalizeGraph_vertices (G : Graph) (i : ℕ) :
    i ∈ (normalizeGraph G).vertices ↔ i < G.distinctVertices.length := by
  simp [normalizeGraph]

theorem normalizeGraph_distinctVertices_length (G : Graph) :
    (normalizeGraph G).distinctVertices.length = G.distinctVertices.length := by
  rw [Graph.length_distinctVertices, normalizeGraph_vertices, List.toFinset_range,
    Finset.card_range]

theorem normalizeGraph_adj_iff (G : Graph) {i j : ℕ}
    (hi : i < G.distinctVertices.length) (hj : j < G.distinctVertices.length) :
    (normalizeGraph G).toSimpleGraph.Adj i j ↔
      G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  rw [Graph.toSimpleGraph_adj]
  simp only [normalizeGraph, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hij, ⟨a, _, b, ⟨_, hab, hadj⟩, rfl, rfl⟩ | ⟨a, _, b, ⟨_, hab, hadj⟩, rfl, rfl⟩⟩
    · exact hadj
    · exact hadj.symm
  · intro hadj
    have hij : i ≠ j := fun h => by subst h; exact G.toSimpleGraph.loopless.irrefl _ hadj
    refine ⟨hij, ?_⟩
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl ⟨i, hi, j, ⟨hj, hlt, hadj⟩, rfl, rfl⟩
    · exact Or.inr ⟨j, hj, i, ⟨hi, hgt, hadj.symm⟩, rfl, rfl⟩

/-- `normalizeGraph G` has an induced simple graph isomorphic to `G.induced`. -/
noncomputable def normalizeGraphIso (G : Graph) : (normalizeGraph G).induced ≃g G.induced where
  toFun x := G.vertexEquiv ⟨x.1, (mem_normalizeGraph_vertices G x.1).mp x.2⟩
  invFun y := ⟨(G.vertexEquiv.symm y).1,
    (mem_normalizeGraph_vertices G _).mpr (G.vertexEquiv.symm y).2⟩
  left_inv x := by
    ext
    simp
  right_inv y := by
    simp
  map_rel_iff' := by
    intro x y
    change G.toSimpleGraph.Adj
        (G.vertexEquiv ⟨x.1, (mem_normalizeGraph_vertices G x.1).mp x.2⟩).1
        (G.vertexEquiv ⟨y.1, (mem_normalizeGraph_vertices G y.1).mp y.2⟩).1 ↔
      (normalizeGraph G).toSimpleGraph.Adj x.1 y.1
    rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply,
      normalizeGraph_adj_iff G ((mem_normalizeGraph_vertices G x.1).mp x.2)
        ((mem_normalizeGraph_vertices G y.1).mp y.2)]

private theorem length_encNat_le_self (k : ℕ) : (encNat k).length ≤ k := by
  simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_self k

/-- Polynomial bound on the binary encoding length of `normalizeGraph G` solely in terms of the
number of distinct vertices `n = G.distinctVertices.length`. -/
theorem length_encGraph_normalizeGraph_le (G : Graph) :
    (encGraph (normalizeGraph G)).length ≤ 16 * (G.distinctVertices.length + 1) ^ 3 := by
  set n := G.distinctVertices.length
  have hv : (encList encNat (normalizeGraph G).vertices).length ≤ n * (2 * n + 1) := by
    rw [normalizeGraph_vertices, length_encList]
    have hle : ∀ x ∈ (List.range n).map (fun a => 2 * (encNat a).length + 1), x ≤ 2 * n + 1 := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rw [List.mem_range] at ha
      have := length_encNat_le_self a
      omega
    have hsum := List.sum_le_length_nsmul _ (2 * n + 1) hle
    simpa only [List.length_map, List.length_range, smul_eq_mul] using hsum
  have he_len : (normalizeGraph G).edges.length ≤ n * n := by
    change ((List.range n).flatMap fun i =>
      ((List.range n).filter fun j =>
        decide (i < j) && G.adjBool (G.distinctVertices.getD i 0)
          (G.distinctVertices.getD j 0)).map fun j => (i, j)).length ≤ n * n
    rw [List.length_flatMap]
    have hle : ∀ x ∈ (List.range n).map (fun i =>
        (((List.range n).filter fun j =>
          decide (i < j) && G.adjBool (G.distinctVertices.getD i 0)
            (G.distinctVertices.getD j 0)).map fun j => (i, j)).length), x ≤ n := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hsum := List.sum_le_length_nsmul _ n hle
    simpa only [List.length_map, List.length_range, smul_eq_mul] using hsum
  have he : (encList (encPair encNat encNat) (normalizeGraph G).edges).length ≤
      n * n * (6 * n + 3) := by
    rw [length_encList]
    have hle : ∀ x ∈ (normalizeGraph G).edges.map
        (fun p => 2 * (encPair encNat encNat p).length + 1), x ≤ 6 * n + 3 := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
      simp only [normalizeGraph, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq] at hab
      obtain ⟨i, hi, j, ⟨hj, _⟩, rfl, rfl⟩ := hab
      rw [length_encPair]
      dsimp only
      have ha := length_encNat_le_self i
      have hb := length_encNat_le_self j
      omega
    have hsum := List.sum_le_length_nsmul _ (6 * n + 3) hle
    simp only [List.length_map, smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ he_len)
  have henc : (encGraph (normalizeGraph G)).length =
      2 * (encList encNat (normalizeGraph G).vertices).length + 1 +
        (encList (encPair encNat encNat) (normalizeGraph G).edges).length := by
    rw [encGraph_apply, length_encPair]
  rw [henc]
  nlinarith

/-- Computing `normalizeGraph` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_normalizeGraph :
    ComputableInPolyTime normalizeGraph encGraph encGraph := by
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hvs
  have hrange : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encNat) := by
    have hr : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
        encGraph (encList encUnary) :=
      ComputableInPolyTime.range.comp hn
    have hconv : ComputableInPolyTime (List.map (id : ℕ → ℕ))
        (encList encUnary) (encList encNat) :=
      ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary
    simpa [List.map_id] using hconv.comp hr
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0)
              (p.1.distinctVertices.getD j 0)).map fun j => (p.2, j))
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
    have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) (encPair encGraph encNat) encGraph :=
      fst encGraph encNat
    have hlist : ComputableInPolyTime
        (fun p : Graph × ℕ => List.range p.1.distinctVertices.length)
        (encPair encGraph encNat) (encList encNat) := hrange.comp hG
    have hfilt : ComputableInPolyTime
        (fun p : Graph × ℕ =>
          (List.range p.1.distinctVertices.length).filter fun j =>
            decide (p.2 < j) &&
              p.1.adjBool (p.1.distinctVertices.getD p.2 0)
                (p.1.distinctVertices.getD j 0))
        (encPair encGraph encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hlist ?_
      have h1 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
          (encPair (encPair encGraph encNat) encNat) encBool := by
        polytime
      have h2 : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
          (encPair (encPair encGraph encNat) encNat) encNat :=
        ComputableInPolyTime.listGetD_binary 0
          (hvs.comp ((fst encGraph encNat).comp (fst _ _)))
          ((snd encGraph encNat).comp (fst _ _))
      have h3 : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0)
          (encPair (encPair encGraph encNat) encNat) encNat :=
        ComputableInPolyTime.listGetD_binary 0
          (hvs.comp ((fst encGraph encNat).comp (fst _ _))) (snd _ _)
      have hadj : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ =>
            q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.distinctVertices.getD q.2 0))
          (encPair (encPair encGraph encNat) encNat) encBool :=
        Graph.computableInPolyTime_adjBool_comp ((fst encGraph encNat).comp (fst _ _)) h2 h3
      exact bool_and.comp (h1.prod hadj)
    have hpair : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => (q.1.2, q.2))
        (encPair (encPair encGraph encNat) encNat) (encPair encNat encNat) := by
      fun_prop
    exact ComputableInPolyTime.mapWithInput hfilt hpair
  have hes : ComputableInPolyTime
      (fun G : Graph => (normalizeGraph G).edges)
      encGraph (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput hrange hinner
  exact encGraph_mk_polyTime hrange hes

/-! ### Executable Polynomial-Time Graph Predicates -/

/-- List of distinct neighbors of `u` in `G.distinctVertices`. -/
@[expose] def neighborsList (G : Graph) (u : ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => G.adjBool u v

/-- Degree of `u` in `G.induced` (as the length of `neighborsList G u`). -/
@[expose] def degreeNat (G : Graph) (u : ℕ) : ℕ :=
  (neighborsList G u).length

theorem mem_neighborsList (G : Graph) (u v : ℕ) :
    v ∈ neighborsList G u ↔ v ∈ G.vertices ∧ G.toSimpleGraph.Adj u v := by
  simp [neighborsList, Graph.mem_distinctVertices, Graph.adjBool_eq_true_iff]

theorem nodup_neighborsList (G : Graph) (u : ℕ) : (neighborsList G u).Nodup :=
  G.nodup_distinctVertices.filter _

theorem degreeNat_eq_degree (G : Graph) (u : {v // v ∈ G.vertices}) :
    degreeNat G u.1 = G.induced.degree u := by
  rw [degreeNat, ← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : (neighborsList G u.1).length = (neighborsList G u.1).toFinset.card :=
    (List.toFinset_card_of_nodup (nodup_neighborsList G u.1)).symm
  rw [h1]
  refine Finset.card_bij
    (fun x hx => ⟨x, (mem_neighborsList G u.1 x).mp (List.mem_toFinset.mp hx) |>.1⟩)
    ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    exact (mem_neighborsList G u.1 x).mp (List.mem_toFinset.mp hx) |>.2
  · intro x _ y _ hxy
    exact congrArg Subtype.val hxy
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact ⟨y.1, List.mem_toFinset.mpr ((mem_neighborsList G u.1 y.1).mpr ⟨y.2, hy⟩),
      Subtype.ext rfl⟩

@[fun_prop]
theorem computableInPolyTime_neighborsList :
    ComputableInPolyTime (fun p : Graph × ℕ => neighborsList p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  unfold neighborsList
  refine ComputableInPolyTime.filterWithInput
    (Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encNat)) ?_
  exact Graph.computableInPolyTime_adjBool_comp
    ((fst encGraph encNat).comp (fst _ _))
    ((snd encGraph encNat).comp (fst _ _))
    (snd _ _)

@[fun_prop]
theorem computableInPolyTime_degreeNat :
    ComputableInPolyTime (fun p : Graph × ℕ => degreeNat p.1 p.2)
      (encPair encGraph encNat) encUnary :=
  (ComputableInPolyTime.length (enc := encNat)).comp computableInPolyTime_neighborsList

/-- Executable test for whether a list of vertices forms a clique in `G`. -/
@[expose] def isCliqueList (G : Graph) (S : List ℕ) : Bool :=
  S.all fun u => S.all fun v => decide (u = v) || G.adjBool u v

theorem isCliqueList_eq_true_iff (G : Graph) (S : List ℕ) :
    isCliqueList G S = true ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.toSimpleGraph.Adj u v := by
  simp only [isCliqueList, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Graph.adjBool_eq_true_iff]
  constructor
  · intro h u hu v hv huv
    rcases h u hu v hv with rfl | hadj
    · exact absurd rfl huv
    · exact hadj
  · intro h u hu v hv
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr (h u hu v hv huv)

/-- Executable test for whether `G.induced` is a cluster graph (`P_3`-free). -/
@[expose] def isClusterBool (G : Graph) : Bool :=
  let vs := G.distinctVertices
  vs.all fun u => vs.all fun v => vs.all fun w =>
    !(G.adjBool u v && G.adjBool v w && decide (u ≠ w) && !G.adjBool u w)

theorem isClusterBool_eq_true_iff (G : Graph) :
    isClusterBool G = true ↔ IsClusterGraph G.induced := by
  rw [isClusterGraph_iff_adj_trans]
  simp only [isClusterBool, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.not_eq_false', Graph.adjBool_eq_true_iff, Graph.adjBool_eq_false_iff,
    decide_eq_false_iff_not, not_not, Graph.mem_distinctVertices]
  constructor
  · intro h ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huw huv hvw
    have h0 := h u hu v hv w hw
    rcases h0 with ((h1 | h2) | h3) | h4
    · exact absurd huv h1
    · exact absurd hvw h2
    · exact absurd (Subtype.ext h3) huw
    · exact h4
  · intro h u hu v hv w hw
    by_cases huv : G.toSimpleGraph.Adj u v
    · by_cases hvw : G.toSimpleGraph.Adj v w
      · by_cases huw : u = w
        · left; right; exact huw
        · right
          exact h ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ (fun heq => huw (congrArg Subtype.val heq)) huv hvw
      · left; left; right; exact hvw
    · left; left; left; exact huv

/-- Executable test for whether `G.induced` is a uniform cluster graph. -/
@[expose] def isUniformClusterBool (G : Graph) : Bool :=
  isClusterBool G &&
    G.distinctVertices.all fun u => G.distinctVertices.all fun v =>
      decide (degreeNat G u = degreeNat G v)

theorem isUniformClusterBool_eq_true_iff (G : Graph) :
    isUniformClusterBool G = true ↔ IsUniformClusterGraph G.induced := by
  rw [isUniformClusterGraph_iff_cluster_and_regular, isUniformClusterBool, Bool.and_eq_true,
    isClusterBool_eq_true_iff]
  simp only [List.all_eq_true, decide_eq_true_eq, Graph.mem_distinctVertices]
  constructor
  · rintro ⟨hcl, hreg⟩
    refine ⟨hcl, fun u v => ?_⟩
    rw [← degreeNat_eq_degree G u, ← degreeNat_eq_degree G v]
    exact hreg u.1 u.2 v.1 v.2
  · rintro ⟨hcl, hreg⟩
    refine ⟨hcl, fun u hu v hv => ?_⟩
    rw [degreeNat_eq_degree G ⟨u, hu⟩, degreeNat_eq_degree G ⟨v, hv⟩]
    exact hreg ⟨u, hu⟩ ⟨v, hv⟩

theorem allWithInput {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2)
      (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  ComputableInPolyTime.allWith htest id' hlist

@[fun_prop]
theorem computableInPolyTime_isCliqueList :
    ComputableInPolyTime (fun p : Graph × List ℕ => isCliqueList p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isCliqueList
  refine allWithInput (snd encGraph (encList encNat)) ?_
  refine allWithInput ((snd encGraph (encList encNat)).comp (fst _ _)) ?_
  have hG : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encGraph := by
    fun_prop
  have hu : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat := by
    fun_prop
  have hv : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat := by
    fun_prop
  have heq : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ => decide (q.1.2 = q.2))
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encBool := by
    polytime
  have hadj := Graph.computableInPolyTime_adjBool_comp hG hu hv
  exact bool_or.comp (heq.prod hadj)

@[fun_prop]
theorem computableInPolyTime_isClusterBool :
    ComputableInPolyTime isClusterBool encGraph encBool := by
  unfold isClusterBool
  have hvs := Graph.computableInPolyTime_distinctVertices
  refine allWithInput hvs ?_
  refine allWithInput (hvs.comp (fst _ _)) ?_
  refine allWithInput (hvs.comp ((fst _ _).comp (fst _ _))) ?_
  have hG : ComputableInPolyTime (fun q : ((Graph × ℕ) × ℕ) × ℕ => q.1.1.1)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encGraph := by fun_prop
  have hu : ComputableInPolyTime (fun q : ((Graph × ℕ) × ℕ) × ℕ => q.1.1.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by fun_prop
  have hv : ComputableInPolyTime (fun q : ((Graph × ℕ) × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by fun_prop
  have hw : ComputableInPolyTime (fun q : ((Graph × ℕ) × ℕ) × ℕ => q.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by fun_prop
  have h1 := Graph.computableInPolyTime_adjBool_comp hG hu hv
  have h2 := Graph.computableInPolyTime_adjBool_comp hG hv hw
  have h3 := Graph.computableInPolyTime_adjBool_comp hG hu hw
  have h4 : ComputableInPolyTime (fun q : ((Graph × ℕ) × ℕ) × ℕ => decide (q.1.1.2 ≠ q.2))
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encBool := by
    polytime
  exact bool_not.comp (bool_and.comp ((bool_and.comp ((bool_and.comp (h1.prod h2)).prod h4)).prod
    (bool_not.comp h3)))

@[fun_prop]
theorem computableInPolyTime_isUniformClusterBool :
    ComputableInPolyTime isUniformClusterBool encGraph encBool := by
  unfold isUniformClusterBool
  have hvs := Graph.computableInPolyTime_distinctVertices
  have hreg : ComputableInPolyTime
      (fun G : Graph => G.distinctVertices.all fun u => G.distinctVertices.all fun v =>
        decide (degreeNat G u = degreeNat G v)) encGraph encBool := by
    refine allWithInput hvs ?_
    refine allWithInput (hvs.comp (fst _ _)) ?_
    have hdu : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => degreeNat q.1.1 q.1.2)
        (encPair (encPair encGraph encNat) encNat) encUnary :=
      computableInPolyTime_degreeNat.comp (fst _ _)
    have hdv : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => degreeNat q.1.1 q.2)
        (encPair (encPair encGraph encNat) encNat) encUnary :=
      computableInPolyTime_degreeNat.comp (((fst encGraph encNat).comp (fst _ _)).prod (snd _ _))
    have heq : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => degreeNat q.1.1 q.1.2 == degreeNat q.1.1 q.2)
        (encPair (encPair encGraph encNat) encNat) encBool :=
      ComputableInPolyTime.unary_beq hdu hdv
    exact heq.of_enc_eq fun q => by
      by_cases h : degreeNat q.1.1 q.1.2 = degreeNat q.1.1 q.2 <;> simp [h]
  exact bool_and.comp (computableInPolyTime_isClusterBool.prod hreg)

/-! ### Induced Subgraphs and Connected Component Reachability -/

/-- The empty 0-vertex graph (a uniform cluster graph with 0 components). -/
@[expose] def graphK0 : Graph := ⟨[], []⟩

theorem graphK0_isUniformClusterGraph : IsUniformClusterGraph graphK0.induced := by
  refine ⟨0, ?_, ?_⟩
  · intro c; obtain ⟨⟨v, hv⟩, _⟩ := c.exists_rep; cases hv
  · intro c; obtain ⟨⟨v, hv⟩, _⟩ := c.exists_rep; cases hv

/-- Induced subgraph of `G` on the vertex list `keep` (filtering edges to those with both endpoints
in `keep`). -/
@[expose] def inducedSubgraphList (G : Graph) (keep : List ℕ) : Graph :=
  ⟨keep, G.edges.filter fun e => keep.contains e.1 && keep.contains e.2⟩

theorem inducedSubgraphList_adj_iff (G : Graph) (keep : List ℕ) {u v : ℕ}
    (hu : u ∈ keep) (hv : v ∈ keep) :
    (inducedSubgraphList G keep).toSimpleGraph.Adj u v ↔ G.toSimpleGraph.Adj u v := by
  simp only [Graph.toSimpleGraph_adj, inducedSubgraphList, List.mem_filter, Bool.and_eq_true,
    List.contains_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, ⟨h1, _, _⟩ | ⟨h2, _, _⟩⟩
    · exact ⟨hne, Or.inl h1⟩
    · exact ⟨hne, Or.inr h2⟩
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨hne, Or.inl ⟨h1, hu, hv⟩⟩
    · exact ⟨hne, Or.inr ⟨h2, hv, hu⟩⟩

theorem length_encList_filter_le {α : Type} (enc : α ↪ List Bool) (l : List α)
    (p : α → Bool) :
    (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    cases p a <;>
      simp only [↓reduceIte, Bool.false_eq_true, length_encList, List.map_cons,
        List.sum_cons] at ih ⊢ <;> omega

@[fun_prop]
theorem computableInPolyTime_inducedSubgraphList :
    ComputableInPolyTime (fun p : Graph × List ℕ => inducedSubgraphList p.1 p.2)
      (encPair encGraph (encList encNat)) encGraph := by
  unfold inducedSubgraphList
  have hkeep : ComputableInPolyTime (fun p : Graph × List ℕ => p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := snd _ _
  have hedges : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.edges)
      (encPair encGraph (encList encNat)) (encList (encPair encNat encNat)) := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        p.1.edges.filter fun e => p.2.contains e.1 && p.2.contains e.2)
      (encPair encGraph (encList encNat)) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hedges ?_
    have h1 : ComputableInPolyTime (fun q : (Graph × List ℕ) × (ℕ × ℕ) => q.1.2.contains q.2.1)
        (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encBool := by
      polytime
    have h2 : ComputableInPolyTime (fun q : (Graph × List ℕ) × (ℕ × ℕ) => q.1.2.contains q.2.2)
        (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encBool := by
      polytime
    exact bool_and.comp (h1.prod h2)
  exact encGraph_mk_polyTime hkeep hfilt

/-- One BFS expansion step keeping a canonical sublist of `G.distinctVertices`. -/
@[expose] def reachStep (G : Graph) (acc : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => acc.contains v || acc.any fun w => G.adjBool w v

/-- Connected component of `u` in `G.distinctVertices`, computed by `|V|` BFS expansion steps. -/
@[expose] def reachableList (G : Graph) (u : ℕ) : List ℕ :=
  (reachStep G)^[G.distinctVertices.length] (G.distinctVertices.filter fun v => decide (v = u))

theorem nodup_reachStep (G : Graph) (acc : List ℕ) : (reachStep G acc).Nodup :=
  G.nodup_distinctVertices.filter _

theorem mem_reachStep (G : Graph) (acc : List ℕ) (v : ℕ) :
    v ∈ reachStep G acc ↔
      v ∈ G.vertices ∧ (v ∈ acc ∨ ∃ w ∈ acc, G.toSimpleGraph.Adj w v) := by
  simp [reachStep, Graph.mem_distinctVertices, List.contains_eq_mem, Graph.adjBool_eq_true_iff]

private theorem mem_reachStep_mono (G : Graph) {acc : List ℕ} {v : ℕ}
    (hv : v ∈ G.vertices) (hmem : v ∈ acc) : v ∈ reachStep G acc :=
  (mem_reachStep G acc v).mpr ⟨hv, Or.inl hmem⟩

private theorem mem_reachStep_iter_mono (G : Graph) (init : List ℕ)
    (hinit : ∀ x ∈ init, x ∈ G.vertices) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {v : ℕ}
    (hv : v ∈ (reachStep G)^[t₁] init) : v ∈ (reachStep G)^[t₂] init := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hv
  | succ d ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    have hvG : v ∈ G.vertices := by
      cases h : t₁ + d with
      | zero => exact hinit v (by simpa [h] using ih)
      | succ m =>
        rw [h, Function.iterate_succ_apply', mem_reachStep] at ih
        exact ih.1
    exact mem_reachStep_mono G hvG ih

private theorem reachable_of_mem_reachStep_iter (G : Graph) (u : ℕ) (hu : u ∈ G.vertices)
    (t : ℕ) (v : ℕ)
    (hv : v ∈ (reachStep G)^[t] (G.distinctVertices.filter fun x => decide (x = u))) :
    ∃ hv' : v ∈ G.vertices, G.induced.Reachable ⟨u, hu⟩ ⟨v, hv'⟩ := by
  induction t generalizing v with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.mem_filter, Graph.mem_distinctVertices,
      decide_eq_true_eq] at hv
    rcases hv with ⟨hv', rfl⟩
    exact ⟨hv', SimpleGraph.Reachable.refl _⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at hv
    rw [mem_reachStep] at hv
    rcases hv with ⟨hv', hv_old | ⟨w, hw, hwv⟩⟩
    · exact ih v hv_old
    · obtain ⟨hw', hreach⟩ := ih w hw
      exact ⟨hv', hreach.trans (SimpleGraph.Adj.reachable hwv)⟩

private theorem mem_reachStep_iter_of_walk (G : Graph) (u : ℕ) (hu : u ∈ G.vertices)
    {v : ℕ} (hv : v ∈ G.vertices) (p : G.induced.Walk ⟨u, hu⟩ ⟨v, hv⟩) :
    v ∈ (reachStep G)^[p.length] (G.distinctVertices.filter fun x => decide (x = u)) := by
  suffices ∀ {a b : {x // x ∈ G.vertices}} (q : G.induced.Walk a b), b = ⟨u, hu⟩ →
      a.1 ∈ (reachStep G)^[q.length] (G.distinctVertices.filter fun x => decide (x = u)) by
    have h1 := this p.reverse rfl
    rwa [SimpleGraph.Walk.length_reverse] at h1
  intro a b q hb
  induction q with
  | nil =>
    subst hb
    simp [Graph.mem_distinctVertices, hu]
  | @cons x y z hxy q ih =>
    rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply', mem_reachStep]
    exact ⟨x.2, Or.inr ⟨y.1, ih hb, hxy.symm⟩⟩

/-- `v ∈ reachableList G u` iff `v ∈ G.vertices` and `u` reaches `v` in `G.induced`. -/
theorem mem_reachableList_iff (G : Graph) {u : ℕ} (hu : u ∈ G.vertices) (v : ℕ) :
    v ∈ reachableList G u ↔ ∃ hv : v ∈ G.vertices, G.induced.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · exact reachable_of_mem_reachStep_iter G u hu _ v
  · rintro ⟨hv, hreach⟩
    obtain ⟨p⟩ := hreach
    let q := p.toPath
    have hlen : q.1.length ≤ G.distinctVertices.length := by
      have hcard : Fintype.card {x // x ∈ G.vertices} = G.distinctVertices.length := by
        rw [Fintype.card_congr G.vertexEquiv.symm, Fintype.card_fin]
      have hnd := q.2.support_nodup
      have hsupp : q.1.support.length ≤ Fintype.card {x // x ∈ G.vertices} :=
        hnd.length_le_card
      rw [SimpleGraph.Walk.length_support, hcard] at hsupp
      omega
    have hmem := mem_reachStep_iter_of_walk G u hu hv q.1
    exact mem_reachStep_iter_mono G _ (fun x hx => by
      simp only [List.mem_filter, Graph.mem_distinctVertices] at hx; exact hx.1) hlen hmem

@[fun_prop]
theorem computableInPolyTime_reachStep :
    ComputableInPolyTime (fun p : Graph × List ℕ => reachStep p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold reachStep
  refine ComputableInPolyTime.filterWithInput
    (Graph.computableInPolyTime_distinctVertices.comp (fst _ _)) ?_
  have h1 : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.1.2.contains q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool := by polytime
  have h2 : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ => q.1.2.any fun w => q.1.1.adjBool w q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput ((snd _ _).comp (fst _ _)) ?_
    exact Graph.computableInPolyTime_adjBool_comp
      ((fst _ _).comp ((fst _ _).comp (fst _ _))) (snd _ _) ((snd _ _).comp (fst _ _))
  exact bool_or.comp (h1.prod h2)

@[fun_prop]
theorem computableInPolyTime_reachableList :
    ComputableInPolyTime (fun p : Graph × ℕ => reachableList p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  unfold reachableList
  have hpar : ComputableInPolyTime (fun p : Graph × ℕ => p.1) (encPair encGraph encNat) encGraph :=
    fst _ _
  have hcount : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encNat) encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp
      (Graph.computableInPolyTime_distinctVertices.comp hpar)
  have hinit : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.filter fun v => decide (v = p.2))
      (encPair encGraph encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp hpar) ?_
    polytime
  have hsize : PolyBounded (fun p : Graph × ℕ => (encPair encGraph encNat p).length)
      (fun p => (encList encNat p.1.distinctVertices).length) :=
    (Graph.computableInPolyTime_distinctVertices.comp hpar).polyBounded_length
  refine (ComputableInPolyTime.iterateWith_spec hpar hcount hinit computableInPolyTime_reachStep
    (fun p _ st => (encList encNat st).length ≤ (encList encNat p.1.distinctVertices).length)
    (fun p => length_encList_filter_le encNat _ _)
    (fun p _ _ _ _ => length_encList_filter_le encNat _ _)
    hsize (fun _ _ _ _ h => h)).1

/-! ### General Vertex-Kernel Certification Helper -/

/-- Turn any polynomial-time graph-parameter reduction `K : Graph × ℕ → Graph × ℕ` that preserves
membership in `A`, bounds the output parameter `k' ≤ k`, and bounds the output vertex count
`(K x).1.distinctVertices.length ≤ vbound x.2` into a full `Cslib.Complexity.IsKernelization`
by normalizing the output graph via `normalizeGraph`. -/
theorem isKernelization_of_vertex_kernel {A : Set (Graph × ℕ)}
    {K : Graph × ℕ → Graph × ℕ} {vbound : ℕ → ℕ}
    (hAiso : ∀ G₁ G₂ : Graph, ∀ k : ℕ, Nonempty (G₁.induced ≃g G₂.induced) →
      ((G₁, k) ∈ A ↔ (G₂, k) ∈ A))
    (hpoly : ComputableInPolyTime K encGraphParam encGraphParam)
    (hmem : ∀ x, K x ∈ A ↔ x ∈ A)
    (hparam : ∀ x, (K x).2 ≤ x.2)
    (hverts : ∀ x, (K x).1.distinctVertices.length ≤ vbound x.2) :
    IsKernelization encGraphParam Prod.snd A
      (fun x => (normalizeGraph (K x).1, (K x).2))
      (fun k => 32 * (vbound k + 1) ^ 3 + k + 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (computableInPolyTime_normalizeGraph.comp ((fst encGraph encNat).comp hpoly)).prod
      ((snd encGraph encNat).comp hpoly)
  · intro x
    have hiso : Nonempty ((normalizeGraph (K x).1).induced ≃g (K x).1.induced) :=
      ⟨normalizeGraphIso (K x).1⟩
    exact (hAiso _ _ _ hiso).trans (hmem x)
  · intro x
    change (encPair encGraph encNat (normalizeGraph (K x).1, (K x).2)).length ≤ _
    rw [length_encPair]
    dsimp only
    have hg := length_encGraph_normalizeGraph_le (K x).1
    have hv := hverts x
    have hk := (length_encNat_le_self (K x).2).trans (hparam x)
    have hpow : ((K x).1.distinctVertices.length + 1) ^ 3 ≤ (vbound x.2 + 1) ^ 3 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) 3
    omega
  · intro x
    have hk := hparam x
    have : 0 ≤ 32 * (vbound x.2 + 1) ^ 3 := Nat.zero_le _
    omega

/-! ### Public Definitional API Lemmas -/

theorem normalizeGraph_def (G : Graph) :
    normalizeGraph G =
      let vs := G.distinctVertices
      let n := vs.length
      let es := (List.range n).flatMap fun i =>
        ((List.range n).filter fun j =>
          decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)
      ⟨List.range n, es⟩ := rfl

theorem neighborsList_def (G : Graph) (u : ℕ) :
    neighborsList G u = G.distinctVertices.filter (fun v => G.adjBool u v) := rfl

theorem degreeNat_def (G : Graph) (u : ℕ) :
    degreeNat G u = (neighborsList G u).length := rfl

theorem graphK0_def : graphK0 = ⟨[], []⟩ := rfl

theorem inducedSubgraphList_def (G : Graph) (keep : List ℕ) :
    inducedSubgraphList G keep =
      ⟨keep, G.edges.filter fun e => keep.contains e.1 && keep.contains e.2⟩ := rfl

theorem reachableList_def (G : Graph) (u : ℕ) :
    reachableList G u =
      (reachStep G)^[G.distinctVertices.length]
        (G.distinctVertices.filter fun v => decide (v = u)) := rfl

end Papers.arxiv_2404_10023
