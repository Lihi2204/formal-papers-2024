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

public import Papers.arxiv_2404_10023.PolyTimeHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Shared Edge-Modification Preparation Step (`arXiv:2404.10023`, §4–§5)

Target-size solution predicates (`HasUCEDSolutionOfSize`, `HasUCEASolutionOfSize`,
`HasUCEESolutionOfSize`), isomorphism invariance, touched-vertex degree bounds, the majority-degree
forcing lemma, canonical graph invariants (`IsCanonicalGraph`), and the polynomial-time
`findMajorityVertex` finder shared by `UCED`, `UCEA`, and `UCEE`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Target-Size Solutions & Isomorphism Invariance -/

/-- Uniform Cluster Edge Deletion (`UCED`) with fixed target clique size `c`. -/
@[expose] def HasUCEDSolutionOfSize {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k c : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V),
    (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ F.card ≤ k ∧
    IsUniformClusterGraphOfSize (G.deleteEdges (F : Set (Sym2 V))) c

/-- Uniform Cluster Edge Addition (`UCEA`) with fixed target clique size `c`. -/
@[expose] def HasUCEASolutionOfSize {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k c : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V),
    (∀ e ∈ F, ¬ e.IsDiag) ∧ F.card ≤ k ∧
    IsUniformClusterGraphOfSize (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) c

/-- Uniform Cluster Edge Editing (`UCEE`) with fixed target clique size `c`. -/
@[expose] def HasUCEESolutionOfSize {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k c : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V),
    (∀ e ∈ F, ¬ e.IsDiag) ∧ F.card ≤ k ∧
    IsUniformClusterGraphOfSize
      (SimpleGraph.fromEdgeSet (symmDiff G.edgeSet (F : Set (Sym2 V)))) c

theorem hasUCEDSolution_iff_exists_size {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} :
    HasUCEDSolution G k ↔ ∃ c, HasUCEDSolutionOfSize G k c := by
  constructor
  · rintro ⟨F, hsub, hcard, c, hU⟩; exact ⟨c, F, hsub, hcard, hU⟩
  · rintro ⟨c, F, hsub, hcard, hU⟩; exact ⟨F, hsub, hcard, c, hU⟩

theorem hasUCEASolution_iff_exists_size {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} :
    HasUCEASolution G k ↔ ∃ c, HasUCEASolutionOfSize G k c := by
  constructor
  · rintro ⟨F, hnd, hcard, c, hU⟩; exact ⟨c, F, hnd, hcard, hU⟩
  · rintro ⟨c, F, hnd, hcard, hU⟩; exact ⟨F, hnd, hcard, c, hU⟩

theorem hasUCEESolution_iff_exists_size {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} :
    HasUCEESolution G k ↔ ∃ c, HasUCEESolutionOfSize G k c := by
  constructor
  · rintro ⟨F, hnd, hcard, c, hU⟩; exact ⟨c, F, hnd, hcard, hU⟩
  · rintro ⟨c, F, hnd, hcard, hU⟩; exact ⟨F, hnd, hcard, c, hU⟩

theorem hasUCEDSolution_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (h : HasUCEDSolution G k) : HasUCEDSolution H k := by
  classical
  obtain ⟨F, hsub, hcard, hU⟩ := h
  let F' : Finset (Sym2 W) := F.image (Sym2.map e.toEquiv)
  refine ⟨F', ?_, (Finset.card_image_le).trans hcard, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, F', Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    induction y using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := hsub hy
      exact (e.map_rel_iff).mpr huv
  · refine isUniformClusterGraph_of_iso
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, F', Finset.mem_image]
          constructor
          · rintro ⟨hab, hnot⟩
            refine ⟨(e.map_rel_iff).mp hab, ?_⟩
            intro hmem
            exact hnot ⟨s(a, b), hmem, rfl⟩
          · rintro ⟨hab, hnot⟩
            refine ⟨(e.map_rel_iff).mpr hab, ?_⟩
            rintro ⟨y, hy, hyEq⟩
            have hy' : y = s(a, b) := by
              have hinj : Function.Injective (Sym2.map e.toEquiv) :=
                Sym2.map.injective e.toEquiv.injective
              exact hinj hyEq
            subst hy'; exact hnot hy } hU

theorem hasUCEASolution_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (h : HasUCEASolution G k) : HasUCEASolution H k := by
  classical
  obtain ⟨F, hnd, hcard, hU⟩ := h
  let F' : Finset (Sym2 W) := F.image (Sym2.map e.toEquiv)
  refine ⟨F', ?_, (Finset.card_image_le).trans hcard, ?_⟩
  · intro x hx
    simp only [F', Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    induction y using Sym2.ind with
    | _ u v =>
      change ¬ s(e u, e v).IsDiag
      rw [Sym2.mk_isDiag_iff]
      intro heq
      exact hnd s(u, v) hy (by simp [e.toEquiv.injective heq])
  · refine isUniformClusterGraph_of_iso
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, F',
            Finset.mem_image, ne_eq]
          constructor
          · rintro (hab | ⟨⟨y, hy, hyEq⟩, hne⟩)
            · exact Or.inl ((e.map_rel_iff).mp hab)
            · have hy' : y = s(a, b) := Sym2.map.injective e.toEquiv.injective hyEq
              subst hy'
              exact Or.inr ⟨hy, fun h => hne (congrArg e h)⟩
          · rintro (hab | ⟨hmem, hne⟩)
            · exact Or.inl ((e.map_rel_iff).mpr hab)
            · exact Or.inr ⟨⟨s(a, b), hmem, rfl⟩, fun h => hne (e.toEquiv.injective h)⟩ } hU

theorem UCED_iso_invariant (G₁ G₂ : Graph) (k : ℕ)
    (h : Nonempty (G₁.induced ≃g G₂.induced)) :
    (G₁, k) ∈ UCED ↔ (G₂, k) ∈ UCED := by
  obtain ⟨e⟩ := h
  exact ⟨hasUCEDSolution_of_iso e, hasUCEDSolution_of_iso e.symm⟩

theorem UCEA_iso_invariant (G₁ G₂ : Graph) (k : ℕ)
    (h : Nonempty (G₁.induced ≃g G₂.induced)) :
    (G₁, k) ∈ UCEA ↔ (G₂, k) ∈ UCEA := by
  obtain ⟨e⟩ := h
  exact ⟨hasUCEASolution_of_iso e, hasUCEASolution_of_iso e.symm⟩

/-! ### Preparation Step: Touched Vertices and Majority Degree -/

/-- Set of vertices incident to at least one edge in `F : Finset (Sym2 V)`. -/
@[expose] def touchedVertices {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Sym2 V)) : Finset V :=
  F.biUnion fun e => Finset.univ.filter (fun v => v ∈ e)

theorem mem_touchedVertices {V : Type*} [Fintype V] [DecidableEq V] {F : Finset (Sym2 V)}
    {v : V} : v ∈ touchedVertices F ↔ ∃ e ∈ F, v ∈ e := by
  simp [touchedVertices]

theorem card_touchedVertices_le {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) :
    (touchedVertices F).card ≤ 2 * F.card := by
  have h1 : (touchedVertices F).card ≤ ∑ e ∈ F, (Finset.univ.filter fun v : V => v ∈ e).card :=
    Finset.card_biUnion_le
  have h2 : ∀ e ∈ F, (Finset.univ.filter fun v : V => v ∈ e).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : Finset.univ.filter (fun v : V => v ∈ s(a, b)) ⊆ {a, b} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
          Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        exact hv
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  calc
    (touchedVertices F).card ≤ ∑ e ∈ F, (Finset.univ.filter fun v : V => v ∈ e).card := h1
    _ ≤ ∑ _e ∈ F, 2 := Finset.sum_le_sum h2
    _ = 2 * F.card := by simp [Nat.mul_comm]

theorem degree_deleteEdges_eq_of_notMem_touched {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (F : Set (Sym2 V))).Adj] {v : V}
    (hv : v ∉ touchedVertices F) :
    (G.deleteEdges (F : Set (Sym2 V))).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Finset.mem_coe]
  constructor
  · exact And.left
  · intro huv
    refine ⟨huv, fun hmem => hv (mem_touchedVertices.mpr ⟨s(v, u), hmem, by simp⟩)⟩

theorem degree_sup_fromEdgeSet_eq_of_notMem_touched {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V))
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Adj] {v : V}
    (hv : v ∉ touchedVertices F) :
    (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Finset.mem_coe]
  constructor
  · rintro (huv | ⟨hmem, _⟩)
    · exact huv
    · exact absurd (mem_touchedVertices.mpr ⟨s(v, u), hmem, by simp⟩) hv
  · exact Or.inl

theorem degree_symmDiff_eq_of_notMem_touched {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V))
    [DecidableRel (SimpleGraph.fromEdgeSet (symmDiff G.edgeSet (F : Set (Sym2 V)))).Adj] {v : V}
    (hv : v ∉ touchedVertices F) :
    (SimpleGraph.fromEdgeSet (symmDiff G.edgeSet (F : Set (Sym2 V)))).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  have hnotF : s(v, u) ∉ F := fun hmem => hv (mem_touchedVertices.mpr ⟨s(v, u), hmem, by simp⟩)
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff,
    SimpleGraph.mem_edgeSet, Finset.mem_coe]
  constructor
  · rintro ⟨⟨huv, _⟩ | ⟨hmem, _⟩, _⟩
    · exact huv
    · exact absurd hmem hnotF
  · intro huv
    exact ⟨Or.inl ⟨huv, hnotF⟩, G.ne_of_adj huv⟩

/-- Degree bound for edge deletion: `G.degree v - F.card ≤ (G.deleteEdges F).degree v ≤ G.degree v`.
-/
theorem degree_deleteEdges_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (F : Set (Sym2 V))).Adj] (v : V) :
    (G.deleteEdges (F : Set (Sym2 V))).degree v ≤ G.degree v ∧
      G.degree v ≤ (G.deleteEdges (F : Set (Sym2 V))).degree v + F.card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  set N1 := (G.deleteEdges (F : Set (Sym2 V))).neighborFinset v
  set N0 := G.neighborFinset v
  have hsub : N1 ⊆ N0 := by
    intro u hu
    simp only [N1, N0, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hu ⊢
    exact hu.1
  refine ⟨Finset.card_le_card hsub, ?_⟩
  have hdiff : (N0 \ N1).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun u => s(v, u)) ?_ ?_
    · intro u hu
      simp only [Finset.mem_sdiff, N0, N1, SimpleGraph.mem_neighborFinset,
        SimpleGraph.deleteEdges_adj, Finset.mem_coe, not_and, not_not] at hu
      exact hu.2 hu.1
    · intro u₁ _ u₂ _ heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
  have hunion : N0.card = N1.card + (N0 \ N1).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  omega

/-- Degree bound for edge addition: `G.degree v ≤ (G ⊔ F).degree v ≤ G.degree v + F.card`. -/
theorem degree_sup_fromEdgeSet_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V))
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Adj] (v : V) :
    G.degree v ≤ (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree v ∧
      (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree v ≤ G.degree v + F.card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  set N1 := (G ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).neighborFinset v
  set N0 := G.neighborFinset v
  have hsub : N0 ⊆ N1 := by
    intro u hu
    simp only [N0, N1, SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj] at hu ⊢
    exact Or.inl hu
  refine ⟨Finset.card_le_card hsub, ?_⟩
  have hdiff : (N1 \ N0).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun u => s(v, u)) ?_ ?_
    · intro u hu
      simp only [Finset.mem_sdiff, N0, N1, SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj,
        SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at hu
      rcases hu.1 with h | ⟨hmem, _⟩
      · exact absurd h hu.2
      · exact hmem
    · intro u₁ _ u₂ _ heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
  have hunion : N1.card = N0.card + (N1 \ N0).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  omega

private lemma exists_untouched_of_deg_majority {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ} {F : Finset (Sym2 V)}
    (hmaj : 2 * k + 1 ≤ (Finset.univ.filter fun v : V => G.degree v = d).card)
    (hcard : F.card ≤ k) :
    ∃ v : V, G.degree v = d ∧ v ∉ touchedVertices F := by
  have hlt : (touchedVertices F).card < (Finset.univ.filter fun v : V => G.degree v = d).card := by
    have := card_touchedVertices_le F
    omega
  obtain ⟨v, hvD, hvT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvD
  exact ⟨v, hvD, hvT⟩

/-- If at least `2k + 1` vertices of `G` have degree `d`, then every `UCED` solution of size `≤ k`
must produce a uniform cluster graph of clique size `d + 1`. -/
theorem uced_size_forced {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
    (hmaj : 2 * k + 1 ≤ (Finset.univ.filter fun v : V => G.degree v = d).card)
    (hsol : HasUCEDSolution G k) :
    HasUCEDSolutionOfSize G k (d + 1) := by
  obtain ⟨F, hsub, hcard, c, hU⟩ := hsol
  classical
  obtain ⟨v, hvD, hvT⟩ := exists_untouched_of_deg_majority hmaj hcard
  have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
  rw [degree_deleteEdges_eq_of_notMem_touched G F hvT, hvD] at hdeg
  subst hdeg
  exact ⟨F, hsub, hcard, hU⟩

/-- If at least `2k + 1` vertices of `G` have degree `d`, then every `UCEA` solution of size `≤ k`
must produce a uniform cluster graph of clique size `d + 1`. -/
theorem ucea_size_forced {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
    (hmaj : 2 * k + 1 ≤ (Finset.univ.filter fun v : V => G.degree v = d).card)
    (hsol : HasUCEASolution G k) :
    HasUCEASolutionOfSize G k (d + 1) := by
  obtain ⟨F, hnd, hcard, c, hU⟩ := hsol
  classical
  obtain ⟨v, hvD, hvT⟩ := exists_untouched_of_deg_majority hmaj hcard
  have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
  rw [degree_sup_fromEdgeSet_eq_of_notMem_touched G F hvT, hvD] at hdeg
  subst hdeg
  exact ⟨F, hnd, hcard, hU⟩

/-- If at least `2k + 1` vertices of `G` have degree `d`, then every `UCEE` solution of size `≤ k`
must produce a uniform cluster graph of clique size `d + 1`. -/
theorem ucee_size_forced {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
    (hmaj : 2 * k + 1 ≤ (Finset.univ.filter fun v : V => G.degree v = d).card)
    (hsol : HasUCEESolution G k) :
    HasUCEESolutionOfSize G k (d + 1) := by
  obtain ⟨F, hnd, hcard, c, hU⟩ := hsol
  classical
  obtain ⟨v, hvD, hvT⟩ := exists_untouched_of_deg_majority hmaj hcard
  have hdeg := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
  rw [degree_symmDiff_eq_of_notMem_touched G F hvT, hvD] at hdeg
  subst hdeg
  exact ⟨F, hnd, hcard, hU⟩

/-! ### Executable Majority Degree Finder -/

/-- Count of distinct vertices of `G` whose degree differs from `d`. -/
@[expose] def nonDegCount (G : Graph) (d : ℕ) : ℕ :=
  (G.distinctVertices.filter fun u => decide (degreeNat G u ≠ d)).length

theorem nonDegCount_def (G : Graph) (d : ℕ) :
    nonDegCount G d =
      (G.distinctVertices.filter fun u => decide (degreeNat G u ≠ d)).length := rfl

/-- Find a vertex `v ∈ G.distinctVertices` whose degree `d` satisfies `nonDegCount G d ≤ 2 * k`. -/
@[expose] def findMajorityVertex (G : Graph) (k : ℕ) : Option ℕ :=
  G.distinctVertices.find? fun v => decide (nonDegCount G (degreeNat G v) ≤ 2 * k)

theorem nonDegCount_eq_card_filter (G : Graph) (d : ℕ) :
    nonDegCount G d =
      (Finset.univ.filter fun v : {x // x ∈ G.vertices} => G.induced.degree v ≠ d).card := by
  unfold nonDegCount
  have hnd : (G.distinctVertices.filter fun u => decide (degreeNat G u ≠ d)).Nodup :=
    G.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun x hx => ⟨x, (Graph.mem_distinctVertices).mp
      (List.mem_of_mem_filter (List.mem_toFinset.mp hx))⟩) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices, decide_eq_true_eq]
      at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← degreeNat_eq_degree G ⟨x, hx.1⟩]
    exact hx.2
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro ⟨y, hy⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    refine ⟨y, ?_, Subtype.ext rfl⟩
    simp only [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices, decide_eq_true_eq]
    exact ⟨hy, by rwa [degreeNat_eq_degree G ⟨y, hy⟩]⟩

@[fun_prop]
theorem computableInPolyTime_nonDegCount :
    ComputableInPolyTime (fun p : Graph × ℕ => nonDegCount p.1 p.2)
      (encPair encGraph encUnary) encUnary := by
  unfold nonDegCount
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.filter fun u => decide (degreeNat p.1 u ≠ p.2))
      (encPair encGraph encUnary) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encUnary)) ?_
    have hdu : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => degreeNat q.1.1 q.2)
        (encPair (encPair encGraph encUnary) encNat) encUnary :=
      computableInPolyTime_degreeNat.comp (((fst encGraph encUnary).comp (fst _ _)).prod (snd _ _))
    have hd : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph encUnary) encNat) encUnary :=
      (snd encGraph encUnary).comp (fst _ _)
    have hne : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => !(degreeNat q.1.1 q.2 == q.1.2))
        (encPair (encPair encGraph encUnary) encNat) encBool :=
      bool_not.comp (ComputableInPolyTime.unary_beq hdu hd)
    exact hne.of_enc_eq fun q => by
      by_cases h : degreeNat q.1.1 q.2 = q.1.2 <;> simp [h]
  exact (ComputableInPolyTime.length (enc := encNat)).comp hfilt

@[fun_prop]
theorem computableInPolyTime_findMajorityVertex :
    ComputableInPolyTime (fun p : Graph × ℕ => findMajorityVertex p.1 p.2)
      encGraphParam (encOption encNat) := by
  unfold findMajorityVertex
  refine ComputableInPolyTime.findWithInput
    (Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encNat)) ?_
  have hcnt : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => nonDegCount q.1.1 (degreeNat q.1.1 q.2))
      (encPair encGraphParam encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_nonDegCount.comp
        (((fst encGraph encNat).comp (fst _ _)).prod
          (computableInPolyTime_degreeNat.comp
            (((fst encGraph encNat).comp (fst _ _)).prod (snd _ _)))))
  have h2k : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => 2 * q.1.2)
      (encPair encGraphParam encNat) encNat := by
    polytime
  exact ComputableInPolyTime.binary_le' hcnt h2k

/-! ### Canonical Graph Representation -/

/-- Check if a graph `G` has canonical edge representation: vertices are `List.range n`, edges are
duplicate-free with `a < b < n`. -/
@[expose] def IsCanonicalGraph (G : Graph) : Prop :=
  G.vertices = List.range G.vertices.length ∧
    G.edges.Nodup ∧
    ∀ e ∈ G.edges, e.1 < e.2 ∧ e.2 < G.vertices.length

theorem isCanonicalGraph_normalizeGraph (G : Graph) :
    IsCanonicalGraph (normalizeGraph G) := by
  refine ⟨by simp [normalizeGraph_def], ?_, ?_⟩
  · simp only [normalizeGraph_def]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · exact ((List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2)
    · refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
      intro e he1 he2
      simp only [List.mem_map, List.mem_filter, List.mem_range] at he1 he2
      obtain ⟨_, _, rfl⟩ := he1
      obtain ⟨_, _, heq⟩ := he2
      exact hij (Prod.mk.inj heq).1.symm
  · intro e he
    simp only [normalizeGraph_def, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨i, _, j, ⟨hj, hij, _⟩, rfl⟩ := he
    simpa [normalizeGraph_def] using ⟨hij, hj⟩

theorem isCanonicalGraph_filter_edges {G : Graph} (hG : IsCanonicalGraph G)
    (p : ℕ × ℕ → Bool) :
    IsCanonicalGraph ⟨G.vertices, G.edges.filter p⟩ :=
  ⟨hG.1, hG.2.1.filter p, fun e he => hG.2.2 e (List.mem_of_mem_filter he)⟩

theorem isCanonicalGraph_distinctVertices {G : Graph} (hG : IsCanonicalGraph G) :
    G.distinctVertices = G.vertices := by
  have hnd : G.vertices.Nodup := by rw [hG.1]; exact List.nodup_range
  unfold Graph.distinctVertices selectDistinct
  have hfilt : (G.vertices.zipIdx.filter fun e =>
      (List.replicate G.vertices.length true).getD e.2 false &&
      decide (G.vertices.idxOf e.1 = e.2)) = G.vertices.zipIdx := by
    rw [List.filter_eq_self]
    rintro ⟨u, i⟩ hmem
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hsome := List.getElem?_eq_some_iff.mp (by simpa using hmem)
    obtain ⟨hi, hget⟩ := hsome
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hi]; rfl
    · rw [← hget]; exact hnd.idxOf_getElem i hi
  rw [hfilt]
  exact List.ext_getElem (by simp) (fun i hi _ => by simp)

theorem isCanonicalGraph_edgeFinset_card {G : Graph} (hG : IsCanonicalGraph G) :
    G.induced.edgeFinset.card = G.edges.length := by
  classical
  rw [← List.toFinset_card_of_nodup hG.2.1]
  symm
  refine Finset.card_bij
    (fun e he =>
      let h := hG.2.2 e (List.mem_toFinset.mp he)
      let h1 : e.1 ∈ G.vertices := by rw [hG.1, List.mem_range]; omega
      let h2 : e.2 ∈ G.vertices := by rw [hG.1, List.mem_range]; omega
      s(⟨e.1, h1⟩, ⟨e.2, h2⟩)) ?_ ?_ ?_
  · intro e he
    have he' := List.mem_toFinset.mp he
    have hlt := hG.2.2 e he'
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Graph.induced_adj,
      Graph.toSimpleGraph_adj]
    exact ⟨Nat.ne_of_lt hlt.1, Or.inl he'⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := hG.2.2 e₁ (List.mem_toFinset.mp he₁)
    have h2 := hG.2.2 e₂ (List.mem_toFinset.mp he₂)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
    · have ha' := congrArg Subtype.val ha
      have hb' := congrArg Subtype.val hb
      dsimp only at ha' hb'
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Graph.induced_adj,
        Graph.toSimpleGraph_adj] at he
      rcases he.2 with h1 | h2
      · refine ⟨(u.1, v.1), List.mem_toFinset.mpr h1, rfl⟩
      · refine ⟨(v.1, u.1), List.mem_toFinset.mpr h2, Sym2.eq_swap⟩

end Papers.arxiv_2404_10023
