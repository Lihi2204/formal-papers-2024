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
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Structural Theory and Kernelization Soundness for `UCEVS` and `UCIVS` (`arXiv:2404.10023`, §3)

This module proves the mathematical foundations of Section 3:
1. Isolated-vertex characterization for `UCIVS` and `UCEVS`.
2. Double-counting identities connecting `cliqueFamilyWeight` and `cliqueFamilyCost`.
3. **Lemma `\ref{merging}`**, **Lemma `\ref{splitting}`**, and **Lemma `\ref{equi sigma}`**:
   equivalence between `UCIVS` and Sigma uniform clique cover of weight `≤ |V| + k`.
4. **Lemma `\ref{esplitting}`** and **Lemma `\ref{equi ucevs and partition}`**:
   equivalence between `UCEVS` and weighted `K_d`-edge partition of cost `≤ k`.
5. **Claim (line 1389)** and **Lemmas `\ref{RR1 evs combined correct}` &
   `\ref{RR1 ivs combined correct}`**: soundness of the degree-`d` reduction rules.
6. Soundness of the exact `d ≥ k` solver (`P = 𝓒_L`) and the repaired Case 2 (`1 ≤ d < k`)
   reductions yielding a `≤ 3k ≤ 4k` linear kernel for `UCEVS` and a `≤ 2k^2 + k` quadratic
   kernel for `UCIVS`.
-/

public section

namespace Papers.arxiv_2404_10023

open Finset

/-! ### Section 1: Isolated-Vertex Characterization -/

/-- An isolated vertex stays isolated (or splits into two isolated vertices) under an inclusive
vertex split. -/
theorem IsInclusiveSplitAt.exists_isolated {V : Type*} {G : SimpleGraph V} {v : V}
    {G' : SimpleGraph (Option V)} (hsp : IsInclusiveSplitAt G v G')
    (hiso : ∃ u : V, ∀ w : V, ¬ G.Adj u w) :
    ∃ a : Option V, ∀ b : Option V, ¬ G'.Adj a b := by
  obtain ⟨u, hu⟩ := hiso
  refine ⟨some u, fun b hadj => ?_⟩
  exact hsp.noincident (show ¬ G.Adj (splitParent v (some u)) (splitParent v b) from hu _) hadj

private theorem edgeless_of_uniformCluster_isolated {V : Type} [Fintype V] {G : SimpleGraph V}
    (hiso : ∃ u : V, ∀ w : V, ¬ G.Adj u w) (hU : IsUniformClusterGraph G) :
    ∀ x y : V, ¬ G.Adj x y := by
  classical
  obtain ⟨u, hu⟩ := hiso
  obtain ⟨c, _, hcard⟩ := hU
  have hsupp : (G.connectedComponentMk u).supp = {u} := by
    ext w
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
    constructor
    · intro hr
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hr.symm
      cases p with
      | nil => rfl
      | @cons _ z _ hadj _ => exact absurd hadj (hu z)
    · rintro rfl; rfl
  have hc1 : c = 1 := by
    have hcu := hcard (G.connectedComponentMk u)
    rw [← @Nat.card_eq_fintype_card, hsupp] at hcu
    simpa using hcu.symm
  intro x y hxy
  have hcard_x : Fintype.card (G.connectedComponentMk x).supp = 1 := by
    have hx := hcard (G.connectedComponentMk x)
    rw [← @Nat.card_eq_fintype_card] at hx ⊢
    exact hc1 ▸ hx
  have hy_in : y ∈ (G.connectedComponentMk x).supp :=
    SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxy.symm)
  have heq : (⟨x, rfl⟩ : (G.connectedComponentMk x).supp) = ⟨y, hy_in⟩ :=
    Fintype.card_le_one_iff.mp (le_of_eq hcard_x) _ _
  exact hxy.ne (congrArg Subtype.val heq)

/-- If `G` has an isolated vertex, then `(G, k) ∈ UCIVS` iff `G` is edgeless. -/
theorem hasInclusiveSplitSeq_isolated_iff {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hiso : ∃ u : V, ∀ w : V, ¬ G.Adj u w) :
    HasInclusiveSplitSeqTo G k IsUniformClusterGraph ↔ ∀ x y : V, ¬ G.Adj x y := by
  constructor
  · intro h
    induction k generalizing V G with
    | zero => exact edgeless_of_uniformCluster_isolated hiso h
    | succ k ih =>
      rcases h with hU | ⟨v, G', hsp, hrest⟩
      · exact edgeless_of_uniformCluster_isolated hiso hU
      · have hno' := ih (hsp.exists_isolated hiso) hrest
        intro x y hxy
        obtain ⟨a, b, _, _, hab⟩ := hsp.incident hxy
        exact hno' a b hab
  · intro hno
    have hU : IsUniformClusterGraph G := by
      refine ⟨1, ?_, ?_⟩
      · rw [isClusterGraph_iff_adj_trans]
        intro u v w _ huv _; exact absurd huv (hno u v)
      · intro comp
        obtain ⟨u, rfl⟩ := comp.exists_rep
        have hsupp : (G.connectedComponentMk u).supp = {u} := by
          ext w
          simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
          constructor
          · intro hr
            obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hr.symm
            cases p with
            | nil => rfl
            | @cons _ z _ hadj _ => exact absurd hadj (hno u z)
          · rintro rfl; rfl
        rw [← @Nat.card_eq_fintype_card]
        change Nat.card (G.connectedComponentMk u).supp = 1
        rw [hsupp]; simp
    exact HasInclusiveSplitSeqTo.mono (Nat.zero_le k) hU

/-- If `G` has an isolated vertex, then `(G, k) ∈ UCEVS` iff `G` is edgeless. -/
theorem hasExclusiveSplitSeq_isolated_iff {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hiso : ∃ u : V, ∀ w : V, ¬ G.Adj u w) :
    HasExclusiveSplitSeqTo G k IsUniformClusterGraph ↔ ∀ x y : V, ¬ G.Adj x y := by
  constructor
  · intro h; exact (hasInclusiveSplitSeq_isolated_iff hiso).mp h.toInclusive
  · intro hno
    have hU : IsUniformClusterGraph G :=
      (hasInclusiveSplitSeq_isolated_iff (k := 0) hiso).mpr hno
    exact HasExclusiveSplitSeqTo.mono (Nat.zero_le k) hU

/-! ### Section 2: Double-Counting Identities for Clique Families -/

theorem cliqueFamilyWeight_eq_sum_card {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset (Finset V)) :
    cliqueFamilyWeight P = ∑ Q ∈ P, Q.card := by
  simp_rw [cliqueFamilyWeight_def, cliqueFreq_def]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem cliqueFamilyWeight_eq_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finset (Finset V)} {s : ℕ} (hs : ∀ Q ∈ P, Q.card = s) :
    cliqueFamilyWeight P = s * P.card := by
  rw [cliqueFamilyWeight_eq_sum_card, Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul,
    mul_comm]

theorem cliqueFamilyCost_add_card_eq_weight {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finset (Finset V)} (hpos : ∀ v : V, 1 ≤ cliqueFreq P v) :
    cliqueFamilyCost P + Fintype.card V = cliqueFamilyWeight P := by
  simp_rw [cliqueFamilyCost_def, cliqueFamilyWeight_def]
  have h1 : Fintype.card V = ∑ _v : V, (1 : ℕ) := by simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := hpos v
  omega

theorem cliqueFreq_pos_of_no_isolated {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : ℕ} {P : Finset (Finset V)} (hno : ∀ v : V, ∃ w : V, G.Adj v w)
    (hcov : IsSigmaUniformCliqueCover G s P) (v : V) :
    1 ≤ cliqueFreq P v := by
  obtain ⟨w, hvw⟩ := hno v
  obtain ⟨Q, hQP, hvQ, _⟩ := hcov.covers_edges v w hvw
  exact Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQP, hvQ⟩⟩

theorem cliqueSize_ge_two_of_no_isolated {V : Type*} [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {s : ℕ} {P : Finset (Finset V)}
    (hno : ∀ v : V, ∃ w : V, G.Adj v w) (hcov : IsSigmaUniformCliqueCover G s P) :
    2 ≤ s := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hvw⟩ := hno v
  obtain ⟨Q, hQP, hvQ, hwQ⟩ := hcov.covers_edges v w hvw
  have hcard : Q.card = s := (hcov.isNClique Q hQP).2
  have hsub : ({v, w} : Finset V) ⊆ Q := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hvQ
    · rw [Finset.mem_singleton.mp hx]; exact hwQ
  have h2 : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw.ne
  have := Finset.card_le_card hsub
  omega

/-! ### Section 3: Lemmas `\ref{merging}`, `\ref{splitting}`, `\ref{equi sigma}` (`UCIVS`) -/

/-- Collapse a clique `Q' ⊆ Option V` back to `V` via `splitParent v`. -/
@[expose] def mergeClique {V : Type*} [DecidableEq V] (v : V) (Q' : Finset (Option V)) : Finset V :=
  Q'.image (splitParent v)

private theorem mergeClique_card_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {G' : SimpleGraph (Option V)} (hsp : IsInclusiveSplitAt G v G') {s : ℕ}
    {Q' : Finset (Option V)} (hcl : G'.IsNClique s Q') :
    (mergeClique v Q').card = s := by
  unfold mergeClique
  rw [Finset.card_image_of_injOn]
  · exact hcl.2
  · intro a ha b hb heq
    by_contra hne
    have hadj : G'.Adj a b := hcl.1 ha hb hne
    rcases a with _ | x <;> rcases b with _ | y
    · exact hne rfl
    · simp only [splitParent_def] at heq
      subst heq
      exact hsp.not_adj_copies hadj.symm
    · simp only [splitParent_def] at heq
      subst heq
      exact hsp.not_adj_copies hadj
    · simp only [splitParent_def] at heq
      exact hne (congrArg some heq)

private theorem mergeClique_isNClique {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {G' : SimpleGraph (Option V)} (hsp : IsInclusiveSplitAt G v G') {s : ℕ}
    {Q' : Finset (Option V)} (hcl : G'.IsNClique s Q') :
    G.IsNClique s (mergeClique v Q') := by
  refine ⟨?_, mergeClique_card_eq hsp hcl⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hab : a ≠ b := fun h => hxy (congrArg (splitParent v) h)
  have hadj' : G'.Adj a b := hcl.1 ha hb hab
  by_contra hno
  exact hsp.noincident hno hadj'

/-- **Lemma `\ref{merging}`**: Pulling back a Sigma `s`-clique cover across an inclusive split
produces a Sigma `s`-clique cover of `G` with weight at most `cliqueFamilyWeight C'`. -/
theorem ucivs_merging {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V}
    {G' : SimpleGraph (Option V)} (hsp : IsInclusiveSplitAt G v G') {s : ℕ}
    {C' : Finset (Finset (Option V))} (hcov : IsSigmaUniformCliqueCover G' s C') :
    ∃ C : Finset (Finset V),
      IsSigmaUniformCliqueCover G s C ∧ cliqueFamilyWeight C ≤ cliqueFamilyWeight C' := by
  let C : Finset (Finset V) := C'.image (mergeClique v)
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    exact mergeClique_isNClique hsp (hcov.isNClique Q' hQ')
  · intro x y hxy
    obtain ⟨a, b, ha, hb, hab⟩ := hsp.incident hxy
    obtain ⟨Q', hQ', haQ', hbQ'⟩ := hcov.covers_edges a b hab
    exact ⟨mergeClique v Q', Finset.mem_image.mpr ⟨Q', hQ', rfl⟩,
      Finset.mem_image.mpr ⟨a, haQ', ha⟩, Finset.mem_image.mpr ⟨b, hbQ', hb⟩⟩
  · rw [cliqueFamilyWeight_eq_mul_card (s := s) (fun Q hQ => by
        obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
        exact mergeClique_card_eq hsp (hcov.isNClique Q' hQ')),
      cliqueFamilyWeight_eq_mul_card (s := s) (fun Q' hQ' => (hcov.isNClique Q' hQ').2)]
    exact Nat.mul_le_mul_left s Finset.card_image_le

/-- A uniform cluster graph `G` has a `K_s`-edge partition of weight `|V|` and cost `0`. -/
theorem isUniformClusterGraph_exists_partition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hU : IsUniformClusterGraph G) :
    ∃ s P, IsKdEdgePartition G s P ∧ cliqueFamilyWeight P = Fintype.card V ∧
      cliqueFamilyCost P = 0 := by
  classical
  obtain ⟨s, hcl, hcard⟩ := hU
  let compFin : G.ConnectedComponent → Finset V :=
    fun c => Finset.univ.filter fun v => G.connectedComponentMk v = c
  let P : Finset (Finset V) := Finset.univ.image compFin
  have hcomp_card : ∀ c : G.ConnectedComponent, (compFin c).card = s := by
    intro c
    rw [← hcard c, ← @Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Finset.card_bij
      (fun (v : V) (hv : v ∈ compFin c) => (⟨v, (Finset.mem_filter.mp hv).2⟩ : c.supp))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) ?_
    intro ⟨v, hv⟩ _
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hcomp_clique : ∀ c : G.ConnectedComponent, G.IsNClique s (compFin c) := by
    intro c
    refine ⟨?_, hcomp_card c⟩
    intro u hu v hv huv
    have hu' : G.connectedComponentMk u = c := (Finset.mem_filter.mp hu).2
    have hv' : G.connectedComponentMk v = c := (Finset.mem_filter.mp hv).2
    have hreach : G.Reachable u v := SimpleGraph.ConnectedComponent.exact (hu'.trans hv'.symm)
    have htrans := isClusterGraph_iff_adj_trans.mp hcl
    obtain ⟨p⟩ := hreach
    clear hu hv hu' hv'
    induction p with
    | nil => exact absurd rfl huv
    | @cons a b d hab p ih =>
      by_cases hbd : b = d
      · subst hbd; exact hab
      · exact htrans a b d huv hab (ih hbd)
  have hfreq1 : ∀ v : V, cliqueFreq P v = 1 := by
    intro v
    have hflt : P.filter (fun Q => v ∈ Q) = {compFin (G.connectedComponentMk v)} := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_singleton, P, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨c, rfl⟩, hvQ⟩
        have hc : G.connectedComponentMk v = c := (Finset.mem_filter.mp hvQ).2
        rw [hc]
      · rintro rfl
        exact ⟨⟨G.connectedComponentMk v, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [cliqueFreq_def, hflt, Finset.card_singleton]
  refine ⟨s, P, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hQ
    exact hcomp_clique c
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hQ₁
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hQ₂
    have hdisj : compFin c₁ ∩ compFin c₂ = ∅ := by
      ext v
      simp only [Finset.mem_inter, compFin, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      exact hne (congrArg compFin (h1.symm.trans h2))
    rw [hdisj, Finset.card_empty]
    exact Nat.zero_le 1
  · intro u v huv
    refine ⟨compFin (G.connectedComponentMk u),
      Finset.mem_image.mpr ⟨G.connectedComponentMk u, Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv.symm)⟩⟩
  · simp_rw [cliqueFamilyWeight_def]; simp [hfreq1]
  · simp_rw [cliqueFamilyCost_def]; simp [hfreq1]

/-- If a Sigma `s`-clique cover `C` of an isolated-vertex-free graph `G` has pairwise disjoint
members, then `G` is already a uniform cluster graph of clique size `s`. -/
theorem isUniformClusterGraph_of_disjoint_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ} {C : Finset (Finset V)}
    (hno : ∀ v : V, ∃ w : V, G.Adj v w) (hcov : IsSigmaUniformCliqueCover G s C)
    (hdisj : ∀ Q₁ ∈ C, ∀ Q₂ ∈ C, Q₁ ≠ Q₂ → Disjoint Q₁ Q₂) :
    IsUniformClusterGraph G := by
  have huniq : ∀ v : V, ∃! Q, Q ∈ C ∧ v ∈ Q := by
    intro v
    obtain ⟨w, hvw⟩ := hno v
    obtain ⟨Q, hQC, hvQ, _⟩ := hcov.covers_edges v w hvw
    refine ⟨Q, ⟨hQC, hvQ⟩, fun Q' ⟨hQ'C, hvQ'⟩ => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj Q' hQ'C Q hQC hne) hvQ' hvQ
  have hcl : IsClusterGraph G := by
    rw [isClusterGraph_iff_adj_trans]
    intro u v w huw huv hvw
    obtain ⟨Q₁, hQ₁C, huQ₁, hvQ₁⟩ := hcov.covers_edges u v huv
    obtain ⟨Q₂, hQ₂C, hvQ₂, hwQ₂⟩ := hcov.covers_edges v w hvw
    obtain ⟨Q, _, hQu⟩ := huniq v
    have h12 : Q₁ = Q₂ := (hQu Q₁ ⟨hQ₁C, hvQ₁⟩).trans (hQu Q₂ ⟨hQ₂C, hvQ₂⟩).symm
    subst h12
    exact (hcov.isNClique Q₁ hQ₁C).1 huQ₁ hwQ₂ huw
  refine ⟨s, hcl, fun comp => ?_⟩
  obtain ⟨u, rfl⟩ := comp.exists_rep
  obtain ⟨Q, ⟨hQC, huQ⟩, _⟩ := huniq u
  have hadj_mem : ∀ {x y : V}, G.Adj x y → x ∈ Q → y ∈ Q := fun {x y} hxy hxQ => by
    obtain ⟨Q', hQ'C, hxQ', hyQ'⟩ := hcov.covers_edges x y hxy
    obtain ⟨Q₀, _, hQ₀⟩ := huniq x
    have heq : Q' = Q := (hQ₀ Q' ⟨hQ'C, hxQ'⟩).trans (hQ₀ Q ⟨hQC, hxQ⟩).symm
    exact heq ▸ hyQ'
  have hwalk_mem : ∀ {x y : V}, G.Walk x y → x ∈ Q → y ∈ Q := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons a b d hab p ih => intro haQ; exact ih (hadj_mem hab haQ)
  have hsupp_eq : (G.connectedComponentMk u).supp = (Q : Set V) := by
    ext w
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Finset.mem_coe]
    constructor
    · intro hr
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hr.symm
      exact hwalk_mem p huQ
    · intro hwQ
      by_cases huw : u = w
      · subst huw; rfl
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable ((hcov.isNClique Q hQC).1 huQ hwQ huw).symm)
  rw [← @Nat.card_eq_fintype_card]
  change Nat.card (G.connectedComponentMk u).supp = s
  rw [hsupp_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact (hcov.isNClique Q hQC).2

/-- Helper constructing the inclusive split graph `G'` for Lemma `\ref{splitting}`. -/
private def splitGraphForCover {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C : Finset (Finset V)) (C₁ : Finset V) (u : V) : SimpleGraph (Option V) where
  Adj a b :=
    match a, b with
    | none, none => False
    | none, some y => G.Adj u y ∧ (y ∉ C₁ ∨ ∃ Q ∈ C, Q ≠ C₁ ∧ u ∈ Q ∧ y ∈ Q)
    | some x, none => G.Adj u x ∧ (x ∉ C₁ ∨ ∃ Q ∈ C, Q ≠ C₁ ∧ u ∈ Q ∧ x ∈ Q)
    | some x, some y =>
      if x = u then G.Adj u y ∧ y ∈ C₁
      else if y = u then G.Adj u x ∧ x ∈ C₁
      else G.Adj x y
  symm := ⟨by
    intro a b h
    · cases a with
      | none => cases b <;> exact h
      | some x =>
        cases b with
        | none => exact h
        | some y =>
          dsimp only at h ⊢
          by_cases h1 : x = u <;> by_cases h2 : y = u
          · subst h1; subst h2; simp only [↓reduceIte] at h
            exact False.elim (G.loopless.irrefl _ h.1)
          · simp only [h1, h2, ↓reduceIte] at h ⊢; exact h
          · simp only [h1, h2, ↓reduceIte] at h ⊢; exact h
          · simp only [h1, h2, ↓reduceIte] at h ⊢; exact h.symm⟩
  loopless := ⟨by
    intro a
    cases a with
    | none => simp
    | some x =>
      dsimp only
      split_ifs with hx
      · subst hx; intro h; exact G.loopless.irrefl _ h.1
      · exact G.loopless.irrefl x⟩

/-- Lift a clique `Q ∈ C` across the split of `u` separating `C₁` from `C \ {C₁}`. -/
private def liftClique {V : Type*} [DecidableEq V] (C₁ : Finset V) (u : V) (Q : Finset V) :
    Finset (Option V) :=
  if Q = C₁ then Q.image some
  else if u ∈ Q then (Q.erase u).image some ∪ {none}
  else Q.image some

/-- **Lemma `\ref{splitting}`**: Given a Sigma `s`-clique cover `C` of an isolated-vertex-free
graph `G` with `cliqueFamilyWeight C ≤ |V| + α`, either `G` is already a uniform cluster graph or
one inclusive split decreases `α` by `1` while preserving no isolated vertices. -/
theorem ucivs_splitting {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s α : ℕ}
    {C : Finset (Finset V)} (hno : ∀ v : V, ∃ w : V, G.Adj v w)
    (hcov : IsSigmaUniformCliqueCover G s C) (hw : cliqueFamilyWeight C ≤ Fintype.card V + α) :
    IsUniformClusterGraph G ∨
      (1 ≤ α ∧ ∃ (u : V) (G' : SimpleGraph (Option V)) (C' : Finset (Finset (Option V))),
        IsInclusiveSplitAt G u G' ∧ (∀ a : Option V, ∃ b : Option V, G'.Adj a b) ∧
        IsSigmaUniformCliqueCover G' s C' ∧
        cliqueFamilyWeight C' ≤ Fintype.card (Option V) + (α - 1)) := by
  by_cases hdisj : ∀ Q₁ ∈ C, ∀ Q₂ ∈ C, Q₁ ≠ Q₂ → Disjoint Q₁ Q₂
  · exact Or.inl (isUniformClusterGraph_of_disjoint_cover hno hcov hdisj)
  · right
    push Not at hdisj
    obtain ⟨C₁, hC₁, C₂, hC₂, hne12, hnotd⟩ := hdisj
    rw [Finset.not_disjoint_iff] at hnotd
    obtain ⟨u, hu₁, hu₂⟩ := hnotd
    have hα : 1 ≤ α := by
      have hfreq_pos := cliqueFreq_pos_of_no_isolated hno hcov
      have hcost_add := cliqueFamilyCost_add_card_eq_weight hfreq_pos
      have hfu : 2 ≤ cliqueFreq C u := by
        have hsub : ({C₁, C₂} : Finset (Finset V)) ⊆ C.filter (fun Q => u ∈ Q) := by
          intro Q hQ
          rcases Finset.mem_insert.mp hQ with rfl | hQ
          · exact Finset.mem_filter.mpr ⟨hC₁, hu₁⟩
          · rw [Finset.mem_singleton.mp hQ]; exact Finset.mem_filter.mpr ⟨hC₂, hu₂⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne12] at this
        exact this
      have hcost_pos : 1 ≤ cliqueFamilyCost C := by
        have hmem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
        have hle := Finset.single_le_sum (f := fun v => cliqueFreq C v - 1)
          (fun _ _ => Nat.zero_le _) hmem
        simp_rw [cliqueFamilyCost_def]
        omega
      omega
    let G' := splitGraphForCover G C C₁ u
    let C' := C.image (liftClique C₁ u)
    have hsp : IsInclusiveSplitAt G u G' := by
      refine ⟨by simp [G', splitGraphForCover], ?_, ?_⟩
      · intro x y hxu hyu
        simp [G', splitGraphForCover, hxu, hyu]
      · intro x
        simp only [G', splitGraphForCover, ↓reduceIte]
        constructor
        · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
        · intro hadj
          by_cases hx₁ : x ∈ C₁
          · exact Or.inl ⟨hadj, hx₁⟩
          · exact Or.inr ⟨hadj, Or.inl hx₁⟩
    have hs2 : 2 ≤ s :=
      @cliqueSize_ge_two_of_no_isolated V _ ⟨u⟩ G s C hno hcov
    have hno' : ∀ a : Option V, ∃ b : Option V, G'.Adj a b := by
      intro a
      cases a with
      | none =>
        have hcard2 : 2 ≤ C₂.card := by rw [(hcov.isNClique C₂ hC₂).2]; exact hs2
        have hne_er : (C₂.erase u).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hu₂]; omega)
        obtain ⟨y, hy⟩ := hne_er
        have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
        have hyC₂ : y ∈ C₂ := (Finset.mem_erase.mp hy).2
        refine ⟨some y, (hcov.isNClique C₂ hC₂).1 hu₂ hyC₂ hyu.symm,
          Or.inr ⟨C₂, hC₂, hne12.symm, hu₂, hyC₂⟩⟩
      | some x =>
        by_cases hxu : x = u
        · subst hxu
          have hcard1 : 2 ≤ C₁.card := by rw [(hcov.isNClique C₁ hC₁).2]; exact hs2
          have hne_er : (C₁.erase x).Nonempty := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hu₁]; omega)
          obtain ⟨y, hy⟩ := hne_er
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          have hyC₁ : y ∈ C₁ := (Finset.mem_erase.mp hy).2
          exact ⟨some y, by simp [G', splitGraphForCover,
            (hcov.isNClique C₁ hC₁).1 hu₁ hyC₁ hyx.symm,
            hyC₁]⟩
        · obtain ⟨y, hxy⟩ := hno x
          obtain ⟨a', b', ha', hb', hab'⟩ := hsp.incident hxy
          have ha_eq : a' = some x := by
            rcases a' with _ | z
            · exact absurd ha'.symm hxu
            · simp only [splitParent_def] at ha'; exact congrArg some ha'
          subst ha_eq
          exact ⟨b', hab'⟩
    have hcard_lift : ∀ Q ∈ C, (liftClique C₁ u Q).card = s := by
      intro Q hQ
      have hQs : Q.card = s := (hcov.isNClique Q hQ).2
      unfold liftClique
      split_ifs with h1 h2
      · rw [Finset.card_image_of_injective _ (Option.some_injective V), hQs]
      · have hnot : (none : Option V) ∉ (Q.erase u).image some := by simp
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot),
          Finset.card_image_of_injective _ (Option.some_injective V), Finset.card_singleton,
          Finset.card_erase_of_mem h2]
        omega
      · rw [Finset.card_image_of_injective _ (Option.some_injective V), hQs]
    have hcov' : IsSigmaUniformCliqueCover G' s C' := by
      refine ⟨?_, ?_⟩
      · intro Q' hQ'
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
        refine ⟨?_, hcard_lift Q hQ⟩
        intro a ha b hb hab
        unfold liftClique at ha hb
        split_ifs at ha hb with h1 h2
        · subst h1
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          have hxy : x ≠ y := fun h => hab (congrArg some h)
          have hadj := (hcov.isNClique Q hQ).1 hx hy hxy
          dsimp only [G', splitGraphForCover]
          split_ifs with hxu hyu
          · subst hxu; exact ⟨hadj, hy⟩
          · subst hyu; exact ⟨hadj.symm, hx⟩
          · exact hadj
        · rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
            rcases Finset.mem_union.mp hb with hb1 | hb2
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha1
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb1
            have hxu := (Finset.mem_erase.mp hx).1
            have hyu := (Finset.mem_erase.mp hy).1
            have hxy : x ≠ y := fun h => hab (congrArg some h)
            have hadj := (hcov.isNClique Q hQ).1 (Finset.mem_erase.mp hx).2
              (Finset.mem_erase.mp hy).2 hxy
            simp [G', splitGraphForCover, hxu, hyu, hadj]
          · rw [Finset.mem_singleton.mp hb2]
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha1
            have hxu := (Finset.mem_erase.mp hx).1
            have hxQ := (Finset.mem_erase.mp hx).2
            exact ⟨(hcov.isNClique Q hQ).1 h2 hxQ hxu.symm, Or.inr ⟨Q, hQ, h1, h2, hxQ⟩⟩
          · rw [Finset.mem_singleton.mp ha2]
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb1
            have hyu := (Finset.mem_erase.mp hy).1
            have hyQ := (Finset.mem_erase.mp hy).2
            exact ⟨(hcov.isNClique Q hQ).1 h2 hyQ hyu.symm, Or.inr ⟨Q, hQ, h1, h2, hyQ⟩⟩
          · rw [Finset.mem_singleton.mp ha2, Finset.mem_singleton.mp hb2] at hab
            exact absurd rfl hab
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          have hxu : x ≠ u := fun h => h2 (h ▸ hx)
          have hyu : y ≠ u := fun h => h2 (h ▸ hy)
          have hxy : x ≠ y := fun h => hab (congrArg some h)
          simp [G', splitGraphForCover, hxu, hyu, (hcov.isNClique Q hQ).1 hx hy hxy]
      · intro a b hab
        rcases a with _ | x <;> rcases b with _ | y
        · exact False.elim hab
        · rcases hab with ⟨huy, hy_not | ⟨Q, hQC, hQne, huQ, hyQ⟩⟩
          · obtain ⟨Q, hQC, huQ, hyQ⟩ := hcov.covers_edges u y huy
            have hQne : Q ≠ C₁ := fun h => hy_not (h ▸ hyQ)
            refine ⟨liftClique C₁ u Q, Finset.mem_image.mpr ⟨Q, hQC, rfl⟩, ?_, ?_⟩
            · simp [liftClique, hQne, huQ]
            · simp only [liftClique, hQne, ↓reduceIte, huQ, Finset.mem_union, Finset.mem_image,
                Finset.mem_erase]
              exact Or.inl ⟨y, ⟨huy.ne.symm, hyQ⟩, rfl⟩
          · refine ⟨liftClique C₁ u Q, Finset.mem_image.mpr ⟨Q, hQC, rfl⟩, ?_, ?_⟩
            · simp [liftClique, hQne, huQ]
            · simp only [liftClique, hQne, ↓reduceIte, huQ, Finset.mem_union, Finset.mem_image,
                Finset.mem_erase]
              exact Or.inl ⟨y, ⟨huy.ne.symm, hyQ⟩, rfl⟩
        · rcases hab with ⟨hux, hx_not | ⟨Q, hQC, hQne, huQ, hxQ⟩⟩
          · obtain ⟨Q, hQC, huQ, hxQ⟩ := hcov.covers_edges u x hux
            have hQne : Q ≠ C₁ := fun h => hx_not (h ▸ hxQ)
            refine ⟨liftClique C₁ u Q, Finset.mem_image.mpr ⟨Q, hQC, rfl⟩, ?_, ?_⟩
            · simp only [liftClique, hQne, ↓reduceIte, huQ, Finset.mem_union, Finset.mem_image,
                Finset.mem_erase]
              exact Or.inl ⟨x, ⟨hux.ne.symm, hxQ⟩, rfl⟩
            · simp [liftClique, hQne, huQ]
          · refine ⟨liftClique C₁ u Q, Finset.mem_image.mpr ⟨Q, hQC, rfl⟩, ?_, ?_⟩
            · simp only [liftClique, hQne, ↓reduceIte, huQ, Finset.mem_union, Finset.mem_image,
                Finset.mem_erase]
              exact Or.inl ⟨x, ⟨hux.ne.symm, hxQ⟩, rfl⟩
            · simp [liftClique, hQne, huQ]
        · dsimp only [G', splitGraphForCover] at hab
          split_ifs at hab with hxu hyu
          · subst hxu
            refine ⟨liftClique C₁ x C₁, Finset.mem_image.mpr ⟨C₁, hC₁, rfl⟩, ?_, ?_⟩
            · simp [liftClique, hu₁]
            · simp [liftClique, hab.2]
          · subst hyu
            refine ⟨liftClique C₁ y C₁, Finset.mem_image.mpr ⟨C₁, hC₁, rfl⟩, ?_, ?_⟩
            · simp [liftClique, hab.2]
            · simp [liftClique, hu₁]
          · obtain ⟨Q, hQC, hxQ, hyQ⟩ := hcov.covers_edges x y hab
            refine ⟨liftClique C₁ u Q, Finset.mem_image.mpr ⟨Q, hQC, rfl⟩, ?_, ?_⟩
            · unfold liftClique; split_ifs
              · exact Finset.mem_image.mpr ⟨x, hxQ, rfl⟩
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,
                  Finset.mem_erase.mpr ⟨hxu, hxQ⟩, rfl⟩)
              · exact Finset.mem_image.mpr ⟨x, hxQ, rfl⟩
            · unfold liftClique; split_ifs
              · exact Finset.mem_image.mpr ⟨y, hyQ, rfl⟩
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,
                  Finset.mem_erase.mpr ⟨hyu, hyQ⟩, rfl⟩)
              · exact Finset.mem_image.mpr ⟨y, hyQ, rfl⟩
    have hw' : cliqueFamilyWeight C' ≤ Fintype.card (Option V) + (α - 1) := by
      have h1 : cliqueFamilyWeight C' = s * C'.card :=
        cliqueFamilyWeight_eq_mul_card fun Q' hQ' => by
          obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
          exact hcard_lift Q hQ
      have h2 : cliqueFamilyWeight C = s * C.card :=
        cliqueFamilyWeight_eq_mul_card fun Q hQ => (hcov.isNClique Q hQ).2
      have hle : cliqueFamilyWeight C' ≤ cliqueFamilyWeight C := by
        rw [h1, h2]; exact Nat.mul_le_mul_left s Finset.card_image_le
      rw [Fintype.card_option]
      omega
    exact ⟨hα, u, G', C', hsp, hno', hcov', hw'⟩

/-- **Lemma `\ref{equi sigma}`**: On a graph `G` without isolated vertices, `(G, k)` is a
YES-instance of `UCIVS` iff `G` admits a Sigma `s`-clique cover of weight `≤ |V| + k` (equivalently
cost `≤ k`). -/
theorem ucivs_iff_sigmaUniformCliqueCover {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hno : ∀ v : V, ∃ w : V, G.Adj v w) :
    HasInclusiveSplitSeqTo G k IsUniformClusterGraph ↔
      ∃ s C, IsSigmaUniformCliqueCover G s C ∧ cliqueFamilyWeight C ≤ Fintype.card V + k := by
  constructor
  · intro h
    induction k generalizing V G with
    | zero =>
      obtain ⟨s, P, hP, hw, _⟩ := isUniformClusterGraph_exists_partition h
      exact ⟨s, P, hP.toSigmaUniformCliqueCover, by omega⟩
    | succ k ih =>
      rcases h with hU | ⟨v, G', hsp, hrest⟩
      · obtain ⟨s, P, hP, hw, _⟩ := isUniformClusterGraph_exists_partition hU
        exact ⟨s, P, hP.toSigmaUniformCliqueCover, by omega⟩
      · -- Note: `G'` might have an isolated vertex if all neighbors of `v` went to one copy;
        -- handle directly via `hasInclusiveSplitSeq_isolated_iff`!
        by_cases hno' : ∀ a : Option V, ∃ b : Option V, G'.Adj a b
        · obtain ⟨s, C', hcov', hw'⟩ := ih hno' hrest
          obtain ⟨C, hcov, hle⟩ := ucivs_merging hsp hcov'
          rw [Fintype.card_option] at hw'
          exact ⟨s, C, hcov, by omega⟩
        · push Not at hno'
          have hnoEdges' := (hasInclusiveSplitSeq_isolated_iff hno').mp hrest
          -- But `G` has no isolated vertices, so if `V` is empty then `G` is already uniform;
          -- if `V` is nonempty then `G` has an edge, lifting to an edge of `G'` (contradiction!)
          rcases isEmpty_or_nonempty V with hE | hNE
          · refine ⟨0, ∅, ⟨fun _ h => by simp at h, fun u => hE.elim u⟩, ?_⟩
            simp_rw [cliqueFamilyWeight_def]; simp
          · obtain ⟨v₀⟩ := hNE
            obtain ⟨w₀, hw₀⟩ := hno v₀
            obtain ⟨a, b, _, _, hab⟩ := hsp.incident hw₀
            exact absurd hab (hnoEdges' a b)
  · rintro ⟨s, C, hcov, hw⟩
    induction k generalizing V G C with
    | zero =>
      rcases ucivs_splitting hno hcov hw with hU | ⟨h0, _⟩
      · exact hU
      · omega
    | succ k ih =>
      rcases ucivs_splitting hno hcov hw with hU | ⟨_, u, G', C', hsp, hno', hcov', hw'⟩
      · exact Or.inl hU
      · exact Or.inr ⟨u, G', hsp, ih hno' C' hcov' (by simpa using hw')⟩

theorem ucivs_iff_sigmaUniformCliqueCover_cost {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hno : ∀ v : V, ∃ w : V, G.Adj v w) :
    HasInclusiveSplitSeqTo G k IsUniformClusterGraph ↔
      ∃ s C, IsSigmaUniformCliqueCover G s C ∧ cliqueFamilyCost C ≤ k := by
  rw [ucivs_iff_sigmaUniformCliqueCover hno]
  constructor <;> rintro ⟨s, C, hcov, h⟩ <;>
    have hadd := cliqueFamilyCost_add_card_eq_weight (cliqueFreq_pos_of_no_isolated hno hcov) <;>
    exact ⟨s, C, hcov, by omega⟩

/-! ### Section 4: Lemmas `\ref{esplitting}` & `\ref{equi ucevs and partition}` (`UCEVS`) -/

/-- Merging a `K_s`-edge partition across an **exclusive** vertex split preserves
edge-disjointness. -/
theorem ucevs_merging {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V}
    {G' : SimpleGraph (Option V)} (hsp : IsExclusiveSplitAt G v G') {s : ℕ}
    {P' : Finset (Finset (Option V))} (hpart : IsKdEdgePartition G' s P') :
    ∃ P : Finset (Finset V),
      IsKdEdgePartition G s P ∧ cliqueFamilyWeight P ≤ cliqueFamilyWeight P' := by
  let P : Finset (Finset V) := P'.image (mergeClique v)
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    exact mergeClique_isNClique hsp.toIsInclusiveSplitAt (hpart.isNClique Q' hQ')
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    obtain ⟨Q₁', hQ₁', rfl⟩ := Finset.mem_image.mp hQ₁
    obtain ⟨Q₂', hQ₂', rfl⟩ := Finset.mem_image.mp hQ₂
    have hne' : Q₁' ≠ Q₂' := fun h => hne (congrArg (mergeClique v) h)
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
    obtain ⟨a₁, ha₁, hxa₁⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, ha₂, hxa₂⟩ := Finset.mem_image.mp hx₂
    obtain ⟨b₁, hb₁, hyb₁⟩ := Finset.mem_image.mp hy₁
    obtain ⟨b₂, hb₂, hyb₂⟩ := Finset.mem_image.mp hy₂
    have h_a_eq : ∀ {z : V} {p₁ p₂ : Option V}, p₁ ∈ Q₁' → p₂ ∈ Q₂' →
        splitParent v p₁ = z → splitParent v p₂ = z → z ≠ v → p₁ = p₂ := by
      intro z p₁ p₂ _ _ hp₁ hp₂ hzv
      rcases p₁ with _ | w₁ <;> rcases p₂ with _ | w₂
      · exact absurd hp₁.symm hzv
      · exact absurd hp₁.symm hzv
      · exact absurd hp₂.symm hzv
      · simp only [splitParent_def] at hp₁ hp₂; rw [hp₁, hp₂]
    by_cases hxv : x = v
    · have hyv : y ≠ v := fun h => hxy (hxv.trans h.symm)
      have hb_eq : b₁ = b₂ := h_a_eq hb₁ hb₂ hyb₁ hyb₂ hyv
      have hb_some : b₁ = some y := by
        rcases b₁ with _ | w
        · exact absurd hyb₁.symm hyv
        · simp only [splitParent_def] at hyb₁; rw [hyb₁]
      by_cases ha_eq : a₁ = a₂
      · have hsub : ({a₁, b₁} : Finset (Option V)) ⊆ Q₁' ∩ Q₂' := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact Finset.mem_inter.mpr ⟨ha₁, ha_eq ▸ ha₂⟩
          · rw [Finset.mem_singleton.mp hp]; exact Finset.mem_inter.mpr ⟨hb₁, hb_eq ▸ hb₂⟩
        have hab_ne : a₁ ≠ b₁ := fun h => hxy (hxa₁.symm.trans (by rw [h, hyb₁]))
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hab_ne] at this
        have := hpart.edge_disjoint Q₁' hQ₁' Q₂' hQ₂' hne'
        omega
      · have ha1_adj : G'.Adj a₁ (some y) := by
          rw [← hb_some]
          exact (hpart.isNClique Q₁' hQ₁').1 ha₁ hb₁
            (fun h => hxy (hxa₁.symm.trans (by rw [h, hyb₁])))
        have ha2_adj : G'.Adj a₂ (some y) := by
          rw [← hb_some, hb_eq]
          exact (hpart.isNClique Q₂' hQ₂').1 ha₂ hb₂
            (fun h => hxy (hxa₂.symm.trans (by rw [h, hyb₂])))
        rcases a₁ with _ | w₁ <;> rcases a₂ with _ | w₂
        · exact ha_eq rfl
        · simp only [splitParent_def] at hxa₂; rw [hxv] at hxa₂; subst hxa₂
          exact hsp.disjoint_nbhd y ⟨ha2_adj, ha1_adj⟩
        · simp only [splitParent_def] at hxa₁; rw [hxv] at hxa₁; subst hxa₁
          exact hsp.disjoint_nbhd y ⟨ha1_adj, ha2_adj⟩
        · simp only [splitParent_def] at hxa₁ hxa₂
          exact ha_eq (congrArg some (hxa₁.trans hxa₂.symm))
    · by_cases hyv : y = v
      · have ha_eq : a₁ = a₂ := h_a_eq ha₁ ha₂ hxa₁ hxa₂ hxv
        have ha_some : a₁ = some x := by
          rcases a₁ with _ | w
          · exact absurd hxa₁.symm hxv
          · simp only [splitParent_def] at hxa₁; rw [hxa₁]
        by_cases hb_eq : b₁ = b₂
        · have hsub : ({a₁, b₁} : Finset (Option V)) ⊆ Q₁' ∩ Q₂' := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp
            · exact Finset.mem_inter.mpr ⟨ha₁, ha_eq ▸ ha₂⟩
            · rw [Finset.mem_singleton.mp hp]; exact Finset.mem_inter.mpr ⟨hb₁, hb_eq ▸ hb₂⟩
          have hab_ne : a₁ ≠ b₁ := fun h => hxy (hxa₁.symm.trans (by rw [h, hyb₁]))
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hab_ne] at this
          have := hpart.edge_disjoint Q₁' hQ₁' Q₂' hQ₂' hne'
          omega
        · have hb1_adj : G'.Adj b₁ (some x) := by
            rw [← ha_some]
            exact (hpart.isNClique Q₁' hQ₁').1 hb₁ ha₁
              (fun h => hxy (hxa₁.symm.trans (by rw [← h, hyb₁])))
          have hb2_adj : G'.Adj b₂ (some x) := by
            rw [← ha_some, ha_eq]
            exact (hpart.isNClique Q₂' hQ₂').1 hb₂ ha₂
              (fun h => hxy (hxa₂.symm.trans (by rw [← h, hyb₂])))
          rcases b₁ with _ | w₁ <;> rcases b₂ with _ | w₂
          · exact hb_eq rfl
          · simp only [splitParent_def] at hyb₂; rw [hyv] at hyb₂; subst hyb₂
            exact hsp.disjoint_nbhd x ⟨hb2_adj, hb1_adj⟩
          · simp only [splitParent_def] at hyb₁; rw [hyv] at hyb₁; subst hyb₁
            exact hsp.disjoint_nbhd x ⟨hb1_adj, hb2_adj⟩
          · simp only [splitParent_def] at hyb₁ hyb₂
            exact hb_eq (congrArg some (hyb₁.trans hyb₂.symm))
      · have ha_eq : a₁ = a₂ := h_a_eq ha₁ ha₂ hxa₁ hxa₂ hxv
        have hb_eq : b₁ = b₂ := h_a_eq hb₁ hb₂ hyb₁ hyb₂ hyv
        have hsub : ({a₁, b₁} : Finset (Option V)) ⊆ Q₁' ∩ Q₂' := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact Finset.mem_inter.mpr ⟨ha₁, ha_eq ▸ ha₂⟩
          · rw [Finset.mem_singleton.mp hp]; exact Finset.mem_inter.mpr ⟨hb₁, hb_eq ▸ hb₂⟩
        have hab_ne : a₁ ≠ b₁ := fun h => hxy (hxa₁.symm.trans (by rw [h, hyb₁]))
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hab_ne] at this
        have := hpart.edge_disjoint Q₁' hQ₁' Q₂' hQ₂' hne'
        omega
  · intro x y hxy
    obtain ⟨a, b, ha, hb, hab⟩ := hsp.toIsInclusiveSplitAt.incident hxy
    obtain ⟨Q', hQ', haQ', hbQ'⟩ := hpart.covers_edges a b hab
    exact ⟨mergeClique v Q', Finset.mem_image.mpr ⟨Q', hQ', rfl⟩,
      Finset.mem_image.mpr ⟨a, haQ', ha⟩, Finset.mem_image.mpr ⟨b, hbQ', hb⟩⟩
  · rw [cliqueFamilyWeight_eq_mul_card (s := s) (fun Q hQ => by
        obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
        exact mergeClique_card_eq hsp.toIsInclusiveSplitAt (hpart.isNClique Q' hQ')),
      cliqueFamilyWeight_eq_mul_card (s := s) (fun Q' hQ' => (hpart.isNClique Q' hQ').2)]
    exact Nat.mul_le_mul_left s Finset.card_image_le

/-- **Lemma `\ref{esplitting}`**: On an isolated-vertex-free graph `G` with a `K_s`-edge partition
`P` of cost `≤ α`, either `G` is already a uniform cluster graph or one **exclusive** split
decreases the cost by at least `1` while preserving no isolated vertices. -/
theorem ucevs_esplitting {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s α : ℕ}
    {P : Finset (Finset V)} (hno : ∀ v : V, ∃ w : V, G.Adj v w)
    (hpart : IsKdEdgePartition G s P) (hcost : cliqueFamilyCost P ≤ α) :
    IsUniformClusterGraph G ∨
      (1 ≤ α ∧ ∃ (u : V) (G' : SimpleGraph (Option V)) (P' : Finset (Finset (Option V))),
        IsExclusiveSplitAt G u G' ∧ (∀ a : Option V, ∃ b : Option V, G'.Adj a b) ∧
        IsKdEdgePartition G' s P' ∧ cliqueFamilyCost P' ≤ α - 1) := by
  by_cases hdisj : ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → Disjoint Q₁ Q₂
  · exact Or.inl (isUniformClusterGraph_of_disjoint_cover hno hpart.toSigmaUniformCliqueCover hdisj)
  · right
    push Not at hdisj
    obtain ⟨C₁, hC₁, C₂, hC₂, hne12, hnotd⟩ := hdisj
    rw [Finset.not_disjoint_iff] at hnotd
    obtain ⟨u, hu₁, hu₂⟩ := hnotd
    have hα : 1 ≤ α := by
      have hsub : ({C₁, C₂} : Finset (Finset V)) ⊆ P.filter (fun Q => u ∈ Q) := by
        intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact Finset.mem_filter.mpr ⟨hC₁, hu₁⟩
        · rw [Finset.mem_singleton.mp hQ]; exact Finset.mem_filter.mpr ⟨hC₂, hu₂⟩
      have hfu : 2 ≤ cliqueFreq P u := by
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne12] at this; exact this
      have hle := Finset.single_le_sum (f := fun v => cliqueFreq P v - 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      simp_rw [cliqueFamilyCost_def] at hcost
      omega
    -- Because `P` is edge-disjoint, for any `Q ∈ P \ {C₁}` with `u ∈ Q`, `Q ∩ C₁ = {u}`,
    -- so `splitGraphForCover G P C₁ u` is automatically an EXCLUSIVE split!
    let G' := splitGraphForCover G P C₁ u
    let P' := P.image (liftClique C₁ u)
    have hdisj_nbhd : ∀ x : V, ¬ (G'.Adj (some u) (some x) ∧ G'.Adj none (some x)) := by
      rintro x ⟨h1, h2⟩
      simp only [G', splitGraphForCover, ↓reduceIte] at h1 h2
      rcases h2.2 with hx_not | ⟨Q, hQP, hQne, huQ, hxQ⟩
      · exact hx_not h1.2
      · have hsub : ({u, x} : Finset V) ⊆ Q ∩ C₁ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_inter.mpr ⟨huQ, hu₁⟩
          · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hxQ, h1.2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair h1.1.ne] at this
        have := hpart.edge_disjoint Q hQP C₁ hC₁ hQne
        omega
    have hadd := cliqueFamilyCost_add_card_eq_weight
      (cliqueFreq_pos_of_no_isolated hno hpart.toSigmaUniformCliqueCover)
    have hw : cliqueFamilyWeight P ≤ Fintype.card V + α := by omega
    -- Reuse the exact same `G'` and `P'` construction properties from `ucivs_splitting`
    have hsp_inc : IsInclusiveSplitAt G u G' := by
      refine ⟨by simp [G', splitGraphForCover], ?_, ?_⟩
      · intro x y hxu hyu; simp [G', splitGraphForCover, hxu, hyu]
      · intro x
        simp only [G', splitGraphForCover, ↓reduceIte]
        constructor
        · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
        · intro hadj
          by_cases hx₁ : x ∈ C₁
          · exact Or.inl ⟨hadj, hx₁⟩
          · exact Or.inr ⟨hadj, Or.inl hx₁⟩
    have hsp : IsExclusiveSplitAt G u G' := ⟨hsp_inc, hdisj_nbhd⟩
    have hs2 : 2 ≤ s :=
      @cliqueSize_ge_two_of_no_isolated V _ ⟨u⟩ G s P hno hpart.toSigmaUniformCliqueCover
    have hno' : ∀ a : Option V, ∃ b : Option V, G'.Adj a b := by
      intro a
      cases a with
      | none =>
        have hcard2 : 2 ≤ C₂.card := by rw [(hpart.isNClique C₂ hC₂).2]; exact hs2
        have hne_er : (C₂.erase u).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hu₂]; omega)
        obtain ⟨y, hy⟩ := hne_er
        refine ⟨some y, (hpart.isNClique C₂ hC₂).1 hu₂ (Finset.mem_erase.mp hy).2
          (Finset.mem_erase.mp hy).1.symm, Or.inr ⟨C₂, hC₂, hne12.symm, hu₂,
          (Finset.mem_erase.mp hy).2⟩⟩
      | some x =>
        by_cases hxu : x = u
        · subst hxu
          have hcard1 : 2 ≤ C₁.card := by rw [(hpart.isNClique C₁ hC₁).2]; exact hs2
          have hne_er : (C₁.erase x).Nonempty := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hu₁]; omega)
          obtain ⟨y, hy⟩ := hne_er
          exact ⟨some y, by simp [G', splitGraphForCover,
            (hpart.isNClique C₁ hC₁).1 hu₁ (Finset.mem_erase.mp hy).2
              (Finset.mem_erase.mp hy).1.symm, (Finset.mem_erase.mp hy).2]⟩
        · obtain ⟨y, hxy⟩ := hno x
          obtain ⟨a', b', ha', _, hab'⟩ := hsp_inc.incident hxy
          have ha_eq : a' = some x := by
            rcases a' with _ | z
            · exact absurd ha'.symm hxu
            · simp only [splitParent_def] at ha'; exact congrArg some ha'
          subst ha_eq
          exact ⟨b', hab'⟩
    have hcard_lift : ∀ Q ∈ P, (liftClique C₁ u Q).card = s := by
      intro Q hQ
      have hQs : Q.card = s := (hpart.isNClique Q hQ).2
      unfold liftClique
      split_ifs with h1 h2
      · rw [Finset.card_image_of_injective _ (Option.some_injective V), hQs]
      · have hnot : (none : Option V) ∉ (Q.erase u).image some := by simp
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot),
          Finset.card_image_of_injective _ (Option.some_injective V), Finset.card_singleton,
          Finset.card_erase_of_mem h2]
        omega
      · rw [Finset.card_image_of_injective _ (Option.some_injective V), hQs]
    have hpart' : IsKdEdgePartition G' s P' := by
      refine ⟨?_, ?_, ?_⟩
      · intro Q' hQ'
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
        refine ⟨?_, hcard_lift Q hQ⟩
        intro a ha b hb hab
        unfold liftClique at ha hb
        split_ifs at ha hb with h1 h2
        · subst h1
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          have hadj := (hpart.isNClique Q hQ).1 hx hy (fun h => hab (congrArg some h))
          dsimp only [G', splitGraphForCover]
          split_ifs with hxu hyu
          · subst hxu; exact ⟨hadj, hy⟩
          · subst hyu; exact ⟨hadj.symm, hx⟩
          · exact hadj
        · rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
            rcases Finset.mem_union.mp hb with hb1 | hb2
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha1
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb1
            have hadj := (hpart.isNClique Q hQ).1 (Finset.mem_erase.mp hx).2
              (Finset.mem_erase.mp hy).2 (fun h => hab (congrArg some h))
            simp [G', splitGraphForCover, (Finset.mem_erase.mp hx).1,
              (Finset.mem_erase.mp hy).1, hadj]
          · rw [Finset.mem_singleton.mp hb2]
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha1
            exact ⟨(hpart.isNClique Q hQ).1 h2 (Finset.mem_erase.mp hx).2
              (Finset.mem_erase.mp hx).1.symm, Or.inr ⟨Q, hQ, h1, h2, (Finset.mem_erase.mp hx).2⟩⟩
          · rw [Finset.mem_singleton.mp ha2]
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb1
            exact ⟨(hpart.isNClique Q hQ).1 h2 (Finset.mem_erase.mp hy).2
              (Finset.mem_erase.mp hy).1.symm, Or.inr ⟨Q, hQ, h1, h2, (Finset.mem_erase.mp hy).2⟩⟩
          · rw [Finset.mem_singleton.mp ha2, Finset.mem_singleton.mp hb2] at hab
            exact absurd rfl hab
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          have hxu : x ≠ u := fun h => h2 (h ▸ hx)
          have hyu : y ≠ u := fun h => h2 (h ▸ hy)
          simp [G', splitGraphForCover, hxu, hyu,
            (hpart.isNClique Q hQ).1 hx hy (fun h => hab (congrArg some h))]
      · intro Q₁' hQ₁' Q₂' hQ₂' hne'
        obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hQ₁'
        obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp hQ₂'
        have hne : Q₁ ≠ Q₂ := fun h => hne' (congrArg (liftClique C₁ u) h)
        have hmap_sub : (liftClique C₁ u Q₁ ∩ liftClique C₁ u Q₂).image (splitParent u) ⊆
            Q₁ ∩ Q₂ := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          have hmem : ∀ Q, a ∈ liftClique C₁ u Q → splitParent u a ∈ Q := by
            intro Q haQ
            unfold liftClique at haQ
            split_ifs at haQ with h1 h2
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp haQ; exact hy
            · rcases Finset.mem_union.mp haQ with ha1 | ha2
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha1; exact (Finset.mem_erase.mp hy).2
              · rw [Finset.mem_singleton.mp ha2]; exact h2
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp haQ; exact hy
          exact Finset.mem_inter.mpr ⟨hmem Q₁ (Finset.mem_inter.mp ha).1,
            hmem Q₂ (Finset.mem_inter.mp ha).2⟩
        have hinj :
            Set.InjOn (splitParent u)
              ((liftClique C₁ u Q₁ ∩ liftClique C₁ u Q₂ : Finset _) : Set _) := by
          intro a ha b hb heq
          by_contra hnab
          have ha1 := (Finset.mem_inter.mp ha).1
          have hb1 := (Finset.mem_inter.mp hb).1
          -- `liftClique C₁ u Q₁` cannot contain both `some u` and `none`
          have hnotboth : ¬ (some u ∈ liftClique C₁ u Q₁ ∧ none ∈ liftClique C₁ u Q₁) := by
            unfold liftClique; split_ifs <;> simp
          rcases a with _ | x <;> rcases b with _ | y
          · exact hnab rfl
          · simp only [splitParent_def] at heq; subst heq; exact hnotboth ⟨hb1, ha1⟩
          · simp only [splitParent_def] at heq; subst heq; exact hnotboth ⟨ha1, hb1⟩
          · simp only [splitParent_def] at heq; exact hnab (congrArg some heq)
        have hcard_eq := Finset.card_image_of_injOn hinj
        rw [← hcard_eq]
        exact (Finset.card_le_card hmap_sub).trans (hpart.edge_disjoint Q₁ hQ₁ Q₂ hQ₂ hne)
      · intro a b hab
        rcases a with _ | x <;> rcases b with _ | y
        · exact False.elim hab
        · rcases hab with ⟨huy, hy_not | ⟨Q, hQP, hQne, huQ, hyQ⟩⟩
          · obtain ⟨Q, hQP, huQ, hyQ⟩ := hpart.covers_edges u y huy
            have hQne : Q ≠ C₁ := fun h => hy_not (h ▸ hyQ)
            refine ⟨liftClique C₁ u Q, Finset.mem_image.mpr ⟨Q, hQP, rfl⟩,
              by simp [liftClique, hQne, huQ], ?_⟩
            simp only [liftClique, hQne, ↓reduceIte, huQ, Finset.mem_union, Finset.mem_image,
              Finset.mem_erase]
            exact Or.inl ⟨y, ⟨huy.ne.symm, hyQ⟩, rfl⟩
          · refine ⟨liftClique C₁ u Q, Finset.mem_image.mpr ⟨Q, hQP, rfl⟩,
              by simp [liftClique, hQne, huQ], ?_⟩
            simp only [liftClique, hQne, ↓reduceIte, huQ, Finset.mem_union, Finset.mem_image,
              Finset.mem_erase]
            exact Or.inl ⟨y, ⟨huy.ne.symm, hyQ⟩, rfl⟩
        · rcases hab with ⟨hux, hx_not | ⟨Q, hQP, hQne, huQ, hxQ⟩⟩
          · obtain ⟨Q, hQP, huQ, hxQ⟩ := hpart.covers_edges u x hux
            have hQne : Q ≠ C₁ := fun h => hx_not (h ▸ hxQ)
            refine ⟨liftClique C₁ u Q, Finset.mem_image.mpr ⟨Q, hQP, rfl⟩, ?_,
              by simp [liftClique, hQne, huQ]⟩
            simp only [liftClique, hQne, ↓reduceIte, huQ, Finset.mem_union, Finset.mem_image,
              Finset.mem_erase]
            exact Or.inl ⟨x, ⟨hux.ne.symm, hxQ⟩, rfl⟩
          · refine ⟨liftClique C₁ u Q, Finset.mem_image.mpr ⟨Q, hQP, rfl⟩, ?_,
              by simp [liftClique, hQne, huQ]⟩
            simp only [liftClique, hQne, ↓reduceIte, huQ, Finset.mem_union, Finset.mem_image,
              Finset.mem_erase]
            exact Or.inl ⟨x, ⟨hux.ne.symm, hxQ⟩, rfl⟩
        · dsimp only [G', splitGraphForCover] at hab
          split_ifs at hab with hxu hyu
          · subst hxu
            exact ⟨liftClique C₁ x C₁, Finset.mem_image.mpr ⟨C₁, hC₁, rfl⟩,
              by simp [liftClique, hu₁], by simp [liftClique, hab.2]⟩
          · subst hyu
            exact ⟨liftClique C₁ y C₁, Finset.mem_image.mpr ⟨C₁, hC₁, rfl⟩,
              by simp [liftClique, hab.2], by simp [liftClique, hu₁]⟩
          · obtain ⟨Q, hQP, hxQ, hyQ⟩ := hpart.covers_edges x y hab
            refine ⟨liftClique C₁ u Q, Finset.mem_image.mpr ⟨Q, hQP, rfl⟩, ?_, ?_⟩
            · unfold liftClique; split_ifs
              · exact Finset.mem_image.mpr ⟨x, hxQ, rfl⟩
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,
                  Finset.mem_erase.mpr ⟨hxu, hxQ⟩, rfl⟩)
              · exact Finset.mem_image.mpr ⟨x, hxQ, rfl⟩
            · unfold liftClique; split_ifs
              · exact Finset.mem_image.mpr ⟨y, hyQ, rfl⟩
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,
                  Finset.mem_erase.mpr ⟨hyu, hyQ⟩, rfl⟩)
              · exact Finset.mem_image.mpr ⟨y, hyQ, rfl⟩
    have hcost' : cliqueFamilyCost P' ≤ α - 1 := by
      have h1 : cliqueFamilyWeight P' = s * P'.card :=
        cliqueFamilyWeight_eq_mul_card fun Q' hQ' => by
          obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
          exact hcard_lift Q hQ
      have h2 : cliqueFamilyWeight P = s * P.card :=
        cliqueFamilyWeight_eq_mul_card fun Q hQ => (hpart.isNClique Q hQ).2
      have hle : cliqueFamilyWeight P' ≤ cliqueFamilyWeight P := by
        rw [h1, h2]; exact Nat.mul_le_mul_left s Finset.card_image_le
      have hadd' := cliqueFamilyCost_add_card_eq_weight
        (cliqueFreq_pos_of_no_isolated hno' hpart'.toSigmaUniformCliqueCover)
      rw [Fintype.card_option] at hadd'
      omega
    exact ⟨hα, u, G', P', hsp, hno', hpart', hcost'⟩

/-- **Lemma `\ref{equi ucevs and partition}`**: On a graph `G` without isolated vertices, `(G, k)`
is a YES-instance of `UCEVS` iff `G` admits a `K_s`-edge partition of cost `≤ k`. -/
theorem ucevs_iff_weightedKdEdgePartition {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hno : ∀ v : V, ∃ w : V, G.Adj v w) :
    HasExclusiveSplitSeqTo G k IsUniformClusterGraph ↔
      ∃ s P, IsKdEdgePartition G s P ∧ cliqueFamilyCost P ≤ k := by
  constructor
  · intro h
    induction k generalizing V G with
    | zero =>
      obtain ⟨s, P, hP, _, hcost⟩ := isUniformClusterGraph_exists_partition h
      exact ⟨s, P, hP, by omega⟩
    | succ k ih =>
      rcases h with hU | ⟨v, G', hsp, hrest⟩
      · obtain ⟨s, P, hP, _, hcost⟩ := isUniformClusterGraph_exists_partition hU
        exact ⟨s, P, hP, by omega⟩
      · by_cases hno' : ∀ a : Option V, ∃ b : Option V, G'.Adj a b
        · obtain ⟨s, P', hpart', hcost'⟩ := ih hno' hrest
          obtain ⟨P, hpart, hle⟩ := ucevs_merging hsp hpart'
          have hadd := cliqueFamilyCost_add_card_eq_weight
            (cliqueFreq_pos_of_no_isolated hno hpart.toSigmaUniformCliqueCover)
          have hadd' := cliqueFamilyCost_add_card_eq_weight
            (cliqueFreq_pos_of_no_isolated hno' hpart'.toSigmaUniformCliqueCover)
          rw [Fintype.card_option] at hadd'
          exact ⟨s, P, hpart, by omega⟩
        · push Not at hno'
          have hnoEdges' := (hasExclusiveSplitSeq_isolated_iff hno').mp hrest
          rcases isEmpty_or_nonempty V with hE | hNE
          · refine ⟨0, ∅, ⟨fun _ h => by simp at h, fun _ h => by simp at h,
              fun u => hE.elim u⟩, ?_⟩
            simp_rw [cliqueFamilyCost_def]; simp
          · obtain ⟨v₀⟩ := hNE
            obtain ⟨w₀, hw₀⟩ := hno v₀
            obtain ⟨a, b, _, _, hab⟩ := hsp.toIsInclusiveSplitAt.incident hw₀
            exact absurd hab (hnoEdges' a b)
  · rintro ⟨s, P, hpart, hcost⟩
    induction k generalizing V G P with
    | zero =>
      rcases ucevs_esplitting hno hpart hcost with hU | ⟨h0, _⟩
      · exact hU
      · omega
    | succ k ih =>
      rcases ucevs_esplitting hno hpart hcost with hU | ⟨_, u, G', P', hsp, hno', hpart', hcost'⟩
      · exact Or.inl hU
      · exact Or.inr ⟨u, G', hsp, ih hno' P' hpart' (by simpa using hcost')⟩


end Papers.arxiv_2404_10023
