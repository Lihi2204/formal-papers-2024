module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarula Chang, Jianxi Li, Yirong Zheng, "A
   characterization on trees $T$ with $m(T, \lambda)=p(T)-2$", arXiv:2403.17715,
   https://arxiv.org/abs/2403.17715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17715.Defs
public import Papers.arxiv_2403_17715.IntroBounds
public import Papers.arxiv_2403_17715.Preliminaries
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Wang et al. (2020) Spectral Multiplicity Bound for General Connected Graphs

This module formalizes the full general-graph statement of **Theorem 1.1** (`\label{1.1}`,
`p-2-0325.tex:112-115`, citing Wang et al. 2020) from Sarula Chang, Jianxi Li, and Yirong Zheng,
*"A characterization on trees $T$ with $m(T, \lambda)=p(T)-2$"* (`arXiv:2403.17715v1`), together
with the cycle-graph multiplicity bound (`≤ 2`) and recovery of the tree specialization
`theorem1_1_tree_eigenvalueMultiplicity_le` from `IntroBounds`:

- **Cycle graphs**: `eigenvalueMultiplicity_cycleGraph_le_two`,
  `IsCycleGraph.eigenvalueMultiplicity_le_two`, `IsCycleGraph.cyclomaticNumber_eq_one`, and
  `IsCycleGraph.not_isTree`.
- **Theorem 1.1 (`\label{1.1}`, `p-2-0325.tex:112-115`)**: `theorem1_1` for any connected finite
  simple graph `G` with at least two vertices that is not a cycle graph, and
  `theorem1_1_recovers_tree` recovering `theorem1_1_tree_eigenvalueMultiplicity_le`.
-/

public section

namespace Papers.arxiv_2403_17715

open SimpleGraph
open scoped Matrix Papers.arxiv_2403_17715

universe u

/-! ### 1. Cycle Graph Multiplicity Bound and Structural Invariants -/

section CycleGraphs

variable {V : Type u}

/-- Every eigenvalue of `cycleGraph n` (`n ≥ 3`) has multiplicity at most `2`. -/
theorem eigenvalueMultiplicity_cycleGraph_le_two (n : ℕ) (hn : 3 ≤ n) (lam : ℝ) :
    (cycleGraph n).eigenvalueMultiplicity lam ≤ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 3 := ⟨n - 3, by omega⟩
  let res : (cycleGraph (r + 3)).eigenspace lam →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i ↦ x.1 ⟨i.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx0 : x.1 ⟨0, by omega⟩ = 0 := congrFun hx ⟨0, by omega⟩
    have hx1 : x.1 ⟨1, by omega⟩ = 0 := congrFun hx ⟨1, by omega⟩
    have heq := ((cycleGraph (r + 3)).mem_eigenspace_iff_sum_neighborFinset lam x.1).mp x.2
    have hzero : ∀ k : ℕ, (hk : k < r + 3) → x.1 ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        match k with
        | 0 => exact hx0
        | 1 => exact hx1
        | m + 2 =>
          have hm0 : x.1 ⟨m, by omega⟩ = 0 := ih m (by omega) (by omega)
          have hm1 : x.1 ⟨m + 1, by omega⟩ = 0 := ih (m + 1) (by omega) (by omega)
          let v : Fin (r + 3) := ⟨m + 1, by omega⟩
          have hv_sum := heq v
          rw [cycleGraph_neighborFinset] at hv_sum
          have hv_sub : v - 1 = ⟨m, by omega⟩ := by
            rw [sub_eq_iff_eq_add]
            ext; dsimp [v]
            rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r + 3),
              Nat.mod_eq_of_lt (by omega : m + 1 < r + 3)]
          have hv_add : v + 1 = ⟨m + 2, hk⟩ := by
            ext; dsimp [v]
            rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r + 3),
              Nat.mod_eq_of_lt hk]
          have hne : v - 1 ≠ v + 1 := by
            rw [hv_sub, hv_add]
            simp only [ne_eq, Fin.ext_iff]
            omega
          rw [Finset.sum_pair hne, hv_sub, hv_add, hm0, hm1, zero_add, mul_zero] at hv_sum
          exact hv_sum
    ext v
    exact hzero v.val v.isLt
  rw [← (cycleGraph (r + 3)).finrank_eigenspace_eq_eigenvalueMultiplicity lam]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle

/-- Every eigenvalue of a cycle graph `G` (`IsCycleGraph G`) has multiplicity at most `2`. -/
theorem IsCycleGraph.eigenvalueMultiplicity_le_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsCycleGraph G) (lam : ℝ) :
    G.eigenvalueMultiplicity lam ≤ 2 := by
  rw [isCycleGraph_def] at hG
  rcases hG with ⟨n, hn, ⟨e⟩⟩
  rw [e.eigenvalueMultiplicity_eq]
  exact eigenvalueMultiplicity_cycleGraph_le_two n hn lam

/-- Every cycle graph has cyclomatic number `1`. -/
theorem IsCycleGraph.cyclomaticNumber_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsCycleGraph G) :
    G.cyclomaticNumber = 1 := by
  rw [isCycleGraph_def] at hG
  rcases hG with ⟨n, hn, ⟨e⟩⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 3 := ⟨n - 3, by omega⟩
  rw [e.cyclomaticNumber_eq]
  have hconn : (cycleGraph (r + 3)).Connected := connected_cycleGraph_add_one
  have hsum := (cycleGraph (r + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (r + 3), (cycleGraph (r + 3)).degree v = 2 * (r + 3) := by
    calc
      ∑ v : Fin (r + 3), (cycleGraph (r + 3)).degree v = ∑ _v : Fin (r + 3), 2 :=
        Finset.sum_congr rfl fun _ _ ↦ cycleGraph_degree_three_le
      _ = 2 * (r + 3) := by simp [mul_comm]
  have hedge : (cycleGraph (r + 3)).edgeFinset.card = r + 3 := by omega
  rw [hconn.cyclomaticNumber_eq, hedge, Fintype.card_fin]
  omega

/-- No cycle graph is a tree. -/
theorem IsCycleGraph.not_isTree {G : SimpleGraph V} (hG : IsCycleGraph G) :
    ¬ G.IsTree := by
  rw [isCycleGraph_def] at hG
  rcases hG with ⟨n, hn, ⟨e⟩⟩
  intro hT
  have hTc : (cycleGraph n).IsTree := e.isTree_iff.mp hT
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 3 := ⟨n - 3, by omega⟩
  exact hTc.isAcyclic (cycleGraph.cycle r) cycleGraph.isCycle_cycle

end CycleGraphs

/-! ### 2. Spanning-Tree Zero Forcing and Base Cases of Theorem 1.1 -/

section SpanningTreeForcing

variable {V : Type u}

private lemma neighborFinset_root_eq_childrenFinset [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    T.neighborFinset r = hT.childrenFinset r r := by
  ext v
  simp only [mem_neighborFinset, hT.mem_childrenFinset_iff, hT.adj_iff_isChild_or_isChild (o := r)]
  exact ⟨fun h ↦ h.resolve_right fun hc ↦ hc.ne_root rfl, Or.inl⟩

private lemma neighborFinset_eq_insert_treeParent_childrenFinset [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {r u : V} (hu : u ≠ r) :
    T.neighborFinset u = insert (hT.treeParent r u) (hT.childrenFinset r u) := by
  ext v
  simp only [mem_neighborFinset, Finset.mem_insert, hT.mem_childrenFinset_iff,
    hT.adj_iff_isChild_or_isChild (o := r), ← hT.treeParent_eq_iff hu, eq_comm, or_comm]

private lemma treeParent_notMem_childrenFinset [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {r u : V} (hu : u ≠ r) :
    hT.treeParent r u ∉ hT.childrenFinset r u := by
  rw [hT.mem_childrenFinset_iff]
  intro hc
  have h1 := hc.vertexLength_eq
  have h2 := hT.vertexLength_treeParent_add_one hu
  omega

private lemma tree_zero_of_nonroot_leaves_zero [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (r : V) (lam : ℝ)
    (x : V → ℝ)
    (heq : ∀ u : V, u ≠ r → ∑ v ∈ T.neighborFinset u, x v = lam * x u)
    (hleaf : ∀ u : V, u ≠ r → T.degree u = 1 → x u = 0) :
    ∀ v : V, x v = 0 := by
  classical
  let N : ℕ := Finset.univ.sup (T.vertexLength r)
  have hle_N : ∀ w : V, T.vertexLength r w ≤ N := fun w ↦ Finset.le_sup (Finset.mem_univ w)
  have hmain : ∀ k : ℕ, ∀ u : V, N - T.vertexLength r u = k → x u = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hk
      have hdeeper : ∀ w : V, T.vertexLength r u < T.vertexLength r w → x w = 0 := fun w hlt ↦
        have hwN := hle_N w; ih (N - T.vertexLength r w) (by omega) w rfl
      by_cases hchild : (hT.childrenFinset r u).Nonempty
      · obtain ⟨c, hc_mem⟩ := hchild
        have hc : hT.IsChild r u c := (hT.mem_childrenFinset_iff).mp hc_mem
        have hcr : c ≠ r := hc.ne_root
        have hparent : hT.treeParent r c = u := hT.isAncestor_treeParent_of_isChild hc
        have hlen_c : T.vertexLength r c = T.vertexLength r u + 1 := hc.vertexLength_eq
        have hxc : x c = 0 := hdeeper c (by omega)
        have hsum_children : ∑ w ∈ hT.childrenFinset r c, x w = 0 := by
          refine Finset.sum_eq_zero fun w hw_mem ↦ ?_
          have hw : hT.IsChild r c w := (hT.mem_childrenFinset_iff).mp hw_mem
          have hlen_w : T.vertexLength r w = T.vertexLength r c + 1 := hw.vertexLength_eq
          exact hdeeper w (by omega)
        have heq_c := heq c hcr
        rw [neighborFinset_eq_insert_treeParent_childrenFinset hT hcr,
          Finset.sum_insert (treeParent_notMem_childrenFinset hT hcr),
          hparent, hsum_children, add_zero, hxc, mul_zero] at heq_c
        exact heq_c
      · rw [Finset.not_nonempty_iff_eq_empty] at hchild
        by_cases hur : u = r
        · subst hur
          obtain ⟨l, hlr, _⟩ := exists_ne_degree_eq_one_of_isTree hT hcard u
          obtain ⟨p⟩ := hT.connected.preconnected u l
          cases p with
          | nil => exact False.elim (hlr rfl)
          | cons hadj _ =>
            have hmem : _ ∈ T.neighborFinset u := (T.mem_neighborFinset _ _).mpr hadj
            rw [neighborFinset_root_eq_childrenFinset hT u, hchild] at hmem
            exact False.elim (Finset.notMem_empty _ hmem)
        · have hdeg : T.degree u = 1 := by
            rw [← card_neighborFinset_eq_degree,
              neighborFinset_eq_insert_treeParent_childrenFinset hT hur, hchild]
            exact Finset.card_singleton _
          exact hleaf u hur hdeg
  exact fun v ↦ hmain (N - T.vertexLength r v) v rfl

variable [Fintype V] [DecidableEq V]

private lemma card_sdiff_tree_edgeFinset_eq_cyclomaticNumber
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hconn : G.Connected) (hle : T ≤ G) (hT : T.IsTree) :
    (G.edgeFinset \ T.edgeFinset).card = G.cyclomaticNumber := by
  have hsub : T.edgeFinset ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (edgeSet_mono hle (mem_edgeFinset.mp he))
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hTcard := hT.card_edgeFinset
  have hGcyc := hconn.cyclomaticNumber_add_card_verts
  omega

private lemma card_coTreeEndpoints_le
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj] :
    (Finset.univ.filter fun v : V ↦ ∃ w : V, G.Adj v w ∧ ¬ T.Adj v w).card ≤
      2 * (G.edgeFinset \ T.edgeFinset).card := by
  let S₀ := Finset.univ.filter fun v : V ↦ ∃ w : V, G.Adj v w ∧ ¬ T.Adj v w
  let E := G.edgeFinset \ T.edgeFinset
  have hsub : S₀ ⊆ E.biUnion fun e ↦ Finset.univ.filter fun v : V ↦ v ∈ e := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rcases hv.2 with ⟨w, hadj, hnadj⟩
    refine Finset.mem_biUnion.mpr ⟨s(v, w), ?_, by simp⟩
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset]
    exact ⟨hadj, hnadj⟩
  have hterm : ∀ e ∈ E, (Finset.univ.filter fun v : V ↦ v ∈ e).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      have heq : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b)) = ({a, b} : Finset V) := by
        ext v; simp [Sym2.mem_iff]
      rw [heq]; exact Finset.card_le_two
  calc
    S₀.card ≤ (E.biUnion fun e ↦ Finset.univ.filter fun v : V ↦ v ∈ e).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ e ∈ E, (Finset.univ.filter fun v : V ↦ v ∈ e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum hterm
    _ = 2 * E.card := by simp [mul_comm]

private lemma mem_tree_eigenspace_of_coTreeEndpoints_zero
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hle : T ≤ G) {lam : ℝ} {x : V → ℝ} (hx : x ∈ G.eigenspace lam)
    (hx0 : ∀ v : V, (∃ w : V, G.Adj v w ∧ ¬ T.Adj v w) → x v = 0) :
    ∀ u : V, ∑ v ∈ T.neighborFinset u, x v = lam * x u := by
  have hGeq := (G.mem_eigenspace_iff_sum_neighborFinset lam x).mp hx
  intro u
  have hsub : T.neighborFinset u ⊆ G.neighborFinset u := by
    intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hle hw
  have hsum : ∑ v ∈ T.neighborFinset u, x v = ∑ v ∈ G.neighborFinset u, x v := by
    refine Finset.sum_subset hsub fun w hwG hwT ↦ ?_
    rw [mem_neighborFinset] at hwG hwT
    exact hx0 w ⟨u, hwG.symm, fun hTu ↦ hwT hTu.symm⟩
  rw [hsum, hGeq u]

private lemma eigenvalueMultiplicity_le_card_of_coTree_and_leaves
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hle : T ≤ G) (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (r : V) (lam : ℝ)
    (S : Finset V)
    (hco : ∀ v : V, (∃ w : V, G.Adj v w ∧ ¬ T.Adj v w) → v ∈ S)
    (hleaf : ∀ v : V, v ≠ r → T.degree v = 1 → v ∈ S) :
    G.eigenvalueMultiplicity lam ≤ S.card := by
  let res : G.eigenspace lam →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x s ↦ x.1 s.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hS : ∀ v ∈ S, x.1 v = 0 := fun v hv ↦ congrFun hx ⟨v, hv⟩
    have heqT := mem_tree_eigenspace_of_coTreeEndpoints_zero hle x.2
      (fun v hv ↦ hS v (hco v hv))
    ext v
    exact tree_zero_of_nonroot_leaves_zero hT hcard r lam x.1 (fun u _ ↦ heqT u)
      (fun u hur hdeg ↦ hS u (hleaf u hur hdeg)) v
  rw [← G.finrank_eigenspace_eq_eigenvalueMultiplicity lam, ← Fintype.card_coe S,
    ← Module.finrank_fintype_fun_eq_card ℝ]
  exact LinearMap.finrank_le_finrank_of_injective hinj

omit [DecidableEq V] in
private lemma degree_eq_tree_degree_of_not_coTree
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hle : T ≤ G) {v : V} (hnot : ¬ ∃ w : V, G.Adj v w ∧ ¬ T.Adj v w) :
    G.degree v = T.degree v := by
  push Not at hnot
  have hnb_eq : G.neighborFinset v = T.neighborFinset v := by
    ext w
    simp only [mem_neighborFinset]
    exact ⟨fun hG ↦ hnot w hG, fun hT ↦ hle hT⟩
  rw [← card_neighborFinset_eq_degree, hnb_eq, card_neighborFinset_eq_degree]

private lemma theorem1_1_of_one_le_pendantCount
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hp : 1 ≤ pendantCount G) (lam : ℝ) :
    G.eigenvalueMultiplicity lam ≤ 2 * G.cyclomaticNumber + pendantCount G - 1 := by
  classical
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  have hp_pos' : 0 < (Finset.univ.filter fun v : V ↦ G.degree v = 1).card := by
    rw [← pendantCount_of_two_le_card G hcard]; exact hp
  obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp hp_pos'
  let S₀ : Finset V := Finset.univ.filter fun v : V ↦ ∃ w : V, G.Adj v w ∧ ¬ T.Adj v w
  let P : Finset V := (Finset.univ.filter fun v : V ↦ G.degree v = 1).erase r
  let S : Finset V := S₀ ∪ P
  have hco : ∀ v : V, (∃ w : V, G.Adj v w ∧ ¬ T.Adj v w) → v ∈ S := fun v hv ↦
    Finset.mem_union_left P (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  have hleaf : ∀ v : V, v ≠ r → T.degree v = 1 → v ∈ S := by
    intro v hvr hTdeg
    by_cases hvS0 : v ∈ S₀
    · exact Finset.mem_union_left P hvS0
    · have hnot : ¬ ∃ w : V, G.Adj v w ∧ ¬ T.Adj v w := fun h ↦
        hvS0 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      have hGdeg : G.degree v = 1 :=
        (degree_eq_tree_degree_of_not_coTree hle hnot).trans hTdeg
      exact Finset.mem_union_right S₀
        (Finset.mem_erase.mpr ⟨hvr, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hGdeg⟩⟩)
  have hmult := eigenvalueMultiplicity_le_card_of_coTree_and_leaves hle hT hcard r lam S hco hleaf
  have hS_le : S.card ≤ S₀.card + P.card := Finset.card_union_le S₀ P
  have hS0_le : S₀.card ≤ 2 * G.cyclomaticNumber := by
    have h1 := card_coTreeEndpoints_le (G := G) (T := T)
    rwa [card_sdiff_tree_edgeFinset_eq_cyclomaticNumber hconn hle hT] at h1
  have hP_card : P.card = pendantCount G - 1 := by
    rw [pendantCount_of_two_le_card G hcard, Finset.card_erase_of_mem hr_mem]
  omega

omit [DecidableEq V] in
private lemma two_le_degree_of_connected_of_pendantCount_eq_zero
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hp0 : pendantCount G = 0) :
    ∀ v : V, 2 ≤ G.degree v := by
  intro v
  have hne1 : G.degree v ≠ 1 := by
    rw [pendantCount_of_two_le_card G hcard, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hp0
    exact hp0 (Finset.mem_univ v)
  have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 0 < G.degree v := hconn.preconnected.degree_pos_of_nontrivial v
  omega

private lemma theorem1_1_of_pendantCount_eq_zero_of_cycle_degree_three_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hp0 : pendantCount G = 0)
    (hcyc3 : ∀ v : V, (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ v ∈ c.support) → 3 ≤ G.degree v)
    (lam : ℝ) :
    G.eigenvalueMultiplicity lam ≤ 2 * G.cyclomaticNumber + pendantCount G - 1 := by
  classical
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  obtain ⟨r⟩ := hconn.nonempty
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v :=
    two_le_degree_of_connected_of_pendantCount_eq_zero hconn hcard hp0
  let S₀ : Finset V := Finset.univ.filter fun v : V ↦ ∃ w : V, G.Adj v w ∧ ¬ T.Adj v w
  have hleaf : ∀ v : V, v ≠ r → T.degree v = 1 → v ∈ S₀ := by
    intro v _ hTdeg
    by_contra hvS0
    have hnot : ¬ ∃ w : V, G.Adj v w ∧ ¬ T.Adj v w := fun h ↦
      hvS0 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    have hGdeg : G.degree v = 1 := (degree_eq_tree_degree_of_not_coTree hle hnot).trans hTdeg
    have := hdeg2 v
    omega
  have hmult := eigenvalueMultiplicity_le_card_of_coTree_and_leaves hle hT hcard r lam S₀
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩) hleaf
  have hS0_deg3 : ∀ v ∈ S₀, 3 ≤ G.degree v := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rcases hv.2 with ⟨w, hadj, hnadj⟩
    have hT_le_del : T ≤ G.deleteEdges {s(v, w)} := by
      intro a b hab
      refine deleteEdges_adj.mpr ⟨hle hab, ?_⟩
      intro heq
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnadj hab
      · exact hnadj hab.symm
    have hreach_del : (G.deleteEdges {s(v, w)}).Reachable v w :=
      (hT.connected.preconnected v w).mono hT_le_del
    have hnb : ¬ G.IsBridge s(v, w) := by
      rw [SimpleGraph.isBridge_iff]; exact not_not.mpr hreach_del
    have he_mem : s(v, w) ∈ G.edgeSet := hadj
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem he_mem] at hnb
    push Not at hnb
    rcases hnb with ⟨u, c, hc, hce⟩
    exact hcyc3 v ⟨u, c, hc, c.fst_mem_support_of_mem_edges hce⟩
  have hsum_deg := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : V, G.degree v =
      (∑ v ∈ S₀, G.degree v) + ∑ v ∈ Finset.univ \ S₀, G.degree v := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S₀), add_comm]
  have hsum_S₀ : 3 * S₀.card ≤ ∑ v ∈ S₀, G.degree v := by
    calc 3 * S₀.card = ∑ _v ∈ S₀, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ S₀, G.degree v := Finset.sum_le_sum fun v hv ↦ hS0_deg3 v hv
  have hsum_compl : 2 * (Finset.univ \ S₀).card ≤ ∑ v ∈ Finset.univ \ S₀, G.degree v := by
    calc 2 * (Finset.univ \ S₀).card = ∑ _v ∈ Finset.univ \ S₀, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ Finset.univ \ S₀, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg2 v
  have hcompl_card : (Finset.univ \ S₀).card + S₀.card = Fintype.card V := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₀)
  have hGcyc := hconn.cyclomaticNumber_add_card_verts
  omega

end SpanningTreeForcing

/-! ### 3. Degree-2 Cycle Reduction and Full Theorem 1.1 -/

section GeneralTheorem1_1

variable {V : Type u}

private lemma fin_ofNat_succ {m : ℕ} [NeZero m] (k : ℕ) :
    Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 := by
  ext
  rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]

private lemma cycle_getVert_inj {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    Function.Injective (fun i : Fin c.length ↦ c.getVert i.val) := by
  intro i j hij
  exact Fin.ext (hc.getVert_injOn' (Nat.le_pred_of_lt i.isLt) (Nat.le_pred_of_lt j.isLt) hij)

private lemma cycle_getVert_adj_add_one {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) [NeZero c.length] (i : Fin c.length) :
    G.Adj (c.getVert i.val) (c.getVert (i + 1).val) := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  have h1 : (1 : Fin c.length).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hstep : G.Adj (c.getVert i.val) (c.getVert (i.val + 1)) := c.adj_getVert_succ i.isLt
  by_cases hi : i.val + 1 < c.length
  · have hval : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi]
    rwa [hval]
  · have hi_last : i.val + 1 = c.length := by omega
    have hval : (i + 1).val = 0 := by rw [Fin.val_add, h1, hi_last, Nat.mod_self]
    rw [hval, Walk.getVert_zero]
    rwa [hi_last, Walk.getVert_length] at hstep

private lemma cycle_getVert_adj_sub_one {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) [NeZero c.length] (i : Fin c.length) :
    G.Adj (c.getVert i.val) (c.getVert (i - 1).val) := by
  have hadj := cycle_getVert_adj_add_one hc (i - 1)
  rw [sub_add_cancel i 1] at hadj
  exact hadj.symm

private lemma cycle_sub_one_ne_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    i - 1 ≠ i + 1 := by
  intro h
  have hd : (i + 1) - (i - 1) = (0 : Fin m) := sub_eq_zero.mpr h.symm
  have h2 : (1 : Fin m) + 1 = 0 := by
    have : (i + 1) - (i - 1) = (1 : Fin m) + 1 := by abel
    exact this.symm.trans hd
  have hval : ((1 : Fin m) + 1).val = (0 : Fin m).val := congrArg Fin.val h2
  have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma cycle_neighborFinset_of_degree_eq_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    [NeZero c.length] (i : Fin c.length) (hdeg : G.degree (c.getVert i.val) = 2) :
    G.neighborFinset (c.getVert i.val) =
      {c.getVert (i - 1).val, c.getVert (i + 1).val} := by
  have hsub :
      ({c.getVert (i - 1).val, c.getVert (i + 1).val} : Finset V) ⊆
        G.neighborFinset (c.getVert i.val) := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact cycle_getVert_adj_sub_one hc i
    · exact cycle_getVert_adj_add_one hc i
  have hne : c.getVert (i - 1).val ≠ c.getVert (i + 1).val :=
    fun h ↦ cycle_sub_one_ne_add_one hc.three_le_length i (cycle_getVert_inj hc h)
  have hcard_le :
      (G.neighborFinset (c.getVert i.val)).card ≤
        ({c.getVert (i - 1).val, c.getVert (i + 1).val} : Finset V).card := by
    rw [card_neighborFinset_eq_degree, hdeg, Finset.card_pair hne]
  exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm

private lemma mem_support_iff_exists_getVert_fin {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) (x : V) :
    x ∈ c.support ↔ ∃ i : Fin c.length, c.getVert i.val = x := by
  have hlen : 0 < c.length := by have := hc.three_le_length; omega
  rw [Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨n, rfl, hn⟩
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact ⟨⟨0, hlen⟩, by simp⟩
    · exact ⟨⟨n, hlt⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, rfl, i.isLt.le⟩

private lemma exists_degree_eq_two_and_three_le_adj_on_cycle [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotcyc : ¬ IsCycleGraph G) (hdeg2 : ∀ v : V, 2 ≤ G.degree v)
    {u₀ v₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) [NeZero c.length]
    (hv₀ : v₀ ∈ c.support) (hv₀_deg : G.degree v₀ = 2) :
    ∃ i : Fin c.length,
      G.degree (c.getVert i.val) = 2 ∧ 3 ≤ G.degree (c.getVert (i + 1).val) := by
  classical
  let f : Fin c.length → V := fun i ↦ c.getVert i.val
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hinj : Function.Injective f := cycle_getVert_inj hc
  obtain ⟨i₁, hi₁⟩ := (mem_support_iff_exists_getVert_fin hc v₀).mp hv₀
  have hdeg_i1 : G.degree (f i₁) = 2 := by
    change G.degree (c.getVert i₁.val) = 2
    have hfn : ∀ a b : V, a = b → G.degree a = G.degree b := by rintro a _ rfl; rfl
    exact (hfn _ _ hi₁).trans hv₀_deg
  by_contra hnone
  push Not at hnone
  have hstep : ∀ i : Fin c.length, G.degree (f i) = 2 → G.degree (f (i + 1)) = 2 := by
    intro i hi
    have hlt : G.degree (f (i + 1)) < 3 := hnone i hi
    have hge := hdeg2 (f (i + 1))
    omega
  have hall_fin : ∀ k : ℕ, G.degree (f (i₁ + Fin.ofNat c.length k)) = 2 := by
    intro k
    induction k with
    | zero =>
      have h0 : Fin.ofNat c.length 0 = 0 := by ext; simp
      rwa [h0, add_zero]
    | succ k ih =>
      rw [fin_ofNat_succ, ← add_assoc]
      exact hstep _ ih
  have hall_i : ∀ i : Fin c.length, G.degree (f i) = 2 := by
    intro i
    have h := hall_fin (i - i₁).val
    have hcast : Fin.ofNat c.length (i - i₁).val = i - i₁ := by
      ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (i - i₁).isLt]
    rwa [hcast, add_sub_cancel] at h
  have hnb_eq : ∀ i : Fin c.length, G.neighborFinset (f i) = {f (i - 1), f (i + 1)} :=
    fun i ↦ cycle_neighborFinset_of_degree_eq_two hc i (hall_i i)
  have hclosed : ∀ x y : V, x ∈ c.support → G.Adj x y → y ∈ c.support := by
    intro x y hx hxy
    obtain ⟨i, hi⟩ := (mem_support_iff_exists_getVert_fin hc x).mp hx
    have hy_mem : y ∈ G.neighborFinset (f i) := by
      rw [mem_neighborFinset]
      change G.Adj (c.getVert i.val) y
      rwa [hi]
    rw [hnb_eq i, Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with rfl | rfl
    · exact (mem_support_iff_exists_getVert_fin hc _).mpr ⟨i - 1, rfl⟩
    · exact (mem_support_iff_exists_getVert_fin hc _).mpr ⟨i + 1, rfl⟩
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨p⟩ := hconn.preconnected u₀ z
    have hstep_walk : ∀ {a b : V} (w : G.Walk a b), a ∈ c.support → b ∈ c.support := by
      intro a b w ha
      induction w with
      | nil => exact ha
      | cons hadj _ ihw => exact ihw (hclosed _ _ ha hadj)
    exact (mem_support_iff_exists_getVert_fin hc z).mp (hstep_walk p c.start_mem_support)
  let eqv : Fin c.length ≃ V := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let iso : cycleGraph c.length ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro i j
        change G.Adj (f i) (f j) ↔ (cycleGraph c.length).Adj i j
        constructor
        · intro hadj
          have hj_mem : f j ∈ G.neighborFinset (f i) := (G.mem_neighborFinset _ _).mpr hadj
          rw [hnb_eq i, Finset.mem_insert, Finset.mem_singleton] at hj_mem
          rcases hj_mem with h1 | h2
          · have hij : j = i - 1 := hinj h1
            subst hij
            rw [cycleGraph_adj']; left
            have hsub1 : i - (i - 1) = (1 : Fin c.length) := by abel
            rw [hsub1, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          · have hij : j = i + 1 := hinj h2
            subst hij
            rw [cycleGraph_adj']; right
            have hsub1 : (i + 1) - i = (1 : Fin c.length) := by abel
            rw [hsub1, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        · intro hadj
          rw [cycleGraph_adj'] at hadj
          rcases hadj with h1 | h2
          · have hi_eq : i = j + 1 := by
              have hfin : i - j = 1 := Fin.ext (by
                rw [h1, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
              exact (eq_add_of_sub_eq hfin).trans (add_comm 1 j)
            rw [hi_eq]; exact (cycle_getVert_adj_add_one hc j).symm
          · have hj_eq : j = i + 1 := by
              have hfin : j - i = 1 := Fin.ext (by
                rw [h2, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
              exact (eq_add_of_sub_eq hfin).trans (add_comm 1 i)
            rw [hj_eq]; exact cycle_getVert_adj_add_one hc i }
  exact hnotcyc ((isCycleGraph_def G).mpr ⟨c.length, hlen3, ⟨iso.symm⟩⟩)

private lemma connected_deleteVertex_of_degree_two_on_cycle [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    [NeZero c.length] (i₀ : Fin c.length) (hdeg : G.degree (c.getVert i₀.val) = 2) :
    (deleteVertex G (c.getVert i₀.val)).Connected := by
  classical
  let v := c.getVert i₀.val
  let G' := deleteVertex G v
  let f : Fin c.length → V := fun i ↦ c.getVert i.val
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hinj : Function.Injective f := cycle_getVert_inj hc
  have h1_ne0 : (1 : Fin c.length) ≠ 0 := by
    intro h1
    have hval : (1 : Fin c.length).val = (0 : Fin c.length).val := congrArg Fin.val h1
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hne_prev : f (i₀ - 1) ≠ v := by
    intro h; apply h1_ne0
    have hi : i₀ - 1 = i₀ := hinj h
    calc (1 : Fin c.length) = i₀ - (i₀ - 1) := by abel
      _ = i₀ - i₀ := by rw [hi]
      _ = 0 := sub_self i₀
  have hne_next : f (i₀ + 1) ≠ v := by
    intro h; apply h1_ne0
    have hi : i₀ + 1 = i₀ := hinj h
    calc (1 : Fin c.length) = (i₀ + 1) - i₀ := by abel
      _ = i₀ - i₀ := by rw [hi]
      _ = 0 := sub_self i₀
  have hnb_v : G.neighborFinset v = {f (i₀ - 1), f (i₀ + 1)} :=
    cycle_neighborFinset_of_degree_eq_two hc i₀ hdeg
  have hreach_arc : ∀ k : ℕ, 1 ≤ k → k ≤ c.length - 1 →
      ∀ hk : f (i₀ + Fin.ofNat c.length k) ≠ v,
        G'.Reachable ⟨f (i₀ + 1), hne_next⟩ ⟨f (i₀ + Fin.ofNat c.length k), hk⟩ := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk_le hne_succ
      rcases eq_or_lt_of_le hk1 with h1 | hgt1
      · have h1' : k = 0 := by omega
        subst h1'
        exact Reachable.refl _
      · have hk_lt : k < c.length := by omega
        have hk_ne_v : f (i₀ + Fin.ofNat c.length k) ≠ v := by
          intro h
          have hk0 : Fin.ofNat c.length k = 0 := add_eq_left.mp (hinj h)
          have hkval : (Fin.ofNat c.length k).val = 0 := congrArg Fin.val hk0
          rw [Fin.val_ofNat, Nat.mod_eq_of_lt hk_lt] at hkval
          omega
        have hprev := ih (by omega) (by omega) hk_ne_v
        have hadj : G'.Adj ⟨f (i₀ + Fin.ofNat c.length k), hk_ne_v⟩
            ⟨f (i₀ + Fin.ofNat c.length (k + 1)), hne_succ⟩ := by
          rw [deleteVertex_adj]
          dsimp only
          rw [fin_ofNat_succ, ← add_assoc]
          exact cycle_getVert_adj_add_one hc (i₀ + Fin.ofNat c.length k)
        exact hprev.trans hadj.reachable
  have hlast_eq : i₀ + Fin.ofNat c.length (c.length - 1) = i₀ - 1 := by
    apply eq_sub_of_add_eq
    have h1 : (1 : Fin c.length).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have h0 : Fin.ofNat c.length (c.length - 1) + 1 = 0 := by
      ext
      rw [Fin.val_add, Fin.val_ofNat, h1, Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length),
        show c.length - 1 + 1 = c.length by omega, Nat.mod_self, Fin.val_zero]
    rw [add_assoc, h0, add_zero]
  have hnext_prev : G'.Reachable ⟨f (i₀ + 1), hne_next⟩ ⟨f (i₀ - 1), hne_prev⟩ := by
    have hne' : f (i₀ + Fin.ofNat c.length (c.length - 1)) ≠ v := by
      rw [hlast_eq]; exact hne_prev
    have hr := hreach_arc (c.length - 1) (by omega) le_rfl hne'
    have hpt : (⟨f (i₀ + Fin.ofNat c.length (c.length - 1)), hne'⟩ : {x : V // x ≠ v}) =
        ⟨f (i₀ - 1), hne_prev⟩ := Subtype.ext (congrArg f hlast_eq)
    rwa [hpt] at hr
  have hpair : ∀ a b : {x : V // x ≠ v}, G.Adj v a.1 → G.Adj v b.1 → G'.Reachable a b := by
    intro a b ha hb
    have hmem : ∀ z : {x : V // x ≠ v}, G.Adj v z.1 →
        G'.Reachable ⟨f (i₀ + 1), hne_next⟩ z := by
      intro z hz
      have hz_mem : z.1 ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hz
      rw [hnb_v, Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with hz1 | hz2
      · have hze : z = ⟨f (i₀ - 1), hne_prev⟩ := Subtype.ext hz1
        rw [hze]; exact hnext_prev
      · have hze : z = ⟨f (i₀ + 1), hne_next⟩ := Subtype.ext hz2
        rw [hze]
    exact (hmem a ha).symm.trans (hmem b hb)
  have hwalk : ∀ {x y : V} (p : G.Walk x y) (hy : y ≠ v),
      (∀ hx : x ≠ v, G'.Reachable ⟨x, hx⟩ ⟨y, hy⟩) ∧
        (x = v → ∃ b : {u : V // u ≠ v}, G.Adj v b.1 ∧ G'.Reachable b ⟨y, hy⟩) := by
    intro x y p hy
    induction p with
    | nil => exact ⟨fun _ ↦ Reachable.refl _, fun h ↦ absurd h hy⟩
    | @cons x z y hxz q ih =>
      obtain ⟨ih1, ih2⟩ := ih hy
      constructor
      · intro hx
        by_cases hz : z = v
        · obtain ⟨b, hvb, hby⟩ := ih2 hz
          exact (hpair ⟨x, hx⟩ b (hz ▸ hxz.symm) hvb).trans hby
        · exact ((deleteVertex_adj G v ⟨x, hx⟩ ⟨z, hz⟩).mpr hxz).reachable.trans (ih1 hz)
      · intro hxv
        have hz : z ≠ v := hxv ▸ hxz.ne'
        exact ⟨⟨z, hz⟩, hxv ▸ hxz, ih1 hz⟩
  refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, nonempty := ⟨⟨f (i₀ + 1), hne_next⟩⟩ }
  obtain ⟨p⟩ := hconn.preconnected x y
  exact (hwalk p hy).1 hx

private lemma card_edgeFinset_deleteVertex [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (deleteVertex G v).edgeFinset.card = G.edgeFinset.card - G.degree v := by
  have heq : (deleteVertex G v).edgeFinset.card = (G.induce {v}ᶜ).edgeFinset.card := by
    let iso : deleteVertex G v ≃g G.induce {v}ᶜ :=
      { toEquiv := Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
        map_rel_iff' := fun {a b} ↦ by rw [deleteVertex_adj]; rfl }
    exact iso.card_edgeFinset_eq
  rw [heq, card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]

private lemma pendantCount_deleteVertex_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w : V} (hdeg2 : ∀ u : V, 2 ≤ G.degree u) (hdeg_v : G.degree v = 2)
    (hvw : G.Adj v w) (hdeg_w : 3 ≤ G.degree w)
    (hcard' : 2 ≤ Fintype.card {x : V // x ≠ v}) :
    pendantCount (deleteVertex G v) ≤ 1 := by
  rw [pendantCount_of_two_le_card (deleteVertex G v) hcard']
  have hother : ∃ a : V, a ≠ w ∧ G.Adj v a := by
    have hcard_er : ((G.neighborFinset v).erase w).card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvw),
        card_neighborFinset_eq_degree, hdeg_v]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase w).card)
    rw [Finset.mem_erase, mem_neighborFinset] at ha
    exact ⟨a, ha.1, ha.2⟩
  obtain ⟨a, haw, hva⟩ := hother
  have ha_ne_v : a ≠ v := hva.ne'
  have hnb_v : G.neighborFinset v = {a, w} := by
    have hsub : ({a, w} : Finset V) ⊆ G.neighborFinset v := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl <;> assumption
    have hcard_le : (G.neighborFinset v).card ≤ ({a, w} : Finset V).card := by
      rw [card_neighborFinset_eq_degree, hdeg_v, Finset.card_pair haw]
    exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  have hdeg_del : ∀ u : {x : V // x ≠ v},
      G.degree u.1 = (deleteVertex G v).degree u + (if G.Adj u.1 v then 1 else 0) := by
    intro u
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    let f : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map f]
    by_cases hadj : G.Adj u.1 v
    · have hset : G.neighborFinset u.1 =
          insert v (((deleteVertex G v).neighborFinset u).map f) := by
        ext z
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map, deleteVertex_adj,
          Function.Embedding.coeFn_mk, f]
        refine ⟨fun hz ↦ ?_, ?_⟩
        · by_cases hzv : z = v
          · exact Or.inl hzv
          · exact Or.inr ⟨⟨z, hzv⟩, hz, rfl⟩
        · rintro (rfl | ⟨⟨z', _⟩, hz', rfl⟩) <;> assumption
      have hv_not_mem : v ∉ ((deleteVertex G v).neighborFinset u).map f := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and, f]
        exact fun z _ hz ↦ z.2 hz
      rw [hset, Finset.card_insert_of_notMem hv_not_mem,
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
    · have hset : G.neighborFinset u.1 = ((deleteVertex G v).neighborFinset u).map f := by
        ext z
        simp only [mem_neighborFinset, Finset.mem_map, deleteVertex_adj,
          Function.Embedding.coeFn_mk, f]
        exact ⟨fun hz ↦ ⟨⟨z, fun h ↦ hadj (h ▸ hz)⟩, hz, rfl⟩,
          fun ⟨⟨z', _⟩, hz', hze⟩ ↦ hze ▸ hz'⟩
      rw [hset, ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), add_zero]
  have hsub : (Finset.univ.filter fun u : {x : V // x ≠ v} ↦ (deleteVertex G v).degree u = 1) ⊆
      ({⟨a, ha_ne_v⟩} : Finset {x : V // x ≠ v}) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hdu := hu.2
    have hrel := hdeg_del u
    by_cases hadj : G.Adj u.1 v
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)] at hrel
      have hu_mem : u.1 ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hadj.symm
      rw [hnb_v, Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with hua | huw
      · exact Finset.mem_singleton.mpr (Subtype.ext hua)
      · rw [huw] at hrel
        omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), add_zero] at hrel
      have := hdeg2 u.1
      omega
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Theorem 1.1** (`\label{1.1}`, `p-2-0325.tex:112-115`, citing Wang et al. 2020): for any
connected finite simple graph `G` with at least two vertices that is not a cycle graph, and any
real number `lam`, `G.eigenvalueMultiplicity lam ≤ 2 * G.cyclomaticNumber + pendantCount G - 1`. -/
theorem theorem1_1 {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hnotcyc : ¬ IsCycleGraph G)
    (lam : ℝ) :
    G.eigenvalueMultiplicity lam ≤ 2 * G.cyclomaticNumber + pendantCount G - 1 := by
  suffices hmain : ∀ c : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj],
      G.cyclomaticNumber = c →
      G.Connected → 2 ≤ Fintype.card V → ¬ IsCycleGraph G →
      G.eigenvalueMultiplicity lam ≤ 2 * G.cyclomaticNumber + pendantCount G - 1 from
    hmain G.cyclomaticNumber rfl hconn hcard hnotcyc
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro V _ _ G _ hcyc hconn hcard hnotcyc
    by_cases hp1 : 1 ≤ pendantCount G
    · exact theorem1_1_of_one_le_pendantCount hconn hcard hp1 lam
    · have hp0 : pendantCount G = 0 := by omega
      by_cases hcyc3 :
          ∀ v : V, (∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ v ∈ p.support) → 3 ≤ G.degree v
      · exact theorem1_1_of_pendantCount_eq_zero_of_cycle_degree_three_le hconn hcard hp0 hcyc3 lam
      · push Not at hcyc3
        rcases hcyc3 with ⟨v₀, ⟨u₀, p, hp, hv₀⟩, hdeg_lt⟩
        have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
        have hdeg2 : ∀ v : V, 2 ≤ G.degree v :=
          two_le_degree_of_connected_of_pendantCount_eq_zero hconn hcard hp0
        have hv₀_deg : G.degree v₀ = 2 := by have := hdeg2 v₀; omega
        obtain ⟨i₀, hi₀_deg, hi1_deg⟩ :=
          exists_degree_eq_two_and_three_le_adj_on_cycle hconn hnotcyc hdeg2 hp hv₀ hv₀_deg
        let v := p.getVert i₀.val
        let w := p.getVert (i₀ + 1).val
        have hv_deg : G.degree v = 2 := hi₀_deg
        have hw_deg : 3 ≤ G.degree w := hi1_deg
        have hvw : G.Adj v w := cycle_getVert_adj_add_one hp i₀
        let G' := deleteVertex G v
        have hconn' : G'.Connected :=
          connected_deleteVertex_of_degree_two_on_cycle hconn hp i₀ hi₀_deg
        have hcard4 : 4 ≤ Fintype.card V := by
          have hcard_ins : (insert w (G.neighborFinset w)).card = G.degree w + 1 := by
            rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self w),
              card_neighborFinset_eq_degree]
          have hle := Finset.card_le_card (Finset.subset_univ (insert w (G.neighborFinset w)))
          rw [Finset.card_univ, hcard_ins] at hle; omega
        have hcard_sub : Fintype.card {x : V // x ≠ v} + 1 = Fintype.card V := by
          have hcomp := Fintype.card_subtype_compl (fun x : V ↦ x = v)
          have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
          have hcongr : Fintype.card {x : V // x ≠ v} = Fintype.card {x : V // ¬ x = v} :=
            Fintype.card_congr (Equiv.refl _)
          omega
        have hcard' : 2 ≤ Fintype.card {x : V // x ≠ v} := by omega
        have hcyc_ge1 : 1 ≤ G.cyclomaticNumber := by
          by_contra hlt
          have h0 : G.cyclomaticNumber = 0 := by omega
          exact (cyclomaticNumber_eq_zero_iff_isAcyclic.mp h0) p hp
        have hcyc' : G'.cyclomaticNumber + 1 = G.cyclomaticNumber := by
          have hedge' : G'.edgeFinset.card = G.edgeFinset.card - 2 := by
            change (deleteVertex G v).edgeFinset.card = G.edgeFinset.card - 2
            rw [card_edgeFinset_deleteVertex G v, hv_deg]
          have hGcyc := hconn.cyclomaticNumber_add_card_verts
          have hG'cyc := hconn'.cyclomaticNumber_add_card_verts
          have hGedge : 2 ≤ G.edgeFinset.card := by
            have := G.sum_degrees_eq_twice_card_edges
            have hsum_ge : 2 * Fintype.card V ≤ ∑ u : V, G.degree u := by
              calc 2 * Fintype.card V = ∑ _u : V, 2 := by simp [mul_comm]
                _ ≤ ∑ u : V, G.degree u := Finset.sum_le_sum fun u _ ↦ hdeg2 u
            omega
          omega
        have hpend' : pendantCount G' ≤ 1 :=
          pendantCount_deleteVertex_le_one hdeg2 hi₀_deg hvw hi1_deg hcard'
        have hinter : G.eigenvalueMultiplicity lam ≤ G'.eigenvalueMultiplicity lam + 1 :=
          eigenvalueMultiplicity_le_deleteVertex_add_one G lam v
        by_cases hcycG' : IsCycleGraph G'
        · have hG'mult := hcycG'.eigenvalueMultiplicity_le_two lam
          have hG'cyc1 := hcycG'.cyclomaticNumber_eq_one
          omega
        · have hG'mult := ih G'.cyclomaticNumber (by omega) rfl hconn' hcard' hcycG'
          omega

/-- **Theorem 1.1 recovers the tree bound** (`\label{1.1}`, `p-2-0325.tex:112-115, 139-141`):
when `T` is a tree, `theorem1_1` recovers `T.eigenvalueMultiplicity lam ≤ pendantCount T - 1`
(matching `tree_eigenvalueMultiplicity_le_pendantCount_sub_one` and
`theorem1_1_tree_eigenvalueMultiplicity_le`). -/
theorem theorem1_1_recovers_tree {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (lam : ℝ) :
    T.eigenvalueMultiplicity lam ≤ pendantCount T - 1 ∧
      T.eigenvalueMultiplicity lam ≤ 2 * T.cyclomaticNumber + pendantCount T - 1 := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  rcases eq_or_lt_of_le hpos with h1 | h2
  · have hmult_le : T.eigenvalueMultiplicity lam ≤ Fintype.card V := by
      rw [← T.card_spectrumMultiset, T.eigenvalueMultiplicity_def]
      exact Multiset.count_le_card lam _
    have hp : pendantCount T = 2 := pendantCount_of_card_eq_one T h1.symm
    have hc : T.cyclomaticNumber = 0 := hT.cyclomaticNumber_eq_zero
    exact ⟨by omega, by omega⟩
  · have hbound := theorem1_1 hT.connected h2 (fun hc ↦ hc.not_isTree hT) lam
    have hc : T.cyclomaticNumber = 0 := hT.cyclomaticNumber_eq_zero
    exact ⟨by rwa [hc, mul_zero, zero_add] at hbound, hbound⟩

end GeneralTheorem1_1

end Papers.arxiv_2403_17715
