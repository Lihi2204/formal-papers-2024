module

public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2410_07721.Basic
public import Papers.arxiv_2410_07721.NeighborhoodStructure
public import Papers.arxiv_2410_07721.NoFourCycle
public import Papers.arxiv_2410_07721.NoTriangle
public import Papers.arxiv_2410_07721.SpectralExtremal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Structure of $G^\ast[U]$ and Main Theorem for $\theta_{1,3,3}$-Free Graphs

Completes Section 3 and proves `Theorem \ref{main theorem}` of `arXiv:2410.07721` (Jing Gao and
Xueliang Li, "The maximum spectral radius of $\theta_{1,3,3}$-free graphs with given size") under
standard Lean axioms:
- `extremal_neighbor_isTree_and_empty_isolated`: `G[U]` is a tree with `U₀ = ∅`, `e(W) = 0`,
  `diam(G[U]) ≤ 3`.
- `extremal_neighbor_diam_le_two`, `extremal_iso_bookGraph`: `diam ≤ 2`, `W = ∅`, `Odd m`,
  `G ≃g bookGraph ((m - 1) / 2)`, `λ(G) = (1 + √(4m - 3)) / 2`.
- `main_theorem`, `main_theorem_strict_even`, and witnesses (`bookGraph_21_extremal_witness`,
  `bookGraph_22_extremal_witness`, `starGraph_44_even_witness`).

## Main declarations

- `Papers.arxiv_2410_07721.extremal_neighbor_isTree_and_empty_isolated`
- `Papers.arxiv_2410_07721.extremal_neighbor_diam_le_two`
- `Papers.arxiv_2410_07721.extremal_iso_bookGraph`
- `Papers.arxiv_2410_07721.main_theorem`
- `Papers.arxiv_2410_07721.main_theorem_strict_even`
- `Papers.arxiv_2410_07721.bookGraph_21_extremal_witness`
- `Papers.arxiv_2410_07721.bookGraph_22_extremal_witness`
- `Papers.arxiv_2410_07721.starGraph_44_even_witness`

## Source correspondence

Section 3 (lines 369--385) and `Theorem \ref{main theorem}` (Section 1, lines 101--103) of
`main.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_07721

public section

open SimpleGraph
open scoped Matrix

/-! ### 1. Basic Graph and Eigenvector Helpers -/

private lemma nodup4 {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

private lemma nodup6 {α : Type*} {a b c d e f : α}
    (ha : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f)
    (hb : b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f)
    (hc : c ≠ d ∧ c ≠ e ∧ c ≠ f) (hd : d ≠ e ∧ d ≠ f) (he : e ≠ f) :
    [a, b, c, d, e, f].Nodup := by
  simp [ha, hb, hc, hd, he]

private lemma card_neighborSet_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    Fintype.card (G.neighborSet v) = (G.neighborFinset v).card := by
  rw [← Fintype.card_coe (G.neighborFinset v)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (G.mem_neighborFinset v _).symm)

private lemma eig_eq_sum_neighborFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (v : V) :
    G.adjSpectralRadius * x v = ∑ z ∈ G.neighborFinset v, x z := by
  classical
  have h : ∑ z : V, (if G.Adj v z then x z else 0) = G.adjSpectralRadius * x v := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hx_eig v
  rw [← h, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext z; simp [mem_neighborFinset]) fun _ _ ↦ rfl

private lemma neighborFinset_subset_of_heW0 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {uStar : V}
    (heW0 : (G.induce (extVerts G uStar : Set V)).edgeFinset.card = 0)
    {w : V} (hw : w ∈ extVerts G uStar) :
    G.neighborFinset w ⊆ G.neighborFinset uStar := by
  classical
  intro z hz; have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hz
  rw [mem_neighborFinset]; by_contra hna
  have hw_ext := (mem_extVerts_iff G uStar w).mp hw
  have hz_ext : z ∈ extVerts G uStar := (mem_extVerts_iff G uStar z).mpr
    ⟨fun h ↦ hw_ext.2 (h ▸ hwz).symm, hna⟩
  have hm : s(⟨w, Finset.mem_coe.mpr hw⟩, ⟨z, Finset.mem_coe.mpr hz_ext⟩) ∈
      (G.induce (extVerts G uStar : Set V)).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hwz
  exact Finset.notMem_empty _ (Finset.card_eq_zero.mp heW0 ▸ hm)

/-! ### 2. Tree Structure of $G^\ast[U]$ and $U_0 = \emptyset$ -/

/-- When `m ≥ 43` and `G` is extremal with `(1 + √(4m - 3)) / 2 ≤ λ(G)`, `G[U]` is a tree
with at least `2` vertices, `U₀ = ∅`, `e(W) = 0`, and `diam(G[U]) ≤ 3`. -/
theorem extremal_neighbor_isTree_and_empty_isolated {V : Type*} [Fintype V] {m : ℕ}
    (hm : 43 ≤ m) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar) :
    (induceU G uStar).IsTree ∧ isolatedNbrs G uStar = ∅ ∧
      (G.induce (extVerts G uStar : Set V)).edgeFinset.card = 0 ∧
      2 ≤ (G.neighborFinset uStar).card ∧ (induceU G uStar).diam ≤ 3 := by
  classical
  have htree_comp := no_triangle hm hmax hbound hx_pos hx_eig hx_ext
  have hc_le := card_nontrivialTreeComps_le_one hm hmax hbound hx_pos hx_eig hx_ext
  have heW0 := card_edgeFinset_induce_extVerts_eq_zero hm hmax hbound hx_pos hx_eig hx_ext
  have hcomp_eq : nontrivialComps G uStar = nontrivialTreeComps G uStar := by
    ext H; simp only [mem_nontrivialComps_iff, mem_nontrivialTreeComps_iff]
    exact ⟨fun hH ↦ ⟨hH, htree_comp H ((mem_nontrivialComps_iff G uStar H).mpr hH)⟩, (·.1)⟩
  have hc_ne_zero : (nontrivialTreeComps G uStar).card ≠ 0 := by
    intro hc0
    have hcomp0 : nontrivialComps G uStar = ∅ := hcomp_eq ▸ Finset.card_eq_zero.mp hc0
    have heU0 : (induceU G uStar).edgeFinset.card = 0 := by
      rw [card_edgeFinset_induceU_eq_sum_nontrivialComps, hcomp0, Finset.sum_empty]
    let col : G.Coloring (Fin 2) := Coloring.mk (fun v ↦ if G.Adj uStar v then 0 else 1) <| by
      intro a b hab
      by_cases ha : G.Adj uStar a <;> by_cases hb : G.Adj uStar b
      · exact fun _ ↦ Finset.notMem_empty _ (Finset.card_eq_zero.mp heU0 ▸
          SimpleGraph.mem_edgeFinset.mpr
            (show s((⟨a, ha⟩ : G.neighborSet uStar), ⟨b, hb⟩) ∈ (induceU G uStar).edgeSet
              from hab))
      · simp [ha, hb]
      · simp [ha, hb]
      · have ha_ext := (mem_extVerts_iff G uStar a).mpr ⟨fun h ↦ hb (h ▸ hab), ha⟩
        have hb_ext := (mem_extVerts_iff G uStar b).mpr ⟨fun h ↦ ha (h ▸ hab.symm), hb⟩
        exact fun _ ↦ Finset.notMem_empty _ (Finset.card_eq_zero.mp heW0 ▸
          SimpleGraph.mem_edgeFinset.mpr
            (show s((⟨a, Finset.mem_coe.mpr ha_ext⟩ : (extVerts G uStar : Set V)),
                ⟨b, Finset.mem_coe.mpr hb_ext⟩) ∈ (G.induce (extVerts G uStar : Set V)).edgeSet
              from hab))
    have hnik := lem_nikiforov_bipartite (by omega) G hmax.hasNoIsolatedVertices ⟨col⟩
      hmax.card_edgeFinset
    linarith [sqrt_lt_extremal_bound (m := m) (by omega)]
  have hc1 : (nontrivialTreeComps G uStar).card = 1 := by omega
  have hU0 : isolatedNbrs G uStar = ∅ := by
    have hineq2 := inequality_two hm hmax hbound hx_pos hx_eig hx_ext
    rw [heW0, hc1] at hineq2
    have hsum0 : ∑ u ∈ isolatedNbrs G uStar, x u / x uStar = 0 := le_antisymm
      (by norm_num at hineq2; exact hineq2)
      (Finset.sum_nonneg fun u _ ↦ div_nonneg (hx_pos u).le (hx_pos uStar).le)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      div_nonneg (hx_pos u).le (hx_pos uStar).le] at hsum0
    exact Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
      (div_pos (hx_pos u) (hx_pos uStar)).ne' (hsum0 u hu)
  obtain ⟨H₀, hH₀_eq⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨hH₀_nt, hH₀_tree⟩ := (mem_nontrivialTreeComps_iff G uStar H₀).mp
    (hH₀_eq ▸ Finset.mem_singleton_self H₀)
  have hmem_H₀ : ∀ u : G.neighborSet uStar, u ∈ H₀.supp := fun u ↦ by
    have hdeg_pos : 0 < (induceU G uStar).degree u := by
      have hnot := (mem_isolatedNbrs_iff_degree_eq_zero G uStar u).not.mp (by rw [hU0]; simp)
      omega
    obtain ⟨v, huv⟩ := (degree_pos_iff_exists_adj (induceU G uStar) u).mp hdeg_pos
    let H := (induceU G uStar).connectedComponentMk u
    have hH_nt : IsNontrivialComp G uStar H :=
      ⟨⟨⟨u, rfl⟩, ⟨v, H.mem_supp_of_adj_mem_supp rfl huv⟩, fun h ↦ huv.ne (congrArg (·.1) h)⟩⟩
    have hH_mem : H ∈ nontrivialTreeComps G uStar :=
      hcomp_eq ▸ (mem_nontrivialComps_iff _ _ _).mpr hH_nt
    rw [hH₀_eq, Finset.mem_singleton] at hH_mem
    exact hH_mem ▸ (rfl : u ∈ H.supp)
  let iso : induceU G uStar ≃g compInduce G uStar H₀ :=
    { toFun := fun u ↦ ⟨u, hmem_H₀ u⟩, invFun := fun u ↦ u.1,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hTree : (induceU G uStar).IsTree := iso.isTree_iff.mpr hH₀_tree
  have hU_card : 2 ≤ (G.neighborFinset uStar).card := by
    have h2 : 2 ≤ Fintype.card H₀.supp := (isNontrivialComp_iff_two_le_card H₀).mp hH₀_nt
    rwa [← Fintype.card_congr iso.toEquiv, card_neighborSet_eq] at h2
  have hdiam : (induceU G uStar).diam ≤ 3 := by
    have : Nonempty (G.neighborSet uStar) := hTree.connected.nonempty
    obtain ⟨a, b, hab⟩ := (induceU G uStar).exists_dist_eq_diam
    obtain ⟨p, hp, hlen⟩ := hTree.connected.exists_path_of_dist a b
    have := length_le_three_of_isPath_induceU hmax.free hp; omega
  exact ⟨hTree, hU0, heW0, hU_card, hdiam⟩

/-! ### 3. Elimination of `diam(G[U]) = 3` -/

private lemma isPath_pair {α : Type*} {T : SimpleGraph α} {a b c : α} (hab : T.Adj a b)
    (hbc : T.Adj b c) (hac : a ≠ c) : (Walk.cons hab (.cons hbc .nil)).IsPath :=
  Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hbc.ne])) (by simp [hab.ne, hac])

private lemma path3_tree_classify {V : Type*} {G : SimpleGraph V} (hfree : theta133.Free G)
    {uStar : V} (hTree : (induceU G uStar).IsTree) {v₀ u₁ u₂ v₃ : G.neighborSet uStar}
    (hnd : [v₀, u₁, u₂, v₃].Nodup) (h01 : (induceU G uStar).Adj v₀ u₁)
    (h12 : (induceU G uStar).Adj u₁ u₂) (h23 : (induceU G uStar).Adj u₂ v₃) :
    (∀ v : G.neighborSet uStar, v ≠ u₁ → v ≠ u₂ →
      ((induceU G uStar).Adj u₁ v ∨ (induceU G uStar).Adj u₂ v) ∧
        ¬ ((induceU G uStar).Adj u₁ v ∧ (induceU G uStar).Adj u₂ v)) ∧
      (∀ v w : G.neighborSet uStar, v ≠ u₁ → v ≠ u₂ → w ≠ u₁ → w ≠ u₂ →
        ¬ (induceU G uStar).Adj v w) := by
  classical
  let T := induceU G uStar
  have ⟨⟨hv01, hv02, _⟩, ⟨hu12, hu13⟩, hu23⟩ :
      (v₀ ≠ u₁ ∧ v₀ ≠ u₂ ∧ v₀ ≠ v₃) ∧ (u₁ ≠ u₂ ∧ u₁ ≠ v₃) ∧ u₂ ≠ v₃ := by simp at hnd; tauto
  have hT_unique : ∀ {a b : G.neighborSet uStar} (p q : T.Walk a b),
      p.IsPath → q.IsPath → p = q := fun p q hp hq ↦
    congrArg Subtype.val ((hTree.isAcyclic.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)
  have hadj_or : ∀ v : G.neighborSet uStar, v ≠ u₁ → v ≠ u₂ → T.Adj u₁ v ∨ T.Adj u₂ v := by
    intro v hv1 hv2; obtain ⟨q, hq, _⟩ := hTree.connected.exists_path_of_dist u₁ v
    by_cases hu₂ : u₂ ∈ q.support
    · have hsnd : u₂ = q.snd := hTree.isAcyclic.eq_snd_of_adj_start hq h12 hu₂
      cases q with
      | nil => exact absurd rfl hv1.symm
      | @cons _ y _ h1y q' =>
        rw [Walk.snd_cons] at hsnd; subst hsnd
        have hq' : q'.IsPath := hq.of_cons
        have hu1_not : u₁ ∉ q'.support := (List.nodup_cons.mp hq.support_nodup).1
        have hv0_not_q' : v₀ ∉ q'.support := fun hv0' ↦ by
          have hp0 : (Walk.cons h12 (q'.takeUntil v₀ hv0')).IsPath := Walk.IsPath.cons
            (hq'.takeUntil hv0') fun h ↦ hu1_not (q'.support_takeUntil_subset_support hv0' h)
          have hlen := congrArg Walk.length (hT_unique (.cons h12 (q'.takeUntil v₀ hv0'))
            (.cons h01.symm .nil) hp0 (Walk.IsPath.cons Walk.IsPath.nil (by simp [hv01.symm])))
          simp only [Walk.length_cons, Walk.length_nil] at hlen
          exact hv02 (Walk.eq_of_length_eq_zero (p := q'.takeUntil v₀ hv0') (by omega)).symm
        have hv0_not : v₀ ∉ (Walk.cons h1y q').support := by
          simp only [Walk.support_cons, List.mem_cons, not_or]; exact ⟨hv01, hv0_not_q'⟩
        have hlen := length_le_three_of_isPath_induceU hfree
          (Walk.IsPath.cons (h := h01) hq hv0_not)
        simp only [Walk.length_cons] at hlen
        have hq'_pos : 0 < q'.length := by
          by_contra h0; exact hv2 (Walk.eq_of_length_eq_zero (p := q') (by omega)).symm
        cases q' with
        | nil => simp at hq'_pos
        | @cons _ z _ h2z q'' =>
          simp only [Walk.length_cons] at hlen
          exact Or.inr (Walk.eq_of_length_eq_zero (p := q'') (by omega) ▸ h2z)
    · have hv3_not : v₃ ∉ q.support := fun hv3' ↦ by
        let p1 : T.Walk u₁ v₃ := .cons h12 (.cons h23 .nil)
        have hp_eq := hT_unique (q.takeUntil v₃ hv3') p1
          (hq.takeUntil hv3') (isPath_pair h12 h23 hu13)
        exact hu₂ (q.support_takeUntil_subset_support hv3'
          (hp_eq ▸ (by simp [p1] : u₂ ∈ p1.support)))
      have hlen := length_le_three_of_isPath_induceU hfree
        (Walk.IsPath.cons (Walk.IsPath.cons hq hu₂)
          (by simp [Walk.support_cons, hu23.symm, hv3_not]) :
          (Walk.cons h23.symm (Walk.cons h12.symm q)).IsPath)
      simp only [Walk.length_cons] at hlen
      have hq_pos : 0 < q.length := by
        by_contra h0; exact hv1 (Walk.eq_of_length_eq_zero (p := q) (by omega)).symm
      cases q with
      | nil => simp at hq_pos
      | @cons _ z _ h1z q'' =>
        simp only [Walk.length_cons] at hlen
        exact Or.inl (Walk.eq_of_length_eq_zero (p := q'') (by omega) ▸ h1z)
  have hnot_both : ∀ v : G.neighborSet uStar, ¬ (T.Adj u₁ v ∧ T.Adj u₂ v) := fun v ⟨h1v, h2v⟩ ↦ by
    have hlen := congrArg Walk.length (hT_unique (.cons h1v .nil) (.cons h12 (.cons h2v .nil))
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [h1v.ne])) (isPath_pair h12 h2v h1v.ne))
    simp at hlen
  refine ⟨fun v hv1 hv2 ↦ ⟨hadj_or v hv1 hv2, hnot_both v⟩, fun v w hv1 hv2 hw1 hw2 hvw ↦ ?_⟩
  rcases hadj_or v hv1 hv2 with h1v | h2v <;> rcases hadj_or w hw1 hw2 with h1w | h2w
  · have hlen := congrArg Walk.length (hT_unique (.cons h1w .nil) (.cons h1v (.cons hvw .nil))
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hw1.symm])) (isPath_pair h1v hvw hw1.symm))
    simp at hlen
  · have heq := congrArg Walk.snd (hT_unique (.cons h1v (.cons hvw .nil))
      (.cons h12 (.cons h2w .nil)) (isPath_pair h1v hvw hw1.symm) (isPath_pair h12 h2w hw1.symm))
    simp only [Walk.snd_cons] at heq; exact hv2 heq
  · have heq := congrArg Walk.snd (hT_unique (.cons h2v (.cons hvw .nil))
      (.cons h12.symm (.cons h1w .nil)) (isPath_pair h2v hvw hw2.symm)
      (isPath_pair h12.symm h1w hw2.symm))
    simp only [Walk.snd_cons] at heq; exact hv1 heq
  · have hlen := congrArg Walk.length (hT_unique (.cons h2w .nil) (.cons h2v (.cons hvw .nil))
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hw2.symm])) (isPath_pair h2v hvw hw2.symm))
    simp at hlen

private lemma contra_diam_three_empty_W {V : Type*} [Fintype V] {m : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m theta133 G) (hconn : G.Connected)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hW_empty : extVerts G uStar = ∅)
    {a₁ a₂ b₂ : G.neighborSet uStar} (hb21 : b₂ ≠ a₁) (hadj2b : G.Adj a₂.1 b₂.1)
    (hnot_both : ∀ v : G.neighborSet uStar, ¬ (G.Adj a₁.1 v.1 ∧ G.Adj a₂.1 v.1))
    (hno_edge : ∀ v w : G.neighborSet uStar,
      v ≠ a₁ → v ≠ a₂ → w ≠ a₁ → w ≠ a₂ → ¬ G.Adj v.1 w.1)
    (hx_le : x a₂.1 ≤ x a₁.1) : False := by
  classical
  let L₂ : Finset V := (G.neighborFinset uStar).filter fun v ↦ v ≠ a₁.1 ∧ G.Adj a₂.1 v
  have hb2_mem : b₂.1 ∈ L₂ := by
    simp only [L₂, Finset.mem_filter, mem_neighborFinset]
    exact ⟨b₂.2, fun h ↦ hb21 (Subtype.ext h), hadj2b⟩
  have hS_sub : (L₂ : Set V) ⊆ G.neighborSet a₂.1 \ insert a₁.1 (G.neighborSet a₁.1) := by
    intro v hv; simp only [L₂, Finset.mem_coe, Finset.mem_filter, mem_neighborFinset] at hv
    refine ⟨hv.2.2, ?_⟩; simp only [Set.mem_insert_iff, mem_neighborSet, not_or]
    exact ⟨hv.2.1, fun h1v ↦ hnot_both ⟨v, hv.1⟩ ⟨h1v, hv.2.2⟩⟩
  let G' := G.rotateEdges a₁.1 a₂.1 (L₂ : Set V)
  have hlt := lem_wu_xiao_2005 hconn hx_pos hx_eig hx_le hS_sub ⟨b₂.1, hb2_mem⟩
  have hG'_iso := rotateEdges_hasNoIsolatedVertices G hmax.hasNoIsolatedVertices a₁.1 a₂.1
    (L₂ : Set V) ⟨uStar, a₂.2.symm, Or.inr (Or.inr a₁.2.symm)⟩
  have hG'_free : theta133.Free G' := by
    refine theta133_free_of_vertexCover_card_le_two ({uStar, a₁.1} : Finset V)
      Finset.card_le_two fun p q hpq ↦ ?_
    rw [rotateEdges_adj] at hpq
    rcases hpq with ⟨hpqG, hnot⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hpart : ∀ v : V, v = uStar ∨ v ∈ G.neighborSet uStar := fun v ↦ by
        by_cases hvu : v = uStar; · exact .inl hvu
        by_cases hva : G.Adj uStar v; · exact .inr hva
        exact False.elim (Finset.notMem_empty _
          (hW_empty ▸ (mem_extVerts_iff G uStar v).mpr ⟨hvu, hva⟩))
      rcases hpart p with rfl | hpU; · exact .inl (by simp)
      rcases hpart q with rfl | hqU; · exact .inr (by simp)
      by_cases hpa1 : p = a₁.1; · exact .inl (by simp [hpa1])
      by_cases hqa1 : q = a₁.1; · exact .inr (by simp [hqa1])
      by_cases hpa2 : p = a₂.1
      · refine False.elim (hnot (.inl ⟨hpa2, ?_, hpa2 ▸ hpqG, hqa1,
          fun h1q ↦ hnot_both ⟨q, hqU⟩ ⟨h1q, hpa2 ▸ hpqG⟩⟩))
        simpa [L₂, mem_neighborFinset] using ⟨hqU, hqa1, hpa2 ▸ hpqG⟩
      · by_cases hqa2 : q = a₂.1
        · refine False.elim (hnot (.inr ⟨hqa2, ?_, hqa2 ▸ hpqG.symm, hpa1,
            fun h1p ↦ hnot_both ⟨p, hpU⟩ ⟨h1p, hqa2 ▸ hpqG.symm⟩⟩))
          simpa [L₂, mem_neighborFinset] using ⟨hpU, hpa1, hqa2 ▸ hpqG.symm⟩
        · exact False.elim (hno_edge ⟨p, hpU⟩ ⟨q, hqU⟩
            (fun h ↦ hpa1 (congrArg Subtype.val h)) (fun h ↦ hpa2 (congrArg Subtype.val h))
            (fun h ↦ hqa1 (congrArg Subtype.val h)) (fun h ↦ hqa2 (congrArg Subtype.val h)) hpqG)
    exacts [.inl (by simp), .inr (by simp)]
  exact absurd (hlt.1.trans_le (hmax.adjSpectralRadius_le G' hG'_iso hG'_free
    (hlt.2.trans hmax.card_edgeFinset))) (lt_irrefl _)

private lemma no_adj_L_of_mem_extVerts {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : IsMaxSpectralRadiusIn m theta133 G)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar)
    (heW0 : (G.induce (extVerts G uStar : Set V)).edgeFinset.card = 0)
    {a₁ a₂ b₂ : G.neighborSet uStar} (ha12 : a₁ ≠ a₂) (hb21 : b₂ ≠ a₁) (hb22 : b₂ ≠ a₂)
    (hadj12 : G.Adj a₁.1 a₂.1) (hadj2b : G.Adj a₂.1 b₂.1) (hna1b : ¬ G.Adj a₁.1 b₂.1)
    (hclass : ∀ v : G.neighborSet uStar, v ≠ a₁ → v ≠ a₂ → G.Adj a₁.1 v.1 ∨ G.Adj a₂.1 v.1)
    {w : V} (hw : w ∈ extVerts G uStar) {v : G.neighborSet uStar} (hv1 : v ≠ a₁) (hv2 : v ≠ a₂)
    (h1v : G.Adj a₁.1 v.1) (hwv : G.Adj w v.1) : False := by
  classical
  have hw_ext := (mem_extVerts_iff G uStar w).mp hw
  have hdeg_w : 2 ≤ G.degree w := hmax.two_le_degree_of_not_adj_extremal (by omega)
    theta133_isBiconnected hx_pos hx_eig hx_ext hw_ext.1 hw_ext.2
  obtain ⟨z, hz_mem, hzv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({v.1} : Finset V).card < (G.neighborFinset w).card by
      rw [Finset.card_singleton, G.card_neighborFinset_eq_degree]; exact hdeg_w)
  rw [Finset.mem_singleton] at hzv
  have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hz_mem
  have hzU : G.Adj uStar z := (G.mem_neighborFinset uStar z).mp
    (neighborFinset_subset_of_heW0 heW0 hw hz_mem)
  let z' : G.neighborSet uStar := ⟨z, hzU⟩
  have hnw : ∀ {y : V}, G.Adj uStar y → y ≠ w := fun hy h ↦ hw_ext.2 (h ▸ hy)
  have hv_ne_b2 : v.1 ≠ b₂.1 := fun h ↦ hna1b (h ▸ h1v)
  have ha12_v := Subtype.coe_ne_coe.mpr ha12; have hv1_v := Subtype.coe_ne_coe.mpr hv1
  have hv2_v := Subtype.coe_ne_coe.mpr hv2; have hb21_v := Subtype.coe_ne_coe.mpr hb21
  have hb22_v := Subtype.coe_ne_coe.mpr hb22
  by_cases hza1 : z' = a₁
  · exact not_theta133_free_of_paths uStar a₁.1 v.1 w b₂.1 a₂.1
      (nodup6 ⟨a₁.2.ne, v.2.ne, hw_ext.1.symm, b₂.2.ne, a₂.2.ne⟩
        ⟨hv1_v.symm, hnw a₁.2, hb21_v.symm, ha12_v⟩ ⟨hnw v.2, hv_ne_b2, hv2_v⟩
        ⟨(hnw b₂.2).symm, (hnw a₂.2).symm⟩ hb22_v)
      a₁.2 v.2 hwv.symm (congrArg Subtype.val hza1 ▸ hwz) b₂.2 hadj2b.symm hadj12.symm hmax.free
  · by_cases hza2 : z' = a₂
    · exact not_theta133_free_of_paths a₁.1 a₂.1 v.1 w uStar b₂.1
        (nodup6 ⟨ha12_v, hv1_v.symm, hnw a₁.2, a₁.2.ne.symm, hb21_v.symm⟩
          ⟨hv2_v.symm, hnw a₂.2, a₂.2.ne.symm, hb22_v.symm⟩ ⟨hnw v.2, v.2.ne.symm, hv_ne_b2⟩
          ⟨hw_ext.1, (hnw b₂.2).symm⟩ b₂.2.ne)
        hadj12 h1v hwv.symm (congrArg Subtype.val hza2 ▸ hwz) a₁.2.symm b₂.2 hadj2b.symm hmax.free
    · have hz1_v : z ≠ a₁.1 := fun h ↦ hza1 (Subtype.ext h)
      have hz2_v : z ≠ a₂.1 := fun h ↦ hza2 (Subtype.ext h)
      rcases hclass z' hza1 hza2 with h1z | h2z
      · exact not_theta133_free_of_paths uStar z v.1 w a₂.1 a₁.1
          (nodup6 ⟨hzU.ne, v.2.ne, hw_ext.1.symm, a₂.2.ne, a₁.2.ne⟩
            ⟨hzv, hnw hzU, hz2_v, hz1_v⟩ ⟨hnw v.2, hv2_v, hv1_v⟩
            ⟨(hnw a₂.2).symm, (hnw a₁.2).symm⟩ ha12_v.symm)
          hzU v.2 hwv.symm hwz a₂.2 hadj12.symm h1z hmax.free
      · exact not_theta133_free_of_paths uStar v.1 z w a₂.1 a₁.1
          (nodup6 ⟨v.2.ne, hzU.ne, hw_ext.1.symm, a₂.2.ne, a₁.2.ne⟩
            ⟨Ne.symm hzv, hnw v.2, hv2_v, hv1_v⟩ ⟨hnw hzU, hz2_v, hz1_v⟩
            ⟨(hnw a₂.2).symm, (hnw a₁.2).symm⟩ ha12_v.symm)
          v.2 hzU hwz.symm hwv a₂.2 hadj12.symm h1v hmax.free

/-- Eliminating `diam(G[U]) = 3`: in any extremal graph for `m ≥ 43`,
`(induceU G uStar).diam ≤ 2`. -/
theorem extremal_neighbor_diam_le_two {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar) :
    (induceU G uStar).diam ≤ 2 := by
  classical
  obtain ⟨hTree, _, heW0, _, hdiam3⟩ :=
    extremal_neighbor_isTree_and_empty_isolated hm hmax hbound hx_pos hx_eig hx_ext
  by_contra hgt; have hdiam_eq : (induceU G uStar).diam = 3 := by omega
  have : Nonempty (G.neighborSet uStar) := hTree.connected.nonempty
  obtain ⟨a, b, hab⟩ := (induceU G uStar).exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := hTree.connected.exists_path_of_dist a b
  have hp3 : p.length = 3 := hlen.trans (hab.trans hdiam_eq)
  let v₀ := p.getVert 0; let u₁ := p.getVert 1; let u₂ := p.getVert 2; let v₃ := p.getVert 3
  have hnd_get (i j : ℕ) (hi : i ≤ 3 := by omega) (hj : j ≤ 3 := by omega)
      (hij : i ≠ j := by decide) : p.getVert i ≠ p.getVert j :=
    fun heq ↦ hij (hp.support_nodup.getElem_inj_iff.mp (Option.some.inj (by
      rw [← Walk.getVert_eq_support_getElem p (by omega),
        ← Walk.getVert_eq_support_getElem p (by omega), heq])))
  have hnd : [v₀, u₁, u₂, v₃].Nodup := nodup4 (hnd_get 0 1) (hnd_get 0 2) (hnd_get 0 3)
    (hnd_get 1 2) (hnd_get 1 3) (hnd_get 2 3)
  have h01 : (induceU G uStar).Adj v₀ u₁ := p.adj_getVert_succ (by omega)
  have h12 : (induceU G uStar).Adj u₁ u₂ := p.adj_getVert_succ (by omega)
  have h23 : (induceU G uStar).Adj u₂ v₃ := p.adj_getVert_succ (by omega)
  obtain ⟨hclass, hno_edge⟩ := path3_tree_classify hmax.free hTree hnd h01 h12 h23
  have ⟨⟨hv01, hv02, _⟩, ⟨hu12, hu13⟩, hu23⟩ :
      (v₀ ≠ u₁ ∧ v₀ ≠ u₂ ∧ v₀ ≠ v₃) ∧ (u₁ ≠ u₂ ∧ u₁ ≠ v₃) ∧ u₂ ≠ v₃ := by simp at hnd; tauto
  have hconn := hmax.connected (by omega) theta133_isBiconnected
  have hnb_12 : ∀ v : G.neighborSet uStar, ¬ (G.Adj u₁.1 v.1 ∧ G.Adj u₂.1 v.1) := fun v h ↦ by
    by_cases hv1 : v = u₁; · subst hv1; exact G.loopless.irrefl _ h.1
    by_cases hv2 : v = u₂; · subst hv2; exact G.loopless.irrefl _ h.2
    exact (hclass v hv1 hv2).2 h
  by_cases hW : extVerts G uStar = ∅
  · rcases le_total (x u₂.1) (x u₁.1) with hle | hle
    · exact contra_diam_three_empty_W G hmax hconn hx_pos hx_eig hW hu13.symm h23 hnb_12
        hno_edge hle
    · exact contra_diam_three_empty_W G hmax hconn hx_pos hx_eig hW hv02 h01.symm
        (fun v h ↦ hnb_12 v ⟨h.2, h.1⟩)
        (fun v w hv2 hv1 hw2 hw1 ↦ hno_edge v w hv1 hv2 hw1 hw2) hle
  · have hW_ne : (extVerts G uStar : Set V).Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    have hv3_na1 : ¬ G.Adj u₁.1 v₃.1 := fun h ↦ (hclass v₃ hu13.symm hu23.symm).2 ⟨h, h23⟩
    have hv0_na2 : ¬ G.Adj u₂.1 v₀.1 := fun h ↦ (hclass v₀ hv01 hv02).2 ⟨h01.symm, h⟩
    have hW_nb : ∀ w ∈ extVerts G uStar, G.neighborFinset w = {u₁.1, u₂.1} := fun w hw ↦ by
      have hw_ext := (mem_extVerts_iff G uStar w).mp hw
      have hdeg_w : 2 ≤ G.degree w := hmax.two_le_degree_of_not_adj_extremal (by omega)
        theta133_isBiconnected hx_pos hx_eig hx_ext hw_ext.1 hw_ext.2
      have hsub : G.neighborFinset w ⊆ {u₁.1, u₂.1} := fun z hz ↦ by
        have hzU : G.Adj uStar z := (G.mem_neighborFinset uStar z).mp
          (neighborFinset_subset_of_heW0 heW0 hw hz)
        have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hz
        let z' : G.neighborSet uStar := ⟨z, hzU⟩
        by_contra hz_not; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
        have hz1 : z' ≠ u₁ := fun h ↦ hz_not.1 (congrArg Subtype.val h)
        have hz2 : z' ≠ u₂ := fun h ↦ hz_not.2 (congrArg Subtype.val h)
        rcases (hclass z' hz1 hz2).1 with h1z | h2z
        · exact no_adj_L_of_mem_extVerts hm hmax hx_pos hx_eig hx_ext heW0 hu12 hu13.symm
            hu23.symm h12 h23 hv3_na1 (fun v hv1 hv2 ↦ (hclass v hv1 hv2).1) hw hz1 hz2 h1z hwz
        · exact no_adj_L_of_mem_extVerts hm hmax hx_pos hx_eig hx_ext heW0 hu12.symm hv02
            hv01 h12.symm h01.symm hv0_na2 (fun v hv2 hv1 ↦ (hclass v hv1 hv2).1.symm)
            hw hz2 hz1 h2z hwz
      exact Finset.eq_of_subset_of_card_le hsub (by
        rw [G.card_neighborFinset_eq_degree, Finset.card_pair (fun h ↦ hu12 (Subtype.ext h))]
        exact hdeg_w)
    let G'' := G.rotateEdges uStar u₂.1 (extVerts G uStar : Set V)
    have hS_sub : (extVerts G uStar : Set V) ⊆
        G.neighborSet u₂.1 \ insert uStar (G.neighborSet uStar) := fun w hw ↦ by
      have hw_coe := Finset.mem_coe.mp hw
      have h2w : G.Adj u₂.1 w :=
        ((G.mem_neighborFinset w u₂.1).mp (hW_nb w hw_coe ▸ by simp)).symm
      exact ⟨h2w, by simpa [Set.mem_insert_iff, mem_neighborSet] using
        (mem_extVerts_iff G uStar w).mp hw_coe⟩
    have hlt := lem_wu_xiao_2005 hconn hx_pos hx_eig (hx_ext u₂.1) hS_sub hW_ne
    have hG''_iso := rotateEdges_hasNoIsolatedVertices G hmax.hasNoIsolatedVertices uStar u₂.1
      (extVerts G uStar : Set V) ⟨u₁.1, h12.symm, Or.inl fun h ↦
        ((mem_extVerts_iff G uStar u₁.1).mp (Finset.mem_coe.mp h)).2 u₁.2⟩
    let S : Finset V := {uStar, u₁.1, u₂.1}
    have hnot_W_L : ∀ {a b : V}, a ∉ S → b ∉ S → G.Adj a b → False := fun {a b} haS hbS habG ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at haS hbS
      have hmemW {w z : V} (hw1 : w ≠ uStar) (hw2 : ¬ G.Adj uStar w)
          (hz1 : z ≠ u₁.1) (hz2 : z ≠ u₂.1) (hwz : G.Adj w z) : False := by
        have hm := hW_nb w ((mem_extVerts_iff G uStar w).mpr ⟨hw1, hw2⟩) ▸
          (G.mem_neighborFinset w z).mpr hwz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 <;> [exact hz1 h1; exact hz2 h2]
      by_cases haU : G.Adj uStar a
      · by_cases hbU : G.Adj uStar b
        · exact hno_edge ⟨a, haU⟩ ⟨b, hbU⟩ (fun h ↦ haS.2.1 (congrArg Subtype.val h))
            (fun h ↦ haS.2.2 (congrArg Subtype.val h)) (fun h ↦ hbS.2.1 (congrArg Subtype.val h))
            (fun h ↦ hbS.2.2 (congrArg Subtype.val h)) habG
        · exact hmemW hbS.1 hbU haS.2.1 haS.2.2 habG.symm
      · exact hmemW haS.1 haU hbS.2.1 hbS.2.2 habG
    have hG''_cov : ∀ a b : V, G''.Adj a b → a ∈ S ∨ b ∈ S := fun a b hab ↦ by
      rw [rotateEdges_adj] at hab
      rcases hab with ⟨habG, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · by_cases haS : a ∈ S; · exact .inl haS
        by_cases hbS : b ∈ S; · exact .inr hbS
        exact False.elim (hnot_W_L haS hbS habG)
      exacts [.inl (by simp [S]), .inr (by simp [S])]
    have hG''_deg : ∀ v : V, v ∉ S → G''.degree v ≤ 2 := fun v hvS ↦ by
      have hvS' := hvS; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hvS'
      by_cases hvU : G.Adj uStar v
      · have hsub : G''.neighborFinset v ⊆ {uStar, if G.Adj u₁.1 v then u₁.1 else u₂.1} := by
          intro z hz; have hvz : G''.Adj v z := (G''.mem_neighborFinset v z).mp hz
          rw [rotateEdges_adj] at hvz
          rcases hvz with ⟨hvzG, _⟩ | ⟨hvu, _⟩ | ⟨hvu, hvW, _⟩
          · by_cases hzu : z = uStar; · simp [hzu]
            by_cases hzu1 : z = u₁.1; · simp [hzu1, hzu1 ▸ hvzG.symm]
            by_cases hzu2 : z = u₂.1
            · have h2v : G.Adj u₂.1 v := hzu2 ▸ hvzG.symm
              have hna1 : ¬ G.Adj u₁.1 v := fun h1v ↦ (hclass ⟨v, hvU⟩
                (fun h ↦ hvS'.2.1 (congrArg Subtype.val h))
                (fun h ↦ hvS'.2.2 (congrArg Subtype.val h))).2 ⟨h1v, h2v⟩
              simp [hzu2, hna1]
            · exact False.elim (hnot_W_L hvS (by simp [S, hzu, hzu1, hzu2]) hvzG)
          · exact False.elim (hvS'.1 hvu)
          · exact False.elim (((mem_extVerts_iff G uStar v).mp (Finset.mem_coe.mp hvW)).2 hvU)
        rw [← G''.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have hvW : v ∈ extVerts G uStar := (mem_extVerts_iff G uStar v).mpr ⟨hvS'.1, hvU⟩
        have hsub : G''.neighborFinset v ⊆ {uStar, u₁.1} := fun z hz ↦ by
          have hvz : G''.Adj v z := (G''.mem_neighborFinset v z).mp hz
          rw [rotateEdges_adj] at hvz
          rcases hvz with ⟨hvzG, hnot⟩ | ⟨hvu, _⟩ | ⟨hzu, _⟩
          · have hz_mem := hW_nb v hvW ▸ (G.mem_neighborFinset v z).mpr hvzG
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
            rcases hz_mem with rfl | rfl
            · simp
            · exact False.elim (hnot (.inr ⟨rfl, hvW, hvzG.symm, hvS'.1, hvU⟩))
          · exact False.elim (hvS'.1 hvu)
          · simp [hzu]
        rw [← G''.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hG''_free := theta133_free_of_vertexCover_card_le_three_of_degree_le_two S
      Finset.card_le_three hG''_cov hG''_deg
    exact absurd (hlt.1.trans_le (hmax.adjSpectralRadius_le G'' hG''_iso hG''_free
      (hlt.2.trans hmax.card_edgeFinset))) (lt_irrefl _)

/-! ### 4. Star Structure of $G^\ast[U]$, $W = \emptyset$, and Book Graph Isomorphism -/

private lemma exists_star_center_of_isTree_diam_le_two {α : Type*} [Fintype α]
    {T : SimpleGraph α} (hTree : T.IsTree) (h2 : 2 ≤ Fintype.card α) (hdiam : T.diam ≤ 2) :
    ∃ u₀ : α, (∀ v : α, v ≠ u₀ → T.Adj u₀ v) ∧
      (∀ v w : α, v ≠ u₀ → w ≠ u₀ → ¬ T.Adj v w) := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₁, hv₁⟩ := hTree.exists_vert_degree_one_of_nontrivial
  obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp (T.card_neighborFinset_eq_degree v₁ ▸ hv₁)
  have hu₀_adj : T.Adj v₁ u₀ :=
    (T.mem_neighborFinset v₁ u₀).mp (hu₀_eq ▸ Finset.mem_singleton_self u₀)
  have hed : T.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hTree.connected
  have hadj_all : ∀ v : α, v ≠ u₀ → T.Adj u₀ v := fun v hv ↦ by
    by_cases hvv1 : v = v₁
    · exact hvv1 ▸ hu₀_adj.symm
    · have hdist : T.dist v₁ v ≤ 2 := (T.dist_le_diam hed).trans hdiam
      obtain ⟨p, _, hlen⟩ := hTree.connected.exists_path_of_dist v₁ v
      cases p with
      | nil => exact absurd rfl hvv1
      | @cons _ y _ hv1y q =>
        have hy : y = u₀ :=
          Finset.mem_singleton.mp (hu₀_eq ▸ (T.mem_neighborFinset v₁ y).mpr hv1y)
        subst hy
        cases q with
        | nil => exact absurd rfl hv
        | @cons _ z _ hyz q' =>
          simp only [Walk.length_cons] at hlen
          exact Walk.eq_of_length_eq_zero (p := q') (by omega) ▸ hyz
  refine ⟨u₀, hadj_all, fun v w hv hw hvw ↦ ?_⟩
  refine hTree.isAcyclic (.cons (hadj_all v hv) (.cons hvw (.cons (hadj_all w hw).symm .nil))) ?_
  rw [Walk.isCycle_def]
  have hne : v ≠ w := hvw.ne
  refine ⟨?_, by rintro ⟨⟩, ?_⟩
  · simp only [Walk.isTrail_def, Walk.edges_cons, Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, Sym2.eq_iff]; tauto
  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]; tauto

/-- For `m ≥ 43`, any extremal graph `G` in `𝒢(m, theta133)` with
`(1 + √(4m - 3)) / 2 ≤ λ(G)` has `W = ∅`, odd `m`, `G ≃g bookGraph ((m - 1) / 2)`, and
`λ(G) = (1 + √(4m - 3)) / 2`. -/
theorem extremal_iso_bookGraph {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar) :
    extVerts G uStar = ∅ ∧ Odd m ∧ Nonempty (G ≃g SimpleGraph.bookGraph ((m - 1) / 2)) ∧
      G.adjSpectralRadius = (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 := by
  classical
  obtain ⟨hTree, _, heW0, hU2, _⟩ :=
    extremal_neighbor_isTree_and_empty_isolated hm hmax hbound hx_pos hx_eig hx_ext
  have hdiam2 := extremal_neighbor_diam_le_two hm hmax hbound hx_pos hx_eig hx_ext
  have hU_fintype : 2 ≤ Fintype.card (G.neighborSet uStar) := by rwa [card_neighborSet_eq]
  obtain ⟨u₀, hu₀_adj, hL_indep⟩ :=
    exists_star_center_of_isTree_diam_le_two hTree hU_fintype hdiam2
  let L : Finset V := (G.neighborFinset uStar).erase u₀.1
  have hu₀_mem : u₀.1 ∈ G.neighborFinset uStar := (G.mem_neighborFinset uStar u₀.1).mpr u₀.2
  have hL_mem : ∀ v ∈ L, G.Adj uStar v ∧ v ≠ u₀.1 ∧ G.Adj u₀.1 v := fun v hv ↦ by
    obtain ⟨hv_ne, hvU⟩ := Finset.mem_erase.mp hv
    have hvU' := (G.mem_neighborFinset uStar v).mp hvU
    exact ⟨hvU', hv_ne, hu₀_adj ⟨v, hvU'⟩ (fun h ↦ hv_ne (congrArg Subtype.val h))⟩
  have hL_indep_v : ∀ a ∈ L, ∀ b ∈ L, ¬ G.Adj a b := fun a ha b hb ↦ by
    obtain ⟨haU, ha0, _⟩ := hL_mem a ha; obtain ⟨hbU, hb0, _⟩ := hL_mem b hb
    exact hL_indep ⟨a, haU⟩ ⟨b, hbU⟩ (fun h ↦ ha0 (congrArg Subtype.val h))
      (fun h ↦ hb0 (congrArg Subtype.val h))
  have hU_part : G.neighborFinset uStar = insert u₀.1 L := (Finset.insert_erase hu₀_mem).symm
  let Wu0 : Finset V := (extVerts G uStar).filter (G.Adj u₀.1)
  have hnb_u0 : G.neighborFinset u₀.1 = insert uStar (L ∪ Wu0) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, mem_neighborFinset,
      mem_extVerts_iff, Wu0]
    constructor
    · intro huz; by_cases hzu : z = uStar; · exact .inl hzu
      by_cases hzU : G.Adj uStar z
      · have hz0 : z ≠ u₀.1 := fun h ↦ G.loopless.irrefl u₀.1 (h ▸ huz)
        exact .inr (.inl (Finset.mem_erase.mpr ⟨hz0, (G.mem_neighborFinset uStar z).mpr hzU⟩))
      · exact .inr (.inr ⟨⟨hzu, hzU⟩, huz⟩)
    · rintro (rfl | hzL | ⟨_, huz⟩); exacts [u₀.2.symm, (hL_mem z hzL).2.2, huz]
  have hdisj_LW : Disjoint L Wu0 := Finset.disjoint_left.mpr fun z hzL hzW ↦
    ((mem_extVerts_iff G uStar z).mp (Finset.mem_filter.mp hzW).1).2 (hL_mem z hzL).1
  have huStar_not : uStar ∉ L ∪ Wu0 := fun h ↦
    (Finset.mem_union.mp h).elim (fun hL ↦ (hL_mem _ hL).1.ne rfl)
      fun hW ↦ ((mem_extVerts_iff _ _ _).mp (Finset.mem_filter.mp hW).1).1 rfl
  have heig_u0 : G.adjSpectralRadius * x u₀.1 = x uStar + ∑ v ∈ L, x v + ∑ w ∈ Wu0, x w := by
    rw [eig_eq_sum_neighborFinset hx_eig u₀.1, hnb_u0, Finset.sum_insert huStar_not,
      Finset.sum_union hdisj_LW]; ring
  have heig_uStar : G.adjSpectralRadius * x uStar = x u₀.1 + ∑ v ∈ L, x v := by
    rw [eig_eq_sum_neighborFinset hx_eig uStar, hU_part,
      Finset.sum_insert (Finset.notMem_erase _ _)]
  have heig_diff : (G.adjSpectralRadius + 1) * (x u₀.1 - x uStar) = ∑ w ∈ Wu0, x w := by linarith
  have hlam : (7 : ℝ) ≤ G.adjSpectralRadius := (seven_le_extremal_bound hm).trans hbound
  have hWu0_empty : Wu0 = ∅ := by
    have h0 : ∑ w ∈ Wu0, x w = 0 := le_antisymm
      (heig_diff ▸ mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (hx_ext u₀.1)))
      (Finset.sum_nonneg fun w _ ↦ (hx_pos w).le)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ (hx_pos w).le] at h0
    exact Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ (hx_pos w).ne' (h0 w hw)
  have hxu0_eq : x u₀.1 = x uStar := by
    have h0 : (G.adjSpectralRadius + 1) * (x u₀.1 - x uStar) = 0 := by
      rw [heig_diff, hWu0_empty, Finset.sum_empty]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by linarith))
  have hna_u0_W : ∀ w ∈ extVerts G uStar, ¬ G.Adj u₀.1 w := fun w hw h ↦
    Finset.notMem_empty w (hWu0_empty ▸ Finset.mem_filter.mpr ⟨hw, h⟩)
  have hW_sub_L : ∀ w ∈ extVerts G uStar, G.neighborFinset w ⊆ L := fun w hw z hz ↦ by
    have hzU := neighborFinset_subset_of_heW0 heW0 hw hz
    rw [hU_part, Finset.mem_insert] at hzU
    rcases hzU with rfl | hzL
    · exact False.elim (hna_u0_W w hw ((G.mem_neighborFinset w u₀.1).mp hz).symm)
    · exact hzL
  have hW_empty : extVerts G uStar = ∅ := by
    by_contra hW_ne; obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hW_ne
    have hdeg_W : ∀ w ∈ extVerts G uStar, 2 ≤ G.degree w := fun w hw ↦ by
      have hw_ext := (mem_extVerts_iff G uStar w).mp hw
      exact hmax.two_le_degree_of_not_adj_extremal (by omega) theta133_isBiconnected
        hx_pos hx_eig hx_ext hw_ext.1 hw_ext.2
    obtain ⟨u₁, hu1m, u₂, hu2m, hu12⟩ := Finset.one_lt_card.mp
      (G.card_neighborFinset_eq_degree w₀ ▸ hdeg_W w₀ hw₀)
    have hu1L : u₁ ∈ L := hW_sub_L w₀ hw₀ hu1m; have hu2L : u₂ ∈ L := hW_sub_L w₀ hw₀ hu2m
    have hL_le2 : L.card ≤ 2 := by
      by_contra hL3
      obtain ⟨u₃, hu3m⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2L⟩),
          Finset.card_erase_of_mem hu1L]; omega : 0 < ((L.erase u₁).erase u₂).card)
      obtain ⟨hu32, hu3_er⟩ := Finset.mem_erase.mp hu3m
      obtain ⟨hu31, hu3L⟩ := Finset.mem_erase.mp hu3_er
      obtain ⟨hu1U, hu10, _⟩ := hL_mem u₁ hu1L; obtain ⟨hu2U, hu20, h02⟩ := hL_mem u₂ hu2L
      obtain ⟨hu3U, hu30, h03⟩ := hL_mem u₃ hu3L
      have hw₀_ext := (mem_extVerts_iff G uStar w₀).mp hw₀
      exact not_theta133_free_of_paths uStar u₂ u₁ w₀ u₃ u₀.1
        (nodup6 ⟨hu2U.ne, hu1U.ne, hw₀_ext.1.symm, hu3U.ne, u₀.2.ne⟩
          ⟨hu12.symm, fun h ↦ hw₀_ext.2 (h ▸ hu2U), hu32.symm, hu20⟩
          ⟨fun h ↦ hw₀_ext.2 (h ▸ hu1U), hu31.symm, hu10⟩
          ⟨fun h ↦ hw₀_ext.2 (h ▸ hu3U), fun h ↦ hw₀_ext.2 (h ▸ u₀.2)⟩ hu30)
        hu2U hu1U ((G.mem_neighborFinset w₀ u₁).mp hu1m).symm
        ((G.mem_neighborFinset w₀ u₂).mp hu2m) hu3U h03.symm h02 hmax.free
    have hL_eq : L = {u₁, u₂} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hu1L (Finset.singleton_subset_iff.mpr hu2L))
      (by rw [Finset.card_pair hu12]; exact hL_le2)).symm
    have hW_nb_eq : ∀ w ∈ extVerts G uStar, G.neighborFinset w = {u₁, u₂} := fun w hw ↦
      Finset.eq_of_subset_of_card_le (hL_eq ▸ hW_sub_L w hw)
        (by rw [Finset.card_pair hu12, G.card_neighborFinset_eq_degree]; exact hdeg_W w hw)
    have heig_u12 : ∀ u ∈ ({u₁, u₂} : Set V), G.adjSpectralRadius * x u =
        x uStar + x u₀.1 + ∑ w ∈ extVerts G uStar, x w := fun u hu ↦ by
      have huL : u ∈ L := by rcases hu with rfl | rfl <;> assumption
      have hnb : G.neighborFinset u = insert uStar (insert u₀.1 (extVerts G uStar)) := by
        ext z; simp only [Finset.mem_insert, mem_neighborFinset]; constructor
        · intro huz; by_cases hzu : z = uStar; · exact .inl hzu
          by_cases hzU : G.Adj uStar z
          · rcases Finset.mem_insert.mp (hU_part ▸ (G.mem_neighborFinset uStar z).mpr hzU) with
              rfl | hzL
            · exact .inr (.inl rfl)
            · exact False.elim (hL_indep_v u huL z hzL huz)
          · exact .inr (.inr ((mem_extVerts_iff G uStar z).mpr ⟨hzu, hzU⟩))
        · rintro (rfl | rfl | hzW)
          · exact (hL_mem u huL).1.symm
          · exact (hL_mem u huL).2.2.symm
          · exact ((G.mem_neighborFinset z u).mp (hW_nb_eq z hzW ▸
              (by rcases hu with rfl | rfl <;> simp : u ∈ ({u₁, u₂} : Finset V)))).symm
      have hu_not1 : u₀.1 ∉ extVerts G uStar :=
        fun h ↦ ((mem_extVerts_iff G uStar u₀.1).mp h).2 u₀.2
      have hu_not2 : uStar ∉ insert u₀.1 (extVerts G uStar) := fun h ↦
        (Finset.mem_insert.mp h).elim (fun h1 ↦ u₀.2.ne h1)
          fun h2 ↦ ((mem_extVerts_iff G uStar uStar).mp h2).1 rfl
      rw [eig_eq_sum_neighborFinset hx_eig u, hnb, Finset.sum_insert hu_not2,
        Finset.sum_insert hu_not1]; ring
    have hxu12 : x u₁ = x u₂ := mul_left_cancel₀ (by linarith : G.adjSpectralRadius ≠ 0)
      ((heig_u12 u₁ (.inl rfl)).trans (heig_u12 u₂ (.inr rfl)).symm)
    have heig_top : G.adjSpectralRadius * x uStar = x uStar + 2 * x u₁ := by
      rw [heig_uStar, hL_eq, Finset.sum_pair hu12, hxu0_eq, hxu12]; ring
    have : G.adjSpectralRadius ≤ 3 := by nlinarith [hx_pos uStar, hx_ext u₁]
    linarith
  let r := L.card; let eL : L ≃ Fin r := L.equivFin
  have hpart_V : ∀ v : V, v = uStar ∨ v = u₀.1 ∨ v ∈ L := fun v ↦ by
    by_cases hvu : v = uStar; · exact .inl hvu
    by_cases hvU : G.Adj uStar v
    · exact .inr (Finset.mem_insert.mp (hU_part ▸ (G.mem_neighborFinset uStar v).mpr hvU))
    · exact False.elim (Finset.notMem_empty v
        (hW_empty ▸ (mem_extVerts_iff G uStar v).mpr ⟨hvu, hvU⟩))
  let toFun : V → Fin 2 ⊕ Fin r := fun v ↦ if v = uStar then .inl 0 else if v = u₀.1 then .inl 1
    else if hv : v ∈ L then .inr (eL ⟨v, hv⟩) else .inl 0
  let invFun : Fin 2 ⊕ Fin r → V
    | .inl 0 => uStar
    | .inl 1 => u₀.1
    | .inr i => (eL.symm i).1
  have hto_uStar : toFun uStar = .inl 0 := by simp [toFun]
  have hto_u0 : toFun u₀.1 = .inl 1 := by simp [toFun, u₀.2.ne.symm]
  have hto_L : ∀ {v : V} (hv : v ∈ L), toFun v = .inr (eL ⟨v, hv⟩) := fun hv ↦ by
    simp [toFun, (hL_mem _ hv).1.ne.symm, (hL_mem _ hv).2.1, hv]
  let eqv : V ≃ Fin 2 ⊕ Fin r :=
    { toFun := toFun, invFun := invFun
      left_inv := fun v ↦ by rcases hpart_V v with rfl | rfl | hvL <;>
        [simp [hto_uStar, invFun]; simp [hto_u0, invFun]; simp [hto_L hvL, invFun]]
      right_inv := fun s ↦ by
        rcases s with i | j
        · fin_cases i <;> [exact hto_uStar; exact hto_u0]
        · simp [invFun, hto_L (eL.symm j).2] }
  let iso : G ≃g SimpleGraph.bookGraph r :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ by
        change (SimpleGraph.bookGraph r).Adj (toFun a) (toFun b) ↔ G.Adj a b
        have hu0_adj_G : G.Adj uStar u₀.1 := u₀.2
        rcases hpart_V a with ha | ha | haL <;> rcases hpart_V b with hb | hb | hbL
        · simp [ha, hb, hto_uStar]
        · simpa [ha, hb, hto_uStar, hto_u0] using hu0_adj_G
        · simp [ha, hto_uStar, hto_L hbL, (hL_mem b hbL).1]
        · simpa [ha, hb, hto_u0, hto_uStar] using hu0_adj_G.symm
        · simp [ha, hb, hto_u0]
        · simp [ha, hto_u0, hto_L hbL, (hL_mem b hbL).2.2]
        · simp [hb, hto_L haL, hto_uStar, (hL_mem a haL).1.symm]
        · simp [hb, hto_L haL, hto_u0, (hL_mem a haL).2.2.symm]
        · simp [hto_L haL, hto_L hbL, hL_indep_v a haL b hbL] }
  have hm_eq : 1 + 2 * r = m := by
    rw [← SimpleGraph.card_edgeFinset_bookGraph r, ← iso.card_edgeFinset_eq, hmax.card_edgeFinset]
  have hodd : Odd m := ⟨r, by omega⟩; have hr_eq : r = (m - 1) / 2 := by omega
  have hrho : G.adjSpectralRadius = (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 := by
    rw [iso.adjSpectralRadius_eq,
      adjSpectralRadius_bookGraph_of_card_edges (k := r) (m := m) (by omega)]
  refine ⟨hW_empty, hodd, ⟨hr_eq ▸ iso⟩, hrho⟩

/-! ### 5. Main Theorem and Concrete Witnesses -/

private theorem upper_bound_of_free {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hiso : G.HasNoIsolatedVertices)
    (hfree : theta133.Free G) (hcard : G.edgeFinset.card = m) :
    G.adjSpectralRadius ≤ (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨n, G', _, hmax', hle'⟩ := exists_isMaxSpectralRadiusIn_of_witness hiso hfree hcard
  have hbound' : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G'.adjSpectralRadius := hgt.le.trans hle'
  obtain ⟨x, uStar, hx_pos, _, hx_eig, hx_ext⟩ :=
    exists_extremal_vertex_of_connected (hmax'.connected (by omega) theta133_isBiconnected)
  obtain ⟨_, _, _, heq'⟩ := extremal_iso_bookGraph hm hmax' hbound' hx_pos hx_eig hx_ext
  linarith

/-- Main extremal spectral theorem for $\theta_{1,3,3}$-free graphs of size `m ≥ 43`:
if `G ∈ 𝒢(m, θ_{1,3,3})`, then `λ(G) ≤ (1 + √(4m - 3)) / 2`, with equality if and only if
`m` is odd and `G` is isomorphic to `SimpleGraph.bookGraph ((m - 1) / 2)`. -/
theorem main_theorem {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hiso : G.HasNoIsolatedVertices)
    (hfree : theta133.Free G) (hcard : G.edgeFinset.card = m) :
    G.adjSpectralRadius ≤ (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ∧
      (G.adjSpectralRadius = (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ↔
        Odd m ∧ Nonempty (G ≃g SimpleGraph.bookGraph ((m - 1) / 2))) := by
  refine ⟨upper_bound_of_free hm G hiso hfree hcard, ⟨fun heq ↦ ?_, fun ⟨hodd, ⟨iso⟩⟩ ↦ ?_⟩⟩
  · have hmax : IsMaxSpectralRadiusIn m theta133 G :=
      ⟨hiso, hfree, hcard, fun _ H _ hH_iso hH_free hH_card ↦
        (upper_bound_of_free hm H hH_iso hH_free hH_card).trans_eq heq.symm⟩
    obtain ⟨x, uStar, hx_pos, _, hx_eig, hx_ext⟩ :=
      exists_extremal_vertex_of_connected (hmax.connected (by omega) theta133_isBiconnected)
    obtain ⟨_, hodd, hiso_book, _⟩ :=
      extremal_iso_bookGraph hm hmax heq.symm.le hx_pos hx_eig hx_ext
    exact ⟨hodd, hiso_book⟩
  · obtain ⟨r, rfl⟩ := hodd
    have hr : (2 * r + 1 - 1) / 2 = r := by omega
    rw [iso.adjSpectralRadius_eq, hr]; exact adjSpectralRadius_bookGraph_of_card_edges (by ring)

/-- Strict inequality for even `m ≥ 43`: every `G ∈ 𝒢(m, θ_{1,3,3})` satisfies
`λ(G) < (1 + √(4m - 3)) / 2`. -/
theorem main_theorem_strict_even {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    (heven : Even m) (G : SimpleGraph V) [DecidableRel G.Adj] (hiso : G.HasNoIsolatedVertices)
    (hfree : theta133.Free G) (hcard : G.edgeFinset.card = m) :
    G.adjSpectralRadius < (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 := by
  obtain ⟨hle, heq_iff⟩ := main_theorem hm G hiso hfree hcard
  exact lt_of_le_of_ne hle fun heq ↦ (Nat.not_odd_iff_even.mpr heven) (heq_iff.mp heq).1

/-- Boundary extremal witness at `m = 43`: `SimpleGraph.bookGraph 21` belongs to
`𝒢(43, θ_{1,3,3})` and attains spectral radius `(1 + √(4 * 43 - 3)) / 2 = 7`. -/
theorem bookGraph_21_extremal_witness :
    (SimpleGraph.bookGraph 21).HasNoIsolatedVertices ∧
      theta133.Free (SimpleGraph.bookGraph 21) ∧
      (SimpleGraph.bookGraph 21).edgeFinset.card = 43 ∧
      (SimpleGraph.bookGraph 21).adjSpectralRadius = (1 + Real.sqrt (4 * (43 : ℝ) - 3)) / 2 ∧
      (SimpleGraph.bookGraph 21).adjSpectralRadius = 7 := by
  have hrad := adjSpectralRadius_bookGraph_of_card_edges (k := 21) (m := 43) (by decide)
  have h7 : (1 + Real.sqrt (4 * (43 : ℝ) - 3)) / 2 = 7 := by
    rw [show (4 : ℝ) * (43 : ℝ) - 3 = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨bookGraph_hasNoIsolatedVertices 21, theta133_free_bookGraph 21,
    SimpleGraph.card_edgeFinset_bookGraph 21, hrad, by simpa using hrad.trans h7⟩

/-- Odd extremal witness at `m = 45`: `SimpleGraph.bookGraph 22` belongs to
`𝒢(45, θ_{1,3,3})` and attains spectral radius `(1 + √(4 * 45 - 3)) / 2`. -/
theorem bookGraph_22_extremal_witness :
    (SimpleGraph.bookGraph 22).HasNoIsolatedVertices ∧
      theta133.Free (SimpleGraph.bookGraph 22) ∧
      (SimpleGraph.bookGraph 22).edgeFinset.card = 45 ∧
      (SimpleGraph.bookGraph 22).adjSpectralRadius = (1 + Real.sqrt (4 * (45 : ℝ) - 3)) / 2 :=
  ⟨bookGraph_hasNoIsolatedVertices 22, theta133_free_bookGraph 22,
    SimpleGraph.card_edgeFinset_bookGraph 22,
    adjSpectralRadius_bookGraph_of_card_edges (k := 22) (m := 45) (by decide)⟩

/-- Even strict-inequality witness at `m = 44`: the star `K_{1, 44}` (`starGraph (0 : Fin 45)`)
belongs to `𝒢(44, θ_{1,3,3})` and has spectral radius `√44 < (1 + √(4 * 44 - 3)) / 2`. -/
theorem starGraph_44_even_witness :
    (SimpleGraph.starGraph (0 : Fin 45)).HasNoIsolatedVertices ∧
      theta133.Free (SimpleGraph.starGraph (0 : Fin 45)) ∧
      (SimpleGraph.starGraph (0 : Fin 45)).edgeFinset.card = 44 ∧
      (SimpleGraph.starGraph (0 : Fin 45)).adjSpectralRadius = Real.sqrt 44 ∧
      (SimpleGraph.starGraph (0 : Fin 45)).adjSpectralRadius <
        (1 + Real.sqrt (4 * (44 : ℝ) - 3)) / 2 := by
  let G : SimpleGraph (Fin 45) := SimpleGraph.starGraph 0
  have hiso : G.HasNoIsolatedVertices := fun v ↦ by
    by_cases hv : v = 0
    · exact ⟨1, by simp [G, hv]⟩
    · exact ⟨0, by simp [G, hv]⟩
  have hfree : theta133.Free G := by
    refine theta133_free_of_vertexCover_card_le_two ({0} : Finset (Fin 45))
      (by simp) fun u v huv ↦ ?_
    rw [SimpleGraph.starGraph_adj] at huv
    rcases huv.2 with rfl | rfl <;> simp
  have hcard : G.edgeFinset.card = 44 := by
    have htree : G.edgeFinset.card + 1 = Fintype.card (Fin 45) := by
      convert (SimpleGraph.isTree_starGraph (0 : Fin 45)).card_edgeFinset
    rw [Fintype.card_fin] at htree
    omega
  have hcb : G.IsCompleteBipartite := by
    refine ⟨{0}, {0}ᶜ, ⟨0, rfl⟩, ⟨1, by decide⟩, disjoint_compl_right,
      Set.union_compl_self _, fun u v ↦ ?_⟩
    simp only [G, SimpleGraph.starGraph_adj, Set.mem_singleton_iff, Set.mem_compl_iff]
    rcases eq_or_ne u 0 with rfl | hu <;> rcases eq_or_ne v 0 with rfl | hv
    · simp
    · simp [hv, hv.symm]
    · simp [hu]
    · simp [hu, hv]
  have hsq : G.adjSpectralRadius ^ 2 = 44 := by
    rw [hcb.adjSpectralRadius_sq_eq_card_edgeFinset, hcard]; norm_num
  have hrad : G.adjSpectralRadius = Real.sqrt 44 := by
    rw [← Real.sqrt_sq G.adjSpectralRadius_nonneg, hsq]
  exact ⟨hiso, hfree, hcard, hrad, hrad ▸ sqrt_lt_extremal_bound (m := 44) (by decide)⟩

end

end Papers.arxiv_2410_07721
