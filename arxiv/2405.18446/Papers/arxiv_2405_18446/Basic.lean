module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Fedor Kuyanov, "Two lower bounds for maximum matching", arXiv:2405.18446,
   https://arxiv.org/abs/2405.18446. Original paper copyright (c) 2024 the author, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph

/-!
# Matching Degrees and Edge Counting for Maximum Matching Lower Bounds

Formalization of the definitions, Lemma 1, and Lemma 2 from Fedor Kuyanov, *Two lower bounds for
maximum matching*,
`arXiv:2405.18446` (`main.tex`).

Given a finite simple graph `G` and a matching `M : Finset (Sym2 V)` (with covered vertex set
`M_V = SimpleGraph.edgeMatchingVerts M`), we define the internal degree `matchingInDegree G M u`
and external degree `matchingOutDegree G M u` of a vertex `u`, prove all four estimates of the
degree lemma for edges of a maximum matching, and establish the exact edge-decomposition identity
expressing `|E(G)|` as a sum over the matching edges.

## Main declarations

* `Papers.arxiv_2405_18446.matchingInDegree`,
  `Papers.arxiv_2405_18446.matchingOutDegree`,
  `Papers.arxiv_2405_18446.matchingInDegree_add_matchingOutDegree_eq_degree`: internal and
  external neighbor counts relative to a matching.
* `Papers.arxiv_2405_18446.sym2PairSum`,
  `Papers.arxiv_2405_18446.matchingEdgeContribution`,
  `Papers.arxiv_2405_18446.sum_edgeMatchingVerts_eq_sum_matching`: canonical symmetric sums over
  unordered matching edges.
* `Papers.arxiv_2405_18446.degree_lemma_one`,
  `Papers.arxiv_2405_18446.degree_lemma_two`,
  `Papers.arxiv_2405_18446.degree_lemma_three`,
  `Papers.arxiv_2405_18446.degree_lemma_four`,
  `Papers.arxiv_2405_18446.degree_lemma`: all four parts of Lemma 1.
* `Papers.arxiv_2405_18446.inEdges`, `Papers.arxiv_2405_18446.outEdges`,
  `Papers.arxiv_2405_18446.two_mul_inEdges_card_eq`,
  `Papers.arxiv_2405_18446.outEdges_card_eq`,
  `Papers.arxiv_2405_18446.edge_lemma_nat`,
  `Papers.arxiv_2405_18446.edge_lemma`: Lemma 2.

## Source correspondence

* `main.tex`:
  - Definitions of `d_in(u)` and `d_out(u)` (`line 50`): `matchingInDegree`,
    `matchingOutDegree`.
  - Lemma 1 (`\label{degree-lemma}`, `lines 52-67`): `degree_lemma_one`, `degree_lemma_two`,
    `degree_lemma_three`, `degree_lemma_four`, `degree_lemma`.
  - Lemma 2 (`\label{edge-lemma}`, `lines 69-80`): `two_mul_inEdges_card_eq`,
    `outEdges_card_eq`, `edge_lemma_nat`, `edge_lemma`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_18446

open SimpleGraph Finset

/-! ### Symmetric Pair Sums and Internal / External Matching Degrees -/

section Sym2PairSum

variable {V : Type*}

/-- Symmetric sum of a vertex function over the two endpoints of an unordered pair `e : Sym2 V`. -/
def sym2PairSum {α : Type*} [AddCommMonoid α] (f : V → α) (e : Sym2 V) : α :=
  Sym2.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ e

/-- Definitional evaluation of `sym2PairSum` on `s(u, v)`. -/
@[simp, grind =]
lemma sym2PairSum_mk {α : Type*} [AddCommMonoid α] (f : V → α) (u v : V) :
    sym2PairSum f s(u, v) = f u + f v :=
  rfl

end Sym2PairSum

section MatchingSum

variable {V : Type*} [DecidableEq V]

/-- Summing any function over `edgeMatchingVerts M` equals summing `sym2PairSum f` over the edges
of the matching `M`. -/
theorem sum_edgeMatchingVerts_eq_sum_matching {α : Type*} [AddCommMonoid α]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (f : V → α) :
    ∑ u ∈ edgeMatchingVerts M, f u = ∑ e ∈ M, sym2PairSum f e := by
  rw [edgeMatchingVerts_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have hndiag : ¬ e.IsDiag := hM.not_isDiag he
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hndiag
    rw [Sym2.toFinset_mk_eq, Finset.sum_pair huv, sym2PairSum_mk]
  · intro e₁ he₁ e₂ he₂ hne
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      Set.disjoint_left.mp (hM.2 he₁ he₂ hne)
        (Sym2.mem_toFinset.mp hw₁) (Sym2.mem_toFinset.mp hw₂)

end MatchingSum

section MatchingDegrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of edges of `G` incident to `u` whose other endpoint lies inside the vertex set
`SimpleGraph.edgeMatchingVerts M` covered by `M` (`d_in(u)`). -/
def matchingInDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (u : V) : ℕ :=
  (G.neighborFinset u ∩ edgeMatchingVerts M).card

/-- Definitional expansion of `matchingInDegree`. -/
lemma matchingInDegree_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (u : V) :
    matchingInDegree G M u = (G.neighborFinset u ∩ edgeMatchingVerts M).card :=
  rfl

/-- Number of edges of `G` incident to `u` whose other endpoint lies outside the vertex set
`SimpleGraph.edgeMatchingVerts M` covered by `M` (`d_out(u)`). -/
def matchingOutDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (u : V) : ℕ :=
  (G.neighborFinset u \ edgeMatchingVerts M).card

/-- Definitional expansion of `matchingOutDegree`. -/
lemma matchingOutDegree_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (u : V) :
    matchingOutDegree G M u = (G.neighborFinset u \ edgeMatchingVerts M).card :=
  rfl

private lemma mem_neighborFinset_inter_edgeMatchingVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} {u w : V} :
    w ∈ G.neighborFinset u ∩ edgeMatchingVerts M ↔ G.Adj u w ∧ w ∈ edgeMatchingVerts M := by
  simp

private lemma mem_neighborFinset_sdiff_edgeMatchingVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} {u w : V} :
    w ∈ G.neighborFinset u \ edgeMatchingVerts M ↔ G.Adj u w ∧ w ∉ edgeMatchingVerts M := by
  simp

/-- The internal and external degrees of any vertex `u` sum to its graph degree `G.degree u`. -/
@[simp, grind =]
theorem matchingInDegree_add_matchingOutDegree_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (u : V) :
    matchingInDegree G M u + matchingOutDegree G M u = G.degree u := by
  rw [matchingInDegree_def, matchingOutDegree_def, ← G.card_neighborFinset_eq_degree u]
  exact Finset.card_inter_add_card_sdiff (G.neighborFinset u) (edgeMatchingVerts M)

/-- `matchingOutDegree G M u = 0` iff `u` has no neighbors outside `edgeMatchingVerts M`. -/
lemma matchingOutDegree_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (u : V) :
    matchingOutDegree G M u = 0 ↔
      ∀ w, G.Adj u w → w ∈ edgeMatchingVerts M := by
  rw [matchingOutDegree_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  simp [Finset.subset_iff]

/-- Edge summand `((d_in(u) + d_in(v)) / 2) + d_out(u) + d_out(v)` appearing in the edge-counting
identity over a matching. -/
noncomputable def matchingEdgeContribution (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (e : Sym2 V) : ℝ :=
  Sym2.lift
    ⟨fun u v ↦
      ((matchingInDegree G M u + matchingInDegree G M v : ℕ) : ℝ) / 2 +
        (matchingOutDegree G M u : ℝ) + (matchingOutDegree G M v : ℝ),
      fun u v ↦ by simp only [Nat.cast_add]; ring⟩
    e

/-- Evaluation of `matchingEdgeContribution` on `s(u, v)`. -/
@[simp, grind =]
lemma matchingEdgeContribution_mk (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (u v : V) :
    matchingEdgeContribution G M s(u, v) =
      ((matchingInDegree G M u + matchingInDegree G M v : ℕ) : ℝ) / 2 +
        (matchingOutDegree G M u : ℝ) + (matchingOutDegree G M v : ℝ) :=
  rfl

end MatchingDegrees

/-! ### Degree Lemma -/

section DegreeLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every vertex `u`, the sum of internal and external matching degrees is at most `Δ(G)`. -/
theorem degree_lemma_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (u : V) :
    matchingInDegree G M u + matchingOutDegree G M u ≤ G.maxDegree := by
  rw [matchingInDegree_add_matchingOutDegree_eq_degree]
  exact G.degree_le_maxDegree u

/-- For every matching `M` of cardinality `M.card` and every vertex `u`, `d_in(u) ≤ 2 * M.card`. -/
theorem degree_lemma_two_of_isMatchingSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) (u : V) :
    matchingInDegree G M u ≤ 2 * M.card := by
  rw [matchingInDegree_def]
  calc (G.neighborFinset u ∩ edgeMatchingVerts M).card
      ≤ (edgeMatchingVerts M).card := Finset.card_le_card Finset.inter_subset_right
    _ = 2 * M.card := hM.card_edgeMatchingVerts

/-- For a maximum matching `M` of size `k = G.maxMatchingSize` and every vertex `u`,
`d_in(u) ≤ 2 * k`. -/
theorem degree_lemma_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hcard : M.card = G.maxMatchingSize) (u : V) :
    matchingInDegree G M u ≤ 2 * G.maxMatchingSize := by
  simpa [hcard] using degree_lemma_two_of_isMatchingSet G hM u

/-- For every matching `M` and every vertex `u`, `d_out(u) ≤ |V| - 2 * M.card`. -/
theorem degree_lemma_three_of_isMatchingSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) (u : V) :
    matchingOutDegree G M u ≤ Fintype.card V - 2 * M.card := by
  rw [matchingOutDegree_def]
  have hsub : G.neighborFinset u \ edgeMatchingVerts M ⊆ Finset.univ \ edgeMatchingVerts M :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  calc (G.neighborFinset u \ edgeMatchingVerts M).card
      ≤ (Finset.univ \ edgeMatchingVerts M).card := Finset.card_le_card hsub
    _ = Fintype.card V - (edgeMatchingVerts M).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    _ = Fintype.card V - 2 * M.card := by rw [hM.card_edgeMatchingVerts]

/-- For a maximum matching `M` of size `k = G.maxMatchingSize` and every vertex `u`,
`d_out(u) ≤ |V| - 2 * k`. -/
theorem degree_lemma_three (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hcard : M.card = G.maxMatchingSize) (u : V) :
    matchingOutDegree G M u ≤ Fintype.card V - 2 * G.maxMatchingSize := by
  simpa [hcard] using degree_lemma_three_of_isMatchingSet G hM u

private lemma not_exists_distinct_outside_neighbors {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hcard : M.card = G.maxMatchingSize) {u v u' v' : V} (huv : s(u, v) ∈ M)
    (hu' : u' ∉ edgeMatchingVerts M) (hv' : v' ∉ edgeMatchingVerts M) (hne' : u' ≠ v')
    (hadj_u : G.Adj u u') (hadj_v : G.Adj v v') : False := by
  have huv_ne : u ≠ v := by
    intro h
    exact hM.not_isDiag huv (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
  have hu_cov : u ∈ edgeMatchingVerts M :=
    mem_edgeMatchingVerts_iff.mpr ⟨s(u, v), huv, Sym2.mem_mk_left u v⟩
  have hv_cov : v ∈ edgeMatchingVerts M :=
    mem_edgeMatchingVerts_iff.mpr ⟨s(u, v), huv, Sym2.mem_mk_right u v⟩
  have hun_v' : u ≠ v' := fun h ↦ hv' (h ▸ hu_cov)
  have hvn_u' : v ≠ u' := fun h ↦ hu' (h ▸ hv_cov)
  let M₀ := M.erase s(u, v)
  let M' := insert s(u, u') (insert s(v, v') M₀)
  have hM₀_disj_u : ∀ e ∈ M₀, u ∉ e := fun e heM₀ hue ↦ by
    have heM := Finset.mem_of_mem_erase heM₀
    have heq := hM.eq_of_mem heM huv hue (Sym2.mem_mk_left u v)
    exact (Finset.mem_erase.mp heM₀).1 heq
  have hM₀_disj_v : ∀ e ∈ M₀, v ∉ e := fun e heM₀ hve ↦ by
    have heM := Finset.mem_of_mem_erase heM₀
    have heq := hM.eq_of_mem heM huv hve (Sym2.mem_mk_right u v)
    exact (Finset.mem_erase.mp heM₀).1 heq
  have hM₀_disj_u' : ∀ e ∈ M₀, u' ∉ e := fun e heM₀ hu'e ↦
    hu' (mem_edgeMatchingVerts_iff.mpr ⟨e, Finset.mem_of_mem_erase heM₀, hu'e⟩)
  have hM₀_disj_v' : ∀ e ∈ M₀, v' ∉ e := fun e heM₀ hv'e ↦
    hv' (mem_edgeMatchingVerts_iff.mpr ⟨e, Finset.mem_of_mem_erase heM₀, hv'e⟩)
  have huu'_notMem_M₀ : s(u, u') ∉ M₀ := fun h ↦ hM₀_disj_u s(u, u') h (Sym2.mem_mk_left u u')
  have hvv'_notMem_M₀ : s(v, v') ∉ M₀ := fun h ↦ hM₀_disj_v s(v, v') h (Sym2.mem_mk_left v v')
  have huu'_ne_vv' : s(u, u') ≠ s(v, v') := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv_ne h1
    · exact hun_v' h1
  have hdisj_uu'_vv' : Disjoint (s(u, u') : Set V) (s(v, v') : Set V) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h2 | h2
    · exact huv_ne h2
    · exact hun_v' h2
    · exact hvn_u' h2.symm
    · exact hne' h2
  have hM' : G.IsMatchingSet (M' : Set (Sym2 V)) := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · have hmem : e = s(u, u') ∨ e = s(v, v') ∨ e ∈ M₀ := by
        simpa [M'] using Finset.mem_coe.mp he
      rcases hmem with rfl | rfl | heM₀
      · exact G.mem_edgeSet.mpr hadj_u
      · exact G.mem_edgeSet.mpr hadj_v
      · exact hM.1 (Finset.mem_of_mem_erase heM₀)
    · have hm1 : e₁ = s(u, u') ∨ e₁ = s(v, v') ∨ e₁ ∈ M₀ := by
        simpa [M'] using Finset.mem_coe.mp he₁
      have hm2 : e₂ = s(u, u') ∨ e₂ = s(v, v') ∨ e₂ ∈ M₀ := by
        simpa [M'] using Finset.mem_coe.mp he₂
      rcases hm1 with rfl | rfl | h1 <;> rcases hm2 with rfl | rfl | h2
      · exact (hne rfl).elim
      · exact hdisj_uu'_vv'
      · dsimp only
        rw [Set.disjoint_left]
        intro w hw1 hw2
        rcases Sym2.mem_iff.mp hw1 with rfl | rfl
        · exact hM₀_disj_u e₂ h2 hw2
        · exact hM₀_disj_u' e₂ h2 hw2
      · exact hdisj_uu'_vv'.symm
      · exact (hne rfl).elim
      · dsimp only
        rw [Set.disjoint_left]
        intro w hw1 hw2
        rcases Sym2.mem_iff.mp hw1 with rfl | rfl
        · exact hM₀_disj_v e₂ h2 hw2
        · exact hM₀_disj_v' e₂ h2 hw2
      · dsimp only
        rw [Set.disjoint_left]
        intro w hw1 hw2
        rcases Sym2.mem_iff.mp hw2 with rfl | rfl
        · exact hM₀_disj_u e₁ h1 hw1
        · exact hM₀_disj_u' e₁ h1 hw1
      · dsimp only
        rw [Set.disjoint_left]
        intro w hw1 hw2
        rcases Sym2.mem_iff.mp hw2 with rfl | rfl
        · exact hM₀_disj_v e₁ h1 hw1
        · exact hM₀_disj_v' e₁ h1 hw1
      · exact hM.2 (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2) hne
  have hM'_card : M'.card = M.card + 1 := by
    have hnot1 : s(u, u') ∉ insert s(v, v') M₀ := by
      simp [huu'_ne_vv', huu'_notMem_M₀]
    rw [show M' = insert s(u, u') (insert s(v, v') M₀) from rfl,
      Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hvv'_notMem_M₀,
      Finset.card_erase_of_mem huv]
    have hpos : 0 < M.card := Finset.card_pos.mpr ⟨s(u, v), huv⟩
    omega
  have hle : M'.card ≤ G.maxMatchingSize := hM'.card_le_maxMatchingSize
  omega

/-- For every edge `s(u, v)` of a maximum matching `M`, either `d_out(u) = d_out(v) = 1` or at
least one of `d_out(u)`, `d_out(v)` is zero. -/
theorem degree_lemma_four (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hcard : M.card = G.maxMatchingSize) {u v : V} (huv : s(u, v) ∈ M) :
    (matchingOutDegree G M u = 1 ∧ matchingOutDegree G M v = 1) ∨
      matchingOutDegree G M u = 0 ∨ matchingOutDegree G M v = 0 := by
  by_cases hu0 : matchingOutDegree G M u = 0
  · exact Or.inr (Or.inl hu0)
  by_cases hv0 : matchingOutDegree G M v = 0
  · exact Or.inr (Or.inr hv0)
  have hu_pos : 0 < matchingOutDegree G M u := Nat.pos_of_ne_zero hu0
  have hv_pos : 0 < matchingOutDegree G M v := Nat.pos_of_ne_zero hv0
  by_contra hnot
  have hge2 :
      2 ≤ matchingOutDegree G M u ∨ 2 ≤ matchingOutDegree G M v := by
    omega
  rcases hge2 with hu2 | hv2
  · obtain ⟨v', hv'⟩ := Finset.card_pos.mp hv_pos
    have hcard_erase : 0 < ((G.neighborFinset u \ edgeMatchingVerts M).erase v').card := by
      have hle := Finset.pred_card_le_card_erase (s := G.neighborFinset u \ edgeMatchingVerts M)
        (a := v')
      rw [← matchingOutDegree_def] at hle
      omega
    obtain ⟨u', hu'⟩ := Finset.card_pos.mp hcard_erase
    rw [Finset.mem_erase, mem_neighborFinset_sdiff_edgeMatchingVerts] at hu'
    rw [mem_neighborFinset_sdiff_edgeMatchingVerts] at hv'
    exact not_exists_distinct_outside_neighbors hM hcard huv
      hu'.2.2 hv'.2 hu'.1 hu'.2.1 hv'.1
  · obtain ⟨u', hu'⟩ := Finset.card_pos.mp hu_pos
    have hcard_erase : 0 < ((G.neighborFinset v \ edgeMatchingVerts M).erase u').card := by
      have hle := Finset.pred_card_le_card_erase (s := G.neighborFinset v \ edgeMatchingVerts M)
        (a := u')
      rw [← matchingOutDegree_def] at hle
      omega
    obtain ⟨v', hv'⟩ := Finset.card_pos.mp hcard_erase
    rw [Finset.mem_erase, mem_neighborFinset_sdiff_edgeMatchingVerts] at hv'
    rw [mem_neighborFinset_sdiff_edgeMatchingVerts] at hu'
    exact not_exists_distinct_outside_neighbors hM hcard huv
      hu'.2 hv'.2.2 hv'.1.symm hu'.1 hv'.2.1

/-- Bundled degree estimates for every edge `s(u, v)` of a maximum matching `M` of size
`k = G.maxMatchingSize`: both endpoints satisfy the maximum-degree, internal-degree, and
external-degree bounds, and the pair satisfies the external-degree dichotomy. -/
theorem degree_lemma (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hcard : M.card = G.maxMatchingSize) {u v : V} (huv : s(u, v) ∈ M) :
    (matchingInDegree G M u + matchingOutDegree G M u ≤ G.maxDegree ∧
      matchingInDegree G M v + matchingOutDegree G M v ≤ G.maxDegree) ∧
    (matchingInDegree G M u ≤ 2 * G.maxMatchingSize ∧
      matchingInDegree G M v ≤ 2 * G.maxMatchingSize) ∧
    (matchingOutDegree G M u ≤ Fintype.card V - 2 * G.maxMatchingSize ∧
      matchingOutDegree G M v ≤ Fintype.card V - 2 * G.maxMatchingSize) ∧
    ((matchingOutDegree G M u = 1 ∧ matchingOutDegree G M v = 1) ∨
      matchingOutDegree G M u = 0 ∨ matchingOutDegree G M v = 0) :=
  ⟨⟨degree_lemma_one G M u, degree_lemma_one G M v⟩,
   ⟨degree_lemma_two G hM hcard u, degree_lemma_two G hM hcard v⟩,
   ⟨degree_lemma_three G hM hcard u, degree_lemma_three G hM hcard v⟩,
   degree_lemma_four G hM hcard huv⟩

end DegreeLemma

/-! ### Edge-Counting Identity -/

section EdgeLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges of `G` with both endpoints inside `edgeMatchingVerts M` (`m_in` edges). -/
def inEdges (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ edgeMatchingVerts M

/-- Definitional expansion of `inEdges`. -/
lemma inEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    inEdges G M = G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ edgeMatchingVerts M :=
  rfl

/-- Membership characterization for `inEdges`. -/
@[simp, grind =]
lemma mem_inEdges_iff {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    {e : Sym2 V} :
    e ∈ inEdges G M ↔ e ∈ G.edgeFinset ∧ ∀ w ∈ e, w ∈ edgeMatchingVerts M := by
  simp [inEdges]

/-- Edges of `G` with one endpoint in `edgeMatchingVerts M` and one outside (`m_out` edges). -/
def outEdges (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦
    (∃ w ∈ e, w ∈ edgeMatchingVerts M) ∧ ∃ w ∈ e, w ∉ edgeMatchingVerts M

/-- Definitional expansion of `outEdges`. -/
lemma outEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    outEdges G M = G.edgeFinset.filter fun e ↦
      (∃ w ∈ e, w ∈ edgeMatchingVerts M) ∧ ∃ w ∈ e, w ∉ edgeMatchingVerts M :=
  rfl

/-- Membership characterization for `outEdges`. -/
@[simp, grind =]
lemma mem_outEdges_iff {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    {e : Sym2 V} :
    e ∈ outEdges G M ↔
      e ∈ G.edgeFinset ∧
        (∃ w ∈ e, w ∈ edgeMatchingVerts M) ∧ ∃ w ∈ e, w ∉ edgeMatchingVerts M := by
  simp [outEdges]

/-- Every edge of `G` has at least one endpoint covered by a maximum matching `M`. -/
theorem exists_mem_edgeMatchingVerts_of_mem_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hcard : M.card = G.maxMatchingSize) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃ w ∈ e, w ∈ edgeMatchingVerts M := by
  have hind := isIndepSet_compl_edgeMatchingVerts_of_card_eq_maxMatchingSize hM hcard
  induction e using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := G.mem_edgeFinset.mp he
  by_cases ha : a ∈ edgeMatchingVerts M
  · exact ⟨a, Sym2.mem_mk_left a b, ha⟩
  · by_cases hb : b ∈ edgeMatchingVerts M
    · exact ⟨b, Sym2.mem_mk_right a b, hb⟩
    · exact (hind ha hb hab.ne hab).elim

/-- The internal and external edge sets partition `G.edgeFinset` for any maximum matching `M`. -/
theorem card_edgeFinset_eq_inEdges_add_outEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hcard : M.card = G.maxMatchingSize) :
    G.edgeFinset.card = (inEdges G M).card + (outEdges G M).card := by
  have hdisj : Disjoint (inEdges G M) (outEdges G M) := by
    rw [Finset.disjoint_left]
    intro e heIn heOut
    obtain ⟨_, hAll⟩ := mem_inEdges_iff.mp heIn
    obtain ⟨_, _, ⟨w, hwe, hwNot⟩⟩ := mem_outEdges_iff.mp heOut
    exact hwNot (hAll w hwe)
  have hunion : inEdges G M ∪ outEdges G M = G.edgeFinset := by
    ext e
    rw [Finset.mem_union, mem_inEdges_iff, mem_outEdges_iff]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      by_cases hAll : ∀ w ∈ e, w ∈ edgeMatchingVerts M
      · exact Or.inl ⟨he, hAll⟩
      · push Not at hAll
        exact Or.inr ⟨he, exists_mem_edgeMatchingVerts_of_mem_edgeFinset G hM hcard he, hAll⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_pair_inter_edgeMatchingVerts_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ inEdges G M) :
    ((edgeMatchingVerts M).filter fun u ↦ u ∈ e).card = 2 := by
  obtain ⟨heG, hAll⟩ := mem_inEdges_iff.mp he
  have hsub : (edgeMatchingVerts M).filter (fun u ↦ u ∈ e) = e.toFinset := by
    ext u
    simp only [Finset.mem_filter, Sym2.mem_toFinset]
    exact ⟨And.right, fun hu ↦ ⟨hAll u hu, hu⟩⟩
  rw [hsub]
  exact Sym2.card_toFinset_of_not_isDiag e
    (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp heG))

/-- Double counting internal edges: `∑ u ∈ edgeMatchingVerts M, d_in(u) = 2 * m_in`. -/
theorem sum_matchingInDegree_eq_two_mul_inEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) :
    ∑ u ∈ edgeMatchingVerts M, matchingInDegree G M u = 2 * (inEdges G M).card := by
  have hfiber : ∀ u ∈ edgeMatchingVerts M,
      matchingInDegree G M u = ((inEdges G M).filter fun e ↦ u ∈ e).card := fun u hu ↦ by
    rw [matchingInDegree_def]
    refine Finset.card_bij (fun w _ ↦ s(u, w)) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset_inter_edgeMatchingVerts] at hw
      rw [Finset.mem_filter, mem_inEdges_iff, G.mem_edgeFinset]
      refine ⟨⟨hw.1, fun z hz ↦ ?_⟩, Sym2.mem_mk_left u w⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hu
      · exact hw.2
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [mem_neighborFinset_inter_edgeMatchingVerts] at hw₁ hw₂
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hw₁.1.ne rfl).elim
    · intro e he
      rw [Finset.mem_filter, mem_inEdges_iff, G.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact ⟨b, mem_neighborFinset_inter_edgeMatchingVerts.mpr
          ⟨he.1.1, he.1.2 b (Sym2.mem_mk_right u b)⟩, rfl⟩
      · exact ⟨a, mem_neighborFinset_inter_edgeMatchingVerts.mpr
          ⟨he.1.1.symm, he.1.2 a (Sym2.mem_mk_left a u)⟩, Sym2.eq_swap⟩
  calc ∑ u ∈ edgeMatchingVerts M, matchingInDegree G M u
      = ∑ u ∈ edgeMatchingVerts M, ((inEdges G M).filter fun e ↦ u ∈ e).card :=
        Finset.sum_congr rfl hfiber
    _ = ∑ u ∈ edgeMatchingVerts M, ∑ e ∈ inEdges G M, (if u ∈ e then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
    _ = ∑ e ∈ inEdges G M, ∑ u ∈ edgeMatchingVerts M, (if u ∈ e then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ inEdges G M, ((edgeMatchingVerts M).filter fun u ↦ u ∈ e).card :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    _ = ∑ _e ∈ inEdges G M, 2 :=
        Finset.sum_congr rfl fun e he ↦ card_pair_inter_edgeMatchingVerts_eq_two he
    _ = 2 * (inEdges G M).card := by simp [mul_comm]

private lemma card_pair_inter_edgeMatchingVerts_eq_one_of_outEdges {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ outEdges G M) :
    ((edgeMatchingVerts M).filter fun u ↦ u ∈ e).card = 1 := by
  obtain ⟨_, ⟨u, hue, huM⟩, ⟨v, hve, hvNot⟩⟩ := mem_outEdges_iff.mp he
  have hne : u ≠ v := fun h ↦ hvNot (h ▸ huM)
  have he_eq : e = s(u, v) := by
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hue with rfl | rfl <;> rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hne rfl).elim
  have hsub : (edgeMatchingVerts M).filter (fun w ↦ w ∈ e) = {u} := by
    ext w
    rw [Finset.mem_filter, Finset.mem_singleton, he_eq, Sym2.mem_iff]
    constructor
    · rintro ⟨hwM, rfl | rfl⟩
      · rfl
      · exact (hvNot hwM).elim
    · rintro rfl
      exact ⟨huM, Or.inl rfl⟩
  rw [hsub, Finset.card_singleton]

/-- Double counting external edges: `∑ u ∈ edgeMatchingVerts M, d_out(u) = m_out`. -/
theorem sum_matchingOutDegree_eq_outEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) :
    ∑ u ∈ edgeMatchingVerts M, matchingOutDegree G M u = (outEdges G M).card := by
  have hfiber : ∀ u ∈ edgeMatchingVerts M,
      matchingOutDegree G M u = ((outEdges G M).filter fun e ↦ u ∈ e).card := fun u hu ↦ by
    rw [matchingOutDegree_def]
    refine Finset.card_bij (fun w _ ↦ s(u, w)) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset_sdiff_edgeMatchingVerts] at hw
      rw [Finset.mem_filter, mem_outEdges_iff, G.mem_edgeFinset]
      exact ⟨⟨hw.1, ⟨u, Sym2.mem_mk_left u w, hu⟩, ⟨w, Sym2.mem_mk_right u w, hw.2⟩⟩,
        Sym2.mem_mk_left u w⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [mem_neighborFinset_sdiff_edgeMatchingVerts] at hw₁ hw₂
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hw₁.1.ne rfl).elim
    · intro e he
      rw [Finset.mem_filter, mem_outEdges_iff, G.mem_edgeFinset] at he
      obtain ⟨⟨hadj, _, ⟨v, hve, hvNot⟩⟩, hue⟩ := he
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · have hbv : b = v := by
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact (hvNot hu).elim
          · rfl
        exact ⟨b, mem_neighborFinset_sdiff_edgeMatchingVerts.mpr ⟨hadj, hbv ▸ hvNot⟩, rfl⟩
      · have hav : a = v := by
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · rfl
          · exact (hvNot hu).elim
        exact ⟨a, mem_neighborFinset_sdiff_edgeMatchingVerts.mpr ⟨hadj.symm, hav ▸ hvNot⟩,
          Sym2.eq_swap⟩
  calc ∑ u ∈ edgeMatchingVerts M, matchingOutDegree G M u
      = ∑ u ∈ edgeMatchingVerts M, ((outEdges G M).filter fun e ↦ u ∈ e).card :=
        Finset.sum_congr rfl hfiber
    _ = ∑ u ∈ edgeMatchingVerts M, ∑ e ∈ outEdges G M, (if u ∈ e then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
    _ = ∑ e ∈ outEdges G M, ∑ u ∈ edgeMatchingVerts M, (if u ∈ e then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ outEdges G M, ((edgeMatchingVerts M).filter fun u ↦ u ∈ e).card :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    _ = ∑ _e ∈ outEdges G M, 1 :=
        Finset.sum_congr rfl fun e he ↦ card_pair_inter_edgeMatchingVerts_eq_one_of_outEdges he
    _ = (outEdges G M).card := by simp

/-- Internal edge-counting identity `2 * m_in = ∑ (u, v) ∈ M, (d_in(u) + d_in(v))`. -/
theorem two_mul_inEdges_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    2 * (inEdges G M).card = ∑ e ∈ M, sym2PairSum (matchingInDegree G M) e := by
  rw [← sum_matchingInDegree_eq_two_mul_inEdges G M, sum_edgeMatchingVerts_eq_sum_matching hM]

/-- External edge-counting identity `m_out = ∑ (u, v) ∈ M, (d_out(u) + d_out(v))`. -/
theorem outEdges_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    (outEdges G M).card = ∑ e ∈ M, sym2PairSum (matchingOutDegree G M) e := by
  rw [← sum_matchingOutDegree_eq_outEdges G M, sum_edgeMatchingVerts_eq_sum_matching hM]

/-- Cleared-denominator natural-number edge-counting identity:
`2 * |E(G)| = ∑ (u, v) ∈ M, ((d_in(u) + d_in(v)) + 2 * (d_out(u) + d_out(v)))`. -/
theorem edge_lemma_nat (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hcard : M.card = G.maxMatchingSize) :
    2 * G.edgeFinset.card =
      ∑ e ∈ M,
        (sym2PairSum (matchingInDegree G M) e + 2 * sym2PairSum (matchingOutDegree G M) e) := by
  rw [card_edgeFinset_eq_inEdges_add_outEdges G hM hcard, Nat.mul_add,
    two_mul_inEdges_card_eq G hM, outEdges_card_eq G hM, Finset.sum_add_distrib, Finset.mul_sum]

/-- Exact edge-counting identity for any maximum matching `M`:
`|E(G)| = ∑ (u, v) ∈ M, ((d_in(u) + d_in(v)) / 2 + d_out(u) + d_out(v))`. -/
theorem edge_lemma (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hcard : M.card = G.maxMatchingSize) :
    (G.edgeFinset.card : ℝ) = ∑ e ∈ M, matchingEdgeContribution G M e := by
  have hnat : (2 * G.edgeFinset.card : ℝ) =
      ∑ e ∈ M,
        ((sym2PairSum (α := ℕ) (matchingInDegree G M) e : ℝ) +
          2 * (sym2PairSum (α := ℕ) (matchingOutDegree G M) e : ℝ)) := by
    exact_mod_cast edge_lemma_nat G hM hcard
  have hhalf : ∀ e ∈ M,
      matchingEdgeContribution G M e =
        ((sym2PairSum (α := ℕ) (matchingInDegree G M) e : ℝ) +
          2 * (sym2PairSum (α := ℕ) (matchingOutDegree G M) e : ℝ)) / 2 := fun e _ ↦ by
    induction e using Sym2.ind with | _ u v =>
    simp only [matchingEdgeContribution_mk, sym2PairSum_mk, Nat.cast_add]
    ring
  rw [Finset.sum_congr rfl hhalf, ← Finset.sum_div, ← hnat]
  ring

end EdgeLemma

end Papers.arxiv_2405_18446
