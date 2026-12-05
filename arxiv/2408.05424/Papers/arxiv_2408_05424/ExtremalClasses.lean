module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kinkar Chandra Das, B. R. Rakshith, Wojciech Macek, "Bounds on the Inverse symmetric division deg
index and the relation with other topological indices of graphs", arXiv:2408.05424 (2024-08-09),
https://arxiv.org/abs/2408.05424. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.05424/README.md. -/

public import PaperLib.Combinatorics.TopologicalIndex.Ratio

/-!
# Extremal Graph Classes and Edge Invariants (arXiv:2408.05424)

Edge degree-pair invariants, the edge degree-sum-to-square-sum ratio, and the extremal graph
classes $\Gamma_1$, $\Gamma_2$, and $\Gamma_3$ used in the bounds and characterizations for the
inverse symmetric division deg ($ISDD$) index of simple graphs.

## Main declarations

- **Semiregular degree helpers**: `Papers.arxiv_2408_05424.IsSemiregularBipartite.degree_eq_or_eq`,
  `Papers.arxiv_2408_05424.IsSemiregularBipartite.minDegree_eq`,
  `Papers.arxiv_2408_05424.IsSemiregularBipartite.maxDegree_eq`.
- **Edge degree pairs and edge counts**: `Papers.arxiv_2408_05424.edgeDegPair`,
  `Papers.arxiv_2408_05424.edgeDegPair_def`, `Papers.arxiv_2408_05424.edgeDegPair_mk`,
  `Papers.arxiv_2408_05424.edgeDegPair_fst_ge_snd`, `Papers.arxiv_2408_05424.edgeDegPair_eq_iff`,
  `Papers.arxiv_2408_05424.edgeDegPair_eq_iff_of_le`,
  `Papers.arxiv_2408_05424.edgeDegPair_fst_eq_snd_iff`,
  `Papers.arxiv_2408_05424.Iso.edgeDegPair_eq`, `Papers.arxiv_2408_05424.maxMinEdgeCount`,
  `Papers.arxiv_2408_05424.maxMinEdgeCount_def`,
  `Papers.arxiv_2408_05424.maxMinEdgeCount_le_card_edgeFinset`,
  `Papers.arxiv_2408_05424.IsRegular.maxMinEdgeCount_eq`,
  `Papers.arxiv_2408_05424.IsSemiregularBipartite.maxMinEdgeCount_eq`,
  `Papers.arxiv_2408_05424.IsSemiregularBipartite.maxMinEdgeCount_eq_of_eq`,
  `Papers.arxiv_2408_05424.Iso.maxMinEdgeCount_eq`, `Papers.arxiv_2408_05424.equalDegEdgeCount`,
  `Papers.arxiv_2408_05424.equalDegEdgeCount_def`,
  `Papers.arxiv_2408_05424.equalDegEdgeCount_eq_card_filter_edgeFinset`,
  `Papers.arxiv_2408_05424.equalDegEdgeCount_eq_card_filter_adj`,
  `Papers.arxiv_2408_05424.equalDegEdgeCount_le_card_edgeFinset`,
  `Papers.arxiv_2408_05424.IsRegular.equalDegEdgeCount_eq`,
  `Papers.arxiv_2408_05424.IsSemiregularBipartite.equalDegEdgeCount_eq_zero`,
  `Papers.arxiv_2408_05424.Iso.equalDegEdgeCount_eq`.
- **Edge degree-sum-to-square-sum ratio**: `Papers.arxiv_2408_05424.degSumDivSqSumWeight`,
  `Papers.arxiv_2408_05424.degSumDivSqSumWeight_def`,
  `Papers.arxiv_2408_05424.degSumDivSqSumWeight_comm`,
  `Papers.arxiv_2408_05424.degSumDivSqSumWeight_self`,
  `Papers.arxiv_2408_05424.degSumDivSqSumWeight_nonneg`,
  `Papers.arxiv_2408_05424.degSumDivSqSumWeight_pos`,
  `Papers.arxiv_2408_05424.degSumDivSqSumWeight_gammaThree`,
  `Papers.arxiv_2408_05424.edgeDegRatio`, `Papers.arxiv_2408_05424.edgeDegRatio_def`,
  `Papers.arxiv_2408_05424.edgeDegRatio_mk`, `Papers.arxiv_2408_05424.edgeDegRatio_nonneg`,
  `Papers.arxiv_2408_05424.edgeDegRatio_pos`,
  `Papers.arxiv_2408_05424.IsRegularOfDegree.edgeDegRatio_eq`,
  `Papers.arxiv_2408_05424.IsSemiregularBipartite.edgeDegRatio_eq`,
  `Papers.arxiv_2408_05424.Iso.edgeDegRatio_eq`.
- **Extremal classes $\Gamma_1$, $\Gamma_2$, $\Gamma_3$**: `Papers.arxiv_2408_05424.IsInGammaOne`,
  `Papers.arxiv_2408_05424.isInGammaOne_def`, `Papers.arxiv_2408_05424.isInGammaOne_iff`,
  `Papers.arxiv_2408_05424.Iso.isInGammaOne_iff`,
  `Papers.arxiv_2408_05424.IsInGammaOne.minDegree_pos`,
  `Papers.arxiv_2408_05424.IsInGammaOne.minDegree_lt_maxDegree`,
  `Papers.arxiv_2408_05424.IsInGammaOne.two_le_maxDegree`,
  `Papers.arxiv_2408_05424.IsInGammaOne.not_isRegular`,
  `Papers.arxiv_2408_05424.IsInGammaOne.not_isSemiregularBipartite`,
  `Papers.arxiv_2408_05424.IsInGammaOne.inverseSymmetricDivisionDegIndex_eq`,
  `Papers.arxiv_2408_05424.IsInGammaTwo`, `Papers.arxiv_2408_05424.isInGammaTwo_def`,
  `Papers.arxiv_2408_05424.isInGammaTwo_iff`, `Papers.arxiv_2408_05424.Iso.isInGammaTwo_iff`,
  `Papers.arxiv_2408_05424.IsInGammaTwo.two_le_maxDegree`,
  `Papers.arxiv_2408_05424.IsInGammaTwo.not_isRegular`,
  `Papers.arxiv_2408_05424.IsInGammaTwo.not_isSemiregularBipartite`,
  `Papers.arxiv_2408_05424.IsInGammaTwo.inverseSymmetricDivisionDegIndex_eq`,
  `Papers.arxiv_2408_05424.IsInGammaThree`, `Papers.arxiv_2408_05424.isInGammaThree_def`,
  `Papers.arxiv_2408_05424.isInGammaThree_iff`, `Papers.arxiv_2408_05424.Iso.isInGammaThree_iff`,
  `Papers.arxiv_2408_05424.IsInGammaThree.isBipartite`,
  `Papers.arxiv_2408_05424.IsInGammaThree.edgeDegRatio_eq`.
- **Concrete non-vacuity witnesses**: `Papers.arxiv_2408_05424.gammaOneWitness`,
  `Papers.arxiv_2408_05424.isInGammaOne_gammaOneWitness`,
  `Papers.arxiv_2408_05424.isInGammaTwo_pathGraph_four`,
  `Papers.arxiv_2408_05424.gammaThreeWitness`,
  `Papers.arxiv_2408_05424.isInGammaThree_gammaThreeWitness`,
  `Papers.arxiv_2408_05424.not_isRegular_gammaThreeWitness`,
  `Papers.arxiv_2408_05424.not_isSemiregularBipartite_gammaThreeWitness`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 2.4 (lines 319–323): `maxMinEdgeCount`, `IsInGammaOne`, and its
  $ISDD$ evaluation and non-degeneracy lemmas.
- Theorem 2.6 (lines 452–456): `equalDegEdgeCount`, `IsInGammaTwo`, and its
  $ISDD$ evaluation and non-degeneracy lemmas.
- Lemma 3.6 (lines 846–857): `degSumDivSqSumWeight`, `edgeDegRatio`, `IsInGammaThree`, and
  `IsInGammaThree.edgeDegRatio_eq`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2408_05424

open SimpleGraph

/-! ### 1. Semiregular Degree Helpers and Edge Degree-Pair Invariants -/

section SemiregularDegreeHelpers

variable {V : Type*}

/-- Every vertex in an `(r, s)`-semiregular bipartite graph has degree `r` or `s`. -/
theorem IsSemiregularBipartite.degree_eq_or_eq {G : SimpleGraph V} [G.LocallyFinite]
    {r s : ℕ} (h : G.IsSemiregularBipartite r s) (v : V) :
    G.degree v = r ∨ G.degree v = s := by
  rcases h with ⟨U, W, huniv, _, hu, hw⟩
  have hv : v ∈ U ∪ W := huniv.symm ▸ Set.mem_univ v
  exact hv.imp (hu v) (hw v)

/-- On an `(r, s)`-semiregular bipartite graph with at least one edge, `G.minDegree = min r s`. -/
theorem IsSemiregularBipartite.minDegree_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} (h : G.IsSemiregularBipartite r s) (hne : G.edgeFinset.Nonempty) :
    G.minDegree = min r s := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v =>
    have hdeg := h.edge_degree_pair (G.mem_edgeFinset.mp he)
    have : Nonempty V := ⟨u⟩
    refine le_antisymm ?_ (G.le_minDegree_of_forall_le_degree (min r s) fun x ↦ ?_)
    · rcases hdeg with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact le_min (hu ▸ G.minDegree_le_degree u) (hv ▸ G.minDegree_le_degree v)
      · exact le_min (hv ▸ G.minDegree_le_degree v) (hu ▸ G.minDegree_le_degree u)
    · rcases IsSemiregularBipartite.degree_eq_or_eq h x with hx | hx
      · rw [hx]; exact min_le_left r s
      · rw [hx]; exact min_le_right r s

/-- On an `(r, s)`-semiregular bipartite graph with at least one edge, `G.maxDegree = max r s`. -/
theorem IsSemiregularBipartite.maxDegree_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} (h : G.IsSemiregularBipartite r s) (hne : G.edgeFinset.Nonempty) :
    G.maxDegree = max r s := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v =>
    have hdeg := h.edge_degree_pair (G.mem_edgeFinset.mp he)
    refine le_antisymm (G.maxDegree_le_of_forall_degree_le (max r s) fun x ↦ ?_) ?_
    · rcases IsSemiregularBipartite.degree_eq_or_eq h x with hx | hx
      · rw [hx]; exact le_max_left r s
      · rw [hx]; exact le_max_right r s
    · rcases hdeg with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact max_le (hu ▸ G.degree_le_maxDegree u) (hv ▸ G.degree_le_maxDegree v)
      · exact max_le (hv ▸ G.degree_le_maxDegree v) (hu ▸ G.degree_le_maxDegree u)

end SemiregularDegreeHelpers

section EdgeDegPairDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The unordered endpoint degree pair `(max d_u d_v, min d_u d_v)` of a vertex pair
`s(u, v) : Sym2 V` in `G`. -/
def edgeDegPair : Sym2 V → ℕ × ℕ :=
  Sym2.lift ⟨fun u v ↦ (max (G.degree u) (G.degree v), min (G.degree u) (G.degree v)),
    fun _ _ ↦ by simp only [max_comm, min_comm]⟩

/-- Definitional expansion of `edgeDegPair`. -/
theorem edgeDegPair_def : edgeDegPair G =
    Sym2.lift ⟨fun u v ↦ (max (G.degree u) (G.degree v), min (G.degree u) (G.degree v)),
      fun _ _ ↦ by simp only [max_comm, min_comm]⟩ := rfl

@[simp]
theorem edgeDegPair_mk (u v : V) :
    edgeDegPair G s(u, v) = (max (G.degree u) (G.degree v), min (G.degree u) (G.degree v)) := rfl

/-- The second coordinate of `edgeDegPair G e` is at most the first coordinate. -/
theorem edgeDegPair_fst_ge_snd (e : Sym2 V) : (edgeDegPair G e).2 ≤ (edgeDegPair G e).1 := by
  induction e using Sym2.ind with | _ u v => exact min_le_max

/-- Characterization of `edgeDegPair G s(u, v) = (a, b)` in terms of ordered pairs. -/
theorem edgeDegPair_eq_iff {u v : V} {a b : ℕ} :
    edgeDegPair G s(u, v) = (a, b) ↔
      b ≤ a ∧ ((G.degree u = a ∧ G.degree v = b) ∨ (G.degree u = b ∧ G.degree v = a)) := by
  rw [edgeDegPair_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨hmax, hmin⟩
    refine ⟨hmin ▸ hmax ▸ min_le_max, ?_⟩
    rcases le_total (G.degree v) (G.degree u) with hvu | huv
    · exact Or.inl ⟨(max_eq_left hvu).symm.trans hmax, (min_eq_right hvu).symm.trans hmin⟩
    · exact Or.inr ⟨(min_eq_left huv).symm.trans hmin, (max_eq_right huv).symm.trans hmax⟩
  · rintro ⟨hba, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> simp [hu, hv, hba]

/-- Characterization of `edgeDegPair G s(u, v) = (a, b)` when `b ≤ a`. -/
theorem edgeDegPair_eq_iff_of_le {u v : V} {a b : ℕ} (hba : b ≤ a) :
    edgeDegPair G s(u, v) = (a, b) ↔
      (G.degree u = a ∧ G.degree v = b) ∨ (G.degree u = b ∧ G.degree v = a) := by
  rw [edgeDegPair_eq_iff, and_iff_right hba]

/-- The two coordinates of `edgeDegPair G s(u, v)` are equal iff `G.degree u = G.degree v`. -/
theorem edgeDegPair_fst_eq_snd_iff {u v : V} :
    (edgeDegPair G s(u, v)).1 = (edgeDegPair G s(u, v)).2 ↔ G.degree u = G.degree v := by
  simp only [edgeDegPair_mk]
  omega

/-- The number $\ell(G)$ of edges in `G` whose endpoint degree pair is
`(\Delta(G), \delta(G))`. -/
def maxMinEdgeCount : ℕ :=
  #{e ∈ G.edgeFinset | edgeDegPair G e = (G.maxDegree, G.minDegree)}

/-- Definitional expansion of `maxMinEdgeCount`. -/
theorem maxMinEdgeCount_def :
    maxMinEdgeCount G = #{e ∈ G.edgeFinset | edgeDegPair G e = (G.maxDegree, G.minDegree)} := rfl

/-- The count of `(Δ, δ)`-edges is at most the total number of edges. -/
theorem maxMinEdgeCount_le_card_edgeFinset : maxMinEdgeCount G ≤ #G.edgeFinset :=
  Finset.card_filter_le _ _

/-- The number $k(G)$ of edges in `G` whose endpoints have equal degrees. -/
def equalDegEdgeCount : ℕ :=
  #{e ∈ G.edgeFinset | (edgeDegPair G e).1 = (edgeDegPair G e).2}

/-- Definitional expansion of `equalDegEdgeCount`. -/
theorem equalDegEdgeCount_def :
    equalDegEdgeCount G = #{e ∈ G.edgeFinset | (edgeDegPair G e).1 = (edgeDegPair G e).2} := rfl

/-- Characterization of `equalDegEdgeCount` as filtering `G.edgeFinset` by equal
endpoint degrees. -/
theorem equalDegEdgeCount_eq_card_filter_edgeFinset :
    equalDegEdgeCount G =
      #{e ∈ G.edgeFinset |
        Sym2.lift ⟨fun u v ↦ decide (G.degree u = G.degree v),
          fun _ _ ↦ by simp only [eq_comm]⟩ e = true} := by
  rw [equalDegEdgeCount_def]
  congr 1
  refine Finset.filter_congr fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp

/-- Characterization of `equalDegEdgeCount` as the cardinality of the `Sym2 V` filter
of adjacent equal-degree vertex pairs. -/
theorem equalDegEdgeCount_eq_card_filter_adj :
    equalDegEdgeCount G =
      #((Finset.univ : Finset (Sym2 V)).filter fun e ↦
        Sym2.lift ⟨fun u v ↦ decide (G.Adj u v ∧ G.degree u = G.degree v),
          fun _ _ ↦ by simp only [adj_comm, eq_comm]⟩ e = true) := by
  rw [equalDegEdgeCount_eq_card_filter_edgeFinset]
  congr 1
  ext e
  induction e using Sym2.ind with | _ u v => simp

/-- The count of equal-degree edges is at most the total number of edges. -/
theorem equalDegEdgeCount_le_card_edgeFinset : equalDegEdgeCount G ≤ #G.edgeFinset :=
  Finset.card_filter_le _ _

end EdgeDegPairDefs

section EdgeDegPairSpecial

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Graph isomorphisms preserve `edgeDegPair`. -/
theorem Iso.edgeDegPair_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (a : Sym2 V) : edgeDegPair G a = edgeDegPair H (a.map e) := by
  induction a using Sym2.ind with | _ u v => simp [e.degree_eq]

/-- In a regular graph, every edge has degree pair `(Δ(G), δ(G))`. -/
theorem IsRegular.maxMinEdgeCount_eq (h : G.IsRegular) :
    maxMinEdgeCount G = #G.edgeFinset := by
  rw [maxMinEdgeCount_def, Finset.card_filter_eq_iff]
  intro e _
  rcases h with ⟨d, hd⟩
  induction e using Sym2.ind with | _ u v =>
    have : Nonempty V := ⟨u⟩
    rw [edgeDegPair_mk, hd u, hd v, hd.maxDegree_eq, hd.minDegree_eq, max_self, min_self]

/-- In any `(r, s)`-semiregular bipartite graph, every edge has degree pair `(Δ(G), δ(G))`. -/
theorem IsSemiregularBipartite.maxMinEdgeCount_eq {r s : ℕ}
    (h : G.IsSemiregularBipartite r s) : maxMinEdgeCount G = #G.edgeFinset := by
  rcases G.edgeFinset.eq_empty_or_nonempty with hempty | hne
  · simp [maxMinEdgeCount_def, hempty]
  · rw [maxMinEdgeCount_def, Finset.card_filter_eq_iff]
    intro e he
    rw [IsSemiregularBipartite.maxDegree_eq h hne, IsSemiregularBipartite.minDegree_eq h hne]
    induction e using Sym2.ind with | _ u v =>
      rcases h.edge_degree_pair (G.mem_edgeFinset.mp he) with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        rcases le_total r s with hrs | hsr
      · simp [hu, hv, hrs]
      · simp [hu, hv, hsr]
      · simp [hu, hv, hrs]
      · simp [hu, hv, hsr]

/-- In an `(r, s)`-semiregular bipartite graph with `{r, s} = {Δ(G), δ(G)}`, every edge has
degree pair `(Δ(G), δ(G))`. -/
theorem IsSemiregularBipartite.maxMinEdgeCount_eq_of_eq {r s : ℕ}
    (h : G.IsSemiregularBipartite r s)
    (hrs : ({r, s} : Set ℕ) = {G.maxDegree, G.minDegree}) :
    maxMinEdgeCount G = #G.edgeFinset := by
  have hpair : (r = G.maxDegree ∧ s = G.minDegree) ∨ (r = G.minDegree ∧ s = G.maxDegree) := by
    have hr : r ∈ ({G.maxDegree, G.minDegree} : Set ℕ) := hrs ▸ Set.mem_insert r {s}
    have hs : s ∈ ({G.maxDegree, G.minDegree} : Set ℕ) :=
      hrs ▸ Set.mem_insert_of_mem r (Set.mem_singleton s)
    have hM : G.maxDegree ∈ ({r, s} : Set ℕ) :=
      hrs.symm ▸ Set.mem_insert G.maxDegree {G.minDegree}
    have hm : G.minDegree ∈ ({r, s} : Set ℕ) :=
      hrs.symm ▸ Set.mem_insert_of_mem G.maxDegree (Set.mem_singleton G.minDegree)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr hs hM hm
    omega
  rw [maxMinEdgeCount_def, Finset.card_filter_eq_iff]
  intro e he
  induction e using Sym2.ind with | _ u v =>
    rcases h.edge_degree_pair (G.mem_edgeFinset.mp he) with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      rcases hpair with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;>
      simp [hu, hv, hr, hs, G.minDegree_le_maxDegree]

/-- Graph isomorphisms preserve `maxMinEdgeCount`. -/
theorem Iso.maxMinEdgeCount_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : maxMinEdgeCount G = maxMinEdgeCount H := by
  rw [maxMinEdgeCount_def, maxMinEdgeCount_def]
  refine Finset.card_bij (fun a _ ↦ a.map e) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h) (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, mem_edgeFinset] at ha ⊢
    refine ⟨e.map_mem_edgeSet_iff.mpr ha.1, ?_⟩
    rw [← Iso.edgeDegPair_eq e, ← e.maxDegree_eq, ← e.minDegree_eq, ha.2]
  · simp only [Finset.mem_filter, mem_edgeFinset] at hb ⊢
    refine ⟨b.map e.symm, ⟨e.symm.map_mem_edgeSet_iff.mpr hb.1, ?_⟩, ?_⟩
    · have hdeg := Iso.edgeDegPair_eq e (b.map e.symm)
      have hmap : (b.map e.symm).map e = b := by
        induction b using Sym2.ind with | _ x y => simp
      rw [hmap] at hdeg
      rw [hdeg, hb.2, e.maxDegree_eq, e.minDegree_eq]
    · induction b using Sym2.ind with | _ x y => simp

/-- In a regular graph, every edge joins vertices of equal degree. -/
theorem IsRegular.equalDegEdgeCount_eq (h : G.IsRegular) :
    equalDegEdgeCount G = #G.edgeFinset := by
  rw [equalDegEdgeCount_def, Finset.card_filter_eq_iff]
  intro e _
  rcases h with ⟨d, hd⟩
  induction e using Sym2.ind with | _ u v => simp [hd u, hd v]

/-- In an `(r, s)`-semiregular bipartite graph with `r ≠ s`, no edge joins equal-degree
vertices. -/
theorem IsSemiregularBipartite.equalDegEdgeCount_eq_zero {r s : ℕ}
    (h : G.IsSemiregularBipartite r s) (hrs : r ≠ s) : equalDegEdgeCount G = 0 := by
  rw [equalDegEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  induction e using Sym2.ind with | _ u v =>
    rw [edgeDegPair_fst_eq_snd_iff]
    rcases h.edge_degree_pair (G.mem_edgeFinset.mp he) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]; exact hrs
    · rw [hu, hv]; exact hrs.symm

/-- In a `(Δ(G), Δ(G) - 1)`-semiregular bipartite graph, `equalDegEdgeCount G = 0`. -/
theorem IsSemiregularBipartite.equalDegEdgeCount_eq_zero_of_maxDegree_sub_one
    (h : G.IsSemiregularBipartite G.maxDegree (G.maxDegree - 1)) : equalDegEdgeCount G = 0 := by
  rcases Nat.eq_zero_or_pos G.maxDegree with h0 | hpos
  · have hbot : G = ⊥ := G.maxDegree_eq_zero_iff.mp h0
    subst hbot
    simp [equalDegEdgeCount_def]
  · exact IsSemiregularBipartite.equalDegEdgeCount_eq_zero h (by omega)

/-- Graph isomorphisms preserve `equalDegEdgeCount`. -/
theorem Iso.equalDegEdgeCount_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : equalDegEdgeCount G = equalDegEdgeCount H := by
  rw [equalDegEdgeCount_def, equalDegEdgeCount_def]
  refine Finset.card_bij (fun a _ ↦ a.map e) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h) (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, mem_edgeFinset] at ha ⊢
    exact ⟨e.map_mem_edgeSet_iff.mpr ha.1, by rw [← Iso.edgeDegPair_eq e, ha.2]⟩
  · simp only [Finset.mem_filter, mem_edgeFinset] at hb ⊢
    refine ⟨b.map e.symm, ⟨e.symm.map_mem_edgeSet_iff.mpr hb.1, ?_⟩, ?_⟩
    · have hdeg := Iso.edgeDegPair_eq e (b.map e.symm)
      have hmap : (b.map e.symm).map e = b := by
        induction b using Sym2.ind with | _ x y => simp
      rw [hmap] at hdeg
      rw [hdeg, hb.2]
    · induction b using Sym2.ind with | _ x y => simp

end EdgeDegPairSpecial

/-! ### 2. Edge Degree-Sum-to-Square-Sum Ratio -/

section DegSumDivSqSumWeight

/-- The edge weight $\frac{x + y}{x^2 + y^2}$ appearing in the weighted AM–HM characterization of
equality between $ISDD$, $M_1$, and $F$. -/
noncomputable def degSumDivSqSumWeight (x y : ℝ) : ℝ := (x + y) / (x ^ 2 + y ^ 2)

/-- Definitional expansion of `SimpleGraph.degSumDivSqSumWeight`. -/
theorem degSumDivSqSumWeight_def (x y : ℝ) :
    degSumDivSqSumWeight x y = (x + y) / (x ^ 2 + y ^ 2) := rfl

/-- Symmetry of `SimpleGraph.degSumDivSqSumWeight`. -/
theorem degSumDivSqSumWeight_comm (x y : ℝ) :
    degSumDivSqSumWeight x y = degSumDivSqSumWeight y x := by
  rw [degSumDivSqSumWeight_def, degSumDivSqSumWeight_def, add_comm x y, add_comm (x ^ 2) (y ^ 2)]

/-- Diagonal evaluation of `SimpleGraph.degSumDivSqSumWeight` for `d ≠ 0`:
$(d + d) / (d^2 + d^2) = 1 / d$. -/
theorem degSumDivSqSumWeight_self {d : ℝ} (hd : d ≠ 0) :
    degSumDivSqSumWeight d d = 1 / d := by
  rw [degSumDivSqSumWeight_def]
  have hden : d ^ 2 + d ^ 2 ≠ 0 := by positivity
  field_simp [hd, hden]

/-- Nonnegativity of `SimpleGraph.degSumDivSqSumWeight` on nonnegative reals. -/
theorem degSumDivSqSumWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ degSumDivSqSumWeight x y := by
  rw [degSumDivSqSumWeight_def]
  positivity

/-- Strict positivity of `SimpleGraph.degSumDivSqSumWeight` on positive reals. -/
theorem degSumDivSqSumWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < degSumDivSqSumWeight x y := by
  rw [degSumDivSqSumWeight_def]
  positivity

/-- Key algebraic invariance for the extremal class $\Gamma_3$: for `0 < Δ` and `0 ≤ δ`,
$\frac{\Delta + y}{\Delta^2 + y^2} = \frac{\Delta + \delta}{\Delta^2 + \delta^2}$ when
$y = \frac{\Delta(\Delta - \delta)}{\Delta + \delta}$. -/
theorem degSumDivSqSumWeight_gammaThree {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ) :
    degSumDivSqSumWeight Δ (Δ * (Δ - δ) / (Δ + δ)) = degSumDivSqSumWeight Δ δ := by
  rw [degSumDivSqSumWeight_def, degSumDivSqSumWeight_def]
  have hsum : Δ + δ ≠ 0 := by linarith
  have hsq : Δ ^ 2 + δ ^ 2 ≠ 0 := by positivity
  have hden : Δ ^ 2 + (Δ * (Δ - δ) / (Δ + δ)) ^ 2 ≠ 0 := by positivity
  field_simp [hsum, hsq, hden]
  ring

end DegSumDivSqSumWeight

section EdgeDegRatioDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ratio $(d_u + d_v) / (d_u^2 + d_v^2)$ on an unordered vertex pair `s(u, v) : Sym2 V`. -/
noncomputable def edgeDegRatio : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ degSumDivSqSumWeight (G.degree u) (G.degree v),
    fun _ _ ↦ degSumDivSqSumWeight_comm _ _⟩

/-- Definitional expansion of `edgeDegRatio`. -/
theorem edgeDegRatio_def : edgeDegRatio G =
    Sym2.lift ⟨fun u v ↦ degSumDivSqSumWeight (G.degree u) (G.degree v),
      fun _ _ ↦ degSumDivSqSumWeight_comm _ _⟩ := rfl

@[simp]
theorem edgeDegRatio_mk (u v : V) :
    edgeDegRatio G s(u, v) = degSumDivSqSumWeight (G.degree u) (G.degree v) := rfl

/-- Nonnegativity of `edgeDegRatio`. -/
theorem edgeDegRatio_nonneg (e : Sym2 V) : 0 ≤ edgeDegRatio G e := by
  induction e using Sym2.ind with | _ u v =>
    exact degSumDivSqSumWeight_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- On every edge of `G`, `edgeDegRatio G` is strictly positive. -/
theorem edgeDegRatio_pos {e : Sym2 V} (he : e ∈ G.edgeFinset) : 0 < edgeDegRatio G e := by
  induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hu : 0 < (G.degree u : ℝ) := by
      rw [Nat.cast_pos, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
    have hv : 0 < (G.degree v : ℝ) := by
      rw [Nat.cast_pos, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm⟩
    exact degSumDivSqSumWeight_pos hu hv

end EdgeDegRatioDefs

section EdgeDegRatioSpecial

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On any edge of a `d`-regular graph, `edgeDegRatio G` equals `1 / d`. -/
theorem IsRegularOfDegree.edgeDegRatio_eq {d : ℕ} (h : G.IsRegularOfDegree d) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) : edgeDegRatio G e = 1 / (d : ℝ) := by
  induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hd : d ≠ 0 := by
      rw [← h u, ← G.card_neighborFinset_eq_degree]
      exact (Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩).ne'
    rw [edgeDegRatio_mk, h u, h v]
    exact degSumDivSqSumWeight_self (Nat.cast_ne_zero.mpr hd)

/-- On any edge of an `(r, s)`-semiregular bipartite graph, `edgeDegRatio G` equals
`(r + s) / (r^2 + s^2)`. -/
theorem IsSemiregularBipartite.edgeDegRatio_eq {r s : ℕ} (h : G.IsSemiregularBipartite r s)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    edgeDegRatio G e = ((r : ℝ) + (s : ℝ)) / ((r : ℝ) ^ 2 + (s : ℝ) ^ 2) := by
  induction e using Sym2.ind with | _ u v =>
    rcases h.edge_degree_pair (G.mem_edgeFinset.mp he) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [edgeDegRatio_mk, hu, hv, degSumDivSqSumWeight_def]
    · rw [edgeDegRatio_mk, hu, hv, degSumDivSqSumWeight_comm, degSumDivSqSumWeight_def]

/-- Graph isomorphisms preserve `edgeDegRatio`. -/
theorem Iso.edgeDegRatio_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (a : Sym2 V) : edgeDegRatio G a = edgeDegRatio H (a.map e) := by
  induction a using Sym2.ind with | _ u v => simp [e.degree_eq]

end EdgeDegRatioSpecial

/-! ### 3. Extremal Graph Classes $\Gamma_1$, $\Gamma_2$, and $\Gamma_3$ -/

section ExtremalClasses

section Defs

variable {V : Type*}

/-- The extremal class $\Gamma_1$: connected finite simple graphs with `0 < maxMinEdgeCount G`,
`maxMinEdgeCount G < #G.edgeFinset`, and every edge having degree pair `(Δ(G), δ(G))` or
`(Δ(G) - 1, δ(G))`. -/
def IsInGammaOne (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ 0 < maxMinEdgeCount G ∧ maxMinEdgeCount G < #G.edgeFinset ∧
    ∀ e ∈ G.edgeFinset,
      edgeDegPair G e = (G.maxDegree, G.minDegree) ∨
        edgeDegPair G e = (G.maxDegree - 1, G.minDegree)

/-- Definitional expansion of `IsInGammaOne`. -/
theorem isInGammaOne_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsInGammaOne G ↔
      G.Connected ∧ 0 < maxMinEdgeCount G ∧ maxMinEdgeCount G < #G.edgeFinset ∧
        ∀ e ∈ G.edgeFinset,
          edgeDegPair G e = (G.maxDegree, G.minDegree) ∨
            edgeDegPair G e = (G.maxDegree - 1, G.minDegree) := Iff.rfl

@[simp, grind =]
theorem isInGammaOne_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsInGammaOne G ↔
      G.Connected ∧ 0 < maxMinEdgeCount G ∧ maxMinEdgeCount G < #G.edgeFinset ∧
        ∀ e ∈ G.edgeFinset,
          edgeDegPair G e = (G.maxDegree, G.minDegree) ∨
            edgeDegPair G e = (G.maxDegree - 1, G.minDegree) := Iff.rfl

/-- The extremal class $\Gamma_2$: connected finite simple graphs with `0 < equalDegEdgeCount G`,
`equalDegEdgeCount G < #G.edgeFinset`, and every edge having degree pair `(Δ(G), Δ(G))`,
`(Δ(G) - 1, Δ(G) - 1)`, or `(Δ(G), Δ(G) - 1)`. -/
def IsInGammaTwo (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ 0 < equalDegEdgeCount G ∧ equalDegEdgeCount G < #G.edgeFinset ∧
    ∀ e ∈ G.edgeFinset,
      edgeDegPair G e = (G.maxDegree, G.maxDegree) ∨
        edgeDegPair G e = (G.maxDegree - 1, G.maxDegree - 1) ∨
        edgeDegPair G e = (G.maxDegree, G.maxDegree - 1)

/-- Definitional expansion of `IsInGammaTwo`. -/
theorem isInGammaTwo_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsInGammaTwo G ↔
      G.Connected ∧ 0 < equalDegEdgeCount G ∧ equalDegEdgeCount G < #G.edgeFinset ∧
        ∀ e ∈ G.edgeFinset,
          edgeDegPair G e = (G.maxDegree, G.maxDegree) ∨
            edgeDegPair G e = (G.maxDegree - 1, G.maxDegree - 1) ∨
            edgeDegPair G e = (G.maxDegree, G.maxDegree - 1) := Iff.rfl

@[simp, grind =]
theorem isInGammaTwo_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsInGammaTwo G ↔
      G.Connected ∧ 0 < equalDegEdgeCount G ∧ equalDegEdgeCount G < #G.edgeFinset ∧
        ∀ e ∈ G.edgeFinset,
          edgeDegPair G e = (G.maxDegree, G.maxDegree) ∨
            edgeDegPair G e = (G.maxDegree - 1, G.maxDegree - 1) ∨
            edgeDegPair G e = (G.maxDegree, G.maxDegree - 1) := Iff.rfl

/-- The extremal class $\Gamma_3$: connected finite bipartite graphs with bipartition `(U, W)`
such that every vertex in `U` has degree `Δ(G)` and every vertex in `W` has degree `δ(G)` or
`Δ(G) * (Δ(G) - δ(G)) / (Δ(G) + δ(G))`. -/
def IsInGammaThree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ ∃ U W : Set V, U ∪ W = Set.univ ∧ G.IsBipartiteWith U W ∧
    (∀ u ∈ U, G.degree u = G.maxDegree) ∧
    (∀ w ∈ W, (G.degree w : ℝ) = (G.minDegree : ℝ) ∨
      (G.degree w : ℝ) = (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ)))

/-- Definitional expansion of `IsInGammaThree`. -/
theorem isInGammaThree_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsInGammaThree G ↔
      G.Connected ∧ ∃ U W : Set V, U ∪ W = Set.univ ∧ G.IsBipartiteWith U W ∧
        (∀ u ∈ U, G.degree u = G.maxDegree) ∧
        (∀ w ∈ W, (G.degree w : ℝ) = (G.minDegree : ℝ) ∨
          (G.degree w : ℝ) = (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
            ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) := Iff.rfl

@[simp, grind =]
theorem isInGammaThree_iff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsInGammaThree G ↔
      G.Connected ∧ ∃ U W : Set V, U ∪ W = Set.univ ∧ G.IsBipartiteWith U W ∧
        (∀ u ∈ U, G.degree u = G.maxDegree) ∧
        (∀ w ∈ W, (G.degree w : ℝ) = (G.minDegree : ℝ) ∨
          (G.degree w : ℝ) = (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) /
            ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) := Iff.rfl

end Defs

section IsoTransfer

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma iso_isInGammaOne_imp (e : G ≃g H) (h : IsInGammaOne G) : IsInGammaOne H := by
  rcases h with ⟨hc, hpos, hlt, hedge⟩
  refine ⟨e.connected_iff.mp hc, Iso.maxMinEdgeCount_eq e ▸ hpos,
    Iso.maxMinEdgeCount_eq e ▸ e.card_edgeFinset_eq ▸ hlt, fun b hb ↦ ?_⟩
  let a := b.map e.symm
  have ha : a ∈ G.edgeFinset :=
    G.mem_edgeFinset.mpr (e.symm.map_mem_edgeSet_iff.mpr (H.mem_edgeFinset.mp hb))
  have hmap : a.map e = b := by
    induction b using Sym2.ind with | _ x y => simp [a]
  have hdeg : edgeDegPair G a = edgeDegPair H b := by
    rw [Iso.edgeDegPair_eq e a, hmap]
  rw [← hdeg, ← e.maxDegree_eq, ← e.minDegree_eq]
  exact hedge a ha

/-- Graph isomorphisms preserve `IsInGammaOne`. -/
theorem Iso.isInGammaOne_iff (e : G ≃g H) : IsInGammaOne G ↔ IsInGammaOne H :=
  ⟨iso_isInGammaOne_imp e, iso_isInGammaOne_imp e.symm⟩

private lemma iso_isInGammaTwo_imp (e : G ≃g H) (h : IsInGammaTwo G) : IsInGammaTwo H := by
  rcases h with ⟨hc, hpos, hlt, hedge⟩
  refine ⟨e.connected_iff.mp hc, Iso.equalDegEdgeCount_eq e ▸ hpos,
    Iso.equalDegEdgeCount_eq e ▸ e.card_edgeFinset_eq ▸ hlt, fun b hb ↦ ?_⟩
  let a := b.map e.symm
  have ha : a ∈ G.edgeFinset :=
    G.mem_edgeFinset.mpr (e.symm.map_mem_edgeSet_iff.mpr (H.mem_edgeFinset.mp hb))
  have hmap : a.map e = b := by
    induction b using Sym2.ind with | _ x y => simp [a]
  have hdeg : edgeDegPair G a = edgeDegPair H b := by
    rw [Iso.edgeDegPair_eq e a, hmap]
  rw [← hdeg, ← e.maxDegree_eq]
  exact hedge a ha

/-- Graph isomorphisms preserve `IsInGammaTwo`. -/
theorem Iso.isInGammaTwo_iff (e : G ≃g H) : IsInGammaTwo G ↔ IsInGammaTwo H :=
  ⟨iso_isInGammaTwo_imp e, iso_isInGammaTwo_imp e.symm⟩

private lemma iso_isInGammaThree_imp (e : G ≃g H) (h : IsInGammaThree G) : IsInGammaThree H := by
  rcases h with ⟨hc, U, W', huniv, hbip, hu, hw⟩
  refine ⟨e.connected_iff.mp hc, e.symm ⁻¹' U, e.symm ⁻¹' W', ?_,
    ⟨hbip.disjoint.preimage e.symm, fun x y hxy ↦ hbip.mem_of_adj (e.symm.map_adj_iff.mpr hxy)⟩,
    fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← Set.preimage_union, huniv, Set.preimage_univ]
  · have hdeg := (e.degree_eq (e.symm x)).trans (hu (e.symm x) hx)
    simpa [e.apply_symm_apply, e.maxDegree_eq] using hdeg
  · have hy' := hw (e.symm y) hy
    have hdx : H.degree y = G.degree (e.symm y) := by simp
    rw [hdx, ← e.maxDegree_eq, ← e.minDegree_eq]
    exact hy'

/-- Graph isomorphisms preserve `IsInGammaThree`. -/
theorem Iso.isInGammaThree_iff (e : G ≃g H) : IsInGammaThree G ↔ IsInGammaThree H :=
  ⟨iso_isInGammaThree_imp e, iso_isInGammaThree_imp e.symm⟩

end IsoTransfer

section Properties

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every graph in $\Gamma_1$ has strictly positive minimum degree. -/
theorem IsInGammaOne.minDegree_pos (h : IsInGammaOne G) : 0 < G.minDegree := by
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (h.2.1.trans h.2.2.1)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
    have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
    exact h.1.preconnected.minDegree_pos_of_nontrivial

/-- Every graph in $\Gamma_1$ is non-regular (`δ(G) < Δ(G)`). -/
theorem IsInGammaOne.minDegree_lt_maxDegree (h : IsInGammaOne G) :
    G.minDegree < G.maxDegree := by
  refine lt_of_le_of_ne G.minDegree_le_maxDegree fun hEq ↦ ?_
  have hreg : G.IsRegular := (G.isRegular_iff_minDegree_eq_maxDegree).mpr hEq
  have hcount : maxMinEdgeCount G = #G.edgeFinset := IsRegular.maxMinEdgeCount_eq hreg
  have hlt : maxMinEdgeCount G < #G.edgeFinset := h.2.2.1
  omega

/-- Every graph in $\Gamma_1$ has maximum degree at least `2`. -/
theorem IsInGammaOne.two_le_maxDegree (h : IsInGammaOne G) : 2 ≤ G.maxDegree := by
  have hpos := h.minDegree_pos
  have hlt := h.minDegree_lt_maxDegree
  omega

/-- No graph in $\Gamma_1$ is regular. -/
theorem IsInGammaOne.not_isRegular (h : IsInGammaOne G) : ¬ G.IsRegular := fun hreg ↦ by
  have hcount : maxMinEdgeCount G = #G.edgeFinset := IsRegular.maxMinEdgeCount_eq hreg
  have hlt : maxMinEdgeCount G < #G.edgeFinset := h.2.2.1
  omega

/-- No graph in $\Gamma_1$ is semiregular bipartite. -/
theorem IsInGammaOne.not_isSemiregularBipartite (h : IsInGammaOne G) :
    ¬ G.IsSemiregularBipartiteGraph := by
  rintro ⟨r, s, hrs⟩
  have hcount : maxMinEdgeCount G = #G.edgeFinset := IsSemiregularBipartite.maxMinEdgeCount_eq hrs
  have hlt : maxMinEdgeCount G < #G.edgeFinset := h.2.2.1
  omega

/-- Exact evaluation of $ISDD(G)$ for graphs $G \in \Gamma_1$. -/
theorem IsInGammaOne.inverseSymmetricDivisionDegIndex_eq (h : IsInGammaOne G) :
    G.inverseSymmetricDivisionDegIndex =
      (((G.maxDegree : ℝ) * (G.minDegree : ℝ)) /
        ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2)) * (maxMinEdgeCount G : ℝ) +
      ((((G.maxDegree : ℝ) - 1) * (G.minDegree : ℝ)) /
        (((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2)) *
        ((#G.edgeFinset : ℝ) - (maxMinEdgeCount G : ℝ)) := by
  have hΔ : 2 ≤ G.maxDegree := h.two_le_maxDegree
  have hΔ_ge1 : 1 ≤ G.maxDegree := by omega
  let p : Sym2 V → Prop := fun e ↦ edgeDegPair G e = (G.maxDegree, G.minDegree)
  classical
  rw [inverseSymmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    ← Finset.sum_filter_add_sum_filter_not G.edgeFinset p]
  have hsum1 :
      ∑ e ∈ G.edgeFinset.filter p,
        Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ isddWeight_comm _ _⟩ e =
        (#(G.edgeFinset.filter p) : ℝ) *
          (((G.maxDegree : ℝ) * (G.minDegree : ℝ)) /
            ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hp : edgeDegPair G e = (G.maxDegree, G.minDegree) := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with | _ u v =>
      rw [edgeDegPair_eq_iff G] at hp
      rcases hp.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [Sym2.lift_mk, hu, hv, isddWeight_def]
      · simp only [Sym2.lift_mk, hu, hv, isddWeight_def, mul_comm, add_comm]
  have hsum2 :
      ∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ p e),
        Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ isddWeight_comm _ _⟩ e =
        (#(G.edgeFinset.filter (fun e ↦ ¬ p e)) : ℝ) *
          ((((G.maxDegree : ℝ) - 1) * (G.minDegree : ℝ)) /
            (((G.maxDegree : ℝ) - 1) ^ 2 + (G.minDegree : ℝ) ^ 2)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨heG, hnp⟩ := Finset.mem_filter.mp he
    have hp2 : edgeDegPair G e = (G.maxDegree - 1, G.minDegree) :=
      (h.2.2.2 e heG).resolve_left hnp
    induction e using Sym2.ind with | _ u v =>
      rw [edgeDegPair_eq_iff G] at hp2
      rcases hp2.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [Sym2.lift_mk, hu, hv, Nat.cast_sub hΔ_ge1, Nat.cast_one, isddWeight_def]
      · simp only [Sym2.lift_mk, hu, hv, Nat.cast_sub hΔ_ge1, Nat.cast_one, isddWeight_def,
          mul_comm, add_comm]
  have hcard1 : #(G.edgeFinset.filter p) = maxMinEdgeCount G := by
    rw [maxMinEdgeCount_def]
  have hcard_sum := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) p
  have hcard2 : (#(G.edgeFinset.filter (fun e ↦ ¬ p e)) : ℝ) =
      (#G.edgeFinset : ℝ) - (maxMinEdgeCount G : ℝ) := by
    have hnat : (#(G.edgeFinset.filter p) : ℝ) +
        (#(G.edgeFinset.filter (fun e ↦ ¬ p e)) : ℝ) = (#G.edgeFinset : ℝ) := by
      exact_mod_cast hcard_sum
    linarith [show (#(G.edgeFinset.filter p) : ℝ) = (maxMinEdgeCount G : ℝ) from
      congrArg Nat.cast hcard1]
  rw [hsum1, hsum2, hcard1, hcard2]
  ring

/-- Every graph in $\Gamma_2$ has maximum degree at least `2`. -/
theorem IsInGammaTwo.two_le_maxDegree (h : IsInGammaTwo G) : 2 ≤ G.maxDegree := by
  let q : Sym2 V → Prop := fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2
  have hcard_sum := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) q
  have hcard1 : #(G.edgeFinset.filter q) = equalDegEdgeCount G := by
    rw [equalDegEdgeCount_def]
  have hlt : equalDegEdgeCount G < #G.edgeFinset := h.2.2.1
  have hne : (G.edgeFinset.filter (fun e ↦ ¬ q e)).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨e, he⟩ := hne
  obtain ⟨heG, hnq⟩ := Finset.mem_filter.mp he
  have hedge : edgeDegPair G e = (G.maxDegree, G.maxDegree - 1) := by
    rcases h.2.2.2 e heG with h1 | h2 | h3
    · exfalso; apply hnq; simp [q, h1]
    · exfalso; apply hnq; simp [q, h2]
    · exact h3
  induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
    have hu : 1 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
    have hv : 1 ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm⟩
    have hmin : min (G.degree u) (G.degree v) = G.maxDegree - 1 := by
      have h2 := congrArg Prod.snd hedge
      simpa using h2
    omega

/-- No graph in $\Gamma_2$ is regular. -/
theorem IsInGammaTwo.not_isRegular (h : IsInGammaTwo G) : ¬ G.IsRegular := fun hreg ↦ by
  have hcount : equalDegEdgeCount G = #G.edgeFinset := IsRegular.equalDegEdgeCount_eq hreg
  have hlt : equalDegEdgeCount G < #G.edgeFinset := h.2.2.1
  omega

/-- No graph in $\Gamma_2$ is semiregular bipartite. -/
theorem IsInGammaTwo.not_isSemiregularBipartite (h : IsInGammaTwo G) :
    ¬ G.IsSemiregularBipartiteGraph := by
  rintro ⟨r, s, hrs⟩
  rcases eq_or_ne r s with rfl | hne
  · apply h.not_isRegular
    exact ⟨r, fun v ↦ by simpa using IsSemiregularBipartite.degree_eq_or_eq hrs v⟩
  · have hz : equalDegEdgeCount G = 0 := IsSemiregularBipartite.equalDegEdgeCount_eq_zero hrs hne
    have hpos : 0 < equalDegEdgeCount G := h.2.1
    omega

/-- Exact evaluation of $ISDD(G)$ for graphs $G \in \Gamma_2$. -/
theorem IsInGammaTwo.inverseSymmetricDivisionDegIndex_eq (h : IsInGammaTwo G) :
    G.inverseSymmetricDivisionDegIndex =
      (equalDegEdgeCount G : ℝ) / 2 +
        (((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1)) /
          ((G.maxDegree : ℝ) ^ 2 + ((G.maxDegree : ℝ) - 1) ^ 2)) *
          ((#G.edgeFinset : ℝ) - (equalDegEdgeCount G : ℝ)) := by
  have hΔ : 2 ≤ G.maxDegree := h.two_le_maxDegree
  have hΔ_ge1 : 1 ≤ G.maxDegree := by omega
  let q : Sym2 V → Prop := fun e ↦ (edgeDegPair G e).1 = (edgeDegPair G e).2
  classical
  rw [inverseSymmetricDivisionDegIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    ← Finset.sum_filter_add_sum_filter_not G.edgeFinset q]
  have hsum1 :
      ∑ e ∈ G.edgeFinset.filter q,
        Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ isddWeight_comm _ _⟩ e =
        (#(G.edgeFinset.filter q) : ℝ) * (1 / 2 : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨heG, hq⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
      have hdeg_eq : G.degree u = G.degree v := (edgeDegPair_fst_eq_snd_iff G).mp hq
      have hu_ne : (G.degree u : ℝ) ≠ 0 := by
        rw [Nat.cast_ne_zero, ← G.card_neighborFinset_eq_degree]
        exact (Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩).ne'
      simp only [Sym2.lift_mk, hdeg_eq]
      rw [← hdeg_eq]
      exact isddWeight_self hu_ne
  have hsum2 :
      ∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ q e),
        Sym2.lift ⟨fun u v ↦ isddWeight (G.degree u : ℝ) (G.degree v : ℝ),
          fun _ _ ↦ isddWeight_comm _ _⟩ e =
        (#(G.edgeFinset.filter (fun e ↦ ¬ q e)) : ℝ) *
          (((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1)) /
            ((G.maxDegree : ℝ) ^ 2 + ((G.maxDegree : ℝ) - 1) ^ 2)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨heG, hnq⟩ := Finset.mem_filter.mp he
    have hedge : edgeDegPair G e = (G.maxDegree, G.maxDegree - 1) := by
      rcases h.2.2.2 e heG with h1 | h2 | h3
      · exfalso; apply hnq; simp [q, h1]
      · exfalso; apply hnq; simp [q, h2]
      · exact h3
    induction e using Sym2.ind with | _ u v =>
      rw [edgeDegPair_eq_iff G] at hedge
      rcases hedge.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [Sym2.lift_mk, hu, hv, Nat.cast_sub hΔ_ge1, Nat.cast_one, isddWeight_def]
      · simp only [Sym2.lift_mk, hu, hv, Nat.cast_sub hΔ_ge1, Nat.cast_one, isddWeight_def,
          mul_comm, add_comm]
  have hcard1 : #(G.edgeFinset.filter q) = equalDegEdgeCount G := by
    rw [equalDegEdgeCount_def]
  have hcard_sum := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) q
  have hcard2 : (#(G.edgeFinset.filter (fun e ↦ ¬ q e)) : ℝ) =
      (#G.edgeFinset : ℝ) - (equalDegEdgeCount G : ℝ) := by
    have hnat : (#(G.edgeFinset.filter q) : ℝ) +
        (#(G.edgeFinset.filter (fun e ↦ ¬ q e)) : ℝ) = (#G.edgeFinset : ℝ) := by
      exact_mod_cast hcard_sum
    linarith [show (#(G.edgeFinset.filter q) : ℝ) = (equalDegEdgeCount G : ℝ) from
      congrArg Nat.cast hcard1]
  rw [hsum1, hsum2, hcard1, hcard2]
  ring

/-- Every graph in $\Gamma_3$ is bipartite. -/
theorem IsInGammaThree.isBipartite (h : IsInGammaThree G) : G.IsBipartite :=
  let ⟨_, _, _, _, hbip, _⟩ := h; hbip.isBipartite

/-- On every edge of a graph $G \in \Gamma_3$, `edgeDegRatio G` equals
`(Δ(G) + δ(G)) / (Δ(G)^2 + δ(G)^2)`. -/
theorem IsInGammaThree.edgeDegRatio_eq (h : IsInGammaThree G) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) :
    edgeDegRatio G e =
      ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) /
        ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) := by
  rcases h with ⟨_, U, W, _, hbip, hu, hw⟩
  have hpair : ∀ u ∈ U, ∀ w ∈ W, G.Adj u w →
      degSumDivSqSumWeight (G.degree u) (G.degree w) =
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) /
          ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) := fun u huU w hwW hadj ↦ by
    have hdu : G.degree u = G.maxDegree := hu u huU
    have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by
      rw [← hdu, Nat.cast_pos, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
    rcases hw w hwW with hdw | hdw
    · rw [hdu, hdw, degSumDivSqSumWeight_def]
    · rw [hdu, hdw, degSumDivSqSumWeight_gammaThree hΔ_pos (Nat.cast_nonneg _),
        degSumDivSqSumWeight_def]
  induction e using Sym2.ind with | _ x y =>
    have hadj : G.Adj x y := G.mem_edgeFinset.mp he
    rcases hbip.mem_of_adj hadj with ⟨hxU, hyW⟩ | ⟨hxW, hyU⟩
    · rw [edgeDegRatio_mk]
      exact hpair x hxU y hyW hadj
    · rw [edgeDegRatio_mk, degSumDivSqSumWeight_comm]
      exact hpair y hyU x hxW hadj.symm

end Properties

end ExtremalClasses

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Explicit `6`-vertex graph witnessing $\Gamma_1$, with degrees `3, 3, 2, 2, 2, 2`,
`maxMinEdgeCount = 6`, and `#edgeFinset = 7`. -/
def gammaOneWitness : SimpleGraph (Fin 6) where
  Adj i j :=
    (i = 0 ∧ (j = 2 ∨ j = 3 ∨ j = 4)) ∨ (j = 0 ∧ (i = 2 ∨ i = 3 ∨ i = 4)) ∨
      (i = 1 ∧ (j = 3 ∨ j = 4 ∨ j = 5)) ∨ (j = 1 ∧ (i = 3 ∨ i = 4 ∨ i = 5)) ∨
      (i = 2 ∧ j = 5) ∨ (j = 2 ∧ i = 5)
  symm := ⟨fun h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Decidable adjacency relation for `SimpleGraph.gammaOneWitness`. -/
instance : DecidableRel gammaOneWitness.Adj := fun i j ↦
  decidable_of_iff
    ((i = 0 ∧ (j = 2 ∨ j = 3 ∨ j = 4)) ∨ (j = 0 ∧ (i = 2 ∨ i = 3 ∨ i = 4)) ∨
      (i = 1 ∧ (j = 3 ∨ j = 4 ∨ j = 5)) ∨ (j = 1 ∧ (i = 3 ∨ i = 4 ∨ i = 5)) ∨
      (i = 2 ∧ j = 5) ∨ (j = 2 ∧ i = 5))
    Iff.rfl

private lemma gammaOneWitness_connected : gammaOneWitness.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide : gammaOneWitness.Adj 0 3) |>.trans
      (Adj.reachable (by decide : gammaOneWitness.Adj 3 1))
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide : gammaOneWitness.Adj 0 2) |>.trans
      (Adj.reachable (by decide : gammaOneWitness.Adj 2 5))

/-- Non-vacuity witness: `gammaOneWitness ∈ Γ₁` (hence non-regular and not semiregular
bipartite). -/
theorem isInGammaOne_gammaOneWitness : IsInGammaOne gammaOneWitness := by
  refine ⟨gammaOneWitness_connected, by decide, by decide, fun e he ↦ ?_⟩
  revert e he
  decide

/-- Non-vacuity witness: `P_4` (`pathGraph 4`) belongs to $\Gamma_2$. -/
theorem isInGammaTwo_pathGraph_four : IsInGammaTwo (pathGraph 4) := by
  refine ⟨connected_pathGraph_add_one 3, by decide, by decide, fun e he ↦ ?_⟩
  revert e he
  decide

/-- Explicit `10`-vertex bipartite graph witnessing $\Gamma_3 \setminus (\mathrm{Regular} \cup
\mathrm{SemiregularBipartite})$ with `Δ = 6`, `δ = 2`, and middle degree `3 = 6(6 - 2)/(6 + 2)`.
-/
def gammaThreeWitness : SimpleGraph (Fin 10) where
  Adj i j :=
    (i.val < 3 ∧ ((3 ≤ j.val ∧ j.val < 6 ∧ i.val + 3 ≠ j.val) ∨ 6 ≤ j.val)) ∨
      (j.val < 3 ∧ ((3 ≤ i.val ∧ i.val < 6 ∧ j.val + 3 ≠ i.val) ∨ 6 ≤ i.val))
  symm := ⟨fun h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by omega⟩

/-- Decidable adjacency relation for `SimpleGraph.gammaThreeWitness`. -/
instance : DecidableRel gammaThreeWitness.Adj := fun i j ↦
  decidable_of_iff
    ((i.val < 3 ∧ ((3 ≤ j.val ∧ j.val < 6 ∧ i.val + 3 ≠ j.val) ∨ 6 ≤ j.val)) ∨
      (j.val < 3 ∧ ((3 ≤ i.val ∧ i.val < 6 ∧ j.val + 3 ≠ i.val) ∨ 6 ≤ i.val)))
    Iff.rfl

private lemma gammaThreeWitness_connected : gammaThreeWitness.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨6, fun v ↦ ?_⟩
  fin_cases v
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide : gammaThreeWitness.Adj 6 1) |>.trans
      (Adj.reachable (by decide : gammaThreeWitness.Adj 1 3))
  · exact Adj.reachable (by decide : gammaThreeWitness.Adj 6 0) |>.trans
      (Adj.reachable (by decide : gammaThreeWitness.Adj 0 4))
  · exact Adj.reachable (by decide : gammaThreeWitness.Adj 6 0) |>.trans
      (Adj.reachable (by decide : gammaThreeWitness.Adj 0 5))
  · exact Reachable.refl 6
  · exact Adj.reachable (by decide : gammaThreeWitness.Adj 6 0) |>.trans
      (Adj.reachable (by decide : gammaThreeWitness.Adj 0 7))
  · exact Adj.reachable (by decide : gammaThreeWitness.Adj 6 0) |>.trans
      (Adj.reachable (by decide : gammaThreeWitness.Adj 0 8))
  · exact Adj.reachable (by decide : gammaThreeWitness.Adj 6 0) |>.trans
      (Adj.reachable (by decide : gammaThreeWitness.Adj 0 9))

private lemma gammaThreeWitness_degrees :
    gammaThreeWitness.maxDegree = 6 ∧ gammaThreeWitness.minDegree = 2 ∧
      gammaThreeWitness.degree 0 = 6 ∧ gammaThreeWitness.degree 1 = 6 ∧
      gammaThreeWitness.degree 2 = 6 ∧ gammaThreeWitness.degree 3 = 2 ∧
      gammaThreeWitness.degree 4 = 2 ∧ gammaThreeWitness.degree 5 = 2 ∧
      gammaThreeWitness.degree 6 = 3 ∧ gammaThreeWitness.degree 7 = 3 ∧
      gammaThreeWitness.degree 8 = 3 ∧ gammaThreeWitness.degree 9 = 3 := by
  decide

/-- Non-vacuity witness: `gammaThreeWitness ∈ Γ₃`. -/
theorem isInGammaThree_gammaThreeWitness : IsInGammaThree gammaThreeWitness := by
  obtain ⟨hmax, hmin, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9⟩ :=
    gammaThreeWitness_degrees
  refine ⟨gammaThreeWitness_connected, {i : Fin 10 | i.val < 3}, {i : Fin 10 | 3 ≤ i.val},
    Set.ext fun i ↦ by simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega,
    ⟨Set.disjoint_left.mpr fun i hi1 hi2 ↦ by simp only [Set.mem_ofPred_eq] at hi1 hi2; omega,
      fun u v huv ↦ ?_⟩,
    fun u hu ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq]
    have huv' :
        (u.val < 3 ∧ ((3 ≤ v.val ∧ v.val < 6 ∧ u.val + 3 ≠ v.val) ∨ 6 ≤ v.val)) ∨
          (v.val < 3 ∧ ((3 ≤ u.val ∧ u.val < 6 ∧ v.val + 3 ≠ u.val) ∨ 6 ≤ u.val)) := huv
    omega
  · simp only [Set.mem_ofPred_eq] at hu
    fin_cases u
    · exact hd0.trans hmax.symm
    · exact hd1.trans hmax.symm
    · exact hd2.trans hmax.symm
    all_goals (dsimp at hu; omega)
  · simp only [Set.mem_ofPred_eq] at hw
    rw [hmax, hmin]
    fin_cases w <;> dsimp at hw ⊢
    · omega
    · omega
    · omega
    · left; rw [hd3]; norm_num
    · left; rw [hd4]; norm_num
    · left; rw [hd5]; norm_num
    · right; rw [hd6]; norm_num
    · right; rw [hd7]; norm_num
    · right; rw [hd8]; norm_num
    · right; rw [hd9]; norm_num

/-- The witness `gammaThreeWitness` is not regular. -/
theorem not_isRegular_gammaThreeWitness : ¬ gammaThreeWitness.IsRegular := by
  rintro ⟨d, hd⟩
  obtain ⟨_, _, hd0, _, _, hd3, _⟩ := gammaThreeWitness_degrees
  have e0 := hd 0
  have e3 := hd 3
  omega

/-- The witness `gammaThreeWitness` is not semiregular bipartite (having three distinct degrees
`6`, `2`, `3`). -/
theorem not_isSemiregularBipartite_gammaThreeWitness :
    ¬ gammaThreeWitness.IsSemiregularBipartiteGraph := by
  rintro ⟨r, s, hrs⟩
  obtain ⟨_, _, hd0, _, _, hd3, _, _, hd6, _⟩ := gammaThreeWitness_degrees
  rcases IsSemiregularBipartite.degree_eq_or_eq hrs 0 with h0 | h0 <;>
    rcases IsSemiregularBipartite.degree_eq_or_eq hrs 3 with h3 | h3 <;>
    rcases IsSemiregularBipartite.degree_eq_or_eq hrs 6 with h6 | h6 <;>
    omega

end Witnesses

end Papers.arxiv_2408_05424
