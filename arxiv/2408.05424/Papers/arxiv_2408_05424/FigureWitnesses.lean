module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kinkar Chandra Das, B. R. Rakshith, Wojciech Macek, "Bounds on the Inverse symmetric division deg
index and the relation with other topological indices of graphs", arXiv:2408.05424 (2024-08-09),
https://arxiv.org/abs/2408.05424. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.05424/README.md. -/

public import Papers.arxiv_2408_05424.DegreeBounds
public import Papers.arxiv_2408_05424.IndexRelations

/-!
# Figures 1–3: Explicit Extremal Graph Constructions (arXiv:2408.05424)

Formalization of the three explicit extremal graphs $H_1 \in \Gamma_1$, $H_2 \in \Gamma_2$, and
$H_3 \in \Gamma_3$ from Das, Rakshith, and Macek (2024), verifying their connectedness, vertex
degrees, edge counts, membership in the respective extremal classes $\Gamma_1, \Gamma_2, \Gamma_3$,
exclusion from regular and semiregular bipartite graphs, and exact equality in the corresponding
$ISDD$ bounds.

## Main declarations

- **Figure 1 ($H_1 \in \Gamma_1$, 19 vertices, 24 edges)**: `Papers.arxiv_2408_05424.figOneGraph`,
  `Papers.arxiv_2408_05424.figOneGraph_connected`, `Papers.arxiv_2408_05424.figOneGraph_degree_inl`,
  `Papers.arxiv_2408_05424.figOneGraph_degree_inr_inl`,
  `Papers.arxiv_2408_05424.figOneGraph_degree_inr_inr`,
  `Papers.arxiv_2408_05424.figOneGraph_maxDegree`, `Papers.arxiv_2408_05424.figOneGraph_minDegree`,
  `Papers.arxiv_2408_05424.figOneGraph_card_edgeFinset`,
  `Papers.arxiv_2408_05424.figOneGraph_maxMinEdgeCount`,
  `Papers.arxiv_2408_05424.figOneGraph_isInGammaOne`,
  `Papers.arxiv_2408_05424.figOneGraph_not_isRegular`,
  `Papers.arxiv_2408_05424.figOneGraph_not_isSemiregularBipartite`,
  `Papers.arxiv_2408_05424.figOneGraph_eq_maxMin_bound`,
  `Papers.arxiv_2408_05424.figOneGraph_inverseSymmetricDivisionDegIndex`.
- **Figure 2 ($H_2 \in \Gamma_2$, 14 vertices, 37 edges)**: `Papers.arxiv_2408_05424.figTwoGraph`,
  `Papers.arxiv_2408_05424.figTwoGraph_connected`, `Papers.arxiv_2408_05424.figTwoGraph_degree`,
  `Papers.arxiv_2408_05424.figTwoGraph_maxDegree`, `Papers.arxiv_2408_05424.figTwoGraph_minDegree`,
  `Papers.arxiv_2408_05424.figTwoGraph_card_edgeFinset`,
  `Papers.arxiv_2408_05424.figTwoGraph_equalDegEdgeCount`,
  `Papers.arxiv_2408_05424.figTwoGraph_isInGammaTwo`,
  `Papers.arxiv_2408_05424.figTwoGraph_not_isRegular`,
  `Papers.arxiv_2408_05424.figTwoGraph_not_isSemiregularBipartite`,
  `Papers.arxiv_2408_05424.figTwoGraph_eq_equalDeg_bound`,
  `Papers.arxiv_2408_05424.figTwoGraph_inverseSymmetricDivisionDegIndex`.
- **Figure 3 ($H_3 \in \Gamma_3$, 30 vertices, 162 edges)**: `figThreeGraph`,
  `Papers.arxiv_2408_05424.figThreeGraph_connected`,
  `Papers.arxiv_2408_05424.figThreeGraph_degree_inl`,
  `Papers.arxiv_2408_05424.figThreeGraph_degree_inr_inl`,
  `Papers.arxiv_2408_05424.figThreeGraph_degree_inr_inr`,
  `Papers.arxiv_2408_05424.figThreeGraph_maxDegree`,
  `Papers.arxiv_2408_05424.figThreeGraph_minDegree`,
  `Papers.arxiv_2408_05424.figThreeGraph_card_edgeFinset`,
  `Papers.arxiv_2408_05424.figThreeGraph_isInGammaThree`,
  `Papers.arxiv_2408_05424.figThreeGraph_not_isRegular`,
  `Papers.arxiv_2408_05424.figThreeGraph_not_isSemiregularBipartite`,
  `Papers.arxiv_2408_05424.figThreeGraph_forall_edgeDegRatio_eq`,
  `Papers.arxiv_2408_05424.figThreeGraph_eq_zagreb_forgotten_bound`,
  `Papers.arxiv_2408_05424.figThreeGraph_firstZagrebIndex`,
  `Papers.arxiv_2408_05424.figThreeGraph_forgottenIndex`,
  `Papers.arxiv_2408_05424.figThreeGraph_inverseSymmetricDivisionDegIndex`.

## Source correspondence

Corresponds to `main.tex`:
- Figure 1 (lines 254–315) and Theorem 2.4 (lower bound, lines 319–371):
  `Papers.arxiv_2408_05424.figOneGraph` and its degree, membership, and equality theorems.
- Figure 2 (lines 373–441) and Theorem 2.6 (upper bound, lines 452–499):
  `Papers.arxiv_2408_05424.figTwoGraph` and its degree, membership, and equality theorems.
- Figure 3 (lines 579–853), Lemma 3.6 (lines 855–910), and Theorem 3.8
  (lines 918–945): `Papers.arxiv_2408_05424.figThreeGraph` and its degree, membership, edge
  degree-ratio, and equality theorems.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2408_05424

open SimpleGraph

/-! ### 1. Figure 1: Explicit Extremal Graph $H_1 \in \Gamma_1$ (19 Vertices) -/

section FigureOne

/-- Explicit `19`-vertex extremal graph $H_1 \in \Gamma_1$ on `Fin 12 ⊕ (Fin 4 ⊕ Fin 3)`:
middle vertices `Sum.inl i` (`i : Fin 12`) have degree `2`, top vertices
`Sum.inr (Sum.inl j)` (`j : Fin 4`) are adjacent to `3 * j, 3 * j + 1, 3 * j + 2` (degree `3`),
and bottom vertices `Sum.inr (Sum.inr k)` (`k : Fin 3`) are adjacent to
`4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3` (degree `4`). -/
def figOneGraph : SimpleGraph (Fin 12 ⊕ (Fin 4 ⊕ Fin 3)) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr (Sum.inl j) => i.val / 3 = j.val
    | Sum.inr (Sum.inl j), Sum.inl i => i.val / 3 = j.val
    | Sum.inl i, Sum.inr (Sum.inr k) => i.val / 4 = k.val
    | Sum.inr (Sum.inr k), Sum.inl i => i.val / 4 = k.val
    | _, _ => False
  symm := ⟨fun {u v} h ↦ by
    rcases u with i | (j | k) <;> rcases v with i' | (j' | k') <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with i | (j | k) <;> exact h⟩

/-- Decidable adjacency relation for `SimpleGraph.figOneGraph`. -/
instance : DecidableRel figOneGraph.Adj := fun u v ↦
  match u, v with
  | Sum.inl i, Sum.inr (Sum.inl j) => decidable_of_iff (i.val / 3 = j.val) Iff.rfl
  | Sum.inr (Sum.inl j), Sum.inl i => decidable_of_iff (i.val / 3 = j.val) Iff.rfl
  | Sum.inl i, Sum.inr (Sum.inr k) => decidable_of_iff (i.val / 4 = k.val) Iff.rfl
  | Sum.inr (Sum.inr k), Sum.inl i => decidable_of_iff (i.val / 4 = k.val) Iff.rfl
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => isFalse id
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => isFalse id
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => isFalse id
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => isFalse id

@[simp]
theorem figOneGraph_adj_inl_inr_inl (i : Fin 12) (j : Fin 4) :
    figOneGraph.Adj (Sum.inl i) (Sum.inr (Sum.inl j)) ↔ i.val / 3 = j.val := Iff.rfl

@[simp]
theorem figOneGraph_adj_inr_inl_inl (j : Fin 4) (i : Fin 12) :
    figOneGraph.Adj (Sum.inr (Sum.inl j)) (Sum.inl i) ↔ i.val / 3 = j.val := Iff.rfl

@[simp]
theorem figOneGraph_adj_inl_inr_inr (i : Fin 12) (k : Fin 3) :
    figOneGraph.Adj (Sum.inl i) (Sum.inr (Sum.inr k)) ↔ i.val / 4 = k.val := Iff.rfl

@[simp]
theorem figOneGraph_adj_inr_inr_inl (k : Fin 3) (i : Fin 12) :
    figOneGraph.Adj (Sum.inr (Sum.inr k)) (Sum.inl i) ↔ i.val / 4 = k.val := Iff.rfl

@[simp]
theorem figOneGraph_adj_inl_inl (i₁ i₂ : Fin 12) :
    ¬ figOneGraph.Adj (Sum.inl i₁) (Sum.inl i₂) := id

@[simp]
theorem figOneGraph_adj_inr_inr (a b : Fin 4 ⊕ Fin 3) :
    ¬ figOneGraph.Adj (Sum.inr a) (Sum.inr b) := by
  rcases a with j | k <;> rcases b with j' | k' <;> exact id

/-- Every middle vertex `Sum.inl i` of `figOneGraph` has degree `2`. -/
theorem figOneGraph_degree_inl (i : Fin 12) : figOneGraph.degree (Sum.inl i) = 2 := by
  rw [← card_neighborSet_eq_degree]
  have e : ↥(figOneGraph.neighborSet (Sum.inl i)) ≃ Fin 2 :=
    { toFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl _ => False.elim (by simp at hv)
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr _) => 1
      invFun := fun r ↦ match r with
        | 0 => ⟨Sum.inr (Sum.inl ⟨i.val / 3, by omega⟩), by simp⟩
        | 1 => ⟨Sum.inr (Sum.inr ⟨i.val / 4, by omega⟩), by simp⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with i' | (j | k)
        · simp at hv
        · rw [mem_neighborSet, figOneGraph_adj_inl_inr_inl] at hv
          exact Subtype.ext (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hv))
        · rw [mem_neighborSet, figOneGraph_adj_inl_inr_inr] at hv
          exact Subtype.ext (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext hv))
      right_inv := fun r ↦ by fin_cases r <;> rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin 2)

/-- Every top vertex `Sum.inr (Sum.inl j)` of `figOneGraph` has degree `3`. -/
theorem figOneGraph_degree_inr_inl (j : Fin 4) :
    figOneGraph.degree (Sum.inr (Sum.inl j)) = 3 := by
  rw [← card_neighborSet_eq_degree]
  have e : ↥(figOneGraph.neighborSet (Sum.inr (Sum.inl j))) ≃ Fin 3 :=
    { toFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl i => ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
        | Sum.inr _ => False.elim (by simp at hv)
      invFun := fun r ↦
        ⟨Sum.inl ⟨3 * j.val + r.val, by omega⟩, by simp; omega⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with i | (j' | k')
        · rw [mem_neighborSet, figOneGraph_adj_inr_inl_inl] at hv
          exact Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp only; omega)))
        · simp at hv
        · simp at hv
      right_inv := fun r ↦ Fin.ext (by dsimp only; omega) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin 3)

/-- Every bottom vertex `Sum.inr (Sum.inr k)` of `figOneGraph` has degree `4`. -/
theorem figOneGraph_degree_inr_inr (k : Fin 3) :
    figOneGraph.degree (Sum.inr (Sum.inr k)) = 4 := by
  rw [← card_neighborSet_eq_degree]
  have e : ↥(figOneGraph.neighborSet (Sum.inr (Sum.inr k))) ≃ Fin 4 :=
    { toFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl i => ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
        | Sum.inr _ => False.elim (by simp at hv)
      invFun := fun r ↦
        ⟨Sum.inl ⟨4 * k.val + r.val, by omega⟩, by simp; omega⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with i | (j' | k')
        · rw [mem_neighborSet, figOneGraph_adj_inr_inr_inl] at hv
          exact Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp only; omega)))
        · simp at hv
        · simp at hv
      right_inv := fun r ↦ Fin.ext (by dsimp only; omega) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin 4)

private lemma figOneGraph_reachable_inl_zero (i : Fin 12) :
    figOneGraph.Reachable (Sum.inl 0) (Sum.inl i) := by
  have h0b0 : figOneGraph.Adj (Sum.inl 0) (Sum.inr (Sum.inr 0)) := by simp
  have hb03 : figOneGraph.Adj (Sum.inr (Sum.inr 0)) (Sum.inl 3) := by simp
  have h3t1 : figOneGraph.Adj (Sum.inl 3) (Sum.inr (Sum.inl 1)) := by simp
  have ht14 : figOneGraph.Adj (Sum.inr (Sum.inl 1)) (Sum.inl 4) := by simp
  have h4b1 : figOneGraph.Adj (Sum.inl 4) (Sum.inr (Sum.inr 1)) := by simp
  have hb16 : figOneGraph.Adj (Sum.inr (Sum.inr 1)) (Sum.inl 6) := by simp
  have h6t2 : figOneGraph.Adj (Sum.inl 6) (Sum.inr (Sum.inl 2)) := by simp
  have ht28 : figOneGraph.Adj (Sum.inr (Sum.inl 2)) (Sum.inl 8) := by simp
  have h8b2 : figOneGraph.Adj (Sum.inl 8) (Sum.inr (Sum.inr 2)) := by simp
  have hr3 : figOneGraph.Reachable (Sum.inl 0) (Sum.inl 3) :=
    h0b0.reachable.trans hb03.reachable
  have hr4 : figOneGraph.Reachable (Sum.inl 0) (Sum.inl 4) :=
    hr3.trans (h3t1.reachable.trans ht14.reachable)
  have hr6 : figOneGraph.Reachable (Sum.inl 0) (Sum.inl 6) :=
    hr4.trans (h4b1.reachable.trans hb16.reachable)
  have hr8 : figOneGraph.Reachable (Sum.inl 0) (Sum.inl 8) :=
    hr6.trans (h6t2.reachable.trans ht28.reachable)
  fin_cases i
  · exact Reachable.refl _
  · exact h0b0.reachable.trans
      (Adj.reachable (by simp : figOneGraph.Adj (Sum.inr (Sum.inr 0)) (Sum.inl 1)))
  · exact h0b0.reachable.trans
      (Adj.reachable (by simp : figOneGraph.Adj (Sum.inr (Sum.inr 0)) (Sum.inl 2)))
  · exact hr3
  · exact hr4
  · exact hr3.trans (h3t1.reachable.trans
      (Adj.reachable (by simp : figOneGraph.Adj (Sum.inr (Sum.inl 1)) (Sum.inl 5))))
  · exact hr6
  · exact hr4.trans (h4b1.reachable.trans
      (Adj.reachable (by simp : figOneGraph.Adj (Sum.inr (Sum.inr 1)) (Sum.inl 7))))
  · exact hr8
  · exact hr8.trans (h8b2.reachable.trans
      (Adj.reachable (by simp : figOneGraph.Adj (Sum.inr (Sum.inr 2)) (Sum.inl 9))))
  · exact hr8.trans (h8b2.reachable.trans
      (Adj.reachable (by simp : figOneGraph.Adj (Sum.inr (Sum.inr 2)) (Sum.inl 10))))
  · exact hr8.trans (h8b2.reachable.trans
      (Adj.reachable (by simp : figOneGraph.Adj (Sum.inr (Sum.inr 2)) (Sum.inl 11))))

/-- The `19`-vertex graph `figOneGraph` is connected. -/
theorem figOneGraph_connected : figOneGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl 0, fun v ↦ ?_⟩
  rcases v with i | (j | k)
  · exact figOneGraph_reachable_inl_zero i
  · exact (figOneGraph_reachable_inl_zero ⟨3 * j.val, by omega⟩).trans
      (Adj.reachable (by simp))
  · exact (figOneGraph_reachable_inl_zero ⟨4 * k.val, by omega⟩).trans
      (Adj.reachable (by simp))

/-- The maximum degree of `figOneGraph` is `4`. -/
theorem figOneGraph_maxDegree : figOneGraph.maxDegree = 4 := by
  refine le_antisymm (figOneGraph.maxDegree_le_of_forall_degree_le 4 fun v ↦ ?_) ?_
  · rcases v with i | (j | k)
    · rw [figOneGraph_degree_inl]; omega
    · rw [figOneGraph_degree_inr_inl]; omega
    · rw [figOneGraph_degree_inr_inr]
  · have h4 : figOneGraph.degree (Sum.inr (Sum.inr 0)) = 4 := figOneGraph_degree_inr_inr 0
    have hle := figOneGraph.degree_le_maxDegree (Sum.inr (Sum.inr 0))
    omega

/-- The minimum degree of `figOneGraph` is `2`. -/
theorem figOneGraph_minDegree : figOneGraph.minDegree = 2 := by
  refine le_antisymm ?_ (figOneGraph.le_minDegree_of_forall_le_degree 2 fun v ↦ ?_)
  · have h2 : figOneGraph.degree (Sum.inl 0) = 2 := figOneGraph_degree_inl 0
    have hle := figOneGraph.minDegree_le_degree (Sum.inl 0)
    omega
  · rcases v with i | (j | k)
    · rw [figOneGraph_degree_inl]
    · rw [figOneGraph_degree_inr_inl]; omega
    · rw [figOneGraph_degree_inr_inr]; omega

/-- The `19`-vertex graph `figOneGraph` has `24` edges. -/
theorem figOneGraph_card_edgeFinset : #figOneGraph.edgeFinset = 24 := by
  have h2 := figOneGraph.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h2
  simp only [figOneGraph_degree_inl, figOneGraph_degree_inr_inl, figOneGraph_degree_inr_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- The graph `figOneGraph` has `12` edges with endpoint degrees `(4, 2)`. -/
theorem figOneGraph_maxMinEdgeCount : maxMinEdgeCount figOneGraph = 12 := by
  rw [maxMinEdgeCount_def]
  refine (Finset.card_bij (s := (Finset.univ : Finset (Fin 12)))
    (fun i _ ↦ s(Sum.inl i, Sum.inr (Sum.inr ⟨i.val / 4, by omega⟩))) ?_ ?_ ?_).symm.trans
    (by simp)
  · intro i _
    simp only [Finset.mem_filter, mem_edgeFinset, edgeDegPair_mk, figOneGraph_degree_inl,
      figOneGraph_degree_inr_inr, figOneGraph_maxDegree, figOneGraph_minDegree]
    exact ⟨by simp, rfl⟩
  · intro i₁ _ i₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · exact absurd h1 (by simp)
  · intro e he
    obtain ⟨heG, hdeg⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ u v =>
      have hadj : figOneGraph.Adj u v := figOneGraph.mem_edgeFinset.mp heG
      rw [figOneGraph_maxDegree, figOneGraph_minDegree,
        edgeDegPair_eq_iff_of_le figOneGraph (by omega)] at hdeg
      rcases u with i | (j | k) <;> rcases v with i' | (j' | k')
      · simp at hadj
      · simp [figOneGraph_degree_inl, figOneGraph_degree_inr_inl] at hdeg
      · rw [figOneGraph_adj_inl_inr_inr] at hadj
        refine ⟨i, Finset.mem_univ i, ?_⟩
        have hk : (⟨i.val / 4, by omega⟩ : Fin 3) = k' := Fin.ext hadj
        rw [hk]
      · simp [figOneGraph_degree_inl, figOneGraph_degree_inr_inl] at hdeg
      · simp at hadj
      · simp at hadj
      · rw [figOneGraph_adj_inr_inr_inl] at hadj
        refine ⟨i', Finset.mem_univ i', ?_⟩
        have hk : (⟨i'.val / 4, by omega⟩ : Fin 3) = k := Fin.ext hadj
        rw [hk, Sym2.eq_swap]
      · simp at hadj
      · simp at hadj

/-- The `19`-vertex graph `figOneGraph` belongs to the extremal class $\Gamma_1$. -/
theorem figOneGraph_isInGammaOne : IsInGammaOne figOneGraph := by
  rw [isInGammaOne_iff, figOneGraph_maxMinEdgeCount, figOneGraph_card_edgeFinset,
    figOneGraph_maxDegree, figOneGraph_minDegree]
  refine ⟨figOneGraph_connected, by omega, by omega, fun e he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
    have hadj : figOneGraph.Adj u v := figOneGraph.mem_edgeFinset.mp he
    rw [edgeDegPair_mk]
    rcases u with i | (j | k) <;> rcases v with i' | (j' | k')
    · simp at hadj
    · right; simp [figOneGraph_degree_inl, figOneGraph_degree_inr_inl]
    · left; simp [figOneGraph_degree_inl, figOneGraph_degree_inr_inr]
    · right; simp [figOneGraph_degree_inl, figOneGraph_degree_inr_inl]
    · simp at hadj
    · simp at hadj
    · left; simp [figOneGraph_degree_inl, figOneGraph_degree_inr_inr]
    · simp at hadj
    · simp at hadj

/-- The graph `figOneGraph` is not regular. -/
theorem figOneGraph_not_isRegular : ¬ figOneGraph.IsRegular :=
  figOneGraph_isInGammaOne.not_isRegular

/-- The graph `figOneGraph` is not semiregular bipartite. -/
theorem figOneGraph_not_isSemiregularBipartite : ¬ figOneGraph.IsSemiregularBipartiteGraph :=
  figOneGraph_isInGammaOne.not_isSemiregularBipartite

/-- The graph `figOneGraph` attains equality in the `(Δ, δ, m, ℓ)` lower bound on $ISDD$. -/
theorem figOneGraph_eq_maxMin_bound :
    isddWeight (figOneGraph.maxDegree : ℝ) (figOneGraph.minDegree : ℝ) *
          (maxMinEdgeCount figOneGraph : ℝ) +
        isddWeight ((figOneGraph.maxDegree : ℝ) - 1) (figOneGraph.minDegree : ℝ) *
          ((#figOneGraph.edgeFinset : ℝ) - (maxMinEdgeCount figOneGraph : ℝ)) =
      figOneGraph.inverseSymmetricDivisionDegIndex := by
  have hne : figOneGraph.edgeFinset.Nonempty := by
    rw [← Finset.card_pos, figOneGraph_card_edgeFinset]
    omega
  exact (Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff
    figOneGraph_connected hne).mpr (Or.inr (Or.inr (Or.inl figOneGraph_isInGammaOne)))

/-- Exact evaluation $ISDD(H_1) = 672 / 65$. -/
theorem figOneGraph_inverseSymmetricDivisionDegIndex :
    figOneGraph.inverseSymmetricDivisionDegIndex = 672 / 65 := by
  rw [figOneGraph_isInGammaOne.inverseSymmetricDivisionDegIndex_eq, figOneGraph_maxDegree,
    figOneGraph_minDegree, figOneGraph_maxMinEdgeCount, figOneGraph_card_edgeFinset]
  norm_num

end FigureOne

/-! ### 2. Figure 2: Explicit Extremal Graph $H_2 \in \Gamma_2$ (14 Vertices) -/

section FigureTwo

/-- Explicit `14`-vertex extremal graph $H_2 \in \Gamma_2$ on `Fin 14`: vertices `0..9` have
degree `5` (forming $K_4$ on `{0..3}` and $K_{3,3}$ between `{4, 6, 8}` and `{5, 7, 9}`) and
vertices `10..13` have degree `6` (with top edges `10-11`, `12-13` and cross neighborhoods
`10 ~ {0,1,2,3,4}`, `11 ~ {2,3,6,8,9}`, `12 ~ {0,1,4,5,7}`, `13 ~ {5,6,7,8,9}`). -/
def figTwoGraph : SimpleGraph (Fin 14) where
  Adj u v :=
    (u.val < 4 ∧ v.val < 4 ∧ u ≠ v) ∨
      (4 ≤ u.val ∧ u.val < 10 ∧ 4 ≤ v.val ∧ v.val < 10 ∧ u.val % 2 ≠ v.val % 2) ∨
      ((u = 10 ∧ v = 11) ∨ (u = 11 ∧ v = 10) ∨ (u = 12 ∧ v = 13) ∨ (u = 13 ∧ v = 12)) ∨
      ((u = 10 ∧ v.val ≤ 4) ∨ (u = 11 ∧ (v = 2 ∨ v = 3 ∨ v = 6 ∨ v = 8 ∨ v = 9)) ∨
        (u = 12 ∧ (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5 ∨ v = 7)) ∨
        (u = 13 ∧ 5 ≤ v.val ∧ v.val < 10)) ∨
      ((v = 10 ∧ u.val ≤ 4) ∨ (v = 11 ∧ (u = 2 ∨ u = 3 ∨ u = 6 ∨ u = 8 ∨ u = 9)) ∨
        (v = 12 ∧ (u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5 ∨ u = 7)) ∨
        (v = 13 ∧ 5 ≤ u.val ∧ u.val < 10))
  symm := ⟨fun {u v} h ↦ by
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inl ⟨h1.2.1, h1.1, h1.2.2.symm⟩
    · exact Or.inr (Or.inl ⟨h2.2.2.1, h2.2.2.2.1, h2.1, h2.2.1, h2.2.2.2.2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl (by tauto)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨_, _, _, _, hmod⟩ | h | h | h
    · exact hne rfl
    · exact hmod rfl
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega⟩

/-- Decidable adjacency relation for `SimpleGraph.figTwoGraph`. -/
instance : DecidableRel figTwoGraph.Adj := fun u v ↦
  decidable_of_iff
    ((u.val < 4 ∧ v.val < 4 ∧ u ≠ v) ∨
      (4 ≤ u.val ∧ u.val < 10 ∧ 4 ≤ v.val ∧ v.val < 10 ∧ u.val % 2 ≠ v.val % 2) ∨
      ((u = 10 ∧ v = 11) ∨ (u = 11 ∧ v = 10) ∨ (u = 12 ∧ v = 13) ∨ (u = 13 ∧ v = 12)) ∨
      ((u = 10 ∧ v.val ≤ 4) ∨ (u = 11 ∧ (v = 2 ∨ v = 3 ∨ v = 6 ∨ v = 8 ∨ v = 9)) ∨
        (u = 12 ∧ (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5 ∨ v = 7)) ∨
        (u = 13 ∧ 5 ≤ v.val ∧ v.val < 10)) ∨
      ((v = 10 ∧ u.val ≤ 4) ∨ (v = 11 ∧ (u = 2 ∨ u = 3 ∨ u = 6 ∨ u = 8 ∨ u = 9)) ∨
        (v = 12 ∧ (u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5 ∨ u = 7)) ∨
        (v = 13 ∧ 5 ≤ u.val ∧ u.val < 10)))
    Iff.rfl

/-- Every vertex `v : Fin 14` of `figTwoGraph` has degree `5` if `v < 10` and `6` if `10 ≤ v`. -/
theorem figTwoGraph_degree (v : Fin 14) :
    figTwoGraph.degree v = if v.val < 10 then 5 else 6 := by
  fin_cases v <;> decide

/-- The `14`-vertex graph `figTwoGraph` is connected. -/
theorem figTwoGraph_connected : figTwoGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨10, fun v ↦ ?_⟩
  have h10_0 : figTwoGraph.Adj 10 0 := by decide
  have h10_11 : figTwoGraph.Adj 10 11 := by decide
  have h0_12 : figTwoGraph.Adj 0 12 := by decide
  have hr11 : figTwoGraph.Reachable 10 11 := h10_11.reachable
  have hr12 : figTwoGraph.Reachable 10 12 := h10_0.reachable.trans h0_12.reachable
  fin_cases v
  · exact h10_0.reachable
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact hr12.trans (Adj.reachable (by decide : figTwoGraph.Adj 12 5))
  · exact hr11.trans (Adj.reachable (by decide : figTwoGraph.Adj 11 6))
  · exact hr12.trans (Adj.reachable (by decide : figTwoGraph.Adj 12 7))
  · exact hr11.trans (Adj.reachable (by decide : figTwoGraph.Adj 11 8))
  · exact hr11.trans (Adj.reachable (by decide : figTwoGraph.Adj 11 9))
  · exact Reachable.refl 10
  · exact hr11
  · exact hr12
  · exact hr12.trans (Adj.reachable (by decide : figTwoGraph.Adj 12 13))

/-- The maximum degree of `figTwoGraph` is `6`. -/
theorem figTwoGraph_maxDegree : figTwoGraph.maxDegree = 6 := by
  refine le_antisymm (figTwoGraph.maxDegree_le_of_forall_degree_le 6 fun v ↦ ?_) ?_
  · rw [figTwoGraph_degree]
    split_ifs <;> omega
  · have h10 : figTwoGraph.degree 10 = 6 := by rw [figTwoGraph_degree]; decide
    rw [← h10]
    exact figTwoGraph.degree_le_maxDegree 10

/-- The minimum degree of `figTwoGraph` is `5`. -/
theorem figTwoGraph_minDegree : figTwoGraph.minDegree = 5 := by
  refine le_antisymm ?_ (figTwoGraph.le_minDegree_of_forall_le_degree 5 fun v ↦ ?_)
  · have h0 : figTwoGraph.degree 0 = 5 := by rw [figTwoGraph_degree]; decide
    rw [← h0]
    exact figTwoGraph.minDegree_le_degree 0
  · rw [figTwoGraph_degree]
    split_ifs <;> omega

/-- The `14`-vertex graph `figTwoGraph` has `37` edges. -/
theorem figTwoGraph_card_edgeFinset : #figTwoGraph.edgeFinset = 37 := by
  have h2 := figTwoGraph.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin 14, figTwoGraph.degree v = 74 := by
    rw [Finset.sum_congr rfl fun v _ ↦ figTwoGraph_degree v]
    decide
  omega

/-- The graph `figTwoGraph` has `17` edges joining equal-degree endpoints. -/
theorem figTwoGraph_equalDegEdgeCount : equalDegEdgeCount figTwoGraph = 17 := by
  rw [equalDegEdgeCount_eq_card_filter_adj]
  have hcongr :
      #((Finset.univ : Finset (Sym2 (Fin 14))).filter fun e ↦
          Sym2.lift ⟨fun u v ↦ decide (figTwoGraph.Adj u v ∧
            figTwoGraph.degree u = figTwoGraph.degree v),
            fun _ _ ↦ by simp only [adj_comm, eq_comm]⟩ e = true) =
        #((Finset.univ : Finset (Sym2 (Fin 14))).filter fun e ↦
          Sym2.lift ⟨fun u v ↦ decide (figTwoGraph.Adj u v ∧
            (u.val < 10 ↔ v.val < 10)),
            fun _ _ ↦ by simp only [adj_comm, iff_comm]⟩ e = true) :=
    congrArg Finset.card <| Finset.filter_congr fun e _ ↦ by
      induction e using Sym2.ind with | _ u v =>
        simp only [Sym2.lift_mk, decide_eq_true_eq, figTwoGraph_degree]
        by_cases hu : u.val < 10 <;> by_cases hv : v.val < 10 <;> simp [hu, hv]
  rw [hcongr]
  decide

/-- The `14`-vertex graph `figTwoGraph` belongs to the extremal class $\Gamma_2$. -/
theorem figTwoGraph_isInGammaTwo : IsInGammaTwo figTwoGraph := by
  rw [isInGammaTwo_iff, figTwoGraph_equalDegEdgeCount, figTwoGraph_card_edgeFinset,
    figTwoGraph_maxDegree]
  refine ⟨figTwoGraph_connected, by omega, by omega, fun e _ ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
    rw [edgeDegPair_mk, figTwoGraph_degree u, figTwoGraph_degree v]
    split_ifs <;> simp

/-- The graph `figTwoGraph` is not regular. -/
theorem figTwoGraph_not_isRegular : ¬ figTwoGraph.IsRegular :=
  figTwoGraph_isInGammaTwo.not_isRegular

/-- The graph `figTwoGraph` is not semiregular bipartite. -/
theorem figTwoGraph_not_isSemiregularBipartite : ¬ figTwoGraph.IsSemiregularBipartiteGraph :=
  figTwoGraph_isInGammaTwo.not_isSemiregularBipartite

/-- The graph `figTwoGraph` attains equality in the `(Δ, m, k)` upper bound on $ISDD$. -/
theorem figTwoGraph_eq_equalDeg_bound :
    figTwoGraph.inverseSymmetricDivisionDegIndex =
      (equalDegEdgeCount figTwoGraph : ℝ) / 2 +
        isddWeight (figTwoGraph.maxDegree : ℝ) ((figTwoGraph.maxDegree : ℝ) - 1) *
          ((#figTwoGraph.edgeFinset : ℝ) - (equalDegEdgeCount figTwoGraph : ℝ)) :=
  (Connected.inverseSymmetricDivisionDegIndex_eq_equalDeg_bound_iff figTwoGraph_connected).mpr
    (Or.inr (Or.inr figTwoGraph_isInGammaTwo))

/-- Exact evaluation $ISDD(H_2) = 2237 / 122$. -/
theorem figTwoGraph_inverseSymmetricDivisionDegIndex :
    figTwoGraph.inverseSymmetricDivisionDegIndex = 2237 / 122 := by
  rw [figTwoGraph_isInGammaTwo.inverseSymmetricDivisionDegIndex_eq, figTwoGraph_equalDegEdgeCount,
    figTwoGraph_maxDegree, figTwoGraph_card_edgeFinset]
  norm_num

end FigureTwo

/-! ### 3. Figure 3: Explicit Extremal Graph $H_3 \in \Gamma_3$ (30 Vertices) -/

section FigureThree

/-- Explicit `30`-vertex bipartite extremal graph $H_3 \in \Gamma_3$ on
`Fin 9 ⊕ (Fin 9 ⊕ Fin 12)`: part `U` consists of `Sum.inl j` (`j : Fin 9`, degree `18`), and part
`W` consists of `Sum.inr (Sum.inl i)` (`i : Fin 9`, adjacent to `u_j` iff
`(j + 9 - i) % 9 < 6`, degree `6`) and `Sum.inr (Sum.inr k)` (`k : Fin 12`, adjacent to all `u_j`,
degree `9`). -/
def figThreeGraph : SimpleGraph (Fin 9 ⊕ (Fin 9 ⊕ Fin 12)) where
  Adj u v := match u, v with
    | Sum.inl j, Sum.inr (Sum.inl i) => (j.val + 9 - i.val) % 9 < 6
    | Sum.inr (Sum.inl i), Sum.inl j => (j.val + 9 - i.val) % 9 < 6
    | Sum.inl _, Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inr _), Sum.inl _ => True
    | _, _ => False
  symm := ⟨fun {u v} h ↦ by
    rcases u with j | (i | k) <;> rcases v with j' | (i' | k') <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with j | (i | k) <;> exact h⟩

/-- Decidable adjacency relation for `SimpleGraph.figThreeGraph`. -/
instance : DecidableRel figThreeGraph.Adj := fun u v ↦
  match u, v with
  | Sum.inl j, Sum.inr (Sum.inl i) => decidable_of_iff ((j.val + 9 - i.val) % 9 < 6) Iff.rfl
  | Sum.inr (Sum.inl i), Sum.inl j => decidable_of_iff ((j.val + 9 - i.val) % 9 < 6) Iff.rfl
  | Sum.inl _, Sum.inr (Sum.inr _) => isTrue trivial
  | Sum.inr (Sum.inr _), Sum.inl _ => isTrue trivial
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => isFalse id
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => isFalse id
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => isFalse id
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => isFalse id

@[simp]
theorem figThreeGraph_adj_inl_inr_inl (j i : Fin 9) :
    figThreeGraph.Adj (Sum.inl j) (Sum.inr (Sum.inl i)) ↔ (j.val + 9 - i.val) % 9 < 6 :=
  Iff.rfl

@[simp]
theorem figThreeGraph_adj_inr_inl_inl (i j : Fin 9) :
    figThreeGraph.Adj (Sum.inr (Sum.inl i)) (Sum.inl j) ↔ (j.val + 9 - i.val) % 9 < 6 :=
  Iff.rfl

@[simp]
theorem figThreeGraph_adj_inl_inr_inr (j : Fin 9) (k : Fin 12) :
    figThreeGraph.Adj (Sum.inl j) (Sum.inr (Sum.inr k)) := trivial

@[simp]
theorem figThreeGraph_adj_inr_inr_inl (k : Fin 12) (j : Fin 9) :
    figThreeGraph.Adj (Sum.inr (Sum.inr k)) (Sum.inl j) := trivial

@[simp]
theorem figThreeGraph_adj_inl_inl (j₁ j₂ : Fin 9) :
    ¬ figThreeGraph.Adj (Sum.inl j₁) (Sum.inl j₂) := id

@[simp]
theorem figThreeGraph_adj_inr_inr (a b : Fin 9 ⊕ Fin 12) :
    ¬ figThreeGraph.Adj (Sum.inr a) (Sum.inr b) := by
  rcases a with i | k <;> rcases b with i' | k' <;> exact id

/-- Every vertex `Sum.inl j` (`u_1..u_9`) in `figThreeGraph` has degree `18`. -/
theorem figThreeGraph_degree_inl (j : Fin 9) : figThreeGraph.degree (Sum.inl j) = 18 := by
  rw [← card_neighborSet_eq_degree]
  have e : ↥(figThreeGraph.neighborSet (Sum.inl j)) ≃ Fin 6 ⊕ Fin 12 :=
    { toFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl _ => False.elim (by simp at hv)
        | Sum.inr (Sum.inl i) =>
          Sum.inl ⟨(j.val + 9 - i.val) % 9, by
            rw [mem_neighborSet, figThreeGraph_adj_inl_inr_inl] at hv
            exact hv⟩
        | Sum.inr (Sum.inr k) => Sum.inr k
      invFun := fun x ↦ match x with
        | Sum.inl r =>
          ⟨Sum.inr (Sum.inl ⟨(j.val + 9 - r.val) % 9, Nat.mod_lt _ (by omega)⟩),
            by rw [mem_neighborSet, figThreeGraph_adj_inl_inr_inl]; dsimp only; omega⟩
        | Sum.inr k => ⟨Sum.inr (Sum.inr k), by simp⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with j' | (i | k)
        · simp at hv
        · rw [mem_neighborSet, figThreeGraph_adj_inl_inr_inl] at hv
          exact Subtype.ext (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega)))
        · rfl
      right_inv := fun x ↦ by
        rcases x with r | k
        · exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
        · rfl }
  exact (Fintype.card_congr e).trans (by simp)

/-- Every vertex `Sum.inr (Sum.inl i)` (`v_1..v_9`) in `figThreeGraph` has degree `6`. -/
theorem figThreeGraph_degree_inr_inl (i : Fin 9) :
    figThreeGraph.degree (Sum.inr (Sum.inl i)) = 6 := by
  rw [← card_neighborSet_eq_degree]
  have e : ↥(figThreeGraph.neighborSet (Sum.inr (Sum.inl i))) ≃ Fin 6 :=
    { toFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl j =>
          ⟨(j.val + 9 - i.val) % 9, by
            rw [mem_neighborSet, figThreeGraph_adj_inr_inl_inl] at hv
            exact hv⟩
        | Sum.inr _ => False.elim (by simp at hv)
      invFun := fun r ↦
        ⟨Sum.inl ⟨(i.val + r.val) % 9, Nat.mod_lt _ (by omega)⟩,
          by rw [mem_neighborSet, figThreeGraph_adj_inr_inl_inl]; dsimp only; omega⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with j | (i' | k')
        · rw [mem_neighborSet, figThreeGraph_adj_inr_inl_inl] at hv
          exact Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp only; omega)))
        · simp at hv
        · simp at hv
      right_inv := fun r ↦ Fin.ext (by dsimp only; omega) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin 6)

/-- Every vertex `Sum.inr (Sum.inr k)` (`v_{10}..v_{21}`) in `figThreeGraph` has degree `9`. -/
theorem figThreeGraph_degree_inr_inr (k : Fin 12) :
    figThreeGraph.degree (Sum.inr (Sum.inr k)) = 9 := by
  rw [← card_neighborSet_eq_degree]
  have e : ↥(figThreeGraph.neighborSet (Sum.inr (Sum.inr k))) ≃ Fin 9 :=
    { toFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl j => j
        | Sum.inr _ => False.elim (by simp at hv)
      invFun := fun j ↦ ⟨Sum.inl j, by simp⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with j | (i | k')
        · rfl
        · simp at hv
        · simp at hv
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin 9)

/-- The `30`-vertex graph `figThreeGraph` is connected. -/
theorem figThreeGraph_connected : figThreeGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inr (Sum.inr 0), fun v ↦ ?_⟩
  rcases v with j | (i | k)
  · exact Adj.reachable (by simp)
  · have h1 : figThreeGraph.Adj (Sum.inr (Sum.inr 0)) (Sum.inl i) := by simp
    have h2 : figThreeGraph.Adj (Sum.inl i) (Sum.inr (Sum.inl i)) := by
      rw [figThreeGraph_adj_inl_inr_inl]; omega
    exact h1.reachable.trans h2.reachable
  · have h1 : figThreeGraph.Adj (Sum.inr (Sum.inr 0)) (Sum.inl 0) := by simp
    have h2 : figThreeGraph.Adj (Sum.inl 0) (Sum.inr (Sum.inr k)) := by simp
    exact h1.reachable.trans h2.reachable

/-- The maximum degree of `figThreeGraph` is `18`. -/
theorem figThreeGraph_maxDegree : figThreeGraph.maxDegree = 18 := by
  refine le_antisymm (figThreeGraph.maxDegree_le_of_forall_degree_le 18 fun v ↦ ?_) ?_
  · rcases v with j | (i | k)
    · rw [figThreeGraph_degree_inl]
    · rw [figThreeGraph_degree_inr_inl]; omega
    · rw [figThreeGraph_degree_inr_inr]; omega
  · have h18 : figThreeGraph.degree (Sum.inl 0) = 18 := figThreeGraph_degree_inl 0
    have hle := figThreeGraph.degree_le_maxDegree (Sum.inl 0)
    omega

/-- The minimum degree of `figThreeGraph` is `6`. -/
theorem figThreeGraph_minDegree : figThreeGraph.minDegree = 6 := by
  refine le_antisymm ?_ (figThreeGraph.le_minDegree_of_forall_le_degree 6 fun v ↦ ?_)
  · have h6 : figThreeGraph.degree (Sum.inr (Sum.inl 0)) = 6 := figThreeGraph_degree_inr_inl 0
    have hle := figThreeGraph.minDegree_le_degree (Sum.inr (Sum.inl 0))
    omega
  · rcases v with j | (i | k)
    · rw [figThreeGraph_degree_inl]; omega
    · rw [figThreeGraph_degree_inr_inl]
    · rw [figThreeGraph_degree_inr_inr]; omega

/-- The `30`-vertex graph `figThreeGraph` has `162` edges. -/
theorem figThreeGraph_card_edgeFinset : #figThreeGraph.edgeFinset = 162 := by
  have h2 := figThreeGraph.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h2
  simp only [figThreeGraph_degree_inl, figThreeGraph_degree_inr_inl, figThreeGraph_degree_inr_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- The `30`-vertex graph `figThreeGraph` belongs to the extremal class $\Gamma_3$. -/
theorem figThreeGraph_isInGammaThree : IsInGammaThree figThreeGraph := by
  rw [isInGammaThree_iff]
  refine ⟨figThreeGraph_connected, Set.range Sum.inl, Set.range Sum.inr,
    Set.ext fun v ↦ by rcases v with j | (i | k) <;> simp,
    ⟨Set.disjoint_left.mpr ?_, fun u v huv ↦ ?_⟩, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩ ⟨w, hw⟩
    exact Sum.inl_ne_inr hw.symm
  · rcases u with j | (i | k) <;> rcases v with j' | (i' | k')
    · exact False.elim (by simp at huv)
    · exact Or.inl ⟨⟨j, rfl⟩, ⟨Sum.inl i', rfl⟩⟩
    · exact Or.inl ⟨⟨j, rfl⟩, ⟨Sum.inr k', rfl⟩⟩
    · exact Or.inr ⟨⟨Sum.inl i, rfl⟩, ⟨j', rfl⟩⟩
    · exact False.elim (by simp at huv)
    · exact False.elim (by simp at huv)
    · exact Or.inr ⟨⟨Sum.inr k, rfl⟩, ⟨j', rfl⟩⟩
    · exact False.elim (by simp at huv)
    · exact False.elim (by simp at huv)
  · rintro _ ⟨j, rfl⟩
    rw [figThreeGraph_degree_inl, figThreeGraph_maxDegree]
  · rintro _ ⟨i | k, rfl⟩
    · left
      rw [figThreeGraph_degree_inr_inl, figThreeGraph_minDegree]
    · right
      rw [figThreeGraph_degree_inr_inr, figThreeGraph_maxDegree, figThreeGraph_minDegree]
      norm_num

/-- The graph `figThreeGraph` is not regular. -/
theorem figThreeGraph_not_isRegular : ¬ figThreeGraph.IsRegular := by
  rintro ⟨d, hd⟩
  have h0 := hd (Sum.inl 0)
  have h1 := hd (Sum.inr (Sum.inl 0))
  rw [figThreeGraph_degree_inl] at h0
  rw [figThreeGraph_degree_inr_inl] at h1
  omega

/-- The graph `figThreeGraph` is not semiregular bipartite (having vertex degrees `18`, `6`,
and `9`). -/
theorem figThreeGraph_not_isSemiregularBipartite :
    ¬ figThreeGraph.IsSemiregularBipartiteGraph := by
  rintro ⟨r, s, hrs⟩
  rcases IsSemiregularBipartite.degree_eq_or_eq hrs (Sum.inl 0) with hu | hu <;>
    rcases IsSemiregularBipartite.degree_eq_or_eq hrs (Sum.inr (Sum.inl 0)) with hv | hv <;>
    rcases IsSemiregularBipartite.degree_eq_or_eq hrs (Sum.inr (Sum.inr 0)) with hw | hw
  all_goals
    rw [figThreeGraph_degree_inl] at hu
    rw [figThreeGraph_degree_inr_inl] at hv
    rw [figThreeGraph_degree_inr_inr] at hw
    omega

/-- The edge degree ratio `(d_u + d_v) / (d_u^2 + d_v^2)` is constant across all edges of
`figThreeGraph`. -/
theorem figThreeGraph_forall_edgeDegRatio_eq :
    ∀ e₁ ∈ figThreeGraph.edgeFinset, ∀ e₂ ∈ figThreeGraph.edgeFinset,
      edgeDegRatio figThreeGraph e₁ = edgeDegRatio figThreeGraph e₂ :=
  (Connected.forall_edgeDegRatio_eq_iff figThreeGraph_connected).mpr
    (Or.inr (Or.inr figThreeGraph_isInGammaThree))

/-- The graph `figThreeGraph` attains equality in the $ISDD$–$M_1$–$F$ lower bound. -/
theorem figThreeGraph_eq_zagreb_forgotten_bound :
    figThreeGraph.inverseSymmetricDivisionDegIndex =
      figThreeGraph.firstZagrebIndex ^ 2 / (2 * figThreeGraph.forgottenIndex) -
        (#figThreeGraph.edgeFinset : ℝ) / 2 := by
  have hne : figThreeGraph.edgeFinset.Nonempty := by
    rw [← Finset.card_pos, figThreeGraph_card_edgeFinset]
    omega
  exact (Connected.inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff
    figThreeGraph_connected hne).mpr (Or.inr (Or.inr figThreeGraph_isInGammaThree))

/-- Exact evaluation $M_1(H_3) = 4212$. -/
theorem figThreeGraph_firstZagrebIndex : figThreeGraph.firstZagrebIndex = 4212 := by
  rw [figThreeGraph.firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [figThreeGraph_degree_inl, figThreeGraph_degree_inr_inl, figThreeGraph_degree_inr_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Exact evaluation $F(H_3) = 63180$. -/
theorem figThreeGraph_forgottenIndex : figThreeGraph.forgottenIndex = 63180 := by
  rw [figThreeGraph.forgottenIndex_eq_sum_degree_cube, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [figThreeGraph_degree_inl, figThreeGraph_degree_inr_inl, figThreeGraph_degree_inr_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Exact evaluation $ISDD(H_3) = 297 / 5$. -/
theorem figThreeGraph_inverseSymmetricDivisionDegIndex :
    figThreeGraph.inverseSymmetricDivisionDegIndex = 297 / 5 := by
  have hm : (#figThreeGraph.edgeFinset : ℝ) = 162 := by
    exact_mod_cast figThreeGraph_card_edgeFinset
  rw [figThreeGraph_eq_zagreb_forgotten_bound, figThreeGraph_firstZagrebIndex,
    figThreeGraph_forgottenIndex, hm]
  norm_num

end FigureThree

end Papers.arxiv_2408_05424
