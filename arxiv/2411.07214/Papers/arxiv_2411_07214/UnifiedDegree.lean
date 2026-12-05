module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.UnifiedMatrix

import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Unified Degrees, Trace-Squared Identities, and $2 \times 2$ Principal Minors

Formalizes Section 4 of R. Vishnupriya and R. Rajkumar,
"New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`):

- **Unified degree and minimum unified degree**: `unifiedDegree H S`, `minUnifiedDegree H`,
  coincidence `unifiedDegree H {v} = H.degree v`, attainment, and
  `minUnifiedDegree H ≤ minDegree H`.
- **Singleton row-sum and double-sum identities**: `sum_unifiedMatrix_singleton_row`
  (Lemma 4.1(i)), `sum_verts_sum_unifiedMatrix_singleton_row` (repaired Lemma 4.1(ii)), its
  uniform handshaking specialization, and `lemma4_1_ii_literal_counterexample` witnessing the
  omitted outer sum in the preprint's displayed Lemma 4.1(ii) on $K_2$.
- **Degree-sum identity and quadratic form**: `sum_unifiedIndex_unifiedDegree` (Equation 4.4),
  `sum_sum_unifiedMatrix`, and `sum_sum_unifiedMatrix_eq_sum_unifiedDegree`.
- **Trace-squared and $2 \times 2$ principal-minor formulas**: `sum_sq_unifiedEigenvalues_eq`,
  `sum_sq_unifiedEigenvalues_of_hasNoMultipleEdges`, `sum_sq_unifiedEigenvalues_of_isSimple`
  (Lemma 4.1(iii)), `sum_powersetCard_two_sqrt_abs_principalMinor`,
  `sum_powersetCard_two_sqrt_abs_principalMinor_unifiedMatrix` (Theorem 4.1),
  `principalMinorSum_two_unifiedMatrix`, and `principalMinorSum_two_unifiedMatrix_of_isSimple`.

All results are proved in Lean with standard axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 4 (`\label{sec4}`,
  lines 180--269).

## Formalization Notes

- **Lemma 4.1(ii) (`Part1.tex`, lines 199--204)**: the left-hand side of the displayed identity
  writes $\sum_{v \in V(H)} \mathbf{U}_{\{v\}S'}$ for a fixed column $S'$, omitting the outer
  sum over $S' \in I(H)$. On $K_2$ (`ofSimpleGraph (⊤ : SimpleGraph (Fin 2))`) with $S' = \{0\}$,
  the un-summed expression equals $1 \neq 2 = \sum_{v \in V(K_2)} d_{K_2}(v)$.
-/

@[expose] public section

open scoped Finset BigOperators Matrix

namespace Papers.arxiv_2411_07214

section Section4

variable {V E : Type*}

/-- The unified degree $d_H(S)$ of a subset `S : Finset V`, counting active edges `e ∈ H.edges`
containing `S`. -/
noncomputable def unifiedDegree (H : MultiHypergraph V E) (S : Finset V) : ℕ :=
  #(@Finset.filter E (fun e ↦ S ⊆ H.inc e) (Classical.decPred _) H.edges)

/-- Definitional unfolding of `unifiedDegree`. -/
lemma unifiedDegree_def (H : MultiHypergraph V E) (S : Finset V) :
    unifiedDegree H S =
      #(@Finset.filter E (fun e ↦ S ⊆ H.inc e) (Classical.decPred _) H.edges) := rfl

/-- For every singleton `{v}`, `unifiedDegree H {v} = H.degree v`. -/
@[simp, grind =]
theorem unifiedDegree_singleton_eq_degree (H : MultiHypergraph V E) (v : V) :
    unifiedDegree H {v} = H.degree v := by
  classical
  rw [unifiedDegree_def, MultiHypergraph.degree_def, MultiHypergraph.incEdges_def]
  congr 1
  ext e
  rw [@Finset.mem_filter E _ (Classical.decPred _) H.edges e,
    @Finset.mem_filter E _ (Classical.decPred _) H.edges e, Finset.singleton_subset_iff]

/-- The minimum unified degree $\delta^*(H) = \min_{S \in I(H)} d_H(S)$, or `0` if `I(H)` is
empty. -/
noncomputable def minUnifiedDegree (H : MultiHypergraph V E) : ℕ :=
  if h : (unifiedIndex H).Nonempty then (unifiedIndex H).inf' h (unifiedDegree H) else 0

/-- Definitional unfolding of `minUnifiedDegree`. -/
lemma minUnifiedDegree_def (H : MultiHypergraph V E) :
    minUnifiedDegree H =
      if h : (unifiedIndex H).Nonempty then (unifiedIndex H).inf' h (unifiedDegree H) else 0 :=
  rfl

/-- Every `S ∈ unifiedIndex H` satisfies `minUnifiedDegree H ≤ unifiedDegree H S`. -/
lemma minUnifiedDegree_le_unifiedDegree {H : MultiHypergraph V E} {S : Finset V}
    (hS : S ∈ unifiedIndex H) : minUnifiedDegree H ≤ unifiedDegree H S := by
  have hne : (unifiedIndex H).Nonempty := ⟨S, hS⟩
  rw [minUnifiedDegree_def, dite_eq_left hne]
  exact Finset.inf'_le (unifiedDegree H) hS

/-- When `unifiedIndex H` is nonempty, `minUnifiedDegree H` is attained by some `S ∈ I(H)`. -/
theorem exists_unifiedDegree_eq_minUnifiedDegree {H : MultiHypergraph V E}
    (hI : (unifiedIndex H).Nonempty) :
    ∃ S ∈ unifiedIndex H, unifiedDegree H S = minUnifiedDegree H := by
  obtain ⟨S, hS, hmin⟩ := Finset.exists_mem_eq_inf' hI (unifiedDegree H)
  exact ⟨S, hS, by rw [minUnifiedDegree_def, dite_eq_left hI, hmin]⟩

/-- When `H.verts` is nonempty, `minUnifiedDegree H ≤ minDegree H`. -/
theorem minUnifiedDegree_le_minDegree {H : MultiHypergraph V E} (hV : H.verts.Nonempty) :
    minUnifiedDegree H ≤ minDegree H := by
  obtain ⟨v, hv, hdeg⟩ := exists_degree_eq_minDegree hV
  rw [← hdeg, ← unifiedDegree_singleton_eq_degree H v]
  exact minUnifiedDegree_le_unifiedDegree (singleton_mem_unifiedIndex_iff.mpr hv)

/-- Expressing `unifiedDegree H S` as a multiplicity-weighted sum over `distinctEdges H`. -/
lemma unifiedDegree_eq_sum_distinctEdges {H : MultiHypergraph V E} (S : Finset V) :
    unifiedDegree H S =
      ∑ E' ∈ distinctEdges H,
        @ite _ (S ⊆ E') (Classical.dec _) (edgeMult H E') 0 := by
  classical
  rw [unifiedDegree_def,
    Subsingleton.elim (Classical.decPred (fun e ↦ S ⊆ H.inc e)) inferInstance,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  have h1 :
      (∑ e ∈ H.edges, if S ⊆ H.inc e then 1 else 0) =
        ∑ E' ∈ distinctEdges H, edgeMult H E' • (if S ⊆ E' then 1 else 0) :=
    sum_edges_eq_sum_distinctEdges_mul_edgeMult H (fun E' ↦ if S ⊆ E' then 1 else 0)
  rw [h1]
  refine Finset.sum_congr rfl fun E' _ ↦ ?_
  rw [Subsingleton.elim (Classical.dec (S ⊆ E')) inferInstance]
  split_ifs <;> simp

/-- **Row-sum identity for singleton indices** (Lemma 4.1(i), `Part1.tex` line 199): for any
`H : MultiHypergraph V E`, `v ∈ H.verts`, and semiring `R`, the row sum of `unifiedMatrix R H`
at `singletonIndex H v hv` equals `(H.degree v : R)`. -/
theorem sum_unifiedMatrix_singleton_row (R : Type*) [Semiring R] (H : MultiHypergraph V E)
    {v : V} (hv : v ∈ H.verts) :
    ∑ S' : unifiedIndex H, unifiedMatrix R H (singletonIndex H v hv) S' = (H.degree v : R) := by
  classical
  suffices hnat :
      ∑ S' : unifiedIndex H,
        (if singletonIndex H v hv = S' then edgeMult H {v}
         else if Disjoint {v} S'.1 then edgeMult H ({v} ∪ S'.1) else 0) = H.degree v by
    have hcast := congrArg (Nat.cast (R := R)) hnat
    have heq :
        (∑ S' : unifiedIndex H, unifiedMatrix R H (singletonIndex H v hv) S') =
          ((∑ S' : unifiedIndex H,
            (if singletonIndex H v hv = S' then edgeMult H {v}
             else if Disjoint {v} S'.1 then edgeMult H ({v} ∪ S'.1) else 0) : ℕ) : R) := by
      push_cast
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
        Subsingleton.elim (Classical.decEq V) inferInstance,
        Subsingleton.elim (Classical.dec (Disjoint (singletonIndex H v hv).1 S'.1)) inferInstance,
        coe_singletonIndex, Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact heq.trans hcast
  have hrew : ∀ S' : unifiedIndex H,
      (if singletonIndex H v hv = S' then edgeMult H {v}
       else if Disjoint {v} S'.1 then edgeMult H ({v} ∪ S'.1) else 0) =
      ∑ e ∈ H.incEdges v,
        if (S'.1 = {v} ∧ H.inc e = {v}) ∨
            (S'.1 ≠ {v} ∧ v ∈ H.inc e ∧ S'.1 = (H.inc e).erase v)
        then 1 else 0 := by
    intro S'
    by_cases hS' : singletonIndex H v hv = S'
    · have hS'1 : S'.1 = {v} := congrArg Subtype.val hS'.symm
      rw [ite_eq_left_iff.mpr fun h ↦ (h hS').elim, hS'1, edgeMult_def,
        Subsingleton.elim (Classical.decPred _) inferInstance]
      have hcard :
          #(H.edges.filter fun e ↦ H.inc e = {v}) =
            #((H.incEdges v).filter fun e ↦ H.inc e = {v}) := by
        congr 1
        ext e
        rw [Finset.mem_filter, Finset.mem_filter, MultiHypergraph.mem_incEdges_iff]
        exact ⟨fun ⟨he, hinc⟩ ↦ ⟨⟨he, hinc ▸ Finset.mem_singleton_self v⟩, hinc⟩,
          fun ⟨⟨he, _⟩, hinc⟩ ↦ ⟨he, hinc⟩⟩
      rw [hcard, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hinc : H.inc e = {v}
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hinc).elim,
          ite_eq_left_iff.mpr fun h ↦ (h (Or.inl ⟨rfl, hinc⟩)).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hinc h).elim,
          ite_eq_right_iff.mpr fun h ↦ ?_]
        rcases h with ⟨_, h1⟩ | ⟨hne, _, _⟩
        · exact (hinc h1).elim
        · exact (hne rfl).elim
    · have hne : S'.1 ≠ {v} := fun h ↦ hS' (Subtype.ext h.symm)
      rw [ite_eq_right_iff.mpr fun h ↦ (hS' h).elim]
      by_cases hdisj : Disjoint {v} S'.1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hdisj).elim, edgeMult_def,
          Subsingleton.elim (Classical.decPred _) inferInstance]
        have hv_not : v ∉ S'.1 := Finset.disjoint_singleton_left.mp hdisj
        have hcard :
            #(H.edges.filter fun e ↦ H.inc e = {v} ∪ S'.1) =
              #((H.incEdges v).filter fun e ↦ S'.1 = (H.inc e).erase v) := by
          congr 1
          ext e
          rw [Finset.mem_filter, Finset.mem_filter, MultiHypergraph.mem_incEdges_iff]
          constructor
          · rintro ⟨he, hinc⟩
            refine ⟨⟨he, hinc ▸ Finset.mem_union_left _ (Finset.mem_singleton_self v)⟩, ?_⟩
            rw [hinc, Finset.singleton_union, Finset.erase_insert hv_not]
          · rintro ⟨⟨he, hve⟩, hS'eq⟩
            refine ⟨he, ?_⟩
            rw [hS'eq, Finset.singleton_union, Finset.insert_erase hve]
        rw [hcard, Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hve : v ∈ H.inc e := (MultiHypergraph.mem_incEdges_iff.mp he).2
        by_cases hS'e : S'.1 = (H.inc e).erase v
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hS'e).elim,
            ite_eq_left_iff.mpr fun h ↦ (h (Or.inr ⟨hne, hve, hS'e⟩)).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hS'e h).elim, ite_eq_right_iff.mpr fun h ↦ ?_]
          rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · exact (hne h1).elim
          · exact (hS'e h2).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ (hdisj h).elim, eq_comm]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hv_in : v ∈ S'.1 := by
          by_contra hv_not
          exact hdisj (Finset.disjoint_singleton_left.mpr hv_not)
        refine ite_eq_right_iff.mpr fun h ↦ ?_
        rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩
        · exact (hne h1).elim
        · exact (Finset.notMem_erase v (H.inc e) (h2 ▸ hv_in)).elim
  rw [Finset.sum_congr rfl (fun S' _ ↦ hrew S'), Finset.sum_comm, MultiHypergraph.degree_def,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hve : v ∈ H.inc e := (MultiHypergraph.mem_incEdges_iff.mp he).2
  have heH : e ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.mp he).1
  by_cases hloop : H.inc e = {v}
  · have huniq : ∀ S' : unifiedIndex H,
        ((S'.1 = {v} ∧ H.inc e = {v}) ∨
          (S'.1 ≠ {v} ∧ v ∈ H.inc e ∧ S'.1 = (H.inc e).erase v)) ↔
        S' = singletonIndex H v hv := fun S' ↦ by
      rw [hloop, Finset.erase_singleton]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, _, h2⟩)
        · exact Subtype.ext h1
        · exact ((nonempty_of_mem_unifiedIndex S'.2).ne_empty h2).elim
      · intro h; subst h; exact Or.inl ⟨rfl, rfl⟩
    simp_rw [huniq]
    simp
  · have herase_ne : (H.inc e).erase v ≠ ∅ := fun h0 ↦ by
      have hsub : H.inc e ⊆ {v} := by
        intro x hx
        by_contra hxv
        have hne_v : x ≠ v := fun h ↦ hxv (Finset.mem_singleton.mpr h)
        have hx' : x ∈ (H.inc e).erase v := Finset.mem_erase.mpr ⟨hne_v, hx⟩
        rw [h0] at hx'
        exact Finset.notMem_empty x hx'
      exact hloop (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hve))
    have herase_mem : (H.inc e).erase v ∈ unifiedIndex H := by
      refine mem_unifiedIndex_iff.mpr (Or.inr ⟨e, heH, Finset.nonempty_iff_ne_empty.mpr herase_ne,
        Finset.erase_ssubset hve⟩)
    have hne_sing : (H.inc e).erase v ≠ {v} := fun h ↦
      Finset.notMem_erase v (H.inc e) (h ▸ Finset.mem_singleton_self v)
    have huniq : ∀ S' : unifiedIndex H,
        ((S'.1 = {v} ∧ H.inc e = {v}) ∨
          (S'.1 ≠ {v} ∧ v ∈ H.inc e ∧ S'.1 = (H.inc e).erase v)) ↔
        S' = ⟨(H.inc e).erase v, herase_mem⟩ := fun S' ↦ by
      constructor
      · rintro (⟨_, hl⟩ | ⟨_, _, h2⟩)
        · exact (hloop hl).elim
        · exact Subtype.ext h2
      · intro h; subst h; exact Or.inr ⟨hne_sing, hve, rfl⟩
    simp_rw [huniq]
    simp

/-- **Repaired double-sum identity (Lemma 4.1(ii))**: summing over both `v ∈ H.verts` and
`S' ∈ I(H)` gives `∑ v ∈ H.verts, (H.degree v : R)`. -/
theorem sum_verts_sum_unifiedMatrix_singleton_row (R : Type*) [Semiring R]
    (H : MultiHypergraph V E) :
    (∑ v ∈ H.verts.attach, ∑ S' : unifiedIndex H,
      unifiedMatrix R H (singletonIndex H v.1 v.2) S') = ∑ v ∈ H.verts, (H.degree v : R) := by
  have h1 :
      (∑ v ∈ H.verts.attach, ∑ S' : unifiedIndex H,
        unifiedMatrix R H (singletonIndex H v.1 v.2) S') =
      ∑ v ∈ H.verts.attach, (H.degree v.1 : R) :=
    Finset.sum_congr rfl fun v _ ↦ sum_unifiedMatrix_singleton_row R H v.2
  rw [h1, Finset.sum_attach H.verts (fun v ↦ (H.degree v : R))]

/-- Double-sum handshaking specialization for `m`-uniform hypergraphs. -/
theorem sum_verts_sum_unifiedMatrix_singleton_row_uniform (R : Type*) [Semiring R]
    {H : MultiHypergraph V E} {m : ℕ} (hunif : H.IsUniform m) :
    (∑ v ∈ H.verts.attach, ∑ S' : unifiedIndex H,
      unifiedMatrix R H (singletonIndex H v.1 v.2) S') = (m * #H.edges : ℕ) := by
  rw [sum_verts_sum_unifiedMatrix_singleton_row]
  have hnat : ∑ v ∈ H.verts, H.degree v = m * #H.edges := by
    rw [H.sum_degree_eq_sum_card_inc]
    calc
      ∑ e ∈ H.edges, #(H.inc e) = ∑ _e ∈ H.edges, m :=
        Finset.sum_congr rfl fun e he ↦ hunif e he
      _ = #H.edges * m := Finset.sum_const _
      _ = m * #H.edges := mul_comm _ _
  have hcast := congrArg (Nat.cast (R := R)) hnat
  simpa using hcast

/-- **Erratum 1 counterexample (`Part1.tex`, lines 199--204)**: on $K_2$ (`ofSimpleGraph (⊤ :
SimpleGraph (Fin 2))`), which has nonempty vertex set, nonempty edge set, and is simple and
`2`-uniform, the literal un-summed expression $\sum_{v \in V(K_2)} \mathbf{U}_{\{v\} S'}$ at the
fixed column $S' = \{0\}$ equals `1`, whereas $\sum_{v \in V(K_2)} d_{K_2}(v) = 2$. -/
theorem lemma4_1_ii_literal_counterexample :
    let K₂ := ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
    let S' : unifiedIndex K₂ := singletonIndex K₂ 0 (Finset.mem_univ 0)
    IsSimple K₂ ∧ K₂.IsUniform 2 ∧ K₂.verts.Nonempty ∧ K₂.edges.Nonempty ∧
      (∑ v ∈ K₂.verts.attach, unifiedMatrix ℝ K₂ (singletonIndex K₂ v.1 v.2) S') = 1 ∧
      (∑ v ∈ K₂.verts, (K₂.degree v : ℝ)) = 2 ∧
      (∑ v ∈ K₂.verts.attach, unifiedMatrix ℝ K₂ (singletonIndex K₂ v.1 v.2) S') ≠
        (∑ v ∈ K₂.verts, (K₂.degree v : ℝ)) := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤
  let K₂ := ofSimpleGraph G
  let S' : unifiedIndex K₂ := singletonIndex K₂ 0 (Finset.mem_univ 0)
  have hsimp : IsSimple K₂ := isSimple_ofSimpleGraph G
  have hunif : K₂.IsUniform 2 := fun e he ↦ by
    have heG : e ∈ G.edgeSet := (mem_edges_ofSimpleGraph_iff G e).mp he
    rw [inc_ofSimpleGraph_of_mem heG, Subsingleton.elim (Classical.decEq (Fin 2)) inferInstance]
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet heG)
  have hVne : K₂.verts.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hEne : K₂.edges.Nonempty := ⟨s(0, 1), (mem_edges_ofSimpleGraph_iff G _).mpr (by decide)⟩
  have hrow0 : unifiedMatrix ℝ K₂ (singletonIndex K₂ 0 (Finset.mem_univ 0)) S' = 0 :=
    unifiedMatrix_apply_diag_of_isLoopless ℝ hsimp.1 S'
  have hrow1 : unifiedMatrix ℝ K₂ (singletonIndex K₂ 1 (Finset.mem_univ 1)) S' = 1 := by
    have hdisj : Disjoint ({1} : Finset (Fin 2)) {0} := by
      rw [Finset.disjoint_singleton]
      decide
    have hdisj' : Disjoint (singletonIndex K₂ 1 (Finset.mem_univ 1)).1 S'.1 := hdisj
    rw [unifiedMatrix_apply_of_disjoint ℝ K₂ hdisj']
    have hed : (singletonIndex K₂ 1 (Finset.mem_univ 1)).1 ∪ S'.1 = K₂.inc s(0, 1) := by
      change ({1} : Finset (Fin 2)) ∪ {0} = K₂.inc s(0, 1)
      rw [inc_ofSimpleGraph_of_mem (G := G) (e := s(0, 1)) (by simp [G]),
        Subsingleton.elim (Classical.decEq (Fin 2)) inferInstance, Sym2.toFinset_mk_eq]
      ext x; fin_cases x <;> simp
    have hm1 : edgeMult K₂ ((singletonIndex K₂ 1 (Finset.mem_univ 1)).1 ∪ S'.1) = 1 := by
      rw [hed]
      exact edgeMult_eq_one_of_mem_distinctEdges hsimp.2
        (mem_distinctEdges_iff.mpr
          ⟨s(0, 1), (mem_edges_ofSimpleGraph_iff G _).mpr (by simp [G]), rfl⟩)
    rw [Subsingleton.elim (Classical.decEq (Fin 2)) inferInstance]
    change (edgeMult K₂ ((singletonIndex K₂ 1 (Finset.mem_univ 1)).1 ∪ S'.1) : ℝ) = 1
    rw [hm1, Nat.cast_one]
  have hLHS : (∑ v ∈ K₂.verts.attach, unifiedMatrix ℝ K₂ (singletonIndex K₂ v.1 v.2) S') = 1 := by
    have hattach : (∑ v ∈ K₂.verts.attach, unifiedMatrix ℝ K₂ (singletonIndex K₂ v.1 v.2) S') =
        ∑ v ∈ K₂.verts, unifiedMatrix ℝ K₂ (singletonIndex K₂ v (Finset.mem_univ v)) S' := by
      refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩)
        fun _ _ ↦ rfl
    have hsum : (∑ v ∈ K₂.verts,
        unifiedMatrix ℝ K₂ (singletonIndex K₂ v (Finset.mem_univ v)) S') =
        unifiedMatrix ℝ K₂ (singletonIndex K₂ 0 (Finset.mem_univ 0)) S' +
        unifiedMatrix ℝ K₂ (singletonIndex K₂ 1 (Finset.mem_univ 1)) S' := by
      change (∑ v ∈ (Finset.univ : Finset (Fin 2)),
          unifiedMatrix ℝ K₂ (singletonIndex K₂ v (Finset.mem_univ v)) S') = _
      rw [Fin.sum_univ_two]
    rw [hattach, hsum, hrow0, hrow1, zero_add]
  have hRHS : (∑ v ∈ K₂.verts, (K₂.degree v : ℝ)) = 2 := by
    have hdeg0 : K₂.degree 0 = 1 := by rw [degree_ofSimpleGraph G 0]; decide
    have hdeg1 : K₂.degree 1 = 1 := by rw [degree_ofSimpleGraph G 1]; decide
    rw [verts_ofSimpleGraph, Fin.sum_univ_two, hdeg0, hdeg1]
    norm_num
  exact ⟨hsimp, hunif, hVne, hEne, hLHS, hRHS, by linarith⟩

/-- Auxiliary characterization of `unifiedDegree` as a sum over `H.edges`: each edge `e ∈ H.edges`
contributes `f e` to `∑_{S ∈ I(H), S ⊆ e} f e`, splitting into proper subsets (`2 * |τ(e)|`) and
`e` itself (loops or included edges of size `≥ 2`). -/
lemma sum_unifiedIndex_eq_sum_edges_parts {H : MultiHypergraph V E} (hH : HasNonemptyEdges H)
    (f : E → ℕ) :
    let _ := Classical.decPred (fun (p : Finset V × E) ↦ p.1 ⊆ H.inc p.2)
    let _ := Classical.decPred
      (fun e : E ↦ #(H.inc e) = 1 ∨ (2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e'))
    ∑ S ∈ unifiedIndex H,
        ∑ e ∈ @Finset.filter E (fun e ↦ S ⊆ H.inc e) (Classical.decPred _) H.edges, f e =
      ∑ e ∈ H.edges, (∑ _P ∈ twoPartitions (H.inc e), (f e + f e)) +
        ∑ e ∈ @Finset.filter E (fun e ↦ #(H.inc e) = 1 ∨
            (2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e'))
            (Classical.decPred _) H.edges, f e := by
  classical
  intro _ _
  have hswap :
      ∑ S ∈ unifiedIndex H,
          ∑ e ∈ @Finset.filter E (fun e ↦ S ⊆ H.inc e) (Classical.decPred _) H.edges, f e =
        ∑ e ∈ H.edges,
          ∑ S ∈ (unifiedIndex H).filter (fun S ↦ S ⊆ H.inc e), f e := by
    have h1 :
        (∑ S ∈ unifiedIndex H,
            ∑ e ∈ @Finset.filter E (fun e ↦ S ⊆ H.inc e) (Classical.decPred _) H.edges, f e) =
          ∑ S ∈ unifiedIndex H,
            ∑ e ∈ H.edges, if S ⊆ H.inc e then f e else 0 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_filter]
      convert rfl
    have h2 :
        (∑ e ∈ H.edges, ∑ S ∈ (unifiedIndex H).filter (fun S ↦ S ⊆ H.inc e), f e) =
          ∑ e ∈ H.edges, ∑ S ∈ unifiedIndex H, if S ⊆ H.inc e then f e else 0 :=
      Finset.sum_congr rfl fun e _ ↦ Finset.sum_filter _ _
    rw [h1, h2]
    exact Finset.sum_comm
  rw [hswap]
  have hedge : ∀ e ∈ H.edges,
      (∑ S ∈ (unifiedIndex H).filter (fun S ↦ S ⊆ H.inc e), f e) =
        (∑ _P ∈ twoPartitions (H.inc e), (f e + f e)) +
          (if #(H.inc e) = 1 ∨ (2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e')
           then f e else 0) := by
    intro e he
    have hsplit :
        ((unifiedIndex H).filter fun S ↦ S ⊆ H.inc e) =
          ((unifiedIndex H).filter fun S ↦ S ⊂ H.inc e) ∪
            ((unifiedIndex H).filter fun S ↦ S = H.inc e) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_union, Finset.ssubset_iff_subset_ne]
      constructor
      · rintro ⟨hSI, hSe⟩
        by_cases heq : S = H.inc e
        · exact Or.inr ⟨hSI, heq⟩
        · exact Or.inl ⟨hSI, hSe, heq⟩
      · rintro (⟨hSI, hSe, _⟩ | ⟨hSI, rfl⟩)
        · exact ⟨hSI, hSe⟩
        · exact ⟨hSI, Finset.Subset.rfl⟩
    have hdisj :
        Disjoint ((unifiedIndex H).filter fun S ↦ S ⊂ H.inc e)
          ((unifiedIndex H).filter fun S ↦ S = H.inc e) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h1).2.ne (Finset.mem_filter.mp h2).2
    rw [hsplit, Finset.sum_union hdisj]
    have hproper :
        (∑ _S ∈ (unifiedIndex H).filter (fun S ↦ S ⊂ H.inc e), f e) =
          ∑ _P ∈ twoPartitions (H.inc e), (f e + f e) := by
      have hcard_ssub :
          #((unifiedIndex H).filter fun S ↦ S ⊂ H.inc e) = 2 * #(twoPartitions (H.inc e)) := by
        have hpart_fib : ∀ S ∈ (unifiedIndex H).filter (fun S ↦ S ⊂ H.inc e),
            ({S, H.inc e \ S} : Finset (Finset V)) ∈ twoPartitions (H.inc e) := by
          intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSI, hSsub⟩
          exact mem_twoPartitions_iff_disjoint_union.mpr
            ⟨nonempty_of_mem_unifiedIndex hSI, Finset.sdiff_nonempty.mpr hSsub.not_subset,
              Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub.subset⟩
        have hcard_sum :
            #((unifiedIndex H).filter fun S ↦ S ⊂ H.inc e) =
              ∑ P ∈ twoPartitions (H.inc e),
                #(((unifiedIndex H).filter fun S ↦ S ⊂ H.inc e).filter
                  fun S ↦ ({S, H.inc e \ S} : Finset (Finset V)) = P) := by
          rw [Finset.card_eq_sum_ones,
            ← Finset.sum_fiberwise_of_maps_to hpart_fib (fun _ ↦ 1)]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, mul_one]
        have hfib2 : ∀ P ∈ twoPartitions (H.inc e),
            #(((unifiedIndex H).filter fun S ↦ S ⊂ H.inc e).filter
              fun S ↦ ({S, H.inc e \ S} : Finset (Finset V)) = P) = 2 := by
          intro P hP
          rcases mem_twoPartitions_iff.mp hP with ⟨A, B, hAne, hBne, hdisj, hunion, hPeq⟩
          subst hPeq
          have hAsub : A ⊂ H.inc e := by
            rw [← hunion, Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_union_left, fun h ↦ ?_⟩
            obtain ⟨x, hx⟩ := hBne
            have hx' : x ∈ A ∪ B := Finset.subset_union_right hx
            have hxA : x ∈ A := by rw [← h] at hx'; exact hx'
            exact Finset.disjoint_right.mp hdisj hx hxA
          have hBsub : B ⊂ H.inc e := by
            rw [← hunion, Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_union_right, fun h ↦ ?_⟩
            obtain ⟨x, hx⟩ := hAne
            have hx' : x ∈ A ∪ B := Finset.subset_union_left hx
            have hxB : x ∈ B := by rw [← h] at hx'; exact hx'
            exact Finset.disjoint_left.mp hdisj hx hxB
          have hAI : A ∈ unifiedIndex H := mem_unifiedIndex_iff.mpr (Or.inr ⟨e, he, hAne, hAsub⟩)
          have hBI : B ∈ unifiedIndex H := mem_unifiedIndex_iff.mpr (Or.inr ⟨e, he, hBne, hBsub⟩)
          have hneAB : A ≠ B := fun h ↦ by
            rw [h] at hdisj
            exact hBne.ne_empty ((Finset.disjoint_self_iff_empty B).mp hdisj)
          have heq_set :
              (((unifiedIndex H).filter fun S ↦ S ⊂ H.inc e).filter
                fun S ↦ ({S, H.inc e \ S} : Finset (Finset V)) = {A, B}) =
                ({A, B} : Finset (Finset V)) := by
            ext S
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hSeq⟩
              have hSmem : S ∈ ({A, B} : Finset (Finset V)) :=
                hSeq ▸ Finset.mem_insert_self S _
              simpa using hSmem
            · rintro (hSA | hSB)
              · rw [hSA]
                refine ⟨⟨hAI, hAsub⟩, ?_⟩
                rw [show H.inc e \ A = B by rw [← hunion, Finset.union_sdiff_cancel_left hdisj]]
              · rw [hSB]
                refine ⟨⟨hBI, hBsub⟩, ?_⟩
                rw [show H.inc e \ B = A by rw [← hunion, Finset.union_sdiff_cancel_right hdisj],
                  Finset.pair_comm]
          have hcard_eq :
              #(((unifiedIndex H).filter fun S ↦ S ⊂ H.inc e).filter
                  fun S ↦ ({S, H.inc e \ S} : Finset (Finset V)) = {A, B}) =
                #({A, B} : Finset (Finset V)) := by
            convert congrArg Finset.card heq_set
          convert hcard_eq.trans (Finset.card_pair hneAB)
        rw [hcard_sum, Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_const, hcard_ssub, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      ring
    have hself_eq :
        (∑ _S ∈ (unifiedIndex H).filter (fun S ↦ S = H.inc e), f e) =
          if #(H.inc e) = 1 ∨ (2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e')
          then f e else 0 := by
      have hiff : H.inc e ∈ unifiedIndex H ↔
          #(H.inc e) = 1 ∨ (2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e') := by
        rw [mem_unifiedIndex_iff]
        constructor
        · rintro (⟨v, _, hv⟩ | ⟨e', he', _, hsub⟩)
          · left; rw [hv, Finset.card_singleton]
          · have hpos : 1 ≤ #(H.inc e) := Finset.card_pos.mpr (hH he)
            rcases eq_or_lt_of_le hpos with h1 | h2
            · exact Or.inl h1.symm
            · exact Or.inr ⟨h2, e', he', hsub⟩
        · rintro (h1 | ⟨_, e', he', hsub⟩)
          · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
            exact Or.inl ⟨v, H.inc_subset_verts he (hv ▸ Finset.mem_singleton_self v), hv⟩
          · exact Or.inr ⟨e', he', hH he, hsub⟩
      by_cases hmem : H.inc e ∈ unifiedIndex H
      · have hfilt : (unifiedIndex H).filter (fun S ↦ S = H.inc e) = {H.inc e} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hmem, h⟩⟩
        rw [hfilt, Finset.sum_singleton, ite_eq_left_iff.mpr fun h ↦ (h (hiff.mp hmem)).elim]
      · have hfilt : (unifiedIndex H).filter (fun S ↦ S = H.inc e) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩
          exact hmem h1
        rw [hfilt, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ (hmem (hiff.mpr h)).elim]
    rw [hproper, hself_eq]
  rw [Finset.sum_congr rfl hedge, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_filter]

/-- **Equation 4.4 (`Part1.tex`, line 250)**: for any multi-hypergraph `H` with nonempty edges, the
sum of `unifiedDegree H S` over `S ∈ unifiedIndex H` equals
`2 * ∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S) + ∑ v ∈ H.verts, edgeMult H {v} +
includedEdgeCount H`. -/
theorem sum_unifiedIndex_unifiedDegree {H : MultiHypergraph V E} (hH : HasNonemptyEdges H) :
    ∑ S ∈ unifiedIndex H, unifiedDegree H S =
      2 * ∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S) +
        ∑ v ∈ H.verts, edgeMult H {v} + includedEdgeCount H := by
  classical
  have h1 :
      ∑ S ∈ unifiedIndex H, unifiedDegree H S =
        ∑ S ∈ unifiedIndex H,
          ∑ _e ∈ @Finset.filter E (fun e ↦ S ⊆ H.inc e) (Classical.decPred _) H.edges, 1 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [unifiedDegree_def, Finset.card_eq_sum_ones]
  have h2 := sum_unifiedIndex_eq_sum_edges_parts hH (fun _ ↦ 1)
  rw [h1, h2]
  have hpart1 :
      (∑ e ∈ H.edges, ∑ _P ∈ twoPartitions (H.inc e), (1 + 1)) =
        2 * ∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S) := by
    have hsimp :
        (∑ e ∈ H.edges, ∑ _P ∈ twoPartitions (H.inc e), (1 + 1)) =
          ∑ e ∈ H.edges, 2 * #(twoPartitions (H.inc e)) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsimp, ← Finset.mul_sum,
      sum_edges_eq_sum_distinctEdges_mul_edgeMult H (fun S ↦ #(twoPartitions S))]
    simp [smul_eq_mul]
  have hpart2 :
      #(H.edges.filter fun e ↦ #(H.inc e) = 1 ∨
          (2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e')) =
        #(H.edges.filter fun e ↦ #(H.inc e) = 1) + includedEdgeCount H := by
    have hunion :
        (H.edges.filter fun e ↦ #(H.inc e) = 1 ∨
            (2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e')) =
          (H.edges.filter fun e ↦ #(H.inc e) = 1) ∪ includedEdgesGeTwo H := by
      ext e
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, mem_includedEdgesGeTwo_iff]
      tauto
    have hdisj : Disjoint (H.edges.filter fun e ↦ #(H.inc e) = 1) (includedEdgesGeTwo H) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hc1 := (Finset.mem_filter.mp he1).2
      have hc2 := (mem_includedEdgesGeTwo_iff.mp he2).2.1
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, includedEdgeCount_def]
  have hloops :
      #(H.edges.filter fun e ↦ #(H.inc e) = 1) = ∑ v ∈ H.verts, edgeMult H {v} := by
    have hdisj : ∀ v ∈ H.verts,
        #((H.edges.filter fun e ↦ #(H.inc e) = 1).filter fun e ↦ H.inc e = {v}) =
          edgeMult H {v} := fun v _ ↦ by
      rw [edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance]
      congr 1
      ext e
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨he, _⟩, hinc⟩; exact ⟨he, hinc⟩
      · rintro ⟨he, hinc⟩; exact ⟨⟨he, by rw [hinc, Finset.card_singleton]⟩, hinc⟩
    have hbij :
        ∑ v ∈ H.verts,
            #((H.edges.filter fun e ↦ #(H.inc e) = 1).filter fun e ↦ H.inc e = {v}) =
          #(H.edges.filter fun e ↦ #(H.inc e) = 1) := by
      have hfilt_sum :
          (∑ v ∈ H.verts,
              #((H.edges.filter fun e ↦ #(H.inc e) = 1).filter fun e ↦ H.inc e = {v})) =
            ∑ v ∈ H.verts, ∑ e ∈ H.edges.filter (fun e ↦ #(H.inc e) = 1),
              if H.inc e = {v} then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hfilt_sum, Finset.sum_comm, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he_mem := Finset.mem_filter.mp he
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp he_mem.2
      have huV : u ∈ H.verts := H.inc_subset_verts he_mem.1 (hu ▸ Finset.mem_singleton_self u)
      rw [Finset.sum_eq_single u]
      · simp [hu]
      · intro v _ hvu
        refine ite_eq_right_iff.mpr fun h ↦ (hvu ?_).elim
        exact Finset.singleton_injective (h.symm.trans hu)
      · intro hnot; exact (hnot huV).elim
    rw [← hbij]
    exact Finset.sum_congr rfl hdisj
  have hpart2_sum :
      (∑ _e ∈ @Finset.filter E (fun e ↦ #(H.inc e) = 1 ∨
          (2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e'))
          (Classical.decPred _) H.edges, 1) =
        ∑ v ∈ H.verts, edgeMult H {v} + includedEdgeCount H := by
    have hfilt_eq :
        @Finset.filter E (fun e ↦ #(H.inc e) = 1 ∨
            (2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e'))
            (Classical.decPred _) H.edges =
          H.edges.filter fun e ↦ #(H.inc e) = 1 ∨
            (2 ≤ #(H.inc e) ∧ ∃ e' ∈ H.edges, H.inc e ⊂ H.inc e') := by
      convert rfl
    rw [Finset.sum_const, smul_eq_mul, mul_one, hfilt_eq, hpart2, hloops]
  rw [hpart1, hpart2_sum, add_assoc]

/-- Off-diagonal disjoint-pair weighting lemma: for any weight `w : Finset V → ℕ` vanishing outside
`distinctEdges H`, summing `w (S ∪ S')` over distinct disjoint `S, S' ∈ I(H)` equals
`2 * ∑ E' ∈ distinctEdges H, w E' * #(twoPartitions E')`. -/
private lemma sum_unifiedIndex_offDiag_weight (H : MultiHypergraph V E) (w : Finset V → ℕ)
    (hw : ∀ S, S ∉ distinctEdges H → w S = 0) :
    let _ := Classical.decEq V
    let _ := Classical.decEq (unifiedIndex H)
    (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
      if Disjoint S.1 S'.1 then w (S.1 ∪ S'.1) else 0) =
      2 * ∑ S ∈ distinctEdges H, w S * #(twoPartitions S) := by
  classical
  intro _ _
  have hrewrite :
      (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
        if Disjoint S.1 S'.1 then w (S.1 ∪ S'.1) else 0) =
        ∑ S ∈ unifiedIndex H, ∑ S' ∈ unifiedIndex H,
          if Disjoint S S' then w (S ∪ S') else 0 := by
    simp_rw [← Finset.sum_filter]
    have h1 : ∀ S : unifiedIndex H,
        ((Finset.univ.erase S).filter fun S' : unifiedIndex H ↦ Disjoint S.1 S'.1) =
          Finset.univ.filter (fun S' : unifiedIndex H ↦ Disjoint S.1 S'.1) := fun S ↦ by
      ext S'
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, _⟩, hd⟩ ↦ ⟨Finset.mem_univ _, hd⟩, fun ⟨_, hd⟩ ↦ ⟨⟨fun h ↦ ?_,
        Finset.mem_univ _⟩, hd⟩⟩
      have hd' : Disjoint S'.1 S'.1 := h ▸ hd
      have hempty := (Finset.disjoint_self_iff_empty S'.1).mp hd'
      exact (nonempty_of_mem_unifiedIndex S'.2).ne_empty hempty
    simp_rw [h1, Finset.sum_filter]
    rw [Finset.sum_coe_sort (unifiedIndex H)
      (fun S ↦ ∑ S' : unifiedIndex H, if Disjoint S S'.1 then w (S ∪ S'.1) else 0)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    exact Finset.sum_coe_sort (unifiedIndex H)
      (fun S' ↦ if Disjoint S S' then w (S ∪ S') else 0)
  rw [hrewrite]
  have hpoint : ∀ S ∈ unifiedIndex H, ∀ S' ∈ unifiedIndex H,
      (if Disjoint S S' then w (S ∪ S') else 0) =
        ∑ E' ∈ distinctEdges H, if Disjoint S S' ∧ S ∪ S' = E' then w E' else 0 := by
    intro S _ S' _
    by_cases hd : Disjoint S S'
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
      by_cases hmem : S ∪ S' ∈ distinctEdges H
      · rw [Finset.sum_eq_single (S ∪ S')]
        · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hd, rfl⟩).elim]
        · intro E' _ hne; exact ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ (hne h.symm).elim
        · intro hnot; exact (hnot hmem).elim
      · rw [hw (S ∪ S') hmem, eq_comm]
        exact Finset.sum_eq_zero fun E' hE' ↦
          ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ (hmem (h ▸ hE')).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim, eq_comm]
      exact Finset.sum_eq_zero fun E' _ ↦ ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ (hd h).elim
  calc
    (∑ S ∈ unifiedIndex H, ∑ S' ∈ unifiedIndex H,
        if Disjoint S S' then w (S ∪ S') else 0)
      = ∑ S ∈ unifiedIndex H, ∑ S' ∈ unifiedIndex H,
          ∑ E' ∈ distinctEdges H, if Disjoint S S' ∧ S ∪ S' = E' then w E' else 0 :=
        Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun S' hS' ↦ hpoint S hS S' hS'
    _ = ∑ E' ∈ distinctEdges H, ∑ S ∈ unifiedIndex H, ∑ S' ∈ unifiedIndex H,
          if Disjoint S S' ∧ S ∪ S' = E' then w E' else 0 := by
        have h1 :
            (∑ S ∈ unifiedIndex H, ∑ S' ∈ unifiedIndex H,
                ∑ E' ∈ distinctEdges H, if Disjoint S S' ∧ S ∪ S' = E' then w E' else 0) =
              ∑ S ∈ unifiedIndex H, ∑ E' ∈ distinctEdges H, ∑ S' ∈ unifiedIndex H,
                if Disjoint S S' ∧ S ∪ S' = E' then w E' else 0 :=
          Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm
        rw [h1, Finset.sum_comm]
    _ = ∑ E' ∈ distinctEdges H, w E' * (2 * #(twoPartitions E')) := by
        refine Finset.sum_congr rfl fun E' hE' ↦ ?_
        rcases mem_distinctEdges_iff.mp hE' with ⟨e, he, hinc⟩
        have hcount :
            (∑ S ∈ unifiedIndex H, ∑ S' ∈ unifiedIndex H,
              if Disjoint S S' ∧ S ∪ S' = E' then w E' else 0) =
            w E' * #((unifiedIndex H).filter fun S ↦ S ⊂ E') := by
          have hinner : ∀ S ∈ unifiedIndex H,
              (∑ S' ∈ unifiedIndex H, if Disjoint S S' ∧ S ∪ S' = E' then w E' else 0) =
                if S ⊂ E' then w E' else 0 := by
            intro S hSI
            by_cases hSsub : S ⊂ E'
            · rw [ite_eq_left_iff.mpr fun h ↦ (h hSsub).elim]
              have hS'ne : (E' \ S).Nonempty := Finset.sdiff_nonempty.mpr hSsub.not_subset
              have hS'sub : E' \ S ⊂ E' := Finset.sdiff_ssubset hSsub.subset
                (nonempty_of_mem_unifiedIndex hSI)
              have hS'I : E' \ S ∈ unifiedIndex H :=
                mem_unifiedIndex_iff.mpr (Or.inr ⟨e, he, hS'ne, hinc ▸ hS'sub⟩)
              rw [Finset.sum_eq_single (E' \ S)]
              · exact ite_eq_left_iff.mpr fun h ↦
                  (h ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub.subset⟩).elim
              · intro S' _ hne
                refine ite_eq_right_iff.mpr fun ⟨hd, hun⟩ ↦ (hne ?_).elim
                rw [← hun, Finset.union_sdiff_cancel_left hd]
              · intro hnot; exact (hnot hS'I).elim
            · rw [ite_eq_right_iff.mpr fun h ↦ (hSsub h).elim]
              refine Finset.sum_eq_zero fun S' hS'I ↦ ite_eq_right_iff.mpr fun ⟨hd, hun⟩ ↦ ?_
              exfalso
              apply hSsub
              rw [← hun, Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
              obtain ⟨x, hx⟩ := nonempty_of_mem_unifiedIndex hS'I
              have hx' : x ∈ S ∪ S' := Finset.subset_union_right hx
              have hxS : x ∈ S := by rw [← heq] at hx'; exact hx'
              exact Finset.disjoint_right.mp hd hx hxS
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
            mul_comm]
        have hfib2 : #((unifiedIndex H).filter fun S ↦ S ⊂ E') = 2 * #(twoPartitions E') := by
          have hpart_fib : ∀ S ∈ (unifiedIndex H).filter (fun S ↦ S ⊂ E'),
              ({S, E' \ S} : Finset (Finset V)) ∈ twoPartitions E' := by
            intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSI, hSsub⟩
            exact mem_twoPartitions_iff_disjoint_union.mpr
              ⟨nonempty_of_mem_unifiedIndex hSI, Finset.sdiff_nonempty.mpr hSsub.not_subset,
                Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub.subset⟩
          have hcard_sum :
              #((unifiedIndex H).filter fun S ↦ S ⊂ E') =
                ∑ P ∈ twoPartitions E',
                  #(((unifiedIndex H).filter fun S ↦ S ⊂ E').filter
                    fun S ↦ ({S, E' \ S} : Finset (Finset V)) = P) := by
            rw [Finset.card_eq_sum_ones,
              ← Finset.sum_fiberwise_of_maps_to hpart_fib (fun _ ↦ 1)]
            refine Finset.sum_congr rfl fun P _ ↦ ?_
            rw [Finset.sum_const, smul_eq_mul, mul_one]
          have hfib : ∀ P ∈ twoPartitions E',
              #(((unifiedIndex H).filter fun S ↦ S ⊂ E').filter
                fun S ↦ ({S, E' \ S} : Finset (Finset V)) = P) = 2 := by
            intro P hP
            rcases mem_twoPartitions_iff.mp hP with ⟨A, B, hAne, hBne, hdisj, hunion, hPeq⟩
            subst hPeq
            have hAsub : A ⊂ E' := by
              rw [← hunion, Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_union_left, fun h ↦ ?_⟩
              obtain ⟨x, hx⟩ := hBne
              have hx' : x ∈ A ∪ B := Finset.subset_union_right hx
              have hxA : x ∈ A := by rw [← h] at hx'; exact hx'
              exact Finset.disjoint_right.mp hdisj hx hxA
            have hBsub : B ⊂ E' := by
              rw [← hunion, Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_union_right, fun h ↦ ?_⟩
              obtain ⟨x, hx⟩ := hAne
              have hx' : x ∈ A ∪ B := Finset.subset_union_left hx
              have hxB : x ∈ B := by rw [← h] at hx'; exact hx'
              exact Finset.disjoint_left.mp hdisj hx hxB
            have hAI : A ∈ unifiedIndex H :=
              mem_unifiedIndex_iff.mpr (Or.inr ⟨e, he, hAne, hinc ▸ hAsub⟩)
            have hBI : B ∈ unifiedIndex H :=
              mem_unifiedIndex_iff.mpr (Or.inr ⟨e, he, hBne, hinc ▸ hBsub⟩)
            have hneAB : A ≠ B := fun h ↦ by
              rw [h] at hdisj
              exact hBne.ne_empty ((Finset.disjoint_self_iff_empty B).mp hdisj)
            have heq_set :
                (((unifiedIndex H).filter fun S ↦ S ⊂ E').filter
                  fun S ↦ ({S, E' \ S} : Finset (Finset V)) = {A, B}) =
                  ({A, B} : Finset (Finset V)) := by
              ext S
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hSeq⟩
                have hSmem : S ∈ ({A, B} : Finset (Finset V)) :=
                  hSeq ▸ Finset.mem_insert_self S _
                simpa using hSmem
              · rintro (hSA | hSB)
                · rw [hSA]
                  refine ⟨⟨hAI, hAsub⟩, ?_⟩
                  rw [show E' \ A = B by rw [← hunion, Finset.union_sdiff_cancel_left hdisj]]
                · rw [hSB]
                  refine ⟨⟨hBI, hBsub⟩, ?_⟩
                  rw [show E' \ B = A by rw [← hunion, Finset.union_sdiff_cancel_right hdisj],
                    Finset.pair_comm]
            have hcard_eq :
                #(((unifiedIndex H).filter fun S ↦ S ⊂ E').filter
                    fun S ↦ ({S, E' \ S} : Finset (Finset V)) = {A, B}) =
                  #({A, B} : Finset (Finset V)) := by
              convert congrArg Finset.card heq_set
            convert hcard_eq.trans (Finset.card_pair hneAB)
          rw [hcard_sum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hcount, hfib2]
    _ = 2 * ∑ E' ∈ distinctEdges H, w E' * #(twoPartitions E') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E' _ ↦ by ring

/-- **Total entry sum $\mathbf{1}^T \mathbf{U}(H) \mathbf{1}$**: sum of all entries of
`unifiedMatrix R H` over `R` equals `2 * ∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S) +
∑ v ∈ H.verts, edgeMult H {v}`. -/
theorem sum_sum_unifiedMatrix (R : Type*) [Semiring R] (H : MultiHypergraph V E) :
    (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix R H S S') =
      ((2 * ∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S) +
        ∑ v ∈ H.verts, edgeMult H {v} : ℕ) : R) := by
  classical
  suffices hnat :
      (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H,
        if S = S' then (if #S.1 = 1 then edgeMult H S.1 else 0)
        else if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) =
      2 * ∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S) +
        ∑ v ∈ H.verts, edgeMult H {v} by
    have hcast := congrArg (Nat.cast (R := R)) hnat
    have heq :
        (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix R H S S') =
          ((∑ S : unifiedIndex H, ∑ S' : unifiedIndex H,
            if S = S' then (if #S.1 = 1 then edgeMult H S.1 else 0)
            else if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0 : ℕ) : R) := by
      push_cast
      refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
        Subsingleton.elim (Classical.decEq V) inferInstance,
        Subsingleton.elim (Classical.dec (Disjoint S.1 S'.1)) inferInstance]
    exact heq.trans hcast
  have hsplit :
      (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H,
        if S = S' then (if #S.1 = 1 then edgeMult H S.1 else 0)
        else if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) =
      (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
        if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) +
      (∑ S : unifiedIndex H, if #S.1 = 1 then edgeMult H S.1 else 0) := by
    have hrow : ∀ S : unifiedIndex H,
        (∑ S' : unifiedIndex H,
          if S = S' then (if #S.1 = 1 then edgeMult H S.1 else 0)
          else if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) =
        (∑ S' ∈ Finset.univ.erase S,
          if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) +
        (if #S.1 = 1 then edgeMult H S.1 else 0) := by
      intro S
      rw [← Finset.add_sum_erase (Finset.univ : Finset (unifiedIndex H)) _ (Finset.mem_univ S),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun S' hS' ↦ ?_
      have hne : S ≠ S' := (Finset.mem_erase.mp hS').1.symm
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    simp_rw [hrow, Finset.sum_add_distrib]
  have hoff :
      (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
        if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) =
      2 * ∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S) := by
    convert sum_unifiedIndex_offDiag_weight H (edgeMult H)
      fun _ h ↦ edgeMult_eq_zero_of_notMem_distinctEdges h
  have hdiag :
      (∑ S : unifiedIndex H, if #S.1 = 1 then edgeMult H S.1 else 0) =
        ∑ v ∈ H.verts, edgeMult H {v} := by
    rw [← Finset.sum_filter]
    have hsort :
        (∑ S ∈ Finset.univ.filter (fun S : unifiedIndex H ↦ #S.1 = 1), edgeMult H S.1) =
          ∑ S ∈ (unifiedIndex H).filter (fun S ↦ #S = 1), edgeMult H S := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_coe_sort (unifiedIndex H) (fun S ↦ if #S = 1 then edgeMult H S else 0)
    rw [hsort]
    refine Finset.sum_bij (fun S hS ↦ Classical.choose (Finset.card_eq_one.mp
        (Finset.mem_filter.mp hS).2))
      (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_) (fun v hv ↦ ?_) (fun S hS ↦ ?_)
    · have hS1 := (Finset.mem_filter.mp hS).1
      have hspec := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2)
      exact singleton_mem_unifiedIndex_iff.mp (hspec ▸ hS1)
    · have hs1 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2)
      have hs2 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2)
      rw [hs1, hs2, h]
    · refine ⟨{v}, Finset.mem_filter.mpr ⟨singleton_mem_unifiedIndex_iff.mpr hv,
        Finset.card_singleton v⟩, ?_⟩
      exact Finset.singleton_injective
        (Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton v))).symm
    · have hspec := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2)
      exact congrArg (edgeMult H) hspec
  rw [hsplit, hoff, hdiag]

/-- Connecting total matrix entry sum and total unified degree (`Equation 4.4`). -/
theorem sum_sum_unifiedMatrix_eq_sum_unifiedDegree {H : MultiHypergraph V E}
    (hH : HasNonemptyEdges H) :
    (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, unifiedMatrix ℝ H S S') +
      (includedEdgeCount H : ℝ) = ∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ) := by
  rw [sum_sum_unifiedMatrix, ← Nat.cast_add, ← Nat.cast_sum, sum_unifiedIndex_unifiedDegree hH]

/-- **Trace-squared eigenvalue formula** (`Lemma 4.1(iii)` general weighted form):
`∑ i, (unifiedEigenvalues H i) ^ 2` equals
`2 * ∑ S ∈ distinctEdges H, (edgeMult H S) ^ 2 * #(twoPartitions S) +
∑ v ∈ H.verts, (edgeMult H {v}) ^ 2`. -/
theorem sum_sq_unifiedEigenvalues_eq (H : MultiHypergraph V E) :
    ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ 2 =
      ((2 * ∑ S ∈ distinctEdges H, (edgeMult H S) ^ 2 * #(twoPartitions S) +
        ∑ v ∈ H.verts, (edgeMult H {v}) ^ 2 : ℕ) : ℝ) := by
  classical
  let _ := Classical.decEq (unifiedIndex H)
  rw [sum_sq_unifiedEigenvalues_eq_trace_sq]
  have htr : ((unifiedMatrix ℝ H) ^ 2).trace =
      ∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, (unifiedMatrix ℝ H S S') ^ 2 := by
    rw [Matrix.trace, sq]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    change (unifiedMatrix ℝ H * unifiedMatrix ℝ H) S S = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    have hsym : unifiedMatrix ℝ H S' S = unifiedMatrix ℝ H S S' := by
      have := congrArg (fun M ↦ M S S') (unifiedMatrix_transpose ℝ H)
      simpa [Matrix.transpose_apply] using this
    rw [hsym, sq]
  rw [htr]
  suffices hnat :
      (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H,
        (if S = S' then (if #S.1 = 1 then edgeMult H S.1 else 0)
         else if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) ^ 2) =
      2 * ∑ S ∈ distinctEdges H, (edgeMult H S) ^ 2 * #(twoPartitions S) +
        ∑ v ∈ H.verts, (edgeMult H {v}) ^ 2 by
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    have heq :
        (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H, (unifiedMatrix ℝ H S S') ^ 2) =
          ((∑ S : unifiedIndex H, ∑ S' : unifiedIndex H,
            (if S = S' then (if #S.1 = 1 then edgeMult H S.1 else 0)
             else if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) ^ 2 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
        Subsingleton.elim (Classical.decEq V) inferInstance,
        Subsingleton.elim (Classical.dec (Disjoint S.1 S'.1)) inferInstance]
    exact heq.trans hcast
  have hsplit :
      (∑ S : unifiedIndex H, ∑ S' : unifiedIndex H,
        (if S = S' then (if #S.1 = 1 then edgeMult H S.1 else 0)
         else if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) ^ 2) =
      (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
        if Disjoint S.1 S'.1 then (edgeMult H (S.1 ∪ S'.1)) ^ 2 else 0) +
      (∑ S : unifiedIndex H, if #S.1 = 1 then (edgeMult H S.1) ^ 2 else 0) := by
    have hrow : ∀ S : unifiedIndex H,
        (∑ S' : unifiedIndex H,
          (if S = S' then (if #S.1 = 1 then edgeMult H S.1 else 0)
           else if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) ^ 2) =
        (∑ S' ∈ Finset.univ.erase S,
          if Disjoint S.1 S'.1 then (edgeMult H (S.1 ∪ S'.1)) ^ 2 else 0) +
        (if #S.1 = 1 then (edgeMult H S.1) ^ 2 else 0) := by
      intro S
      rw [← Finset.add_sum_erase (Finset.univ : Finset (unifiedIndex H)) _ (Finset.mem_univ S),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun S' hS' ↦ ?_
        have hne : S ≠ S' := (Finset.mem_erase.mp hS').1.symm
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        split_ifs <;> simp
      · split_ifs <;> simp
    simp_rw [hrow, Finset.sum_add_distrib]
  have hoff :
      (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
        if Disjoint S.1 S'.1 then (edgeMult H (S.1 ∪ S'.1)) ^ 2 else 0) =
      2 * ∑ S ∈ distinctEdges H, (edgeMult H S) ^ 2 * #(twoPartitions S) := by
    convert sum_unifiedIndex_offDiag_weight H (fun S ↦ (edgeMult H S) ^ 2) fun S h ↦ by
      rw [edgeMult_eq_zero_of_notMem_distinctEdges h, zero_pow two_ne_zero]
  have hdiag :
      (∑ S : unifiedIndex H, if #S.1 = 1 then (edgeMult H S.1) ^ 2 else 0) =
        ∑ v ∈ H.verts, (edgeMult H {v}) ^ 2 := by
    rw [← Finset.sum_filter]
    have hsort :
        (∑ S ∈ Finset.univ.filter (fun S : unifiedIndex H ↦ #S.1 = 1), (edgeMult H S.1) ^ 2) =
          ∑ S ∈ (unifiedIndex H).filter (fun S ↦ #S = 1), (edgeMult H S) ^ 2 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_coe_sort (unifiedIndex H) (fun S ↦ if #S = 1 then (edgeMult H S) ^ 2 else 0)
    rw [hsort]
    refine Finset.sum_bij (fun S hS ↦ Classical.choose (Finset.card_eq_one.mp
        (Finset.mem_filter.mp hS).2))
      (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_) (fun v hv ↦ ?_) (fun S hS ↦ ?_)
    · have hS1 := (Finset.mem_filter.mp hS).1
      have hspec := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2)
      exact singleton_mem_unifiedIndex_iff.mp (hspec ▸ hS1)
    · have hs1 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2)
      have hs2 := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2)
      rw [hs1, hs2, h]
    · refine ⟨{v}, Finset.mem_filter.mpr ⟨singleton_mem_unifiedIndex_iff.mpr hv,
        Finset.card_singleton v⟩, ?_⟩
      exact Finset.singleton_injective
        (Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton v))).symm
    · have hspec := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2)
      exact congrArg (fun X ↦ (edgeMult H X) ^ 2) hspec
  rw [hsplit, hoff, hdiag]

/-- Specialization of `sum_sq_unifiedEigenvalues_eq` when `H` has no multiple edges:
`∑ i, (unifiedEigenvalues H i) ^ 2` equals
`2 * ∑ S ∈ distinctEdges H, #(twoPartitions S) + ∑ v ∈ H.verts, edgeMult H {v}`. -/
theorem sum_sq_unifiedEigenvalues_of_hasNoMultipleEdges {H : MultiHypergraph V E}
    (hmult : HasNoMultipleEdges H) :
    ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ 2 =
      ((2 * ∑ S ∈ distinctEdges H, #(twoPartitions S) +
        ∑ v ∈ H.verts, edgeMult H {v} : ℕ) : ℝ) := by
  rw [sum_sq_unifiedEigenvalues_eq]
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [edgeMult_eq_one_of_mem_distinctEdges hmult hS, one_pow, one_mul]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hle := hasNoMultipleEdges_iff_edgeMult_le_one.mp hmult {v}
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hm0 | hm1 <;> simp [*]

/-- **Lemma 4.1(iii) (`Part1.tex`, lines 205--207)**: for a simple hypergraph `H`,
`∑ i, (unifiedEigenvalues H i) ^ 2 = 2 * ∑ e ∈ H.edges, #(twoPartitions (H.inc e))`. -/
theorem sum_sq_unifiedEigenvalues_of_isSimple {H : MultiHypergraph V E} (hH : IsSimple H) :
    ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ 2 =
      ((2 * ∑ e ∈ H.edges, #(twoPartitions (H.inc e)) : ℕ) : ℝ) := by
  rw [sum_sq_unifiedEigenvalues_of_hasNoMultipleEdges hH.2]
  have hloops : ∑ v ∈ H.verts, edgeMult H {v} = 0 := Finset.sum_eq_zero fun v _ ↦ by
    apply edgeMult_eq_zero_of_notMem_distinctEdges
    intro h
    rcases mem_distinctEdges_iff.mp h with ⟨e, he, hinc⟩
    have := hH.1 he
    rw [hinc, Finset.card_singleton] at this
    omega
  have hsum :
      (∑ S ∈ distinctEdges H, #(twoPartitions S)) =
        ∑ e ∈ H.edges, #(twoPartitions (H.inc e)) := by
    rw [sum_edges_eq_sum_distinctEdges_mul_edgeMult H (fun S ↦ #(twoPartitions S))]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [edgeMult_eq_one_of_mem_distinctEdges hH.2 hS, one_smul]
  rw [hloops, add_zero, hsum]

/-- General $2 \times 2$ principal minor sum formula for a zero-diagonal real symmetric matrix:
`M.principalMinorSum 2 = -(1 / 2) * ∑ i, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2`. -/
lemma principalMinorSum_two_of_isSymm_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hsym : M.IsSymm) (hdiag : ∀ i, M i i = 0) :
    M.principalMinorSum 2 = -(1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
  classical
  have hpair : ∀ {i j : ι} (hij : i ≠ j),
      M.principalMinor ({i, j} : Finset ι) = -(M i j) ^ 2 := by
    intro i j hij
    let e : ({i, j} : Finset ι) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = i then 0 else 1
        invFun := fun k ↦ if k = 0 then ⟨i, Finset.mem_insert_self i {j}⟩
          else ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp
          · rcases Finset.mem_singleton.mp hx' with rfl
            simp [hij.symm]
        right_inv := fun k ↦ by
          fin_cases k
          · simp
          · simp [hij.symm] }
    rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_two]
    have h00 : (M.submatrix Subtype.val Subtype.val).submatrix e.symm e.symm 0 0 = 0 := by
      simp [e, hdiag i]
    have h11 : (M.submatrix Subtype.val Subtype.val).submatrix e.symm e.symm 1 1 = 0 := by
      simp [e, hdiag j]
    have h01 : (M.submatrix Subtype.val Subtype.val).submatrix e.symm e.symm 0 1 = M i j := by
      simp [e]
    have h10 : (M.submatrix Subtype.val Subtype.val).submatrix e.symm e.symm 1 0 = M j i := by
      simp [e]
    have hji : M j i = M i j := by
      have := congrArg (fun N ↦ N i j) hsym
      simpa [Matrix.transpose_apply] using this
    rw [h00, h11, h01, h10, hji]
    ring
  have hfib :
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2) =
        ∑ A ∈ (Finset.univ : Finset ι).powersetCard 2,
          ∑ i ∈ A, ∑ j ∈ A.erase i, (M i j) ^ 2 := by
    have h1 :
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2) =
          ∑ p ∈ (Finset.univ : Finset ι).offDiag, (M p.1 p.2) ^ 2 := by
      rw [Finset.sum_sigma' Finset.univ (fun i ↦ Finset.univ.erase i) (fun i j ↦ (M i j) ^ 2)]
      refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_)
        (fun a _ b _ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      · exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1.symm⟩
      · exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
      · rcases Finset.mem_offDiag.mp hp with ⟨_, _, hne⟩
        exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩⟩, rfl⟩
    have h2 :
        (∑ A ∈ (Finset.univ : Finset ι).powersetCard 2,
          ∑ i ∈ A, ∑ j ∈ A.erase i, (M i j) ^ 2) =
          ∑ p ∈ (Finset.univ : Finset ι).offDiag, (M p.1 p.2) ^ 2 := by
      have hmap :
          (∑ A ∈ (Finset.univ : Finset ι).powersetCard 2,
            ∑ i ∈ A, ∑ j ∈ A.erase i, (M i j) ^ 2) =
          ∑ A ∈ (Finset.univ : Finset ι).powersetCard 2,
            ∑ p ∈ (Finset.univ : Finset ι).offDiag with ({p.1, p.2} : Finset ι) = A,
              (M p.1 p.2) ^ 2 := by
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hcard2 := (Finset.mem_powersetCard.mp hA).2
        rw [Finset.sum_sigma' A (fun i ↦ A.erase i) (fun i j ↦ (M i j) ^ 2)]
        refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_)
          (fun a _ b _ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
        · rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
          rcases Finset.mem_erase.mp hp2 with ⟨hne, hp2'⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,
            Finset.mem_univ _, hne.symm⟩, ?_⟩
          refine Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hp1 (Finset.singleton_subset_iff.mpr hp2')) ?_
          rw [Finset.card_pair hne.symm, hcard2]
        · exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
        · rcases Finset.mem_filter.mp hp with ⟨hpoff, hpeq⟩
          rcases Finset.mem_offDiag.mp hpoff with ⟨_, _, hne⟩
          refine ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨?_, Finset.mem_erase.mpr ⟨hne.symm, ?_⟩⟩, rfl⟩
          · rw [← hpeq]; exact Finset.mem_insert_self _ _
          · rw [← hpeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [hmap, Finset.sum_fiberwise_of_maps_to]
      intro p hp
      rcases Finset.mem_offDiag.mp hp with ⟨_, _, hne⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
    rw [h1, h2]
  have h2sum :
      -2 * M.principalMinorSum 2 = ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
    rw [hfib, Matrix.principalMinorSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hA).2
    rw [hpair hij]
    have hsum2 : (∑ x ∈ ({i, j} : Finset ι), ∑ y ∈ ({i, j} : Finset ι).erase x, (M x y) ^ 2) =
        (M i j) ^ 2 + (M j i) ^ 2 := by
      rw [Finset.sum_pair hij, Finset.erase_insert (Finset.notMem_singleton.mpr hij),
        Finset.sum_singleton]
      have hji : ({i, j} : Finset ι).erase j = {i} := by
        ext x
        rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
        constructor
        · rintro ⟨hxj, rfl | rfl⟩
          · exact rfl
          · exact (hxj rfl).elim
        · rintro rfl; exact ⟨hij, Or.inl rfl⟩
      rw [hji, Finset.sum_singleton]
    have hji : M j i = M i j := by
      have := congrArg (fun N ↦ N i j) hsym
      simpa [Matrix.transpose_apply] using this
    rw [hsum2, hji]
    ring
  linarith

/-- Helper identity for $2 \times 2$ principal minors of a zero-diagonal real symmetric matrix
whose entries are non-negative: $\sum_{|A|=2} \sqrt{|M_A|} = \frac{1}{2} \sum_{i \neq j} M_{ij}$.
-/
theorem sum_powersetCard_two_sqrt_abs_principalMinor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hsym : M.IsSymm) (hdiag : ∀ i, M i i = 0) (hnonneg : ∀ i j, 0 ≤ M i j) :
    (∑ A ∈ (Finset.univ : Finset ι).powersetCard 2, Real.sqrt |M.principalMinor A|) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i j := by
  classical
  have hpair : ∀ {i j : ι} (hij : i ≠ j),
      M.principalMinor ({i, j} : Finset ι) = -(M i j) ^ 2 := by
    intro i j hij
    let e : ({i, j} : Finset ι) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = i then 0 else 1
        invFun := fun k ↦ if k = 0 then ⟨i, Finset.mem_insert_self i {j}⟩
          else ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp
          · rcases Finset.mem_singleton.mp hx' with rfl
            simp [hij.symm]
        right_inv := fun k ↦ by
          fin_cases k
          · simp
          · simp [hij.symm] }
    rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_two]
    have h00 : (M.submatrix Subtype.val Subtype.val).submatrix e.symm e.symm 0 0 = 0 := by
      simp [e, hdiag i]
    have h11 : (M.submatrix Subtype.val Subtype.val).submatrix e.symm e.symm 1 1 = 0 := by
      simp [e, hdiag j]
    have h01 : (M.submatrix Subtype.val Subtype.val).submatrix e.symm e.symm 0 1 = M i j := by
      simp [e]
    have h10 : (M.submatrix Subtype.val Subtype.val).submatrix e.symm e.symm 1 0 = M j i := by
      simp [e]
    have hji : M j i = M i j := by
      have := congrArg (fun N ↦ N i j) hsym
      simpa [Matrix.transpose_apply] using this
    rw [h00, h11, h01, h10, hji]
    ring
  have hsqrt_pair : ∀ {i j : ι} (hij : i ≠ j),
      Real.sqrt |M.principalMinor ({i, j} : Finset ι)| = M i j := by
    intro i j hij
    rw [hpair hij, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (hnonneg i j)]
  have h2sum :
      2 * (∑ A ∈ (Finset.univ : Finset ι).powersetCard 2, Real.sqrt |M.principalMinor A|) =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i j := by
    have hfib :
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i j) =
          ∑ A ∈ (Finset.univ : Finset ι).powersetCard 2,
            ∑ i ∈ A, ∑ j ∈ A.erase i, M i j := by
      have h1 :
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i j) =
            ∑ p ∈ (Finset.univ : Finset ι).offDiag, M p.1 p.2 := by
        rw [Finset.sum_sigma' Finset.univ (fun i ↦ Finset.univ.erase i) (fun i j ↦ M i j)]
        refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_)
          (fun a _ b _ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
        · exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
            (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1.symm⟩
        · exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
        · rcases Finset.mem_offDiag.mp hp with ⟨_, _, hne⟩
          exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩⟩, rfl⟩
      have h2 :
          (∑ A ∈ (Finset.univ : Finset ι).powersetCard 2,
            ∑ i ∈ A, ∑ j ∈ A.erase i, M i j) =
            ∑ p ∈ (Finset.univ : Finset ι).offDiag, M p.1 p.2 := by
        have hmap :
            (∑ A ∈ (Finset.univ : Finset ι).powersetCard 2,
              ∑ i ∈ A, ∑ j ∈ A.erase i, M i j) =
            ∑ A ∈ (Finset.univ : Finset ι).powersetCard 2,
              ∑ p ∈ (Finset.univ : Finset ι).offDiag with ({p.1, p.2} : Finset ι) = A,
                M p.1 p.2 := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hcard2 := (Finset.mem_powersetCard.mp hA).2
          rw [Finset.sum_sigma' A (fun i ↦ A.erase i) (fun i j ↦ M i j)]
          refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_)
            (fun a _ b _ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
          · rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
            rcases Finset.mem_erase.mp hp2 with ⟨hne, hp2'⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,
              Finset.mem_univ _, hne.symm⟩, ?_⟩
            refine Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hp1 (Finset.singleton_subset_iff.mpr hp2')) ?_
            rw [Finset.card_pair hne.symm, hcard2]
          · exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
          · rcases Finset.mem_filter.mp hp with ⟨hpoff, hpeq⟩
            rcases Finset.mem_offDiag.mp hpoff with ⟨_, _, hne⟩
            refine ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨?_, Finset.mem_erase.mpr ⟨hne.symm, ?_⟩⟩, rfl⟩
            · rw [← hpeq]; exact Finset.mem_insert_self _ _
            · rw [← hpeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [hmap, Finset.sum_fiberwise_of_maps_to]
        intro p hp
        rcases Finset.mem_offDiag.mp hp with ⟨_, _, hne⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
      rw [h1, h2]
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hA).2
    rw [hsqrt_pair hij]
    have hsum2 : (∑ x ∈ ({i, j} : Finset ι), ∑ y ∈ ({i, j} : Finset ι).erase x, M x y) =
        M i j + M j i := by
      rw [Finset.sum_pair hij, Finset.erase_insert (Finset.notMem_singleton.mpr hij),
        Finset.sum_singleton]
      have hji : ({i, j} : Finset ι).erase j = {i} := by
        ext x
        rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
        constructor
        · rintro ⟨hxj, rfl | rfl⟩
          · exact rfl
          · exact (hxj rfl).elim
        · rintro rfl; exact ⟨hij, Or.inl rfl⟩
      rw [hji, Finset.sum_singleton]
    have hji : M j i = M i j := by
      have := congrArg (fun N ↦ N i j) hsym
      simpa [Matrix.transpose_apply] using this
    rw [hsum2, hji, two_mul]
  linarith

/-- **Theorem 4.1 (`Part1.tex`, lines 211--268)**: for any loopless multi-hypergraph `H`, the second
reversed characteristic polynomial coefficient $c_2 = (U(H)).\mathrm{principalMinorSum}\ 2$
equals $-\frac{1}{2}\left(\sum_{i=1}^k \lambda_i^2\right) = -\sum_{E' \in E(H)} m_H(E')^2
|\tau(E')|$. In particular, `c₂ = unifiedCharpolyCoeff ℝ H 2` is non-positive and equals
`-\sum_{E'} m_H(E')^2 |\tau(E')|`. -/
theorem principalMinorSum_two_unifiedMatrix {H : MultiHypergraph V E} (hH : IsLoopless H) :
    let _ := Classical.decEq (unifiedIndex H)
    ((unifiedMatrix ℝ H).principalMinorSum 2) =
      -((∑ S ∈ distinctEdges H, (edgeMult H S) ^ 2 * #(twoPartitions S) : ℕ) : ℝ) := by
  classical
  intro _
  have hdiag : ∀ S : unifiedIndex H, unifiedMatrix ℝ H S S = 0 :=
    unifiedMatrix_apply_diag_of_isLoopless ℝ hH
  have hpm := principalMinorSum_two_of_isSymm_of_diag_zero (unifiedMatrix ℝ H)
    (isSymm_unifiedMatrix ℝ H) hdiag
  have hoff :
      (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
        (unifiedMatrix ℝ H S S') ^ 2) =
      ((2 * ∑ S ∈ distinctEdges H, (edgeMult H S) ^ 2 * #(twoPartitions S) : ℕ) : ℝ) := by
    have hnat :
        (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
          if Disjoint S.1 S'.1 then (edgeMult H (S.1 ∪ S'.1)) ^ 2 else 0) =
        2 * ∑ S ∈ distinctEdges H, (edgeMult H S) ^ 2 * #(twoPartitions S) := by
      convert sum_unifiedIndex_offDiag_weight H (fun S ↦ (edgeMult H S) ^ 2) fun S h ↦ by
        rw [edgeMult_eq_zero_of_notMem_distinctEdges h, zero_pow two_ne_zero]
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    have heq :
        (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S, (unifiedMatrix ℝ H S S') ^ 2) =
          ((∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
            if Disjoint S.1 S'.1 then (edgeMult H (S.1 ∪ S'.1)) ^ 2 else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun S' hS' ↦ ?_
      have hne : S ≠ S' := (Finset.mem_erase.mp hS').1.symm
      rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
        Subsingleton.elim (Classical.decEq V) inferInstance,
        Subsingleton.elim (Classical.dec (Disjoint S.1 S'.1)) inferInstance,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      split_ifs <;> simp
    exact heq.trans hcast
  rw [hpm, hoff]
  push_cast
  ring

/-- **Theorem 4.1 (`Part1.tex`, lines 256--262)**: for any loopless multi-hypergraph `H`,
$\sum_{|T|=2} \sqrt{|\det(\mathbf{U}(H)[T \mid T])|} = \sum_{e \in E^*(H)} m(e) |\tau(e)|$. -/
theorem sum_powersetCard_two_sqrt_abs_principalMinor_unifiedMatrix {H : MultiHypergraph V E}
    (hH : IsLoopless H) :
    let _ := Classical.decEq (unifiedIndex H)
    (∑ T ∈ (Finset.univ : Finset (unifiedIndex H)).powersetCard 2,
      Real.sqrt |(unifiedMatrix ℝ H).principalMinor T|) =
      ((∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S) : ℕ) : ℝ) := by
  classical
  intro _
  have hdiag : ∀ S : unifiedIndex H, unifiedMatrix ℝ H S S = 0 :=
    unifiedMatrix_apply_diag_of_isLoopless ℝ hH
  have hnonneg : ∀ S S' : unifiedIndex H, 0 ≤ unifiedMatrix ℝ H S S' := fun S S' ↦ by
    rw [unifiedMatrix_apply]
    split_ifs <;> positivity
  have hsqrt := sum_powersetCard_two_sqrt_abs_principalMinor (unifiedMatrix ℝ H)
    (isSymm_unifiedMatrix ℝ H) hdiag hnonneg
  have hoff :
      (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S, unifiedMatrix ℝ H S S') =
      ((2 * ∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S) : ℕ) : ℝ) := by
    have hnat :
        (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
          if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0) =
        2 * ∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S) := by
      convert sum_unifiedIndex_offDiag_weight H (edgeMult H) fun S h ↦
        edgeMult_eq_zero_of_notMem_distinctEdges h
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    have heq :
        (∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S, unifiedMatrix ℝ H S S') =
          ((∑ S : unifiedIndex H, ∑ S' ∈ Finset.univ.erase S,
            if Disjoint S.1 S'.1 then edgeMult H (S.1 ∪ S'.1) else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun S' hS' ↦ ?_
      have hne : S ≠ S' := (Finset.mem_erase.mp hS').1.symm
      rw [unifiedMatrix_apply, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
        Subsingleton.elim (Classical.decEq V) inferInstance,
        Subsingleton.elim (Classical.dec (Disjoint S.1 S'.1)) inferInstance,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    exact heq.trans hcast
  rw [hsqrt, hoff]
  push_cast
  ring

/-- **Theorem 4.1, simple specialization (`Part1.tex`, lines 261--262)**: if `H` is a simple
hypergraph, then the sum of all $2 \times 2$ principal minors of $\mathbf{U}(H)$ equals
$-\sum_{e \in E(H)} |\tau(e)|$. -/
theorem principalMinorSum_two_unifiedMatrix_of_isSimple {H : MultiHypergraph V E}
    (hH : IsSimple H) :
    let _ := Classical.decEq (unifiedIndex H)
    ((unifiedMatrix ℝ H).principalMinorSum 2) =
      -((∑ e ∈ H.edges, #(twoPartitions (H.inc e)) : ℕ) : ℝ) := by
  classical
  intro _
  rw [principalMinorSum_two_unifiedMatrix hH.1]
  congr 1
  have hsum : (∑ S ∈ distinctEdges H, (edgeMult H S) ^ 2 * #(twoPartitions S)) =
      ∑ e ∈ H.edges, #(twoPartitions (H.inc e)) := by
    have h1 : (∑ S ∈ distinctEdges H, (edgeMult H S) ^ 2 * #(twoPartitions S)) =
        ∑ S ∈ distinctEdges H, #(twoPartitions S) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [edgeMult_eq_one_of_mem_distinctEdges hH.2 hS, one_pow, one_mul]
    rw [h1, distinctEdges_def,
      Subsingleton.elim (Classical.decEq (Finset V)) inferInstance, Finset.sum_image]
    intro e₁ he₁ e₂ he₂ hinc
    exact hH.2 he₁ he₂ hinc
  exact congrArg (Nat.cast (R := ℝ)) hsum

end Section4

end Papers.arxiv_2411_07214
