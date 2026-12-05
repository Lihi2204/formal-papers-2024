module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, "Solution to an open problem on
   Laplacian ratio", arXiv:2402.15669, https://arxiv.org/abs/2402.15669. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15669.TreeGrafting

/-!
# Counterexamples for Source Discrepancies (`arXiv:2402.15669v1`)

Compiling Lean 4 counterexamples on genuine trees satisfying every standing and local hypothesis of
T. Wu, X. Dong, H.-J. Lai, and X. Zeng, *Solution to an open problem on Laplacian ratio*
(`arXiv:2402.15669v1`, CC BY 4.0), backing the items documented in
`README.md#formalization-notes`:

1. **Lemma 2.8 (iii), Case 2 (`line 362`)**: when `diam(T_{r-i}) = 2` (so `T_{r-i} ≅ S_{r-i}` has
   order `r - i ≥ 3`), the source claims `G₁ ≅ G₁'` and `π(G₁) = π(G₁')`. Taking `H' = P_2`,
   `r - i = 3`, and `T_{r-i} = S_3` yields `G₁ ≃g B(5, 3)` (`5` vertices, diameter `3`,
   `π(G₁) = 8/3`) and `G₁' = attachLeaves P_2 0 3 ≃g S_5` (`5` vertices, diameter `2`,
   `π(G₁') = 2`), so `G₁ ≇ G₁'` and `π(G₁') < π(G₁)`.
2. **Lemma 2.9, equations `(10)` and `(13)` (`lines 611, 622-623`)**: eq. `(10)` writes
   `(s + s + 2)` instead of `(t + 2)` for `d_{T'}(v)`, leading to eq. `(13)`
   `per L_u(T') ≥ (5(s + t)/4) per L_u(T'')`. Taking `T'' = P_4`, `u = 1`, `v = 2`, `s = t = 1`
   gives `per L_u(T'') = 3`, `per L_{u,v}(T'') = 1`, and
   `per L_u(T') = 5 < 15/2 = (5(1 + 1)/4) per L_u(T'')`.
-/

namespace Papers.arxiv_2402_15669

open SimpleGraph

section Errata

/-! ### 1. Lemma 2.8 (iii), Case 2 (`line 362`) -/

private def graftP2S3IsoB53 :
    graftTree (pathGraph 2) (starGraph (Sum.inl () : Unit ⊕ Fin 2)) 0 (.inl ()) ≃g
      broomGraph 5 3 where
  toFun
    | .inl i => if i = 0 then .inl 1 else .inl 2
    | .inr (.inl ()) => .inl 0
    | .inr (.inr k) => .inr ⟨k.1, by omega⟩
  invFun
    | .inl j =>
      if j = 0 then .inr (.inl ())
      else if j = 1 then .inl 0
      else .inl 1
    | .inr l => .inr (.inr ⟨l.1, by omega⟩)
  left_inv x := by
    rcases x with i | (u | k)
    · fin_cases i <;> simp
    · simp
    · fin_cases k <;> simp
  right_inv y := by
    rcases y with j | l
    · fin_cases j <;> simp
    · fin_cases l <;> simp
  map_rel_iff' := by
    rw [broomGraph_eq_attachLeaves (by omega)]
    rintro (i₁ | (u₁ | k₁)) (i₂ | (u₂ | k₂))
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [pathGraph_adj]
    · fin_cases i₁ <;> simp [pathGraph_adj]
    · fin_cases i₁ <;> fin_cases k₂ <;> simp
    · fin_cases i₂ <;> simp [pathGraph_adj]
    · simp
    · fin_cases k₂ <;> simp
    · fin_cases k₁ <;> fin_cases i₂ <;> simp
    · fin_cases k₁ <;> simp
    · fin_cases k₁ <;> fin_cases k₂ <;> simp

private def attachP2ThreeIsoS5 :
    attachLeaves (pathGraph 2) 0 3 ≃g starGraph (Sum.inl () : Unit ⊕ Fin 4) where
  toFun
    | .inl i => if i = 0 then .inl () else .inr 0
    | .inr k => .inr ⟨k.1 + 1, by omega⟩
  invFun
    | .inl () => .inl 0
    | .inr j => if hj : j.1 = 0 then .inl 1 else .inr ⟨j.1 - 1, by omega⟩
  left_inv x := by
    rcases x with i | k
    · fin_cases i <;> decide
    · fin_cases k <;> decide
  right_inv y := by
    rcases y with ⟨⟩ | j
    · rfl
    · fin_cases j <;> decide
  map_rel_iff' := by
    rintro (i₁ | k₁) (i₂ | k₂)
    · fin_cases i₁ <;> fin_cases i₂ <;> decide
    · fin_cases i₁ <;> fin_cases k₂ <;> decide
    · fin_cases k₁ <;> fin_cases i₂ <;> decide
    · fin_cases k₁ <;> fin_cases k₂ <;> decide

/-- Counterexample to Lemma 2.8 (iii), Case 2 (`line 362`): for `H' = P_2`, `r - i = 3`, and
`T_{r-i} = S_3` (a tree of order `3` and diameter `2` with center `w_i` having degree `3` in `G₁`),
`G₁` and `G₁'` both have `5` vertices (`G₁ ≃g B(5, 3)` has diameter `3`, whereas `G₁' ≃g S_5` has
diameter `2`), so `G₁` and `G₁'` are not isomorphic, and `π(G₁') = 2 < 8/3 = π(G₁)`. -/
public theorem erratum_lemma2_8_case2_counterexample :
    let H' := pathGraph 2
    let Tr := starGraph (Sum.inl () : Unit ⊕ Fin 2)
    let G₁ := graftTree H' Tr 0 (.inl ())
    let G₁' := attachLeaves H' 0 3
    H'.IsTree ∧ Tr.IsTree ∧ Tr.diam = 2 ∧ G₁.degree (.inr (.inl ())) = 3 ∧
      Fintype.card (Fin 2 ⊕ (Unit ⊕ Fin 2)) = Fintype.card (Fin 2 ⊕ Fin 3) ∧
      IsEmpty (G₁ ≃g G₁') ∧ laplacianRatio G₁' < laplacianRatio G₁ := by
  intro H' Tr G₁ G₁'
  have hH' : H'.IsTree := isTree_pathGraph.mpr (by omega)
  have hTr : Tr.IsTree := isTree_starGraph _
  have hdiam : Tr.diam = 2 :=
    SimpleGraph.diam_starGraph_eq_two (Sum.inl ()) ⟨.inr 0, .inr 1, by simp, by simp, by decide⟩
  have hdeg : G₁.degree (.inr (.inl ())) = 3 := by
    have hd : ∀ inst, @SimpleGraph.degree _ Tr (.inl ()) inst = 2 := by
      intro inst
      have hd0 : Tr.degree (.inl ()) = 2 := by
        rw [← card_neighborFinset_eq_degree]
        have hs : Tr.neighborFinset (.inl ()) =
            (Finset.univ : Finset (Fin 2)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext (u | k) <;> simp [Tr, mem_neighborFinset]
        rw [hs, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact Subsingleton.elim inst _ ▸ hd0
    have h1 : ∀ inst,
        @SimpleGraph.degree _ (graftTree H' Tr 0 (.inl ())) (.inr (.inl ())) inst = 3 := by
      intro inst
      have h2 := degree_graftTree_inr_self H' Tr 0 (.inl ())
      rw [hd _] at h2
      exact Subsingleton.elim inst _ ▸ h2
    exact h1 _
  have hcard_eq : Fintype.card (Fin 2 ⊕ (Unit ⊕ Fin 2)) = Fintype.card (Fin 2 ⊕ Fin 3) := by
    simp
  have hnot_iso : IsEmpty (G₁ ≃g G₁') := by
    refine ⟨fun e ↦ ?_⟩
    have hdeg_e : G₁.degree (e.symm (.inl 0)) = 4 := by
      rw [← e.degree_eq, e.apply_symm_apply]
      decide
    rcases hx : e.symm (.inl 0) with i | (u | k)
    · fin_cases i <;> rw [hx] at hdeg_e <;> revert hdeg_e <;> decide
    · cases u; rw [hx] at hdeg_e; revert hdeg_e; decide
    · fin_cases k <;> rw [hx] at hdeg_e <;> revert hdeg_e <;> decide
  have hpi_G₁ : laplacianRatio G₁ = 8 / 3 := by
    rw [Iso.laplacianRatio_eq graftP2S3IsoB53, laplacianRatio_broomGraph (by omega) (by omega),
      thm1LowerBound_def]
    norm_num
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith [show (1 + Real.sqrt 2) ^ 1 = 1 + Real.sqrt 2 by ring,
      show (1 - Real.sqrt 2) ^ 1 = 1 - Real.sqrt 2 by ring]
  have hpi_G₁' : laplacianRatio G₁' = 2 := by
    rw [Iso.laplacianRatio_eq attachP2ThreeIsoS5, laplacianRatio_starGraph (m := 4) (by omega)]
  refine ⟨hH', hTr, hdiam, hdeg, hcard_eq, hnot_iso, ?_⟩
  linarith

/-! ### 2. Lemma 2.9, equations `(10)` & `(13)` (`lines 611, 622-623`) -/

private lemma path4_degree_eq (i : Fin 4) (S : Finset (Fin 4)) (d : ℕ)
    (hset : (pathGraph 4).neighborFinset i = S) (hcard : S.card = d) :
    (pathGraph 4).degree i = d := by
  rw [← card_neighborFinset_eq_degree, hset, hcard]

private lemma lapMinorPerm_path4_sub :
    lapMinorPerm ℝ (pathGraph 4) {0, 1, 2} = 1 ∧
    lapMinorPerm ℝ (pathGraph 4) {1, 2} = 1 ∧
    lapMinorPerm ℝ (pathGraph 4) {1, 2, 3} = 1 ∧
    lapMinorPerm ℝ (pathGraph 4) {1} = 3 := by
  have htree4 : (pathGraph 4).IsTree := isTree_pathGraph (n := 4).mpr (by omega)
  have hac : (pathGraph 4).IsAcyclic := htree4.2
  have hd0 : (pathGraph 4).degree 0 = 1 :=
    path4_degree_eq 0 {1} 1
      (by ext j; fin_cases j <;> simp [mem_neighborFinset, pathGraph_adj])
      (Finset.card_singleton _)
  have hd2 : (pathGraph 4).degree 2 = 2 :=
    path4_degree_eq 2 {1, 3} 2
      (by ext j; fin_cases j <;> simp [mem_neighborFinset, pathGraph_adj])
      (Finset.card_pair (by decide))
  have hd3 : (pathGraph 4).degree 3 = 1 :=
    path4_degree_eq 3 {2} 1
      (by ext j; fin_cases j <;> simp [mem_neighborFinset, pathGraph_adj])
      (Finset.card_singleton _)
  have h0123 : ({0, 1, 2, 3} : Set (Fin 4)) = Set.univ := by
    ext j; fin_cases j <;> simp
  have h012 : lapMinorPerm ℝ (pathGraph 4) {0, 1, 2} = 1 := by
    rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum (G := pathGraph 4) hac _ (v := 3) (by simp),
      Finset.sum_eq_zero (fun u hu ↦ by
        simp [mem_neighborFinset, pathGraph_adj] at hu; fin_cases u <;> simp at hu),
      add_zero, hd3,
      lapMinorPerm_congr ℝ (pathGraph 4) (show insert (3 : Fin 4) {0, 1, 2} = Set.univ by
        rw [← h0123]; ext j; fin_cases j <;> simp),
      lapMinorPerm_univ]
    norm_num
  have h12 : lapMinorPerm ℝ (pathGraph 4) {1, 2} = 1 := by
    rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum (G := pathGraph 4) hac _ (v := 0) (by simp),
      Finset.sum_eq_zero (fun u hu ↦ by
        simp [mem_neighborFinset, pathGraph_adj] at hu; fin_cases u <;> simp at hu),
      add_zero, hd0,
      lapMinorPerm_congr ℝ (pathGraph 4) (show insert (0 : Fin 4) {1, 2} = {0, 1, 2} by
        ext j; fin_cases j <;> simp),
      h012]
    norm_num
  have h123 : lapMinorPerm ℝ (pathGraph 4) {1, 2, 3} = 1 := by
    rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum (G := pathGraph 4) hac _ (v := 0) (by simp),
      Finset.sum_eq_zero (fun u hu ↦ by
        simp [mem_neighborFinset, pathGraph_adj] at hu; fin_cases u <;> simp at hu),
      add_zero, hd0,
      lapMinorPerm_congr ℝ (pathGraph 4)
        (show insert (0 : Fin 4) {1, 2, 3} = Set.univ by rw [← h0123]),
      lapMinorPerm_univ]
    norm_num
  have h1 : lapMinorPerm ℝ (pathGraph 4) {1} = 3 := by
    rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum (G := pathGraph 4) hac _ (v := 2) (by simp),
      Finset.sum_eq_single 3 (fun u hu hne ↦ by
        simp [mem_neighborFinset, pathGraph_adj] at hu; fin_cases u <;> simp_all)
        (fun hnot ↦ by exfalso; apply hnot; simp [mem_neighborFinset, pathGraph_adj]),
      hd2,
      lapMinorPerm_congr ℝ (pathGraph 4) (show insert (2 : Fin 4) {1} = {1, 2} by
        ext j; fin_cases j <;> simp),
      lapMinorPerm_congr ℝ (pathGraph 4) (show insert (3 : Fin 4) (insert 2 {1}) = {1, 2, 3} by
        ext j; fin_cases j <;> simp),
      h12, h123]
    norm_num
  exact ⟨h012, h12, h123, h1⟩

/-- Counterexample to Lemma 2.9, equation `(13)` (`line 623`): for `T'' = P_4`, `u = 1`, `v = 2`,
and `s = t = 1`, `per L_u(T') = 5 < 15/2 = (5(s + t)/4) * per L_u(T'')`. -/
public theorem erratum_lemma2_9_eq13_counterexample :
    let T'' := pathGraph 4
    let u : Fin 4 := 1
    let v : Fin 4 := 2
    let T' := attachLeaves T'' v 1
    T''.IsTree ∧ T''.Adj u v ∧ T''.degree u = 2 ∧ T''.degree v = 2 ∧
      lapMinorPerm ℝ T' {.inl u} < (5 * ((1 : ℝ) + 1) / 4) * lapMinorPerm ℝ T'' {u} := by
  intro T'' u v T'
  have hT'' : T''.IsTree := isTree_pathGraph (n := 4).mpr (by omega)
  have hadj : T''.Adj u v := by simp [T'', u, v, pathGraph_adj]
  have hdegu : T''.degree u = 2 :=
    path4_degree_eq u {0, 2} 2
      (by ext j; fin_cases j <;> simp [u, mem_neighborFinset, pathGraph_adj])
      (Finset.card_pair (by decide))
  have hdegv : T''.degree v = 2 :=
    path4_degree_eq v {1, 3} 2
      (by ext j; fin_cases j <;> simp [v, mem_neighborFinset, pathGraph_adj])
      (Finset.card_pair (by decide))
  have ⟨_, hW, _, hU⟩ := lapMinorPerm_path4_sub
  have hT'_u : lapMinorPerm ℝ T' {.inl u} = 5 := by
    rw [lapMinorPerm_attachLeaves_inl_of_ne (R := ℝ) hT'' (by decide : u ≠ v) 1, hU, hW]
    norm_num
  refine ⟨hT'', hadj, hdegu, hdegv, ?_⟩
  rw [hT'_u, hU]
  norm_num

end Errata

end Papers.arxiv_2402_15669
