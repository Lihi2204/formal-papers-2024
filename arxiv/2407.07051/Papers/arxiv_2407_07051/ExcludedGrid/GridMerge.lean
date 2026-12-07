module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridPool

/-!
# Excluded Grid Theorem Helper: `GridMerge`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

open scoped Finset

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

public section GridMerge

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-! ### Single merge step -/

/-- Single merge step given an `exists_merge_bridge` output (Case 1 or Case 2), strictly reducing
`#st.I` by `1` while preserving all `MergePool` invariants. -/
theorem MergePool.exists_mergeStep {π : Finset (Finset V)} {t C₀ D w : ℕ}
    (st : MergePool H π t C₀ D w)
    (ht : 1 ≤ t) (hC₀ : 1 ≤ C₀) (hw : 4 ≤ w) (hpart : IsClusterPartition π)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) H)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected)
    (hdeg_ub : ∀ C ∈ π, degM H C ≤ C₀ * w)
    (hsmall_sparse : ∀ U ⊆ π.filter fun C ↦ degM H C < w,
      100 * #(internalCutEdges H U) ≤ cutM H U)
    (hI2 : 2 ≤ #st.I)
    (hdiam : ∀ r ∈ st.I, (st.sc r).tree.diamH ≤ D)
    (hcomp_bd : ∀ r ∈ st.I, ∀ K ∈ clusterComps H (st.sc r).dom, w / 2 ≤ cutM H K)
    (h34 : ∀ r ∈ st.I, ∀ x ∈ π \ st.I.biUnion (fun r' ↦ (st.sc r').dom),
      4 * wtBetween H {x} (st.sc r).dom < 3 * degM H x) :
    ∃ st' : MergePool H π t C₀ D w, #st'.I < #st.I := by
  classical
  let d : ℕ := 2 ^ t
  let U_all : Finset (Finset V) := st.I.biUnion fun r ↦ (st.sc r).dom
  let S_clean : Finset (Finset V) := π \ U_all
  have hunified := st.exists_unifiedBridge ht hw hpart hfree hC_conn hsmall_sparse hI2 hcomp_bd h34
  dsimp only at hunified
  obtain ⟨r₁, hr₁, r₂, hr₂, hne12, hbal, F, X, hXsub, Δhist, frozen',
    hFnn, hFval, hFcap, hFstart, hFwalk, hFlong, hfr'_inv, hunfr', hc2bd', hpsi_step⟩ := hunified
  let k_m := mergeKMax t C₀ D
  let F_tr := F.filter fun pw ↦ decide (pw.1.length - 1 ≤ 2 * k_m + 1)
  have hFtr_nn : IsNonnegFlow F_tr := isNonnegFlow_filter hFnn _
  have hFtr_cap : RespectsCap (clusterCap H) F_tr := respectsCap_filter hFnn hFcap _
  have hcard1 : #(st.sc r₁).tree.verts ≤ mergeNMax t C₀ D :=
    BuildTree.card_verts_le_of_anchorBound (mergeM_zero _) (mergeM_step _)
      (st.sc r₁).tree_wf (st.sc r₁).tree_bal (hdiam r₁ hr₁) (st.anc_sub r₁ hr₁)
  have hcard2 : #(st.sc r₂).tree.verts ≤ mergeNMax t C₀ D :=
    BuildTree.card_verts_le_of_anchorBound (mergeM_zero _) (mergeM_step _)
      (st.sc r₂).tree_wf (st.sc r₂).tree_bal (hdiam r₂ hr₂) (st.anc_sub r₂ hr₂)
  have hdeg_sum1 : ∑ u ∈ (st.sc r₁).tree.verts, (degM H u : ℝ) ≤
      (mergeNMax t C₀ D : ℝ) * (C₀ : ℝ) * (w : ℝ) := by
    calc ∑ u ∈ (st.sc r₁).tree.verts, (degM H u : ℝ)
        ≤ ∑ _u ∈ (st.sc r₁).tree.verts, ((C₀ : ℝ) * (w : ℝ)) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          exact_mod_cast hdeg_ub u ((st.sc r₁).dom_sub ((st.sc r₁).verts_sub hu))
      _ = (#(st.sc r₁).tree.verts : ℝ) * ((C₀ : ℝ) * (w : ℝ)) := by simp
      _ ≤ (mergeNMax t C₀ D : ℝ) * ((C₀ : ℝ) * (w : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (by positivity)
      _ = _ := by ring
  have hdeg_sum2 : ∑ v ∈ (st.sc r₂).tree.verts, (degM H v : ℝ) ≤
      (mergeNMax t C₀ D : ℝ) * (C₀ : ℝ) * (w : ℝ) := by
    calc ∑ v ∈ (st.sc r₂).tree.verts, (degM H v : ℝ)
        ≤ ∑ _v ∈ (st.sc r₂).tree.verts, ((C₀ : ℝ) * (w : ℝ)) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          exact_mod_cast hdeg_ub v ((st.sc r₂).dom_sub ((st.sc r₂).verts_sub hv))
      _ = (#(st.sc r₂).tree.verts : ℝ) * ((C₀ : ℝ) * (w : ℝ)) := by simp
      _ ≤ (mergeNMax t C₀ D : ℝ) * ((C₀ : ℝ) * (w : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (by positivity)
      _ = _ := by ring
  have hFtr_val : (w : ℝ) ≤ (440 * (d : ℝ)) * flowValue F_tr := by
    have hcomp :
        F.filter (fun pw ↦ !decide (pw.1.length - 1 ≤ 2 * k_m + 1)) =
          F.filter (fun pw ↦ decide (2 * k_m + 2 ≤ pw.1.length - 1)) := by
      congr 1; funext pw; by_cases h : pw.1.length - 1 ≤ 2 * k_m + 1
      · have h2 : ¬ (2 * k_m + 2 ≤ pw.1.length - 1) := by omega
        simp [h, h2]
      · have h2 : 2 * k_m + 2 ≤ pw.1.length - 1 := by omega
        simp [h, h2]
    have hsplit := flowValue_filter_add_not F (fun pw ↦ decide (pw.1.length - 1 ≤ 2 * k_m + 1))
    rw [hcomp] at hsplit
    have hlong_bd := hFlong k_m
    have h3ge : (880 * (d : ℝ) * (mergeNMax t C₀ D : ℝ) * (C₀ : ℝ)) ≤ (3 : ℝ) ^ k_m := by
      have hnat : 880 * d * mergeNMax t C₀ D * C₀ ≤ 3 ^ k_m := nat_le_three_pow k_m
      exact_mod_cast hnat
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ k_m := by positivity
    have hlong_nn := flowValue_nonneg (isNonnegFlow_filter hFnn
      (fun pw ↦ decide (2 * k_m + 2 ≤ pw.1.length - 1)))
    have hlong_le : (440 * (d : ℝ)) *
        flowValue (F.filter fun pw ↦ decide (2 * k_m + 2 ≤ pw.1.length - 1)) ≤ (w : ℝ) := by
      have hmul : (440 * (d : ℝ)) * (3 : ℝ) ^ k_m *
          flowValue (F.filter fun pw ↦ decide (2 * k_m + 2 ≤ pw.1.length - 1)) ≤
          (3 : ℝ) ^ k_m * (w : ℝ) := by
        calc (440 * (d : ℝ)) * (3 : ℝ) ^ k_m *
              flowValue (F.filter fun pw ↦ decide (2 * k_m + 2 ≤ pw.1.length - 1))
            = (440 * (d : ℝ)) * ((3 : ℝ) ^ k_m *
                flowValue (F.filter fun pw ↦ decide (2 * k_m + 2 ≤ pw.1.length - 1))) := by ring
          _ ≤ (440 * (d : ℝ)) * (2 * (mergeNMax t C₀ D : ℝ) * (C₀ : ℝ) * (w : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith
          _ = (880 * (d : ℝ) * (mergeNMax t C₀ D : ℝ) * (C₀ : ℝ)) * (w : ℝ) := by ring
          _ ≤ (3 : ℝ) ^ k_m * (w : ℝ) :=
              mul_le_mul_of_nonneg_right h3ge (Nat.cast_nonneg w)
      nlinarith
    nlinarith
  have hsum_start : ∑ u ∈ (st.sc r₁).tree.verts, flowStartLoad F_tr u = flowValue F_tr :=
    sum_flowStartLoad_eq_flowValue fun pw hpw ↦ (hFwalk pw (List.mem_filter.mp hpw).1).1
  obtain ⟨u₀, hu₀, hu₀_bd⟩ := exists_depth_weighted_anchor (c := mergeCoeff t C₀ D)
    (st.sc r₁).tree_wf (st.sc r₁).tree_bal (hdiam r₁ hr₁) (st.anc_sub r₁ hr₁)
    hsum_start (flowValue_nonneg hFtr_nn)
  have hsum_pair : ∑ v ∈ (st.sc r₂).tree.verts, flowPairLoad F_tr u₀ v = flowStartLoad F_tr u₀ :=
    sum_flowPairLoad_eq_flowStartLoad (fun pw hpw ↦ (hFwalk pw (List.mem_filter.mp hpw).1).2.1) u₀
  obtain ⟨v₀, hv₀, hv₀_max⟩ := Finset.exists_max_image (st.sc r₂).tree.verts
    (fun v ↦ flowPairLoad F_tr u₀ v) (BuildTree.verts_nonempty (st.sc r₂).tree)
  have hv₀_bd : flowStartLoad F_tr u₀ ≤
      (mergeNMax t C₀ D : ℝ) * flowPairLoad F_tr u₀ v₀ := by
    have hnn_p : 0 ≤ flowPairLoad F_tr u₀ v₀ := flowPairLoad_nonneg hFtr_nn u₀ v₀
    calc flowStartLoad F_tr u₀
        = ∑ v ∈ (st.sc r₂).tree.verts, flowPairLoad F_tr u₀ v := hsum_pair.symm
      _ ≤ ∑ _v ∈ (st.sc r₂).tree.verts, flowPairLoad F_tr u₀ v₀ := Finset.sum_le_sum hv₀_max
      _ = (#(st.sc r₂).tree.verts : ℝ) * flowPairLoad F_tr u₀ v₀ := by simp
      _ ≤ (mergeNMax t C₀ D : ℝ) * flowPairLoad F_tr u₀ v₀ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) hnn_p
  let F_step := F_tr.filter fun pw ↦ decide (pw.1.head? = some u₀ ∧ pw.1.getLast? = some v₀)
  have hFstep_val : flowValue F_step = flowPairLoad F_tr u₀ v₀ :=
    flowValue_filter_pair_eq_flowPairLoad F_tr u₀ v₀
  have hFstep_lb : (w : ℝ) ≤
      (440 * (d : ℝ) * (mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ) ^ 2) *
        flowValue F_step := by
    have hu₀_dep : (st.sc r₁).tree.attachDepth u₀ < mergeDepthCap D := by
      have h1 := BuildTree.attachDepth_le_fDiam (st.sc r₁).tree_wf (st.sc r₁).tree_bal hu₀
      have hfmono : ∀ a b : ℕ, a ≤ b → BuildTree.fDiam a ≤ BuildTree.fDiam b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | @step m _ ih =>
            change BuildTree.fDiam a ≤ (m + 1) * (BuildTree.fDiam m + 1)
            have : BuildTree.fDiam m + 1 ≤ (m + 1) * (BuildTree.fDiam m + 1) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
            omega
      exact Nat.lt_succ_of_le (h1.trans (hfmono _ _ (hdiam r₁ hr₁)))
    have hM_le : (mergeM (mergeCoeff t C₀ D) ((st.sc r₁).tree.attachDepth u₀) : ℝ) ≤
        (mergeNMax t C₀ D : ℝ) := by exact_mod_cast mergeM_le_mergeNMax hu₀_dep
    have hst_nn := flowStartLoad_nonneg hFtr_nn u₀
    have h1 : flowValue F_tr ≤ ((mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ)) *
        flowStartLoad F_tr u₀ := by
      refine hu₀_bd.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _)) hst_nn
    have h2 : flowValue F_tr ≤ ((mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ) ^ 2) *
        flowValue F_step := by
      rw [hFstep_val]
      calc flowValue F_tr
          ≤ ((mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ)) * flowStartLoad F_tr u₀ := h1
        _ ≤ ((mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ)) *
              ((mergeNMax t C₀ D : ℝ) * flowPairLoad F_tr u₀ v₀) :=
            mul_le_mul_of_nonneg_left hv₀_bd (by positivity)
        _ = ((mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ) ^ 2) * flowPairLoad F_tr u₀ v₀ := by
            ring
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 440 * (d : ℝ))
    linarith
  have hdisj12 : Disjoint (st.sc r₁).dom (st.sc r₂).dom := st.dom_disj hr₁ hr₂ hne12
  let sc_m := (st.sc r₁).mergePair (st.sc r₂) hpart hdisj12 hu₀ hv₀ hbal
  let I' := st.I.erase r₂
  let sc' : Finset V → SuperCluster H π w := fun r ↦ if r = r₁ then sc_m else st.sc r
  let histDem' : Finset V → ℕ := fun y ↦
    if y ∈ (st.sc r₁).dom then st.histDem y + Δhist y else st.histDem y
  let case2Uses' : Finset V → ℕ := fun x ↦ st.case2Uses x + if x ∈ X then 1 else 0
  let bridgeEdges' : Finset V → Finset (Sym2 (Finset V)) := fun x ↦
    if x ∈ X then insert s(u₀, v₀) (st.bridgeEdges x) else st.bridgeEdges x
  let stepFlow' : Finset V → Finset V → ClusterFlow (Finset V) := fun x y ↦
    if x = u₀ ∧ y = v₀ then F_step
    else if x = v₀ ∧ y = u₀ then flowReverse F_step
    else st.stepFlow x y
  have hdom' : ∀ r, (sc' r).dom =
      if r = r₁ then (st.sc r₁).dom ∪ (st.sc r₂).dom else (st.sc r).dom := fun r ↦ by
    by_cases h : r = r₁ <;> simp [sc', sc_m, h, mergePair_dom]
  have hbi_eq : I'.biUnion (fun r ↦ (sc' r).dom) = U_all := by
    ext C
    simp only [Finset.mem_biUnion, I', Finset.mem_erase, U_all]
    constructor
    · rintro ⟨r, ⟨hn2, hrI⟩, hC⟩
      rw [hdom' r] at hC
      by_cases hr1 : r = r₁
      · subst hr1; simp only [↓reduceIte, Finset.mem_union] at hC
        rcases hC with h1 | h2
        · exact ⟨r, hrI, h1⟩
        · exact ⟨r₂, hr₂, h2⟩
      · simp only [hr1, ↓reduceIte] at hC
        exact ⟨r, hrI, hC⟩
    · rintro ⟨r, hrI, hC⟩
      by_cases hr2 : r = r₂
      · subst hr2
        exact ⟨r₁, ⟨hne12, hr₁⟩, by rw [hdom' r₁]; simp [hC]⟩
      · refine ⟨r, ⟨hr2, hrI⟩, ?_⟩
        rw [hdom' r]
        by_cases hr1 : r = r₁
        · subst hr1; simp [hC]
        · simp [hr1, hC]
  have hcharge_m : ∀ u ∈ sc_m.tree.verts,
      (sc_m.tree.anchorCount u : ℝ) * (w : ℝ) ≤
        ((mergeDepthCap D : ℝ) *
          (mergeM (mergeCoeff t C₀ D) (sc_m.tree.attachDepth u) : ℝ) *
          (440 * (d : ℝ))) *
        ∑ y ∈ sc_m.dom, ((histDem' y : ℝ) / (sc_m.inCap y : ℝ)) *
          flowStartLoad (sc_m.phi y) u := by
    have hdisjT : Disjoint (st.sc r₁).tree.verts (st.sc r₂).tree.verts :=
      hdisj12.mono (st.sc r₁).verts_sub (st.sc r₂).verts_sub
    have hdom_m : sc_m.dom = (st.sc r₁).dom ∪ (st.sc r₂).dom := rfl
    have htree_m : sc_m.tree = BuildTree.merge (st.sc r₁).tree (st.sc r₂).tree u₀ v₀ := rfl
    intro u hu
    rw [htree_m, BuildTree.verts_merge, Finset.mem_union] at hu
    have hsum_ge1 : ∀ a ∈ (st.sc r₁).tree.verts,
        ∑ y ∈ (st.sc r₁).dom,
            (((st.histDem y + Δhist y : ℕ) : ℝ) / ((st.sc r₁).inCap y : ℝ)) *
              flowStartLoad ((st.sc r₁).phi y) a ≤
          ∑ y ∈ sc_m.dom, ((histDem' y : ℝ) / (sc_m.inCap y : ℝ)) *
            flowStartLoad (sc_m.phi y) a := by
      intro a _
      rw [hdom_m, Finset.sum_union hdisj12]
      have h1eq : ∑ y ∈ (st.sc r₁).dom, ((histDem' y : ℝ) / (sc_m.inCap y : ℝ)) *
            flowStartLoad (sc_m.phi y) a =
          ∑ y ∈ (st.sc r₁).dom,
            (((st.histDem y + Δhist y : ℕ) : ℝ) / ((st.sc r₁).inCap y : ℝ)) *
              flowStartLoad ((st.sc r₁).phi y) a :=
        Finset.sum_congr rfl fun y hy ↦ by
          simp [histDem', sc_m, mergePair_inCap, mergePair_phi, hy]
      have h2nn : 0 ≤ ∑ y ∈ (st.sc r₂).dom, ((histDem' y : ℝ) / (sc_m.inCap y : ℝ)) *
          flowStartLoad (sc_m.phi y) a :=
        Finset.sum_nonneg fun y hy ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (flowStartLoad_nonneg (sc_m.phi_nn y (Finset.mem_union_right _ hy)) a)
      linarith
    rcases hu with hu1 | hu2
    · have hun2 : u ∉ (st.sc r₂).tree.verts := Finset.disjoint_left.mp hdisjT hu1
      have hdep_eq : sc_m.tree.attachDepth u = (st.sc r₁).tree.attachDepth u := by
        simp [htree_m, attachDepth_merge_eq, hu1]
      have hanc2 : (st.sc r₂).tree.anchorCount u = 0 :=
        anchorCount_eq_zero_of_not_mem (st.sc r₂).tree_wf hun2
      by_cases huu₀ : u = u₀
      · subst huu₀
        have hanc_eq : sc_m.tree.anchorCount u = (st.sc r₁).tree.anchorCount u + 1 := by
          simp [htree_m, anchorCount_merge_eq, hanc2]
        rw [hanc_eq, hdep_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have hprev := st.anc_charge r₁ hr₁ u hu1
        have hinc : (w : ℝ) ≤ ((mergeDepthCap D : ℝ) *
            (mergeM (mergeCoeff t C₀ D) ((st.sc r₁).tree.attachDepth u) : ℝ) *
            (440 * (d : ℝ))) *
          ∑ y ∈ (st.sc r₁).dom, ((Δhist y : ℝ) / ((st.sc r₁).inCap y : ℝ)) *
            flowStartLoad ((st.sc r₁).phi y) u := by
          have hfl_le : flowStartLoad F_tr u ≤
              ∑ y ∈ (st.sc r₁).dom, ((Δhist y : ℝ) / ((st.sc r₁).inCap y : ℝ)) *
                flowStartLoad ((st.sc r₁).phi y) u :=
            (flowStartLoad_filter_le hFnn _ u).trans (hFstart u hu1)
          have hmul1 : (w : ℝ) ≤ (440 * (d : ℝ)) *
              (((mergeDepthCap D : ℝ) *
                (mergeM (mergeCoeff t C₀ D) ((st.sc r₁).tree.attachDepth u) : ℝ)) *
                flowStartLoad F_tr u) :=
            hFtr_val.trans (mul_le_mul_of_nonneg_left hu₀_bd (by positivity))
          have hmul2 := mul_le_mul_of_nonneg_left hfl_le
            (by positivity : (0 : ℝ) ≤ (mergeDepthCap D : ℝ) *
              (mergeM (mergeCoeff t C₀ D) ((st.sc r₁).tree.attachDepth u) : ℝ) * (440 * (d : ℝ)))
          linarith
        have hadd_sum :
            (∑ y ∈ (st.sc r₁).dom, ((st.histDem y : ℝ) / ((st.sc r₁).inCap y : ℝ)) *
                flowStartLoad ((st.sc r₁).phi y) u) +
              (∑ y ∈ (st.sc r₁).dom, ((Δhist y : ℝ) / ((st.sc r₁).inCap y : ℝ)) *
                flowStartLoad ((st.sc r₁).phi y) u) =
            ∑ y ∈ (st.sc r₁).dom,
              (((st.histDem y + Δhist y : ℕ) : ℝ) / ((st.sc r₁).inCap y : ℝ)) *
                flowStartLoad ((st.sc r₁).phi y) u := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Nat.cast_add]; ring
        have hstep := add_le_add hprev (by dsimp only [d] at hinc; push_cast at hinc; exact hinc)
        rw [← mul_add, hadd_sum] at hstep
        dsimp only [d]; push_cast
        exact hstep.trans (mul_le_mul_of_nonneg_left (hsum_ge1 u hu1) (by positivity))
      · have hanc_eq : sc_m.tree.anchorCount u = (st.sc r₁).tree.anchorCount u := by
          simp [htree_m, anchorCount_merge_eq, hanc2, huu₀]
        rw [hanc_eq, hdep_eq]
        dsimp only [d]; push_cast
        refine (st.anc_charge r₁ hr₁ u hu1).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.sum_le_sum fun y hy ↦ ?_).trans (hsum_ge1 u hu1)
        refine mul_le_mul_of_nonneg_right ?_ (flowStartLoad_nonneg ((st.sc r₁).phi_nn y hy) u)
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast Nat.le_add_right (st.histDem y) (Δhist y)
    · have hun1 : u ∉ (st.sc r₁).tree.verts := Finset.disjoint_right.mp hdisjT hu2
      have hne_u₀ : u ≠ u₀ := fun h ↦ hun1 (h ▸ hu₀)
      have hanc1 : (st.sc r₁).tree.anchorCount u = 0 :=
        anchorCount_eq_zero_of_not_mem (st.sc r₁).tree_wf hun1
      have hanc_eq : sc_m.tree.anchorCount u = (st.sc r₂).tree.anchorCount u := by
        simp [htree_m, anchorCount_merge_eq, hanc1, hne_u₀]
      have hdep_le : (st.sc r₂).tree.attachDepth u ≤ sc_m.tree.attachDepth u :=
        BuildTree.attachDepth_le_of_isSubtree (.right (.refl _)) sc_m.tree_wf hu2
      have hM_le : (mergeM (mergeCoeff t C₀ D) ((st.sc r₂).tree.attachDepth u) : ℝ) ≤
          (mergeM (mergeCoeff t C₀ D) (sc_m.tree.attachDepth u) : ℝ) := by
        exact_mod_cast mergeM_mono (mergeCoeff t C₀ D) hdep_le
      have hsum_ge2 :
          ∑ y ∈ (st.sc r₂).dom, ((st.histDem y : ℝ) / ((st.sc r₂).inCap y : ℝ)) *
              flowStartLoad ((st.sc r₂).phi y) u ≤
            ∑ y ∈ sc_m.dom, ((histDem' y : ℝ) / (sc_m.inCap y : ℝ)) *
              flowStartLoad (sc_m.phi y) u := by
        rw [hdom_m, Finset.sum_union hdisj12]
        have h2eq : ∑ y ∈ (st.sc r₂).dom, ((histDem' y : ℝ) / (sc_m.inCap y : ℝ)) *
              flowStartLoad (sc_m.phi y) u =
            ∑ y ∈ (st.sc r₂).dom, ((st.histDem y : ℝ) / ((st.sc r₂).inCap y : ℝ)) *
              flowStartLoad ((st.sc r₂).phi y) u := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hyn1 : y ∉ (st.sc r₁).dom := Finset.disjoint_right.mp hdisj12 hy
          simp [histDem', sc_m, mergePair_inCap, mergePair_phi, hyn1]
        have h1nn : 0 ≤ ∑ y ∈ (st.sc r₁).dom, ((histDem' y : ℝ) / (sc_m.inCap y : ℝ)) *
            flowStartLoad (sc_m.phi y) u :=
          Finset.sum_nonneg fun y hy ↦
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (flowStartLoad_nonneg (sc_m.phi_nn y (Finset.mem_union_left _ hy)) u)
        linarith
      have hsum_nn : 0 ≤ ∑ y ∈ (st.sc r₂).dom, ((st.histDem y : ℝ) / ((st.sc r₂).inCap y : ℝ)) *
          flowStartLoad ((st.sc r₂).phi y) u :=
        Finset.sum_nonneg fun y hy ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (flowStartLoad_nonneg ((st.sc r₂).phi_nn y hy) u)
      rw [hanc_eq]
      dsimp only [d]; push_cast
      refine (st.anc_charge r₂ hr₂ u hu2).trans ?_
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _))
          (by positivity)) hsum_nn).trans ?_
      exact mul_le_mul_of_nonneg_left hsum_ge2 (by positivity)
  have hpsi_new : ∀ r ∈ I', ∀ y ∈ (sc' r).dom,
      histDem' y +
        (∑ x ∈ π \ I'.biUnion (fun r' ↦ (sc' r').dom),
          (16 * d - case2Uses' x) * #(edgeBetween H y x)) +
        wtBetween H {y} ((I'.erase r).biUnion fun r' ↦ (sc' r').dom)
        ≤ 16 * d * (sc' r).birthOut y := by
    intro r hr y hy
    rw [hbi_eq]
    rcases Finset.mem_erase.mp hr with ⟨hnr2, hrI⟩
    have hcase2_le : ∑ x ∈ S_clean, (16 * d - case2Uses' x) * #(edgeBetween H y x) ≤
        ∑ x ∈ S_clean, (16 * d - st.case2Uses x) * #(edgeBetween H y x) :=
      Finset.sum_le_sum fun x _ ↦
        Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.le_add_right _ _) _)
    by_cases hrr1 : r = r₁
    · subst hrr1
      have hbi_er : (I'.erase r).biUnion (fun r' ↦ (sc' r').dom) =
          ((st.I.erase r₂).erase r).biUnion (fun r' ↦ (st.sc r').dom) := by
        refine Finset.biUnion_congr rfl fun r' hr' ↦ ?_
        rw [hdom' r']
        simp [(Finset.mem_erase.mp hr').1]
      rw [hbi_er]
      simp only [hdom' r, ↓reduceIte, Finset.mem_union] at hy
      rcases hy with hy1 | hy2
      · have hbo : (sc' r).birthOut y = (st.sc r).birthOut y := by
          simp [sc', sc_m, mergePair_birthOut, hy1]
        rw [hbo]
        simp only [histDem', hy1, ↓reduceIte]
        have hstep := hpsi_step y hy1
        have hold := st.psi_bound r hrI y hy1
        dsimp only [S_clean, U_all, d, case2Uses'] at hstep hold ⊢
        omega
      · have hyn1 : y ∉ (st.sc r).dom := Finset.disjoint_right.mp hdisj12 hy2
        have hbo : (sc' r).birthOut y = (st.sc r₂).birthOut y := by
          simp [sc', sc_m, mergePair_birthOut, hyn1]
        rw [hbo]
        simp only [histDem', hyn1, ↓reduceIte]
        have hwt_le : wtBetween H {y} (((st.I.erase r₂).erase r).biUnion fun r' ↦ (st.sc r').dom) ≤
            wtBetween H {y} ((st.I.erase r₂).biUnion fun r' ↦ (st.sc r').dom) := by
          have hyπ : y ∈ π := (st.sc r₂).dom_sub hy2
          have hsub1 : (st.I.erase r₂).biUnion (fun r' ↦ (st.sc r').dom) ⊆ π :=
            Finset.biUnion_subset.mpr fun r' _ ↦ (st.sc r').dom_sub
          have hsub2 : ((st.I.erase r₂).erase r).biUnion (fun r' ↦ (st.sc r').dom) ⊆ π :=
            Finset.biUnion_subset.mpr fun r' _ ↦ (st.sc r').dom_sub
          have hsub_er : ((st.I.erase r₂).erase r).biUnion (fun r' ↦ (st.sc r').dom) ⊆
              (st.I.erase r₂).biUnion (fun r' ↦ (st.sc r').dom) :=
            Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
          have hyn2 : y ∉ (st.I.erase r₂).biUnion (fun r' ↦ (st.sc r').dom) := by
            intro h; rcases Finset.mem_biUnion.mp h with ⟨r', hr', hyr'⟩
            rcases Finset.mem_erase.mp hr' with ⟨hn2, hr'I⟩
            exact Finset.disjoint_left.mp (st.dom_disj hr'I hr₂ hn2) hyr' hy2
          rw [wtBetween_singleton_left H hpart hyπ hsub2 (fun h ↦ hyn2 (hsub_er h)),
            wtBetween_singleton_left H hpart hyπ hsub1 hyn2]
          exact Finset.sum_le_sum_of_subset hsub_er
        have hold := st.psi_bound r₂ hr₂ y hy2
        dsimp only [S_clean, U_all, d, case2Uses'] at hcase2_le hold ⊢
        omega
    · have hyD : y ∈ (st.sc r).dom := by rw [hdom' r] at hy; simpa [hrr1] using hy
      have hyn1 : y ∉ (st.sc r₁).dom := Finset.disjoint_left.mp (st.dom_disj hrI hr₁ hrr1) hyD
      have hbo : (sc' r).birthOut y = (st.sc r).birthOut y := by simp [sc', hrr1]
      rw [hbo]
      simp only [histDem', hyn1, ↓reduceIte]
      have hbi_er : (I'.erase r).biUnion (fun r' ↦ (sc' r').dom) =
          (st.I.erase r).biUnion (fun r' ↦ (st.sc r').dom) := by
        ext C
        simp only [Finset.mem_biUnion, I', Finset.mem_erase]
        constructor
        · rintro ⟨r', ⟨hnr, hn2, hr'I⟩, hC⟩
          rw [hdom' r'] at hC
          by_cases hr'1 : r' = r₁
          · subst hr'1; simp only [↓reduceIte, Finset.mem_union] at hC
            rcases hC with h1 | h2
            · exact ⟨r', ⟨hnr, hr'I⟩, h1⟩
            · exact ⟨r₂, ⟨Ne.symm hnr2, hr₂⟩, h2⟩
          · simp only [hr'1, ↓reduceIte] at hC
            exact ⟨r', ⟨hnr, hr'I⟩, hC⟩
        · rintro ⟨r', ⟨hnr, hr'I⟩, hC⟩
          by_cases hr'2 : r' = r₂
          · subst hr'2
            exact ⟨r₁, ⟨Ne.symm hrr1, hne12, hr₁⟩, by rw [hdom' r₁]; simp [hC]⟩
          · refine ⟨r', ⟨hnr, hr'2, hr'I⟩, ?_⟩
            rw [hdom' r']
            by_cases hr'1 : r' = r₁
            · subst hr'1; simp [hC]
            · simp [hr'1, hC]
      rw [hbi_er]
      have hold := st.psi_bound r hrI y hyD
      dsimp only [S_clean, U_all, d, case2Uses'] at hcase2_le hold ⊢
      omega
  have hanc_m : ∀ u ∈ sc_m.tree.verts,
      sc_m.tree.anchorCount u ≤
        mergeCoeff t C₀ D * mergeM (mergeCoeff t C₀ D) (sc_m.tree.attachDepth u) := by
    intro u hu
    have hch := hcharge_m u hu
    have hhist_le : ∀ y ∈ sc_m.dom, (histDem' y : ℝ) ≤ (16 * (d : ℝ)) * (sc_m.birthOut y : ℝ) := by
      intro y hy
      have hpsi := hpsi_new r₁ (Finset.mem_erase.mpr ⟨hne12, hr₁⟩) y (by simpa [sc'] using hy)
      have hbo : (sc' r₁).birthOut y = sc_m.birthOut y := by simp [sc']
      rw [hbo] at hpsi
      have hnat : histDem' y ≤ 16 * d * sc_m.birthOut y := by omega
      exact_mod_cast hnat
    have hsum_bd :
        ∑ y ∈ sc_m.dom, ((histDem' y : ℝ) / (sc_m.inCap y : ℝ)) * flowStartLoad (sc_m.phi y) u ≤
          (24 * (d : ℝ)) * ((C₀ : ℝ) * (w : ℝ)) := by
      have h1 : ∑ y ∈ sc_m.dom, ((histDem' y : ℝ) / (sc_m.inCap y : ℝ)) *
            flowStartLoad (sc_m.phi y) u ≤
          (16 * (d : ℝ)) * ∑ y ∈ sc_m.dom,
            ((sc_m.birthOut y : ℝ) / (sc_m.inCap y : ℝ)) * flowStartLoad (sc_m.phi y) u := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hnn := flowStartLoad_nonneg (sc_m.phi_nn y hy) u
        have hle := hhist_le y hy
        calc ((histDem' y : ℝ) / (sc_m.inCap y : ℝ)) * flowStartLoad (sc_m.phi y) u
            ≤ (((16 * (d : ℝ)) * (sc_m.birthOut y : ℝ)) / (sc_m.inCap y : ℝ)) *
                flowStartLoad (sc_m.phi y) u :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)) hnn
          _ = (16 * (d : ℝ)) * (((sc_m.birthOut y : ℝ) / (sc_m.inCap y : ℝ)) *
                flowStartLoad (sc_m.phi y) u) := by ring
      have h2 := sc_m.sum_birthOut_startLoad_le hu
      have h3 : (degM H u : ℝ) ≤ (C₀ : ℝ) * (w : ℝ) := by
        exact_mod_cast hdeg_ub u (sc_m.dom_sub (sc_m.verts_sub hu))
      nlinarith
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hfin : (sc_m.tree.anchorCount u : ℝ) * (w : ℝ) ≤
        ((mergeCoeff t C₀ D * mergeM (mergeCoeff t C₀ D) (sc_m.tree.attachDepth u) : ℕ) : ℝ) *
          (w : ℝ) := by
      have hmul := hch.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
      refine hmul.trans_eq ?_
      rw [mergeCoeff_def]
      dsimp only [d]
      push_cast
      ring
    exact_mod_cast le_of_mul_le_mul_right hfin hw_pos
  -- Build the updated `MergePool` with `#I' = #st.I - 1 < #st.I`.
  refine ⟨{
    I := I'
    sc := sc'
    frozen := frozen'
    histDem := histDem'
    case2Uses := case2Uses'
    bridgeEdges := bridgeEdges'
    stepFlow := stepFlow'
    I_ne := ⟨r₁, Finset.mem_erase.mpr ⟨hne12, hr₁⟩⟩
    dom_disj := fun a ha b hb hne ↦ by
      dsimp only [Function.onFun]
      rcases Finset.mem_erase.mp ha with ⟨ha2, haI⟩
      rcases Finset.mem_erase.mp hb with ⟨hb2, hbI⟩
      rw [hdom' a, hdom' b]
      by_cases ha1 : a = r₁ <;> by_cases hb1 : b = r₁
      · exact (hne (ha1.trans hb1.symm)).elim
      · subst ha1; simp only [↓reduceIte, hb1]
        exact Finset.disjoint_union_left.mpr
          ⟨st.dom_disj haI hbI hne, st.dom_disj hr₂ hbI (Ne.symm hb2)⟩
      · subst hb1; simp only [ha1, ↓reduceIte]
        exact Finset.disjoint_union_right.mpr
          ⟨st.dom_disj haI hbI hne, st.dom_disj haI hr₂ ha2⟩
      · simp only [ha1, hb1, ↓reduceIte]; exact st.dom_disj haI hbI hne
    clean_small := by rw [hbi_eq]; exact st.clean_small
    frozen_inv := fun x hx A₀ hfr ↦ by
      rw [hbi_eq] at hx ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hfr'_inv x hx A₀ hfr
      refine ⟨h1, h2, h3, ?_⟩
      have hfilt : (I'.filter fun r ↦ ((sc' r).dom ∩ A₀).Nonempty) =
          (st.I.erase r₂).filter fun r ↦
            ((if r = r₁ then (st.sc r₁).dom ∪ (st.sc r₂).dom else (st.sc r).dom) ∩ A₀).Nonempty :=
        Finset.filter_congr fun r _ ↦ by rw [hdom' r]
      rw [hfilt]; exact h4
    unfrozen_uses := by rw [hbi_eq]; exact hunfr'
    case2_bound := hc2bd'
    bridge_card := fun x ↦ by
      dsimp only [bridgeEdges', case2Uses']
      by_cases hxX : x ∈ X
      · simp only [hxX, ↓reduceIte]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (st.bridge_card x) 1)
      · simp only [hxX, ↓reduceIte, add_zero]
        exact st.bridge_card x
    psi_bound := hpsi_new
    anc_sub := fun r hr s hs u hu ↦ by
      rcases Finset.mem_erase.mp hr with ⟨_, hrI⟩
      by_cases hrr1 : r = r₁
      · subst hrr1
        simp only [sc', ↓reduceIte] at hs
        cases hs with
        | refl => exact hanc_m u hu
        | left h1 => exact st.anc_sub r hrI s h1 u hu
        | right h2 => exact st.anc_sub r₂ hr₂ s h2 u hu
      · simp only [sc', hrr1, ↓reduceIte] at hs
        exact st.anc_sub r hrI s hs u hu
    anc_charge := fun r hr u hu ↦ by
      rcases Finset.mem_erase.mp hr with ⟨_, hrI⟩
      by_cases hrr1 : r = r₁
      · subst hrr1
        have hm := hcharge_m u (by simpa [sc'] using hu)
        dsimp only [d] at hm; push_cast at hm
        simpa [sc'] using hm
      · simp only [sc', hrr1, ↓reduceIte] at hu ⊢
        refine (st.anc_charge r hrI u hu).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hyn1 : y ∉ (st.sc r₁).dom :=
          Finset.disjoint_left.mp (st.dom_disj hrI hr₁ hrr1) hy
        simp [histDem', hyn1]
    step_inv := fun r hr s₁ s₂ a b hsub x y hxy ↦ by
      rcases Finset.mem_erase.mp hr with ⟨hrn2, hrI⟩
      have hdisjT : Disjoint (st.sc r₁).tree.verts (st.sc r₂).tree.verts :=
        hdisj12.mono (st.sc r₁).verts_sub (st.sc r₂).verts_sub
      have hold_step : ∀ (r₀ : Finset V) (hr₀ : r₀ ∈ st.I),
          BuildTree.IsSubtree (.merge s₁ s₂ a b) (st.sc r₀).tree →
          (r₀ = r ∨ (r = r₁ ∧ r₀ = r₂)) →
          let F₀ := stepFlow' x y
          IsNonnegFlow F₀ ∧
          (w : ℝ) ≤ (440 * (2 ^ t : ℝ) * (mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ) ^ 2) *
            flowValue F₀ ∧
          RespectsCap (clusterCap H) F₀ ∧
          (∀ pw ∈ F₀,
            pw.1.head? = some x ∧
            pw.1.getLast? = some y ∧
            pw.1.Nodup ∧
            pw.1.length - 1 ≤ 2 * mergeKMax t C₀ D + 1 ∧
            (∀ e ∈ BuildTree.pathEdges pw.1, e.1 ≠ e.2 ∧ (edgeBetween H e.1 e.2).Nonempty) ∧
            (∀ c ∈ pw.1, c = x ∨ c = y ∨
              (c ∈ π ∧ degM H c < w ∧
                (s(x, y) ∈ bridgeEdges' c ∨
                  (c ∈ (sc' r).dom \ (sc' r).tree.verts ∧
                    BuildTree.IsSubtree ((sc' r).owner c) (sc' r).tree ∧
                    BuildTree.isCrossingStep ((sc' r).owner c).verts (x, y) = true))))) := by
        intro r₀ hr₀ hsub₀ hcase
        have hwf₀ := hsub₀.wellFormed (st.sc r₀).tree_wf
        have ha₀ : a ∈ (st.sc r₀).tree.verts :=
          hsub₀.verts_subset (Finset.mem_union_left _ hwf₀.2.2.2.1)
        have hb₀ : b ∈ (st.sc r₀).tree.verts :=
          hsub₀.verts_subset (Finset.mem_union_right _ hwf₀.2.2.2.2)
        have hx₀ : x ∈ (st.sc r₀).tree.verts := by
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hy₀ : y ∈ (st.sc r₀).tree.verts := by
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hne_uv : ¬ (x = u₀ ∧ y = v₀) := by
          rintro ⟨rfl, rfl⟩
          by_cases h1 : r₀ = r₁
          · subst h1; exact Finset.disjoint_right.mp hdisjT hv₀ hy₀
          · exact Finset.disjoint_left.mp
              ((st.dom_disj hr₀ hr₁ h1).mono (st.sc r₀).verts_sub (st.sc r₁).verts_sub) hx₀ hu₀
        have hne_vu : ¬ (x = v₀ ∧ y = u₀) := by
          rintro ⟨rfl, rfl⟩
          by_cases h1 : r₀ = r₁
          · subst h1; exact Finset.disjoint_right.mp hdisjT hv₀ hx₀
          · exact Finset.disjoint_left.mp
              ((st.dom_disj hr₀ hr₁ h1).mono (st.sc r₀).verts_sub (st.sc r₁).verts_sub) hy₀ hu₀
        have hfeq : stepFlow' x y = st.stepFlow x y := by
          dsimp only [stepFlow']; simp [hne_uv, hne_vu]
        obtain ⟨h1, h2, h3, h4⟩ := st.step_inv r₀ hr₀ s₁ s₂ a b hsub₀ x y hxy
        dsimp only
        rw [hfeq]
        refine ⟨h1, h2, h3, fun pw hpw ↦ ?_⟩
        obtain ⟨hhd, hlst, hnd, hlen, hedges, hint⟩ := h4 pw hpw
        refine ⟨hhd, hlst, hnd, hlen, hedges, fun c hc ↦ ?_⟩
        rcases hint c hc with rfl | rfl | ⟨hcπ, hcsm, hbr | ⟨hcdiff, hown, hcross⟩⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr ⟨hcπ, hcsm, Or.inl ?_⟩)
          dsimp only [bridgeEdges']
          split_ifs
          · exact Finset.mem_insert_of_mem hbr
          · exact hbr
        · refine Or.inr (Or.inr ⟨hcπ, hcsm, Or.inr ?_⟩)
          rcases Finset.mem_sdiff.mp hcdiff with ⟨hcD, hcnT⟩
          rcases hcase with rfl | ⟨rfl, rfl⟩
          · by_cases hrr1 : r₀ = r₁
            · subst hrr1
              refine ⟨Finset.mem_sdiff.mpr ⟨by simp [sc', sc_m, mergePair_dom, hcD],
                by simp only [sc', sc_m, mergePair_tree, ↓reduceIte, BuildTree.verts_merge,
                  Finset.mem_union, not_or]
                   exact ⟨hcnT, fun h ↦ Finset.disjoint_left.mp hdisj12 hcD
                     ((st.sc r₂).verts_sub h)⟩⟩,
                by simp only [sc', sc_m, mergePair_owner, mergePair_tree, ↓reduceIte, hcD]
                   exact BuildTree.IsSubtree.left hown,
                by simpa [sc', sc_m, mergePair_owner, hcD] using hcross⟩
            · simp only [sc', hrr1, ↓reduceIte]
              exact ⟨hcdiff, hown, hcross⟩
          · have hcn1 : c ∉ (st.sc r).dom := Finset.disjoint_right.mp hdisj12 hcD
            refine ⟨Finset.mem_sdiff.mpr ⟨by simp [sc', sc_m, mergePair_dom, hcD],
              by simp only [sc', sc_m, mergePair_tree, ↓reduceIte, BuildTree.verts_merge,
                Finset.mem_union, not_or]
                 exact ⟨fun h ↦ hcn1 ((st.sc r).verts_sub h), hcnT⟩⟩,
              by simp only [sc', sc_m, mergePair_owner, mergePair_tree, ↓reduceIte, hcn1]
                 exact BuildTree.IsSubtree.right hown,
              by simpa [sc', sc_m, mergePair_owner, hcn1] using hcross⟩
      by_cases hrr1 : r = r₁
      · subst hrr1
        simp only [sc', ↓reduceIte] at hsub
        cases hsub with
        | left h1 => exact hold_step r hrI h1 (Or.inl rfl)
        | right h2 => exact hold_step r₂ hr₂ h2 (Or.inr ⟨rfl, rfl⟩)
        | refl =>
            -- The newly created merge edge `(u₀, v₀)` or `(v₀, u₀)`.
            have huv_ne : u₀ ≠ v₀ := fun h ↦ Finset.disjoint_left.mp hdisjT hu₀ (h ▸ hv₀)
            have hFstep_lb' : (w : ℝ) ≤
                (440 * (2 ^ t : ℝ) * (mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ) ^ 2) *
                  flowValue F_step := by
              dsimp only [d] at hFstep_lb; push_cast at hFstep_lb; exact hFstep_lb
            have hFstep_walk : ∀ pw ∈ F_step,
                pw.1.head? = some u₀ ∧
                pw.1.getLast? = some v₀ ∧
                pw.1.Nodup ∧
                pw.1.length - 1 ≤ 2 * k_m + 1 ∧
                (∀ e ∈ BuildTree.pathEdges pw.1, e.1 ≠ e.2 ∧ (edgeBetween H e.1 e.2).Nonempty) ∧
                (∀ c ∈ pw.1, c = u₀ ∨ c = v₀ ∨
                  (c ∈ π ∧ degM H c < w ∧
                    (s(u₀, v₀) ∈ bridgeEdges' c ∨
                      (c ∈ sc_m.dom \ sc_m.tree.verts ∧
                        BuildTree.IsSubtree (sc_m.owner c) sc_m.tree ∧
                        BuildTree.isCrossingStep (sc_m.owner c).verts (u₀, v₀) = true)))) := by
              intro pw hpw
              rcases List.mem_filter.mp hpw with ⟨hpw_tr, hpair⟩
              rcases List.mem_filter.mp hpw_tr with ⟨hpwF, hlen_d⟩
              simp only [decide_eq_true_eq] at hpair hlen_d
              obtain ⟨-, -, hnd, hmemc, hedges⟩ := hFwalk pw hpwF
              refine ⟨hpair.1, hpair.2, hnd, hlen_d, hedges, fun c hc ↦ ?_⟩
              rcases hmemc c hc with hch | hcl | hcX | ⟨hcdiff, hsub1, u', hu'1, hu'h⟩ |
                  ⟨hcdiff, hsub2, v', hv'2, hv'h⟩
              · rw [hpair.1, Option.some.injEq] at hch; exact Or.inl hch.symm
              · rw [hpair.2, Option.some.injEq] at hcl; exact Or.inr (Or.inl hcl.symm)
              · have hcsm := st.clean_small (hXsub hcX)
                refine Or.inr (Or.inr ⟨(Finset.mem_filter.mp hcsm).1,
                  (Finset.mem_filter.mp hcsm).2, Or.inl ?_⟩)
                simp [bridgeEdges', hcX]
              · rcases Finset.mem_sdiff.mp hcdiff with ⟨hcD1, hcnT1⟩
                have hcπ := (st.sc r).dom_sub hcD1
                have hcsm := (st.sc r).absorbed_small c hcdiff
                rw [hpair.1, Option.some.injEq] at hu'h
                subst hu'h
                have hv₀n : v₀ ∉ ((st.sc r).owner c).verts := fun h ↦
                  Finset.disjoint_left.mp hdisjT (hsub1.verts_subset h) hv₀
                refine Or.inr (Or.inr ⟨hcπ, hcsm, Or.inr ⟨?_, ?_, ?_⟩⟩)
                · refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hcD1, ?_⟩
                  simp only [sc_m, mergePair_tree, BuildTree.verts_merge,
                    Finset.mem_union, not_or]
                  exact ⟨hcnT1, fun h ↦ Finset.disjoint_left.mp hdisj12 hcD1
                    ((st.sc r₂).verts_sub h)⟩
                · simp only [sc_m, mergePair_owner, mergePair_tree, hcD1, ↓reduceIte]
                  exact BuildTree.IsSubtree.left hsub1
                · simp only [sc_m, mergePair_owner, hcD1, ↓reduceIte,
                    isCrossingStep_eq, hu'1, hv₀n, decide_true, decide_false]
                  decide
              · rcases Finset.mem_sdiff.mp hcdiff with ⟨hcD2, hcnT2⟩
                have hcπ := (st.sc r₂).dom_sub hcD2
                have hcsm := (st.sc r₂).absorbed_small c hcdiff
                have hcn1 : c ∉ (st.sc r).dom := Finset.disjoint_right.mp hdisj12 hcD2
                rw [hpair.2, Option.some.injEq] at hv'h
                subst hv'h
                have hu₀n : u₀ ∉ ((st.sc r₂).owner c).verts := fun h ↦
                  Finset.disjoint_left.mp hdisjT hu₀ (hsub2.verts_subset h)
                refine Or.inr (Or.inr ⟨hcπ, hcsm, Or.inr ⟨?_, ?_, ?_⟩⟩)
                · refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hcD2, ?_⟩
                  simp only [sc_m, mergePair_tree, BuildTree.verts_merge,
                    Finset.mem_union, not_or]
                  exact ⟨fun h ↦ hcn1 ((st.sc r).verts_sub h), hcnT2⟩
                · simp only [sc_m, mergePair_owner, mergePair_tree, hcn1, ↓reduceIte]
                  exact BuildTree.IsSubtree.right hsub2
                · simp only [sc_m, mergePair_owner, hcn1, ↓reduceIte,
                    isCrossingStep_eq, hu₀n, hv'2, decide_true, decide_false]
                  decide
            rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · subst x; subst y
              dsimp only [stepFlow', sc']
              simp only [and_self, ↓reduceIte]
              exact ⟨isNonnegFlow_filter hFtr_nn _, hFstep_lb',
                respectsCap_filter hFtr_nn hFtr_cap _, hFstep_walk⟩
            · subst x; subst y
              dsimp only [stepFlow', sc']
              have hne_swap : ¬ (v₀ = u₀ ∧ u₀ = v₀) := fun h ↦ huv_ne h.1.symm
              simp only [hne_swap, and_self, ↓reduceIte]
              refine ⟨isNonnegFlow_reverse (isNonnegFlow_filter hFtr_nn _),
                by rw [flowValue_reverse]; exact hFstep_lb',
                fun e ↦ by rw [flowEdgeLoad_reverse]; exact respectsCap_filter hFtr_nn hFtr_cap _ e,
                fun pw hpw ↦ ?_⟩
              rcases mem_flowReverse.mp hpw with ⟨q, hq, rfl⟩
              obtain ⟨hhd, hlst, hnd, hlen, hedges, hint⟩ := hFstep_walk q hq
              refine ⟨by rwa [List.head?_reverse], by rwa [List.getLast?_reverse],
                List.nodup_reverse.mpr hnd, by simpa using hlen, fun e he ↦ ?_, fun c hc ↦ ?_⟩
              · rw [BuildTree.pathEdges_reverse] at he
                rcases List.mem_map.mp he with ⟨e', he', rfl⟩
                obtain ⟨hne', hadj'⟩ := hedges e' (List.mem_reverse.mp he')
                exact ⟨hne'.symm, by rwa [edgeBetween_comm]⟩
              · rcases hint c (List.mem_reverse.mp hc) with
                    rfl | rfl | ⟨hcπ, hcsm, hbr | ⟨hcd, hown, hcr⟩⟩
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨hcπ, hcsm, Or.inl (by rwa [Sym2.eq_swap])⟩)
                · exact Or.inr (Or.inr ⟨hcπ, hcsm, Or.inr ⟨hcd, hown,
                    by rwa [isCrossingStep_symm]⟩⟩)
      · simp only [sc', hrr1, ↓reduceIte] at hsub
        exact hold_step r hrI hsub (Or.inl rfl)
  }, Finset.card_erase_lt_of_mem hr₂⟩

/-! ### Terminal-cut closure and main Stage 3 extraction theorem -/

private lemma edgeCut_compl_eq (S : Finset V) :
    edgeCut H Sᶜ = edgeCut H S := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [mem_edgeCut, Finset.mem_compl]
  tauto

private lemma cutM_sdiff_eq {π S : Finset (Finset V)} (hpart : IsClusterPartition π) (hS : S ⊆ π) :
    cutM H (π \ S) = cutM H S := by
  have hcompl : (π \ S).biUnion id = (S.biUnion id)ᶜ := by
    ext v
    simp only [Finset.mem_compl, Finset.mem_biUnion, id_eq, Finset.mem_sdiff]
    constructor
    · rintro ⟨C, ⟨hCπ, hCnS⟩, hvC⟩ ⟨C', hC'S, hvC'⟩
      by_cases heq : C = C'
      · exact hCnS (heq ▸ hC'S)
      · exact Finset.disjoint_left.mp (hpart.2.1 hCπ (hS hC'S) heq) hvC hvC'
    · intro hnot
      have hvU : v ∈ π.biUnion id := by rw [hpart.2.2]; exact Finset.mem_univ v
      rcases Finset.mem_biUnion.mp hvU with ⟨C, hCπ, hvC⟩
      exact ⟨C, ⟨hCπ, fun hCS ↦ hnot ⟨C, hCS, hvC⟩⟩, hvC⟩
  simp only [cutM_eq, hcompl, edgeCut_compl_eq]

private lemma sum_degM_le_of_pot_bound {π : Finset (Finset V)} {C₀ D t w : ℕ}
    (sc : SuperCluster H π w) (hdeg_ub : ∀ C ∈ π, degM H C ≤ C₀ * w)
    (hcard : #sc.tree.verts ≤ mergeNMax t C₀ D) :
    2 * cutM H sc.dom + ∑ y ∈ sc.dom, degM H y ≤ 3 * mergeNMax t C₀ D * C₀ * w := by
  have hsum_dom : ∑ y ∈ sc.dom, degM H y =
      ∑ u ∈ sc.tree.verts, degM H u + ∑ z ∈ sc.dom \ sc.tree.verts, degM H z := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset sc.verts_sub]
  have hsum_v : ∑ u ∈ sc.tree.verts, degM H u ≤ mergeNMax t C₀ D * C₀ * w := by
    calc ∑ u ∈ sc.tree.verts, degM H u
        ≤ ∑ _u ∈ sc.tree.verts, (C₀ * w) :=
          Finset.sum_le_sum fun u hu ↦ hdeg_ub u (sc.dom_sub (sc.verts_sub hu))
      _ = #sc.tree.verts * (C₀ * w) := by simp
      _ ≤ mergeNMax t C₀ D * (C₀ * w) := Nat.mul_le_mul_right _ hcard
      _ = mergeNMax t C₀ D * C₀ * w := by ring
  have hpot := sc.pot_bound
  have hmul3 : 3 * (mergeNMax t C₀ D * C₀ * w) = 3 * mergeNMax t C₀ D * C₀ * w := by ring
  omega

private lemma card_inter_biUnion_le {π S : Finset (Finset V)} {T : Finset V} {Δ_cut k : ℕ}
    (hpart : IsClusterPartition π) (hS : S ⊆ π)
    (hTcard : #T = 2 * k)
    (hTsmall : ∀ C ∈ π, #(T ∩ C) ≤ k)
    (hTcut : ∀ C ∈ π, 3 * min #(T ∩ C) #(T \ C) ≤ Δ_cut * degM H C) :
    3 * #(T ∩ S.biUnion id) ≤ Δ_cut * ∑ C ∈ S, degM H C := by
  have hdisj : (S : Set (Finset V)).PairwiseDisjoint fun C ↦ T ∩ C := fun A hA B hB hne ↦
    (hpart.2.1 (hS hA) (hS hB) hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hinter : T ∩ S.biUnion id = S.biUnion fun C ↦ T ∩ C := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
    exact ⟨fun ⟨h1, C, hC, h2⟩ ↦ ⟨C, hC, h1, h2⟩, fun ⟨C, hC, h1, h2⟩ ↦ ⟨h1, C, hC, h2⟩⟩
  rw [hinter, Finset.card_biUnion hdisj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun C hCS ↦ ?_
  have hCπ : C ∈ π := hS hCS
  have hsm := hTsmall C hCπ
  have hsum_T : #(T ∩ C) + #(T \ C) = #T := Finset.card_inter_add_card_sdiff T C
  have hmin : min #(T ∩ C) #(T \ C) = #(T ∩ C) := min_eq_left (by omega)
  simpa [hmin] using hTcut C hCπ

/-- **Stage 3 Main Theorem**: given a good cluster partition `π` from `exists_goodClusterPartition`
with terminal set `T` of size `2 * k` satisfying the single parameter threshold
`Δ_cut * mergeNMax t C₀ D * C₀ * w ≤ k`, there exists a simple path `P` of at least `D + 2`
good clusters in `π`, together with `clusterCap H`-respecting bounded-hop step-flows along
every consecutive step of `P`, such that every small cluster appears in at most
`16 * 2 ^ t + 1` step-flows. -/
theorem exists_clusterPath_with_boundedFlows
    {π : Finset (Finset V)} {T : Finset V} {t C₀ D w Δ_cut k : ℕ}
    (ht : 1 ≤ t) (hC₀ : 1 ≤ C₀) (hw : 4 ≤ w) (hk : 0 < k)
    (hpart : IsClusterPartition π)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) H)
    (hC_conn : ∀ C ∈ π, (H.induce (C : Set V)).Connected)
    (hdeg_pos : ∀ C ∈ π, 0 < degM H C)
    (hdeg_ub : ∀ C ∈ π, degM H C ≤ C₀ * w)
    (hgood_ne : (π.filter fun C ↦ w ≤ degM H C).Nonempty)
    (hsmall_sparse : ∀ U ⊆ π.filter fun C ↦ degM H C < w,
      100 * #(internalCutEdges H U) ≤ cutM H U)
    (hcomp_cut : ∀ S ⊆ π, S.Nonempty → (H.induce (S.biUnion id : Set V)).Connected →
      (S ∩ (π.filter fun C ↦ w ≤ degM H C)).Nonempty → #(T ∩ S.biUnion id) ≤ k →
      w / 2 ≤ cutM H S)
    (hTcard : #T = 2 * k)
    (hTsmall : ∀ C ∈ π, #(T ∩ C) ≤ k)
    (hTcut : ∀ C ∈ π, 3 * min #(T ∩ C) #(T \ C) ≤ Δ_cut * degM H C)
    (hparam : Δ_cut * mergeNMax t C₀ D * C₀ * w ≤ k) :
    ∃ (P : List (Finset V)) (stepF : Finset V → Finset V → ClusterFlow (Finset V)),
      P.Nodup ∧
      D + 2 ≤ P.length ∧
      (∀ C ∈ P, C ∈ π ∧ w ≤ degM H C) ∧
      (∀ e ∈ BuildTree.pathEdges P,
        let F := stepF e.1 e.2
        IsNonnegFlow F ∧
        (w : ℝ) ≤ (440 * (2 ^ t : ℝ) * (mergeDepthCap D : ℝ) * (mergeNMax t C₀ D : ℝ) ^ 2) *
          flowValue F ∧
        RespectsCap (clusterCap H) F ∧
        (∀ pw ∈ F,
          pw.1.head? = some e.1 ∧
          pw.1.getLast? = some e.2 ∧
          pw.1.Nodup ∧
          pw.1.length - 1 ≤ 2 * mergeKMax t C₀ D + 1 ∧
          (∀ ab ∈ BuildTree.pathEdges pw.1, ab.1 ≠ ab.2 ∧ (edgeBetween H ab.1 ab.2).Nonempty) ∧
          (∀ c ∈ pw.1, c = e.1 ∨ c = e.2 ∨ (c ∈ π ∧ degM H c < w)))) ∧
      (∀ x ∈ π, degM H x < w →
        ((BuildTree.pathEdges P).countP fun e ↦
          (stepF e.1 e.2).any fun pw ↦ decide (x ∈ pw.1)) ≤ 16 * 2 ^ t + 1) := by
  classical
  -- Helper: while all active trees have `diamH ≤ D`, we have `2 ≤ #st.I` and component cut `≥ w/2`.
  have hpool_props : ∀ st : MergePool H π t C₀ D w,
      (∀ r ∈ st.I, (st.sc r).tree.diamH ≤ D) →
      2 ≤ #st.I ∧
      (∀ r ∈ st.I, ∀ K ∈ clusterComps H (st.sc r).dom, w / 2 ≤ cutM H K) := by
    intro st hdiam
    have hcard_r : ∀ r ∈ st.I, #(st.sc r).tree.verts ≤ mergeNMax t C₀ D := fun r hr ↦
      BuildTree.card_verts_le_of_anchorBound (mergeM_zero _) (mergeM_step _)
        (st.sc r).tree_wf (st.sc r).tree_bal (hdiam r hr) (st.anc_sub r hr)
    have h2 : 2 ≤ #st.I := by
      by_contra hlt
      have h1 : #st.I = 1 := by
        have := Finset.card_pos.mpr st.I_ne; omega
      obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp h1
      have hr₀ : r₀ ∈ st.I := hr₀_eq ▸ Finset.mem_singleton_self r₀
      have hbi : st.I.biUnion (fun r ↦ (st.sc r).dom) = (st.sc r₀).dom := by
        rw [hr₀_eq, Finset.singleton_biUnion]
      let U := π \ (st.sc r₀).dom
      have hU_small : U ⊆ π.filter fun C ↦ degM H C < w := by
        dsimp only [U]; rw [← hbi]; exact st.clean_small
      have hsp := hsmall_sparse U hU_small
      have hU_disj : (U : Set (Finset V)).PairwiseDisjoint id := fun A hA B hB hne ↦
        hpart.2.1 (Finset.sdiff_subset hA) (Finset.sdiff_subset hB) hne
      have hhand := sum_card_edgeCut_eq H hU_disj
      have hcutU : cutM H U = cutM H (st.sc r₀).dom :=
        cutM_sdiff_eq hpart (st.sc r₀).dom_sub
      have hsumU : ∑ C ∈ U, degM H C ≤ 2 * cutM H (st.sc r₀).dom := by
        change ∑ C ∈ U, #(edgeCut H C) ≤ 2 * cutM H (st.sc r₀).dom
        rw [hhand]
        change 2 * #(internalCutEdges H U) + cutM H U ≤ 2 * cutM H (st.sc r₀).dom
        omega
      have hsumD := sum_degM_le_of_pot_bound (st.sc r₀) hdeg_ub (hcard_r r₀ hr₀)
      have hπ_sum : ∑ C ∈ π, degM H C ≤ 3 * mergeNMax t C₀ D * C₀ * w := by
        have hsp_π : ∑ C ∈ π, degM H C =
            ∑ C ∈ (st.sc r₀).dom, degM H C + ∑ C ∈ U, degM H C := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (st.sc r₀).dom_sub]
        omega
      have hT_all := card_inter_biUnion_le hpart (Finset.Subset.refl π) hTcard hTsmall hTcut
      rw [hpart.2.2, Finset.inter_univ, hTcard] at hT_all
      have hmul : Δ_cut * ∑ C ∈ π, degM H C ≤ 3 * (Δ_cut * mergeNMax t C₀ D * C₀ * w) := by
        calc Δ_cut * ∑ C ∈ π, degM H C
            ≤ Δ_cut * (3 * mergeNMax t C₀ D * C₀ * w) := Nat.mul_le_mul_left Δ_cut hπ_sum
          _ = 3 * (Δ_cut * mergeNMax t C₀ D * C₀ * w) := by ring
      omega
    refine ⟨h2, fun r hr K hK ↦ ?_⟩
    have hc := clusterComps_props hpart (st.sc r).dom_sub hC_conn
    obtain ⟨hKne, hKsub⟩ := hc.1 K hK
    have hKconn := hc.2.2.2.2.1 K hK
    have hKgood : (K ∩ π.filter fun C ↦ w ≤ degM H C).Nonempty := by
      obtain ⟨u, hu⟩ := (st.sc r).comp_has_vert hpart hC_conn hK
      rcases Finset.mem_inter.mp hu with ⟨huK, huT⟩
      exact ⟨u, Finset.mem_inter.mpr ⟨huK, Finset.mem_filter.mpr
        ⟨(st.sc r).dom_sub ((st.sc r).verts_sub huT), (st.sc r).verts_good u huT⟩⟩⟩
    have hKT : #(T ∩ K.biUnion id) ≤ k := by
      have h1 := card_inter_biUnion_le hpart (hKsub.trans (st.sc r).dom_sub) hTcard hTsmall hTcut
      have h2 : ∑ C ∈ K, degM H C ≤ ∑ y ∈ (st.sc r).dom, degM H y :=
        Finset.sum_le_sum_of_subset hKsub
      have h3 := sum_degM_le_of_pot_bound (st.sc r) hdeg_ub (hcard_r r hr)
      have h4 : Δ_cut * ∑ C ∈ K, degM H C ≤ 3 * (Δ_cut * mergeNMax t C₀ D * C₀ * w) := by
        calc Δ_cut * ∑ C ∈ K, degM H C
            ≤ Δ_cut * (3 * mergeNMax t C₀ D * C₀ * w) := Nat.mul_le_mul_left Δ_cut (by omega)
          _ = 3 * (Δ_cut * mergeNMax t C₀ D * C₀ * w) := by ring
      omega
    exact hcomp_cut K (hKsub.trans (st.sc r).dom_sub) hKne hKconn hKgood hKT
  -- Well-founded induction on `#st.I` to obtain a pool with a tree of diameter `≥ D + 1`.
  have hloop : ∀ n : ℕ, ∀ st : MergePool H π t C₀ D w, #st.I = n →
      ∃ (st' : MergePool H π t C₀ D w) (r : Finset V),
        r ∈ st'.I ∧ D + 1 ≤ (st'.sc r).tree.diamH := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro st hn
        by_cases hex : ∃ r ∈ st.I, D + 1 ≤ (st.sc r).tree.diamH
        · obtain ⟨r, hr, hd⟩ := hex
          exact ⟨st, r, hr, hd⟩
        · push Not at hex
          have hdiam : ∀ r ∈ st.I, (st.sc r).tree.diamH ≤ D := fun r hr ↦ by
            have := hex r hr; omega
          obtain ⟨st₁, hI1, htr1, h34⟩ := st.exists_absorbMax hpart hdeg_pos
          have hdiam1 : ∀ r ∈ st₁.I, (st₁.sc r).tree.diamH ≤ D := fun r hr ↦ by
            rw [hI1] at hr; rw [htr1 r hr]; exact hdiam r hr
          obtain ⟨hI2, hcomp_bd⟩ := hpool_props st₁ hdiam1
          obtain ⟨st₂, hlt⟩ := st₁.exists_mergeStep ht hC₀ hw hpart hfree hC_conn hdeg_ub
            hsmall_sparse hI2 hdiam1 hcomp_bd (fun r hr ↦ h34 r (hI1 ▸ hr))
          rw [hI1, hn] at hlt
          exact ih #st₂.I hlt st₂ rfl
  let st₀ : MergePool H π t C₀ D w := MergePool.init hpart hgood_ne hdeg_pos
  obtain ⟨st, r, hr, hdiam⟩ := hloop #st₀.I st₀ rfl
  let sc := st.sc r
  obtain ⟨a, ha, b, hb, hdist⟩ := BuildTree.exists_distH_eq_diamH sc.tree
  let P := sc.tree.pathIn a b
  have hsteps_eq : BuildTree.pathEdges P = sc.tree.pathSteps a b :=
    (BuildTree.pathSteps_eq_pathEdges_pathIn sc.tree_wf ha hb).symm
  refine ⟨P, st.stepFlow, BuildTree.nodup_pathIn sc.tree_wf ha hb, ?_, ?_, ?_, ?_⟩
  · have hlen := BuildTree.pathSteps_length sc.tree_wf ha hb
    rw [← hsteps_eq, BuildTree.pathEdges_length] at hlen
    dsimp only [sc] at hlen hdist
    omega
  · intro C hCP
    have hCT : C ∈ sc.tree.verts := BuildTree.mem_verts_of_mem_pathIn hCP
    exact ⟨sc.dom_sub (sc.verts_sub hCT), sc.verts_good C hCT⟩
  · intro e he
    rw [hsteps_eq] at he
    obtain ⟨s₁, s₂, u₀, v₀, hsub, hdir⟩ := BuildTree.mem_pathSteps_exists_merge he
    have hdir' : (e.1 = u₀ ∧ e.2 = v₀) ∨ (e.1 = v₀ ∧ e.2 = u₀) := by
      rcases hdir with h | h
      · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    obtain ⟨hnn, hval, hcap, hwalk⟩ := st.step_inv r hr s₁ s₂ u₀ v₀ hsub e.1 e.2 hdir'
    refine ⟨hnn, hval, hcap, fun pw hpw ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hwalk pw hpw
    refine ⟨h1, h2, h3, h4, h5, fun c hc ↦ ?_⟩
    rcases h6 c hc with h | h | ⟨hcπ, hcsm, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hcπ, hcsm⟩)
  · intro x hxπ hxsm
    rw [hsteps_eq]
    let steps := sc.tree.pathSteps a b
    -- Split hits of `x` into Case-2 bridge edges (`≤ 16 * 2^t - 1`) and owner crossings (`≤ 2`).
    have hbr_cnt :
        (steps.countP fun e ↦ decide (s(e.1, e.2) ∈ st.bridgeEdges x)) ≤ 16 * 2 ^ t - 1 := by
      have hnd := BuildTree.nodup_sym2_pathSteps sc.tree_wf ha hb
      have hmap : (steps.countP fun e ↦ decide (s(e.1, e.2) ∈ st.bridgeEdges x)) =
          ((steps.map fun e ↦ s(e.1, e.2)).filter
            fun se ↦ decide (se ∈ st.bridgeEdges x)).length := by
        rw [List.countP_eq_length_filter, List.filter_map, List.length_map]
        rfl
      rw [hmap]
      have hnd_f : ((steps.map fun e ↦ s(e.1, e.2)).filter
          fun se ↦ decide (se ∈ st.bridgeEdges x)).Nodup := hnd.filter _
      have hsub_f : ((steps.map fun e ↦ s(e.1, e.2)).filter
          fun se ↦ decide (se ∈ st.bridgeEdges x)).toFinset ⊆ st.bridgeEdges x := by
        intro se hse
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hse
        exact hse.2
      calc ((steps.map fun e ↦ s(e.1, e.2)).filter
              fun se ↦ decide (se ∈ st.bridgeEdges x)).length
          = #((steps.map fun e ↦ s(e.1, e.2)).filter
              fun se ↦ decide (se ∈ st.bridgeEdges x)).toFinset :=
            (List.toFinset_card_of_nodup hnd_f).symm
        _ ≤ #(st.bridgeEdges x) := Finset.card_le_card hsub_f
        _ ≤ st.case2Uses x := st.bridge_card x
        _ ≤ 16 * 2 ^ t - 1 := st.case2_bound x
    have hstep_imp : ∀ e ∈ steps,
        ((st.stepFlow e.1 e.2).any fun pw ↦ decide (x ∈ pw.1)) = true →
        s(e.1, e.2) ∈ st.bridgeEdges x ∨
          (x ∈ sc.dom \ sc.tree.verts ∧ BuildTree.IsSubtree (sc.owner x) sc.tree ∧
            BuildTree.isCrossingStep (sc.owner x).verts e = true) := by
      intro e he hany
      rcases List.any_eq_true.mp hany with ⟨pw, hpw, hxdec⟩
      have hxpw : x ∈ pw.1 := of_decide_eq_true hxdec
      obtain ⟨s₁, s₂, u₀, v₀, hsub, hdir⟩ := BuildTree.mem_pathSteps_exists_merge he
      have hdir' : (e.1 = u₀ ∧ e.2 = v₀) ∨ (e.1 = v₀ ∧ e.2 = u₀) := by
        rcases hdir with h | h
        · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      have hmv := BuildTree.mem_verts_of_mem_pathSteps sc.tree_wf ha hb he
      have hne1 : x ≠ e.1 := fun h ↦ by
        have := sc.verts_good e.1 hmv.1; subst h; omega
      have hne2 : x ≠ e.2 := fun h ↦ by
        have := sc.verts_good e.2 hmv.2; subst h; omega
      have hwalk := (st.step_inv r hr s₁ s₂ u₀ v₀ hsub e.1 e.2 hdir').2.2.2 pw hpw
      rcases hwalk.2.2.2.2.2 x hxpw with h1 | h2 | ⟨-, -, hor⟩
      · exact (hne1 h1).elim
      · exact (hne2 h2).elim
      · exact hor
    by_cases hown_sub : BuildTree.IsSubtree (sc.owner x) sc.tree
    · have hcross_cnt : steps.countP (BuildTree.isCrossingStep (sc.owner x).verts) ≤ 2 := by
        have hle := BuildTree.count_crossing_pathSteps_le hown_sub sc.tree_wf ha hb
        dsimp only [steps]
        split_ifs at hle <;> omega
      have hcount_le : ∀ L : List (Finset V × Finset V),
          (∀ e ∈ L, ((st.stepFlow e.1 e.2).any fun pw ↦ decide (x ∈ pw.1)) = true →
            s(e.1, e.2) ∈ st.bridgeEdges x ∨
              BuildTree.isCrossingStep (sc.owner x).verts e = true) →
          (L.countP fun e ↦ (st.stepFlow e.1 e.2).any fun pw ↦ decide (x ∈ pw.1)) ≤
            (L.countP fun e ↦ decide (s(e.1, e.2) ∈ st.bridgeEdges x)) +
              L.countP (BuildTree.isCrossingStep (sc.owner x).verts) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons hd tl ih =>
            intro himp
            have htl := ih fun e he ↦ himp e (List.mem_cons_of_mem _ he)
            simp only [List.countP_cons]
            cases hh : (st.stepFlow hd.1 hd.2).any fun pw ↦ decide (x ∈ pw.1)
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
            · rcases himp hd (List.mem_cons_self ..) hh with hbr | hcr
              · simp only [hbr, decide_true, ↓reduceIte]; omega
              · simp only [hcr, ↓reduceIte]; omega
      have hbd := hcount_le steps fun e he hex ↦ by
        rcases hstep_imp e he hex with hbr | ⟨-, -, hcr⟩
        · exact Or.inl hbr
        · exact Or.inr hcr
      have hpos : 1 ≤ 16 * 2 ^ t := Nat.one_le_iff_ne_zero.mpr (by positivity)
      dsimp only [steps] at hbd hbr_cnt hcross_cnt
      omega
    · have hcount_le : ∀ L : List (Finset V × Finset V),
          (∀ e ∈ L, ((st.stepFlow e.1 e.2).any fun pw ↦ decide (x ∈ pw.1)) = true →
            s(e.1, e.2) ∈ st.bridgeEdges x) →
          (L.countP fun e ↦ (st.stepFlow e.1 e.2).any fun pw ↦ decide (x ∈ pw.1)) ≤
            L.countP fun e ↦ decide (s(e.1, e.2) ∈ st.bridgeEdges x) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons hd tl ih =>
            intro himp
            have htl := ih fun e he ↦ himp e (List.mem_cons_of_mem _ he)
            simp only [List.countP_cons]
            cases hh : (st.stepFlow hd.1 hd.2).any fun pw ↦ decide (x ∈ pw.1)
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
            · have hbr := himp hd (List.mem_cons_self ..) hh
              simp only [hbr, decide_true, ↓reduceIte]; omega
      have hbd := hcount_le steps fun e he hex ↦ by
        rcases hstep_imp e he hex with hbr | ⟨-, hsub, -⟩
        · exact hbr
        · exact (hown_sub hsub).elim
      dsimp only [steps] at hbd hbr_cnt
      omega


end GridMerge

end Papers.arxiv_2407_07051.ExcludedGrid
