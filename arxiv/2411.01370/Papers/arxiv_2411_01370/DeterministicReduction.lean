module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Siqian Shen, "On the Value of
   Risk-Averse Multistage Stochastic Programming in Capacity Planning", arXiv:2411.01370,
   https://arxiv.org/abs/2411.01370v1, DOI: https://doi.org/10.1287/ijoc.2023.0396. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01370.StochasticModels

/-!
# Single-Scenario Deterministic Reduction for Risk-Averse Capacity Planning

This module connects the risk-averse multistage and two-stage stochastic capacity planning models on
the single-scenario chain tree `chainScenarioTree` to the deterministic capacity planning problem,
establishing equality of optimal objective values (`zMSR = detOpt`, `zTSR = detOpt`) and proving
existence of an optimal deterministic solution (`DetCapacityParams.exists_isDetOptimal`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_01370.StochCapacityParams.toDetCapacityParams`,
  `Papers.arxiv_2411_01370.DetCapacityParams.toStochCapacityParams`: parameter conversion between
  deterministic and single-scenario stochastic capacity planning problems.
- `Papers.arxiv_2411_01370.extensiveObj_chainScenarioTree_of_lam_zero`: exact coincidence of the
  extensive objective and `detObjective` on `chainScenarioTree` when `λ = 0`.
- `Papers.arxiv_2411_01370.zMSR_chainScenarioTree_eq_detOpt`,
  `Papers.arxiv_2411_01370.zTSR_chainScenarioTree_eq_detOpt`: exact reduction of `zMSR` and `zTSR`
  on `chainScenarioTree` to `DetCapacityParams.detOpt`.
- `Papers.arxiv_2411_01370.DetCapacityParams.exists_isDetOptimal`: existence of an optimal
  solution to the deterministic capacity planning problem when `0 < M`.

## Source correspondence

Source: Xian Yu and Siqian Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in
Capacity Planning*, `arXiv:2411.01370v1` (`INFORMS-IJOC-Template.tex`):

- Section 2 and Section 2.3: `StochCapacityParams.toDetCapacityParams`,
  `DetCapacityParams.toStochCapacityParams`, `extensiveObj_chainScenarioTree_of_lam_zero`,
  `zMSR_chainScenarioTree_eq_detOpt`, `zTSR_chainScenarioTree_eq_detOpt`,
  `DetCapacityParams.exists_isDetOptimal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2411_01370

/-! ### Single-scenario deterministic reduction on `chainScenarioTree` -/

/-- Underlying deterministic capacity planning parameters of a stochastic problem on
`chainScenarioTree T hT`. -/
def StochCapacityParams.toDetCapacityParams {T M N : ℕ} {hT : 0 < T}
    (P : StochCapacityParams T M N (chainScenarioTree T hT)) : DetCapacityParams T M N where
  maintCost := P.maintCost
  opCost := P.opCost
  unitCap := P.unitCap
  demand := P.demand
  maintCost_nonneg := P.maintCost_nonneg
  opCost_nonneg := P.opCost_nonneg
  unitCap_pos := P.unitCap_pos
  demand_nonneg := P.demand_nonneg

/-- Embedding of deterministic capacity planning parameters into `StochCapacityParams` on
`chainScenarioTree T hT`. -/
def DetCapacityParams.toStochCapacityParams {T M N : ℕ} (P : DetCapacityParams T M N)
    (hT : 0 < T) (hM : 0 < M) (hN : 0 < N) (lam : Fin T → ℝ)
    (hlam : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1) (alpha : Fin T → ℝ)
    (halpha : ∀ t, alpha t ∈ Set.Ioo (0 : ℝ) 1) :
    StochCapacityParams T M N (chainScenarioTree T hT) where
  hM := hM
  hN := hN
  maintCost := P.maintCost
  opCost := P.opCost
  unitCap := P.unitCap
  demand := P.demand
  lam := lam
  alpha := alpha
  maintCost_nonneg := P.maintCost_nonneg
  opCost_nonneg := P.opCost_nonneg
  unitCap_pos := P.unitCap_pos
  demand_nonneg := P.demand_nonneg
  lam_mem := hlam
  alpha_mem := halpha

private lemma treeECRMObj_chainScenarioTree {T M N : ℕ} {hT : 0 < T}
    (P : StochCapacityParams T M N (chainScenarioTree T hT))
    (x : Fin T → Fin M → ℤ) (y : Fin T → Fin M → Fin N → ℝ) :
    P.treeECRMObj (fun t i ↦ (x t i : ℝ)) y = detObjective P.toDetCapacityParams x y := by
  let tree := chainScenarioTree T hT
  let xc : Fin T → Fin M → ℝ := fun t i ↦ (x t i : ℝ)
  have hcond : ∀ t ∈ tree.nonLeaves.attach,
      tree.prob t.val * P.nodeCondRisk xc y t.val =
        P.nodeStageCost xc y ⟨t.val.val + 1, by
          simpa [tree] using tree.mem_nonLeaves_iff.mp t.prop⟩ :=
    fun ⟨t, ht⟩ _ ↦ by
      have hlt : t.val + 1 < T := by simpa [tree] using tree.mem_nonLeaves_iff.mp ht
      have _ : Nonempty (tree.children t) := (tree.children_nonempty_of_lt hlt).coe_sort
      let t' : Fin T := ⟨t.val + 1, hlt⟩
      have hfn : (fun m : tree.children t ↦ P.nodeStageCost xc y m.val) =
          fun _ ↦ P.nodeStageCost xc y t' := by
        ext m
        have hm : m.val = t' :=
          Finset.mem_singleton.mp ((chainScenarioTree_children hT t hlt) ▸ m.prop)
        rw [hm]
      have hcr : P.nodeCondRisk xc y t =
          (1 - P.lam t') * (∑ m : tree.children t, tree.condProb t m * P.nodeStageCost xc y m.val) +
            P.lam t' * ProbabilityTheory.finCVaR (tree.condProb t) (P.alpha t')
              (fun m : tree.children t ↦ P.nodeStageCost xc y m.val) :=
        P.nodeCondRisk_of_lt xc y hlt
      have hsum_exp : ∑ m : tree.children t, tree.condProb t m * P.nodeStageCost xc y m.val =
          P.nodeStageCost xc y t' := by
        calc ∑ m : tree.children t, tree.condProb t m * P.nodeStageCost xc y m.val
            = ∑ m : tree.children t, tree.condProb t m * P.nodeStageCost xc y t' :=
              Finset.sum_congr rfl fun m _ ↦ congrArg (tree.condProb t m * ·) (congrFun hfn m)
          _ = P.nodeStageCost xc y t' := by
              rw [← Finset.sum_mul, (tree.isProbDist_condProb hlt).sum_eq_one, one_mul]
      change 1 * P.nodeCondRisk xc y t = P.nodeStageCost xc y t'
      rw [one_mul, hcr, hsum_exp]
      have hcvar : ProbabilityTheory.finCVaR (tree.condProb t) (P.alpha t')
          (fun m : tree.children t ↦ P.nodeStageCost xc y m.val) = P.nodeStageCost xc y t' := by
        rw [hfn]
        exact finCVaR_const (tree.isProbDist_condProb hlt) (P.alpha_mem t') _
      rw [hcvar]
      ring
  rw [StochCapacityParams.treeECRMObj_def, ← Finset.sum_attach tree.nonLeaves,
    Finset.sum_congr rfl hcond]
  have hsum_all : P.nodeStageCost xc y tree.root +
      ∑ t ∈ tree.nonLeaves.attach,
        P.nodeStageCost xc y ⟨t.val.val + 1, by
          simpa [tree] using tree.mem_nonLeaves_iff.mp t.prop⟩ =
      ∑ s : Fin T, P.nodeStageCost xc y s := by
    rw [tree.sum_univ_eq_root_add_sum_nonLeaves_children,
      ← Finset.sum_attach tree.nonLeaves (fun t ↦ ∑ m ∈ tree.children t, P.nodeStageCost xc y m)]
    congr 1
    refine Finset.sum_congr rfl fun ⟨t, ht⟩ _ ↦ ?_
    have hlt : t.val + 1 < T := by simpa [tree] using tree.mem_nonLeaves_iff.mp ht
    rw [chainScenarioTree_children hT t hlt, Finset.sum_singleton]
  rw [hsum_all]
  simp only [StochCapacityParams.nodeStageCost_def, detObjective_def,
    StochCapacityParams.toDetCapacityParams, chainScenarioTree_stage, chainScenarioTree_ancestors,
    Finset.sum_add_distrib, xc]

/-- When `lam = 0`, the extensive objective on `chainScenarioTree` coincides identically with
`detObjective`. -/
theorem extensiveObj_chainScenarioTree_of_lam_zero {T M N : ℕ} {hT : 0 < T}
    (P : StochCapacityParams T M N (chainScenarioTree T hT)) (hlam : ∀ t, P.lam t = 0)
    (x : Fin T → Fin M → ℤ) (eta : Fin T → ℝ) (y : Fin T → Fin M → Fin N → ℝ)
    (u : Fin T → ℝ) :
    P.extensiveObj (fun t i ↦ (x t i : ℝ)) eta y u = detObjective P.toDetCapacityParams x y := by
  have hm : ∀ t i, P.tildeMaint t i = P.maintCost t i := fun t i ↦ by
    rw [StochCapacityParams.tildeMaint_def]; simp [hlam]
  have ho : ∀ t i j, P.tildeOp t i j = P.opCost t i j := fun t i j ↦ by
    rw [StochCapacityParams.tildeOp_def]; simp [hlam]
  have hl : ∀ t, P.tildeLam t = 0 := fun t ↦ by
    rw [StochCapacityParams.tildeLam_def]; simp [hlam]
  have ha : ∀ t, P.tildeAlpha t = 0 := fun t ↦ by
    rw [StochCapacityParams.tildeAlpha_def]; simp [hlam]
  simp [StochCapacityParams.extensiveObj_def, hm, ho, hl, ha, detObjective_def,
    StochCapacityParams.toDetCapacityParams, Finset.sum_add_distrib]

/-- Single-scenario reduction for the multistage model: on `chainScenarioTree T hT`, `P.zMSR`
coincides with the deterministic optimal value `P.toDetCapacityParams.detOpt`. -/
theorem zMSR_chainScenarioTree_eq_detOpt {T M N : ℕ} {hT : 0 < T}
    (P : StochCapacityParams T M N (chainScenarioTree T hT)) :
    P.zMSR = P.toDetCapacityParams.detOpt := by
  obtain ⟨x, eta, y, u, hfeas, heq⟩ := P.isLeast_zMSR_set.1
  let xc : Fin T → Fin M → ℝ := fun t i ↦ (x t i : ℝ)
  have hdet_feas : IsDetFeasible P.toDetCapacityParams x y := by
    refine ⟨hfeas.1, fun t i ↦ ?_, fun t i ↦ Int.cast_nonneg_iff.mp (hfeas.2.2.2.1 t i),
      hfeas.2.2.2.2.1⟩
    have hcap := (P.reqCap_le_iff t y i _).mp (hfeas.2.1 t i)
    simpa [StochCapacityParams.toDetCapacityParams] using hcap
  have hleast : IsLeast
      {v : ℝ | ∃ x' y', IsDetFeasible P.toDetCapacityParams x' y' ∧
        detObjective P.toDetCapacityParams x' y' = v}
      P.zMSR := by
    refine ⟨⟨x, y, hdet_feas, ?_⟩, ?_⟩
    · refine le_antisymm ?_ ?_
      · rw [← treeECRMObj_chainScenarioTree P x y, ← heq]
        exact P.treeECRMObj_le_extensiveObj xc eta y u hfeas.2.2.1 hfeas.2.2.2.2.2
      · rw [← treeECRMObj_chainScenarioTree P x y, ← P.extensiveObj_optEta_optU xc y]
        exact P.zMSR_le_of_feasible
          ⟨hfeas.1, hfeas.2.1, fun _ hn ↦ P.nodeStageCost_le_optU_add_optEta xc y hn,
            hfeas.2.2.2.1, hfeas.2.2.2.2.1, fun _ hn ↦ P.optU_nonneg xc y hn⟩
    · rintro _ ⟨x', y', hdf, rfl⟩
      let xc' : Fin T → Fin M → ℝ := fun t i ↦ (x' t i : ℝ)
      have hms_feas : P.IsMSFeasible x' (P.optEta xc' y') y' (P.optU xc' y') := by
        refine ⟨hdf.1, fun t i ↦ ?_, fun _ hn ↦ P.nodeStageCost_le_optU_add_optEta xc' y' hn,
          fun t i ↦ Int.cast_nonneg_iff.mpr (hdf.2.2.1 t i), hdf.2.2.2,
          fun _ hn ↦ P.optU_nonneg xc' y' hn⟩
        rw [P.reqCap_le_iff]
        simpa [StochCapacityParams.toDetCapacityParams] using hdf.2.1 t i
      calc P.zMSR ≤ P.extensiveObj xc' (P.optEta xc' y') y' (P.optU xc' y') :=
            P.zMSR_le_of_feasible hms_feas
        _ = P.treeECRMObj xc' y' := P.extensiveObj_optEta_optU xc' y'
        _ = detObjective P.toDetCapacityParams x' y' := treeECRMObj_chainScenarioTree P x' y'
  exact (DetCapacityParams.detOpt_def _ ▸ hleast.csInf_eq).symm

/-- Single-scenario reduction for the two-stage model: on `chainScenarioTree T hT`, `P.zTSR`
coincides with the deterministic optimal value `P.toDetCapacityParams.detOpt`. -/
theorem zTSR_chainScenarioTree_eq_detOpt {T M N : ℕ} {hT : 0 < T}
    (P : StochCapacityParams T M N (chainScenarioTree T hT)) :
    P.zTSR = P.toDetCapacityParams.detOpt := by
  have heq_feas : ∀ x eta y u, P.IsTSFeasible x eta y u ↔ P.IsMSFeasible x eta y u := by
    intro x eta y u
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun t m n hm hn ↦ ?_⟩⟩
    rw [chainScenarioTree_stageNodes hT t, Finset.mem_singleton] at hm hn; rw [hm, hn]
  have hset : {v : ℝ | ∃ x eta y u, P.IsTSFeasible x eta y u ∧
      P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u = v} =
    {v : ℝ | ∃ x eta y u, P.IsMSFeasible x eta y u ∧
      P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u = v} := by ext v; simp [heq_feas]
  rw [StochCapacityParams.zTSR_def, hset, ← StochCapacityParams.zMSR_def,
    zMSR_chainScenarioTree_eq_detOpt]

/-- Existence of an optimal solution to the deterministic capacity planning problem whenever
`0 < M`. -/
theorem DetCapacityParams.exists_isDetOptimal {T M N : ℕ} (P : DetCapacityParams T M N)
    (hM : 0 < M) : ∃ x y, IsDetOptimal P x y := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
      ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩,
      fun _ _ _ ↦ by simp [detObjective_def]⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ _ ↦ 0, fun _ _ j ↦ Fin.elim0 j,
      ⟨fun _ j ↦ Fin.elim0 j, fun _ _ ↦ by simp, fun _ _ ↦ le_rfl, fun _ _ j ↦ Fin.elim0 j⟩,
      fun x' y' hf ↦ ?_⟩
    have h0 : detObjective P (fun _ _ ↦ 0) (fun _ _ j ↦ Fin.elim0 j) = 0 := by
      simp [detObjective_def]
    rw [h0]
    exact add_nonneg
      (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (P.maintCost_nonneg t i)
          (Finset.sum_nonneg fun τ _ ↦ Int.cast_nonneg_iff.mpr (hf.2.2.1 τ i)))
      (by simp)
  let P_st := P.toStochCapacityParams hT hM hN (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  obtain ⟨x, eta, y, u, hfeas, hmin⟩ := P_st.exists_isMSOptimal
  refine ⟨x, y, ⟨hfeas.1, fun t i ↦ ?_, fun t i ↦ Int.cast_nonneg_iff.mp (hfeas.2.2.2.1 t i),
      hfeas.2.2.2.2.1⟩, fun x' y' hdf ↦ ?_⟩
  · simpa [P_st, DetCapacityParams.toStochCapacityParams] using
      (P_st.reqCap_le_iff t y i _).mp (hfeas.2.1 t i)
  · let xc' : Fin T → Fin M → ℝ := fun t i ↦ (x' t i : ℝ)
    have hms' : P_st.IsMSFeasible x' (P_st.optEta xc' y') y' (P_st.optU xc' y') :=
      ⟨hdf.1, fun t i ↦ (P_st.reqCap_le_iff t y' i _).mpr
        (by simpa [P_st, DetCapacityParams.toStochCapacityParams] using hdf.2.1 t i),
        fun _ hn ↦ P_st.nodeStageCost_le_optU_add_optEta xc' y' hn,
        fun t i ↦ Int.cast_nonneg_iff.mpr (hdf.2.2.1 t i), hdf.2.2.2,
        fun _ hn ↦ P_st.optU_nonneg xc' y' hn⟩
    have h1 := extensiveObj_chainScenarioTree_of_lam_zero P_st (fun _ ↦ rfl) x eta y u
    have h2 := extensiveObj_chainScenarioTree_of_lam_zero P_st (fun _ ↦ rfl)
      x' (P_st.optEta xc' y') y' (P_st.optU xc' y')
    exact (h1.symm.trans_le (hmin _ _ _ _ hms')).trans_eq h2

end Papers.arxiv_2411_01370
