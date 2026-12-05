module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio-Mario Daza-Escorcia and
   David Álvarez-Martínez, "A Matheuristic Multi-Start Algorithm for a Novel Static
   Repositioning Problem in Public Bike-Sharing Systems", arXiv:2407.17635 (v1),
   https://arxiv.org/abs/2407.17635v1 (DOI: 10.1007/978-3-031-62922-8_13).
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17635.LoadingModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Phase II Optimal Loading Existence and Solution Operators (`arXiv:2407.17635v1`)

Finite-domain existence of optimal Phase II loading plans (`exists_optimal_loading`,
`exists_optimal_capLoading`), named Phase II optimal-loading plan operators
(`optimalLoadingPlan`, `optimalCapLoadingPlan`), undamaged single-bike-type specialization
(`damMove_eq_zero_of_isUndamaged`), and the route-preserving solution-level Phase II operator
`optimizeSolutionLoading` for Section `\label{sec:Optimal_Loading_Instructions}` of Julio-Mario
Daza-Escorcia and David Álvarez-Martínez (`arXiv:2407.17635v1`,
`MIC2024-JMD.tex`).

## Main declarations

- **Finite-domain existence & named optimal Phase II plans**:
  `Papers.arxiv_2407_17635.LoadingPlan.exists_optimal_loading`,
  `Papers.arxiv_2407_17635.LoadingPlan.optimalLoadingPlan`,
  `Papers.arxiv_2407_17635.LoadingPlan.optimalLoadingPlan_isRepairedFeasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.optimalLoadingPlan_loadingObjective_le`,
  `Papers.arxiv_2407_17635.LoadingPlan.exists_optimal_capLoading`,
  `Papers.arxiv_2407_17635.LoadingPlan.optimalCapLoadingPlan`,
  `Papers.arxiv_2407_17635.LoadingPlan.optimalCapLoadingPlan_isCapRepairedFeasible`,
  `Papers.arxiv_2407_17635.LoadingPlan.optimalCapLoadingPlan_loadingObjective_le`.
- **Undamaged specialization & solution-level Phase II operator**:
  `Papers.arxiv_2407_17635.LoadingPlan.damMove_eq_zero_of_isUndamaged`,
  `Papers.arxiv_2407_17635.optimizeSolutionLoading`,
  `Papers.arxiv_2407_17635.optimizeSolutionLoading_route`,
  `Papers.arxiv_2407_17635.optimizeSolutionLoading_isFeasible`,
  `Papers.arxiv_2407_17635.optimizeSolutionLoading_weightedObjective_le_of_plan`.

## Source correspondence

Corresponds to `MIC2024-JMD.tex` (`arXiv:2407.17635v1`),
Sections `\label{sec:Solution_Methodology}`, and
`\label{sec:Computational_Experiments}`:

- Exact integer programming optimization of loading instructions (`\label{eq:fo}`–`\label{eq:R22}`):
  `exists_optimal_loading`, `optimalLoadingPlan`, `exists_optimal_capLoading`,
  `optimalCapLoadingPlan`.
- Phase II solution refinement operator in Algorithm `\label{alg.Matheuristic}`:
  `optimizeSolutionLoading`, `optimizeSolutionLoading_route`,
  `optimizeSolutionLoading_isFeasible`, `optimizeSolutionLoading_weightedObjective_le_of_plan`.
- Undamaged single-bike-type specialization ($a_v = 0$): `damMove_eq_zero_of_isUndamaged`.

## Formalization Notes

None (uses the repaired integral domain `IsRepairedFeasible` and dock-capacity-coupled predicate
`IsCapRepairedFeasible` documented in `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2407_17635

namespace LoadingPlan

variable {V L : Type*} {I : SSBRPInstance V L}
  {activeFleet : Finset L} {route : L → VehicleRoute V}

private lemma operMoveInt_mem_box [Fintype V]
    {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible)
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed) {M : ℕ}
    {l : L} (hl : l ∈ activeFleet) (hcap_l : I.vehicleCap l ≤ M)
    (i : Fin (route l).stops.length) :
    -(M : ℤ) ≤ P.operMoveInt l i ∧ P.operMoveInt l i ≤ M := by
  have hpos : 0 < (route l).stops.length := by have := (hclosed l hl).1; omega
  have hdam_nn : ∀ j, 0 ≤ P.leavingDamLoad l j :=
    damLoadAfter_nonneg_of_isRepairedFeasible hP hclosed hl
  have hvb_j : ∀ j : Fin (route l).stops.length,
      0 ≤ P.leavingOperLoad l j ∧ P.leavingOperLoad l j ≤ I.vehicleCap l := by
    intro j
    by_cases hlt : j.1 < (route l).stops.length - 1
    · have h1 := (hP.1 l hl).1 j hlt
      have hd_nn : (0 : ℝ) ≤ P.leavingDamLoad l j := by exact_mod_cast hdam_nn j
      exact ⟨h1.2, by linarith⟩
    · have hlast : j = ⟨(route l).stops.length - 1, Nat.sub_lt hpos zero_lt_one⟩ := by
        ext; have := j.isLt; dsimp; omega
      rw [hlast]
      have h0 : P.leavingOperLoad l
          ⟨(route l).stops.length - 1, Nat.sub_lt hpos zero_lt_one⟩ = 0 := by
        rw [leavingOperLoad_def]
        have hIic : Finset.Iic (⟨(route l).stops.length - 1,
            Nat.sub_lt hpos zero_lt_one⟩ : Fin (route l).stops.length) = Finset.univ := by
          ext k; simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_univ, iff_true]
          have := k.isLt; omega
        rw [hIic]
        have hend := (hP.1 l hl).2 hpos
        let prev := Finset.univ.filter (fun i : Fin (route l).stops.length ↦
          i.1 < (route l).stops.length - 1)
        let lastIdx : Fin (route l).stops.length :=
          ⟨(route l).stops.length - 1, Nat.sub_lt hpos zero_lt_one⟩
        have huniv : Finset.univ = insert lastIdx prev := by
          ext k
          simp only [prev, lastIdx, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
            true_and, Fin.ext_iff, true_iff]
          have hk := k.isLt; omega
        have hnotmem : lastIdx ∉ prev := by simp [prev, lastIdx]
        rw [huniv, Finset.sum_insert hnotmem, hend, neg_add_cancel]
      rw [h0]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩
  have hcap_r : (I.vehicleCap l : ℝ) ≤ M := by exact_mod_cast hcap_l
  by_cases hi0 : i.1 = 0
  · have hlev : P.leavingOperLoad l i = P.operMove l i := by
      rw [leavingOperLoad_def]
      have hIic : Finset.Iic i = {i} := by
        ext k; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [hIic, Finset.sum_singleton]
    have hb := hvb_j i
    rw [hlev] at hb
    have hint1 : -(M : ℝ) ≤ (P.operMoveInt l i : ℝ) := by
      linarith [P.operMove_eq_operMoveInt hP hl i, Nat.cast_nonneg (α := ℝ) M]
    have hint2 : (P.operMoveInt l i : ℝ) ≤ M := by
      linarith [P.operMove_eq_operMoveInt hP hl i]
    exact ⟨by exact_mod_cast hint1, by exact_mod_cast hint2⟩
  · let prevIdx : Fin (route l).stops.length := ⟨i.1 - 1, by omega⟩
    have hdiff : P.operMove l i = P.leavingOperLoad l i - P.leavingOperLoad l prevIdx := by
      rw [leavingOperLoad_def, leavingOperLoad_def]
      have hIic : Finset.Iic i = insert i (Finset.Iic prevIdx) := by
        ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, prevIdx]
        omega
      have hni : i ∉ Finset.Iic prevIdx := by simp [Finset.mem_Iic, Fin.le_def, prevIdx]; omega
      rw [hIic, Finset.sum_insert hni, add_sub_cancel_right]
    have hb1 := hvb_j i
    have hb2 := hvb_j prevIdx
    have hint1 : -(M : ℝ) ≤ (P.operMoveInt l i : ℝ) := by
      linarith [P.operMove_eq_operMoveInt hP hl i]
    have hint2 : (P.operMoveInt l i : ℝ) ≤ M := by
      linarith [P.operMove_eq_operMoveInt hP hl i]
    exact ⟨by exact_mod_cast hint1, by exact_mod_cast hint2⟩

private lemma damMove_mem_box [Fintype V]
    {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible)
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed) {M : ℕ}
    {l : L} (hl : l ∈ activeFleet) (hcap_l : I.vehicleCap l ≤ M)
    (i : Fin (route l).stops.length) :
    -(M : ℤ) ≤ P.damMove l i ∧ P.damMove l i ≤ M := by
  have hpos : 0 < (route l).stops.length := by have := (hclosed l hl).1; omega
  have hdam_nn := damLoadAfter_nonneg_of_isRepairedFeasible hP hclosed hl
  have hdam_ub : ∀ j : Fin (route l).stops.length, P.leavingDamLoad l j ≤ I.vehicleCap l := by
    intro j
    by_cases hlt : j.1 < (route l).stops.length - 1
    · have h1 := (hP.1 l hl).1 j hlt
      have hop_nn : 0 ≤ P.leavingOperLoad l j := h1.2
      have htot : (P.leavingDamLoad l j : ℝ) ≤ I.vehicleCap l := by linarith
      exact_mod_cast htot
    · have hlast : j = ⟨(route l).stops.length - 1, Nat.sub_lt hpos zero_lt_one⟩ := by
        ext; have := j.isLt; dsimp; omega
      rw [hlast, hP.2.1 l hl _ (VehicleRoute.endpoints_mem_visitIndices_depot (hclosed l hl)).2]
      exact Int.natCast_nonneg _
  have hcap_z : (I.vehicleCap l : ℤ) ≤ M := by exact_mod_cast hcap_l
  by_cases hi0 : i.1 = 0
  · have hlev : P.leavingDamLoad l i = P.damMove l i := by
      rw [leavingDamLoad_def]
      have hIic : Finset.Iic i = {i} := by
        ext k; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [hIic, Finset.sum_singleton]
    have h1 := hdam_nn i; have h2 := hdam_ub i; omega
  · let prevIdx : Fin (route l).stops.length := ⟨i.1 - 1, by omega⟩
    have hdiff : P.damMove l i = P.leavingDamLoad l i - P.leavingDamLoad l prevIdx := by
      rw [leavingDamLoad_def, leavingDamLoad_def]
      have hIic : Finset.Iic i = insert i (Finset.Iic prevIdx) := by
        ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, prevIdx]
        omega
      have hni : i ∉ Finset.Iic prevIdx := by simp [Finset.mem_Iic, Fin.le_def, prevIdx]; omega
      rw [hIic, Finset.sum_insert hni, add_sub_cancel_right]
    have h1 := hdam_nn i; have h2 := hdam_ub i
    have h3 := hdam_nn prevIdx; have h4 := hdam_ub prevIdx; omega

private lemma isRepairedFeasible_and_obj_eq_of_agree_on_active [Fintype V]
    {Q P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible)
    (heq : ∀ l ∈ activeFleet,
      Q.depotReserved l = P.depotReserved l ∧
      (∀ i, Q.operMove l i = P.operMove l i) ∧
      (∀ i, Q.damMove l i = P.damMove l i)) :
    Q.IsRepairedFeasible ∧ Q.loadingObjective = P.loadingObjective := by
  have hlev_op : ∀ l ∈ activeFleet, ∀ j, Q.leavingOperLoad l j = P.leavingOperLoad l j := by
    intro l hl j; simp only [leavingOperLoad_def]
    exact Finset.sum_congr rfl fun i _ ↦ (heq l hl).2.1 i
  have hlev_dm : ∀ l ∈ activeFleet, ∀ j, Q.leavingDamLoad l j = P.leavingDamLoad l j := by
    intro l hl j; simp only [leavingDamLoad_def]
    exact Finset.sum_congr rfl fun i _ ↦ (heq l hl).2.2 i
  have hnod_op : ∀ u, Q.nodeOperMove u = P.nodeOperMove u := by
    intro u; simp only [nodeOperMove_def]
    exact Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun i _ ↦ (heq l hl).2.1 i
  have hnod_dm : ∀ u, Q.nodeDamMove u = P.nodeDamMove u := by
    intro u; simp only [nodeDamMove_def]
    exact Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun i _ ↦ (heq l hl).2.2 i
  rw [isRepairedFeasible_iff] at hP ⊢
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [isVehicleBounded_iff] at hP ⊢
    intro l hl
    refine ⟨fun j hj ↦ ?_, fun hpos ↦ ?_⟩
    · rw [hlev_op l hl j, hlev_dm l hl j]; exact (hP.1 l hl).1 j hj
    · rw [(heq l hl).2.1 _, (hP.1 l hl).2 hpos]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ ((heq l hl).2.1 i).symm
  · rw [isDamagedZeroAtDepot_iff] at hP ⊢
    intro l hl j hj; rw [hlev_dm l hl j]; exact hP.2.1 l hl j hj
  · rw [isStationBounded_iff] at hP ⊢
    exact ⟨fun v hv ↦ hnod_op _ ▸ hP.2.2.1.1 v hv,
      fun v hv ↦ hnod_op _ ▸ hP.2.2.1.2.1 v hv,
      fun v hv ↦ hnod_dm _ ▸ hP.2.2.1.2.2 v hv⟩
  · rw [isDepotBounded_iff] at hP ⊢
    refine ⟨?_, fun l hl j hj ↦ ?_⟩
    · calc ∑ l ∈ activeFleet, Q.depotReserved l
          = ∑ l ∈ activeFleet, P.depotReserved l := Finset.sum_congr rfl fun l hl ↦ (heq l hl).1
        _ ≤ I.depotInitOper := hP.2.2.2.1.1
    · rw [(heq l hl).2.1 j, (heq l hl).1]
      have hsum : (∑ i ∈ (route l).visitIndices none with i.1 < j.1, Q.operMove l i) =
          ∑ i ∈ (route l).visitIndices none with i.1 < j.1, P.operMove l i :=
        Finset.sum_congr rfl fun i _ ↦ (heq l hl).2.1 i
      rw [hsum]; exact hP.2.2.2.1.2 l hl j hj
  · rw [isZeroOnBalancedAndUndamaged_iff] at hP ⊢
    exact ⟨fun l hl v hv i hi ↦ (heq l hl).2.1 i ▸ hP.2.2.2.2.1.1 l hl v hv i hi,
      fun l hl v hv i hi ↦ (heq l hl).2.2 i ▸ hP.2.2.2.2.1.2 l hl v hv i hi⟩
  · rw [isRepairedDomain_iff] at hP ⊢
    exact ⟨fun l hl v hv i hi ↦ (heq l hl).2.1 i ▸ hP.2.2.2.2.2.1 l hl v hv i hi,
      fun l hl v hv i hi ↦ (heq l hl).2.1 i ▸ hP.2.2.2.2.2.2.1 l hl v hv i hi,
      fun l hl v hv i hi ↦ (heq l hl).2.2 i ▸ hP.2.2.2.2.2.2.2.1 l hl v hv i hi,
      fun l hl i hi ↦ (heq l hl).2.2 i ▸ hP.2.2.2.2.2.2.2.2.1 l hl i hi,
      fun l hl i hi ↦ (heq l hl).2.1 i ▸ hP.2.2.2.2.2.2.2.2.2 l hl i hi⟩
  · simp only [loadingObjective_def, hnod_op, hnod_dm]

private lemma exists_optimal_loading_with_pred [Fintype V] [Finite L]
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed)
    {Extra : LoadingPlan I activeFleet route → Prop}
    (hzero_extra : Extra (zero I activeFleet route))
    (hextra_agree : ∀ {Q P : LoadingPlan I activeFleet route}, Extra P →
      (∀ l ∈ activeFleet,
        Q.depotReserved l = P.depotReserved l ∧
        (∀ i, Q.operMove l i = P.operMove l i) ∧
        (∀ i, Q.damMove l i = P.damMove l i)) → Extra Q) :
    ∃ Pstar : LoadingPlan I activeFleet route,
      (Pstar.IsRepairedFeasible ∧ Extra Pstar) ∧
      ∀ P : LoadingPlan I activeFleet route, P.IsRepairedFeasible ∧ Extra P →
        Pstar.loadingObjective ≤ P.loadingObjective := by
  classical
  let _ := Fintype.ofFinite L
  let M : ℕ := I.depotInitOper + (∑ v : V, I.stationCap v) + (∑ l : L, I.vehicleCap l) +
    (∑ v : V, I.stationInitDam v) + 1
  let decodeBox : Fin (2 * M + 1) → ℤ := fun k ↦ (k.1 : ℤ) - M
  let zeroBox : Fin (2 * M + 1) := ⟨M, by omega⟩
  have hdecode_zero : decodeBox zeroBox = 0 := by simp [decodeBox, zeroBox]
  let zeroRes : Fin (I.depotInitOper + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let CanonPlan :=
    (L → Fin (I.depotInitOper + 1)) ×
    (∀ l : L, Fin (route l).stops.length → Fin (2 * M + 1)) ×
    (∀ l : L, Fin (route l).stops.length → Fin (2 * M + 1))
  let embed : CanonPlan → LoadingPlan I activeFleet route := fun c ↦
    { depotReserved := fun l ↦ (c.1 l).1
      operMove := fun l i ↦ (decodeBox (c.2.1 l i) : ℝ)
      damMove := fun l i ↦ decodeBox (c.2.2 l i) }
  let feasCanon : Finset CanonPlan :=
    Finset.univ.filter fun c ↦ (embed c).IsRepairedFeasible ∧ Extra (embed c)
  have hzero_eq : embed (fun _ ↦ zeroRes, fun _ _ ↦ zeroBox, fun _ _ ↦ zeroBox) =
      zero I activeFleet route := by
    ext l i <;> simp [embed, zeroRes, hdecode_zero]
  have hne : feasCanon.Nonempty := by
    refine ⟨(fun _ ↦ zeroRes, fun _ _ ↦ zeroBox, fun _ _ ↦ zeroBox), ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hzero_eq.symm ▸ ⟨zero_isRepairedFeasible, hzero_extra⟩⟩
  obtain ⟨cstar, hcstar_mem, hcstar_min⟩ :=
    Finset.exists_min_image feasCanon (fun c ↦ (embed c).loadingObjective) hne
  refine ⟨embed cstar, (Finset.mem_filter.mp hcstar_mem).2, fun P ⟨hP, hEx⟩ ↦ ?_⟩
  have hcap_l : ∀ l : L, I.vehicleCap l ≤ M := fun l ↦ by
    have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (I.vehicleCap x)) (Finset.mem_univ l)
    omega
  have hdep_sum : (∑ l ∈ activeFleet, P.depotReserved l) ≤ I.depotInitOper := by
    have hP' := hP
    rw [isRepairedFeasible_iff] at hP'
    exact (isDepotBounded_iff P |>.mp hP'.2.2.2.1).1
  have hdep_lt : ∀ l ∈ activeFleet, P.depotReserved l < I.depotInitOper + 1 := fun l hl ↦ by
    have := le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl) hdep_sum; omega
  let encodeBox : ∀ z : ℤ, -(M : ℤ) ≤ z ∧ z ≤ M → Fin (2 * M + 1) := fun z hz ↦
    ⟨(z + M).toNat, by omega⟩
  have hdec_enc : ∀ (z : ℤ) (hz : -(M : ℤ) ≤ z ∧ z ≤ M), decodeBox (encodeBox z hz) = z := by
    intro z hz; simp only [decodeBox, encodeBox]; omega
  let cP : CanonPlan :=
    (fun l ↦ if hl : l ∈ activeFleet then ⟨P.depotReserved l, hdep_lt l hl⟩ else zeroRes,
     fun l i ↦ if hl : l ∈ activeFleet then
       encodeBox (P.operMoveInt l i) (operMoveInt_mem_box hP hclosed hl (hcap_l l) i) else zeroBox,
     fun l i ↦ if hl : l ∈ activeFleet then
       encodeBox (P.damMove l i) (damMove_mem_box hP hclosed hl (hcap_l l) i) else zeroBox)
  have hcP_eq : ∀ l ∈ activeFleet,
      (embed cP).depotReserved l = P.depotReserved l ∧
      (∀ i, (embed cP).operMove l i = P.operMove l i) ∧
      (∀ i, (embed cP).damMove l i = P.damMove l i) := by
    intro l hl
    refine ⟨by simp [embed, cP, hl], fun i ↦ ?_, fun i ↦ by simp [embed, cP, hl, hdec_enc]⟩
    simp only [embed, cP, hl, ↓reduceDIte, hdec_enc]
    exact (P.operMove_eq_operMoveInt hP hl i).symm
  obtain ⟨hcP_feas, hobj_eq⟩ := isRepairedFeasible_and_obj_eq_of_agree_on_active hP hcP_eq
  have hcP_ex : Extra (embed cP) := hextra_agree hEx hcP_eq
  rw [← hobj_eq]
  exact hcstar_min cP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcP_feas, hcP_ex⟩)

/-- Existence of an optimal `IsRepairedFeasible` loading plan minimizing `loadingObjective` for
every fixed closed route set. Proved by bounding all integral variables in a finite integer
interval `[-M, M]` via `Fin (2 * M + 1)` (using vehicle capacity and depot stock bounds). -/
theorem exists_optimal_loading [Fintype V] [Finite L]
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed) :
    ∃ Pstar : LoadingPlan I activeFleet route,
      Pstar.IsRepairedFeasible ∧
      ∀ P : LoadingPlan I activeFleet route, P.IsRepairedFeasible →
        Pstar.loadingObjective ≤ P.loadingObjective := by
  obtain ⟨Pstar, ⟨hfeas, _⟩, hmin⟩ :=
    exists_optimal_loading_with_pred (I := I) hclosed (Extra := fun _ ↦ True) trivial
      (fun _ _ ↦ trivial)
  exact ⟨Pstar, hfeas, fun P hP ↦ hmin P ⟨hP, trivial⟩⟩

/-- Named optimal `IsRepairedFeasible` loading plan minimizing `loadingObjective` on closed active
routes (defaulting to `LoadingPlan.zero` if active routes are not closed). -/
noncomputable def optimalLoadingPlan [Fintype V] [Finite L]
    (I : SSBRPInstance V L) (activeFleet : Finset L) (route : L → VehicleRoute V) :
    LoadingPlan I activeFleet route := by
  classical
  exact if hclosed : ∀ l ∈ activeFleet, (route l).IsClosed then
    Classical.choose (exists_optimal_loading (I := I) (activeFleet := activeFleet)
      (route := route) hclosed)
  else
    zero I activeFleet route

/-- `optimalLoadingPlan` is always `IsRepairedFeasible`. -/
theorem optimalLoadingPlan_isRepairedFeasible [Fintype V] [Finite L] :
    (optimalLoadingPlan I activeFleet route).IsRepairedFeasible := by
  classical
  dsimp [optimalLoadingPlan]
  split_ifs with hclosed
  · exact (Classical.choose_spec (exists_optimal_loading (I := I) (activeFleet := activeFleet)
      (route := route) hclosed)).1
  · exact zero_isRepairedFeasible

/-- On closed active routes, `optimalLoadingPlan` minimizes `loadingObjective` over all
`IsRepairedFeasible` loading plans. -/
theorem optimalLoadingPlan_loadingObjective_le [Fintype V] [Finite L]
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed)
    {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible) :
    (optimalLoadingPlan I activeFleet route).loadingObjective ≤ P.loadingObjective := by
  classical
  have hdef : optimalLoadingPlan I activeFleet route =
      Classical.choose (exists_optimal_loading (I := I) (activeFleet := activeFleet)
        (route := route) hclosed) := by
    unfold optimalLoadingPlan
    split_ifs
    rfl
  rw [hdef]
  exact (Classical.choose_spec (exists_optimal_loading (I := I) (activeFleet := activeFleet)
    (route := route) hclosed)).2 P hP

/-- Existence of an optimal dock-capacity-safe repaired loading plan (`IsCapRepairedFeasible`)
minimizing `loadingObjective` on any well-posed instance and closed active route set. -/
theorem exists_optimal_capLoading [Fintype V] [Finite L]
    (hI : I.IsWellPosed) (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed) :
    ∃ Pstar : LoadingPlan I activeFleet route,
      Pstar.IsCapRepairedFeasible ∧
      ∀ P : LoadingPlan I activeFleet route, P.IsCapRepairedFeasible →
        Pstar.loadingObjective ≤ P.loadingObjective := by
  have h0_cap : (zero I activeFleet route).IsStationCapSafe :=
    (isCapRepairedFeasible_iff _ |>.mp (zero_isCapRepairedFeasible hI)).2
  obtain ⟨Pstar, hfeas, hmin⟩ :=
    exists_optimal_loading_with_pred (I := I) hclosed (Extra := IsStationCapSafe) h0_cap
      (fun {Q P} hcap heq ↦ by
        rw [isStationCapSafe_iff] at hcap ⊢
        intro v
        have hop : Q.nodeOperMove (some v) = P.nodeOperMove (some v) := by
          simp only [nodeOperMove_def]
          exact Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun i _ ↦ (heq l hl).2.1 i
        have hdm : Q.nodeDamMove (some v) = P.nodeDamMove (some v) := by
          simp only [nodeDamMove_def]
          exact Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun i _ ↦ (heq l hl).2.2 i
        rw [hop, hdm]
        exact hcap v)
  exact ⟨Pstar, (isCapRepairedFeasible_iff _).mpr hfeas,
    fun P hP ↦ hmin P ((isCapRepairedFeasible_iff _).mp hP)⟩

/-- Named optimal dock-capacity-safe Phase II loading plan (`IsCapRepairedFeasible`) on closed
active routes for a well-posed instance (defaulting to `LoadingPlan.zero` otherwise). -/
noncomputable def optimalCapLoadingPlan [Fintype V] [Finite L]
    (I : SSBRPInstance V L) (activeFleet : Finset L) (route : L → VehicleRoute V) :
    LoadingPlan I activeFleet route := by
  classical
  exact if h : I.IsWellPosed ∧ ∀ l ∈ activeFleet, (route l).IsClosed then
    Classical.choose (exists_optimal_capLoading (activeFleet := activeFleet)
      (route := route) h.1 h.2)
  else
    zero I activeFleet route

/-- `optimalCapLoadingPlan` satisfies `IsCapRepairedFeasible` whenever `I.IsWellPosed`. -/
theorem optimalCapLoadingPlan_isCapRepairedFeasible [Fintype V] [Finite L]
    (hI : I.IsWellPosed) :
    (optimalCapLoadingPlan I activeFleet route).IsCapRepairedFeasible := by
  classical
  dsimp [optimalCapLoadingPlan]
  split_ifs with h
  · exact (Classical.choose_spec (exists_optimal_capLoading (activeFleet := activeFleet)
      (route := route) h.1 h.2)).1
  · exact zero_isCapRepairedFeasible hI

/-- On a well-posed instance and closed active routes, `optimalCapLoadingPlan` minimizes
`loadingObjective` over all `IsCapRepairedFeasible` loading plans. -/
theorem optimalCapLoadingPlan_loadingObjective_le [Fintype V] [Finite L]
    (hI : I.IsWellPosed) (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed)
    {P : LoadingPlan I activeFleet route} (hP : P.IsCapRepairedFeasible) :
    (optimalCapLoadingPlan I activeFleet route).loadingObjective ≤ P.loadingObjective := by
  classical
  have h : I.IsWellPosed ∧ ∀ l ∈ activeFleet, (route l).IsClosed := ⟨hI, hclosed⟩
  have hdef : optimalCapLoadingPlan I activeFleet route =
      Classical.choose (exists_optimal_capLoading (activeFleet := activeFleet)
        (route := route) h.1 h.2) := by
    unfold optimalCapLoadingPlan
    split_ifs
    rfl
  rw [hdef]
  exact (Classical.choose_spec (exists_optimal_capLoading (activeFleet := activeFleet)
    (route := route) h.1 h.2)).2 P hP

/-- On an undamaged instance (`I.IsUndamaged`), every `IsRepairedFeasible` loading plan along
closed active routes performs zero damaged-bike movements (`damMove l i = 0`). -/
theorem damMove_eq_zero_of_isUndamaged [Fintype V]
    {P : LoadingPlan I activeFleet route} (hP : P.IsRepairedFeasible)
    (hundam : I.IsUndamaged)
    (hclosed : ∀ l ∈ activeFleet, (route l).IsClosed)
    {l : L} (hl : l ∈ activeFleet) (i : Fin (route l).stops.length) :
    P.damMove l i = 0 := by
  rw [isRepairedFeasible_iff] at hP
  have hdam0 := (isDamagedZeroAtDepot_iff P |>.mp hP.2.1) l hl
  have hzero := (isZeroOnBalancedAndUndamaged_iff P |>.mp hP.2.2.2.2.1).2 l hl
  have hdom := isRepairedDomain_iff P |>.mp hP.2.2.2.2.2
  have hempty : I.damagedStations = ∅ := I.damagedStations_eq_empty_of_isUndamaged hundam
  have hnonpos : ∀ j : Fin (route l).stops.length, P.damMove l j ≤ 0 := by
    intro j
    rcases hst : (route l).stops[j] with _ | v
    · exact hdom.2.2.2.1 l hl j ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst)
    · have hv : v ∉ I.damagedStations := by simp [hempty]
      exact le_of_eq (hzero v hv j ((VehicleRoute.mem_visitIndices_iff _ _ _).mpr hst))
  have hend := (VehicleRoute.endpoints_mem_visitIndices_depot (hclosed l hl)).2
  have hsum : (∑ j ∈ Finset.univ, -P.damMove l j) = 0 := by
    rw [Finset.sum_neg_distrib, neg_eq_zero]
    have hlev := hdam0 ⟨(route l).stops.length - 1, by have := (hclosed l hl).1; omega⟩ hend
    rw [leavingDamLoad_def] at hlev
    have hIic : Finset.Iic (⟨(route l).stops.length - 1, by
        have := (hclosed l hl).1; omega⟩ : Fin (route l).stops.length) = Finset.univ := by
      ext j; simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_univ, iff_true]
      have := j.isLt; omega
    rwa [hIic] at hlev
  have hneg0 := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ neg_nonneg.mpr (hnonpos j))
    |>.mp hsum i (Finset.mem_univ i)
  linarith

end LoadingPlan

/-! ### Solution-Level Phase II Optimal Loading Operator -/

/-- Phase II optimal-loading solution operator: given an `SSBRPSolution` `S` on a well-posed
instance with closed routes, keeps `S.route` intact and replaces `S.loading` by the lifted
`LoadingPlan.optimalCapLoadingPlan` over the full fleet `Finset.univ` (returning `S` unchanged
otherwise). -/
noncomputable def optimizeSolutionLoading {V L : Type*} [Fintype V] [Fintype L]
    (I : SSBRPInstance V L) (S : SSBRPSolution I) : SSBRPSolution I := by
  classical
  exact if I.IsWellPosed ∧ ∀ l : L, (S.route l).IsClosed then
    (LoadingPlan.optimalCapLoadingPlan I Finset.univ S.route).toSSBRPSolution
  else
    S

/-- `optimizeSolutionLoading` preserves every vehicle's route identically. -/
@[simp, grind =]
theorem optimizeSolutionLoading_route {V L : Type*} [Fintype V] [Fintype L]
    (I : SSBRPInstance V L) (S : SSBRPSolution I) :
    (optimizeSolutionLoading I S).route = S.route := by
  classical
  unfold optimizeSolutionLoading
  split_ifs
  · exact LoadingPlan.toSSBRPSolution_route_univ _
  · rfl

/-- When `I.IsWellPosed` and `S.IsRouteFeasible`, `optimizeSolutionLoading I S` is globally
`SSBRPSolution.IsFeasible`. -/
theorem optimizeSolutionLoading_isFeasible {V L : Type*} [Fintype V] [Fintype L]
    {I : SSBRPInstance V L} (hI : I.IsWellPosed) {S : SSBRPSolution I}
    (hrt : S.IsRouteFeasible) :
    (optimizeSolutionLoading I S).IsFeasible := by
  classical
  have hclosed : ∀ l : L, (S.route l).IsClosed := fun l ↦
    ((SSBRPSolution.isRouteFeasible_iff S).mp hrt l).1
  have hdef : optimizeSolutionLoading I S =
      (LoadingPlan.optimalCapLoadingPlan I Finset.univ S.route).toSSBRPSolution := by
    unfold optimizeSolutionLoading
    split_ifs with hc
    · rfl
    · exact absurd ⟨hI, hclosed⟩ hc
  rw [hdef]
  exact LoadingPlan.toSSBRPSolution_isFeasible_of_isCapRepairedFeasible hI
    (LoadingPlan.optimalCapLoadingPlan_isCapRepairedFeasible hI)
    (fun l _ ↦ (SSBRPSolution.isRouteFeasible_iff S).mp hrt l)

/-- Under uniform nonnegative station weights `w_v = w0 ≥ 0` and equal nonnegative scaling weights
`γ_d = γ_a = g0 ≥ 0`, `optimizeSolutionLoading I S` achieves `weightedObjective` at most every
`IsCapRepairedFeasible` loading plan `P` along `S.route`. -/
theorem optimizeSolutionLoading_weightedObjective_le_of_plan {V L : Type*} [Fintype V] [Fintype L]
    {I : SSBRPInstance V L} (hI : I.IsWellPosed) {w0 g0 : ℝ}
    (hw : ∀ v : V, I.stationWeight v = w0) (hw0 : 0 ≤ w0)
    (hgd : I.weightImbalance = g0) (hga : I.weightDamaged = g0) (hg0 : 0 ≤ g0)
    {S : SSBRPSolution I} (hclosed : ∀ l : L, (S.route l).IsClosed)
    {P : LoadingPlan I Finset.univ S.route} (hP : P.IsCapRepairedFeasible) :
    (optimizeSolutionLoading I S).weightedObjective ≤ P.toSSBRPSolution.weightedObjective := by
  classical
  have hdef : optimizeSolutionLoading I S =
      (LoadingPlan.optimalCapLoadingPlan I Finset.univ S.route).toSSBRPSolution := by
    unfold optimizeSolutionLoading
    split_ifs with hc
    · rfl
    · exact absurd ⟨hI, hclosed⟩ hc
  rw [hdef]
  have hopt_cap := LoadingPlan.optimalCapLoadingPlan_isCapRepairedFeasible
    (activeFleet := (Finset.univ : Finset L)) (route := S.route) hI
  have hopt_rep := (LoadingPlan.isCapRepairedFeasible_iff _).mp hopt_cap |>.1
  have hP_rep := (LoadingPlan.isCapRepairedFeasible_iff _).mp hP |>.1
  have hw1 := LoadingPlan.weightedObjective_toSSBRPSolution_eq_affine hopt_rep hw hgd hga
  have hw2 := LoadingPlan.weightedObjective_toSSBRPSolution_eq_affine hP_rep hw hgd hga
  have ht : (LoadingPlan.optimalCapLoadingPlan I Finset.univ S.route).toSSBRPSolution.timeTerm =
      P.toSSBRPSolution.timeTerm := by
    simp [SSBRPSolution.timeTerm_def]
  have hle := LoadingPlan.optimalCapLoadingPlan_loadingObjective_le hI
    (fun l _ ↦ hclosed l) hP
  have hcoeff : 0 ≤ w0 * g0 / I.weightedNormDenom :=
    div_nonneg (mul_nonneg hw0 hg0) (I.weightedNormDenom_nonneg hI)
  rw [hw1, hw2, ht]
  nlinarith

/-- Under uniform nonnegative station weights `w_v = w0 ≥ 0` and equal nonnegative scaling weights
`γ_d = γ_a = g0 ≥ 0`, `optimizeSolutionLoading I P.toSSBRPSolution` achieves `weightedObjective`
at most `P.toSSBRPSolution.weightedObjective` for any `IsCapRepairedFeasible` plan `P` along closed
routes over `Finset.univ`. -/
theorem optimizeSolutionLoading_toSSBRPSolution_weightedObjective_le {V L : Type*}
    [Fintype V] [Fintype L] {I : SSBRPInstance V L} (hI : I.IsWellPosed) {w0 g0 : ℝ}
    (hw : ∀ v : V, I.stationWeight v = w0) (hw0 : 0 ≤ w0)
    (hgd : I.weightImbalance = g0) (hga : I.weightDamaged = g0) (hg0 : 0 ≤ g0)
    {route : L → VehicleRoute V} (hclosed : ∀ l : L, (route l).IsClosed)
    {P : LoadingPlan I Finset.univ route} (hP : P.IsCapRepairedFeasible) :
    (optimizeSolutionLoading I P.toSSBRPSolution).weightedObjective ≤
      P.toSSBRPSolution.weightedObjective := by
  classical
  have hclosed' : ∀ l : L, (P.toSSBRPSolution.route l).IsClosed := by
    intro l; rw [LoadingPlan.toSSBRPSolution_route_univ]; exact hclosed l
  have hdef : optimizeSolutionLoading I P.toSSBRPSolution =
      (LoadingPlan.optimalCapLoadingPlan I Finset.univ
        P.toSSBRPSolution.route).toSSBRPSolution := by
    unfold optimizeSolutionLoading
    split_ifs with hc
    · rfl
    · exact absurd ⟨hI, hclosed'⟩ hc
  rw [hdef]
  have hopt_eq :
      (LoadingPlan.optimalCapLoadingPlan I Finset.univ
        P.toSSBRPSolution.route).toSSBRPSolution.weightedObjective =
      (LoadingPlan.optimalCapLoadingPlan I Finset.univ
        route).toSSBRPSolution.weightedObjective := by
    rw [LoadingPlan.toSSBRPSolution_route_univ]
  rw [hopt_eq]
  have hopt_cap := LoadingPlan.optimalCapLoadingPlan_isCapRepairedFeasible
    (activeFleet := (Finset.univ : Finset L)) (route := route) hI
  have hopt_rep := (LoadingPlan.isCapRepairedFeasible_iff _).mp hopt_cap |>.1
  have hP_rep := (LoadingPlan.isCapRepairedFeasible_iff _).mp hP |>.1
  have hw1 := LoadingPlan.weightedObjective_toSSBRPSolution_eq_affine hopt_rep hw hgd hga
  have hw2 := LoadingPlan.weightedObjective_toSSBRPSolution_eq_affine hP_rep hw hgd hga
  have ht : (LoadingPlan.optimalCapLoadingPlan I Finset.univ route).toSSBRPSolution.timeTerm =
      P.toSSBRPSolution.timeTerm := by
    simp [SSBRPSolution.timeTerm_def]
  have hle := LoadingPlan.optimalCapLoadingPlan_loadingObjective_le hI (fun l _ ↦ hclosed l) hP
  have hcoeff : 0 ≤ w0 * g0 / I.weightedNormDenom :=
    div_nonneg (mul_nonneg hw0 hg0) (I.weightedNormDenom_nonneg hI)
  rw [hw1, hw2, ht]
  nlinarith

end Papers.arxiv_2407_17635
