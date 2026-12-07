module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dawes, "Selective algorithm processing
   of subset sum distributions", arXiv:2409.11076, https://arxiv.org/abs/2409.11076. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11076.EfficiencyComplexity
public import Papers.arxiv_2409_11076.OnlineDrivers
import Mathlib.Tactic.Linarith

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module provides unconditional, non-degenerate ground witnesses jointly inhabiting the
hypotheses of every major structure and headline theorem in `Papers.arxiv_2409_11076`:

- `selective_positive_and_negative_witness`: multi-bin selective DP + RVDP + backtracking witness
  on both a positive instance (`[3, 3, 5, 7, 11]`, `T = 17`, `g = 4`) and a negative instance
  (`[4, 4, 6, 10]`, `T = 15`, `g = 3`).
- `dynamic_partitioning_cross_witness`: meet-in-the-middle partitioning witness where neither
  partition alone achieves `T = 17`, exercising `sA (T - x) > 0` and witness recovery.
- `online_dynamic_partitioning_witness`: online mid-run witness where `shouldPartition` fires
  under the paper's exact constants (`P1 = 1/5`, `P2 = 1/100`, `P3 = 50`), splits mid-run, and
  recovers a valid cross-partition solution.
- `ipscd_multiphase_witness`: 3-phase IPSCD witness (`divisors 6 → 2 → 1`) satisfying
  `ValidIPSCDPlan`, `IsStrictDivisorChain [6, 2]`, `ipscd_geometric_cost_bound_nat`, and
  backtracking recovery combining items from all three phases.
- `online_ipscd_witness`: online IPSCD witness where `buildIPSCDPhases` with `sampleSize = 40`
  and `paperDivisorLimit` automatically discovers `[6, 2]` and decides/recovers a subset sum.
- `efficiency_and_complexity_witness`: joint non-vacuity witness genuinely instantiating
  `uniform_avg_dp_sdp_efficiency`, `spaceWords_bound_linear_max`,
  `runSelective_conditional_time_bound`, `runCombined_conditional_time_bound`,
  `all_even_bin_saturation_collapse`, and `all_even_bin_saturation_state_collapse`.
-/

public section

namespace Papers.arxiv_2409_11076

open scoped List

/-- Concrete multi-bin positive and negative witness for `runSelective` and `solveSelective`:
1. On `v₁ = [3, 3, 5, 7, 11]` with `T = 17` across 4 bins of width 4 (`1..4`, `5..8`, `9..12`,
   `13..17`), both repeated values (`3, 3`, exercising RVDP) and distinct values are processed,
   `solveSelective` recovers a genuine sub-multiset summing to `17`, and `binOps ≤ 5 * 4`.
2. On `v₂ = [4, 4, 6, 10]` with `T = 15` across 3 bins of width 5, `solveSelective` returns `none`
   and `¬ HasSubsetSum v₂ 15`. -/
theorem selective_positive_and_negative_witness :
    let cfg1 : BinConfig := BinConfig.mkStandard 17 4 (by omega) (by omega) (by omega)
    let v1 : List ℕ := [3, 3, 5, 7, 11]
    let cfg2 : BinConfig := BinConfig.mkStandard 15 3 (by omega) (by omega) (by omega)
    let v2 : List ℕ := [4, 4, 6, 10]
    (∃ sol, solveSelective cfg1 v1 = some sol ∧
      (sol : Multiset ℕ) ≤ (v1 : Multiset ℕ) ∧ sol.sum = 17) ∧
    (runSelective cfg1 v1).binOps ≤ v1.length * cfg1.numBins ∧
    solveSelective cfg2 v2 = none ∧
    ¬ HasSubsetSum (v2 : Multiset ℕ) 15 := by
  let cfg1 : BinConfig := BinConfig.mkStandard 17 4 (by omega) (by omega) (by omega)
  let v1 : List ℕ := [3, 3, 5, 7, 11]
  let cfg2 : BinConfig := BinConfig.mkStandard 15 3 (by omega) (by omega) (by omega)
  let v2 : List ℕ := [4, 4, 6, 10]
  have hv1 : ∀ a ∈ v1, 0 < a := by decide
  have hv2 : ∀ a ∈ v2, 0 < a := by decide
  have h1 := solveSelective_sound_and_complete (cfg := cfg1) hv1
  have h2 := solveSelective_sound_and_complete (cfg := cfg2) hv2
  have hmem1 : HasSubsetSum (v1 : Multiset ℕ) 17 := by
    rw [hasSubsetSum_coe_iff_sublist]
    exact ⟨[3, 3, 11], by decide, by decide⟩
  have hsome1 : (solveSelective cfg1 v1).isSome = true := h1.1.2 hmem1
  obtain ⟨sol, hsolEq⟩ := Option.isSome_iff_exists.1 hsome1
  have hnot2 : ¬ HasSubsetSum (v2 : Multiset ℕ) 15 := by
    intro hmem
    have heven : ∀ a ∈ v2, 2 ∣ a := by decide
    have hmemAch : 15 ∈ achievableSums v2 15 := (target_mem_achievableSums_iff (by omega)).2 hmem
    have h2dvd := dvd_of_mem_achievableSums heven hmemAch
    omega
  have hnone2 : solveSelective cfg2 v2 = none := by
    cases h : solveSelective cfg2 v2 with
    | none => rfl
    | some s =>
      have : (solveSelective cfg2 v2).isSome = true := by simp [h]
      exact (hnot2 (h2.1.1 this)).elim
  exact ⟨⟨sol, hsolEq, h1.2 sol hsolEq⟩, runSelective_binOps_le cfg1 hv1, hnone2, hnot2⟩

/-- Concrete non-degenerate dynamic-partitioning witness (`main.tex:145`):
on `vA = [3, 8, 12]`, `vB = [5, 9, 14]` with `T = 17` across 4 bins, neither `vA` alone nor `vB`
alone achieves `17`, yet `runPartitionedSelective` returns `true` and `solvePartitionedSelective`
recovers a genuine sub-multiset of `vA ++ vB` summing to `17`. -/
theorem dynamic_partitioning_cross_witness :
    let cfg : BinConfig := BinConfig.mkStandard 17 4 (by omega) (by omega) (by omega)
    let vA : List ℕ := [3, 8, 12]
    let vB : List ℕ := [5, 9, 14]
    ¬ HasSubsetSum (vA : Multiset ℕ) 17 ∧
    ¬ HasSubsetSum (vB : Multiset ℕ) 17 ∧
    runPartitionedSelective cfg vA vB = true ∧
    ∃ sol, solvePartitionedSelective cfg vA vB = some sol ∧
      (sol : Multiset ℕ) ≤ ((vA ++ vB : List ℕ) : Multiset ℕ) ∧ sol.sum = 17 := by
  let cfg : BinConfig := BinConfig.mkStandard 17 4 (by omega) (by omega) (by omega)
  let vA : List ℕ := [3, 8, 12]
  let vB : List ℕ := [5, 9, 14]
  have hvA : ∀ a ∈ vA, 0 < a := by decide
  have hvB : ∀ a ∈ vB, 0 < a := by decide
  have hnotA : ¬ HasSubsetSum (vA : Multiset ℕ) 17 := by
    rw [← target_mem_achievableSums_iff (by omega : 0 < 17)]
    decide
  have hnotB : ¬ HasSubsetSum (vB : Multiset ℕ) 17 := by
    rw [← target_mem_achievableSums_iff (by omega : 0 < 17)]
    decide
  have hmemAB : HasSubsetSum ((vA ++ vB : List ℕ) : Multiset ℕ) 17 := by
    rw [hasSubsetSum_coe_iff_sublist]
    exact ⟨[12, 5], by decide, by decide⟩
  have hrun := (runPartitionedSelective_iff (cfg := cfg) hvA hvB).2 hmemAB
  have hsol := solvePartitionedSelective_sound_and_complete (cfg := cfg) hvA hvB
  obtain ⟨sol, hsolEq⟩ := Option.isSome_iff_exists.1 (hsol.1.2 hmemAB)
  exact ⟨hnotA, hnotB, hrun, sol, hsolEq, hsol.2 sol hsolEq⟩

/-- Concrete 3-phase IPSCD witness (`main.tex:148-154`):
divisors `6 → 2 → 1` on batches `[6, 12]`, `[4, 10]`, `[3]` with `T = 19` across 4 bins satisfy
`ValidIPSCDPlan`, strict divisor descent `[6, 2]` with total strided list work `19/6 + 19/2 < 19`,
and `runIPSCDPhases` decides `19` (`12 + 4 + 3 = 19`) and backtracks a valid solution sublist. -/
theorem ipscd_multiphase_witness :
    let cfg : BinConfig := BinConfig.mkStandard 19 4 (by omega) (by omega) (by omega)
    let phases : List IPSCDPhase := [⟨6, [6, 12]⟩, ⟨2, [4, 10]⟩, ⟨1, [3]⟩]
    let vAll := phasesFlatten phases
    let st := runIPSCDPhases cfg phases
    ValidIPSCDPlan phases ∧
    IsStrictDivisorChain [6, 2] ∧
    (∑ i : Fin ([6, 2] : List ℕ).length, 19 / ([6, 2] : List ℕ)[i.val]) < 19 ∧
    0 < st.firstIdx 19 ∧
    (backtrack vAll st.firstIdx vAll.length 19 <+ vAll ∧
      (backtrack vAll st.firstIdx vAll.length 19).sum = 19) := by
  intro cfg phases vAll st
  have hplan : ValidIPSCDPlan phases := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [phases, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    · intro i j hi hj hij
      match i, j with
      | 0, 0 => exact dvd_refl _
      | 0, 1 => exact ⟨3, by simp [phases]⟩
      | 0, 2 => exact one_dvd _
      | 1, 1 => exact dvd_refl _
      | 1, 2 => exact one_dvd _
      | 2, 2 => exact dvd_refl _
      | 1, 0 | 2, 0 | 2, 1 => omega
      | _ + 3, _ | _, _ + 3 => simp [phases] at hi hj
  have hchain : IsStrictDivisorChain [6, 2] := by
    refine ⟨by decide, ?_⟩
    intro i hi
    match i with
    | 0 => exact ⟨⟨3, by norm_num⟩, by norm_num⟩
    | _ + 1 => simp at hi; omega
  have hgeo := ipscd_geometric_cost_bound_nat hchain (by decide) (T := 19) (by omega)
  have hmain := runIPSCDPhases_decides_and_backtracks (cfg := cfg) hplan
  have hmem : HasSubsetSum (vAll : Multiset ℕ) 19 := by
    have hvAll : vAll = [6, 12, 4, 10, 3] := rfl
    rw [hvAll, hasSubsetSum_coe_iff_sublist]
    exact ⟨[12, 4, 3], by decide, by decide⟩
  have hpos : 0 < st.firstIdx 19 := hmain.1.2 hmem
  have hbt := backtrack_sound hmain.2 hpos
  rw [List.take_length] at hbt
  exact ⟨hplan, hchain, hgeo, hpos, hbt⟩

private def effCfg : BinConfig := BinConfig.mkStandard 20 5 (by decide) (by decide) (by decide)

private def effVec : List ℕ := [2, 4, 6]

/-- Concrete non-degenerate joint witness genuinely instantiating `uniform_avg_dp_sdp_efficiency`,
`spaceWords_bound_linear_max`, `runSelective_conditional_time_bound`,
`runCombined_conditional_time_bound`, `all_even_bin_saturation_collapse`, and
`all_even_bin_saturation_state_collapse` (`main.tex:20,39,41,143,198`). -/
theorem efficiency_and_complexity_witness :
    let B : Finset ℕ := Finset.Icc 1 10
    let C : Finset ℕ := {2, 4, 6}
    let cfg : BinConfig := BinConfig.mkStandard 20 5 (by omega) (by omega) (by omega)
    let vEven : List ℕ := [2, 4, 6]
    let st := runSelective cfg vEven
    let res := runCombinedExec cfg vEven 40 paperDivisorLimit paperP1 paperP2 paperP3
    let j0 : Fin cfg.numBins := ⟨0, by decide⟩
    let newSums := ((achievableSums vEven cfg.target ∩ cfg.binRange j0).image (· + 4)) ∩
      (Finset.Icc 1 cfg.target \ achievableSums vEven cfg.target)
    let dpNew := (dpCandidates st 4 j0).filter
      (fun y => decide (1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0))
    -- Uniform bin tradeoff: `p = 3/10`, `u = 7`, homogeneous `p + u/l = 1`, selected `7/10 > 1/2`
    ((1 / 2 : ℚ) < max ((C.card : ℚ) / (B.card : ℚ)) (1 - (1 - (7 : ℚ) / (B.card : ℚ)))) ∧
    -- Unconditional space bound with `kBin = 2`, `n = 3`: `g = 5 ≤ 2 * 3`
    st.spaceWords cfg 3 ≤ 17 * max 20 3 ∧
    -- Instantiated `runSelective_conditional_time_bound` on `st.binOps` and `st.totalConsidered`
    (totalWork cfg.target cfg.numBins vEven.length st.binOps 40 65 st.totalConsidered : ℚ) ≤
      (1 / (1 / 2 : ℚ) + 9 + 3 * 2) * ((max cfg.target (vEven.length ^ 2) : ℕ) : ℚ) ∧
    -- Instantiated `runCombined_conditional_time_bound` on all instrumented fields of `res`
    (totalWork cfg.target cfg.numBins vEven.length
      res.binOps res.ipscdWork res.partWork res.totalConsidered : ℚ) ≤
      (1 / (1 / 2 : ℚ) + 9 + 3 * 2) * ((max cfg.target (vEven.length ^ 2) : ℕ) : ℚ) ∧
    -- Instantiated `all_even_bin_saturation_collapse` on bin `0` (`1..4`) and `vi = 4`
    (2 ≤ ((Finset.Icc 1 20 \ achievableSums vEven 20) ∩ cfg.binRange j0).card ∧
      (achievableSums vEven 20 ∩ cfg.binRange j0).card ≤ 2 ∧
      newSums.card = 0 ∧ binEfficiency newSums.card 2 = 0) ∧
    -- Instantiated `all_even_bin_saturation_state_collapse` on `st` (`vi = 4`, bin `0`)
    ((dpCandidates st 4 j0).length = 2 ∧
      estimateDP st j0 = 2 ∧
      ((Finset.Icc 1 cfg.target \ achievableSums (vEven.take 3) cfg.target) ∩
        cfg.binRange j0).card = 2 ∧
      dpNew.length = 0 ∧
      binEfficiency dpNew.length (dpCandidates st 4 j0).length = 0 ∧
      (sdpExactCandidates st 4 j0).length = 0 ∧
      (sdpCandidates st 4 j0).length = 0 ∧
      2 - 1 ≤ (sdpInspected st 4 j0).length ∧
      0 < (sdpInspected st 4 j0).length ∧
      binEfficiency (sdpExactCandidates st 4 j0).length (sdpInspected st 4 j0).length = 0 ∧
      binEfficiency (sdpCandidates st 4 j0).length (sdpInspected st 4 j0).length = 0) := by
  let B : Finset ℕ := Finset.Icc 1 10
  let C : Finset ℕ := {2, 4, 6}
  have hCB : C ⊆ B := by decide
  have hCpos : 0 < C.card := by decide
  have htrade := uniform_avg_dp_sdp_efficiency hCB hCpos (u := 7) (by omega) (by decide)
  have hhom := htrade.2.2.2 (by decide)
  have hCcard : C.card = 3 := by decide
  have hBcard : B.card = 10 := by decide
  have hgtHalf : (1 / 2 : ℚ) <
      max ((C.card : ℚ) / (B.card : ℚ)) (1 - (1 - (7 : ℚ) / (B.card : ℚ))) :=
    hhom.2 (by rw [hCcard, hBcard]; norm_num)
  have hvEvenPos : ∀ a ∈ effVec, 0 < a := by decide
  have hvPairwise : effVec.Pairwise (· ≤ ·) := by decide
  have hstEq : runSelective effCfg effVec = runSelectiveSorted (cfg := effCfg) effVec :=
    runSelective_eq_runSelectiveSorted_of_pairwise hvPairwise
  have hvalSorted := (runSelectiveSorted_valid (cfg := effCfg) hvEvenPos).1
  have hval :
      (runSelective effCfg effVec).Valid effVec effVec.length (Finset.Icc 1 effCfg.target) := by
    rw [hstEq]; exact hvalSorted
  have hspace := (spaceWords_bound_linear_max (kBin := 2) (n := 3) hval (by decide)).2
  have htcPos : 0 < (runSelective effCfg effVec).totalConsidered := by
    rw [hstEq]; decide
  have htcLe : (runSelective effCfg effVec).totalConsidered ≤ 40 := by
    rw [hstEq]; decide
  have htcEff :
      (1 / 2 : ℚ) ≤ efficiency effCfg.target (runSelective effCfg effVec).totalConsidered := by
    rw [efficiency_ge_iff (by norm_num) htcPos]
    have hT : effCfg.target = 20 := by decide
    have htcQ : ((runSelective effCfg effVec).totalConsidered : ℚ) ≤ 40 := by
      exact_mod_cast htcLe
    rw [hT]
    linarith
  have hselTime := runSelective_conditional_time_bound (cfg := effCfg) (v := effVec) (kBin := 2)
    (ipscdWork := 40) (partWork := 65) (ε := 1 / 2) hvEvenPos (by decide) (by decide)
    (by decide) htcPos (by norm_num) htcEff
  have hlimPos : ∀ d, 0 < paperDivisorLimit d := fun d => by
    have := twenty_le_paperDivisorLimit d; omega
  have hcombPhases : buildIPSCDPhases effVec 40 paperDivisorLimit = [⟨1, effVec⟩] := by
    rw [buildIPSCDPhases_eq_of_pairwise hvPairwise]
    rfl
  have hcombExecEq :
      runCombinedExec effCfg effVec 40 paperDivisorLimit paperP1 paperP2 paperP3 =
      runCombinedPhases effCfg paperP1 paperP2 paperP3 effVec
        (SelectiveState.init effCfg) 0 [] [⟨1, effVec⟩] :=
    runCombinedExec_eq_of_phases hcombPhases
  have hcombTcPos :
      0 < (runCombinedExec effCfg effVec 40
        paperDivisorLimit paperP1 paperP2 paperP3).totalConsidered := by
    rw [hcombExecEq]; decide
  have hcombTcLe :
      (runCombinedExec effCfg effVec 40
        paperDivisorLimit paperP1 paperP2 paperP3).totalConsidered ≤ 40 := by
    rw [hcombExecEq]; decide
  have hcombEff : (1 / 2 : ℚ) ≤ efficiency effCfg.target
      (runCombinedExec effCfg effVec 40
        paperDivisorLimit paperP1 paperP2 paperP3).totalConsidered := by
    rw [efficiency_ge_iff (by norm_num) hcombTcPos]
    have hT : effCfg.target = 20 := by decide
    have htcQ :
        ((runCombinedExec effCfg effVec 40
          paperDivisorLimit paperP1 paperP2 paperP3).totalConsidered : ℚ) ≤ 40 := by
      exact_mod_cast hcombTcLe
    rw [hT]
    linarith
  have hcombTime := runCombined_conditional_time_bound (cfg := effCfg) (v := effVec) (kBin := 2)
    (sampleSize := 40) (limit := paperDivisorLimit) (P1 := paperP1) (P2 := paperP2)
    (P3 := paperP3) (ε := 1 / 2) hvEvenPos (by decide) hlimPos hcombTcPos (by norm_num) hcombEff
  have hsat := all_even_bin_saturation_collapse (cfg := effCfg) (v := effVec) (m := 2)
    (by decide) (by decide) ⟨0, by decide⟩ (by decide)
  have hsatTgt :
      ∀ y ∈ (achievableSums effVec effCfg.target ∩
          effCfg.binRange ⟨0, by decide⟩).image (· + 4),
      y ∈ Finset.Icc 1 effCfg.target →
      (effCfg.binOf y).val + 1 < effCfg.numBins ∧
        (achievableSums effVec effCfg.target ∩ effCfg.binRange (effCfg.binOf y)).card = 2 := by
    decide
  have hsatNew := hsat.2.2 4 (by decide) hsatTgt
  have hcount : ((runSelective effCfg effVec).bins ⟨0, by decide⟩).count = 2 := by
    rw [hstEq]; decide
  have hstateSat := all_even_bin_saturation_state_collapse (cfg := effCfg) (v := effVec)
    (k := 3) (m := 2) (vi := 4) hval (by decide) (by decide) (by decide) (by omega)
    ⟨0, by decide⟩ (by decide) hcount
  have hmin0 : ((runSelective effCfg effVec).bins ⟨0, by decide⟩).minComputed = some 2 := by
    rw [hstEq]; decide
  have hmax0 : ((runSelective effCfg effVec).bins ⟨0, by decide⟩).maxComputed = some 4 := by
    rw [hstEq]; decide
  have hsub := (hstateSat.2.2.2.2 2 4 hmin0 hmax0).2 (by decide) (by decide)
    (by rw [hstEq]; decide) (fun hne => by exfalso; revert hne; decide)
  have hsdp := hsub.2.2.2.2 (by decide)
  exact ⟨hgtHalf, hspace, hselTime, hcombTime,
    ⟨hsat.1, hsat.2.1, hsatNew.1, hsatNew.2⟩,
    ⟨hstateSat.1, hstateSat.2.1, hstateSat.2.2.1,
      hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1,
      hsdp.1, hsdp.2.1, hsdp.2.2.1, hsdp.2.2.2⟩⟩

private def partCfg : BinConfig := BinConfig.mkStandard 11 3 (by decide) (by decide) (by decide)

private def partVec : List ℕ := List.replicate 55 2 ++ [3]

private def partSt1 : SelectiveState partCfg := stepValue none 1 2 (SelectiveState.init partCfg)
private def partSt2 : SelectiveState partCfg := stepValue (some 2) 2 2 partSt1
private def partSt3 : SelectiveState partCfg := stepValue (some 2) 3 2 partSt2
private def partSt4 : SelectiveState partCfg := stepValue (some 2) 4 2 partSt3
private def partSt5 : SelectiveState partCfg := stepValue (some 2) 5 2 partSt4
private def partSt6 : SelectiveState partCfg := stepValue (some 2) 6 2 partSt5

/-- Concrete online dynamic-partitioning witness (`main.tex:145`): on `55` copies of `2`
followed by `[3]` with `T = 11` and the paper's exact constants (`paperP1 = 1/5`,
`paperP2 = 1/100`, `paperP3 = 50`), `shouldPartition` triggers mid-run, splits into nonempty
partitions `A` and `B`, and `solveOnlinePartitioned` recovers a genuine sub-multiset summing to
`11`. -/
theorem online_dynamic_partitioning_witness :
    let cfg : BinConfig := BinConfig.mkStandard 11 3 (by omega) (by omega) (by omega)
    let v : List ℕ := List.replicate 55 2 ++ [3]
    (∃ kSplit stA stB vB,
      runOnlinePartitionedExec cfg v paperP1 paperP2 paperP3 = .split kSplit stA stB vB ∧
      0 < kSplit ∧ vB ≠ []) ∧
    runOnlinePartitioned cfg v paperP1 paperP2 paperP3 = true ∧
    ∃ sol, solveOnlinePartitioned cfg v paperP1 paperP2 paperP3 = some sol ∧
      (sol : Multiset ℕ) ≤ (v : Multiset ℕ) ∧ sol.sum = 11 := by
  have hv : ∀ a ∈ partVec, 0 < a := by decide
  have hpair : partVec.Pairwise (· ≤ ·) := by decide
  have hvecSplit : partVec =
      2 :: 2 :: 2 :: 2 :: 2 :: 2 :: (List.replicate 43 2 ++ [2, 2, 2, 2, 2, 2, 3]) := by
    rfl
  have hexecEq :
      runOnlinePartitionedExec partCfg partVec paperP1 paperP2 paperP3 =
        .split 55
          { partSt6 with
            totalConsidered := partSt6.totalConsidered + 49,
            stepsProcessed := partSt6.stepsProcessed + 49 }
          (runSelectiveFrom none 0 (SelectiveState.init partCfg) [3]) [3] := by
    rw [runOnlinePartitionedExec_eq_of_pairwise hpair, hvecSplit]
    have hrec6 : partSt6.recent = [] := by decide
    have hfi6 : 0 < partSt6.firstIdx 2 := by decide
    have htc6 : partSt6.totalConsidered = 11 := by decide
    have h6 :
        runOnlinePartitionedAux partCfg paperP1 paperP2 paperP3 none 0
          (SelectiveState.init partCfg) 0 []
          (2 :: 2 :: 2 :: 2 :: 2 :: 2 :: (List.replicate 43 2 ++ [2, 2, 2, 2, 2, 2, 3])) =
        runOnlinePartitionedAux partCfg paperP1 paperP2 paperP3 (some 2) 6 partSt6 5
          [1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 0]
          (List.replicate 43 2 ++ [2, 2, 2, 2, 2, 2, 3]) := by
      rw [runOnlinePartitionedAux_cons_lt_P3 _ _ _ _ _ _ _ (by decide)]
      rw [runOnlinePartitionedAux_cons_lt_P3 _ _ _ _ _ _ _ (by decide)]
      rw [runOnlinePartitionedAux_cons_lt_P3 _ _ _ _ _ _ _ (by decide)]
      rw [runOnlinePartitionedAux_cons_lt_P3 _ _ _ _ _ _ _ (by decide)]
      rw [runOnlinePartitionedAux_cons_lt_P3 _ _ _ _ _ _ _ (by decide)]
      rw [runOnlinePartitionedAux_cons_lt_P3 _ _ _ _ _ _ _ (by decide)]
      change runOnlinePartitionedAux partCfg paperP1 paperP2 paperP3 (some 2) 6 partSt6
          (0 + partSt1.recent.length + partSt2.recent.length + partSt3.recent.length +
            partSt4.recent.length + partSt5.recent.length + partSt6.recent.length)
          ([] ++ [if partSt1.totalConsidered - (SelectiveState.init partCfg).totalConsidered = 0
              then (1 : ℚ)
              else (partSt1.recent.length : ℚ) /
                ((partSt1.totalConsidered -
                  (SelectiveState.init partCfg).totalConsidered : ℕ) : ℚ)] ++
            [if partSt2.totalConsidered - partSt1.totalConsidered = 0 then (1 : ℚ)
              else (partSt2.recent.length : ℚ) /
                ((partSt2.totalConsidered - partSt1.totalConsidered : ℕ) : ℚ)] ++
            [if partSt3.totalConsidered - partSt2.totalConsidered = 0 then (1 : ℚ)
              else (partSt3.recent.length : ℚ) /
                ((partSt3.totalConsidered - partSt2.totalConsidered : ℕ) : ℚ)] ++
            [if partSt4.totalConsidered - partSt3.totalConsidered = 0 then (1 : ℚ)
              else (partSt4.recent.length : ℚ) /
                ((partSt4.totalConsidered - partSt3.totalConsidered : ℕ) : ℚ)] ++
            [if partSt5.totalConsidered - partSt4.totalConsidered = 0 then (1 : ℚ)
              else (partSt5.recent.length : ℚ) /
                ((partSt5.totalConsidered - partSt4.totalConsidered : ℕ) : ℚ)] ++
            [if partSt6.totalConsidered - partSt5.totalConsidered = 0 then (1 : ℚ)
              else (partSt6.recent.length : ℚ) /
                ((partSt6.totalConsidered - partSt5.totalConsidered : ℕ) : ℚ)])
          (List.replicate 43 2 ++ [2, 2, 2, 2, 2, 2, 3]) = _
      have hcr :
          0 + partSt1.recent.length + partSt2.recent.length + partSt3.recent.length +
            partSt4.recent.length + partSt5.recent.length + partSt6.recent.length = 5 := by decide
      have ha1 : partSt1.recent.length = 1 := by decide
      have hb1 : partSt1.totalConsidered - (SelectiveState.init partCfg).totalConsidered = 1 := by
        decide
      have ha2 : partSt2.recent.length = 1 := by decide
      have hb2 : partSt2.totalConsidered - partSt1.totalConsidered = 2 := by decide
      have ha3 : partSt3.recent.length = 1 := by decide
      have hb3 : partSt3.totalConsidered - partSt2.totalConsidered = 2 := by decide
      have ha4 : partSt4.recent.length = 1 := by decide
      have hb4 : partSt4.totalConsidered - partSt3.totalConsidered = 2 := by decide
      have ha5 : partSt5.recent.length = 1 := by decide
      have hb5 : partSt5.totalConsidered - partSt4.totalConsidered = 2 := by decide
      have ha6 : partSt6.recent.length = 0 := by decide
      have hb6 : partSt6.totalConsidered - partSt5.totalConsidered = 2 := by decide
      rw [hcr, ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, ha5, hb5, ha6, hb6]
      simp [Nat.cast_ofNat]
    rw [h6]
    rw [runOnlinePartitionedAux_replicate_idle (m := 43) (k := 6) (created := 5)
        (st := partSt6) (effs := [1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 0])
        (tail := [2, 2, 2, 2, 2, 2, 3]) hrec6 hfi6 (by decide)]
    have hP3pos : 0 < paperP3 := by rw [paperP3_eq]; omega
    have hT11 : partCfg.target = 11 := rfl
    rw [runOnlinePartitionedAux_idle_step hP3pos (by exact hrec6) (by exact hfi6)
        (by simp [paperP3_eq])]
    split_ifs with ht50
    · exfalso; revert ht50
      simp only [shouldPartition_eq_decide]
      norm_num [paperP1_eq, paperP2_eq, paperP3_eq, htc6, hT11]
    · rw [runOnlinePartitionedAux_idle_step hP3pos (by exact hrec6) (by exact hfi6)
          (by simp [paperP3_eq])]
      split_ifs with ht51
      · exfalso; revert ht51
        simp only [shouldPartition_eq_decide]
        norm_num [paperP1_eq, paperP2_eq, paperP3_eq, htc6, hT11]
      · rw [runOnlinePartitionedAux_idle_step hP3pos (by exact hrec6) (by exact hfi6)
            (by simp [paperP3_eq])]
        split_ifs with ht52
        · exfalso; revert ht52
          simp only [shouldPartition_eq_decide]
          norm_num [paperP1_eq, paperP2_eq, paperP3_eq, htc6, hT11]
        · rw [runOnlinePartitionedAux_idle_step hP3pos (by exact hrec6) (by exact hfi6)
              (by simp [paperP3_eq])]
          split_ifs with ht53
          · exfalso; revert ht53
            simp only [shouldPartition_eq_decide]
            norm_num [paperP1_eq, paperP2_eq, paperP3_eq, htc6, hT11]
          · rw [runOnlinePartitionedAux_idle_step hP3pos (by exact hrec6) (by exact hfi6)
                (by simp [paperP3_eq])]
            split_ifs with ht54
            · exfalso; revert ht54
              simp only [shouldPartition_eq_decide]
              norm_num [paperP1_eq, paperP2_eq, paperP3_eq, htc6, hT11]
            · rw [runOnlinePartitionedAux_idle_step hP3pos (by exact hrec6) (by exact hfi6)
                  (by simp [paperP3_eq])]
              split_ifs with ht55
              · simp [Nat.add_assoc]
              · exfalso; revert ht55
                simp only [shouldPartition_eq_decide]
                norm_num [paperP1_eq, paperP2_eq, paperP3_eq, htc6, hT11]
  have hsplit : ∃ kSplit stA stB vB,
      runOnlinePartitionedExec partCfg partVec paperP1 paperP2 paperP3 = .split kSplit stA stB vB ∧
      0 < kSplit ∧ vB ≠ [] :=
    ⟨55, _, _, [3], hexecEq, by omega, by simp⟩
  have hhas : HasSubsetSum (partVec : Multiset ℕ) 11 := by
    rw [hasSubsetSum_coe_iff_sublist]
    exact ⟨[2, 2, 2, 2, 3], by decide, by decide⟩
  have hrun : runOnlinePartitioned partCfg partVec paperP1 paperP2 paperP3 = true :=
    (runOnlinePartitioned_iff (cfg := partCfg) hv paperP1 paperP2 paperP3).2 hhas
  have hsol := solveOnlinePartitioned_sound_and_complete (cfg := partCfg) (v := partVec) hv
    paperP1 paperP2 paperP3
  have hisSome : (solveOnlinePartitioned partCfg partVec paperP1 paperP2 paperP3).isSome = true :=
    hsol.1.2 hhas
  cases hopt : solveOnlinePartitioned partCfg partVec paperP1 paperP2 paperP3 with
  | none => rw [hopt] at hisSome; simp at hisSome
  | some sol => exact ⟨hsplit, hrun, sol, hopt, hsol.2 sol hopt⟩

private def ipscdCfg : BinConfig := BinConfig.mkStandard 13 3 (by decide) (by decide) (by decide)

private def ipscdVec : List ℕ :=
  [3, 4] ++ (List.range 20).map (fun i => 6 * (i + 1)) ++
  (List.range 16).flatMap (fun i => [122 + 6 * i, 124 + 6 * i])

private def ipscdChosen1 : List ℕ := ipscdVec.eraseDups.take 40

private def ipscdRest1 : List ℕ := ipscdVec.filter (fun a => !decide (6 ∣ a))

private def ipscdChosen2 : List ℕ := ipscdRest1.eraseDups.take 40

/-- Concrete online IPSCD witness (`main.tex:152,157-168`): on `20` multiples of `6`, `33`
even non-multiples of `3` (including `4`), and `[3]`, `buildIPSCDPhases` with `sampleSize = 40`
and `paperDivisorLimit` automatically detects the strict divisor chain `[6, 2]`, emits a 3-phase
plan (`6 → 2 → 1`), and `solveIPSCD` decides and recovers a genuine sub-multiset summing to
`13` (`3 + 4 + 6 = 13`, combining items from all three phases). -/
theorem online_ipscd_witness :
    let cfg : BinConfig := BinConfig.mkStandard 13 3 (by omega) (by omega) (by omega)
    let v : List ℕ :=
      [3, 4] ++ (List.range 20).map (fun i => 6 * (i + 1)) ++
      (List.range 16).flatMap (fun i => [122 + 6 * i, 124 + 6 * i])
    nontrivialPhaseDivisors (buildIPSCDPhases v 40 paperDivisorLimit) = [6, 2] ∧
    0 < (runIPSCD cfg v 40 paperDivisorLimit).firstIdx 13 ∧
    ∃ sol, solveIPSCD cfg v 40 paperDivisorLimit = some sol ∧
      (sol : Multiset ℕ) ≤ (v : Multiset ℕ) ∧ sol.sum = 13 := by
  have hv : ∀ a ∈ ipscdVec, 0 < a := by decide
  have hpair : ipscdVec.Pairwise (· ≤ ·) := by decide
  have hsel1 : selectSignificantGcd ipscdChosen1 none paperDivisorLimit = some 6 := by
    refine selectSignificantGcd_eq_some_of_unique_max ?_ (by decide) ?_
    · simpa using mem_pairwiseGcds_none (chosen := ipscdChosen1) (a := 6) (b := 12)
        (by decide) (by decide) (by decide)
    · intro d _ hfilt hne
      rw [repairedFilterStep3_eq_decide, decide_eq_true_eq] at hfilt
      have hpos1 : ∀ a ∈ ipscdChosen1, 0 < a := by decide
      have hle172 : ∀ a ∈ ipscdChosen1, a ≤ 172 := by decide
      have hdLe : d ≤ 172 := by
        by_contra hgt
        have hzero : divisibleCount ipscdChosen1 d = 0 :=
          divisibleCount_eq_zero_of_lt hpos1 (fun a ha => by have := hle172 a ha; omega)
        have hlim : 20 ≤ paperDivisorLimit d := twenty_le_paperDivisorLimit d
        omega
      have hall : (List.range 173).all (fun k =>
          decide (k < 2 ∨ k = 6 ∨ ¬ repairedFilterStep3 ipscdChosen1 paperDivisorLimit k ∨
            k * divisibleCount ipscdChosen1 k < 6 * divisibleCount ipscdChosen1 6)) = true := by
        decide
      have hmem : d ∈ List.range 173 := List.mem_range.2 (by omega)
      have hk := of_decide_eq_true (List.all_eq_true.1 hall d hmem)
      rcases hk with hlt2 | rfl | hnot | hltScore
      · omega
      · exact absurd rfl hne
      · exact absurd (by rw [repairedFilterStep3_eq_decide, decide_eq_true_eq]; exact hfilt) hnot
      · exact hltScore
  have hsel2 : selectSignificantGcd ipscdChosen2 (some 6) paperDivisorLimit = some 2 := by
    refine selectSignificantGcd_eq_some_of_unique_max ?_ (by decide) ?_
    · simpa using mem_pairwiseGcds_some (chosen := ipscdChosen2) (x := 6) (a := 4) (b := 122)
        (by decide) (by decide) (by decide)
    · intro d hdMem hfilt hne
      have hdvd6 : d ∣ 6 := pairwiseGcds_dvd_prev hdMem
      have hdLe6 : d ≤ 6 := Nat.le_of_dvd (by omega) hdvd6
      have hall : (List.range 7).all (fun k =>
          decide (k < 2 ∨ k = 2 ∨ ¬ repairedFilterStep3 ipscdChosen2 paperDivisorLimit k ∨
            k * divisibleCount ipscdChosen2 k < 2 * divisibleCount ipscdChosen2 2)) = true := by
        decide
      have hk := of_decide_eq_true (List.all_eq_true.1 hall d (List.mem_range.2 (by omega)))
      rcases hk with hlt2 | rfl | hnot | hltScore
      · rw [repairedFilterStep3_eq_decide, decide_eq_true_eq] at hfilt; omega
      · exact absurd rfl hne
      · exact absurd hfilt hnot
      · exact hltScore
  have hdivs :
      nontrivialPhaseDivisors (buildIPSCDPhases ipscdVec 40 paperDivisorLimit) = [6, 2] := by
    rw [buildIPSCDPhases_eq_of_pairwise hpair]
    have hlen : ipscdVec.length = 54 := by decide
    rw [hlen, buildIPSCDPhasesAux_succ_ne_nil _ _ _ _ (by decide)]
    dsimp only
    rw [show ipscdVec.eraseDups.take 40 = ipscdChosen1 from rfl, hsel1]
    have hb1 : (ipscdVec.filter (fun a => decide (6 ∣ a))).isEmpty = false := by decide
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    rw [show ipscdVec.filter (fun a => !decide (6 ∣ a)) = ipscdRest1 from rfl]
    rw [buildIPSCDPhasesAux_succ_ne_nil _ _ _ _ (by decide)]
    dsimp only
    rw [show ipscdRest1.eraseDups.take 40 = ipscdChosen2 from rfl, hsel2]
    have hb2 : (ipscdRest1.filter (fun a => decide (2 ∣ a))).isEmpty = false := by decide
    simp only [hb2, Bool.false_eq_true, ↓reduceIte]
    have hrest2 : ipscdRest1.filter (fun a => !decide (2 ∣ a)) = [3] := by decide
    rw [hrest2, buildIPSCDPhasesAux_succ_cons]
    have hsel3 :
        selectSignificantGcd ([3].eraseDups.take 40) (some 2) paperDivisorLimit = none := by
      decide
    dsimp only
    rw [hsel3]
    simp
  have hhas : HasSubsetSum (ipscdVec : Multiset ℕ) 13 := by
    rw [hasSubsetSum_coe_iff_sublist]
    exact ⟨[3, 4, 6], by decide, by decide⟩
  have hdec : 0 < (runIPSCD ipscdCfg ipscdVec 40 paperDivisorLimit).firstIdx 13 :=
    (runIPSCD_decides_subsetSum hv 40 paperDivisorLimit).2 hhas
  have hsol :=
    solveIPSCD_sound_and_complete (cfg := ipscdCfg) (v := ipscdVec) hv 40 paperDivisorLimit
  have hisSome : (solveIPSCD ipscdCfg ipscdVec 40 paperDivisorLimit).isSome = true := hsol.1.2 hhas
  cases hopt : solveIPSCD ipscdCfg ipscdVec 40 paperDivisorLimit with
  | none => rw [hopt] at hisSome; simp at hisSome
  | some sol => exact ⟨hdivs, hdec, sol, hopt, hsol.2 sol hopt⟩

end Papers.arxiv_2409_11076
