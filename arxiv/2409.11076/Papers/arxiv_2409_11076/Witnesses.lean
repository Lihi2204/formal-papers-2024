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
- `ipscd_multiphase_witness`: 3-phase IPSCD witness (`divisors 6 → 2 → 1`) satisfying
  `ValidIPSCDPlan`, `IsStrictDivisorChain [6, 2]`, `ipscd_geometric_cost_bound_nat`, and
  backtracking recovery combining items from all three phases.
- `efficiency_and_complexity_witness`: joint non-vacuity witness for
  `uniform_avg_dp_sdp_efficiency`, `spaceWords_bound_linear_max`,
  `conditional_time_bound_max_T_nsq`, and `all_even_bin_saturation_collapse`.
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

/-- Concrete non-degenerate joint witness for efficiency, uniform-random bin tradeoff, space,
conditional time complexity, and all-even saturation collapse (`main.tex:20,39,41,143,198`). -/
theorem efficiency_and_complexity_witness :
    let B : Finset ℕ := Finset.Icc 1 10
    let C : Finset ℕ := {2, 4, 6}
    let cfg : BinConfig := BinConfig.mkStandard 20 5 (by omega) (by omega) (by omega)
    let vEven : List ℕ := [2, 4, 6]
    let st := runSelective cfg vEven
    -- Uniform bin tradeoff: `p = 3/10`, `u = 7`, homogeneous `p + u/l = 1`, selected `7/10 > 1/2`
    ((1 / 2 : ℚ) < max ((C.card : ℚ) / (B.card : ℚ)) (1 - (1 - (7 : ℚ) / (B.card : ℚ)))) ∧
    -- Unconditional space bound with `kBin = 2`, `n = 3`: `g = 5 ≤ 2 * 3`
    st.spaceWords cfg 3 ≤ 17 * max 20 3 ∧
    -- Conditional time bound at `T = 20, g = 5, n = 3, kBin = 2, z = 25, ε = 4/5`
    (totalWork 20 5 3 15 40 65 25 : ℚ) ≤
      (1 / (4 / 5 : ℚ) + 9 + 3 * 2) * ((max 20 (3 ^ 2) : ℕ) : ℚ) ∧
    -- All-even saturation on bin 0 (`1..4`, width `2 * 2 = 4`): `≥ 2` uncomputed odds, `≤ 2` evens
    (2 ≤ ((Finset.Icc 1 20 \ achievableSums vEven 20) ∩ cfg.binRange ⟨0, by decide⟩).card ∧
      (achievableSums vEven 20 ∩ cfg.binRange ⟨0, by decide⟩).card ≤ 2) := by
  let B : Finset ℕ := Finset.Icc 1 10
  let C : Finset ℕ := {2, 4, 6}
  let cfg : BinConfig := BinConfig.mkStandard 20 5 (by omega) (by omega) (by omega)
  let vEven : List ℕ := [2, 4, 6]
  have hCB : C ⊆ B := by decide
  have hCpos : 0 < C.card := by decide
  have htrade := uniform_avg_dp_sdp_efficiency hCB hCpos (u := 7) (by omega) (by decide)
  have hhom := htrade.2.2.2 (by decide)
  have hCcard : C.card = 3 := by decide
  have hBcard : B.card = 10 := by decide
  have hgtHalf : (1 / 2 : ℚ) <
      max ((C.card : ℚ) / (B.card : ℚ)) (1 - (1 - (7 : ℚ) / (B.card : ℚ))) :=
    hhom.2 (by rw [hCcard, hBcard]; norm_num)
  have hvEvenPos : ∀ a ∈ vEven, 0 < a := by decide
  have hvSortedPos : ∀ a ∈ vEven.insertionSort (· ≤ ·), 0 < a :=
    fun a ha => hvEvenPos a ((List.perm_insertionSort (· ≤ ·) vEven).subset ha)
  have hval := (runSelectiveSorted_valid (cfg := cfg) hvSortedPos).1
  have hspace := (spaceWords_bound_linear_max (kBin := 2) (n := 3) hval (by decide)).2
  have heff : (4 / 5 : ℚ) ≤ efficiency 20 25 :=
    (efficiency_ge_iff (by norm_num) (by omega)).2 (by norm_num)
  have htime := conditional_time_bound_max_T_nsq (T := 20) (g := 5) (n := 3) (kBin := 2)
    (binOps := 15) (ipscdWork := 40) (partWork := 65) (z := 25) (ε := 4 / 5)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num) heff
  have hsat := all_even_bin_saturation_collapse (cfg := cfg) (v := vEven) (m := 2)
    (by decide) (by decide) ⟨0, by decide⟩ (by decide)
  exact ⟨hgtHalf, hspace, htime, hsat.1, hsat.2.1⟩

end Papers.arxiv_2409_11076
