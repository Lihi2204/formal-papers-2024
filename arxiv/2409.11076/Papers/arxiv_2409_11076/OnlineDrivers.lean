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

public import Papers.arxiv_2409_11076.SpecialCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum

/-!
# Online Mid-Run Dynamic Partitioning and IPSCD Drivers

This module wires the low-efficiency trigger `shouldPartition` (`SpecialCases.lean`,
`main.tex:145`) and the significant common divisor selector `selectSignificantGcd`
(`SpecialCases.lean`, `main.tex:152,157-168`) directly into end-to-end online drivers:

- **Online dynamic partitioning**: `runOnlinePartitionedExec`, `runOnlinePartitioned`, and
  `solveOnlinePartitioned` step through the sorted input via `stepValue`, track cumulative
  efficiency `e` and the trailing `P3`-window average `e*_i = a_i / b_i`, and on trigger freeze
  `stA` (`sA`), reinitialize `SelectiveState.init cfg`, and process the remaining suffix `vB`
  without further partitioning.
- **Online IPSCD**: `buildIPSCDPhases`, `runIPSCD`, and `solveIPSCD` repeatedly sample the
  lowest `sampleSize` distinct unprocessed values, invoke `selectSignificantGcd`, peel off all
  remaining multiples of `d`, and feed the generated `IPSCDPhase` schedule to `runIPSCDPhases`.

## Main results

- `runOnlinePartitioned_iff` and `solveOnlinePartitioned_sound_and_complete`: exact online
  decision and witness-recovery correctness regardless of whether the mid-run trigger fires.
- `buildIPSCDPhases_valid_and_perm` and `buildIPSCDPhases_strictDivisorChain`: online-generated
  schedules always satisfy `ValidIPSCDPlan`, permute the input, and form a strict divisor chain
  across nontrivial phases (`d ≥ 2`, feeding `ipscd_geometric_cost_bound_nat`).
- `runIPSCD_decides_subsetSum` and `solveIPSCD_sound_and_complete`: end-to-end online IPSCD
  decision and witness-recovery correctness.
-/

public section

namespace Papers.arxiv_2409_11076

open scoped List

/-! ### Online mid-run dynamic-partitioning driver (`main.tex:145`) -/

/-- Outcome of online selective execution with mid-run dynamic partitioning (`main.tex:145`):
either completes in a single pass (`unsplit`) or splits mid-run at step `kSplit` into
pre-partition state `stA` and reinitialized post-partition execution `stB` on suffix `vB`. -/
inductive OnlinePartOutcome (cfg : BinConfig)
  | unsplit (st : SelectiveState cfg)
  | split (kSplit : ℕ) (stA stB : SelectiveState cfg) (vB : List ℕ)

/-- Compute updated cumulative created count, trailing efficiency window, and whether the
dynamic-partitioning trigger (`main.tex:145`) fires after a step. Cumulative efficiency uses
`e = min(T / z, 1)` (`main.tex:16,35,145`). -/
@[expose] def updatePartTrigger (P1 P2 : ℚ) (P3 created totalOld : ℕ)
    (recentEffs : List ℚ) {cfg : BinConfig} (stNext : SelectiveState cfg) :
    Bool × ℕ × List ℚ :=
  let a := stNext.recent.length
  let b := stNext.totalConsidered - totalOld
  let eStar : ℚ := if b = 0 then 1 else (a : ℚ) / (b : ℚ)
  let created' := created + a
  let eSoFar : ℚ :=
    if stNext.totalConsidered = 0 then 1
    else min ((cfg.target : ℚ) / (stNext.totalConsidered : ℚ)) 1
  let window' := (recentEffs ++ [eStar]).drop (recentEffs.length + 1 - P3)
  let recentAvg : ℚ := window'.sum / (window'.length : ℚ)
  (decide (0 < P3 ∧ P3 ≤ window'.length) && shouldPartition eSoFar recentAvg P1 P2,
    created', window')

/-- Online mid-run selective loop (`main.tex:145`): processes items sequentially via `stepValue`,
tracking cumulative created sums `created` and the trailing `P3`-window of per-value efficiencies
`e*_i = a_i / b_i`. Whenever `window.length ≥ P3` and `shouldPartition eSoFar recentAvg P1 P2`
triggers, freezes `stA` (`sA`), reinitializes `SelectiveState.init cfg`, and processes the
remaining suffix `rest` without further partitioning. -/
@[expose] def runOnlinePartitionedAux (cfg : BinConfig) (P1 P2 : ℚ) (P3 : ℕ) :
    Option ℕ → ℕ → SelectiveState cfg → ℕ → List ℚ → List ℕ → OnlinePartOutcome cfg
  | _, _, st, _, _, [] => .unsplit st
  | prevVal, k, st, created, recentEffs, vi :: rest =>
    let stNext := stepValue prevVal (k + 1) vi st
    let trig := updatePartTrigger P1 P2 P3 created st.totalConsidered recentEffs stNext
    if trig.1 then
      let stB := runSelectiveFrom none 0 (SelectiveState.init cfg) rest
      .split (k + 1) stNext stB rest
    else
      runOnlinePartitionedAux cfg P1 P2 P3 (some vi) (k + 1) stNext trig.2.1 trig.2.2 rest

theorem runOnlinePartitionedAux_cons_lt_P3 {cfg : BinConfig} {P1 P2 : ℚ} {P3 : ℕ}
    (prevVal : Option ℕ) (k : ℕ) (st : SelectiveState cfg) (created : ℕ)
    (effs : List ℚ) (vi : ℕ) (rest : List ℕ) (hlt : effs.length + 1 < P3) :
    let stNext := stepValue prevVal (k + 1) vi st
    let a := stNext.recent.length
    let b := stNext.totalConsidered - st.totalConsidered
    let eStar : ℚ := if b = 0 then 1 else (a : ℚ) / (b : ℚ)
    runOnlinePartitionedAux cfg P1 P2 P3 prevVal k st created effs (vi :: rest) =
      runOnlinePartitionedAux cfg P1 P2 P3 (some vi) (k + 1) stNext
        (created + a) (effs ++ [eStar]) rest := by
  dsimp only
  conv_lhs => unfold runOnlinePartitionedAux updatePartTrigger
  dsimp only
  set stNext := stepValue prevVal (k + 1) vi st
  set b := stNext.totalConsidered - st.totalConsidered
  set eStar : ℚ := if b = 0 then 1 else (stNext.recent.length : ℚ) / (b : ℚ)
  have hsub : effs.length + 1 - P3 = 0 := by omega
  have hdrop : (effs ++ [eStar]).drop (effs.length + 1 - P3) = effs ++ [eStar] := by
    rw [hsub, List.drop_zero]
  have hlen : ¬ (0 < P3 ∧ P3 ≤ (effs ++ [eStar]).length) := by
    rw [List.length_append, List.length_singleton]
    omega
  rw [hdrop, decide_eq_false hlen]
  simp

theorem runOnlinePartitionedAux_replicate_idle {cfg : BinConfig} {P1 P2 : ℚ} {P3 : ℕ}
    {vi : ℕ} :
    ∀ (m k created : ℕ) (st : SelectiveState cfg) (effs : List ℚ) (tail : List ℕ),
      st.recent = [] → 0 < st.firstIdx vi →
      effs.length + m < P3 →
      runOnlinePartitionedAux cfg P1 P2 P3 (some vi) k st created effs
        (List.replicate m vi ++ tail) =
      runOnlinePartitionedAux cfg P1 P2 P3 (some vi) (k + m)
        { st with totalConsidered := st.totalConsidered + m,
                  stepsProcessed := st.stepsProcessed + m }
        created (effs ++ List.replicate m 0) tail := by
  intro m
  induction m with
  | zero =>
    intro k created st effs tail _ _ _
    simp
  | succ n ih =>
    intro k created st effs tail hrec hvi hlen
    cases st
    dsimp only at hrec hvi
    subst hrec
    rw [List.replicate_succ, List.cons_append,
      runOnlinePartitionedAux_cons_lt_P3 _ k _ created effs vi _ (by omega)]
    rw [stepValue_rvdp_empty_mem (k + 1) vi _ rfl hvi]
    dsimp only
    rw [Nat.add_sub_cancel_left]
    simp only [List.length_nil, add_zero, one_ne_zero, ↓reduceIte]
    have hz : ((0 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 0 := by norm_num
    rw [hz]
    rw [ih (k + 1) created _ (effs ++ [0]) tail rfl hvi (by simp; omega)]
    have hrep : (effs ++ [0]) ++ List.replicate n 0 = effs ++ List.replicate (n + 1) 0 := by
      rw [List.replicate_succ, List.append_assoc]; rfl
    rw [hrep, show k + 1 + n = k + (n + 1) by omega]
    dsimp only
    simp only [Nat.add_assoc, show 1 + n = n + 1 by omega]

theorem runOnlinePartitionedAux_idle_step {cfg : BinConfig} {P1 P2 : ℚ} {P3 : ℕ}
    {vi k created : ℕ} {st : SelectiveState cfg} {effs : List ℚ} {rest : List ℕ}
    (hP3 : 0 < P3) (hrec : st.recent = []) (hvi : 0 < st.firstIdx vi)
    (hlen : P3 ≤ effs.length + 1) :
    let stNext := { st with totalConsidered := st.totalConsidered + 1,
                            stepsProcessed := st.stepsProcessed + 1 }
    let window' := (effs ++ [(0 : ℚ)]).drop (effs.length + 1 - P3)
    let trig := shouldPartition (min ((cfg.target : ℚ) / ((st.totalConsidered + 1 : ℕ) : ℚ)) 1)
      (window'.sum / (P3 : ℚ)) P1 P2
    runOnlinePartitionedAux cfg P1 P2 P3 (some vi) k st created effs (vi :: rest) =
      if trig then
        .split (k + 1) stNext (runSelectiveFrom none 0 (SelectiveState.init cfg) rest) rest
      else
        runOnlinePartitionedAux cfg P1 P2 P3 (some vi) (k + 1) stNext
          created window' rest := by
  cases st
  dsimp only at hrec hvi ⊢
  subst hrec
  conv_lhs => unfold runOnlinePartitionedAux updatePartTrigger
  dsimp only
  rw [stepValue_rvdp_empty_mem (k + 1) vi _ rfl hvi]
  dsimp only
  rw [Nat.add_sub_cancel_left]
  have hz : ((0 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 0 := by norm_num
  have hwinLen : ((effs ++ [(0 : ℚ)]).drop (effs.length + 1 - P3)).length = P3 := by
    rw [List.length_drop, List.length_append, List.length_singleton]
    omega
  simp only [List.length_nil, add_zero, one_ne_zero, ↓reduceIte, Nat.succ_ne_zero, hz, hwinLen,
    hP3, le_refl, and_self, decide_true, Bool.true_and]

/-- Execute the online dynamic-partitioning selective algorithm on sorted input `v`. -/
@[expose] def runOnlinePartitionedExec (cfg : BinConfig) (v : List ℕ)
    (P1 : ℚ := paperP1) (P2 : ℚ := paperP2) (P3 : ℕ := paperP3) : OnlinePartOutcome cfg :=
  runOnlinePartitionedAux cfg P1 P2 P3 none 0 (SelectiveState.init cfg) 0 []
    (v.mergeSort (fun a b => decide (a ≤ b)))

theorem runOnlinePartitionedExec_eq_of_pairwise {cfg : BinConfig} {v : List ℕ}
    (h : v.Pairwise (· ≤ ·)) (P1 P2 : ℚ) (P3 : ℕ) :
    runOnlinePartitionedExec cfg v P1 P2 P3 =
      runOnlinePartitionedAux cfg P1 P2 P3 none 0 (SelectiveState.init cfg) 0 [] v := by
  rw [runOnlinePartitionedExec, List.mergeSort_eq_self (· ≤ ·) h]

/-- Online dynamic-partitioning decision solver (`main.tex:145`). -/
@[expose] def runOnlinePartitioned (cfg : BinConfig) (v : List ℕ)
    (P1 : ℚ := paperP1) (P2 : ℚ := paperP2) (P3 : ℕ := paperP3) : Bool :=
  match runOnlinePartitionedExec cfg v P1 P2 P3 with
  | .unsplit st => decide (0 < st.firstIdx cfg.target)
  | .split _ stA stB _ => checkPartitionedMatch cfg.target stA.firstIdx stB.firstIdx

theorem runOnlinePartitioned_eq_of_pairwise {cfg : BinConfig} {v : List ℕ}
    (h : v.Pairwise (· ≤ ·)) (P1 P2 : ℚ) (P3 : ℕ) :
    runOnlinePartitioned cfg v P1 P2 P3 =
      match runOnlinePartitionedAux cfg P1 P2 P3 none 0 (SelectiveState.init cfg) 0 [] v with
      | .unsplit st => decide (0 < st.firstIdx cfg.target)
      | .split _ stA stB _ => checkPartitionedMatch cfg.target stA.firstIdx stB.firstIdx := by
  rw [runOnlinePartitioned, runOnlinePartitionedExec_eq_of_pairwise h]

/-- Online dynamic-partitioning witness-recovering solver (`main.tex:145`). -/
@[expose] def solveOnlinePartitioned (cfg : BinConfig) (v : List ℕ)
    (P1 : ℚ := paperP1) (P2 : ℚ := paperP2) (P3 : ℕ := paperP3) : Option (List ℕ) :=
  let vS := v.mergeSort (fun a b => decide (a ≤ b))
  match runOnlinePartitionedExec cfg v P1 P2 P3 with
  | .unsplit st =>
    if 0 < st.firstIdx cfg.target then
      some (backtrack vS st.firstIdx vS.length cfg.target)
    else none
  | .split kSplit stA stB vB =>
    if 0 < stA.firstIdx cfg.target then
      some (backtrack vS stA.firstIdx kSplit cfg.target)
    else if 0 < stB.firstIdx cfg.target then
      some (backtrack vB stB.firstIdx vB.length cfg.target)
    else
      match (List.range cfg.target).find?
          (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧ 0 < stA.firstIdx (cfg.target - x))) with
      | some x =>
        some (backtrack vS stA.firstIdx kSplit (cfg.target - x) ++
              backtrack vB stB.firstIdx vB.length x)
      | none => none

private theorem runOnlinePartitionedAux_spec {cfg : BinConfig} {P1 P2 : ℚ} {P3 : ℕ}
    {vS : List ℕ} (hvS : ∀ a ∈ vS, 0 < a) :
    ∀ (rem : List ℕ) (k created : ℕ) (prevVal : Option ℕ) (st : SelectiveState cfg)
      (recentEffs : List ℚ),
      k ≤ vS.length →
      vS.drop k = rem →
      st.Valid vS k (Finset.Icc 1 cfg.target) →
      (∀ p, prevVal = some p → 0 < k ∧ vS[k - 1]! = p) →
      match runOnlinePartitionedAux cfg P1 P2 P3 prevVal k st created recentEffs rem with
      | .unsplit stFin => stFin.Valid vS vS.length (Finset.Icc 1 cfg.target)
      | .split kSplit stA stB vB =>
        0 < kSplit ∧ kSplit ≤ vS.length ∧ vS.drop kSplit = vB ∧
          stA.Valid vS kSplit (Finset.Icc 1 cfg.target) ∧
          stB.Valid vB vB.length (Finset.Icc 1 cfg.target) := by
  intro rem
  induction rem with
  | nil =>
    intro k created prevVal st recentEffs hk hdrop hst _
    have hkEq : k = vS.length := by
      have : vS.length ≤ k := List.drop_eq_nil_iff.1 hdrop
      omega
    subst hkEq
    exact hst
  | cons vi rest ih =>
    intro k created prevVal st recentEffs hk hdrop hst hprev
    have hkLt : k < vS.length := by
      by_contra hge
      have hnil : vS.drop k = [] := List.drop_eq_nil_iff.2 (by omega)
      rw [hnil] at hdrop
      cases hdrop
    have hdropCons := List.drop_eq_getElem_cons hkLt
    rw [hdropCons] at hdrop
    injection hdrop with hvi hrest
    subst hvi
    have hpost : achievableSums (vS.take (k + 1)) cfg.target ⊆ Finset.Icc 1 cfg.target :=
      achievableSums_subset_Icc _ _
    have hstep : (stepValue prevVal (k + 1) vS[k] st).Valid vS (k + 1) (Finset.Icc 1 cfg.target) :=
      stepValue_valid hst hkLt (hvS vS[k] (List.getElem_mem hkLt)) hpost hprev
    dsimp only [runOnlinePartitionedAux]
    split_ifs with htrig
    · refine ⟨Nat.succ_pos k, hkLt, hrest, hstep, ?_⟩
      have hvRest : ∀ a ∈ rest, 0 < a := fun a ha => by
        rw [← hrest] at ha
        exact hvS a (List.mem_of_mem_drop ha)
      exact (runSelectiveSorted_valid (cfg := cfg) hvRest).1
    · have hprev' : ∀ p, some vS[k] = some p → 0 < k + 1 ∧ vS[k + 1 - 1]! = p := by
        intro p hp
        injection hp with hEq
        refine ⟨Nat.succ_pos k, ?_⟩
        simp [getElem!_pos vS k hkLt, hEq]
      exact ih (k + 1) _ (some vS[k]) _ _ hkLt hrest hstep hprev'

private theorem valid_firstIdx_iff_hasSubsetSum {cfg : BinConfig} {v : List ℕ} {k y : ℕ}
    {st : SelectiveState cfg} (hst : st.Valid v k (Finset.Icc 1 cfg.target))
    (hy1 : 1 ≤ y) (hyT : y ≤ cfg.target) :
    0 < st.firstIdx y ↔ HasSubsetSum (v.take k : Multiset ℕ) y := by
  rw [hst.firstIdx_pos_iff, mem_achievableSums_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hy1, hyT, h⟩⟩

/-- **Online dynamic-partitioning decision correctness** (`main.tex:145`):
`runOnlinePartitioned` decides `HasSubsetSum (v : Multiset ℕ) cfg.target` regardless of whether
the online efficiency trigger fires mid-run. -/
theorem runOnlinePartitioned_iff {cfg : BinConfig} {v : List ℕ}
    (hv : ∀ a ∈ v, 0 < a) (P1 P2 : ℚ) (P3 : ℕ) :
    runOnlinePartitioned cfg v P1 P2 P3 = true ↔
      HasSubsetSum (v : Multiset ℕ) cfg.target := by
  let vS := v.mergeSort (fun a b => decide (a ≤ b))
  have hperm : vS.Perm v := List.mergeSort_perm v _
  have hvS : ∀ a ∈ vS, 0 < a := fun a ha => hv a (hperm.subset ha)
  have hspec := runOnlinePartitionedAux_spec (cfg := cfg) (P1 := P1) (P2 := P2) (P3 := P3)
    hvS vS 0 0 none (SelectiveState.init cfg) [] (Nat.zero_le _) rfl
    (SelectiveState.valid_init cfg vS) (fun _ hp => nomatch hp)
  unfold runOnlinePartitioned runOnlinePartitionedExec
  change (match runOnlinePartitionedAux cfg P1 P2 P3 none 0 (SelectiveState.init cfg) 0 [] vS with
    | .unsplit st => decide (0 < st.firstIdx cfg.target)
    | .split _ stA stB _ => checkPartitionedMatch cfg.target stA.firstIdx stB.firstIdx) = true ↔
    HasSubsetSum (v : Multiset ℕ) cfg.target
  rw [← hasSubsetSum_perm_iff hperm]
  cases hres : runOnlinePartitionedAux cfg P1 P2 P3 none 0 (SelectiveState.init cfg) 0 [] vS with
  | unsplit stFin =>
    rw [hres] at hspec
    simp only [decide_eq_true_eq]
    rw [hspec.firstIdx_pos_iff, List.take_length, target_mem_achievableSums_iff cfg.target_pos]
  | split kSplit stA stB vB =>
    rw [hres] at hspec
    obtain ⟨_, _, hdrop, hvalA, hvalB⟩ := hspec
    have hvSplit : vS.take kSplit ++ vB = vS := by rw [← hdrop, List.take_append_drop]
    have hA : ∀ y, 1 ≤ y → y ≤ cfg.target →
        (0 < stA.firstIdx y ↔ HasSubsetSum (vS.take kSplit : Multiset ℕ) y) :=
      fun y h1 hT => valid_firstIdx_iff_hasSubsetSum hvalA h1 hT
    have hB : ∀ y, 1 ≤ y → y ≤ cfg.target →
        (0 < stB.firstIdx y ↔ HasSubsetSum (vB : Multiset ℕ) y) :=
      fun y h1 hT => by simpa [List.take_length] using valid_firstIdx_iff_hasSubsetSum hvalB h1 hT
    rw [← hvSplit, hasSubsetSum_append_iff, checkPartitionedMatch_eq_true_iff]
    rw [hA cfg.target cfg.target_pos le_rfl, hB cfg.target cfg.target_pos le_rfl]
    constructor
    · rintro (h1 | h2 | ⟨x, hxT, hx1, hBx, hAx⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨x, hx1, hxT, (hB x hx1 (le_of_lt hxT)).1 hBx,
          (hA (cfg.target - x) (by omega) (by omega)).1 hAx⟩)
    · rintro (h1 | h2 | ⟨x, hx1, hxT, hBx, hAx⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨x, hxT, hx1, (hB x hx1 (le_of_lt hxT)).2 hBx,
          (hA (cfg.target - x) (by omega) (by omega)).2 hAx⟩)

/-- **Online dynamic-partitioning witness-recovery correctness** (`main.tex:145`):
`solveOnlinePartitioned` returns `some sol` iff `HasSubsetSum (v : Multiset ℕ) cfg.target`, and
every returned `sol` is a genuine sub-multiset of `v` summing to `cfg.target`. -/
theorem solveOnlinePartitioned_sound_and_complete {cfg : BinConfig} {v : List ℕ}
    (hv : ∀ a ∈ v, 0 < a) (P1 P2 : ℚ) (P3 : ℕ) :
    ((solveOnlinePartitioned cfg v P1 P2 P3).isSome ↔
      HasSubsetSum (v : Multiset ℕ) cfg.target) ∧
      ∀ sol, solveOnlinePartitioned cfg v P1 P2 P3 = some sol →
        (sol : Multiset ℕ) ≤ (v : Multiset ℕ) ∧ sol.sum = cfg.target := by
  let vS := v.mergeSort (fun a b => decide (a ≤ b))
  have hperm : vS.Perm v := List.mergeSort_perm v _
  have hvS : ∀ a ∈ vS, 0 < a := fun a ha => hv a (hperm.subset ha)
  have hspec := runOnlinePartitionedAux_spec (cfg := cfg) (P1 := P1) (P2 := P2) (P3 := P3)
    hvS vS 0 0 none (SelectiveState.init cfg) [] (Nat.zero_le _) rfl
    (SelectiveState.valid_init cfg vS) (fun _ hp => nomatch hp)
  cases hres : runOnlinePartitionedAux cfg P1 P2 P3 none 0 (SelectiveState.init cfg) 0 [] vS with
  | unsplit stFin =>
    rw [hres] at hspec
    have hsolEq : solveOnlinePartitioned cfg v P1 P2 P3 =
        if 0 < stFin.firstIdx cfg.target then
          some (backtrack vS stFin.firstIdx vS.length cfg.target)
        else none := by simp [solveOnlinePartitioned, runOnlinePartitionedExec, vS, hres]
    rw [hsolEq]
    constructor
    · rw [← hasSubsetSum_perm_iff hperm, ← target_mem_achievableSums_iff cfg.target_pos,
        ← List.take_length (l := vS), ← hspec.firstIdx_pos_iff]
      split_ifs <;> simp_all
    · intro sol hsol
      split_ifs at hsol with hpos
      injection hsol with hEq; subst hEq
      obtain ⟨hsub, hsum⟩ := backtrack_sound hspec.backtrack hpos
      rw [List.take_length] at hsub
      exact ⟨Multiset.coe_le.2 (hsub.subperm.trans hperm.subperm), hsum⟩
  | split kSplit stA stB vB =>
    rw [hres] at hspec
    obtain ⟨_, _, hdrop, hvalA, hvalB⟩ := hspec
    have hvSplit : vS.take kSplit ++ vB = vS := by rw [← hdrop, List.take_append_drop]
    have hA : ∀ y, 1 ≤ y → y ≤ cfg.target →
        (0 < stA.firstIdx y ↔ HasSubsetSum (vS.take kSplit : Multiset ℕ) y) :=
      fun y h1 hT => valid_firstIdx_iff_hasSubsetSum hvalA h1 hT
    have hB : ∀ y, 1 ≤ y → y ≤ cfg.target →
        (0 < stB.firstIdx y ↔ HasSubsetSum (vB : Multiset ℕ) y) :=
      fun y h1 hT => by simpa [List.take_length] using valid_firstIdx_iff_hasSubsetSum hvalB h1 hT
    have hsolEq : solveOnlinePartitioned cfg v P1 P2 P3 =
        if 0 < stA.firstIdx cfg.target then
          some (backtrack vS stA.firstIdx kSplit cfg.target)
        else if 0 < stB.firstIdx cfg.target then
          some (backtrack vB stB.firstIdx vB.length cfg.target)
        else
          match (List.range cfg.target).find?
              (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧
                0 < stA.firstIdx (cfg.target - x))) with
          | some x =>
            some (backtrack vS stA.firstIdx kSplit (cfg.target - x) ++
                  backtrack vB stB.firstIdx vB.length x)
          | none => none := by simp [solveOnlinePartitioned, runOnlinePartitionedExec, vS, hres]
    rw [hsolEq]
    constructor
    · rw [← hasSubsetSum_perm_iff hperm, ← hvSplit, hasSubsetSum_append_iff,
        ← hA cfg.target cfg.target_pos le_rfl, ← hB cfg.target cfg.target_pos le_rfl]
      split_ifs with h1 h2
      · simp only [Option.isSome_some, true_iff]; exact Or.inl h1
      · simp only [Option.isSome_some, true_iff]; exact Or.inr (Or.inl h2)
      · cases hfind : (List.range cfg.target).find?
            (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧
              0 < stA.firstIdx (cfg.target - x))) with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or, not_exists, not_and]
          refine ⟨h1, h2, fun x hx1 hxT hBx hAx => ?_⟩
          exact List.find?_eq_none.1 hfind x (List.mem_range.2 hxT)
            (decide_eq_true ⟨hx1, (hB x hx1 (le_of_lt hxT)).2 hBx,
              (hA (cfg.target - x) (by omega) (by omega)).2 hAx⟩)
        | some x =>
          have hxT : x < cfg.target := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
          have hpred := List.find?_some hfind
          simp only [decide_eq_true_eq] at hpred
          simp only [Option.isSome_some, true_iff]
          exact Or.inr (Or.inr ⟨x, hpred.1, hxT, (hB x hpred.1 (le_of_lt hxT)).1 hpred.2.1,
            (hA (cfg.target - x) (by omega) (by omega)).1 hpred.2.2⟩)
    · intro sol hsol
      split_ifs at hsol with h1 h2
      · injection hsol with hEq; subst hEq
        obtain ⟨hsub, hsum⟩ := backtrack_sound hvalA.backtrack h1
        exact ⟨Multiset.coe_le.2 ((hsub.subperm.trans (List.sublist_append_left _ vB).subperm).trans
          (by rw [hvSplit]; exact hperm.subperm)), hsum⟩
      · injection hsol with hEq; subst hEq
        obtain ⟨hsub, hsum⟩ := backtrack_sound hvalB.backtrack h2
        rw [List.take_length] at hsub
        exact ⟨Multiset.coe_le.2 ((hsub.subperm.trans (List.sublist_append_right _ _).subperm).trans
          (by rw [hvSplit]; exact hperm.subperm)), hsum⟩
      · cases hfind : (List.range cfg.target).find?
            (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧
              0 < stA.firstIdx (cfg.target - x))) with
        | none => rw [hfind] at hsol; simp at hsol
        | some x =>
          rw [hfind] at hsol; injection hsol with hEq; subst hEq
          have hxT : x < cfg.target := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
          have hpred := List.find?_some hfind
          simp only [decide_eq_true_eq] at hpred
          obtain ⟨hsubA, hsumA⟩ := backtrack_sound hvalA.backtrack hpred.2.2
          obtain ⟨hsubB, hsumB⟩ := backtrack_sound hvalB.backtrack hpred.2.1
          rw [List.take_length] at hsubB
          exact ⟨Multiset.coe_le.2
            ((hsubA.append hsubB).subperm.trans (by rw [hvSplit]; exact hperm.subperm)),
            by rw [List.sum_append, hsumA, hsumB]; omega⟩

/-! ### Online IPSCD driver (`main.tex:152,157-168`) -/

private theorem filter_split_length {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => by_cases hx : p x <;> simp [hx] <;> omega

/-- Online IPSCD phase builder (`main.tex:152,157-168`): structurally bounded by `fuel`
(initialized to `v.length`), repeatedly samples the lowest `sampleSize` distinct remaining
values, detects the highest-scoring significant common divisor via `selectSignificantGcd`, peels
off all remaining multiples of `d` into a phase `⟨d, batch⟩`, and continues on residual values
with `prevDiv := some d` until no significant divisor remains (emitting a final `divisor = 1`
phase for the residual values). -/
@[expose] def buildIPSCDPhasesAux (sampleSize : ℕ) (limit : ℕ → ℕ) :
    ℕ → Option ℕ → List ℕ → List IPSCDPhase
  | _, _, [] => []
  | 0, _, remaining => [⟨1, remaining⟩]
  | fuel + 1, prevDiv, remaining =>
    let chosen := remaining.eraseDups.take sampleSize
    match selectSignificantGcd chosen prevDiv limit with
    | none => [⟨1, remaining⟩]
    | some d =>
      let batch := remaining.filter (fun a => decide (d ∣ a))
      let rest := remaining.filter (fun a => !decide (d ∣ a))
      if batch.isEmpty then [⟨1, remaining⟩]
      else ⟨d, batch⟩ :: buildIPSCDPhasesAux sampleSize limit fuel (some d) rest

theorem buildIPSCDPhasesAux_succ_cons (sampleSize : ℕ) (limit : ℕ → ℕ)
    (fuel : ℕ) (prevDiv : Option ℕ) (r : ℕ) (rs : List ℕ) :
    buildIPSCDPhasesAux sampleSize limit (fuel + 1) prevDiv (r :: rs) =
      let rem := r :: rs
      let chosen := rem.eraseDups.take sampleSize
      match selectSignificantGcd chosen prevDiv limit with
      | none => [⟨1, rem⟩]
      | some d =>
        let batch := rem.filter (fun a => decide (d ∣ a))
        let rest := rem.filter (fun a => !decide (d ∣ a))
        if batch.isEmpty then [⟨1, rem⟩]
        else ⟨d, batch⟩ :: buildIPSCDPhasesAux sampleSize limit fuel (some d) rest := rfl

theorem buildIPSCDPhasesAux_succ_ne_nil (sampleSize : ℕ) (limit : ℕ → ℕ)
    (fuel : ℕ) (prevDiv : Option ℕ) {remaining : List ℕ} (hne : remaining ≠ []) :
    buildIPSCDPhasesAux sampleSize limit (fuel + 1) prevDiv remaining =
      let chosen := remaining.eraseDups.take sampleSize
      match selectSignificantGcd chosen prevDiv limit with
      | none => [⟨1, remaining⟩]
      | some d =>
        let batch := remaining.filter (fun a => decide (d ∣ a))
        let rest := remaining.filter (fun a => !decide (d ∣ a))
        if batch.isEmpty then [⟨1, remaining⟩]
        else ⟨d, batch⟩ :: buildIPSCDPhasesAux sampleSize limit fuel (some d) rest := by
  cases remaining with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-- Online IPSCD phase schedule generator (`main.tex:152,157-168`), sorting `v` low-to-high and
defaulting to `sampleSize = 40` and `paperDivisorLimit`. -/
@[expose] def buildIPSCDPhases (v : List ℕ) (sampleSize : ℕ := 40)
    (limit : ℕ → ℕ := paperDivisorLimit) : List IPSCDPhase :=
  buildIPSCDPhasesAux sampleSize limit v.length none (v.mergeSort (fun a b => decide (a ≤ b)))

theorem buildIPSCDPhases_eq_of_pairwise {v : List ℕ} (h : v.Pairwise (· ≤ ·))
    (sampleSize : ℕ) (limit : ℕ → ℕ) :
    buildIPSCDPhases v sampleSize limit =
      buildIPSCDPhasesAux sampleSize limit v.length none v := by
  rw [buildIPSCDPhases, List.mergeSort_eq_self (· ≤ ·) h]

/-- End-to-end online IPSCD solver (`main.tex:152,157-168`). -/
@[expose] def runIPSCD (cfg : BinConfig) (v : List ℕ) (sampleSize : ℕ := 40)
    (limit : ℕ → ℕ := paperDivisorLimit) : SelectiveState cfg :=
  runIPSCDPhases cfg (buildIPSCDPhases v sampleSize limit)

/-- End-to-end online IPSCD witness-recovering solver (`main.tex:152,157-168`). -/
@[expose] def solveIPSCD (cfg : BinConfig) (v : List ℕ) (sampleSize : ℕ := 40)
    (limit : ℕ → ℕ := paperDivisorLimit) : Option (List ℕ) :=
  let phases := buildIPSCDPhases v sampleSize limit
  let vAll := phasesFlatten phases
  let st := runIPSCDPhases cfg phases
  if 0 < st.firstIdx cfg.target then
    some (backtrack vAll st.firstIdx vAll.length cfg.target)
  else none

/-- Nontrivial phase divisors (`d ≥ 2`) extracted from an IPSCD schedule. -/
@[expose] def nontrivialPhaseDivisors (phases : List IPSCDPhase) : List ℕ :=
  (phases.map IPSCDPhase.divisor).filter (fun d => decide (2 ≤ d))

@[simp] theorem nontrivialPhaseDivisors_nil : nontrivialPhaseDivisors [] = [] := rfl

@[simp] theorem nontrivialPhaseDivisors_cons (p : IPSCDPhase) (rest : List IPSCDPhase) :
    nontrivialPhaseDivisors (p :: rest) =
      if 2 ≤ p.divisor then p.divisor :: nontrivialPhaseDivisors rest
      else nontrivialPhaseDivisors rest := by
  by_cases h : 2 ≤ p.divisor <;> simp [nontrivialPhaseDivisors, h]

private theorem perm_filter_split {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p ++ l.filter (fun a => !p a)).Perm l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x
    · simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact ih.cons x
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle.trans (ih.cons x))

private theorem buildIPSCDPhasesAux_spec (sampleSize : ℕ) (limit : ℕ → ℕ) :
    ∀ (fuel : ℕ) (prevDiv : Option ℕ) (remaining : List ℕ),
      (∀ a ∈ remaining, 0 < a) →
      ValidIPSCDPlan (buildIPSCDPhasesAux sampleSize limit fuel prevDiv remaining) ∧
      (phasesFlatten (buildIPSCDPhasesAux sampleSize limit fuel prevDiv remaining)).Perm remaining ∧
      (∀ p ∈ buildIPSCDPhasesAux sampleSize limit fuel prevDiv remaining,
        ∀ x, prevDiv = some x → p.divisor ∣ x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro prevDiv remaining hpos
    cases remaining with
    | nil =>
      exact ⟨validIPSCDPlan_nil, by simp [buildIPSCDPhasesAux],
        fun _ hp => by simp [buildIPSCDPhasesAux] at hp⟩
    | cons a as =>
      refine ⟨validIPSCDPlan_singleton_one hpos, by simp [buildIPSCDPhasesAux], ?_⟩
      intro p hp x _
      simp only [buildIPSCDPhasesAux, List.mem_singleton] at hp
      subst hp; exact Nat.one_dvd x
  | succ m ih =>
    intro prevDiv remaining hpos
    cases remaining with
    | nil =>
      exact ⟨validIPSCDPlan_nil, by simp [buildIPSCDPhasesAux],
        fun _ hp => by simp [buildIPSCDPhasesAux] at hp⟩
    | cons r rs =>
      dsimp only [buildIPSCDPhasesAux]
      set rem := r :: rs
      set chosen := rem.eraseDups.take sampleSize
      cases hsel : selectSignificantGcd chosen prevDiv limit with
      | none =>
        refine ⟨validIPSCDPlan_singleton_one hpos, by simp, ?_⟩
        intro p hp x _; simp only [List.mem_singleton] at hp; subst hp; exact Nat.one_dvd x
      | some d =>
        dsimp only
        set batch := rem.filter (fun a => decide (d ∣ a))
        set rest := rem.filter (fun a => !decide (d ∣ a))
        split_ifs with hne
        · refine ⟨validIPSCDPlan_singleton_one hpos, by simp, ?_⟩
          intro p hp x _; simp only [List.mem_singleton] at hp; subst hp; exact Nat.one_dvd x
        · obtain ⟨hdMem, hd1, _⟩ := selectSignificantGcd_spec hsel
          have hrestPos : ∀ a ∈ rest, 0 < a := fun a ha => hpos a (List.mem_of_mem_filter ha)
          obtain ⟨hvalTail, hpermTail, hdvdTail⟩ := ih (some d) rest hrestPos
          have hdPrev : ∀ x, prevDiv = some x → d ∣ x := by
            intro x hx; subst hx; exact pairwiseGcds_dvd_prev hdMem
          refine ⟨validIPSCDPlan_cons ?_ (fun q hq => hdvdTail q hq d rfl) hvalTail, ?_, ?_⟩
          · refine ⟨Nat.zero_lt_of_lt hd1, fun a ha => ?_⟩
            simp only [batch, List.mem_filter, decide_eq_true_eq] at ha
            exact ⟨hpos a ha.1, ha.2⟩
          · simp only [phasesFlatten_cons]
            exact (List.Perm.append_left batch hpermTail).trans
              (perm_filter_split rem (fun a => decide (d ∣ a)))
          · intro p hp x hx
            rcases List.mem_cons.1 hp with rfl | hpTail
            · exact hdPrev x hx
            · exact dvd_trans (hdvdTail p hpTail d rfl) (hdPrev x hx)

/-- **Online IPSCD schedule validity and permutation invariance** (`main.tex:152,157-168`):
for any list `v` of positive integers, `buildIPSCDPhases` produces a valid IPSCD phase plan whose
flattened batches permute `v`. -/
theorem buildIPSCDPhases_valid_and_perm {v : List ℕ} (hv : ∀ a ∈ v, 0 < a)
    (sampleSize : ℕ) (limit : ℕ → ℕ) :
    ValidIPSCDPlan (buildIPSCDPhases v sampleSize limit) ∧
      (phasesFlatten (buildIPSCDPhases v sampleSize limit)).Perm v := by
  let vS := v.mergeSort (fun a b => decide (a ≤ b))
  have hperm : vS.Perm v := List.mergeSort_perm v _
  have hvS : ∀ a ∈ vS, 0 < a := fun a ha => hv a (hperm.subset ha)
  obtain ⟨hval, hflat, _⟩ := buildIPSCDPhasesAux_spec sampleSize limit v.length none vS hvS
  exact ⟨hval, hflat.trans hperm⟩

private theorem buildIPSCDPhasesAux_dvd_prev (sampleSize : ℕ) (limit : ℕ → ℕ) :
    ∀ (fuel : ℕ) (prevDiv : Option ℕ) (remaining : List ℕ),
      ∀ p ∈ buildIPSCDPhasesAux sampleSize limit fuel prevDiv remaining,
        ∀ x, prevDiv = some x → p.divisor ∣ x := by
  intro fuel
  induction fuel with
  | zero =>
    intro prevDiv remaining p hp x _
    cases remaining with
    | nil => simp [buildIPSCDPhasesAux] at hp
    | cons _ _ =>
      simp only [buildIPSCDPhasesAux, List.mem_singleton] at hp
      subst hp; exact Nat.one_dvd x
  | succ m ih =>
    intro prevDiv remaining p hp x hx
    cases remaining with
    | nil => simp [buildIPSCDPhasesAux] at hp
    | cons r rs =>
      dsimp only [buildIPSCDPhasesAux] at hp
      set rem := r :: rs
      set chosen := rem.eraseDups.take sampleSize
      cases hsel : selectSignificantGcd chosen prevDiv limit with
      | none =>
        rw [hsel] at hp; simp only [List.mem_singleton] at hp; subst hp; exact Nat.one_dvd x
      | some d =>
        rw [hsel] at hp; dsimp only at hp
        set batch := rem.filter (fun a => decide (d ∣ a))
        set rest := rem.filter (fun a => !decide (d ∣ a))
        split_ifs at hp with hne
        · simp only [List.mem_singleton] at hp
          subst hp; exact Nat.one_dvd x
        · simp only [List.mem_cons] at hp
          have hdPrev : d ∣ x := by
            subst hx
            exact pairwiseGcds_dvd_prev (selectSignificantGcd_spec hsel).1
          rcases hp with rfl | hpTail
          · exact hdPrev
          · exact dvd_trans (ih (some d) rest p hpTail d rfl) hdPrev

private theorem buildIPSCDPhasesAux_strictDivisorChain (sampleSize : ℕ) (limit : ℕ → ℕ)
    (hlim : ∀ d, 0 < limit d) :
    ∀ (fuel : ℕ) (prevDiv : Option ℕ) (remaining : List ℕ),
      (∀ x, prevDiv = some x → 0 < x) →
      (∀ a ∈ remaining, ∀ x, prevDiv = some x → ¬ x ∣ a) →
      (∀ p ∈ buildIPSCDPhasesAux sampleSize limit fuel prevDiv remaining,
        2 ≤ p.divisor → ∀ x, prevDiv = some x → p.divisor < x) ∧
      IsStrictDivisorChain (nontrivialPhaseDivisors
        (buildIPSCDPhasesAux sampleSize limit fuel prevDiv remaining)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro prevDiv remaining _ _
    cases remaining <;>
      simp [buildIPSCDPhasesAux, nontrivialPhaseDivisors, isStrictDivisorChain_nil]
  | succ m ih =>
    intro prevDiv remaining hprevPos hndvd
    cases remaining with
    | nil => simp [buildIPSCDPhasesAux, nontrivialPhaseDivisors, isStrictDivisorChain_nil]
    | cons r rs =>
      dsimp only [buildIPSCDPhasesAux]
      set rem := r :: rs
      set chosen := rem.eraseDups.take sampleSize
      cases hsel : selectSignificantGcd chosen prevDiv limit with
      | none => simp [nontrivialPhaseDivisors, isStrictDivisorChain_nil]
      | some d =>
        dsimp only
        set batch := rem.filter (fun a => decide (d ∣ a))
        set rest := rem.filter (fun a => !decide (d ∣ a))
        split_ifs with hne
        · simp [nontrivialPhaseDivisors, isStrictDivisorChain_nil]
        · obtain ⟨hdMem, hd1, hdLim⟩ := selectSignificantGcd_spec hsel
          have hrestNdvd : ∀ a ∈ rest, ∀ y, some d = some y → ¬ y ∣ a := by
            intro a ha y hy
            injection hy with hEqY; subst hEqY
            simp only [rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha
            exact ha.2
          have hdPos : ∀ y, some d = some y → 0 < y := fun y hy => by
            injection hy with hEq; subst hEq; exact Nat.zero_lt_of_lt hd1
          obtain ⟨hltTail, hchainTail⟩ := ih (some d) rest hdPos hrestNdvd
          have hdLtPrev : ∀ x, prevDiv = some x → d < x := by
            intro x hx
            have hxPos := hprevPos x hx
            subst hx
            have hdvdX : d ∣ x := pairwiseGcds_dvd_prev hdMem
            have hchosenNdvd : ∀ a ∈ chosen, ¬ x ∣ a := by
              intro a ha
              have ha' : a ∈ rem := (List.mem_eraseDups).1 (List.mem_of_mem_take ha)
              exact hndvd a ha' x rfl
            have hcntZero : divisibleCount chosen x = 0 :=
              divisibleCount_eq_zero_of_forall_not_dvd hchosenNdvd
            have hneX : d ≠ x := by
              intro hEqX
              subst hEqX
              have hlimX := hlim d
              omega
            exact Nat.lt_of_le_of_ne (Nat.le_of_dvd hxPos hdvdX) hneX
          have hdvdTail := buildIPSCDPhasesAux_dvd_prev sampleSize limit m (some d) rest
          have hltHead : ∀ p ∈ ⟨d, batch⟩ :: buildIPSCDPhasesAux sampleSize limit m (some d) rest,
              2 ≤ p.divisor → ∀ x, prevDiv = some x → p.divisor < x := by
            intro p hp hp2 x hx
            rcases List.mem_cons.1 hp with rfl | hpTail
            · exact hdLtPrev x hx
            · exact lt_of_lt_of_le (hltTail p hpTail hp2 d rfl) (le_of_lt (hdLtPrev x hx))
          refine ⟨hltHead, ?_⟩
          have hmap : nontrivialPhaseDivisors
              (⟨d, batch⟩ :: buildIPSCDPhasesAux sampleSize limit m (some d) rest) =
              d :: nontrivialPhaseDivisors
                (buildIPSCDPhasesAux sampleSize limit m (some d) rest) := by
            simp [nontrivialPhaseDivisors,
              show decide (2 ≤ d) = true from decide_eq_true (by omega)]
          rw [hmap]
          constructor
          · intro y hy
            rcases List.mem_cons.1 hy with rfl | hyTail
            · omega
            · exact hchainTail.1 y hyTail
          · intro i hi
            cases i with
            | zero =>
              have hi0 : 0 < (nontrivialPhaseDivisors
                  (buildIPSCDPhasesAux sampleSize limit m (some d) rest)).length := by
                simp only [List.length_cons] at hi; omega
              have hmem0 : (nontrivialPhaseDivisors
                  (buildIPSCDPhasesAux sampleSize limit m (some d) rest))[0]'hi0 ∈
                  nontrivialPhaseDivisors
                    (buildIPSCDPhasesAux sampleSize limit m (some d) rest) :=
                List.getElem_mem hi0
              simp only [nontrivialPhaseDivisors, List.mem_filter, List.mem_map,
                decide_eq_true_eq] at hmem0
              obtain ⟨⟨q, hqMem, hqEq⟩, hq2⟩ := hmem0
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, nontrivialPhaseDivisors]
              rw [← hqEq]
              exact ⟨hdvdTail q hqMem d rfl, hltTail q hqMem (by omega) d rfl⟩
            | succ i' =>
              simp only [List.getElem_cons_succ]
              exact hchainTail.2 i' (by simpa using hi)

/-- **Strict divisor descent for online-generated IPSCD schedules** (`main.tex:152,154`):
whenever `limit` is positive (`paperDivisorLimit` satisfies `limit d ≥ 20 > 0`), the nontrivial
divisors (`d ≥ 2`) generated by `buildIPSCDPhases` form an `IsStrictDivisorChain`, directly
feeding `ipscd_geometric_cost_bound_rat` and `ipscd_geometric_cost_bound_nat`. -/
theorem buildIPSCDPhases_strictDivisorChain (v : List ℕ) (sampleSize : ℕ)
    {limit : ℕ → ℕ} (hlim : ∀ d, 0 < limit d) :
    IsStrictDivisorChain (nontrivialPhaseDivisors (buildIPSCDPhases v sampleSize limit)) ∧
      ∀ d ∈ nontrivialPhaseDivisors (buildIPSCDPhases v sampleSize limit), 2 ≤ d := by
  let vS := v.mergeSort (fun a b => decide (a ≤ b))
  have hchain := (buildIPSCDPhasesAux_strictDivisorChain sampleSize limit hlim
    v.length none vS (fun _ h => nomatch h) (fun _ _ _ h => nomatch h)).2
  refine ⟨hchain, fun d hd => ?_⟩
  simp only [buildIPSCDPhases, nontrivialPhaseDivisors, List.mem_filter, List.mem_map,
    decide_eq_true_eq] at hd
  exact hd.2

/-- **End-to-end online IPSCD decision correctness** (`main.tex:152,157-168`):
for any list `v` of positive integers, `runIPSCD` decides `HasSubsetSum (v : Multiset ℕ) T`. -/
theorem runIPSCD_decides_subsetSum {cfg : BinConfig} {v : List ℕ}
    (hv : ∀ a ∈ v, 0 < a) (sampleSize : ℕ) (limit : ℕ → ℕ) :
    0 < (runIPSCD cfg v sampleSize limit).firstIdx cfg.target ↔
      HasSubsetSum (v : Multiset ℕ) cfg.target := by
  obtain ⟨hplan, hperm⟩ := buildIPSCDPhases_valid_and_perm hv sampleSize limit
  have hdec := (runIPSCDPhases_decides_and_backtracks (cfg := cfg) hplan).1
  unfold runIPSCD
  rw [hdec, hasSubsetSum_perm_iff hperm]

/-- **End-to-end online IPSCD witness-recovery correctness** (`main.tex:152,157-168`):
`solveIPSCD` returns `some sol` iff `HasSubsetSum (v : Multiset ℕ) cfg.target`, and every returned
`sol` is a genuine sub-multiset of `v` summing to `cfg.target`. -/
theorem solveIPSCD_sound_and_complete {cfg : BinConfig} {v : List ℕ}
    (hv : ∀ a ∈ v, 0 < a) (sampleSize : ℕ) (limit : ℕ → ℕ) :
    ((solveIPSCD cfg v sampleSize limit).isSome ↔
      HasSubsetSum (v : Multiset ℕ) cfg.target) ∧
      ∀ sol, solveIPSCD cfg v sampleSize limit = some sol →
        (sol : Multiset ℕ) ≤ (v : Multiset ℕ) ∧ sol.sum = cfg.target := by
  obtain ⟨hplan, hperm⟩ := buildIPSCDPhases_valid_and_perm hv sampleSize limit
  obtain ⟨hdec, hbt⟩ := runIPSCDPhases_decides_and_backtracks (cfg := cfg) hplan
  set phases := buildIPSCDPhases v sampleSize limit
  set vAll := phasesFlatten phases
  set st := runIPSCDPhases cfg phases
  constructor
  · unfold solveIPSCD
    dsimp only
    change (if 0 < st.firstIdx cfg.target then
      some (backtrack vAll st.firstIdx vAll.length cfg.target) else none).isSome ↔
      HasSubsetSum (v : Multiset ℕ) cfg.target
    rw [← hasSubsetSum_perm_iff hperm, ← hdec]
    split_ifs <;> simp_all
  · intro sol hsol
    unfold solveIPSCD at hsol
    dsimp only at hsol
    change (if 0 < st.firstIdx cfg.target then
      some (backtrack vAll st.firstIdx vAll.length cfg.target) else none) = some sol at hsol
    split_ifs at hsol with hpos
    injection hsol with hEq; subst hEq
    obtain ⟨hsub, hsum⟩ := backtrack_sound hbt hpos
    rw [List.take_length] at hsub
    exact ⟨Multiset.coe_le.2 (hsub.subperm.trans hperm.subperm), hsum⟩

/-! ### Unified combined online solver: IPSCD + dynamic partitioning + selective DP -/

/-- Outcome of the unified online solver combining IPSCD phase construction, dynamic mid-run
partitioning, and selective DP/SDP/RVDP processing (`main.tex:41,145,152`), instrumenting
`binOps`, `ipscdWork`, `partWork`, and `totalConsidered`. -/
inductive CombinedOutcome (cfg : BinConfig)
  | unsplit (st : SelectiveState cfg) (ipscdWork : ℕ) (vAll : List ℕ)
  | split (kSplit : ℕ) (stA stB : SelectiveState cfg) (vA vB : List ℕ)
      (ipscdWork partWork : ℕ)

/-- Total bin inspections across the combined execution. -/
@[expose] def CombinedOutcome.binOps {cfg : BinConfig} : CombinedOutcome cfg → ℕ
  | .unsplit st _ _ => st.binOps
  | .split _ stA stB _ _ _ _ => stA.binOps + stB.binOps

/-- Total IPSCD strided-list rebuild operations across the combined execution. -/
@[expose] def CombinedOutcome.ipscdWork {cfg : BinConfig} : CombinedOutcome cfg → ℕ
  | .unsplit _ w _ => w
  | .split _ _ _ _ _ w _ => w

/-- Dynamic-partition reinitialization operations across the combined execution. -/
@[expose] def CombinedOutcome.partWork {cfg : BinConfig} : CombinedOutcome cfg → ℕ
  | .unsplit _ _ _ => 0
  | .split _ _ _ _ _ _ w => w

/-- Total subset sums considered across the combined execution. -/
@[expose] def CombinedOutcome.totalConsidered {cfg : BinConfig} : CombinedOutcome cfg → ℕ
  | .unsplit st _ _ => st.totalConsidered
  | .split _ stA stB _ _ _ _ => stA.totalConsidered + stB.totalConsidered

/-- Intermediate result of processing a single IPSCD phase batch with online partitioning checks. -/
inductive CombinedBatchOutcome (cfg : BinConfig)
  | finished (st : SelectiveState cfg) (recentEffs : List ℚ)
  | triggered (kSplit : ℕ) (stA stB : SelectiveState cfg) (vB : List ℕ)

/-- Step through a single IPSCD phase batch while tracking the trailing `P3`-window and firing
`shouldPartition` at most once mid-run (`main.tex:145,152`). -/
@[expose] def runCombinedBatch (cfg : BinConfig) (P1 P2 : ℚ) (P3 : ℕ) (tailItems : List ℕ) :
    Option ℕ → ℕ → SelectiveState cfg → List ℚ → List ℕ → CombinedBatchOutcome cfg
  | _, _, st, recentEffs, [] => .finished st recentEffs
  | prevVal, k, st, recentEffs, vi :: rest =>
    let stNext := stepValue prevVal (k + 1) vi st
    let trig := updatePartTrigger P1 P2 P3 0 st.totalConsidered recentEffs stNext
    if trig.1 then
      let vB := rest ++ tailItems
      let stB := runSelectiveFrom none 0 (SelectiveState.init cfg) vB
      .triggered (k + 1) stNext stB vB
    else
      runCombinedBatch cfg P1 P2 P3 tailItems (some vi) (k + 1) stNext trig.2.2 rest

/-- Execute a list of IPSCD phases sequentially with online dynamic-partitioning monitoring and full
operation-count instrumentation (`main.tex:41,145,152`). -/
@[expose] def runCombinedPhases (cfg : BinConfig) (P1 P2 : ℚ) (P3 : ℕ)
    (vAll : List ℕ) (st : SelectiveState cfg) (ipscdWork : ℕ) (recentEffs : List ℚ) :
    List IPSCDPhase → CombinedOutcome cfg
  | [] => .unsplit st ipscdWork vAll
  | p :: rest =>
    let stRebuilt := rebuildForDivisor cfg p.divisor st
    let ipscdWork' := ipscdWork + cfg.target / p.divisor
    match runCombinedBatch cfg P1 P2 P3 (phasesFlatten rest)
        none stRebuilt.stepsProcessed stRebuilt recentEffs p.batch with
    | .finished stNext recentEffs' =>
      runCombinedPhases cfg P1 P2 P3 vAll stNext ipscdWork' recentEffs' rest
    | .triggered kSplit stA stB vB =>
      .split kSplit stA stB (vAll.take kSplit) vB ipscdWork' (3 * cfg.target + cfg.numBins)

/-- Execute the unified online solver (mergeSort + online IPSCD + online dynamic partitioning +
selective DP/SDP/RVDP) (`main.tex:41,145,152`). -/
@[expose] def runCombinedExec (cfg : BinConfig) (v : List ℕ)
    (sampleSize : ℕ := 40) (limit : ℕ → ℕ := paperDivisorLimit)
    (P1 : ℚ := paperP1) (P2 : ℚ := paperP2) (P3 : ℕ := paperP3) : CombinedOutcome cfg :=
  let phases := buildIPSCDPhases v sampleSize limit
  runCombinedPhases cfg P1 P2 P3 (phasesFlatten phases) (SelectiveState.init cfg) 0 [] phases

theorem runCombinedExec_eq_of_phases {cfg : BinConfig} {v : List ℕ}
    {sampleSize : ℕ} {limit : ℕ → ℕ} {P1 P2 : ℚ} {P3 : ℕ} {phases : List IPSCDPhase}
    (h : buildIPSCDPhases v sampleSize limit = phases) :
    runCombinedExec cfg v sampleSize limit P1 P2 P3 =
      runCombinedPhases cfg P1 P2 P3 (phasesFlatten phases)
        (SelectiveState.init cfg) 0 [] phases := by
  unfold runCombinedExec
  rw [h]

/-- Unified online decision solver (`main.tex:41,145,152`). -/
@[expose] def runCombined (cfg : BinConfig) (v : List ℕ)
    (sampleSize : ℕ := 40) (limit : ℕ → ℕ := paperDivisorLimit)
    (P1 : ℚ := paperP1) (P2 : ℚ := paperP2) (P3 : ℕ := paperP3) : Bool :=
  match runCombinedExec cfg v sampleSize limit P1 P2 P3 with
  | .unsplit st _ _ => decide (0 < st.firstIdx cfg.target)
  | .split _ stA stB _ _ _ _ => checkPartitionedMatch cfg.target stA.firstIdx stB.firstIdx

/-- Unified online witness-recovering solver (`main.tex:41,145,152`). -/
@[expose] def solveCombined (cfg : BinConfig) (v : List ℕ)
    (sampleSize : ℕ := 40) (limit : ℕ → ℕ := paperDivisorLimit)
    (P1 : ℚ := paperP1) (P2 : ℚ := paperP2) (P3 : ℕ := paperP3) : Option (List ℕ) :=
  match runCombinedExec cfg v sampleSize limit P1 P2 P3 with
  | .unsplit st _ vAll =>
    if 0 < st.firstIdx cfg.target then
      some (backtrack vAll st.firstIdx vAll.length cfg.target)
    else none
  | .split kSplit stA stB vA vB _ _ =>
    if 0 < stA.firstIdx cfg.target then
      some (backtrack vA stA.firstIdx kSplit cfg.target)
    else if 0 < stB.firstIdx cfg.target then
      some (backtrack vB stB.firstIdx vB.length cfg.target)
    else
      match (List.range cfg.target).find?
          (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧ 0 < stA.firstIdx (cfg.target - x))) with
      | some x =>
        some (backtrack vA stA.firstIdx kSplit (cfg.target - x) ++
              backtrack vB stB.firstIdx vB.length x)
      | none => none

private theorem backtrackValid_take {v : List ℕ} {T k : ℕ} {firstIdx : ℕ → ℕ}
    (hbt : SelectiveState.BacktrackValid v T k firstIdx) :
    SelectiveState.BacktrackValid (v.take k) T k firstIdx := by
  intro x i hEq hpos
  have hb := hbt x i hEq hpos
  have hiLt : i - 1 < k := by omega
  have hget : (v.take k).getD (i - 1) 0 = v.getD (i - 1) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiLt]
  refine ⟨hb.1, by simp; omega, hb.2.2.1, hb.2.2.2.1, ?_⟩
  rw [hget]
  exact hb.2.2.2.2

private theorem runCombinedBatch_spec {cfg : BinConfig} {P1 P2 : ℚ} {P3 : ℕ}
    {vCur tailItems : List ℕ} {activeUniv : Finset ℕ}
    (hvCur_pos : ∀ a ∈ vCur, 0 < a) (htail_pos : ∀ a ∈ tailItems, 0 < a)
    (hAll : achievableSums vCur cfg.target ⊆ activeUniv) :
    ∀ (rem : List ℕ) (k : ℕ) (prevVal : Option ℕ) (st : SelectiveState cfg)
      (recentEffs : List ℚ),
      k ≤ vCur.length →
      vCur.drop k = rem →
      ((prevVal = none ∧ PhaseBoundaryValid vCur k activeUniv st) ∨
        (∃ p, prevVal = some p ∧ 0 < k ∧ vCur[k - 1]! = p ∧ st.Valid vCur k activeUniv)) →
      st.binOps ≤ k * cfg.numBins →
      match runCombinedBatch cfg P1 P2 P3 tailItems prevVal k st recentEffs rem with
      | .finished stEnd _ =>
        PhaseBoundaryValid vCur vCur.length activeUniv stEnd ∧
          stEnd.binOps ≤ vCur.length * cfg.numBins
      | .triggered kSplit stA stB vB =>
        0 < kSplit ∧ kSplit ≤ vCur.length ∧
          vB = vCur.drop kSplit ++ tailItems ∧
          stA.Valid vCur kSplit activeUniv ∧
          stB.Valid vB vB.length (Finset.Icc 1 cfg.target) ∧
          stA.binOps + stB.binOps ≤ (vCur ++ tailItems).length * cfg.numBins := by
  intro rem
  induction rem with
  | nil =>
    intro k prevVal st recentEffs hk hdrop hpre hbin
    have hkEq : k = vCur.length := by
      have : vCur.length ≤ k := List.drop_eq_nil_iff.1 hdrop
      omega
    subst hkEq
    dsimp only [runCombinedBatch]
    rcases hpre with ⟨_, hpb⟩ | ⟨_, _, _, _, hval⟩
    · exact ⟨hpb, hbin⟩
    · exact ⟨{
        univ_subset := hval.univ_subset
        achieved_subset_univ := hval.achieved_subset_univ
        steps_eq := hval.steps_eq
        firstIdx_pos_iff := hval.firstIdx_pos_iff
        backtrack := hval.backtrack
        bins_consistent := hval.bins_consistent
        uncomp_consistent := hval.uncomp_consistent }, hbin⟩
  | cons vi rest ih =>
    intro k prevVal st recentEffs hk hdrop hpre hbin
    have hkLt : k < vCur.length := by
      by_contra hge
      have hnil : vCur.drop k = [] := List.drop_eq_nil_iff.2 (by omega)
      rw [hnil] at hdrop
      cases hdrop
    have hdropCons := List.drop_eq_getElem_cons hkLt
    rw [hdropCons] at hdrop
    injection hdrop with hvi hrest
    subst hvi
    have hpost : achievableSums (vCur.take (k + 1)) cfg.target ⊆ activeUniv :=
      (achievableSums_take_mono (by omega : k + 1 ≤ vCur.length)).trans (by simpa using hAll)
    have hvkPos : 0 < vCur[k] := hvCur_pos vCur[k] (List.getElem_mem hkLt)
    have hstepVal : (stepValue prevVal (k + 1) vCur[k] st).Valid vCur (k + 1) activeUniv := by
      rcases hpre with ⟨rfl, hpb⟩ | ⟨p, rfl, hp1, hp2, hval⟩
      · exact stepValue_none_of_phaseBoundary hpb hkLt hvkPos hpost
      · exact stepValue_valid hval hkLt hvkPos hpost (fun q hq => by
          injection hq with hEq; subst hEq; exact ⟨hp1, hp2⟩)
    have hstepBin : (stepValue prevVal (k + 1) vCur[k] st).binOps ≤ (k + 1) * cfg.numBins := by
      have hle := stepValue_binOps_le prevVal (k + 1) vCur[k] st
      have hmul : k * cfg.numBins + cfg.numBins = (k + 1) * cfg.numBins := by
        rw [Nat.succ_mul]
      omega
    dsimp only [runCombinedBatch]
    split_ifs with htrig
    · refine ⟨Nat.succ_pos k, hkLt, by rw [← hrest], hstepVal, ?_, ?_⟩
      · have hvBpos : ∀ a ∈ rest ++ tailItems, 0 < a := by
          intro a ha
          rcases List.mem_append.1 ha with h1 | h2
          · rw [← hrest] at h1
            exact hvCur_pos a (List.mem_of_mem_drop h1)
          · exact htail_pos a h2
        exact (runSelectiveSorted_valid (cfg := cfg) hvBpos).1
      · have hvBpos : ∀ a ∈ rest ++ tailItems, 0 < a := by
          intro a ha
          rcases List.mem_append.1 ha with h1 | h2
          · rw [← hrest] at h1
            exact hvCur_pos a (List.mem_of_mem_drop h1)
          · exact htail_pos a h2
        have hbinB := (runSelectiveSorted_valid (cfg := cfg) hvBpos).2
        have hlenEq : k + 1 + (rest ++ tailItems).length = (vCur ++ tailItems).length := by
          have hlenRest : rest.length = vCur.length - (k + 1) := by
            rw [← hrest, List.length_drop]
          simp only [List.length_append]
          omega
        calc (stepValue prevVal (k + 1) vCur[k] st).binOps +
              (runSelectiveFrom none 0 (SelectiveState.init cfg) (rest ++ tailItems)).binOps
            ≤ (k + 1) * cfg.numBins + (rest ++ tailItems).length * cfg.numBins :=
              Nat.add_le_add hstepBin hbinB
          _ = (k + 1 + (rest ++ tailItems).length) * cfg.numBins := by
              simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          _ = (vCur ++ tailItems).length * cfg.numBins := by rw [hlenEq]
    · have hprev' : ∃ p, some vCur[k] = some p ∧ 0 < k + 1 ∧ vCur[k + 1 - 1]! = p ∧
          (stepValue prevVal (k + 1) vCur[k] st).Valid vCur (k + 1) activeUniv :=
        ⟨vCur[k], rfl, Nat.succ_pos k, getElem!_pos vCur k hkLt, hstepVal⟩
      exact ih (k + 1) (some vCur[k]) _ _ hkLt hrest (Or.inr hprev') hstepBin

private theorem runCombinedPhases_spec {cfg : BinConfig} {P1 P2 : ℚ} {P3 : ℕ} :
    ∀ (done todo : List IPSCDPhase) (activeUniv : Finset ℕ) (st : SelectiveState cfg)
      (ipscdWork : ℕ) (recentEffs : List ℚ),
      ValidIPSCDPlan (done ++ todo) →
      PhaseBoundaryValid (phasesFlatten done) (phasesFlatten done).length activeUniv st →
      st.binOps ≤ (phasesFlatten done).length * cfg.numBins →
      let res := runCombinedPhases cfg P1 P2 P3 (phasesFlatten (done ++ todo))
        st ipscdWork recentEffs todo
      res.binOps ≤ (phasesFlatten (done ++ todo)).length * cfg.numBins ∧
      res.ipscdWork ≤ ipscdWork + (todo.map (fun p => cfg.target / p.divisor)).sum ∧
      res.partWork ≤ 3 * cfg.target + cfg.numBins ∧
      match res with
      | .unsplit stFin _ vAll =>
        vAll = phasesFlatten (done ++ todo) ∧
        (0 < stFin.firstIdx cfg.target ↔ HasSubsetSum (vAll : Multiset ℕ) cfg.target) ∧
        SelectiveState.BacktrackValid vAll cfg.target vAll.length stFin.firstIdx
      | .split kSplit stA stB vA vB _ _ =>
        0 < kSplit ∧ kSplit ≤ (phasesFlatten (done ++ todo)).length ∧
        vA = (phasesFlatten (done ++ todo)).take kSplit ∧
        vB = (phasesFlatten (done ++ todo)).drop kSplit ∧
        (∀ y, 1 ≤ y → y ≤ cfg.target →
          (0 < stA.firstIdx y ↔ HasSubsetSum (vA : Multiset ℕ) y)) ∧
        (∀ y, 1 ≤ y → y ≤ cfg.target →
          (0 < stB.firstIdx y ↔ HasSubsetSum (vB : Multiset ℕ) y)) ∧
        SelectiveState.BacktrackValid vA cfg.target kSplit stA.firstIdx ∧
        SelectiveState.BacktrackValid vB cfg.target vB.length stB.firstIdx := by
  intro done todo
  induction todo generalizing done with
  | nil =>
    intro activeUniv st ipscdWork recentEffs _ hpb hbin
    simp only [List.append_nil, runCombinedPhases, CombinedOutcome.binOps,
      CombinedOutcome.ipscdWork, CombinedOutcome.partWork, List.map_nil, List.sum_nil, add_zero]
    refine ⟨hbin, le_rfl, Nat.zero_le _, trivial, ?_, hpb.backtrack⟩
    rw [hpb.firstIdx_pos_iff, List.take_length, target_mem_achievableSums_iff cfg.target_pos]
  | cons p rest ih =>
    intro activeUniv st ipscdWork recentEffs hplanAll hpb hbin
    have hpMem : p ∈ done ++ (p :: rest) := by simp
    have hpSpec := hplanAll.1 p hpMem
    have hpPos : 0 < p.divisor := hpSpec.1
    have hdoneDvd : ∀ a ∈ phasesFlatten done, p.divisor ∣ a := by
      intro a ha
      rw [mem_phasesFlatten_iff] at ha
      obtain ⟨q, hqDone, haq⟩ := ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqDone
      have hiAll : i < (done ++ p :: rest).length := by simp; omega
      have hjAll : done.length < (done ++ p :: rest).length := by simp
      have hdvd_pq : (done ++ p :: rest)[done.length].divisor ∣
          (done ++ p :: rest)[i].divisor := hplanAll.2 i done.length hiAll hjAll (by omega)
      simp only [List.getElem_append_right (le_rfl : done.length ≤ done.length),
        Nat.sub_self, List.getElem_cons_zero, List.getElem_append_left hi] at hdvd_pq
      exact dvd_trans hdvd_pq (hplanAll.1 done[i] (by simp [hqDone]) |>.2 a haq).2
    have hdonePos : ∀ a ∈ phasesFlatten done, 0 < a := by
      intro a ha
      rw [mem_phasesFlatten_iff] at ha
      obtain ⟨q, hqDone, haq⟩ := ha
      exact (hplanAll.1 q (by simp [hqDone]) |>.2 a haq).1
    let vCur := phasesFlatten done ++ p.batch
    have hvCur_pos : ∀ a ∈ vCur, 0 < a := by
      intro a ha
      rcases List.mem_append.1 ha with h1 | h2
      · exact hdonePos a h1
      · exact (hpSpec.2 a h2).1
    have hvCur_dvd : ∀ a ∈ vCur, p.divisor ∣ a := by
      intro a ha
      rcases List.mem_append.1 ha with h1 | h2
      · exact hdoneDvd a h1
      · exact (hpSpec.2 a h2).2
    have htail_pos : ∀ a ∈ phasesFlatten rest, 0 < a := by
      intro a ha
      rw [mem_phasesFlatten_iff] at ha
      obtain ⟨q, hqRest, haq⟩ := ha
      exact (hplanAll.1 q (by simp [hqRest]) |>.2 a haq).1
    have hdoneSub : achievableSums (phasesFlatten done) cfg.target ⊆
        (Finset.Icc 1 cfg.target).filter (p.divisor ∣ ·) :=
      achievableSums_subset_filter_dvd hdoneDvd
    have hvCurSub : achievableSums vCur cfg.target ⊆
        (Finset.Icc 1 cfg.target).filter (p.divisor ∣ ·) :=
      achievableSums_subset_filter_dvd hvCur_dvd
    let k := (phasesFlatten done).length
    have htake : vCur.take k = phasesFlatten done := by simp [vCur, k]
    have hdrop : vCur.drop k = p.batch := by simp [vCur, k]
    classical
    let stAsValid : SelectiveState cfg :=
      { st with recent := if k = 0 then [] else
          (achievableSums (vCur.take k) cfg.target \
            achievableSums (vCur.take (k - 1)) cfg.target).toList }
    have hstV : stAsValid.Valid vCur k activeUniv :=
      { univ_subset := hpb.univ_subset
        achieved_subset_univ := by
          rw [htake]; simpa only [List.take_length] using hpb.achieved_subset_univ
        steps_eq := hpb.steps_eq
        firstIdx_pos_iff := fun x => by
          rw [htake]; simpa only [List.take_length] using hpb.firstIdx_pos_iff x
        backtrack := backtrackValid_append_right hpb.backtrack
        bins_consistent := fun j => by
          rw [htake]; simpa only [List.take_length] using hpb.bins_consistent j
        uncomp_consistent := by
          rw [htake]; simpa only [List.take_length] using hpb.uncomp_consistent
        recent_nodup := by
          dsimp only [stAsValid]
          split_ifs
          · exact List.nodup_nil
          · exact Finset.nodup_toList _
        recent_mem := fun x => by
          dsimp only [stAsValid]
          split_ifs with hk0
          · simp [hk0]
          · simp [hk0] }
    have hrebEq : rebuildForDivisor cfg p.divisor st =
        rebuildForDivisor cfg p.divisor stAsValid := rfl
    have hreb := rebuildForDivisor_valid_general hstV hpPos
    rw [← hrebEq] at hreb
    have hpbReb : PhaseBoundaryValid vCur k
        ((Finset.Icc 1 cfg.target).filter (p.divisor ∣ ·))
        (rebuildForDivisor cfg p.divisor st) :=
      { univ_subset := Finset.filter_subset _ _
        achieved_subset_univ := by rw [htake]; exact hdoneSub
        steps_eq := hreb.1
        firstIdx_pos_iff := hreb.2.1
        backtrack := hreb.2.2.1
        bins_consistent := hreb.2.2.2.1
        uncomp_consistent := hreb.2.2.2.2 }
    have hrebBin : (rebuildForDivisor cfg p.divisor st).binOps ≤ k * cfg.numBins := hbin
    have hbatchSpec := runCombinedBatch_spec (cfg := cfg) (P1 := P1) (P2 := P2) (P3 := P3)
      hvCur_pos htail_pos hvCurSub p.batch k none (rebuildForDivisor cfg p.divisor st)
      recentEffs (by simp [vCur, k]) hdrop (Or.inl ⟨rfl, hpbReb⟩) hrebBin
    have hflatCur : phasesFlatten (done ++ [p]) = vCur := by
      rw [phasesFlatten_append, phasesFlatten_singleton]
    have hflatAll : phasesFlatten (done ++ p :: rest) = vCur ++ phasesFlatten rest := by
      rw [phasesFlatten_append, phasesFlatten_cons, List.append_assoc]
    dsimp only [runCombinedPhases]
    rw [hreb.1]
    cases hbatch : runCombinedBatch cfg P1 P2 P3 (phasesFlatten rest) none k
        (rebuildForDivisor cfg p.divisor st) recentEffs p.batch with
    | finished stNext recentEffs' =>
      rw [hbatch] at hbatchSpec
      obtain ⟨hpbNext, hbinNext⟩ := hbatchSpec
      have hplanNext : ValidIPSCDPlan ((done ++ [p]) ++ rest) := by
        simpa [List.append_assoc] using hplanAll
      rw [← hflatCur] at hpbNext hbinNext
      have hih := ih (done ++ [p]) ((Finset.Icc 1 cfg.target).filter (p.divisor ∣ ·))
        stNext (ipscdWork + cfg.target / p.divisor) recentEffs' hplanNext hpbNext hbinNext
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hih
      refine ⟨hih.1, ?_, hih.2.2.1, hih.2.2.2⟩
      simp only [List.map_cons, List.sum_cons]
      omega
    | triggered kSplit stA stB vB =>
      rw [hbatch] at hbatchSpec
      obtain ⟨hkPos, hkLe, hvB, hvalA, hvalB, hbinAB⟩ := hbatchSpec
      simp only [CombinedOutcome.binOps, CombinedOutcome.ipscdWork, CombinedOutcome.partWork,
        List.map_cons, List.sum_cons]
      rw [hflatAll]
      refine ⟨hbinAB, by omega, le_rfl, hkPos, by simp; omega, trivial, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.drop_append_of_le_length hkLe, hvB]
      · intro y hy1 hyT
        have htakeEq : vCur.take kSplit = (vCur ++ phasesFlatten rest).take kSplit := by
          rw [List.take_append_of_le_length hkLe]
        rw [← htakeEq, hvalA.firstIdx_pos_iff, mem_achievableSums_iff]
        exact ⟨fun h => h.2.2, fun h => ⟨hy1, hyT, h⟩⟩
      · intro y hy1 hyT
        rw [hvalB.firstIdx_pos_iff, List.take_length, mem_achievableSums_iff]
        exact ⟨fun h => h.2.2, fun h => ⟨hy1, hyT, h⟩⟩
      · have htakeEq : vCur.take kSplit = (vCur ++ phasesFlatten rest).take kSplit := by
          rw [List.take_append_of_le_length hkLe]
        rw [← htakeEq]
        exact backtrackValid_take hvalA.backtrack
      · exact hvalB.backtrack

private theorem buildIPSCDPhasesAux_ipscdCost_le (T sampleSize : ℕ) (limit : ℕ → ℕ) :
    ∀ (fuel : ℕ) (prevDiv : Option ℕ) (remaining : List ℕ),
      ((buildIPSCDPhasesAux sampleSize limit fuel prevDiv remaining).map
        (fun p => T / p.divisor)).sum ≤
      ((nontrivialPhaseDivisors
        (buildIPSCDPhasesAux sampleSize limit fuel prevDiv remaining)).map
        (fun d => T / d)).sum + T := by
  intro fuel
  induction fuel with
  | zero =>
    intro prevDiv remaining
    cases remaining <;> simp [buildIPSCDPhasesAux, nontrivialPhaseDivisors]
  | succ m ih =>
    intro prevDiv remaining
    cases remaining with
    | nil => simp [buildIPSCDPhasesAux, nontrivialPhaseDivisors]
    | cons r rs =>
      dsimp only [buildIPSCDPhasesAux]
      cases hsel : selectSignificantGcd ((r :: rs).eraseDups.take sampleSize) prevDiv limit with
      | none => simp [nontrivialPhaseDivisors]
      | some d =>
        dsimp only
        split_ifs with hne
        · simp [nontrivialPhaseDivisors]
        · obtain ⟨_, hd1, _⟩ := selectSignificantGcd_spec hsel
          have htail := ih (some d) ((r :: rs).filter (fun a => !decide (d ∣ a)))
          have hmap : nontrivialPhaseDivisors
              (⟨d, (r :: rs).filter (fun a => decide (d ∣ a))⟩ ::
                buildIPSCDPhasesAux sampleSize limit m (some d)
                  ((r :: rs).filter (fun a => !decide (d ∣ a)))) =
              d :: nontrivialPhaseDivisors
                (buildIPSCDPhasesAux sampleSize limit m (some d)
                  ((r :: rs).filter (fun a => !decide (d ∣ a)))) := by
            simp [nontrivialPhaseDivisors,
              show decide (2 ≤ d) = true from decide_eq_true (by omega)]
          rw [List.map_cons, List.sum_cons, hmap, List.map_cons, List.sum_cons]
          dsimp only
          omega

private theorem map_sum_eq_fin_sum (T : ℕ) (ds : List ℕ) :
    (ds.map (fun d => T / d)).sum = ∑ i : Fin ds.length, T / ds[i.val] := by
  induction ds with
  | nil => simp
  | cons d rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    rw [Fin.sum_univ_succ]
    simp

private theorem runCombinedExec_spec {cfg : BinConfig} {v : List ℕ}
    (hv : ∀ a ∈ v, 0 < a) (sampleSize : ℕ) (limit : ℕ → ℕ) (P1 P2 : ℚ) (P3 : ℕ) :
    (phasesFlatten (buildIPSCDPhases v sampleSize limit)).Perm v ∧
      let res := runCombinedExec cfg v sampleSize limit P1 P2 P3
      res.binOps ≤ (phasesFlatten (buildIPSCDPhases v sampleSize limit)).length * cfg.numBins ∧
      res.ipscdWork ≤ 0 +
        ((buildIPSCDPhases v sampleSize limit).map (fun p => cfg.target / p.divisor)).sum ∧
      res.partWork ≤ 3 * cfg.target + cfg.numBins ∧
      match res with
      | .unsplit stFin _ vAll =>
        vAll = phasesFlatten (buildIPSCDPhases v sampleSize limit) ∧
        (0 < stFin.firstIdx cfg.target ↔ HasSubsetSum (vAll : Multiset ℕ) cfg.target) ∧
        SelectiveState.BacktrackValid vAll cfg.target vAll.length stFin.firstIdx
      | .split kSplit stA stB vA vB _ _ =>
        0 < kSplit ∧ kSplit ≤ (phasesFlatten (buildIPSCDPhases v sampleSize limit)).length ∧
        vA = (phasesFlatten (buildIPSCDPhases v sampleSize limit)).take kSplit ∧
        vB = (phasesFlatten (buildIPSCDPhases v sampleSize limit)).drop kSplit ∧
        (∀ y, 1 ≤ y → y ≤ cfg.target →
          (0 < stA.firstIdx y ↔ HasSubsetSum (vA : Multiset ℕ) y)) ∧
        (∀ y, 1 ≤ y → y ≤ cfg.target →
          (0 < stB.firstIdx y ↔ HasSubsetSum (vB : Multiset ℕ) y)) ∧
        SelectiveState.BacktrackValid vA cfg.target kSplit stA.firstIdx ∧
        SelectiveState.BacktrackValid vB cfg.target vB.length stB.firstIdx := by
  obtain ⟨hplan, hperm⟩ := buildIPSCDPhases_valid_and_perm hv sampleSize limit
  have hinitValid := SelectiveState.valid_init cfg ([] : List ℕ)
  have hinitPB : PhaseBoundaryValid (phasesFlatten []) (phasesFlatten []).length
      (Finset.Icc 1 cfg.target) (SelectiveState.init cfg) :=
    { univ_subset := hinitValid.univ_subset
      achieved_subset_univ := hinitValid.achieved_subset_univ
      steps_eq := hinitValid.steps_eq
      firstIdx_pos_iff := hinitValid.firstIdx_pos_iff
      backtrack := hinitValid.backtrack
      bins_consistent := hinitValid.bins_consistent
      uncomp_consistent := hinitValid.uncomp_consistent }
  have hspec := runCombinedPhases_spec (cfg := cfg) (P1 := P1) (P2 := P2) (P3 := P3)
    [] (buildIPSCDPhases v sampleSize limit) (Finset.Icc 1 cfg.target)
    (SelectiveState.init cfg) 0 [] (by simpa using hplan) hinitPB
    (by simp [SelectiveState.init_binOps])
  simp only [List.nil_append] at hspec
  exact ⟨hperm, hspec⟩

/-- **Unified combined solver instrumentation bounds** (`main.tex:41,145,152,154`):
for any positive input list `v` and positive `limit` (`paperDivisorLimit`), `runCombinedExec`
satisfies `binOps ≤ n * g`, `ipscdWork ≤ 2 * T`, and `partWork ≤ 3 * T + g`. -/
theorem runCombinedExec_bounds {cfg : BinConfig} {v : List ℕ}
    (hv : ∀ a ∈ v, 0 < a) (sampleSize : ℕ) {limit : ℕ → ℕ}
    (hlim : ∀ d, 0 < limit d) (P1 P2 : ℚ) (P3 : ℕ) :
    let res := runCombinedExec cfg v sampleSize limit P1 P2 P3
    res.binOps ≤ v.length * cfg.numBins ∧
    res.ipscdWork ≤ 2 * cfg.target ∧
    res.partWork ≤ 3 * cfg.target + cfg.numBins := by
  obtain ⟨hperm, hbin, hipscd, hpart, _⟩ :=
    runCombinedExec_spec (cfg := cfg) hv sampleSize limit P1 P2 P3
  rw [hperm.length_eq] at hbin
  refine ⟨hbin, ?_, hpart⟩
  have hcost := buildIPSCDPhasesAux_ipscdCost_le cfg.target sampleSize limit v.length none
    (v.mergeSort (fun a b => decide (a ≤ b)))
  obtain ⟨hchain, hge2⟩ := buildIPSCDPhases_strictDivisorChain v sampleSize hlim
  have hgeo := ipscd_geometric_cost_bound_nat hchain hge2 cfg.target_pos
  rw [← map_sum_eq_fin_sum cfg.target] at hgeo
  change ((buildIPSCDPhases v sampleSize limit).map (fun p => cfg.target / p.divisor)).sum ≤
    ((nontrivialPhaseDivisors (buildIPSCDPhases v sampleSize limit)).map
      (fun d => cfg.target / d)).sum + cfg.target at hcost
  dsimp only [runCombinedExec] at *
  omega

/-- **Unified combined online solver decision correctness** (`main.tex:41,145,152`):
`runCombined` decides `HasSubsetSum (v : Multiset ℕ) cfg.target` regardless of which IPSCD phases
are discovered or whether dynamic partitioning fires mid-run. -/
theorem runCombined_decides_subsetSum {cfg : BinConfig} {v : List ℕ}
    (hv : ∀ a ∈ v, 0 < a) (sampleSize : ℕ) (limit : ℕ → ℕ)
    (P1 P2 : ℚ) (P3 : ℕ) :
    runCombined cfg v sampleSize limit P1 P2 P3 = true ↔
      HasSubsetSum (v : Multiset ℕ) cfg.target := by
  obtain ⟨hperm, _, _, _, hresSpec⟩ :=
    runCombinedExec_spec (cfg := cfg) hv sampleSize limit P1 P2 P3
  unfold runCombined
  rw [← hasSubsetSum_perm_iff hperm]
  cases hres : runCombinedExec cfg v sampleSize limit P1 P2 P3 with
  | unsplit stFin _ vAll =>
    rw [hres] at hresSpec
    obtain ⟨hvAll, hdec, _⟩ := hresSpec
    rw [hvAll] at hdec
    simpa using hdec
  | split kSplit stA stB vA vB _ _ =>
    rw [hres] at hresSpec
    obtain ⟨_, _, hvA, hvB, hA, hB, _, _⟩ := hresSpec
    have hvSplit : vA ++ vB = phasesFlatten (buildIPSCDPhases v sampleSize limit) := by
      rw [hvA, hvB, List.take_append_drop]
    rw [← hvSplit, hasSubsetSum_append_iff, checkPartitionedMatch_eq_true_iff]
    rw [hA cfg.target cfg.target_pos le_rfl, hB cfg.target cfg.target_pos le_rfl]
    constructor
    · rintro (h1 | h2 | ⟨x, hxT, hx1, hBx, hAx⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨x, hx1, hxT, (hB x hx1 (le_of_lt hxT)).1 hBx,
          (hA (cfg.target - x) (by omega) (by omega)).1 hAx⟩)
    · rintro (h1 | h2 | ⟨x, hx1, hxT, hBx, hAx⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨x, hxT, hx1, (hB x hx1 (le_of_lt hxT)).2 hBx,
          (hA (cfg.target - x) (by omega) (by omega)).2 hAx⟩)

/-- **Unified combined online solver witness-recovery correctness** (`main.tex:41,145,152`):
`solveCombined` returns `some sol` iff `HasSubsetSum (v : Multiset ℕ) cfg.target`, and every
returned `sol` is a genuine sub-multiset of `v` summing to `cfg.target`. -/
theorem solveCombined_sound_and_complete {cfg : BinConfig} {v : List ℕ}
    (hv : ∀ a ∈ v, 0 < a) (sampleSize : ℕ) (limit : ℕ → ℕ)
    (P1 P2 : ℚ) (P3 : ℕ) :
    ((solveCombined cfg v sampleSize limit P1 P2 P3).isSome ↔
      HasSubsetSum (v : Multiset ℕ) cfg.target) ∧
      ∀ sol, solveCombined cfg v sampleSize limit P1 P2 P3 = some sol →
        (sol : Multiset ℕ) ≤ (v : Multiset ℕ) ∧ sol.sum = cfg.target := by
  obtain ⟨hperm, _, _, _, hresSpec⟩ :=
    runCombinedExec_spec (cfg := cfg) hv sampleSize limit P1 P2 P3
  cases hres : runCombinedExec cfg v sampleSize limit P1 P2 P3 with
  | unsplit stFin ipw vAll =>
    rw [hres] at hresSpec
    obtain ⟨hvAll, hdec, hbt⟩ := hresSpec
    have hsolEq : solveCombined cfg v sampleSize limit P1 P2 P3 =
        if 0 < stFin.firstIdx cfg.target then
          some (backtrack vAll stFin.firstIdx vAll.length cfg.target)
        else none := by simp [solveCombined, hres]
    rw [hsolEq]
    constructor
    · rw [← hasSubsetSum_perm_iff hperm, ← hvAll, ← hdec]
      split_ifs <;> simp_all
    · intro sol hsol
      split_ifs at hsol with hpos
      injection hsol with hEq; subst hEq
      obtain ⟨hsub, hsum⟩ := backtrack_sound hbt hpos
      rw [List.take_length] at hsub
      rw [hvAll] at hsub hsum ⊢
      exact ⟨Multiset.coe_le.2 (hsub.subperm.trans hperm.subperm), hsum⟩
  | split kSplit stA stB vA vB ipw pw =>
    rw [hres] at hresSpec
    obtain ⟨_, hkLe, hvA, hvB, hA, hB, hbtA, hbtB⟩ := hresSpec
    have hvSplit : vA ++ vB = phasesFlatten (buildIPSCDPhases v sampleSize limit) := by
      rw [hvA, hvB, List.take_append_drop]
    have hsolEq : solveCombined cfg v sampleSize limit P1 P2 P3 =
        if 0 < stA.firstIdx cfg.target then
          some (backtrack vA stA.firstIdx kSplit cfg.target)
        else if 0 < stB.firstIdx cfg.target then
          some (backtrack vB stB.firstIdx vB.length cfg.target)
        else
          match (List.range cfg.target).find?
              (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧
                0 < stA.firstIdx (cfg.target - x))) with
          | some x =>
            some (backtrack vA stA.firstIdx kSplit (cfg.target - x) ++
                  backtrack vB stB.firstIdx vB.length x)
          | none => none := by simp [solveCombined, hres]
    rw [hsolEq]
    constructor
    · rw [← hasSubsetSum_perm_iff hperm, ← hvSplit, hasSubsetSum_append_iff,
        ← hA cfg.target cfg.target_pos le_rfl, ← hB cfg.target cfg.target_pos le_rfl]
      split_ifs with h1 h2
      · simp only [Option.isSome_some, true_iff]; exact Or.inl h1
      · simp only [Option.isSome_some, true_iff]; exact Or.inr (Or.inl h2)
      · cases hfind : (List.range cfg.target).find?
            (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧
              0 < stA.firstIdx (cfg.target - x))) with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or, not_exists, not_and]
          refine ⟨h1, h2, fun x hx1 hxT hBx hAx => ?_⟩
          exact List.find?_eq_none.1 hfind x (List.mem_range.2 hxT)
            (decide_eq_true ⟨hx1, (hB x hx1 (le_of_lt hxT)).2 hBx,
              (hA (cfg.target - x) (by omega) (by omega)).2 hAx⟩)
        | some x =>
          have hxT : x < cfg.target := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
          have hpred := List.find?_some hfind
          simp only [decide_eq_true_eq] at hpred
          simp only [Option.isSome_some, true_iff]
          exact Or.inr (Or.inr ⟨x, hpred.1, hxT, (hB x hpred.1 (le_of_lt hxT)).1 hpred.2.1,
            (hA (cfg.target - x) (by omega) (by omega)).1 hpred.2.2⟩)
    · intro sol hsol
      split_ifs at hsol with h1 h2
      · injection hsol with hEq; subst hEq
        obtain ⟨hsub, hsum⟩ := backtrack_sound hbtA h1
        have htakeSub : vA.take kSplit <+ vA := List.take_sublist _ _
        exact ⟨Multiset.coe_le.2
          (((hsub.trans htakeSub).subperm.trans (List.sublist_append_left vA vB).subperm).trans
            (by rw [hvSplit]; exact hperm.subperm)), hsum⟩
      · injection hsol with hEq; subst hEq
        obtain ⟨hsub, hsum⟩ := backtrack_sound hbtB h2
        rw [List.take_length] at hsub
        exact ⟨Multiset.coe_le.2
          ((hsub.subperm.trans (List.sublist_append_right vA vB).subperm).trans
            (by rw [hvSplit]; exact hperm.subperm)), hsum⟩
      · cases hfind : (List.range cfg.target).find?
            (fun x => decide (1 ≤ x ∧ 0 < stB.firstIdx x ∧
              0 < stA.firstIdx (cfg.target - x))) with
        | none => rw [hfind] at hsol; simp at hsol
        | some x =>
          rw [hfind] at hsol; injection hsol with hEq; subst hEq
          have hxT : x < cfg.target := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
          have hpred := List.find?_some hfind
          simp only [decide_eq_true_eq] at hpred
          obtain ⟨hsubA, hsumA⟩ := backtrack_sound hbtA hpred.2.2
          obtain ⟨hsubB, hsumB⟩ := backtrack_sound hbtB hpred.2.1
          have hsubA' : backtrack vA stA.firstIdx kSplit (cfg.target - x) <+ vA :=
            hsubA.trans (List.take_sublist _ _)
          rw [List.take_length] at hsubB
          exact ⟨Multiset.coe_le.2
            (((hsubA'.append hsubB).subperm).trans (by rw [hvSplit]; exact hperm.subperm)),
            by rw [List.sum_append, hsumA, hsumB]; omega⟩

end Papers.arxiv_2409_11076
