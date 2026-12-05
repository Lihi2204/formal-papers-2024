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

public import Papers.arxiv_2407_17635.RMSConstruct

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Verification of Fleet-Level RMS Construction (`arXiv:2407.17635v1`)

End-to-end verification of Algorithm 2 (`\label{alg.RMS}`, `Papers.arxiv_2407_17635.rmsConstruct`
in
`Papers.arxiv_2407_17635.RMSConstruct`) on the 3-station, heterogeneous 2-vehicle benchmark
instance `Papers.arxiv_2407_17635.sampleInstance` (`Fin 3`, `Fin 2`):

1. For every choice of tuning parameters `theta, mu`, RCL thresholds `eps`, and tie-breaking stream
   `choices`, `rmsConstruct sampleInstance theta mu eps choices` is globally
   `SSBRPSolution.IsFeasible`.
2. For `(θ, μ) = (1, 1)` and greedy RCL threshold `eps = fun _ _ ↦ 1`, `rmsConstruct` eliminates all
   station operative imbalances and removes all damaged bikes across both enumerations `[0, 1]` and
   `[1, 0]` of `Fin 2`, strictly beating the zero-movement `trivial` baseline
   (`weightedObjective < 1`, `rmsConstruct_sampleInstance_isFeasible`).

## Main declarations

- `Papers.arxiv_2407_17635.rmsConstruct_sampleInstance_isFeasible`.

## Source correspondence

Corresponds to `MIC2024-JMD.tex` (`arXiv:2407.17635v1`),
Section `\label{sec:Randomized_Multi-Start_Algorithm}`, Algorithm `\label{alg.RMS}`:
concrete intended-domain feasibility and strict objective improvement witness for Phase I route and
loading construction.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17635

section SampleRMSVerification

private structure ObsState where
  veh : Fin 2
  cur : Option (Fin 3)
  imb0 : ℤ
  imb1 : ℤ
  imb2 : ℤ
  dam0 : ℕ
  dam1 : ℕ
  dam2 : ℕ
  dep : ℕ
  vOp : ℕ
  vDm : ℕ
  tm : ℕ
  mf : ℕ
deriving DecidableEq

private def obsTt : Option (Fin 3) → Option (Fin 3) → ℕ
  | none, none => 0
  | none, some ⟨0, _⟩ => 3
  | none, some ⟨1, _⟩ => 4
  | none, some ⟨2, _⟩ => 5
  | some ⟨0, _⟩, none => 3
  | some ⟨0, _⟩, some ⟨0, _⟩ => 0
  | some ⟨0, _⟩, some ⟨1, _⟩ => 2
  | some ⟨0, _⟩, some ⟨2, _⟩ => 4
  | some ⟨1, _⟩, none => 4
  | some ⟨1, _⟩, some ⟨0, _⟩ => 3
  | some ⟨1, _⟩, some ⟨1, _⟩ => 0
  | some ⟨1, _⟩, some ⟨2, _⟩ => 3
  | some ⟨2, _⟩, none => 5
  | some ⟨2, _⟩, some ⟨0, _⟩ => 4
  | some ⟨2, _⟩, some ⟨1, _⟩ => 2
  | some ⟨2, _⟩, some ⟨2, _⟩ => 0

private def obsImb (o : ObsState) : Fin 3 → ℤ
  | ⟨0, _⟩ => o.imb0
  | ⟨1, _⟩ => o.imb1
  | ⟨2, _⟩ => o.imb2

private def obsDam (o : ObsState) : Fin 3 → ℕ
  | ⟨0, _⟩ => o.dam0
  | ⟨1, _⟩ => o.dam1
  | ⟨2, _⟩ => o.dam2

private def obsCap : Fin 2 → ℕ
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 3

private def obsMoveOper (o : ObsState) (v : Fin 3) : ℕ :=
  let d := obsImb o v
  if 0 ≤ d then min (obsCap o.veh - o.vOp - o.vDm) d.toNat
  else min (o.vOp + min o.dep o.mf) (-d).toNat

private def obsMoveDam (o : ObsState) (v : Fin 3) : ℕ :=
  let d := obsImb o v
  let beta := obsMoveOper o v
  if 0 ≤ d then min (obsCap o.veh - o.vOp - o.vDm - beta) (obsDam o v)
  else min (obsCap o.veh - o.vOp - o.vDm + min o.vOp beta) (obsDam o v)

private def obsIsCand (o : ObsState) : Option (Fin 3) → Bool
  | none => decide (o.cur ≠ none ∧ 0 < o.vDm)
  | some v =>
    decide (some v ≠ o.cur ∧ (obsImb o v ≠ 0 ∨ 0 < obsDam o v) ∧
      o.tm + obsTt o.cur (some v) + obsTt (some v) none ≤ 20 ∧
      0 < obsMoveOper o v + obsMoveDam o v)

private def obsRatioNum (o : ObsState) : Option (Fin 3) → ℕ
  | none => o.vDm
  | some v => obsMoveDam o v + obsMoveOper o v

private def obsIsMax (o : ObsState) (u : Option (Fin 3)) : Bool :=
  obsIsCand o u &&
  ([none, some 0, some 1, some 2].all fun w ↦
    !obsIsCand o w || obsRatioNum o w * obsTt o.cur u ≤ obsRatioNum o u * obsTt o.cur w)

private def obsStepDepot (o : ObsState) : ObsState :=
  { o with cur := none, vDm := 0, tm := o.tm + obsTt o.cur none, mf := obsCap o.veh - o.vOp }

private def obsStepStation (o : ObsState) (v : Fin 3) : ObsState :=
  let beta := obsMoveOper o v
  let alpha := obsMoveDam o v
  let d := obsImb o v
  let extra := if 0 ≤ d then 0 else beta - o.vOp
  let newOp := if 0 ≤ d then o.vOp + beta else o.vOp - min o.vOp beta
  let newDm := o.vDm + alpha
  let newMf := if 0 ≤ d then min o.mf (obsCap o.veh - newOp - newDm)
    else min (o.mf - extra) (obsCap o.veh - newOp - newDm)
  { o with
    cur := some v
    imb0 := if v = 0 then (if 0 ≤ d then d - beta else d + beta) else o.imb0
    imb1 := if v = 1 then (if 0 ≤ d then d - beta else d + beta) else o.imb1
    imb2 := if v = 2 then (if 0 ≤ d then d - beta else d + beta) else o.imb2
    dam0 := if v = 0 then o.dam0 - alpha else o.dam0
    dam1 := if v = 1 then o.dam1 - alpha else o.dam1
    dam2 := if v = 2 then o.dam2 - alpha else o.dam2
    dep := o.dep - extra
    vOp := newOp
    vDm := newDm
    tm := o.tm + obsTt o.cur (some v)
    mf := newMf }

private def obsStep (o : ObsState) (u : Option (Fin 3)) : ObsState :=
  match u with
  | none => obsStepDepot o
  | some v => obsStepStation o v

private inductive ObsTree
  | leaf (fin : ObsState)
  | step (u : Option (Fin 3)) (next : ObsTree)
  | branch01 (t0 t1 : ObsTree)

private def obsTreeValid : ObsState → ObsTree → Bool
  | o, .leaf fin => !([none, some 0, some 1, some 2].any (obsIsCand o)) && decide (o = fin)
  | o, .step u t =>
      ([none, some 0, some 1, some 2].filter (obsIsMax o) == [u]) &&
      obsTreeValid (obsStep o u) t
  | o, .branch01 t0 t1 =>
      ([none, some 0, some 1, some 2].filter (obsIsMax o) == [some 0, some 1]) &&
      obsTreeValid (obsStep o (some 0)) t0 &&
      obsTreeValid (obsStep o (some 1)) t1

private def obsOfTrace : ObsState → List (Option (Fin 3)) → ObsTree
  | o, [] => .leaf o
  | o, u :: rest => .step u (obsOfTrace (obsStep o u) rest)

private def obsTreeAll (P : ObsState → Prop) : ObsTree → Prop
  | .leaf fin => P fin
  | .step _ t => obsTreeAll P t
  | .branch01 t0 t1 => obsTreeAll P t0 ∧ obsTreeAll P t1

private structure ObsMatches (o : ObsState) (s : RMSState sampleInstance) : Prop where
  veh : s.vehicle = o.veh
  cur : s.currentNode = o.cur
  imb : ∀ v, s.remImbalance v = obsImb o v
  dam : ∀ v, s.remDamaged v = obsDam o v
  dep : s.remDepotOper = o.dep
  vOp : s.vehOper = o.vOp
  vDm : s.vehDam = o.vDm
  tm : s.elapsedTime = (o.tm : ℝ)
  mf : s.minFreeSinceDepot = o.mf

private lemma obsTt_eq (u w : Option (Fin 3)) :
    sampleInstance.travelTime u w = (obsTt u w : ℝ) := by
  rcases u with _ | u <;> rcases w with _ | w
  · simp [obsTt]
  · fin_cases w <;> simp [obsTt]
  · fin_cases u <;> simp [obsTt]
  · fin_cases u <;> fin_cases w <;> simp [obsTt]

private lemma obsCap_eq (l : Fin 2) : sampleInstance.vehicleCap l = obsCap l := by
  fin_cases l <;> simp [obsCap]

private lemma obsMatches_moveOper {o : ObsState} {s : RMSState sampleInstance} (hm : ObsMatches o s)
    (v : Fin 3) : s.moveOper v = obsMoveOper o v := by
  rw [RMSState.moveOper_def, obsMoveOper, hm.imb, hm.veh, obsCap_eq, hm.vOp, hm.vDm, hm.dep, hm.mf]

private lemma obsMatches_moveDam {o : ObsState} {s : RMSState sampleInstance} (hm : ObsMatches o s)
    (v : Fin 3) : s.moveDam v = obsMoveDam o v := by
  rw [RMSState.moveDam_def, obsMoveDam, obsMatches_moveOper hm, hm.imb, hm.veh, obsCap_eq,
    hm.vOp, hm.vDm, hm.dam]

private lemma obsMatches_stepDepot {o : ObsState} {s : RMSState sampleInstance}
    (hm : ObsMatches o s) :
    ObsMatches (obsStepDepot o) s.stepDepot where
  veh := by rw [RMSState.stepDepot_def]; exact hm.veh
  cur := by rw [RMSState.stepDepot_def]; rfl
  imb := by rw [RMSState.stepDepot_def]; exact hm.imb
  dam := by rw [RMSState.stepDepot_def]; exact hm.dam
  dep := by rw [RMSState.stepDepot_def]; exact hm.dep
  vOp := by rw [RMSState.stepDepot_def]; exact hm.vOp
  vDm := by rw [RMSState.stepDepot_def]; rfl
  tm := by rw [RMSState.stepDepot_def]; simp [obsStepDepot, hm.tm, hm.cur, obsTt_eq]
  mf := by rw [RMSState.stepDepot_def]; simp [obsStepDepot, hm.veh, obsCap_eq, hm.vOp]

private lemma obsImb_stepStation (o : ObsState) (v w : Fin 3) :
    obsImb (obsStepStation o v) w =
      if w = v then
        if 0 ≤ obsImb o v then obsImb o v - obsMoveOper o v else obsImb o v + obsMoveOper o v
      else obsImb o w := by
  fin_cases v <;> fin_cases w <;> rfl

private lemma obsDam_stepStation (o : ObsState) (v w : Fin 3) :
    obsDam (obsStepStation o v) w =
      if w = v then obsDam o v - obsMoveDam o v else obsDam o w := by
  fin_cases v <;> fin_cases w <;> rfl

private lemma obsMatches_stepStation {o : ObsState} {s : RMSState sampleInstance}
    (hm : ObsMatches o s) (v : Fin 3) :
    ObsMatches (obsStepStation o v) (s.stepStation v) where
  veh := by simp [obsStepStation, hm.veh]
  cur := by simp [obsStepStation]
  imb := fun w ↦ by
    simp only [RMSState.stepStation_remImbalance, obsImb_stepStation, hm.imb,
      obsMatches_moveOper hm]
  dam := fun w ↦ by
    simp only [RMSState.stepStation_remDamaged, obsDam_stepStation, hm.dam,
      obsMatches_moveDam hm]
  dep := by simp [obsStepStation, obsMatches_moveOper hm, hm.imb, hm.vOp, hm.dep]
  vOp := by simp [obsStepStation, obsMatches_moveOper hm, hm.imb, hm.vOp]
  vDm := by simp [obsStepStation, obsMatches_moveDam hm, hm.vDm]
  tm := by simp [obsStepStation, hm.tm, hm.cur, obsTt_eq]
  mf := by
    simp only [RMSState.stepStation_minFreeSinceDepot, obsStepStation, obsMatches_moveOper hm,
      obsMatches_moveDam hm, hm.imb, hm.veh, obsCap_eq, hm.vOp, hm.vDm, hm.mf]
    split_ifs <;> rfl

private lemma mem_filtered_iff_obsIsCand {o : ObsState} {s : RMSState sampleInstance}
    (hm : ObsMatches o s) (u : Option (Fin 3)) :
    u ∈ s.filteredCandidates ↔ obsIsCand o u = true := by
  rw [RMSState.mem_filteredCandidates_iff, RMSState.mem_rawCandidates_iff]
  cases u with
  | none =>
    simp [obsIsCand, hm.cur, hm.vDm]
  | some v =>
    dsimp only
    rw [RMSState.mem_rawStationCandidates_iff, RMSState.mem_remDeficitStations_iff,
      RMSState.mem_remSurplusStations_iff, RMSState.mem_remDamagedStations_iff]
    have htm : s.elapsedTime + sampleInstance.travelTime s.currentNode (some v) +
        sampleInstance.travelTime (some v) none ≤ sampleInstance.maxTime ↔
        o.tm + obsTt o.cur (some v) + obsTt (some v) none ≤ 20 := by
      rw [hm.tm, hm.cur, obsTt_eq, obsTt_eq, sampleInstance_maxTime]
      norm_cast
    rw [htm]
    simp only [hm.cur, hm.imb, hm.dam, obsMatches_moveOper hm, obsMatches_moveDam hm,
      obsIsCand, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hne, hclass, ht⟩, hpos⟩
      refine ⟨hne, ?_, ht, hpos⟩
      rcases hclass with hd | hd | hd
      · exact Or.inl (ne_of_lt hd)
      · exact Or.inl (ne_of_gt hd)
      · exact Or.inr hd
    · rintro ⟨hne, hclass, ht, hpos⟩
      refine ⟨⟨hne, ?_, ht⟩, hpos⟩
      rcases hclass with hne0 | hd
      · rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr (Or.inl hgt)
      · exact Or.inr (Or.inr hd)

private lemma obsRatio_eq {o : ObsState} {s : RMSState sampleInstance} (hm : ObsMatches o s)
    {u : Option (Fin 3)} :
    s.ratio 1 1 u = (obsRatioNum o u : ℝ) / (obsTt o.cur u : ℝ) := by
  cases u with
  | none =>
    rw [RMSState.ratio_none_def, hm.vDm, hm.cur, obsTt_eq, obsRatioNum, mul_one]
  | some v =>
    rw [RMSState.ratio_some_def, Real.rpow_one, obsMatches_moveDam hm, obsMatches_moveOper hm,
      hm.cur, obsTt_eq, obsRatioNum, sampleInstance_stationWeight, mul_one]

private lemma obsCand_ne_cur {o : ObsState} {u : Option (Fin 3)} (hc : obsIsCand o u = true) :
    o.cur ≠ u := by
  cases u with
  | none => simp only [obsIsCand, decide_eq_true_eq] at hc; exact hc.1
  | some v => simp only [obsIsCand, decide_eq_true_eq] at hc; exact hc.1.symm

private lemma obsCand_tt_pos {o : ObsState} {u : Option (Fin 3)} (hc : obsIsCand o u = true) :
    0 < (obsTt o.cur u : ℝ) := by
  rw [← obsTt_eq]
  exact sampleInstance_travelTime_pos (obsCand_ne_cur hc)

private lemma selectNextCandidate_mem_of_obsMax {o : ObsState} {s : RMSState sampleInstance}
    (hm : ObsMatches o s) (hne : s.filteredCandidates.Nonempty) :
    obsIsMax o (s.selectNextCandidate 1 1 1 none hne) = true := by
  have hrcl_ne : (s.rclCandidates 1 1 1 hne).Nonempty :=
    RMSState.rclCandidates_nonempty_of_filtered_nonempty sampleInstance_isWellPosed
      (fun _ _ h ↦ sampleInstance_travelTime_pos h) one_pos le_rfl hne
  have hsel := (s.selectNextCandidate_mem_rclCandidates 1 1 1 none hne hrcl_ne).1
  rw [RMSState.mem_rclCandidates_iff, one_mul] at hsel
  have hmax_le : s.maxRatio 1 1 hne ≤ s.ratio 1 1 (s.selectNextCandidate 1 1 1 none hne) :=
    hsel.2.1
  set u := s.selectNextCandidate 1 1 1 none hne
  have hcu : obsIsCand o u = true := (mem_filtered_iff_obsIsCand hm u).mp hsel.1
  simp only [obsIsMax, Bool.and_eq_true, hcu, true_and, List.all_eq_true]
  intro w _
  by_cases hcw : obsIsCand o w = true
  · simp only [hcw, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    have hw_mem : w ∈ s.filteredCandidates := (mem_filtered_iff_obsIsCand hm w).mpr hcw
    have hw_le : s.ratio 1 1 w ≤ s.maxRatio 1 1 hne := by
      rw [RMSState.maxRatio_def]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw_mem)
    have hwu : s.ratio 1 1 w ≤ s.ratio 1 1 u := le_trans hw_le hmax_le
    rw [obsRatio_eq hm, obsRatio_eq hm,
      div_le_div_iff₀ (obsCand_tt_pos hcw) (obsCand_tt_pos hcu)] at hwu
    exact_mod_cast hwu
  · simp [hcw]

private lemma filtered_empty_of_all_false {o : ObsState} {s : RMSState sampleInstance}
    (hm : ObsMatches o s) (hf : ([none, some 0, some 1, some 2].any (obsIsCand o)) = false) :
    s.filteredCandidates = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_filtered_iff_obsIsCand hm] at hu
  have hmem : u ∈ [none, some (0 : Fin 3), some 1, some 2] := by
    rcases u with _ | u
    · simp
    · fin_cases u <;> simp
  have hall := List.any_eq_false.mp hf u hmem
  simp [hu] at hall

private lemma obsTreeValid_eval : ∀ (t : ObsTree) {o : ObsState} {st : ℕ}
    {s : RMSState sampleInstance} {P : ObsState → Prop},
    obsTreeValid o t = true → ObsMatches o s → obsTreeAll P t →
    ∃ fin : ObsState,
      ObsMatches fin (RMSState.rmsVehicleLoop 1 1 (fun _ ↦ 1) (fun _ ↦ none) st s) ∧ P fin
  | .leaf fin, o, st, s, P, hval, hm, hP => by
    simp only [obsTreeValid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hval
    rcases hval with ⟨hdone, rfl⟩
    refine ⟨o, ?_, hP⟩
    rw [RMSState.rmsVehicleLoop_of_eq_empty 1 1 (fun _ ↦ 1) (fun _ ↦ none) st
      (filtered_empty_of_all_false hm hdone)]
    exact hm
  | .step u t, o, st, s, P, hval, hm, hP => by
    simp only [obsTreeValid, Bool.and_eq_true, beq_iff_eq] at hval
    rcases hval with ⟨hfilt, ht⟩
    have hu_max : obsIsMax o u = true := by
      have hm_u : u ∈ [none, some (0 : Fin 3), some 1, some 2].filter (obsIsMax o) := by
        rw [hfilt]; simp
      exact (List.mem_filter.mp hm_u).2
    have hu_cand : obsIsCand o u = true := (Bool.and_eq_true _ _ |>.mp hu_max).1
    have hne : s.filteredCandidates.Nonempty := ⟨u, (mem_filtered_iff_obsIsCand hm u).mpr hu_cand⟩
    have hsel_max := selectNextCandidate_mem_of_obsMax hm hne
    have hsel_mem : s.selectNextCandidate 1 1 1 none hne ∈
        [none, some (0 : Fin 3), some 1, some 2].filter (obsIsMax o) := by
      refine List.mem_filter.mpr ⟨?_, hsel_max⟩
      rcases s.selectNextCandidate 1 1 1 none hne with _ | v
      · simp
      · fin_cases v <;> simp
    rw [hfilt, List.mem_singleton] at hsel_mem
    rw [RMSState.rmsVehicleLoop_of_nonempty 1 1 (fun _ ↦ 1) (fun _ ↦ none) st hne]
    split
    · rename_i hs1
      rw [hs1] at hsel_mem
      subst hsel_mem
      exact obsTreeValid_eval t ht (obsMatches_stepDepot hm) hP
    · rename_i v hs1
      rw [hs1] at hsel_mem
      subst hsel_mem
      exact obsTreeValid_eval t ht (obsMatches_stepStation hm v) hP
  | .branch01 t0 t1, o, st, s, P, hval, hm, hP => by
    simp only [obsTreeValid, Bool.and_eq_true, beq_iff_eq] at hval
    rcases hval with ⟨⟨hfilt, ht0⟩, ht1⟩
    have h0_max : obsIsMax o (some 0) = true := by
      have hm_u : some (0 : Fin 3) ∈
          [none, some (0 : Fin 3), some 1, some 2].filter (obsIsMax o) := by
        rw [hfilt]; simp
      exact (List.mem_filter.mp hm_u).2
    have h0_cand : obsIsCand o (some 0) = true := (Bool.and_eq_true _ _ |>.mp h0_max).1
    have hne : s.filteredCandidates.Nonempty :=
      ⟨some 0, (mem_filtered_iff_obsIsCand hm (some 0)).mpr h0_cand⟩
    have hsel_max := selectNextCandidate_mem_of_obsMax hm hne
    have hsel_mem : s.selectNextCandidate 1 1 1 none hne ∈
        [none, some (0 : Fin 3), some 1, some 2].filter (obsIsMax o) := by
      refine List.mem_filter.mpr ⟨?_, hsel_max⟩
      rcases s.selectNextCandidate 1 1 1 none hne with _ | v
      · simp
      · fin_cases v <;> simp
    rw [hfilt] at hsel_mem
    rw [RMSState.rmsVehicleLoop_of_nonempty 1 1 (fun _ ↦ 1) (fun _ ↦ none) st hne]
    split
    · rename_i hs1
      rw [hs1] at hsel_mem
      simp at hsel_mem
    · rename_i v hs1
      rw [hs1] at hsel_mem
      simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at hsel_mem
      rcases hsel_mem with rfl | rfl
      · exact obsTreeValid_eval t0 ht0 (obsMatches_stepStation hm 0) hP.1
      · exact obsTreeValid_eval t1 ht1 (obsMatches_stepStation hm 1) hP.2

private def obsNextVeh (veh : Fin 2) (o : ObsState) : ObsState :=
  { veh := veh, cur := none, imb0 := o.imb0, imb1 := o.imb1, imb2 := o.imb2,
    dam0 := o.dam0, dam1 := o.dam1, dam2 := o.dam2, dep := o.dep,
    vOp := 0, vDm := 0, tm := 0, mf := obsCap veh }

private lemma obsMatches_init_of_fin (veh : Fin 2) (o : ObsState)
    {s : RMSState sampleInstance} (hm : ObsMatches o s) :
    ObsMatches (obsNextVeh veh o)
      (RMSState.init sampleInstance veh s.remImbalance s.remDamaged s.remDepotOper) where
  veh := by rw [RMSState.init_def]; rfl
  cur := by rw [RMSState.init_def]; rfl
  imb := by rw [RMSState.init_def]; exact hm.imb
  dam := by rw [RMSState.init_def]; exact hm.dam
  dep := by rw [RMSState.init_def]; exact hm.dep
  vOp := by rw [RMSState.init_def]; rfl
  vDm := by rw [RMSState.init_def]; rfl
  tm := by rw [RMSState.init_def]; simp [obsNextVeh]
  mf := by rw [RMSState.init_def]; simp [obsNextVeh, obsCap_eq]

private lemma obsMatches_init_start (veh : Fin 2) :
    ObsMatches ⟨veh, none, 3, -4, 0, 1, 2, 2, 2, 0, 0, 0, obsCap veh⟩
      (RMSState.init sampleInstance veh sampleInstance.initImbalance
        sampleInstance.stationInitDam sampleInstance.depotInitOper) where
  veh := by rw [RMSState.init_def]
  cur := by rw [RMSState.init_def]
  imb := fun v ↦ by
    rw [RMSState.init_def]
    fin_cases v <;> simp [obsImb, SSBRPInstance.initImbalance_def]
  dam := fun v ↦ by rw [RMSState.init_def]; fin_cases v <;> simp [obsDam]
  dep := by rw [RMSState.init_def]; simp
  vOp := by rw [RMSState.init_def]
  vDm := by rw [RMSState.init_def]
  tm := by rw [RMSState.init_def]; simp
  mf := by rw [RMSState.init_def]; simp [obsCap_eq]

private def obsEndZero (o : ObsState) : Prop :=
  o.imb0 = 0 ∧ o.imb1 = 0 ∧ o.imb2 = 0 ∧ o.dam0 = 0 ∧ o.dam1 = 0 ∧ o.dam2 = 0

private lemma obsMatches_endZero {o : ObsState} {s : RMSState sampleInstance}
    (hm : ObsMatches o s) (hz : obsEndZero o) (v : Fin 3) :
    (s.remImbalance v).natAbs + s.remDamaged v = 0 := by
  rcases hz with ⟨hi0, hi1, hi2, hd0, hd1, hd2⟩
  rw [hm.imb, hm.dam]
  fin_cases v <;> simp [obsImb, obsDam, hi0, hi1, hi2, hd0, hd1, hd2]

private lemma obsMatches_closeRoute_travelTime {o : ObsState} {s : RMSState sampleInstance}
    (hm : ObsMatches o s) (hs : s.IsValidState) :
    s.closeRoute.travelTime sampleInstance = (o.tm + obsTt o.cur none : ℝ) := by
  rcases (RMSState.isValidState_iff s).mp hs with ⟨hhead, hlast, htime, _, _, _⟩
  have hne : s.partialStops ≠ [] := fun h ↦ by rw [h] at hhead; simp at hhead
  rw [VehicleRoute.travelTime_def, RMSState.closeRoute_stops,
    listTravelTime_concat_of_ne_nil sampleInstance.travelTime hne none, ← htime]
  have hl : s.partialStops.getLast hne = s.currentNode :=
    (Option.some.inj (hlast ▸ List.getLast?_eq_some_getLast hne)).symm
  rw [hl, hm.tm, hm.cur, obsTt_eq]

private lemma fin2_toList_cases :
    (Finset.univ : Finset (Fin 2)).toList = [0, 1] ∨
    (Finset.univ : Finset (Fin 2)).toList = [1, 0] := by
  have hnd : (Finset.univ : Finset (Fin 2)).toList.Nodup := Finset.nodup_toList _
  have hlen : (Finset.univ : Finset (Fin 2)).toList.length = 2 := by simp
  rcases h : (Finset.univ : Finset (Fin 2)).toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
  · simp [h] at hlen
  · simp [h] at hlen
  · fin_cases a <;> fin_cases b
    · rw [h] at hnd; simp at hnd
    · left; rfl
    · right; rfl
    · rw [h] at hnd; simp at hnd
  · simp [h] at hlen

private lemma sampleInit_station_bounds :
    ∀ v : Fin 3,
      (0 < sampleInstance.initImbalance v →
        0 ≤ sampleInstance.initImbalance v ∧
          sampleInstance.initImbalance v ≤ sampleInstance.initImbalance v) ∧
      (sampleInstance.initImbalance v = 0 → sampleInstance.initImbalance v = 0) ∧
      (sampleInstance.initImbalance v < 0 →
        sampleInstance.initImbalance v ≤ sampleInstance.initImbalance v ∧
          sampleInstance.initImbalance v ≤ 0) ∧
      sampleInstance.stationInitDam v ≤ sampleInstance.stationInitDam v ∧
      0 ≤ sampleInstance.initImbalance v + (sampleInstance.stationTarget v : ℤ) := by
  intro v
  refine ⟨fun h ↦ ⟨h.le, le_rfl⟩, id, fun h ↦ ⟨le_rfl, h.le⟩, le_rfl, ?_⟩
  rw [SSBRPInstance.initImbalance_def]; omega

private def t00_init : ObsState := ⟨0, none, 3, -4, 0, 1, 2, 2, 2, 0, 0, 0, 5⟩
private def t00_tree : ObsTree :=
  obsOfTrace t00_init [some 0, some 1, none, some 2, none]

private def t10_init : ObsState := ⟨1, none, 3, -4, 0, 1, 2, 2, 2, 0, 0, 0, 3⟩
private def o1a_step0 : ObsState := obsStep t10_init (some 0)
private def o1b_step1 : ObsState := obsStep t10_init (some 1)
private def o1a_fin : ObsState := [some 1, none, some 2, some 1, none].foldl obsStep o1a_step0
private def o1b_fin : ObsState := [none, some 0, some 1, some 0, none].foldl obsStep o1b_step1
private def t10_tree : ObsTree :=
  .branch01
    (obsOfTrace o1a_step0 [some 1, none, some 2, some 1, none])
    (obsOfTrace o1b_step1 [none, some 0, some 1, some 0, none])
private def o0a_init : ObsState := obsNextVeh 0 o1a_fin
private def o0b_init : ObsState := obsNextVeh 0 o1b_fin
private def t0a_tree : ObsTree := obsOfTrace o0a_init [some 0, none]
private def t0b_tree : ObsTree := obsOfTrace o0b_init [some 2, none]

private lemma sampleRMS_t00_valid : obsTreeValid t00_init t00_tree = true := by decide
private lemma sampleRMS_t10_valid : obsTreeValid t10_init t10_tree = true := by decide
private lemma sampleRMS_t0a_valid : obsTreeValid o0a_init t0a_tree = true := by decide
private lemma sampleRMS_t0b_valid : obsTreeValid o0b_init t0b_tree = true := by decide

private lemma sampleRMS_htree0 :
    obsTreeAll (fun o ↦ obsEndZero o ∧ o.tm + obsTt o.cur none ≤ 19) t00_tree := by
  simp only [obsTreeAll, t00_tree, obsOfTrace, obsEndZero]
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

private lemma sampleRMS_htree1 :
    obsTreeAll (fun o ↦ (o = o1a_fin ∨ o = o1b_fin) ∧ o.tm + obsTt o.cur none ≤ 20) t10_tree := by
  simp only [obsTreeAll, t10_tree, obsOfTrace]
  refine ⟨⟨Or.inl rfl, by decide⟩, ⟨Or.inr rfl, by decide⟩⟩

private lemma sampleRMS_htree0a :
    obsTreeAll (fun o ↦ obsEndZero o ∧ o.tm + obsTt o.cur none ≤ 10) t0a_tree := by
  simp only [obsTreeAll, t0a_tree, obsOfTrace, obsEndZero]
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

private lemma sampleRMS_htree0b :
    obsTreeAll (fun o ↦ obsEndZero o ∧ o.tm + obsTt o.cur none ≤ 10) t0b_tree := by
  simp only [obsTreeAll, t0b_tree, obsOfTrace, obsEndZero]
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

private lemma sampleRMS_h1_emp {f0 : ObsState} (hf0_z : obsEndZero f0) :
    ([none, some (0 : Fin 3), some 1, some 2].any (obsIsCand (obsNextVeh 1 f0))) = false := by
  rcases hf0_z with ⟨h0, h1, h2, h3, h4, h5⟩
  simp only [List.any_eq_false, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true]
  intro u hu
  rcases hu with rfl | rfl | rfl | rfl
  · simp [obsIsCand, obsNextVeh]
  · simp [obsIsCand, obsNextVeh, obsImb, obsDam, h0, h3]
  · simp [obsIsCand, obsNextVeh, obsImb, obsDam, h1, h4]
  · simp [obsIsCand, obsNextVeh, obsImb, obsDam, h2, h5]

private lemma rmsFleetFold_two_step (eps : Fin 2 → ℕ → ℝ) (ch : Fin 2 → ℕ → Option (Fin 3))
    (a b : Fin 2) (hne : a ≠ b) (im : Fin 3 → ℤ) (dm : Fin 3 → ℕ) (dp : ℕ) :
    let sA := RMSState.rmsVehicleLoop 1 1 (eps a) (ch a) 0 (RMSState.init sampleInstance a im dm dp)
    let sB := RMSState.rmsVehicleLoop 1 1 (eps b) (ch b) 0
      (RMSState.init sampleInstance b sA.remImbalance sA.remDamaged sA.remDepotOper)
    let res := rmsFleetFold sampleInstance 1 1 eps ch [a, b] im dm dp
    res.1 a = sA ∧ res.1 b = sB ∧ res.2.1 = sB.remImbalance ∧ res.2.2.1 = sB.remDamaged := by
  intro sA sB res
  have hconsA : (rmsFleetFold sampleInstance 1 1 eps ch (a :: [b]) im dm dp).1 a = sA ∧
      (rmsFleetFold sampleInstance 1 1 eps ch (a :: [b]) im dm dp).1 b =
        (rmsFleetFold sampleInstance 1 1 eps ch [b]
          sA.remImbalance sA.remDamaged sA.remDepotOper).1 b ∧
      (rmsFleetFold sampleInstance 1 1 eps ch (a :: [b]) im dm dp).2 =
        (rmsFleetFold sampleInstance 1 1 eps ch [b]
          sA.remImbalance sA.remDamaged sA.remDepotOper).2 := by
    rw [rmsFleetFold_cons]
    dsimp only
    refine ⟨?_, ?_, rfl⟩
    · split_ifs
      · rfl
      · exact absurd rfl ‹_›
    · split_ifs with h
      · exact absurd h hne.symm
      · rfl
  have hconsB :
      (rmsFleetFold sampleInstance 1 1 eps ch (b :: [])
          sA.remImbalance sA.remDamaged sA.remDepotOper).1 b = sB ∧
      (rmsFleetFold sampleInstance 1 1 eps ch (b :: [])
          sA.remImbalance sA.remDamaged sA.remDepotOper).2.1 = sB.remImbalance ∧
      (rmsFleetFold sampleInstance 1 1 eps ch (b :: [])
          sA.remImbalance sA.remDamaged sA.remDepotOper).2.2.1 = sB.remDamaged := by
    rw [rmsFleetFold_cons]
    dsimp only
    rw [rmsFleetFold_nil]
    refine ⟨?_, rfl, rfl⟩
    split_ifs
    · rfl
    · exact absurd rfl ‹_›
  exact ⟨hconsA.1, hconsA.2.1.trans hconsB.1, (congrArg Prod.fst hconsA.2.2).trans hconsB.2.1,
    (congrArg (fun p ↦ p.2.1) hconsA.2.2).trans hconsB.2.2⟩

private lemma sampleRMS_branch01_eval {eps1 : Fin 2 → ℕ → ℝ} {ch0 : Fin 2 → ℕ → Option (Fin 3)}
    (heps0 : eps1 0 = fun _ ↦ 1) (heps1 : eps1 1 = fun _ ↦ 1)
    (hch0 : ch0 0 = fun _ ↦ none) (hch1 : ch0 1 = fun _ ↦ none)
    {s0 : RMSState sampleInstance}
    (hs0_eq : s0 = RMSState.rmsVehicleLoop 1 1 (fun _ ↦ 1) (fun _ ↦ none) 0
      (RMSState.init sampleInstance 0 sampleInstance.initImbalance
        sampleInstance.stationInitDam sampleInstance.depotInitOper))
    (hs0_cons : RMSState.IsConsistentLoading sampleInstance.initImbalance
      sampleInstance.stationInitDam sampleInstance.depotInitOper s0)
    {f0 : ObsState} (hm0 : ObsMatches f0 s0) (hf0_z : obsEndZero f0)
    (hf0_tm : f0.tm + obsTt f0.cur none ≤ 19) :
    let out := rmsFleetFold sampleInstance 1 1 eps1 ch0 [0, 1]
      sampleInstance.initImbalance sampleInstance.stationInitDam sampleInstance.depotInitOper
    (∀ v : Fin 3, (out.2.1 v).natAbs + out.2.2.1 v = 0) ∧
    (∑ l : Fin 2, (out.1 l).closeRoute.travelTime sampleInstance) < 40 := by
  intro out
  have hres0_z := obsMatches_endZero hm0 hf0_z
  have hres0_tm := obsMatches_closeRoute_travelTime hm0 hs0_cons.1
  have hm1_init := obsMatches_init_of_fin 1 f0 hm0
  let init1 := RMSState.init sampleInstance 1 s0.remImbalance s0.remDamaged s0.remDepotOper
  have hs1_eq : RMSState.rmsVehicleLoop 1 1 (fun _ ↦ 1) (fun _ ↦ none) 0 init1 = init1 :=
    RMSState.rmsVehicleLoop_of_eq_empty 1 1 (fun _ ↦ 1) (fun _ ↦ none) 0
      (filtered_empty_of_all_false hm1_init (sampleRMS_h1_emp hf0_z))
  obtain ⟨hs0_out, hs1_out, hrem_imb, hrem_dam⟩ := rmsFleetFold_two_step eps1 ch0 0 1 (by decide)
    sampleInstance.initImbalance sampleInstance.stationInitDam sampleInstance.depotInitOper
  change out.1 0 = _ at hs0_out
  change out.1 1 = _ at hs1_out
  change out.2.1 = _ at hrem_imb
  change out.2.2.1 = _ at hrem_dam
  rw [heps0, hch0, ← hs0_eq] at hs0_out hs1_out hrem_imb hrem_dam
  rw [heps1, hch1, hs1_eq] at hs1_out hrem_imb hrem_dam
  have ht1 : init1.closeRoute.travelTime sampleInstance = 0 := by
    dsimp only [init1]
    rw [VehicleRoute.travelTime_def, RMSState.closeRoute_stops, RMSState.init_def]
    simp
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [hrem_imb, hrem_dam]; exact hres0_z v
  · rw [Fin.sum_univ_two, hs0_out, hs1_out, hres0_tm, ht1]
    have ht0_r : (f0.tm + obsTt f0.cur none : ℝ) ≤ 19 := by exact_mod_cast hf0_tm
    linarith

private lemma sampleRMS_branch01 :
    let eps1 : Fin 2 → ℕ → ℝ := fun _ _ ↦ 1
    let ch0 : Fin 2 → ℕ → Option (Fin 3) := fun _ _ ↦ none
    let out := rmsFleetFold sampleInstance 1 1 eps1 ch0 [0, 1]
      sampleInstance.initImbalance sampleInstance.stationInitDam sampleInstance.depotInitOper
    (∀ v : Fin 3, (out.2.1 v).natAbs + out.2.2.1 v = 0) ∧
    (∑ l : Fin 2, (out.1 l).closeRoute.travelTime sampleInstance) < 40 := by
  have hI := sampleInstance_isWellPosed
  have hs0_cons := (RMSState.rmsVehicleLoop_isConsistentLoading hI 1 1 (fun _ ↦ 1) (fun _ ↦ none) 0
    (RMSState.isConsistentLoading_init hI 0 sampleInstance.initImbalance
      sampleInstance.stationInitDam sampleInstance.depotInitOper
      sampleInit_station_bounds)).2.1
  obtain ⟨f0, hm0, hf0_z, hf0_tm⟩ :=
    obsTreeValid_eval (st := 0) t00_tree sampleRMS_t00_valid (obsMatches_init_start 0)
      sampleRMS_htree0
  exact sampleRMS_branch01_eval rfl rfl rfl rfl rfl hs0_cons hm0 hf0_z hf0_tm

private lemma sampleRMS_branch10_eval {eps1 : Fin 2 → ℕ → ℝ} {ch0 : Fin 2 → ℕ → Option (Fin 3)}
    (heps0 : eps1 0 = fun _ ↦ 1) (heps1 : eps1 1 = fun _ ↦ 1)
    (hch0 : ch0 0 = fun _ ↦ none) (hch1 : ch0 1 = fun _ ↦ none)
    {s1 : RMSState sampleInstance}
    (hs1_eq : s1 = RMSState.rmsVehicleLoop 1 1 (fun _ ↦ 1) (fun _ ↦ none) 0
      (RMSState.init sampleInstance 1 sampleInstance.initImbalance
        sampleInstance.stationInitDam sampleInstance.depotInitOper))
    (hs1_cons : RMSState.IsConsistentLoading sampleInstance.initImbalance
      sampleInstance.stationInitDam sampleInstance.depotInitOper s1)
    {f1 : ObsState} (hm1 : ObsMatches f1 s1)
    (hf1_case : f1 = o1a_fin ∨ f1 = o1b_fin)
    (hf1_tm : f1.tm + obsTt f1.cur none ≤ 20) :
    let out := rmsFleetFold sampleInstance 1 1 eps1 ch0 [1, 0]
      sampleInstance.initImbalance sampleInstance.stationInitDam sampleInstance.depotInitOper
    (∀ v : Fin 3, (out.2.1 v).natAbs + out.2.2.1 v = 0) ∧
    (∑ l : Fin 2, (out.1 l).closeRoute.travelTime sampleInstance) < 40 := by
  intro out
  have hI := sampleInstance_isWellPosed
  have hst1 := (RMSState.isConsistentLoading_iff _ _ _ s1).mp hs1_cons
    |>.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hres1_tm := obsMatches_closeRoute_travelTime hm1 hs1_cons.1
  let s0 := RMSState.rmsVehicleLoop 1 1 (fun _ ↦ 1) (fun _ ↦ none) 0
    (RMSState.init sampleInstance 0 s1.remImbalance s1.remDamaged s1.remDepotOper)
  have hs0_cons : RMSState.IsConsistentLoading s1.remImbalance s1.remDamaged s1.remDepotOper s0 :=
    (RMSState.rmsVehicleLoop_isConsistentLoading hI 1 1 (fun _ ↦ 1) (fun _ ↦ none) 0
      (RMSState.isConsistentLoading_init hI 0 s1.remImbalance s1.remDamaged
        s1.remDepotOper hst1)).2.1
  obtain ⟨hs1_out, hs0_out, hrem_imb, hrem_dam⟩ := rmsFleetFold_two_step eps1 ch0 1 0 (by decide)
    sampleInstance.initImbalance sampleInstance.stationInitDam sampleInstance.depotInitOper
  change out.1 1 = _ at hs1_out
  change out.1 0 = _ at hs0_out
  change out.2.1 = _ at hrem_imb
  change out.2.2.1 = _ at hrem_dam
  rw [heps1, hch1, ← hs1_eq] at hs1_out hs0_out hrem_imb hrem_dam
  rw [heps0, hch0] at hs0_out hrem_imb hrem_dam
  have ht1_r : (f1.tm + obsTt f1.cur none : ℝ) ≤ 20 := by exact_mod_cast hf1_tm
  rcases hf1_case with rfl | rfl
  · obtain ⟨f0, hm0, hf0_z, hf0_tm⟩ :=
      obsTreeValid_eval (st := 0) t0a_tree sampleRMS_t0a_valid
        (obsMatches_init_of_fin 0 o1a_fin hm1) sampleRMS_htree0a
    have hres0_z := obsMatches_endZero hm0 hf0_z
    have hres0_tm := obsMatches_closeRoute_travelTime hm0 hs0_cons.1
    have ht0_r : (f0.tm + obsTt f0.cur none : ℝ) ≤ 10 := by exact_mod_cast hf0_tm
    refine ⟨fun v ↦ by rw [hrem_imb, hrem_dam]; exact hres0_z v, ?_⟩
    rw [Fin.sum_univ_two, hs0_out, hs1_out, hres0_tm, hres1_tm]
    linarith
  · obtain ⟨f0, hm0, hf0_z, hf0_tm⟩ :=
      obsTreeValid_eval (st := 0) t0b_tree sampleRMS_t0b_valid
        (obsMatches_init_of_fin 0 o1b_fin hm1) sampleRMS_htree0b
    have hres0_z := obsMatches_endZero hm0 hf0_z
    have hres0_tm := obsMatches_closeRoute_travelTime hm0 hs0_cons.1
    have ht0_r : (f0.tm + obsTt f0.cur none : ℝ) ≤ 10 := by exact_mod_cast hf0_tm
    refine ⟨fun v ↦ by rw [hrem_imb, hrem_dam]; exact hres0_z v, ?_⟩
    rw [Fin.sum_univ_two, hs0_out, hs1_out, hres0_tm, hres1_tm]
    linarith

private lemma sampleRMS_branch10 :
    let eps1 : Fin 2 → ℕ → ℝ := fun _ _ ↦ 1
    let ch0 : Fin 2 → ℕ → Option (Fin 3) := fun _ _ ↦ none
    let out := rmsFleetFold sampleInstance 1 1 eps1 ch0 [1, 0]
      sampleInstance.initImbalance sampleInstance.stationInitDam sampleInstance.depotInitOper
    (∀ v : Fin 3, (out.2.1 v).natAbs + out.2.2.1 v = 0) ∧
    (∑ l : Fin 2, (out.1 l).closeRoute.travelTime sampleInstance) < 40 := by
  have hI := sampleInstance_isWellPosed
  have hs1_cons := (RMSState.rmsVehicleLoop_isConsistentLoading hI 1 1 (fun _ ↦ 1) (fun _ ↦ none) 0
    (RMSState.isConsistentLoading_init hI 1 sampleInstance.initImbalance
      sampleInstance.stationInitDam sampleInstance.depotInitOper
      sampleInit_station_bounds)).2.1
  obtain ⟨f1, hm1, hf1_case, hf1_tm⟩ :=
    obsTreeValid_eval (st := 0) t10_tree sampleRMS_t10_valid (obsMatches_init_start 1)
      sampleRMS_htree1
  exact sampleRMS_branch10_eval rfl rfl rfl rfl rfl hs1_cons hm1 hf1_case hf1_tm

end SampleRMSVerification

/-- On `sampleInstance`, `rmsConstruct` produces a globally feasible `SSBRPSolution` for any
parameters `theta, mu, eps, choices`, and for `(θ, μ) = (1, 1)` with greedy RCL threshold
`eps = fun _ _ ↦ 1` strictly beats the zero-movement `trivial` baseline
(`weightedObjective < 1`). -/
theorem rmsConstruct_sampleInstance_isFeasible
    (theta mu : ℝ) (eps : Fin 2 → ℕ → ℝ) (choices : Fin 2 → ℕ → Option (Fin 3)) :
    (rmsConstruct sampleInstance theta mu eps choices).IsFeasible ∧
    (rmsConstruct sampleInstance 1 1 (fun _ _ ↦ 1) (fun _ _ ↦ none)).weightedObjective < 1 := by
  have hI := sampleInstance_isWellPosed
  have htarg : ∀ v : Fin 3,
      sampleInstance.stationTarget v + sampleInstance.stationInitDam v ≤
        sampleInstance.stationCap v := by
    intro v; fin_cases v <;> decide
  refine ⟨rmsConstruct_isFeasible hI htarg theta mu eps choices, ?_⟩
  let eps1 : Fin 2 → ℕ → ℝ := fun _ _ ↦ 1
  let ch0 : Fin 2 → ℕ → Option (Fin 3) := fun _ _ ↦ none
  let P := rmsLoadingPlan sampleInstance 1 1 eps1 ch0
  have hP := rmsLoadingPlan_isRepairedFeasible hI 1 1 eps1 ch0
  let vehs := (Finset.univ : Finset (Fin 2)).toList
  let out := rmsFleetFold sampleInstance 1 1 eps1 ch0 vehs
    sampleInstance.initImbalance sampleInstance.stationInitDam sampleInstance.depotInitOper
  have hbranch :
      (∀ v : Fin 3, (out.2.1 v).natAbs + out.2.2.1 v = 0) ∧
      (∑ l : Fin 2, (out.1 l).closeRoute.travelTime sampleInstance) < 40 := by
    rcases fin2_toList_cases with hvehs | hvehs
    · have hout : out = rmsFleetFold sampleInstance 1 1 eps1 ch0 [0, 1]
          sampleInstance.initImbalance sampleInstance.stationInitDam
          sampleInstance.depotInitOper := by
        dsimp only [out, vehs]; rw [hvehs]
      rw [hout]; exact sampleRMS_branch01
    · have hout : out = rmsFleetFold sampleInstance 1 1 eps1 ch0 [1, 0]
          sampleInstance.initImbalance sampleInstance.stationInitDam
          sampleInstance.depotInitOper := by
        dsimp only [out, vehs]; rw [hvehs]
      rw [hout]; exact sampleRMS_branch10
  have hobj_le : P.loadingObjective = 0 := by
    rw [rmsLoadingPlan_loadingObjective_eq hI 1 1 eps1 ch0]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    change (((out.2.1 v).natAbs + out.2.2.1 v : ℕ) : ℝ) = 0
    rw [hbranch.1 v]
    norm_num
  have hw := LoadingPlan.weightedObjective_toSSBRPSolution_eq_affine hP
    (w0 := 1) (g0 := 1) (fun _ ↦ rfl) rfl rfl
  change P.toSSBRPSolution.weightedObjective < 1
  have htime : P.toSSBRPSolution.timeTerm < 1 := by
    rw [SSBRPSolution.timeTerm_def]
    simp only [LoadingPlan.toSSBRPSolution_route_univ, Fintype.card_fin, Nat.cast_ofNat,
      sampleInstance_maxTime, sampleInstance_weightTime, mul_one]
    rw [div_lt_one (by norm_num)]
    have hrt_eq : (∑ l : Fin 2, (rmsRoutes sampleInstance 1 1 eps1 ch0 l).travelTime
        sampleInstance) = ∑ l : Fin 2, (out.1 l).closeRoute.travelTime sampleInstance := by
      rfl
    rw [hrt_eq]
    linarith [hbranch.2]
  rw [hw, hobj_le, mul_zero, zero_add]
  exact htime

end Papers.arxiv_2407_17635
