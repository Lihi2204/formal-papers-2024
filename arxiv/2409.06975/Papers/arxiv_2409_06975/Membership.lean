module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.RAM.Input
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2409_06975.MembershipRAM
public import Papers.arxiv_2409_06975.NormalForm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O(n log n)` Logarithmic-Cost RAM Membership for `RDFAwtl`

This module formalizes Corollary `CorMembership` (Section 4) of František Mráz and Friedrich Otto,
*Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`): for any finite
`RDFAwtl` over a finite alphabet, the membership problem is decidable in time `O(n · log n)` under
the logarithmic-cost RAM model (`Cslib.RAM.logCost` from `CslibFrontier.Computability.RAM`).

## Main results

* `cor_membership_ram_logCost`: explicit `C * (n + 1) * bitLength n` logarithmic-cost RAM bound
  for any finite `RDFAwtl` (Corollary `CorMembership`).
* `isBigO_mul_bitLength_mul_log`: asymptotic bridge `C * (n + 1) * bitLength n = O(n · log n)`.
* `cor_membership_ram_O_n_log_n`: asymptotic `O(n · log n)` form via `Asymptotics.IsBigO`
  (Corollary `CorMembership`).
* `cor_membership_isRDFAwtlLang`: language-class form for any `L` with `IsRDFAwtlLang L`.
-/

public section

namespace Papers.arxiv_2409_06975

open Cslib.RAM

/-- Extract a `DetAuto` table from `A.toNoInf` along bijections `eα : α ≃ Fin k` and
`eQ : (Q × Finset Q) ≃ Fin m`. -/
private noncomputable def extractDetAuto {α Q : Type*} [DecidableEq Q] {k m : ℕ}
    (eα : α ≃ Fin k) (eQ : (Q × Finset Q) ≃ Fin m)
    (A : RNFAwtl α Q) (p₀ : Q × Finset Q) : DetAuto k m := by
  classical
  exact
    { tau := fun q a => decide (eα.symm a ∈ A.toNoInf.tau (eQ.symm q))
      start := eQ p₀
      step := fun q a =>
        if h : (A.toNoInf.step (eQ.symm q) (eα.symm a)).Nonempty then some (eQ h.choose)
        else none
      endStep := fun q =>
        match A.toNoInf.endStep (eQ.symm q) with
        | .accept => none
        | .states S =>
          if h : S.Nonempty then some (some (eQ h.choose)) else some none }

/-- Corollary `CorMembership` (`main.tex:1302-1305`), explicit logarithmic-cost RAM form: for any
finite `RDFAwtl` `A` over a finite alphabet `α` with encoding `e : α ≃ Fin (Fintype.card α)`, there
exist a fixed Cook–Reckhow RAM program `p : Cslib.RAM.Program` and constant `C : ℕ` deciding
membership in `A.language` in logarithmic cost at most `C * (w.length + 1) * bitLength w.length`. -/
theorem cor_membership_ram_logCost {α Q : Type*} [Fintype α] [Finite Q]
    (e : α ≃ Fin (Fintype.card α)) (A : RNFAwtl α Q) (hdet : A.IsDeterministic) :
    ∃ (p : Program) (C : ℕ), ∀ w : List α,
      ∃ b : ℕ, (b = 1 ↔ w ∈ A.language) ∧ (b = 0 ↔ w ∉ A.language) ∧
        HaltsWithResultInTime logCost p
          (Input.encode 5 (w.map (fun a => (e a).1))) b
          (C * (w.length + 1) * bitLength w.length) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have hdet1 : A.toNoInf.IsDeterministic := A.toNoInf_isDeterministic hdet
  obtain ⟨p₀, hstart1⟩ := hdet1.start_singleton
  let k := Fintype.card α
  let m := Fintype.card (Q × Finset Q)
  let eQ : (Q × Finset Q) ≃ Fin m := Fintype.equivFin (Q × Finset Q)
  let B : DetAuto k m := extractDetAuto e eQ A p₀
  let p := B.compile
  let R := DetAuto.regBase k
  let cPrep := (24 + R) * (bitLength (R + 5) + 2) * (bitLength k + 1)
  let cVal := 2 * (bitLength (R + k + 2) + bitLength (k + 1) + 1)
  let cSteps := DetAuto.initLen k + 14 + (2 * (Fintype.card Q + 1) + 1) * (9 * k + 5) + 2
  refine ⟨p, cPrep + cSteps * cVal, fun w => ?_⟩
  let u : List (Fin k) := w.map e
  have hu_len : u.length = w.length := List.length_map _
  have hu_map : u.map e.symm = w := by simp [u, List.map_map, Function.comp_def]
  have hinput_eq : w.map (fun a => (e a).1) = u.map Fin.val := by
    simp [u, List.map_map, Function.comp_def]
  -- Phase 2 induction on `toNoInfMeasure`:
  have hsim_ind : ∀ (fuel : ℕ) (q : Fin m) (hd : Fin k → ℕ) (regs : Cslib.URM.Regs),
      RNFAwtl.toNoInfMeasure (.running (eQ.symm q) ((dropCounts hd u).map e.symm)) ≤ fuel →
      DetAuto.SimInv k u regs hd →
      ∃ (s_end : State) (t b : ℕ),
        t ≤ (fuel + 1) * (9 * k + 5) + 2 ∧
        (b = 1 ↔ A.toNoInf.Steps (.running (eQ.symm q) ((dropCounts hd u).map e.symm)) .accept) ∧
        (b = 0 ↔ ¬ A.toNoInf.Steps (.running (eQ.symm q) ((dropCounts hd u).map e.symm)) .accept) ∧
        RunBound p (DetAuto.valBound k u.length) ⟨DetAuto.statePC k q, regs⟩ s_end t ∧
        s_end.isHalted p ∧ s_end.regs.output = b := by
    intro fuel
    induction fuel with
    | zero =>
      intro q hd _ hfuel _
      rw [RNFAwtl.toNoInfMeasure_running] at hfuel
      omega
    | succ fuel ih =>
      intro q hd regs hfuel hsim
      have hstep_le : 9 * k + 5 ≤ (fuel + 1 + 1) * (9 * k + 5) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      rcases DetAuto.run_stateBlock B q u hsim with
        ⟨hall_empty, regs', t1, ht1, hrun1, hsim'⟩ |
        ⟨a₀, hlt₀, htau₀, hmin, regs', t1, ht1, hrun1, hsim'⟩
      · have hword_tau : ∀ x ∈ (dropCounts hd u).map e.symm, x ∈ A.toNoInf.tau (eQ.symm q) := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          exact all_mem_tau_of_empty_queues
            (τ := {a : Fin k | e.symm a ∈ A.toNoInf.tau (eQ.symm q)}) hd u
            (fun c hnt => hall_empty c (by
              simp only [B, extractDetAuto, decide_eq_false_iff_not]; exact hnt))
            a ha
        cases hend : A.toNoInf.endStep (eQ.symm q) with
        | accept =>
          have htgt : DetAuto.endTarget B q = DetAuto.accPC k m :=
            DetAuto.endTarget_none B (by simp [B, extractDetAuto, hend])
          rw [htgt] at hrun1
          obtain ⟨s_end, hepi, hhalt, hout⟩ := DetAuto.run_accept_epilogue B u hsim'
          have hacc : A.toNoInf.Steps (.running (eQ.symm q) ((dropCounts hd u).map e.symm))
              .accept := Relation.ReflTransGen.single (.accept hword_tau hend)
          refine ⟨s_end, t1 + 2, 1, by omega, ⟨fun _ => hacc, fun _ => rfl⟩,
            ⟨fun h => (by cases h), fun h => absurd hacc h⟩, hrun1.trans hepi, hhalt, hout⟩
        | states S =>
          by_cases hSne : S.Nonempty
          · set q' : Fin m := eQ hSne.choose
            have hq'mem : eQ.symm q' ∈ S := by
              simp only [q', Equiv.symm_apply_apply]; exact hSne.choose_spec
            have htgt : DetAuto.endTarget B q = DetAuto.statePC k q' :=
              DetAuto.endTarget_some_some B (by simp [B, extractDetAuto, hend, hSne, q'])
            rw [htgt] at hrun1
            have hstepA : A.toNoInf.Step (.running (eQ.symm q) ((dropCounts hd u).map e.symm))
                (.running (eQ.symm q') ((dropCounts hd u).map e.symm)) :=
              .repeatEnd hword_tau hend hq'mem
            have hlt_meas := A.toNoInf_step_measure_lt hstepA
            obtain ⟨s_end, t2, b, ht2, hb1, hb0, hrun2, hhalt, hout⟩ :=
              ih q' hd regs' (by omega) hsim'
            have hiff := A.toNoInf.steps_accept_iff_of_step hdet1 hstepA
            refine ⟨s_end, t1 + t2, b, ?_, hb1.trans hiff.symm, hb0.trans (not_congr hiff.symm),
              hrun1.trans hrun2, hhalt, hout⟩
            calc t1 + t2 ≤ (9 * k + 5) + ((fuel + 1) * (9 * k + 5) + 2) := by omega
              _ = (fuel + 1 + 1) * (9 * k + 5) + 2 := by ring
          · have hSemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
            have htgt : DetAuto.endTarget B q = DetAuto.rejPC k m :=
              DetAuto.endTarget_some_none B (by simp [B, extractDetAuto, hend, hSne])
            rw [htgt] at hrun1
            obtain ⟨s_end, hepi, hhalt, hout⟩ := DetAuto.run_reject_epilogue B u hsim'
            have hstepA : A.toNoInf.Step (.running (eQ.symm q) ((dropCounts hd u).map e.symm))
                .reject := .rejectEnd hword_tau (hSemp ▸ hend)
            have hnotacc : ¬ A.toNoInf.Steps (.running (eQ.symm q) ((dropCounts hd u).map e.symm))
                .accept := by
              rw [A.toNoInf.steps_accept_iff_of_step hdet1 hstepA]
              exact A.toNoInf.not_steps_reject_accept
            refine ⟨s_end, t1 + 1, 0, by omega,
              ⟨fun h => (by cases h), fun h => absurd h hnotacc⟩,
              ⟨fun _ => hnotacc, fun _ => rfl⟩, hrun1.trans hepi, hhalt, hout⟩
      · have ha₀_nt : e.symm a₀ ∉ A.toNoInf.tau (eQ.symm q) := by
          simpa [B, extractDetAuto] using htau₀
        obtain ⟨u₁, v₁, hdrop_eq, hu₁_tau, huv₁⟩ :=
          firstNonTau_of_minPos (τ := {a : Fin k | e.symm a ∈ A.toNoInf.tau (eQ.symm q)})
            hd u ha₀_nt hlt₀ (fun a hant ha => hmin a (by simpa [B, extractDetAuto] using hant) ha)
        have hword_eq : (dropCounts hd u).map e.symm =
            u₁.map e.symm ++ e.symm a₀ :: v₁.map e.symm := by
          simp [hdrop_eq]
        have hu₁_map_tau : ∀ x ∈ u₁.map e.symm, x ∈ A.toNoInf.tau (eQ.symm q) := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          exact hu₁_tau a ha
        by_cases hstne : (A.toNoInf.step (eQ.symm q) (e.symm a₀)).Nonempty
        · set q' : Fin m := eQ hstne.choose
          have hq'mem : eQ.symm q' ∈ A.toNoInf.step (eQ.symm q) (e.symm a₀) := by
            simp only [q', Equiv.symm_apply_apply]; exact hstne.choose_spec
          have htgt : DetAuto.letterTarget B q a₀ = DetAuto.statePC k q' :=
            DetAuto.letterTarget_some B (by simp [B, extractDetAuto, hstne, q'])
          rw [htgt] at hrun1
          have hnext_word : (dropCounts (Function.update hd a₀ (hd a₀ + 1)) u).map e.symm =
              u₁.map e.symm ++ v₁.map e.symm := by
            rw [← huv₁, List.map_append]
          have hstepA : A.toNoInf.Step (.running (eQ.symm q) ((dropCounts hd u).map e.symm))
              (.running (eQ.symm q') ((dropCounts (Function.update hd a₀ (hd a₀ + 1)) u).map
                e.symm)) := by
            rw [hnext_word]
            exact .read hword_eq hu₁_map_tau ha₀_nt hq'mem
          have hlt_meas := A.toNoInf_step_measure_lt hstepA
          obtain ⟨s_end, t2, b, ht2, hb1, hb0, hrun2, hhalt, hout⟩ :=
            ih q' (Function.update hd a₀ (hd a₀ + 1)) regs' (by omega) hsim'
          have hiff := A.toNoInf.steps_accept_iff_of_step hdet1 hstepA
          refine ⟨s_end, t1 + t2, b, ?_, hb1.trans hiff.symm, hb0.trans (not_congr hiff.symm),
            hrun1.trans hrun2, hhalt, hout⟩
          calc t1 + t2 ≤ (9 * k + 5) + ((fuel + 1) * (9 * k + 5) + 2) := by omega
            _ = (fuel + 1 + 1) * (9 * k + 5) + 2 := by ring
        · have hstemp : A.toNoInf.step (eQ.symm q) (e.symm a₀) = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp hstne
          have htgt : DetAuto.letterTarget B q a₀ = DetAuto.rejPC k m :=
            DetAuto.letterTarget_none B (by simp [B, extractDetAuto, hstne])
          rw [htgt] at hrun1
          obtain ⟨s_end, hepi, hhalt, hout⟩ := DetAuto.run_reject_epilogue B u hsim'
          have hstepA : A.toNoInf.Step (.running (eQ.symm q) ((dropCounts hd u).map e.symm))
              .reject := .rejectLetter hword_eq hu₁_map_tau ha₀_nt hstemp
          have hnotacc : ¬ A.toNoInf.Steps (.running (eQ.symm q) ((dropCounts hd u).map e.symm))
              .accept := by
            rw [A.toNoInf.steps_accept_iff_of_step hdet1 hstepA]
            exact A.toNoInf.not_steps_reject_accept
          refine ⟨s_end, t1 + 1, 0, by omega,
            ⟨fun h => (by cases h), fun h => absurd h hnotacc⟩,
            ⟨fun _ => hnotacc, fun _ => rfl⟩, hrun1.trans hepi, hhalt, hout⟩
  -- Assemble Phase 0, Phase 1, and Phase 2:
  obtain ⟨regs₁, hrun_fill, hsim₁⟩ := DetAuto.run_fill_to_sim B u
  set fuel₀ := 2 * (Fintype.card Q + 1) * (w.length + 1)
  have hmeas_le :
      RNFAwtl.toNoInfMeasure (.running (eQ.symm B.start) ((dropCounts (fun _ => 0) u).map e.symm)) ≤
        fuel₀ := by
    rw [dropCounts_zero, hu_map, RNFAwtl.toNoInfMeasure_running]
    have hsub : Fintype.card Q - (eQ.symm B.start).2.card ≤ Fintype.card Q := Nat.sub_le _ _
    have hmul : (w.length + 1) * (Fintype.card Q + 1) + (Fintype.card Q + 1) =
        (w.length + 2) * (Fintype.card Q + 1) := by ring
    have hle2 : w.length + 2 ≤ 2 * (w.length + 1) := by omega
    have hmul2 : (w.length + 2) * (Fintype.card Q + 1) ≤
        2 * (w.length + 1) * (Fintype.card Q + 1) := Nat.mul_le_mul_right _ hle2
    calc (w.length + 1) * (Fintype.card Q + 1) + (Fintype.card Q - (eQ.symm B.start).2.card) + 1
        ≤ (w.length + 1) * (Fintype.card Q + 1) + (Fintype.card Q + 1) := by omega
      _ = (w.length + 2) * (Fintype.card Q + 1) := hmul
      _ ≤ 2 * (w.length + 1) * (Fintype.card Q + 1) := hmul2
      _ = fuel₀ := by simp only [fuel₀]; ring
  obtain ⟨s_end, t2, b, ht2, hb1, hb0, hrun_sim, hhalt, hout⟩ :=
    hsim_ind fuel₀ B.start (fun _ => 0) regs₁ hmeas_le hsim₁
  have hacc_iff : A.toNoInf.Steps
      (.running (eQ.symm B.start) ((dropCounts (fun _ => 0) u).map e.symm)) .accept ↔
      w ∈ A.language := by
    rw [dropCounts_zero, hu_map, ← A.toNoInf_language, RNFAwtl.mem_language_iff, hstart1]
    have hp₀_eq : eQ.symm B.start = p₀ := by simp [B, extractDetAuto]
    rw [hp₀_eq]
    simp only [Set.mem_singleton_iff, exists_eq_left]
  refine ⟨b, hb1.trans hacc_iff, hb0.trans (not_congr hacc_iff), ?_⟩
  have hR5 : 5 ≤ R := DetAuto.five_le_regBase k
  have hprep_run := Input.run_prepare_append hR5 (DetAuto.tailProg B) (u.map Fin.val)
  have hprep_len : (Input.prepare R).length = DetAuto.prepLen k := (DetAuto.prepLen_eq k).symm
  have hprep_time := Input.time_prepare_append_le (b := bitLength u.length + bitLength k) hR5
    (DetAuto.tailProg B) (u.map Fin.val)
    (by simp only [List.length_map]; exact Nat.le_add_right _ _)
    (fun v hv => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
      exact (bitLength_mono a.2.le).trans (Nat.le_add_left _ _))
  have htail_run : RunBound p (DetAuto.valBound k u.length)
      ⟨DetAuto.prepLen k, Cslib.URM.Regs.ofInputs (Input.encode R (u.map Fin.val))⟩
      s_end (DetAuto.initLen k + 12 * u.length + 2 + t2) :=
    hrun_fill.trans hrun_sim
  set tPrep := Input.prepareSteps R (u.map Fin.val)
  set tTail := DetAuto.initLen k + 12 * u.length + 2 + t2
  have hp_eq : p = Input.prepare R ++ DetAuto.tailProg B := DetAuto.compile_eq B
  refine ⟨tPrep + tTail, ?_, ?_, ?_⟩
  · rw [hinput_eq, run_add, hp_eq, hprep_run, hprep_len, ← hp_eq, htail_run.run_eq]
    exact hhalt
  · rw [hinput_eq, run_add, hp_eq, hprep_run, hprep_len, ← hp_eq, htail_run.run_eq]
    exact hout
  · rw [hinput_eq, time_add, hp_eq, hprep_run, hprep_len, ← hp_eq]
    have h1n : 1 ≤ bitLength w.length := one_le_bitLength w.length
    have hb_le : bitLength u.length + bitLength k ≤ (bitLength k + 1) * bitLength w.length := by
      rw [hu_len, Nat.add_mul, Nat.one_mul]
      have := Nat.le_mul_of_pos_right (bitLength k) h1n
      omega
    have hprep_le :
        time logCost (Input.prepare R ++ DetAuto.tailProg B) tPrep
          (State.init (Input.encode 5 (u.map Fin.val))) ≤
        cPrep * (w.length + 1) * bitLength w.length := by
      refine hprep_time.trans ?_
      simp only [List.length_map, hu_len]
      calc (24 + R) * (bitLength (R + 5) + 2) * (w.length + 1) *
            (bitLength w.length + bitLength k)
          ≤ (24 + R) * (bitLength (R + 5) + 2) * (w.length + 1) *
            ((bitLength k + 1) * bitLength w.length) :=
            Nat.mul_le_mul_left _ (hu_len ▸ hb_le)
        _ = cPrep * (w.length + 1) * bitLength w.length := by simp only [cPrep]; ring
    have htTail_le : tTail ≤ cSteps * (w.length + 1) := by
      have h1 : fuel₀ + 1 ≤ (2 * (Fintype.card Q + 1) + 1) * (w.length + 1) := by
        simp only [fuel₀]; rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (fuel₀ + 1) * (9 * k + 5) ≤
          (2 * (Fintype.card Q + 1) + 1) * (w.length + 1) * (9 * k + 5) :=
        Nat.mul_le_mul_right _ h1
      have h3 : DetAuto.initLen k + 12 * w.length + 2 + 2 ≤
          (DetAuto.initLen k + 14) * (w.length + 1) + 2 * (w.length + 1) := by
        rw [Nat.add_mul]; nlinarith
      calc tTail
          ≤ DetAuto.initLen k + 12 * w.length + 2 + ((fuel₀ + 1) * (9 * k + 5) + 2) := by
            simp only [tTail, hu_len]; omega
        _ ≤ (DetAuto.initLen k + 14) * (w.length + 1) + 2 * (w.length + 1) +
            (2 * (Fintype.card Q + 1) + 1) * (w.length + 1) * (9 * k + 5) := by omega
        _ = cSteps * (w.length + 1) := by simp only [cSteps]; ring
    have hval_le : 2 * bitLength (DetAuto.valBound k u.length) ≤ cVal * bitLength w.length := by
      rw [hu_len]
      calc 2 * bitLength (DetAuto.valBound k w.length)
          ≤ 2 * ((bitLength (R + k + 2) + bitLength (k + 1) + 1) * bitLength w.length) :=
            Nat.mul_le_mul_left 2 (DetAuto.bitLength_valBound_le k w.length)
        _ = cVal * bitLength w.length := by simp only [cVal]; ring
    have htail_le :
        time logCost p tTail
          ⟨DetAuto.prepLen k, Cslib.URM.Regs.ofInputs (Input.encode R (u.map Fin.val))⟩ ≤
        cSteps * cVal * (w.length + 1) * bitLength w.length := by
      calc time logCost p tTail _
          ≤ tTail * (2 * bitLength (DetAuto.valBound k u.length)) := htail_run.time_le
        _ ≤ (cSteps * (w.length + 1)) * (cVal * bitLength w.length) :=
            Nat.mul_le_mul htTail_le hval_le
        _ = cSteps * cVal * (w.length + 1) * bitLength w.length := by ring
    rw [← hp_eq] at hprep_le
    calc time logCost p tPrep _ + time logCost p tTail _
        ≤ cPrep * (w.length + 1) * bitLength w.length +
          cSteps * cVal * (w.length + 1) * bitLength w.length :=
          Nat.add_le_add hprep_le htail_le
      _ = (cPrep + cSteps * cVal) * (w.length + 1) * bitLength w.length := by ring

/-- Asymptotic bridge: `C * (n + 1) * bitLength n = O(n · log n)` as `n → ∞`. -/
theorem isBigO_mul_bitLength_mul_log (C : ℕ) :
    (fun n : ℕ => ((C * (n + 1) * bitLength n : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * (C : ℝ) / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := hlog2_pos.trans_le hlog2_le
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hnatlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hbit_le : (bitLength n : ℝ) ≤ 2 * Real.log (n : ℝ) / Real.log 2 := by
    simp only [bitLength, Nat.cast_add, Nat.cast_one]
    rw [le_div_iff₀ hlog2_pos]
    linarith
  have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlhs_nonneg : (0 : ℝ) ≤ ((C * (n + 1) * bitLength n : ℕ) : ℝ) := by positivity
  have hrhs_nonneg : (0 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  push_cast
  have hprod : ((n : ℝ) + 1) * (bitLength n : ℝ) ≤
      (2 * (n : ℝ)) * (2 * Real.log (n : ℝ) / Real.log 2) :=
    mul_le_mul hn1_le hbit_le (by positivity) (by positivity)
  have hC : (0 : ℝ) ≤ (C : ℝ) := by positivity
  calc (C : ℝ) * ((n : ℝ) + 1) * (bitLength n : ℝ)
      = (C : ℝ) * (((n : ℝ) + 1) * (bitLength n : ℝ)) := by ring
    _ ≤ (C : ℝ) * ((2 * (n : ℝ)) * (2 * Real.log (n : ℝ) / Real.log 2)) :=
        mul_le_mul_of_nonneg_left hprod hC
    _ = 4 * (C : ℝ) / Real.log 2 * ((n : ℝ) * Real.log (n : ℝ)) := by ring

/-- Corollary `CorMembership` (`main.tex:1302-1305`): the membership problem for any finite
`RDFAwtl` is decidable in time `O(n · log n)` under the logarithmic-cost RAM model. -/
theorem cor_membership_ram_O_n_log_n {α Q : Type*} [Fintype α] [Finite Q]
    (e : α ≃ Fin (Fintype.card α)) (A : RNFAwtl α Q) (hdet : A.IsDeterministic) :
    ∃ (p : Program) (T : ℕ → ℕ),
      (∀ w : List α, ∃ b : ℕ, (b = 1 ↔ w ∈ A.language) ∧ (b = 0 ↔ w ∉ A.language) ∧
        HaltsWithResultInTime logCost p
          (Input.encode 5 (w.map (fun a => (e a).1))) b (T w.length)) ∧
      (fun n : ℕ => (T n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨p, C, hmem⟩ := cor_membership_ram_logCost e A hdet
  exact ⟨p, fun n => C * (n + 1) * bitLength n, hmem, isBigO_mul_bitLength_mul_log C⟩

/-- Language-class form of Corollary `CorMembership` (`main.tex:1302-1305`): every language
`L ∈ L(RDFAwtl)` over a finite alphabet has an `O(n · log n)` logarithmic-cost RAM decider. -/
theorem cor_membership_isRDFAwtlLang {α : Type*} [Fintype α]
    (e : α ≃ Fin (Fintype.card α)) {L : Language α} (hL : IsRDFAwtlLang L) :
    ∃ (p : Program) (T : ℕ → ℕ),
      (∀ w : List α, ∃ b : ℕ, (b = 1 ↔ w ∈ L) ∧ (b = 0 ↔ w ∉ L) ∧
        HaltsWithResultInTime logCost p
          (Input.encode 5 (w.map (fun a => (e a).1))) b (T w.length)) ∧
      (fun n : ℕ => (T n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  rw [isRDFAwtlLang_iff] at hL
  obtain ⟨Q, _, A, hdet, rfl⟩ := hL
  exact cor_membership_ram_O_n_log_n e A hdet

end Papers.arxiv_2409_06975

end
