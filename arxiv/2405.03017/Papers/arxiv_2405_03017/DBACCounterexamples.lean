module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Lewis Tseng, "Fault-tolerant
   Consensus in Anonymous Dynamic Network", arXiv:2405.03017, https://arxiv.org/abs/2405.03017.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03017.DBAC
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Discrepancy Counterexamples for Algorithm DBAC

This module provides compiling counterexamples witnessing two repairable discrepancies in
Section 5 of Qinzi Zhang and Lewis Tseng, *Fault-tolerant Consensus in Anonymous Dynamic Network*
(`arXiv:2405.03017`), under standard Lean axioms:

1. `Papers.arxiv_2405_03017.dbac_termination_counterexample_literal_dynaDegree`: under literal
   Definition 1 (`main.tex:245`, incoming neighbors need not be fault-free), DBAC stalls at phase
   `1` for `n = 6, f = 1, T = 1` even when the Byzantine node broadcasts every round.
2. `Papers.arxiv_2405_03017.dbac_lemma6_counterexample_literal_pivot`: Lemma 6
   (`lem:BACR-agreement`, `main.tex:742-772`) with literal initial pivot `w_{2f+1}^p` fails at
   `n = 8, f = 1` (`n ≥ 5f + 1`) even under fault-free `(2, 5)`-dynaDegree.
-/

public section

namespace Papers.arxiv_2405_03017

open Cslib.Distributed.ApproxAgreement

/-! ### Counterexample 1: DBAC Termination under Literal Definition 1 (`main.tex:245, 626`) -/

/-- 6-node static graph in which each fault-free node `u ∈ {0..4}` has 4 distinct incoming
neighbors: Byzantine node `5` plus the 3 fault-free nodes `w ∈ {0..4}` other than `u` and
`(u + 1) % 5`. -/
def dbacTermCounterexampleGraph : DynamicGraph 6 where
  adj _ w u := w ≠ u ∧ (w = 5 ∨ (u.1 < 5 ∧ w.1 < 5 ∧ w.1 ≠ (u.1 + 1) % 5))
  irrefl _ _ h := h.1 rfl

/-- **Discrepancy counterexample (`main.tex:245, 626-633`)**: under literal Definition 1 (where
incoming neighbors need not be fault-free), for `n = 6, f = 1, T = 1, D = ⌊(6 + 3)/2⌋ = 4`,
Byzantine node `5` broadcasts `⟨0, 0⟩` every round (never silent), literal `(1, 4)`-dynaDegree
holds, yet every fault-free node stalls at phase `1` forever and never outputs when `pEnd ≥ 2`. -/
theorem dbac_termination_counterexample_literal_dynaDegree {pEnd : ℕ} (hp : 2 ≤ pEnd) :
    let B : Finset (Fin 6) := {5}
    let byz : ByzantineStrategy 6 DBACMsg := fun _ _ _ => some ⟨0, 0⟩
    let P := PortNumbering.id 6
    let x : Fin 6 → ℝ := fun _ => 0
    B.card ≤ 1 ∧ 5 * 1 + 1 ≤ 6 ∧
    SatisfiesDynaDegreeStrict dbacTermCounterexampleGraph B 1 ((6 + 3 * 1) / 2) ∧
    (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ t : ℕ, ∀ u : Fin 6, u ∉ B →
      (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x t u).phase ≤ 1 ∧
      (dbacSync 6 1 pEnd P).output
        ((dbacSync 6 1 pEnd P).byzState B byz dbacTermCounterexampleGraph P x t u) = none := by
  intro B byz P x
  refine ⟨by simp [B], by omega, ?_, fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
  · refine ⟨by omega, ⟨le_rfl, by omega, fun t v hv => ?_⟩⟩
    have hv5 : v.1 < 5 := by
      have : v ≠ 5 := by simpa [B] using hv
      omega
    have hsub : (Finset.univ.erase v).erase ⟨(v.1 + 1) % 5, by omega⟩ ⊆
        dbacTermCounterexampleGraph.aggInNeighbors 1 t v := by
      intro w hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      rw [DynamicGraph.mem_aggInNeighbors]
      refine ⟨t, le_rfl, by omega, hw.2, ?_⟩
      by_cases hw5 : w = 5
      · exact Or.inl hw5
      · right
        have hwlt : w.1 < 5 := by omega
        refine ⟨hv5, hwlt, fun heq => hw.1 (Fin.ext heq)⟩
    have hne : (⟨(v.1 + 1) % 5, by omega⟩ : Fin 6) ∈ Finset.univ.erase v := by
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hne, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  · have hq1 : 1 < dbacQuorum 6 1 := by rw [dbacQuorum_eq]; omega
    have hclean : ∀ k : ℕ, ∀ v : Fin 6, v ∉ B →
        (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).phase ≤ 1 ∧
        ((dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).phase = 1 →
          (5 : Fin 6) ∉ (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).received ∧
          (⟨(v.1 + 1) % 5, by omega⟩ : Fin 6) ∉
            (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).received) := by
      intro k
      induction k with
      | zero =>
        intro v _
        have h0 : (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x 0 v).phase = 0 := by
          rw [dbacSt_zero, dbacReset_phase]
        exact ⟨by omega, fun h => by omega⟩
      | succ k ihk =>
        intro v hv
        have hv5 : v.1 < 5 := by
          have : v ≠ 5 := by simpa [B] using hv
          omega
        obtain ⟨hv_le, hv_rec⟩ := ihk v hv
        have hcard_k :=
          (dbacSt_inv 1 pEnd B byz dbacTermCounterexampleGraph P x (by omega) k v).2.2.1
        have hsp_k :=
          (dbacSt_inv 1 pEnd B byz dbacTermCounterexampleGraph P x (by omega) k v).1
        rw [dbacSt_succ]
        obtain ⟨_, _, hstay | hadv⟩ := dbacUpdate_spec 1 pEnd hq1
          ((dbacSync 6 1 pEnd P).byzInbox B byz dbacTermCounterexampleGraph P k
            (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k) v) _ hcard_k
        · obtain ⟨hp_eq, _, _, _, hmem, _, _⟩ := hstay
          refine ⟨by omega, fun hp1 => ?_⟩
          have hk1 : (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).phase = 1 := by
            omega
          obtain ⟨h5_not, hnext_not⟩ := hv_rec hk1
          constructor
          · intro h5_in
            rcases hmem 5 h5_in with h0 | ⟨m, hm, hpm, _⟩
            · exact h5_not h0
            · have h5adj : dbacTermCounterexampleGraph.adj k 5 v :=
                ⟨fun h => hv (by simpa [B] using h.symm), Or.inl rfl⟩
              have hbyz := (dbacSync 6 1 pEnd P).byzInbox_of_byz_adj B byz
                dbacTermCounterexampleGraph P k
                (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k) (by simp [B]) h5adj
              simp only [P, PortNumbering.id_apply, Equiv.refl_apply, byz] at hbyz
              rw [hbyz] at hm
              obtain rfl := Option.some.inj hm
              dsimp only at hpm
              omega
          · intro hnx_in
            set nx : Fin 6 := ⟨(v.1 + 1) % 5, by omega⟩
            rcases hmem nx hnx_in with h0 | ⟨m, hm, _, _⟩
            · exact hnext_not h0
            · have hne : (P v).symm nx ≠ v := by
                simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply]
                intro h; have := congrArg Fin.val h; dsimp only [nx] at this; omega
              have hnadj : ¬ dbacTermCounterexampleGraph.adj k ((P v).symm nx) v := by
                simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply,
                  dbacTermCounterexampleGraph]
                rintro ⟨_, h5 | ⟨_, _, hneq⟩⟩
                · have := congrArg Fin.val h5; dsimp only [nx] at this; omega
                · exact hneq rfl
              have hnone := (dbacSync 6 1 pEnd P).byzInbox_of_not_adj B byz
                dbacTermCounterexampleGraph P k
                (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k) hne hnadj
              rw [hnone] at hm
              simp at hm
        · obtain ⟨hp_eq, hrec_eq, _, _, _, R, _, hRcard, _, _, hRmem, _⟩ := hadv
          by_cases hk1 :
              (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k v).phase = 1
          · exfalso
            obtain ⟨h5_not, hnext_not⟩ := hv_rec hk1
            set nx : Fin 6 := ⟨(v.1 + 1) % 5, by omega⟩
            have h5_notR : (5 : Fin 6) ∉ R := by
              intro h5_in
              rcases hRmem 5 h5_in with h0 | ⟨m, hm, hpm, _⟩
              · exact h5_not h0
              · have h5adj : dbacTermCounterexampleGraph.adj k 5 v :=
                  ⟨fun h => hv (by simpa [B] using h.symm), Or.inl rfl⟩
                have hbyz := (dbacSync 6 1 pEnd P).byzInbox_of_byz_adj B byz
                  dbacTermCounterexampleGraph P k
                  (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k) (by simp [B]) h5adj
                simp only [P, PortNumbering.id_apply, Equiv.refl_apply, byz] at hbyz
                rw [hbyz] at hm
                obtain rfl := Option.some.inj hm
                dsimp only at hpm
                omega
            have hnx_notR : nx ∉ R := by
              intro hnx_in
              rcases hRmem nx hnx_in with h0 | ⟨m, hm, _, _⟩
              · exact hnext_not h0
              · have hne : (P v).symm nx ≠ v := by
                  simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply]
                  intro h; have := congrArg Fin.val h; dsimp only [nx] at this; omega
                have hnadj : ¬ dbacTermCounterexampleGraph.adj k ((P v).symm nx) v := by
                  simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply,
                    dbacTermCounterexampleGraph]
                  rintro ⟨_, h5 | ⟨_, _, hneq⟩⟩
                  · have := congrArg Fin.val h5; dsimp only [nx] at this; omega
                  · exact hneq rfl
                have hnone := (dbacSync 6 1 pEnd P).byzInbox_of_not_adj B byz
                  dbacTermCounterexampleGraph P k
                  (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x k) hne hnadj
                rw [hnone] at hm
                simp at hm
            have hRsub : R ⊆ (Finset.univ.erase (5 : Fin 6)).erase nx := by
              intro w hw
              exact Finset.mem_erase.mpr ⟨fun h => hnx_notR (h ▸ hw),
                Finset.mem_erase.mpr ⟨fun h => h5_notR (h ▸ hw), Finset.mem_univ w⟩⟩
            have hnx5 : nx ∈ Finset.univ.erase (5 : Fin 6) := by
              refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
              have := congrArg Fin.val h; dsimp only [nx] at this; omega
            have hle := Finset.card_le_card hRsub
            rw [Finset.card_erase_of_mem hnx5,
              Finset.card_erase_of_mem (Finset.mem_univ (5 : Fin 6)),
              Finset.card_univ, Fintype.card_fin] at hle
            rw [dbacQuorum_eq] at hRcard
            omega
          · refine ⟨by omega, fun _ => ?_⟩
            rw [hrec_eq, hsp_k]
            simp only [P, PortNumbering.id_apply, Equiv.refl_apply, Finset.mem_singleton]
            constructor
            · intro h; omega
            · intro h; have := congrArg Fin.val h; dsimp at this; omega
    intro t u hu
    have hle := (hclean t u hu).1
    refine ⟨hle, ?_⟩
    rw [dbacSync_output, ← dbacSt_eq]
    cases hdec : (dbacSt 1 pEnd B byz dbacTermCounterexampleGraph P x t u).decided with
    | none => rfl
    | some d =>
      have hge :=
        (dbacSt_inv 1 pEnd B byz dbacTermCounterexampleGraph P x (by omega) t u).2.2.2.2.2.2 d hdec
      omega

/-! ### Counterexample 2: Literal Pivot `w_{2f+1}^p` in Lemma 6 (`main.tex:742-772`) -/

/-- 8-node dynamic graph for the Lemma 6 literal-pivot counterexample: in round `0`, nodes `{2..6}`
receive from `{2..7}` (6 senders = `dbacQuorum 8 1`) while `{0, 1}` receive no external messages;
from round `1` onward the graph is complete (satisfying fault-free `(2, 5)`-dynaDegree). -/
def dbacLemma6CounterexampleGraph : DynamicGraph 8 where
  adj t w u := w ≠ u ∧ (t = 0 → 2 ≤ u.1 ∧ 2 ≤ w.1)
  irrefl _ _ h := h.1 rfl

/-- **Discrepancy counterexample (`main.tex:742-772`)**: for `n = 8, f = 1` (`n ≥ 5f + 1`),
`B = {7}`, fault-free inputs `(0, 0, 0, 1, 1, 1, 1)`, and `dbacLemma6CounterexampleGraph`
(which satisfies fault-free `(2, 5)`-dynaDegree with `D = ⌊(8+3)/2⌋ = 5`), the literal Lemma 6
initial pivot `w_{2f+1}^0 = w_3^0` (0-based index `2`) equals `0`, giving `A_1^0 = 1/2`, whereas
every first fault-free node to reach phase `1` (nodes `2..6`, reaching phase `1` at round `1`)
has phase-`1` state value `1 > 1/2 = A_1^0`. -/
theorem dbac_lemma6_counterexample_literal_pivot :
    let B : Finset (Fin 8) := {7}
    let byz : ByzantineStrategy 8 DBACMsg := fun _ _ _ => some ⟨1, 0⟩
    let P := PortNumbering.id 8
    let x : Fin 8 → ℝ := fun i => if i.1 < 3 then 0 else 1
    B.card ≤ 1 ∧ 5 * 1 + 1 ≤ 8 ∧
    SatisfiesFaultFreeDynaDegree dbacLemma6CounterexampleGraph B 2 ((8 + 3 * 1) / 2) ∧
    (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) ∧
    let V0 := dbacPhaseMultiset 1 1 B byz dbacLemma6CounterexampleGraph P x 0
    have hV0 : 3 ≤ (mSort V0).length := by
      rw [length_mSort]
      dsimp only [V0]
      rw [dbacPhaseMultiset_eq, Multiset.card_map, ← Finset.card_def]
      decide
    let wLiteralPivot := (mSort V0)[2]'(by omega)
    let wMax0 := (mSort V0)[(mSort V0).length - 1]'(by omega)
    dbacStrictRank 1 1 B byz dbacLemma6CounterexampleGraph P x 0 2 = 0 ∧
    dbacSeqB wMax0 wLiteralPivot 1 <
      dbacPhaseVal 1 1 B byz dbacLemma6CounterexampleGraph P x 2 1 := by
  intro B byz P x
  have hG : SatisfiesFaultFreeDynaDegree dbacLemma6CounterexampleGraph B 2 ((8 + 3 * 1) / 2) := by
    refine ⟨by omega, by omega, fun t v hv => ?_⟩
    have hsub : (Finset.univ.erase v) \ B ⊆
        dbacLemma6CounterexampleGraph.aggHonestInNeighbors B 2 t v := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_erase] at hw
      rw [DynamicGraph.mem_aggHonestInNeighbors]
      refine ⟨hw.2, t + 1, by omega, by omega, hw.1.1, fun h => by omega⟩
    have hcard := Finset.card_le_card hsub
    have hBsub : B ⊆ Finset.univ.erase v := by
      intro w hw
      have hw7 : w = 7 := by simpa [B] using hw
      subst hw7
      exact Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hw), Finset.mem_univ _⟩
    have hdiff : ((Finset.univ.erase v) \ B).card = 6 := by
      rw [Finset.card_sdiff_of_subset hBsub, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
      simp [B]
    omega
  have hx01 : ∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1 := fun k _ => by
    simp only [x]; split_ifs <;> norm_num
  refine ⟨by simp [B], by omega, hG, hx01, ?_⟩
  intro V0 hV0 wLiteralPivot wMax0
  have hV0_eq : V0 = Multiset.ofList ([0, 0, 0, 1, 1, 1, 1] : List ℝ) := by
    have hBc : (Bᶜ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    have hzero : ∀ u : Fin 8,
        dbacPhaseVal 1 1 B byz dbacLemma6CounterexampleGraph P x u 0 = x u :=
      dbacPhaseVal_zero 1 1 B byz dbacLemma6CounterexampleGraph P x (by omega)
    rw [show V0 = dbacPhaseMultiset 1 1 B byz dbacLemma6CounterexampleGraph P x 0 from rfl,
      dbacPhaseMultiset_eq, hBc]
    have hmap : ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)).val.map
        (fun u => dbacPhaseVal 1 1 B byz dbacLemma6CounterexampleGraph P x u 0) =
        ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 8)).val.map x :=
      Multiset.map_congr rfl fun u _ => hzero u
    rw [hmap]
    simp only [x]
    norm_num
    rfl
  have hsort_V0 : mSort V0 = [0, 0, 0, 1, 1, 1, 1] := by
    rw [hV0_eq, mSort_coe]
    norm_num [sortLE, insertSorted]
  have hpivot0 : wLiteralPivot = 0 := by
    simp only [wLiteralPivot, hsort_V0]
    norm_num
  have hmax1 : wMax0 = 1 := by
    simp only [wMax0, hsort_V0]
    norm_num
  have hst0 : ∀ u : Fin 8, dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0 u =
      dbacReset 1 u (x u) 0 none := fun u => by
    rw [dbacSt_zero]; simp [P]
  have hinbox2 : ∀ q : Fin 8,
      (dbacSync 8 1 1 P).byzInbox B byz dbacLemma6CounterexampleGraph P 0
        (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) 2 q =
      if q.1 < 2 then none else some ⟨x q, 0⟩ := by
    intro q
    by_cases hq2 : q = 2
    · subst hq2
      have hself := (dbacSync 8 1 1 P).byzInbox_self B byz dbacLemma6CounterexampleGraph P 0
        (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) 2
      simp only [P, PortNumbering.id_apply, Equiv.refl_apply, dbacSync_send, hst0,
        dbacReset_val, dbacReset_phase] at hself
      rw [hself]
      simp [x]
    · by_cases hlt : q.1 < 2
      · have hne : (P 2).symm q ≠ 2 := by simpa [P] using hq2
        have hnadj : ¬ dbacLemma6CounterexampleGraph.adj 0 ((P 2).symm q) 2 := by
          simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply,
            dbacLemma6CounterexampleGraph]
          rintro ⟨_, h⟩
          have := h trivial
          omega
        rw [(dbacSync 8 1 1 P).byzInbox_of_not_adj B byz dbacLemma6CounterexampleGraph P 0
          (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) hne hnadj]
        simp [hlt]
      · have hadj : dbacLemma6CounterexampleGraph.adj 0 q 2 := ⟨hq2, fun _ => by omega⟩
        by_cases hq7 : q = 7
        · subst hq7
          have hbyz := (dbacSync 8 1 1 P).byzInbox_of_byz_adj B byz
            dbacLemma6CounterexampleGraph P 0
            (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) (by simp [B]) hadj
          simp only [P, PortNumbering.id_apply, Equiv.refl_apply, byz] at hbyz
          rw [hbyz]
          simp [x]
        · have hqB : q ∉ B := by simpa [B] using hq7
          have hhon := (dbacSync 8 1 1 P).byzInbox_of_honest_adj B byz
            dbacLemma6CounterexampleGraph P 0
            (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) hqB hadj
          simp only [P, PortNumbering.id_apply, Equiv.refl_apply, dbacSync_send, hst0,
            dbacReset_val, dbacReset_phase] at hhon
          rw [hhon]
          simp [hlt]
  have hst1_2 : (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 1 2).phase = 1 ∧
      (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 1 2).val = 1 := by
    have hstep : dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 1 2 =
        dbacUpdate 1 1 (dbacReset 1 2 (x 2) 0 none)
          ((dbacSync 8 1 1 P).byzInbox B byz dbacLemma6CounterexampleGraph P 0
            (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) 2) := by
      rw [dbacSt_succ, hst0]
    have hcard0 : (dbacReset 1 (2 : Fin 8) (x 2) 0 none).received.card < dbacQuorum 8 1 := by
      rw [dbacReset_received, dbacQuorum_eq]; simp
    rw [hstep]
    obtain ⟨_, hclt, hstay | hadv⟩ :=
      dbacUpdate_spec 1 1 (by rw [dbacQuorum_eq]; omega)
        ((dbacSync 8 1 1 P).byzInbox B byz dbacLemma6CounterexampleGraph P 0
          (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) 2) _ hcard0
    · exfalso
      obtain ⟨_, _, _, _, _, _, hall⟩ := hstay
      have hsub : ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) ⊆
          (dbacUpdate 1 1 (dbacReset 1 2 (x 2) 0 none)
            ((dbacSync 8 1 1 P).byzInbox B byz dbacLemma6CounterexampleGraph P 0
              (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x 0) 2)).received := by
        intro q hq
        have hqge : ¬ q.1 < 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hm := hinbox2 q
        simp only [hqge, ↓reduceIte] at hm
        exact hall q ⟨x q, 0⟩ hm (by simp [dbacReset_phase])
      have h6 := Finset.card_le_card hsub
      have hcard6 : ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)).card = 6 := by decide
      rw [dbacQuorum_eq] at hclt
      omega
    · obtain ⟨hp1, _, _, _, _, R, vals, hRcard, _, hRkeep, hRmem, hRval⟩ := hadv
      refine ⟨by simpa [dbacReset_phase] using hp1, ?_⟩
      have hR_sub : R ⊆ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by
        intro q hqR
        rcases hRmem q hqR with h0 | ⟨m, hm, _, _⟩
        · rw [dbacReset_received, Finset.mem_singleton] at h0
          subst h0; decide
        · rw [hinbox2 q] at hm
          by_cases hlt : q.1 < 2
          · simp [hlt] at hm
          · fin_cases q <;> simp at hlt ⊢
      have hR_eq : R = ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) := by
        refine Finset.eq_of_subset_of_card_le hR_sub ?_
        have : ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)).card = 6 := by decide
        rw [dbacQuorum_eq] at hRcard
        omega
      have hvals_eq : ∀ q ∈ R, vals q = x q := by
        intro q hqR
        rcases hRmem q hqR with h0 | ⟨m, hm, _, hmv⟩
        · have hq2 : q = 2 := by simpa [dbacReset_received] using h0
          subst hq2
          rw [hRkeep 2 h0, dbacReset_storedVal]
        · rw [hinbox2 q] at hm
          by_cases hlt : q.1 < 2
          · simp [hlt] at hm
          · simp only [hlt, ↓reduceIte] at hm
            rw [hmv, ← Option.some.inj hm]
      rw [hRval, Multiset.map_congr rfl fun q hq => hvals_eq q (Finset.mem_def.mpr hq), hR_eq]
      have hlist : (({2, 3, 4, 5, 6, 7} : Finset (Fin 8)).val.map x) =
          Multiset.ofList ([0, 1, 1, 1, 1, 1] : List ℝ) := by
        simp only [x]
        norm_num
        rfl
      rw [hlist, multisetMidTrim_coe]
      norm_num [midTrim, trimmed, sortLE, insertSorted]
  have hentry2 : dbacEntryRound 1 1 B byz dbacLemma6CounterexampleGraph P x 2 1 = 1 := by
    apply le_antisymm
    · exact dbacEntryRound_le 1 1 B byz dbacLemma6CounterexampleGraph P x 2 hst1_2.1.ge
    · by_contra hlt
      push Not at hlt
      have h0 : dbacEntryRound 1 1 B byz dbacLemma6CounterexampleGraph P x 2 1 = 0 := by omega
      have hph := dbacEntryRound_phase_eq 1 1 B byz dbacLemma6CounterexampleGraph P x (by omega)
        ⟨1, hst1_2.1.ge⟩
      rw [h0, hst0, dbacReset_phase] at hph
      omega
  have hrank0 : dbacStrictRank 1 1 B byz dbacLemma6CounterexampleGraph P x 0 2 = 0 := by
    rw [dbacStrictRank_eq_zero_iff]
    intro w hw
    simp only [zero_add, hentry2]
    have hw_reach : ∃ t, 1 ≤ (dbacSt 1 1 B byz dbacLemma6CounterexampleGraph P x t w).phase :=
      ⟨1 * 2, dbac_phase_progress 1 1 B byz dbacLemma6CounterexampleGraph P x (by omega) hG 1 w
        hw⟩
    have hph := dbacEntryRound_phase_eq 1 1 B byz dbacLemma6CounterexampleGraph P x (by omega)
      hw_reach
    by_contra hlt
    push Not at hlt
    have h0 : dbacEntryRound 1 1 B byz dbacLemma6CounterexampleGraph P x w 1 = 0 := by omega
    rw [h0, hst0, dbacReset_phase] at hph
    omega
  have hval2 : dbacPhaseVal 1 1 B byz dbacLemma6CounterexampleGraph P x 2 1 = 1 := by
    rw [← dbacSt_val_eq_dbacPhaseVal 1 1 B byz dbacLemma6CounterexampleGraph P x
      (by omega) hst1_2.1, hst1_2.2]
  refine ⟨hrank0, ?_⟩
  rw [hval2, hpivot0, hmax1, dbacSeqB_succ, dbacSeqB_zero]
  norm_num

end Papers.arxiv_2405_03017
