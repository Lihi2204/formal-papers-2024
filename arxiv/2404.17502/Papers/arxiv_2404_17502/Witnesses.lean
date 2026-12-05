module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17502.AnchoredIPM
public import Papers.arxiv_2404_17502.AsymmetricStreaming
public import Papers.arxiv_2404_17502.CellProbeLB
public import Papers.arxiv_2404_17502.Duval
public import Papers.arxiv_2404_17502.ExtendedIPM
public import Papers.arxiv_2404_17502.IPM
public import Papers.arxiv_2404_17502.PartitionSet
public import Papers.arxiv_2404_17502.PillarApps
public import Papers.arxiv_2404_17502.PillarModel
public import Papers.arxiv_2404_17502.ReadOnlyCPM
public import Papers.arxiv_2404_17502.ReadOnlyCPMBase
public import Papers.arxiv_2404_17502.StreamingLB
public import Papers.arxiv_2404_17502.Strings
public import Papers.arxiv_2404_17502.TauRuns

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses and Formalization-Note Counterexamples

Provides unconditional, non-degenerate intended-domain witnesses (under standard Lean axioms)
confirming that the headline structures, predicates, and theorem hypothesis bundles across all
sections of the formalization of *Internal Pattern Matching in Small Space and Applications*
(`arXiv:2404.17502`, CPM 2024) are jointly satisfiable on concrete non-trivial strings, cell-probe
decision trees, PILLAR programs, and streaming algorithms.

Also contains the concrete counterexample `claim62_visited_node_counterexample` documenting the
proof-step note in `README.md` (`## Formalization Notes`) regarding the visited-node sentence in
the proof of Claim 6.2 (`main.tex` line 601).

## Main definitions

* `claim62VisitedSubstrings`: exact simulation of the literal suffix-tree traversal described in
  `main.tex` lines 600–601, returning the list of visited substrings of `B`.

## Main results

* `witness_strings_and_duval`: non-degenerate witness for `IsPeriodic`, `minPeriod`,
  `IsRotationOcc`, and `duvalMinRotation`.
* `witness_tauRun`: non-degenerate `4`-run of length `14` in a length-`16` binary string.
* `witness_partitioning_anchored_ipm`: joint non-degenerate witness for `IsTauPartitioningSet`,
  `HasPeriodicAvoidance`, `AnchoredIPMQuery.Valid`, `IsAnchoredOcc`, `extendedIPMQuery`, and
  `ipmQuery` on a length-`49` binary string.
* `witness_cellProbe_lce_and_ipm`: concrete `LCECellProbeDS 4 1 0 4` and `IPMCellProbeDS 4 1 0 4`
  instances via `Cslib.CellProbe.ProbeTree.read`.
* `witness_streaming_ai_lcs_cpm`: concrete non-degenerate witnesses inhabiting
  `OneWayAIProtocol`, `RandomizedOneWayAI.Solves`, and the exact hypothesis bundles of
  `streaming_lcs_space_lower_bound` and `streaming_cpm_space_lower_bound`.
* `witness_pillar_and_approx_pm`: non-degenerate witness for `IsValidPillarOracle`,
  `PillarWindowAlgo`, and all five approximate pattern matching predicates (`IsHammingOcc`,
  `IsEditOcc`, `IsCircularHammingOcc`, `IsCircularEditOcc`, `IsWildcardHammingOcc`).
* `witness_asymmetric_streaming_and_readonly_cpm`: non-degenerate witness for
  `IsTMaximalCommonSubstring`, `IsMaximalRhoAP`, and `thm_readonly_cpm`.
* `claim62_visited_node_counterexample`: concrete disproof (`|A| = 6`, `|B| = 10`) of the literal
  visited-node characterization in the proof of Claim 6.2 (`main.tex` line 601).
-/

public section

namespace Papers.arxiv_2404_17502

open Cslib Cslib.CellProbe Cslib.Streaming

section StringsAndDuvalWitness

/-- Non-degenerate witness for periodicity, circular occurrences, and Duval's minimal rotation
(`Fact 2.1`, `Fact 2.5`). -/
theorem witness_strings_and_duval :
    IsPeriodic ([0, 1, 0, 1, 0, 1] : List ℕ) ∧
    minPeriod ([0, 1, 0, 1, 0, 1] : List ℕ) = 2 ∧
    IsRotationOcc ([0, 1, 2, 3] : List ℕ) [2, 3, 0, 1, 2, 3] 0 ∧
    ([1, 0, 1, 1, 0, 1] : List ℕ).rotate (duvalMinRotation ([1, 0, 1, 1, 0, 1] : List ℕ)).1 =
      [0, 1, 1, 0, 1, 1] := by
  have hper2 : IsPeriod ([0, 1, 0, 1, 0, 1] : List ℕ) 2 := by
    refine ⟨by omega, fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  have hnot1 : ¬ IsPeriod ([0, 1, 0, 1, 0, 1] : List ℕ) 1 := by
    intro h
    have h0 := h.2 0 (by decide)
    exact absurd h0 (by decide)
  have hmp : minPeriod ([0, 1, 0, 1, 0, 1] : List ℕ) = 2 := by
    have hle := minPeriod_le_of_isPeriod hper2
    have hpos := minPeriod_pos (by decide : ([0, 1, 0, 1, 0, 1] : List ℕ) ≠ [])
    have hmp_per := isPeriod_minPeriod (by decide : ([0, 1, 0, 1, 0, 1] : List ℕ) ≠ [])
    by_cases h1 : minPeriod ([0, 1, 0, 1, 0, 1] : List ℕ) = 1
    · rw [h1] at hmp_per; exact absurd hmp_per hnot1
    · omega
  refine ⟨⟨by decide, by rw [hmp]; decide⟩, hmp, ?_, ?_⟩
  · refine ⟨2, by decide, fun _ => by decide, by decide, by decide⟩
  · have hsp := duvalMinRotation_spec (w := ([1, 0, 1, 1, 0, 1] : List ℕ)) (by decide)
    have hmin_le : minRotation ([1, 0, 1, 1, 0, 1] : List ℕ) ≤ [0, 1, 1, 0, 1, 1] := by
      have hrot : ([1, 0, 1, 1, 0, 1] : List ℕ).rotate 1 = [0, 1, 1, 0, 1, 1] := by decide
      rw [← hrot]; exact minRotation_le_rotate _ 1
    have hle_min : [0, 1, 1, 0, 1, 1] ≤ minRotation ([1, 0, 1, 1, 0, 1] : List ℕ) := by
      have hrot_ex := minRotation_is_rotation ([1, 0, 1, 1, 0, 1] : List ℕ)
      rcases hrot_ex with ⟨k, hkeq⟩
      rw [hkeq, ← List.rotate_mod]
      have hk_lt : k % ([1, 0, 1, 1, 0, 1] : List ℕ).length < 6 := Nat.mod_lt k (by decide)
      have hkn : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
        simp at hk_lt; omega
      change [0, 1, 1, 0, 1, 1] ≤ ([1, 0, 1, 1, 0, 1] : List ℕ).rotate (k % 6)
      rcases hkn with hk | hk | hk | hk | hk | hk <;> (rw [hk]; decide)
    exact hsp.2.1.trans (le_antisymm hmin_le hle_min)

end StringsAndDuvalWitness

section TauRunAndIPMWitness

/-- Non-degenerate `4`-run `S[1 .. 15)` of length `14 > 3 * 4` and period `1` inside a length-`16`
binary string (`Definition 3.4`). -/
theorem witness_tauRun :
    let S : List Bool := [false] ++ List.replicate 14 true ++ [false]
    IsTauRun S 4 1 15 := by
  let S : List Bool := [false] ++ List.replicate 14 true ++ [false]
  have hSlen : S.length = 16 := by decide
  have hslice_mid : slice S 1 15 = List.replicate 14 true := by decide
  have hper1 : IsPeriod (slice S 1 15) 1 := by
    rw [hslice_mid]
    refine ⟨by omega, fun i hi => ?_⟩
    rw [List.length_replicate] at hi
    rw [List.getElem?_replicate, List.getElem?_replicate, ite_eq_left (by omega),
      ite_eq_left (by omega)]
  have hmp_mid : minPeriod (slice S 1 15) = 1 := by
    have hle := minPeriod_le_of_isPeriod hper1
    have hne : slice S 1 15 ≠ [] := by rw [hslice_mid]; decide
    have hpos := minPeriod_pos hne
    omega
  refine ⟨by omega, by change 15 ≤ S.length; omega, by omega, by rw [hmp_mid],
    fun _ => ?_, fun _ => ?_⟩
  · intro heq
    rw [hmp_mid] at heq
    have hne0 : slice S 0 15 ≠ [] := by decide
    have hp := isPeriod_minPeriod hne0
    rw [heq] at hp
    have h0 := hp.2 0 (by decide)
    exact absurd h0 (by decide)
  · intro heq
    rw [hmp_mid] at heq
    have hne1 : slice S 1 16 ≠ [] := by decide
    have hp := isPeriod_minPeriod hne1
    rw [heq] at hp
    have h13 := hp.2 13 (by decide)
    exact absurd h13 (by decide)

/-- Joint non-degenerate intended-domain witness for `IsTauPartitioningSet`, `HasPeriodicAvoidance`,
`AnchoredIPMQuery.Valid`, `IsAnchoredOcc`, `extendedIPMQuery`, and `ipmQuery` on the concrete
length-`49` binary string `caseICexStr` with `τ = 4`. -/
theorem witness_partitioning_anchored_ipm :
    IsTauPartitioningSet caseICexStr 4 caseICexSet ∧
    HasPeriodicAvoidance caseICexStr 4 caseICexSet ∧
    AnchoredIPMQuery.Valid caseICexStr caseICexSet ⟨0, 4, 25, 0, 49, none⟩ ∧
    IsAnchoredOcc caseICexStr caseICexSet ⟨0, 4, 25, 0, 49, none⟩ 0 ∧
    (extendedIPMQuery caseICexStr 4 caseICexSet 0 25 0 49 none).isSome ∧
    (ipmQuery caseICexStr 20 caseICexSet 0 25 0 49).1.mem 0 := by
  have hcex := caseI_literal_counterexample
  have hP : IsTauPartitioningSet caseICexStr 4 caseICexSet := hcex.1
  have havoid : HasPeriodicAvoidance caseICexStr 4 caseICexSet := hcex.2.1
  have hlen49 : caseICexStr.length = 49 := by decide
  have hlen25 : (slice caseICexStr 0 25).length = 25 := by decide
  have h4mem : 4 ∈ caseICexSet := by decide
  have hqvalid : AnchoredIPMQuery.Valid caseICexStr caseICexSet ⟨0, 4, 25, 0, 49, none⟩ := by
    rw [AnchoredIPMQuery.valid_iff]
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega, h4mem⟩
  have hanc : IsAnchoredOcc caseICexStr caseICexSet ⟨0, 4, 25, 0, 49, none⟩ 0 := by
    rw [isAnchoredOcc_iff]
    dsimp only
    refine ⟨by omega, by simp, ?_, ?_⟩
    · refine ⟨by simp [hlen49], ?_⟩
      simp
    · simpa using h4mem
  have hext : (extendedIPMQuery caseICexStr 4 caseICexSet 0 25 0 49 none).isSome := by
    have hsp := extendedIPMQuery_spec (a := none) hP havoid (Nat.zero_le 25) (by omega)
      (Nat.zero_le 49) (by omega) (by simp [hlen49])
    cases hres : extendedIPMQuery caseICexStr 4 caseICexSet 0 25 0 49 none with
    | some j => simp
    | none =>
      exfalso
      apply hsp.2 hres 0 (Nat.zero_le _) (by simp)
      refine ⟨by simp [hlen49], ?_⟩
      simp
  have hipm : (ipmQuery caseICexStr 20 caseICexSet 0 25 0 49).1.mem 0 := by
    have hsp := (ipmQuery_spec (τ := 20) (p := 0) (p' := 25) (t := 0) (t' := 49)
      hP havoid (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega)).1 0
    refine hsp.mpr ⟨Nat.zero_le _, by omega, ?_⟩
    refine ⟨by rw [hlen25, hlen49]; omega, ?_⟩
    rw [hlen25, Nat.zero_add]
  exact ⟨hP, havoid, hqvalid, hanc, hext, hipm⟩

end TauRunAndIPMWitness

section CellProbeWitness

/-- Read the first `k ≤ n` cells of memory `m : Mem n w` sequentially using `k` probes and pass the
recovered tuple `Fin k → Fin (2 ^ w)` to continuation `cont`. -/
private def readPrefixCells {n w : ℕ} {β : Type} :
    (k : ℕ) → k ≤ n → ((Fin k → Fin (2 ^ w)) → ProbeTree n w β) → ProbeTree n w β
  | 0, _, cont => cont Fin.elim0
  | k + 1, hk, cont =>
    readPrefixCells k (by omega) fun acc =>
      ProbeTree.read ⟨k, hk⟩ >>= fun v =>
        cont (Fin.snoc acc v)

private lemma readPrefixCells_spec {n w : ℕ} {β : Type} (m : Mem n w) :
    ∀ (k : ℕ) (hk : k ≤ n) (cont : (Fin k → Fin (2 ^ w)) → ProbeTree n w β),
      (readPrefixCells k hk cont).run m = (cont (fun i => m ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).run m ∧
      (readPrefixCells k hk cont).probes m =
        k + (cont (fun i => m ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).probes m := by
  intro k
  induction k with
  | zero =>
    intro hk cont
    have heq : (Fin.elim0 : Fin 0 → Fin (2 ^ w)) = fun i => m ⟨i.1, lt_of_lt_of_le i.2 hk⟩ :=
      funext fun i => Fin.elim0 i
    simp [readPrefixCells, heq]
  | succ k ih =>
    intro hk cont
    have hih := ih (by omega) (fun acc => ProbeTree.read ⟨k, hk⟩ >>= fun v => cont (Fin.snoc acc v))
    have hsnoc : Fin.snoc (fun i : Fin k => m ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) (m ⟨k, hk⟩) =
        fun i : Fin (k + 1) => m ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by
      funext i
      by_cases hi : i.1 < k
      · simp [Fin.snoc, hi]
      · have hik : i.1 = k := by omega
        have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
        subst hi_eq
        simp [Fin.snoc]
    constructor
    · rw [readPrefixCells, hih.1, ProbeTree.run_bind, ProbeTree.run_read, hsnoc]
    · rw [readPrefixCells, hih.2, ProbeTree.probes_bind, ProbeTree.probes_read,
        ProbeTree.run_read]
      dsimp only
      rw [hsnoc]
      omega

private lemma boolOfCell_inputMem {n w : ℕ} (hw : 1 ≤ w) (S : Fin n → Bool) (i : Fin n) :
    decide ((inputMemOfBool hw S i).1 = 1) = S i :=
  decide_inputMemOfBool_val_eq_one hw S i

/-- Non-degenerate intended-domain witness inhabiting both `LCECellProbeDS 4 1 0 4` and
`IPMCellProbeDS 4 1 0 4` (confirming Lemma 3.8 and `bille_lce_cellProbe_lb` have non-empty
domains with `n = 4 ≥ 2`). -/
theorem witness_cellProbe_lce_and_ipm :
    Nonempty (LCECellProbeDS 4 1 0 4) ∧ Nonempty (IPMCellProbeDS 4 1 0 4) := by
  let lceCont : ℕ → ℕ → (Fin 4 → Fin (2 ^ 1)) → ProbeTree 4 1 ℕ :=
    fun i j cells => pure (lce (boolListOfFun fun k => decide ((cells k).1 = 1)) i j)
  let lceDS : LCECellProbeDS 4 1 0 4 :=
    { preprocess := fun _ => Fin.elim0
      query := fun _ i j => readPrefixCells 4 le_rfl (lceCont i j)
      probes_le := fun hw S i j _ _ => by
        have h := (readPrefixCells_spec (inputMemOfBool hw S) 4 le_rfl (lceCont i j)).2
        rw [h]; simp [lceCont]
      correct := fun hw S i j _ _ => by
        have h := (readPrefixCells_spec (inputMemOfBool hw S) 4 le_rfl (lceCont i j)).1
        have hS : (fun k : Fin 4 => decide ((inputMemOfBool hw S k).1 = 1)) = S :=
          funext (boolOfCell_inputMem hw S)
        rw [ProbeTree.eval, h]
        simp [lceCont, hS] }
  let ipmCont : ℕ → ℕ → ℕ → ℕ → (Fin 4 → Fin (2 ^ 1)) → ProbeTree 4 1 (Option ArithProg) :=
    fun p p' t t' cells =>
      let L := boolListOfFun fun k => decide ((cells k).1 = 1)
      let ap := ipmSmallPattern L p p' t t'
      pure (if ap.count = 0 then none else some { ap with start := ap.start - t })
  let ipmDS : IPMCellProbeDS 4 1 0 4 :=
    { preprocess := fun _ => Fin.elim0
      query := fun _ p p' t t' => readPrefixCells 4 le_rfl (ipmCont p p' t t')
      read_only := fun hw S p p' t t' _ _ _ _ _ => by
        have h := (readPrefixCells_spec (inputMemOfBool hw S) 4 le_rfl (ipmCont p p' t t')).1
        rw [ProbeTree.nextMem, h]; simp [ipmCont]
      probes_le := fun hw S p p' t t' _ _ _ _ _ => by
        have h := (readPrefixCells_spec (inputMemOfBool hw S) 4 le_rfl (ipmCont p p' t t')).2
        rw [h]; simp [ipmCont]
      correct := fun hw S p p' t t' hp hp' ht ht' hshort => by
        have h := (readPrefixCells_spec (inputMemOfBool hw S) 4 le_rfl (ipmCont p p' t t')).1
        have hS : (fun k : Fin 4 => decide ((inputMemOfBool hw S k).1 = 1)) = S :=
          funext (boolOfCell_inputMem hw S)
        rw [ProbeTree.eval, h]
        simp only [ipmCont, ProbeTree.run_pure, hS]
        set L := boolListOfFun S
        have hLlen : L.length = 4 := boolListOfFun_length S
        have hsp := ipmSmallPattern_spec (S := L) hp (by omega) ht (by omega) hshort
        have hocc_iff : ∀ x,
            OccursAt (slice L p p') (slice L t t') x ↔
            t ≤ t + x ∧ t + x + (p' - p) ≤ t' ∧ OccursAt (slice L p p') L (t + x) := by
          intro x
          rw [occursAt_iff, occursAt_iff, slice_length L (by omega), slice_length L (by omega)]
          constructor
          · rintro ⟨hlen, heq⟩
            rw [slice_slice L (by omega)] at heq
            refine ⟨by omega, by omega, by omega, ?_⟩
            rw [Nat.add_assoc]
            exact heq
          · rintro ⟨_, hfit, _, heq⟩
            refine ⟨by omega, ?_⟩
            rw [slice_slice L (by omega), ← Nat.add_assoc]
            exact heq
        set ap := ipmSmallPattern L p p' t t'
        by_cases hc0 : ap.count = 0
        · simp only [hc0, ↓reduceIte]
          intro x hx
          have hmem := (hsp (t + x)).mpr ((hocc_iff x).mp hx)
          obtain ⟨k, hk, _⟩ := hmem
          omega
        · simp only [hc0, ↓reduceIte]
          have hstart_ge : t ≤ ap.start := by
            have hm : ap.mem ap.start := ⟨0, by omega, by simp⟩
            exact ((hsp ap.start).mp hm).1
          intro x
          rw [hocc_iff x, ← hsp (t + x), ArithProg.mem_iff, ArithProg.mem_iff]
          dsimp only
          constructor
          · rintro ⟨k, hk, hkx⟩
            exact ⟨k, hk, by omega⟩
          · rintro ⟨k, hk, hkx⟩
            exact ⟨k, hk, by omega⟩ }
  exact ⟨⟨lceDS⟩, ⟨ipmDS⟩⟩

end CellProbeWitness

section StreamingLBWitness

/-- Bounded buffer storing a prefix of length `≤ L` of a `Fin 3` stream, with finite state space
`Fin (L + 1) × (Fin L → Fin 3)` of cardinality `(L + 1) * 3 ^ L`. -/
private abbrev BufState (L : ℕ) : Type := Fin (L + 1) × (Fin L → Fin 3)

private def bufInit (L : ℕ) : BufState L := (⟨0, Nat.zero_lt_succ L⟩, fun _ => 0)

private def bufUpdate (L : ℕ) (st : BufState L) (x : Fin 3) : BufState L :=
  if h : st.1.1 < L then
    (⟨st.1.1 + 1, by omega⟩, Function.update st.2 ⟨st.1.1, h⟩ x)
  else st

private def bufToList {L : ℕ} (st : BufState L) : List (Fin 3) :=
  List.ofFn fun i : Fin st.1.1 => st.2 ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ st.1.2)⟩

private lemma bufFoldl_toList {L : ℕ} (s : List (Fin 3)) (hs : s.length ≤ L) :
    bufToList (s.foldl (bufUpdate L) (bufInit L)) = s := by
  have hgen : ∀ (t : List (Fin 3)) (st : BufState L),
      st.1.1 + t.length ≤ L →
      bufToList (t.foldl (bufUpdate L) st) = bufToList st ++ t := by
    intro t
    induction t with
    | nil => intro st _; simp
    | cons x xs ih =>
      intro st hlen
      simp only [List.foldl_cons]
      have hlt : st.1.1 < L := by simp at hlen; omega
      have hupd : bufUpdate L st x =
          (⟨st.1.1 + 1, by omega⟩, Function.update st.2 ⟨st.1.1, hlt⟩ x) := dite_eq_left hlt
      rw [hupd, ih _ (by simp at hlen ⊢; omega)]
      have hstep : bufToList (L := L)
          (⟨st.1.1 + 1, by omega⟩, Function.update st.2 ⟨st.1.1, hlt⟩ x) =
          bufToList st ++ [x] := by
        apply List.ext_getElem?
        intro i
        dsimp only [bufToList]
        by_cases hi : i < st.1.1
        · rw [List.getElem?_append_left (by simp [hi]), List.getElem?_ofFn, List.getElem?_ofFn,
            dite_eq_left (by omega), dite_eq_left hi]
          have hne : (⟨i, by omega⟩ : Fin L) ≠ ⟨st.1.1, hlt⟩ := by
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          simp [Function.update_of_ne hne]
        · by_cases heq : i = st.1.1
          · subst heq
            rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self,
              List.getElem?_ofFn, dite_eq_left (by omega)]
            simp
          · rw [List.getElem?_ofFn, dite_eq_right (by omega),
              List.getElem?_eq_none (by simp; omega)]
      rw [hstep, List.append_assoc, List.singleton_append]
  have h0 := hgen s (bufInit L) (by simpa [bufInit] using hs)
  have hnil : bufToList (bufInit L) = [] := by simp [bufToList, bufInit]
  simpa [hnil] using h0

/-- Joint non-degenerate intended-domain witness inhabiting `OneWayAIProtocol 4 4`,
`RandomizedOneWayAI.Solves 0`, and the exact hypothesis bundles of Theorems 5.2 and 5.3
(`streaming_lcs_space_lower_bound` with `n = 2, b = 20, ε = 0`, and
`streaming_cpm_space_lower_bound` with `m = 2, b = 20, ε = 0`). -/
theorem witness_streaming_ai_lcs_cpm :
    (∃ μ : RandomizedOneWayAI 4 4, μ.Solves 0) ∧
    (∃ (σ : Type) (μ : Cslib.Streaming.Randomized σ (Fin 3) ℕ),
      (0 : ℝ) ≤ 2⁻¹ ∧
      μ.SpaceLE 5 20 ∧
      ∀ (A B : List (Fin 3)), A.length = 5 → B.length ≤ 5 →
        μ.errorProb (fun s ans => s = A ++ B → ans = lcsLen A B) (A ++ B) ≤ 0) ∧
    (∃ (σ : Type) (μ : Cslib.Streaming.Randomized σ (Fin 3) Bool),
      (0 : ℝ) ≤ 2⁻¹ ∧
      μ.SpaceLE 6 20 ∧
      ∀ (A B : List (Fin 3)), A.length = 3 → 3 ≤ B.length → B.length ≤ 5 →
        μ.errorProb
          (fun s ans => s = A ++ B → ans = true ↔ IsRotationOcc A B (B.length - A.length))
          (A ++ B) ≤ 0) := by
  have h1 : ∃ μ : RandomizedOneWayAI 4 4, μ.Solves 0 := by
    let π : OneWayAIProtocol 4 4 := { alice := fun S => S, bob := fun msg i _ => msg i }
    refine ⟨PMF.pure π, fun S i => ?_⟩
    have hnot : ¬ π.errs S i := by rw [OneWayAIProtocol.errs_iff]; simp [π]
    rw [RandomizedOneWayAI.errorProb_pure_eq_zero π S i hnot]
  have h2 : ∃ (σ : Type) (μ : Cslib.Streaming.Randomized σ (Fin 3) ℕ),
      (0 : ℝ) ≤ 2⁻¹ ∧ μ.SpaceLE 5 20 ∧
      ∀ (A B : List (Fin 3)), A.length = 5 → B.length ≤ 5 →
        μ.errorProb (fun s ans => s = A ++ B → ans = lcsLen A B) (A ++ B) ≤ 0 := by
    let alg : Cslib.Streaming.Algorithm (BufState 10) (Fin 3) ℕ :=
      { init := bufInit 10
        update := bufUpdate 10
        output := fun st =>
          let s := bufToList st
          lcsLen (s.take 5) (s.drop 5) }
    have hcard : Fintype.card (BufState 10) ≤ 2 ^ 20 := by
      simp [BufState]
    have hspace : Cslib.Streaming.Randomized.SpaceLE (PMF.pure alg) 5 20 :=
      Cslib.Streaming.Randomized.spaceLE_pure (Cslib.Streaming.Algorithm.spaceLE_of_card_le hcard)
    refine ⟨BufState 10, PMF.pure alg, by norm_num, hspace, fun A B hA hB => ?_⟩
    have hrun : alg.run (A ++ B) = lcsLen A B := by
      have hlen : (A ++ B).length ≤ 10 := by rw [List.length_append]; omega
      have hbuf : bufToList (alg.state (A ++ B)) = A ++ B := bufFoldl_toList (A ++ B) hlen
      dsimp only [Cslib.Streaming.Algorithm.run, alg]
      rw [hbuf, List.take_left' hA, List.drop_left' hA]
    dsimp only [Cslib.Streaming.Randomized.errorProb]
    simp [PMF.toOuterMeasure_pure_apply, hrun]
  have h3 : ∃ (σ : Type) (μ : Cslib.Streaming.Randomized σ (Fin 3) Bool),
      (0 : ℝ) ≤ 2⁻¹ ∧ μ.SpaceLE 6 20 ∧
      ∀ (A B : List (Fin 3)), A.length = 3 → 3 ≤ B.length → B.length ≤ 5 →
        μ.errorProb
          (fun s ans => s = A ++ B → ans = true ↔ IsRotationOcc A B (B.length - A.length))
          (A ++ B) ≤ 0 := by
    classical
    let alg : Cslib.Streaming.Algorithm (BufState 8) (Fin 3) Bool :=
      { init := bufInit 8
        update := bufUpdate 8
        output := fun st =>
          let s := bufToList st
          let A := s.take 3
          let B := s.drop 3
          decide (IsRotationOcc A B (B.length - A.length)) }
    have hcard : Fintype.card (BufState 8) ≤ 2 ^ 20 := by
      simp [BufState]
    have hspace : Cslib.Streaming.Randomized.SpaceLE (PMF.pure alg) 6 20 :=
      Cslib.Streaming.Randomized.spaceLE_pure (Cslib.Streaming.Algorithm.spaceLE_of_card_le hcard)
    refine ⟨BufState 8, PMF.pure alg, by norm_num, hspace, fun A B hA hB1 hB2 => ?_⟩
    have hrun : alg.run (A ++ B) = true ↔ IsRotationOcc A B (B.length - A.length) := by
      have hlen : (A ++ B).length ≤ 8 := by rw [List.length_append]; omega
      have hbuf : bufToList (alg.state (A ++ B)) = A ++ B := bufFoldl_toList (A ++ B) hlen
      dsimp only [Cslib.Streaming.Algorithm.run, alg]
      rw [hbuf, List.take_left' hA, List.drop_left' hA]
      simp
    dsimp only [Cslib.Streaming.Randomized.errorProb]
    simp [PMF.toOuterMeasure_pure_apply, hrun]
  exact ⟨h1, h2, h3⟩

end StreamingLBWitness

section PillarAndApproxPMWitness

/-- Non-degenerate witness inhabiting `IsValidPillarOracle`, `PillarWindowAlgo`, and all five
approximate pattern matching predicates (`IsHammingOcc`, `IsEditOcc`, `IsCircularHammingOcc`,
`IsCircularEditOcc`, `IsWildcardHammingOcc`) with strictly non-trivial distance `1`, non-trivial
rotation `Δ = 2`, and explicit wildcards. -/
theorem witness_pillar_and_approx_pm :
    IsValidPillarOracle (fun _ : Fin 1 => caseICexStr)
      (singleStringReadOnlyOracle caseICexStr 20 caseICexSet) ∧
    Nonempty (PillarWindowAlgo ℕ (ULift ℕ)) ∧
    IsHammingOcc ([0, 1, 2, 3] : List ℕ) [9, 0, 1, 7, 3, 9] 1 1 ∧
    IsEditOcc ([0, 1, 2, 3] : List ℕ) [9, 0, 1, 3, 9] 1 1 4 ∧
    IsCircularHammingOcc ([0, 1, 2, 3] : List ℕ) [9, 2, 3, 0, 7, 9] 1 1 ∧
    IsCircularEditOcc ([0, 1, 2, 3] : List ℕ) [9, 2, 3, 1, 9] 1 1 4 ∧
    IsWildcardHammingOcc ([some 0, none, some 2, some 3] : List (Option ℕ))
      [9, 0, 8, 7, 3, 9] 1 1 := by
  have hcex := caseI_literal_counterexample
  have hor : IsValidPillarOracle (fun _ : Fin 1 => caseICexStr)
      (singleStringReadOnlyOracle caseICexStr 20 caseICexSet) :=
    singleStringReadOnlyOracle_valid hcex.1 hcex.2.1
  let alg : PillarWindowAlgo ℕ (ULift ℕ) :=
    { prog := fun hP hW => pExtract hP 0 1 fun _ => pLCE hP hW fun l => .pure (ULift.up l)
      opBound := 2
      opBound_spec := fun oracle hP hW => by
        have hcnt : countPillarOps oracle
            (pExtract hP 0 1 fun _ => pLCE hP hW fun l => .pure (ULift.up l)) =
            { extract := 1, access := 0, length := 0, lce := 1, lceRev := 0, ipm := 0 } := rfl
        rw [hcnt]; decide }
  have hHam : IsHammingOcc ([0, 1, 2, 3] : List ℕ) [9, 0, 1, 7, 3, 9] 1 1 := by
    refine ⟨by decide, ?_⟩
    decide
  have hEdit : IsEditOcc ([0, 1, 2, 3] : List ℕ) [9, 0, 1, 3, 9] 1 1 4 := by
    refine ⟨by omega, by decide, ?_⟩
    have hsl : slice ([9, 0, 1, 3, 9] : List ℕ) 1 4 = [0, 1, 3] := by decide
    rw [hsl]
    decide
  have hCircHam : IsCircularHammingOcc ([0, 1, 2, 3] : List ℕ) [9, 2, 3, 0, 7, 9] 1 1 := by
    refine ⟨2, by decide, fun _ => by decide, ?_⟩
    have hrot : ([0, 1, 2, 3] : List ℕ).rotate 2 = [2, 3, 0, 1] := by decide
    rw [hrot]
    refine ⟨by decide, by decide⟩
  have hCircEdit : IsCircularEditOcc ([0, 1, 2, 3] : List ℕ) [9, 2, 3, 1, 9] 1 1 4 := by
    refine ⟨2, by decide, fun _ => by decide, ?_⟩
    have hrot : ([0, 1, 2, 3] : List ℕ).rotate 2 = [2, 3, 0, 1] := by decide
    have hsl : slice ([9, 2, 3, 1, 9] : List ℕ) 1 4 = [2, 3, 1] := by decide
    rw [hrot]
    refine ⟨by omega, by decide, ?_⟩
    rw [hsl]
    decide
  have hWild : IsWildcardHammingOcc ([some 0, none, some 2, some 3] : List (Option ℕ))
      [9, 0, 8, 7, 3, 9] 1 1 := by
    refine ⟨by decide, by decide⟩
  exact ⟨hor, ⟨alg⟩, hHam, hEdit, hCircHam, hCircEdit, hWild⟩

end PillarAndApproxPMWitness

section StreamingAndReadOnlyWitness

/-- Non-degenerate witness inhabiting `IsTMaximalCommonSubstring`, `IsMaximalRhoAP`, and
`thm_readonly_cpm` (`Section 6` and `Section 7`). -/
theorem witness_asymmetric_streaming_and_readonly_cpm :
    IsTMaximalCommonSubstring ([0, 1, 2, 3] : List ℕ) [9, 1, 2, 8] 1 3 ∧
    IsMaximalRhoAP ([0, 1] : List ℕ) [0, 1, 0, 1, 0, 1] 2 0 4 ∧
    (∃ (pre : Fin 4 → PiecePrecomp) (st : WindowState),
      totalStateWords pre st ≤ 1020 ∧
      checkWindowPos ([0, 1, 2, 3] : List ℕ) [2, 3, 0, 1, 2, 3, 0] pre st 4 = true) := by
  have hTmax : IsTMaximalCommonSubstring ([0, 1, 2, 3] : List ℕ) [9, 1, 2, 8] 1 3 := by
    refine ⟨by omega, by decide, ?_, ?_, ?_⟩
    · refine ⟨[0], [3], by decide⟩
    · intro _ h
      obtain ⟨l, r, hlr⟩ := h
      have hmem : (9 : ℕ) ∈ ([0, 1, 2, 3] : List ℕ) := by
        rw [← hlr, slice_eq_drop_take]; simp
      exact absurd hmem (by decide)
    · intro _ h
      obtain ⟨l, r, hlr⟩ := h
      have hmem : (8 : ℕ) ∈ ([0, 1, 2, 3] : List ℕ) := by
        rw [← hlr, slice_eq_drop_take]; simp
      exact absurd hmem (by decide)
  have hAP : IsMaximalRhoAP ([0, 1] : List ℕ) [0, 1, 0, 1, 0, 1] 2 0 4 := by
    refine ⟨by omega, by omega, by decide, ?_, ?_, ?_⟩
    · intro x hxr _ hdvd
      have hx : x = 0 ∨ x = 2 ∨ x = 4 := by
        obtain ⟨k, hk⟩ := hdvd; omega
      rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro hle
      omega
    · intro hocc
      have h1 := hocc.1
      simp at h1
  have hRO : ∃ (pre : Fin 4 → PiecePrecomp) (st : WindowState),
      totalStateWords pre st ≤ 1020 ∧
      checkWindowPos ([0, 1, 2, 3] : List ℕ) [2, 3, 0, 1, 2, 3, 0] pre st 4 = true := by
    obtain ⟨pre, st, hwords, _, hchk⟩ :=
      thm_readonly_cpm ([0, 1, 2, 3] : List ℕ) [2, 3, 0, 1, 2, 3, 0] (by decide) (by decide)
    refine ⟨pre, st, hwords, (hchk 4 (by decide) (by decide)).mpr ?_⟩
    exact ⟨2, by decide, fun _ => by decide, by decide, by decide⟩
  exact ⟨hTmax, hAP, hRO⟩

end StreamingAndReadOnlyWitness

section Claim62Counterexample

/-- Fuel-bounded recursive simulation of the literal suffix-tree walk in the proof of Claim 6.2
(`main.tex` lines 600–601): starting at `(i, j) = (0, 0)` (current substring `B[i .. j)`), each step
records `B[i .. j)`, extends `j → j + 1` if `B[i .. j + 1)` occurs in `A`, otherwise advances both
`i, j` when `i = j` (at root), or advances `i → i + 1` (suffix link / weighted ancestor jump). -/
@[expose] def claim62WalkAux {α : Type*} [DecidableEq α] (A B : List α) :
    ℕ → ℕ → ℕ → List (List α)
  | 0, i, j => [slice B i j]
  | fuel + 1, i, j =>
    let cur := slice B i j
    if j < B.length then
      if slice B i (j + 1) <:+: A then
        cur :: claim62WalkAux A B fuel i (j + 1)
      else if i = j then
        cur :: claim62WalkAux A B fuel (i + 1) (j + 1)
      else
        cur :: claim62WalkAux A B fuel (i + 1) j
    else [cur]

/-- List of all substrings of `B` corresponding to nodes visited by the literal suffix-tree
traversal of `main.tex` lines 600–601 on inputs `(A, B)`. -/
@[expose] def claim62VisitedSubstrings {α : Type*} [DecidableEq α] (A B : List α) : List (List α) :=
  claim62WalkAux A B (2 * B.length + 1) 0 0

/-- Concrete counterexample to the proof sentence in Claim 6.2 (`main.tex` line 601:
*"The LCSu of A and B is the depth of the deepest visited node that corresponds to a suffix of A"*):
for `A = [0, 1, 2, 3, 1, 2]` (`a = 6`) and `B = [0, 1, 2, 3, 4, 4, 4, 4, 4, 4]` (`b = 10`,
satisfying `a < b < a^2`), every visited substring in `claim62VisitedSubstrings A B` that is a
suffix of `A` is empty (depth `0`), whereas `lcSufLen A B = 2` (witnessed by suffix `[1, 2]` of `A`
occurring at `B[1 .. 3)`, which is a proper prefix / ancestor of the visited node `[1, 2, 3]`).
Claim 6.2 itself remains true and is proved unconditionally via `twoPointerScan_spec` using
suffix-link ancestor precomputation `maxCommonSuffixOfA`. -/
theorem claim62_visited_node_counterexample :
    let A : List ℕ := [0, 1, 2, 3, 1, 2]
    let B : List ℕ := [0, 1, 2, 3, 4, 4, 4, 4, 4, 4]
    A.length = 6 ∧ B.length = 10 ∧ A.length < B.length ∧ B.length < A.length ^ 2 ∧
    lcSufLen A B = 2 ∧
    ∀ v ∈ claim62VisitedSubstrings A B, v <:+ A → v.length = 0 := by
  let A : List ℕ := [0, 1, 2, 3, 1, 2]
  let B : List ℕ := [0, 1, 2, 3, 4, 4, 4, 4, 4, 4]
  have hge2 : 2 ≤ lcSufLen A B := by
    apply le_lcSufLen_of_isInfix (by decide)
    exact ⟨[0], [3, 4, 4, 4, 4, 4, 4], by decide⟩
  have hle2 : lcSufLen A B ≤ 2 := by
    by_contra hgt
    have hinf := lcSufLen_isInfix A B
    have hleA := lcSufLen_le A B
    have h3 : slice A (A.length - 3) A.length <:+: B := by
      have hsub : slice A (A.length - 3) A.length <:+:
          slice A (A.length - lcSufLen A B) A.length := by
        have h1 : slice A (A.length - lcSufLen A B) (A.length - 3) ++
            slice A (A.length - 3) A.length =
            slice A (A.length - lcSufLen A B) A.length :=
          slice_append_slice A (by omega) (by omega)
        exact ⟨slice A (A.length - lcSufLen A B) (A.length - 3), [], by simpa using h1⟩
      exact hsub.trans hinf
    have h3eq : slice A (A.length - 3) A.length = [3, 1, 2] := by decide
    rw [h3eq] at h3
    exact absurd h3 (by decide)
  have hvis : ∀ v ∈ claim62VisitedSubstrings A B, v <:+ A → v.length = 0 := by
    decide
  exact ⟨by decide, by decide, by decide, by decide, le_antisymm hle2 hge2, hvis⟩

end Claim62Counterexample

end Papers.arxiv_2404_17502
