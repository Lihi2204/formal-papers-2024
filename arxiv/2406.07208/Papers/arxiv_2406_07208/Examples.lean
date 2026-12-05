module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hielke Walinga, Robert Baumgartner, Sicco
   Verwer, "Database-assisted automata learning", arXiv:2406.07208,
   https://arxiv.org/abs/2406.07208. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2406_07208.Algorithm
public import Papers.arxiv_2406_07208.CharacteristicSample
public import Papers.arxiv_2406_07208.Defs
public import TauCeti.Computability.DFAO
import Mathlib.Tactic.FinCases

/-!
# Non-Degenerate Intended-Domain Witnesses and Sharpness Counterexamples

This module provides unconditional, non-degenerate witnesses inhabiting all hypotheses of the
formalized DAALder theorems on a concrete 3-state minimal binary-alphabet Moore machine / DFA
(`modThreeDFAO`), together with concrete sharpness examples:

* `modThreeDFAO`: a 3-state minimal `TauCeti.DFAO Bool (Fin 3) Bool` counting `true` symbols
  modulo 3;
* `modThreeCharTree` inside `modThreeDB`: a 9-trace characteristic sample strictly contained in
  a 13-trace database, jointly inhabiting `IsCharacteristicSample`, `solvability_zero_ambiguity`,
  `characteristicSample_identifies_target`, `characteristicSample_subset_database_convergence`,
  and `characteristicSample_isMinimalAutomaton`;
* `incomplete_consistent_not_transitive`: concrete witness on an incomplete observation tree
  showing that `ObsTree.Consistent` is not transitive and produces `possibleMerges = 2`
  (`unidentifiedBlue`) before the solvability point;
* `exploreRule_witnesses`: positive and negative witnesses for the `2×` score-ratio exploration
  rule `needsMoreExploration`.

## Main results

* `Papers.arxiv_2406_07208.modThreeCharTree_isCharacteristicSample`: joint non-vacuity witness
  for `IsCharacteristicSample` on a 3-state minimal automaton.
* `Papers.arxiv_2406_07208.modThree_learned_dfa_minimal`: concrete minimal-DFA identification
  and database-subset consistency witness (`Nat.card L.NerodeQuotient = 3`).
* `Papers.arxiv_2406_07208.incomplete_consistent_not_transitive`: sharpness witness showing
  non-transitivity of incomplete pairwise state consistency.
-/

public section

namespace Papers.arxiv_2406_07208

/-- Concrete 3-state minimal binary-alphabet Moore machine (`TauCeti.DFAO Bool (Fin 3) Bool`)
tracking the count of `true` symbols modulo `3` and outputting `true` iff the count is `0 mod 3`.
-/
def modThreeDFAO : TauCeti.DFAO Bool (Fin 3) Bool where
  start := 0
  step q a := if a then ⟨(q.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩ else q
  output q := decide (q.1 = 0)

theorem modThreeDFAO_eval_nil : modThreeDFAO.eval [] = 0 := by
  rw [TauCeti.DFAO.eval_nil]
  rfl

theorem modThreeDFAO_eval_true : modThreeDFAO.eval [true] = 1 := by
  rw [TauCeti.DFAO.eval_singleton]
  decide

theorem modThreeDFAO_eval_true_true : modThreeDFAO.eval [true, true] = 2 := by
  rw [TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_singleton]
  decide

/-- `modThreeDFAO` is distinguishable (all 3 states have pairwise distinct behaviors). -/
theorem modThreeDFAO_distinguishable : IsDistinguishable modThreeDFAO := by
  rw [isDistinguishable_iff]
  intro q₁ q₂ hne
  fin_cases q₁ <;> fin_cases q₂
  · exact absurd rfl hne
  · exact ⟨[], by simp [TauCeti.DFAO.evalFrom_nil, modThreeDFAO]⟩
  · exact ⟨[], by simp [TauCeti.DFAO.evalFrom_nil, modThreeDFAO]⟩
  · exact ⟨[], by simp [TauCeti.DFAO.evalFrom_nil, modThreeDFAO]⟩
  · exact absurd rfl hne
  · exact ⟨[true], by simp [modThreeDFAO]⟩
  · exact ⟨[], by simp [TauCeti.DFAO.evalFrom_nil, modThreeDFAO]⟩
  · exact ⟨[true], by simp [modThreeDFAO]⟩
  · exact absurd rfl hne

/-- Prefix-closed 3-element red state cover `{[], [true], [true, true]}` for `modThreeDFAO`. -/
def modThreeRed : Finset (List Bool) :=
  {[], [true], [true, true]}

theorem modThreeRed_card : modThreeRed.card = 3 := by
  decide

theorem modThreeRed_isStateCover : IsStateCover modThreeDFAO modThreeRed where
  root_mem := by decide
  prefix_closed := by
    intro u v huv hv
    have hv' : v = [] ∨ v = [true] ∨ v = [true, true] := by
      simpa [modThreeRed] using hv
    rcases hv' with rfl | rfl | rfl
    · rw [List.prefix_nil.mp huv]
      decide
    · rcases huv with ⟨t, ht⟩
      cases u with
      | nil => decide
      | cons a u' =>
        cases u' with
        | nil =>
          simp only [List.cons_append] at ht
          injection ht with ha
          subst ha
          decide
        | cons b u'' =>
          simp only [List.cons_append] at ht
          injection ht with _ htl
          simp at htl
    · rcases huv with ⟨t, ht⟩
      cases u with
      | nil => decide
      | cons a u' =>
        cases u' with
        | nil =>
          simp only [List.cons_append] at ht
          injection ht with ha
          subst ha
          decide
        | cons b u'' =>
          cases u'' with
          | nil =>
            simp only [List.cons_append] at ht
            injection ht with ha htl
            injection htl with hb
            subst ha
            subst hb
            decide
          | cons c u''' =>
            simp only [List.cons_append] at ht
            injection ht with _ htl
            injection htl with _ htl2
            simp at htl2
  covers_reachable := by
    intro w
    generalize hq : modThreeDFAO.eval w = q
    fin_cases q
    · exact ⟨[], by decide, modThreeDFAO_eval_nil⟩
    · exact ⟨[true], by decide, modThreeDFAO_eval_true⟩
    · exact ⟨[true, true], by decide, modThreeDFAO_eval_true_true⟩
  eval_injective := by
    intro s₁ h₁ s₂ h₂ hne
    have h₁' : s₁ = [] ∨ s₁ = [true] ∨ s₁ = [true, true] := by simpa [modThreeRed] using h₁
    have h₂' : s₂ = [] ∨ s₂ = [true] ∨ s₂ = [true, true] := by simpa [modThreeRed] using h₂
    rcases h₁' with rfl | rfl | rfl <;> rcases h₂' with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [modThreeDFAO_eval_nil, modThreeDFAO_eval_true]; decide
    · rw [modThreeDFAO_eval_nil, modThreeDFAO_eval_true_true]; decide
    · rw [modThreeDFAO_eval_true, modThreeDFAO_eval_nil]; decide
    · exact absurd rfl hne
    · rw [modThreeDFAO_eval_true, modThreeDFAO_eval_true_true]; decide
    · rw [modThreeDFAO_eval_true_true, modThreeDFAO_eval_nil]; decide
    · rw [modThreeDFAO_eval_true_true, modThreeDFAO_eval_true]; decide
    · exact absurd rfl hne

/-- The 9 labeled traces forming a minimal characteristic sample for `modThreeDFAO`. -/
def modThreeCharRows : List (LabeledTrace Bool Bool) :=
  [ ⟨[], true⟩,
    ⟨[false], true⟩,
    ⟨[true], false⟩,
    ⟨[true, false], false⟩,
    ⟨[true, true], false⟩,
    ⟨[true, false, true], false⟩,
    ⟨[true, true, false], false⟩,
    ⟨[true, true, true], true⟩,
    ⟨[true, true, false, true], true⟩ ]

/-- A larger 13-trace database strictly containing `modThreeCharRows` (modeling DAALder's
setting where the database contains more traces than the characteristic sample). -/
def modThreeDB : TraceDB Bool Bool where
  rows := modThreeCharRows ++
    [ ⟨[false, false], true⟩,
      ⟨[false, true], false⟩,
      ⟨[true, true, true, true], false⟩,
      ⟨[false, true, true, true], true⟩ ]

theorem modThreeDB_consistent : modThreeDB.ConsistentWith modThreeDFAO := by
  rw [TraceDB.consistentWith_iff]
  intro tr htr
  simp only [modThreeDB, modThreeCharRows, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at htr
  rcases htr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [TauCeti.DFAO.eval_nil, TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_cons,
      TauCeti.DFAO.evalFrom_nil, modThreeDFAO]

/-- The 9-trace observation tree for `modThreeDFAO`. -/
def modThreeCharTree : ObsTree Bool Bool where
  traces := modThreeCharRows.toFinset
  functional := by
    intro t₁ h₁ t₂ h₂ hw
    simp only [modThreeCharRows, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all

/-- Strict database-subset witness: the 9-trace characteristic sample is a proper subset of the
13-trace database `modThreeDB`. -/
theorem modThreeCharTree_strict_subset_db :
    modThreeCharTree.traces ⊂ modThreeDB.rows.toFinset := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro tr htr
    have hmem : tr ∈ modThreeCharRows := by simpa [modThreeCharTree] using htr
    exact List.mem_toFinset.mpr (List.mem_append_left _ hmem)
  · intro heq
    have hin : ⟨[false, false], true⟩ ∈ modThreeDB.rows.toFinset := by
      simp [modThreeDB, modThreeCharRows]
    rw [← heq] at hin
    simp [modThreeCharTree, modThreeCharRows] at hin

private theorem mem_modThreeCharTree (tr : LabeledTrace Bool Bool)
    (h : tr ∈ modThreeCharRows) : tr ∈ modThreeCharTree.traces := by
  simpa [modThreeCharTree] using h

/-- Joint non-vacuity witness: `modThreeCharTree` satisfies all 6 clauses of
`IsCharacteristicSample modThreeDFAO modThreeRed modThreeCharTree`. -/
theorem modThreeCharTree_isCharacteristicSample :
    IsCharacteristicSample modThreeDFAO modThreeRed modThreeCharTree where
  consistent_target := by
    rw [ObsTree.consistentWith_iff]
    intro tr htr
    have hmem : tr ∈ modThreeDB.rows := by
      have h1 : tr ∈ modThreeCharRows := by simpa [modThreeCharTree] using htr
      exact List.mem_append_left _ h1
    exact TraceDB.consistentWith_iff.mp modThreeDB_consistent tr hmem
  state_cover := modThreeRed_isStateCover
  red_observed := by
    intro s hs
    have hs' : s = [] ∨ s = [true] ∨ s = [true, true] := by simpa [modThreeRed] using hs
    rcases hs' with rfl | rfl | rfl
    · exact ⟨true, mem_modThreeCharTree ⟨[], true⟩ (by simp [modThreeCharRows])⟩
    · exact ⟨false, mem_modThreeCharTree ⟨[true], false⟩ (by simp [modThreeCharRows])⟩
    · exact ⟨false, mem_modThreeCharTree ⟨[true, true], false⟩ (by simp [modThreeCharRows])⟩
  transitions_covered := by
    intro s hs a
    have hs' : s = [] ∨ s = [true] ∨ s = [true, true] := by simpa [modThreeRed] using hs
    rcases hs' with rfl | rfl | rfl <;> cases a
    · exact ⟨⟨[false], true⟩, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        List.prefix_refl _⟩
    · exact ⟨⟨[true], false⟩, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        List.prefix_refl _⟩
    · exact ⟨⟨[true, false], false⟩, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        List.prefix_refl _⟩
    · exact ⟨⟨[true, true], false⟩, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        List.prefix_refl _⟩
    · exact ⟨⟨[true, true, false], false⟩, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        List.prefix_refl _⟩
    · exact ⟨⟨[true, true, true], true⟩, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        List.prefix_refl _⟩
  red_apart := by
    intro s₁ h₁ s₂ h₂ hne
    have h₁' : s₁ = [] ∨ s₁ = [true] ∨ s₁ = [true, true] := by simpa [modThreeRed] using h₁
    have h₂' : s₂ = [] ∨ s₂ = [true] ∨ s₂ = [true, true] := by simpa [modThreeRed] using h₂
    rw [ObsTree.apart_iff]
    rcases h₁' with rfl | rfl | rfl <;> rcases h₂' with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨[], true, false, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
    · exact ⟨[], true, false, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
    · exact ⟨[], false, true, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
    · exact absurd rfl hne
    · exact ⟨[true], false, true, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
    · exact ⟨[], false, true, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
    · exact ⟨[true], true, false, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
        mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
    · exact absurd rfl hne
  fringe_apart := by
    intro s hs a hns q hq hne
    have hs' : s = [] ∨ s = [true] ∨ s = [true, true] := by simpa [modThreeRed] using hs
    have hq' : q = [] ∨ q = [true] ∨ q = [true, true] := by simpa [modThreeRed] using hq
    rw [ObsTree.apart_iff]
    rcases hs' with rfl | rfl | rfl <;> cases a
    · rcases hq' with rfl | rfl | rfl
      · exact absurd (by simp [TauCeti.DFAO.eval_nil, TauCeti.DFAO.eval_cons,
          TauCeti.DFAO.evalFrom_nil, modThreeDFAO]) hne
      · exact ⟨[], true, false, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
          mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
      · exact ⟨[], true, false, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
          mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
    · exact absurd (by simp [modThreeRed] : [] ++ [true] ∈ modThreeRed) hns
    · rcases hq' with rfl | rfl | rfl
      · exact ⟨[], false, true, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
          mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
      · exact absurd (by simp [TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_cons,
          TauCeti.DFAO.evalFrom_nil, modThreeDFAO]) hne
      · exact ⟨[true], false, true, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
          mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
    · exact absurd (by simp [modThreeRed] : [true] ++ [true] ∈ modThreeRed) hns
    · rcases hq' with rfl | rfl | rfl
      · exact ⟨[], false, true, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
          mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
      · exact ⟨[true], true, false, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
          mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
      · exact absurd (by simp [TauCeti.DFAO.eval_cons, TauCeti.DFAO.evalFrom_cons,
          TauCeti.DFAO.evalFrom_nil, modThreeDFAO]) hne
    · rcases hq' with rfl | rfl | rfl
      · exact absurd (by simp [TauCeti.DFAO.eval_nil, TauCeti.DFAO.eval_cons,
          TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_nil, modThreeDFAO]) hne
      · exact ⟨[], true, false, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
          mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩
      · exact ⟨[], true, false, mem_modThreeCharTree _ (by simp [modThreeCharRows]),
          mem_modThreeCharTree _ (by simp [modThreeCharRows]), by decide⟩

/-- End-to-end witness on `modThreeDFAO`: building the hypothesis from the 9-trace characteristic
sample recovers a minimal 3-state DFA (`Nat.card L.NerodeQuotient = 3`) whose language equals
`(modThreeDFAO.toDFA {true}).accepts` and which is consistent with the entire 13-trace database
`modThreeDB`. -/
theorem modThree_learned_dfa_minimal :
    let st := RedBlueState.ofCharacteristicSample modThreeCharTree_isCharacteristicSample
    let H := buildHypothesisDFA st (uniqueMergeTarget st)
      (fun s _ a _ => uniqueMergeTarget_mem_red st (s ++ [a]))
    let L := (modThreeDFAO.toDFA {true}).accepts
    H.accepts = L ∧
      (dfaToCslibFinAcc H).IsMinimalAutomaton L ∧
      Nat.card L.NerodeQuotient = 3 ∧
      modThreeDB.ConsistentWithDFA H := by
  dsimp only
  set st := RedBlueState.ofCharacteristicSample modThreeCharTree_isCharacteristicSample
  set H := buildHypothesisDFA st (uniqueMergeTarget st)
    (fun s _ a _ => uniqueMergeTarget_mem_red st (s ++ [a]))
  set L := (modThreeDFAO.toDFA {true}).accepts
  have hacc : H.accepts = L :=
    characteristicSample_identifies_dfa modThreeCharTree_isCharacteristicSample
  rcases characteristicSample_isMinimalAutomaton modThreeCharTree_isCharacteristicSample with
    ⟨hmin, hcard⟩
  have hnerode3 : Nat.card L.NerodeQuotient = 3 := by
    rw [← hcard, modThreeRed_card]
  have hdb_dfa : modThreeDB.ConsistentWithDFA H := by
    rw [TraceDB.consistentWithDFA_iff]
    intro tr htr
    rw [hacc]
    exact TraceDB.consistentWithDFA_iff.mp
      (TraceDB.consistentWith_iff_consistentWithDFA.mp modThreeDB_consistent) tr htr
  exact ⟨hacc, hmin, hnerode3, hdb_dfa⟩

/-- Concrete `PrefixQuery` witness on `modThreeDB`: `prefixQuery` recovers the membership query
for `[true, true]` and respects the `LIMIT 2` cap on prefix `[true, true]`. -/
theorem modThree_prefixQuery_witness :
    modThreeDB.prefixQuery [true, true] 3 1 = [⟨[true, true], false⟩] ∧
      modThreeDB.membershipQuery [true, true] = some false ∧
      (modThreeDB.prefixQuery [true, true] 4 2).length = 2 := by
  have hmem_row : ⟨[true, true], false⟩ ∈ modThreeDB.rows := by
    simp [modThreeDB, modThreeCharRows]
  have hm : modThreeDB.membershipQuery [true, true] = some false :=
    (TraceDB.membershipQuery_eq_some_iff
      (TraceDB.isFunctional_of_consistentWith modThreeDB_consistent)).mpr hmem_row
  refine ⟨?_, hm, ?_⟩
  · rcases TraceDB.prefixQuery_subsumes_membershipQuery_some hm with ⟨tr, hq, hw, ho⟩
    cases tr
    simp only at hw ho
    subst hw
    subst ho
    exact hq
  · rw [TraceDB.prefixQuery_eq_take_filter]
    simp [modThreeDB, modThreeCharRows]

/-- Sharpness witness: on an incomplete observation tree, pairwise state consistency
`ObsTree.Consistent` is NOT transitive, producing blue states with `possibleMerges = 2`
(`unidentifiedBlue`) prior to the solvability point. -/
theorem incomplete_consistent_not_transitive :
    ∃ (T : ObsTree Bool Bool) (st : RedBlueState Bool Bool),
      st.tree = T ∧
      [false] ∈ st.blueFringe ∧
      T.Consistent [false] [] ∧
      T.Consistent [false] [true] ∧
      T.Apart [] [true] ∧
      st.possibleMerges [false] = 2 := by
  let rows : List (LabeledTrace Bool Bool) :=
    [⟨[], true⟩, ⟨[true], false⟩, ⟨[false, false], true⟩]
  let T : ObsTree Bool Bool :=
    { traces := rows.toFinset
      functional := by
        intro t₁ h₁ t₂ h₂ hw
        simp only [rows, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
        rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> simp_all }
  let st : RedBlueState Bool Bool :=
    { tree := T
      red := {[], [true]}
      root_mem := by decide
      red_prefix_closed := by
        intro u v huv hv
        have hv' : v = [] ∨ v = [true] := by simpa using hv
        rcases hv' with rfl | rfl
        · rw [List.prefix_nil.mp huv]; decide
        · rcases huv with ⟨t, ht⟩
          cases u with
          | nil => decide
          | cons a u' =>
            cases u' with
            | nil =>
              simp only [List.cons_append] at ht
              injection ht with ha
              subst ha
              decide
            | cons b u'' =>
              simp only [List.cons_append] at ht
              injection ht with _ htl
              simp at htl
      red_subset_nodes := by
        intro u hu
        have hu' : u = [] ∨ u = [true] := by simpa using hu
        rcases hu' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨[true], false⟩, by simp [T, rows], List.prefix_refl _⟩ }
  refine ⟨T, st, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RedBlueState.mem_blueFringe_iff]
    refine ⟨ObsTree.mem_nodes_iff.mpr (Or.inr ⟨⟨[false, false], true⟩, by simp [st, T, rows],
      ⟨[false], rfl⟩⟩), by decide, [], by decide, false, rfl⟩
  · rw [ObsTree.consistent_iff_finset]
    intro t₁ h₁ t₂ h₂ hp hq hdrop
    simp only [T, rows, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> simp_all
  · rw [ObsTree.consistent_iff_finset]
    intro t₁ h₁ t₂ h₂ hp hq hdrop
    simp only [T, rows, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> simp_all
  · rw [ObsTree.apart_iff]
    exact ⟨[], true, false, by simp [T, rows], by simp [T, rows], by decide⟩
  · rw [RedBlueState.possibleMerges_eq_card]
    have hfilt : st.consistentReds [false] = {[], [true]} := by
      ext q
      rw [RedBlueState.mem_consistentReds_iff]
      constructor
      · exact fun h => h.1
      · intro hq
        refine ⟨hq, ?_⟩
        rw [ObsTree.consistent_iff_finset]
        have hq' : q = [] ∨ q = [true] := by simpa [st] using hq
        intro t₁ h₁ t₂ h₂ hp hq_pref hdrop
        simp only [st, T, rows, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
          or_false] at h₁ h₂
        rcases hq' with rfl | rfl <;>
          rcases h₁ with rfl | rfl | rfl <;>
          rcases h₂ with rfl | rfl | rfl <;>
          simp_all
    rw [hfilt]
    decide

/-- Concrete positive and negative witnesses for the `2×` score-ratio exploration rule
(Algorithm 1 footnote): scores `[5, 3]` trigger exploration (`5 < 2 * 3`), whereas `[6, 3]`
exploits the highest-scoring merge (`¬ (6 < 2 * 3)`). -/
theorem exploreRule_witnesses :
    needsMoreExploration [5, 3] = true ∧ needsMoreExploration [6, 3] = false := by
  constructor
  · exact (needsMoreExploration_pair_iff 5 3).mpr (by decide)
  · cases h : needsMoreExploration [6, 3] with
    | false => rfl
    | true =>
      have hlt := (needsMoreExploration_pair_iff 6 3).mp h
      omega

end Papers.arxiv_2406_07208

end
