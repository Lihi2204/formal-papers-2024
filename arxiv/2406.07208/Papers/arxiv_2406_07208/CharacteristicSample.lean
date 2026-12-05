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
public import Papers.arxiv_2406_07208.Defs
public import TauCeti.Computability.DFAO
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Infix
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Characteristic Samples, Solvability Point, and Myhill–Nerode Minimality

This module formalizes the characteristic-sample theory underlying DAALder in Walinga,
Baumgartner, and Verwer, *Database-assisted automata learning* (arXiv:2406.07208, Section 1,
Section 2.2, Section 5.1, and Section 5.3):

* Prefix-closed state covers (`IsStateCover`) and characteristic samples (`IsCharacteristicSample`)
  for deterministic automata with output (`TauCeti.DFAO`) and DFAs (`Mathlib.Computability.DFA`);
* Zero-ambiguity characterization past the solvability tipping point (`solvability_zero_ambiguity`,
  Section 5.1: every blue node has exactly one consistent red merge candidate);
* Exact target identification (`characteristicSample_identifies_target`,
  `characteristicSample_identifies_dfa`) and database-subset convergence
  (`characteristicSample_subset_database_convergence`, Section 1 and Section 5.2);
* Myhill–Nerode minimality (`characteristicSample_isMinimalAutomaton`,
  `characteristicSample_card_eq_nerode`) via `Cslib.Computability.Languages.MyhillNerode`;
* Existence of a finite characteristic sample (`exists_characteristicSample`) for every finite
  distinguishable `TauCeti.DFAO` over a finite alphabet.

## Main definitions

* `Papers.arxiv_2406_07208.IsStateCover`: prefix-closed access-string cover of all reachable
  states of `M`.
* `Papers.arxiv_2406_07208.IsCharacteristicSample`: finite observation tree containing a
  characteristic sample for `M` with red state cover `S`.
* `Papers.arxiv_2406_07208.uniqueMergeTarget`: computable extraction of the unique consistent
  red merge candidate for an identified blue node.
* `Papers.arxiv_2406_07208.dfaToCslibFinAcc`: canonical bridge from `Mathlib.Computability.DFA`
  to `Cslib.Automata.DA.FinAcc`.

## Main results

* `Papers.arxiv_2406_07208.solvability_zero_ambiguity`: on a characteristic sample,
  `isolatedBlue = ∅`, `unidentifiedBlue = ∅`, and every fringe transition has `possibleMerges = 1`
  with its unique candidate matching the true target state.
* `Papers.arxiv_2406_07208.characteristicSample_identifies_target` and
  `characteristicSample_subset_database_convergence`: building the hypothesis from a characteristic
  subset `T ⊆ D` recovers the exact target automaton and is consistent with the entire database `D`.
* `Papers.arxiv_2406_07208.characteristicSample_isMinimalAutomaton`: the learned DFA is a
  minimal automaton (`Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`) with state count equal to
  `Nat.card (L.NerodeQuotient)`.
* `Papers.arxiv_2406_07208.exists_characteristicSample`: every finite distinguishable
  `TauCeti.DFAO` admits a finite characteristic sample.
-/

public section

universe u v w

namespace Papers.arxiv_2406_07208

variable {α : Type u} {σ : Type w} {Δ : Type v}

/-- A finite prefix-closed set `S` of access traces is a **reachable state cover** for `M` when
it contains `[]`, reaches every reachable state of `M`, and maps distinct strings in `S` to
distinct states of `M`. -/
structure IsStateCover (M : TauCeti.DFAO α σ Δ) (S : Finset (List α)) : Prop where
  /-- The empty trace `[]` accesses the initial state. -/
  root_mem : [] ∈ S
  /-- Prefix closure of access strings. -/
  prefix_closed : ∀ u v : List α, u <+: v → v ∈ S → u ∈ S
  /-- Every reachable state of `M` is reached by some string in `S`. -/
  covers_reachable : ∀ w : List α, ∃ s ∈ S, M.eval s = M.eval w
  /-- Distinct access strings in `S` represent distinct states of `M`. -/
  eval_injective : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → M.eval s₁ ≠ M.eval s₂

/-- A finite observation tree `T` is a **characteristic sample** (de la Higuera 2010;
Section 1, Section 2.2, Section 5.1) for target automaton `M` with red state cover `S` when `T` is
consistent with `M`, observes every state in `S` and every one-step transition from `S`, and
witnesses pairwise apartness between every pair of distinct states in `S` as well as between
every fringe transition `s ++ [a] ∉ S` and every non-equivalent red state `q ∈ S`. -/
structure IsCharacteristicSample (M : TauCeti.DFAO α σ Δ) (S : Finset (List α))
    (T : ObsTree α Δ) : Prop where
  /-- All observed traces agree with `M`. -/
  consistent_target : T.ConsistentWith M
  /-- `S` is a prefix-closed reachable state cover of `M`. -/
  state_cover : IsStateCover M S
  /-- Every access trace in `S` has an observed output in `T`. -/
  red_observed : ∀ s ∈ S, ∃ y : Δ, ⟨s, y⟩ ∈ T.traces
  /-- Every one-step extension `s ++ [a]` of a red state appears as a node in `T`. -/
  transitions_covered : ∀ s ∈ S, ∀ a : α, ∃ tr ∈ T.traces, s ++ [a] <+: tr.word
  /-- Distinct red states are pairwise apart in `T`. -/
  red_apart : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → T.Apart s₁ s₂
  /-- Every fringe transition is apart from every non-equivalent red state. -/
  fringe_apart : ∀ s ∈ S, ∀ a : α, s ++ [a] ∉ S → ∀ q ∈ S,
    M.eval (s ++ [a]) ≠ M.eval q → T.Apart (s ++ [a]) q

/-- Adding more consistent traces preserves the characteristic-sample property (Section 5.1:
once the solvability tipping point is passed, any larger consistent dataset still contains a
characteristic sample). -/
theorem isCharacteristicSample_mono {M : TauCeti.DFAO α σ Δ} {S : Finset (List α)}
    {T₁ T₂ : ObsTree α Δ} (hchar : IsCharacteristicSample M S T₁)
    (hsub : T₁.traces ⊆ T₂.traces) (hcons : T₂.ConsistentWith M) :
    IsCharacteristicSample M S T₂ where
  consistent_target := hcons
  state_cover := hchar.state_cover
  red_observed := fun s hs =>
    let ⟨y, hy⟩ := hchar.red_observed s hs
    ⟨y, hsub hy⟩
  transitions_covered := fun s hs a =>
    let ⟨tr, htr, hpref⟩ := hchar.transitions_covered s hs a
    ⟨tr, hsub htr, hpref⟩
  red_apart := fun s₁ h₁ s₂ h₂ hne => ObsTree.apart_mono hsub (hchar.red_apart s₁ h₁ s₂ h₂ hne)
  fringe_apart := fun s hs a hns q hq hne =>
    ObsTree.apart_mono hsub (hchar.fringe_apart s hs a hns q hq hne)

/-- Construct the `RedBlueState` with red core `S` and observation tree `T` from a characteristic
sample. -/
def RedBlueState.ofCharacteristicSample {M : TauCeti.DFAO α σ Δ} {S : Finset (List α)}
    {T : ObsTree α Δ} (hchar : IsCharacteristicSample M S T) : RedBlueState α Δ where
  tree := T
  red := S
  root_mem := hchar.state_cover.root_mem
  red_prefix_closed := hchar.state_cover.prefix_closed
  red_subset_nodes := by
    intro u hu
    rcases hchar.red_observed u hu with ⟨y, hy⟩
    exact Or.inr ⟨⟨u, y⟩, hy, List.prefix_refl u⟩

@[simp]
theorem RedBlueState.ofCharacteristicSample_red {M : TauCeti.DFAO α σ Δ} {S : Finset (List α)}
    {T : ObsTree α Δ} (hchar : IsCharacteristicSample M S T) :
    (RedBlueState.ofCharacteristicSample hchar).red = S := by
  rfl

@[simp]
theorem RedBlueState.ofCharacteristicSample_tree {M : TauCeti.DFAO α σ Δ} {S : Finset (List α)}
    {T : ObsTree α Δ} (hchar : IsCharacteristicSample M S T) :
    (RedBlueState.ofCharacteristicSample hchar).tree = T := by
  rfl

/-- Solvability tipping-point theorem (Section 5.1: "after the solvability point, there is always
only one possible merge"): whenever `T` is a characteristic sample for `M` with red core `S`,
every fringe transition `s ++ [a] ∉ S` lies in `blueFringe` and has `possibleMerges = 1`, with its
unique consistent red candidate reaching the exact same state in `M`. In particular, both
`isolatedBlue` and `unidentifiedBlue` are empty. -/
theorem solvability_zero_ambiguity [DecidableEq α] [DecidableEq Δ]
    {M : TauCeti.DFAO α σ Δ} {S : Finset (List α)} {T : ObsTree α Δ}
    (hchar : IsCharacteristicSample M S T) :
    let st := RedBlueState.ofCharacteristicSample hchar
    st.PairwiseApart ∧
      st.isolatedBlue = ∅ ∧
      st.unidentifiedBlue = ∅ ∧
      st.identifiedBlue = st.blueFringe ∧
      (∀ s ∈ S, ∀ a : α, s ++ [a] ∉ S →
        s ++ [a] ∈ st.blueFringe ∧
        st.possibleMerges (s ++ [a]) = 1 ∧
        ∀ q ∈ st.consistentReds (s ++ [a]), M.eval (s ++ [a]) = M.eval q) := by
  dsimp only
  set st := RedBlueState.ofCharacteristicSample hchar
  have hpair : st.PairwiseApart := RedBlueState.pairwiseApart_iff.mpr hchar.red_apart
  have hfringe : ∀ s ∈ S, ∀ a : α, s ++ [a] ∉ S →
      s ++ [a] ∈ st.blueFringe ∧
      st.possibleMerges (s ++ [a]) = 1 ∧
      ∀ q ∈ st.consistentReds (s ++ [a]), M.eval (s ++ [a]) = M.eval q := by
    intro s hs a hns
    rcases hchar.transitions_covered s hs a with ⟨tr, htr, hpref⟩
    have hmem_fringe : s ++ [a] ∈ st.blueFringe := by
      rw [RedBlueState.mem_blueFringe_iff]
      exact ⟨ObsTree.mem_nodes_iff.mpr (Or.inr ⟨tr, htr, hpref⟩), hns, s, hs, a, rfl⟩
    rcases hchar.state_cover.covers_reachable (s ++ [a]) with ⟨q₀, hq₀_S, hq₀_eq⟩
    have hcons_eq : st.consistentReds (s ++ [a]) = {q₀} := by
      ext q
      rw [RedBlueState.mem_consistentReds_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hq_S, hcons_q⟩
        by_contra hne
        have heval_ne : M.eval (s ++ [a]) ≠ M.eval q := by
          rw [← hq₀_eq]
          exact hchar.state_cover.eval_injective q₀ hq₀_S q hq_S (Ne.symm hne)
        have hap := hchar.fringe_apart s hs a hns q hq_S heval_ne
        exact (ObsTree.apart_iff_not_consistent.mp hap) hcons_q
      · rintro rfl
        exact ⟨hq₀_S, ObsTree.consistent_of_eval_eq hchar.consistent_target hq₀_eq.symm⟩
    have hpm : st.possibleMerges (s ++ [a]) = 1 := by
      rw [RedBlueState.possibleMerges_eq_card, hcons_eq, Finset.card_singleton]
    refine ⟨hmem_fringe, hpm, ?_⟩
    intro q hq
    rw [hcons_eq, Finset.mem_singleton] at hq
    rw [hq, hq₀_eq]
  have hall_one : ∀ p ∈ st.blueFringe, st.possibleMerges p = 1 := by
    intro p hp
    rcases RedBlueState.mem_blueFringe_iff.mp hp with ⟨_, hnred, s, hs, a, rfl⟩
    exact (hfringe s hs a hnred).2.1
  have hiso : st.isolatedBlue = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases RedBlueState.mem_isolatedBlue_iff.mp hp with ⟨hp_f, h0⟩
    have h1 := hall_one p hp_f
    omega
  have hunid : st.unidentifiedBlue = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases RedBlueState.mem_unidentifiedBlue_iff.mp hp with ⟨hp_f, hgt⟩
    have h1 := hall_one p hp_f
    omega
  have hid : st.identifiedBlue = st.blueFringe := by
    ext p
    rw [RedBlueState.mem_identifiedBlue_iff]
    exact ⟨fun h => h.1, fun hp => ⟨hp, hall_one p hp⟩⟩
  exact ⟨hpair, hiso, hunid, hid, hfringe⟩

private def uniqueElemOfCardOne {β : Type u} (s : Finset β) (h : s.card = 1) :
    { x : β // x ∈ s } :=
  have hsub : ∀ m : Multiset β, Subsingleton (m.card = 1 → { x : β // x ∈ m }) := fun m =>
    ⟨fun f g => funext fun hm => by
      apply Subtype.ext
      rcases Multiset.card_eq_one.mp hm with ⟨a, ha⟩
      have hf : (f hm).1 = a := Multiset.mem_singleton.mp (ha ▸ (f hm).2)
      have hg : (g hm).1 = a := Multiset.mem_singleton.mp (ha ▸ (g hm).2)
      exact hf.trans hg.symm⟩
  @Quot.recOnSubsingleton _ _
    (fun m : Multiset β => m.card = 1 → { x : β // x ∈ m })
    (fun l => hsub (Quot.mk _ l))
    s.1
    (fun l hl =>
      match l, hl with
      | [a], _ => ⟨a, by simp⟩)
    h

/-- Computable extraction of the unique consistent red merge target for `p` when
`st.possibleMerges p = 1`, defaulting to `[]` otherwise. -/
def uniqueMergeTarget [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) (p : List α) :
    List α :=
  if h : st.possibleMerges p = 1 then
    (uniqueElemOfCardOne (st.consistentReds p)
      ((RedBlueState.possibleMerges_eq_card st p).symm.trans h)).1
  else
    []

theorem uniqueMergeTarget_mem_consistentReds [DecidableEq α] [DecidableEq Δ]
    {st : RedBlueState α Δ} {p : List α} (h1 : st.possibleMerges p = 1) :
    uniqueMergeTarget st p ∈ st.consistentReds p := by
  unfold uniqueMergeTarget
  simp only [h1, ↓reduceDIte]
  exact (uniqueElemOfCardOne (st.consistentReds p)
    ((RedBlueState.possibleMerges_eq_card st p).symm.trans h1)).2

theorem uniqueMergeTarget_mem_red [DecidableEq α] [DecidableEq Δ]
    (st : RedBlueState α Δ) (p : List α) :
    uniqueMergeTarget st p ∈ st.red := by
  by_cases h1 : st.possibleMerges p = 1
  · exact (RedBlueState.mem_consistentReds_iff.mp (uniqueMergeTarget_mem_consistentReds h1)).1
  · unfold uniqueMergeTarget
    simp only [h1, ↓reduceDIte]
    exact st.root_mem

/-- Target identification theorem (Section 1, Section 2.2): whenever `T` is a characteristic sample
for `M` with red state cover `S`, `buildHypothesisDFAO` with `uniqueMergeTarget` recovers the
exact input–output behavior of `M` on every word `w : List α`. -/
theorem characteristicSample_identifies_target [DecidableEq α] [DecidableEq Δ]
    {M : TauCeti.DFAO α σ Δ} {S : Finset (List α)} {T : ObsTree α Δ}
    (hchar : IsCharacteristicSample M S T) (d₀ : Δ) (w : List α) :
    let st := RedBlueState.ofCharacteristicSample hchar
    let H := buildHypothesisDFAO st (uniqueMergeTarget st)
      (fun s _ a _ => uniqueMergeTarget_mem_red st (s ++ [a])) d₀
    H.output (H.eval w) = M.output (M.eval w) := by
  dsimp only
  set st := RedBlueState.ofCharacteristicSample hchar
  have hsolv := solvability_zero_ambiguity hchar
  have hobs : ∀ s ∈ st.red, (st.tree.obs s).isSome := by
    intro s hs
    rcases hchar.red_observed s hs with ⟨y, hy⟩
    rw [Option.isSome_iff_exists]
    exact ⟨y, ObsTree.obs_eq_some_iff.mpr hy⟩
  have hsound : ∀ s ∈ st.red, ∀ a : α, s ++ [a] ∉ st.red →
      M.eval (uniqueMergeTarget st (s ++ [a])) = M.eval (s ++ [a]) := by
    intro s hs a hns
    have hfr := hsolv.2.2.2.2 s hs a hns
    have hmem : uniqueMergeTarget st (s ++ [a]) ∈ st.consistentReds (s ++ [a]) :=
      uniqueMergeTarget_mem_consistentReds hfr.2.1
    exact (hfr.2.2 _ hmem).symm
  exact buildHypothesisDFAO_equiv
    (fun s _ a _ => uniqueMergeTarget_mem_red st (s ++ [a])) d₀
    hchar.consistent_target hobs hsound w

/-- DFA language identification corollary of `characteristicSample_identifies_target`. -/
theorem characteristicSample_identifies_dfa [DecidableEq α]
    {M : TauCeti.DFAO α σ Bool} {S : Finset (List α)} {T : ObsTree α Bool}
    (hchar : IsCharacteristicSample M S T) :
    let st := RedBlueState.ofCharacteristicSample hchar
    (buildHypothesisDFA st (uniqueMergeTarget st)
      (fun s _ a _ => uniqueMergeTarget_mem_red st (s ++ [a]))).accepts =
      (M.toDFA {true}).accepts := by
  dsimp only
  ext w
  rw [mem_buildHypothesisDFA_accepts_iff, TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff]
  rw [characteristicSample_identifies_target hchar false w]

/-- Database-subset convergence theorem (Section 1 and Section 5.2): if a trace database `D` is
consistent with `M` and a (possibly strict) subset `T ⊆ D` forms a characteristic sample for `M`,
then the hypothesis `H` built from `T` alone is consistent with the entire database `D`, and
Algorithm 1 (`daalderStep`) halts immediately on `st` under any exact equivalence oracle on `D`
without querying any remaining traces in `D \ T`. -/
theorem characteristicSample_subset_database_convergence [DecidableEq α] [DecidableEq Δ]
    {D : TraceDB α Δ} {M : TauCeti.DFAO α σ Δ} {S : Finset (List α)} {T : ObsTree α Δ}
    (hD : D.ConsistentWith M) (hchar : IsCharacteristicSample M S T) (d₀ : Δ)
    (pickIsolated : ∀ st : RedBlueState α Δ, st.isolatedBlue.Nonempty →
      { p : List α // p ∈ st.isolatedBlue })
    (equivOracle : ∀ (red : Finset (List α)), TauCeti.DFAO α red Δ → Option (LabeledTrace α Δ))
    (horacle_complete : ∀ (red : Finset (List α)) (H : TauCeti.DFAO α red Δ),
      D.ConsistentWith H → equivOracle red H = none)
    (processCE : RedBlueState α Δ → LabeledTrace α Δ → RedBlueState α Δ) :
    let st := RedBlueState.ofCharacteristicSample hchar
    let buildHyp := fun st' : RedBlueState α Δ =>
      buildHypothesisDFAO st' (uniqueMergeTarget st')
        (fun s _ a _ => uniqueMergeTarget_mem_red st' (s ++ [a])) d₀
    let H := buildHyp st
    D.ConsistentWith H ∧
      daalderStep pickIsolated (fun st' => (decide st'.unidentifiedBlue.Nonempty, st'))
        buildHyp equivOracle processCE st = .finished st.red H := by
  dsimp only
  set st := RedBlueState.ofCharacteristicSample hchar
  set buildHyp := fun st' : RedBlueState α Δ =>
    buildHypothesisDFAO st' (uniqueMergeTarget st')
      (fun s _ a _ => uniqueMergeTarget_mem_red st' (s ++ [a])) d₀
  set H := buildHyp st
  have hcons_D : D.ConsistentWith H := by
    rw [TraceDB.consistentWith_iff]
    intro tr htr
    rw [characteristicSample_identifies_target hchar d₀ tr.word]
    exact TraceDB.consistentWith_iff.mp hD tr htr
  have hsolv := solvability_zero_ambiguity hchar
  have hnot_iso : ¬ st.isolatedBlue.Nonempty := by
    rw [hsolv.2.1]
    exact Finset.not_nonempty_empty
  have hnot_unid : ¬ st.unidentifiedBlue.Nonempty := by
    rw [hsolv.2.2.1]
    exact Finset.not_nonempty_empty
  have horc : equivOracle st.red H = none := horacle_complete st.red H hcons_D
  refine ⟨hcons_D, ?_⟩
  exact daalderStep_finished_of_oracle_none pickIsolated
    (fun st' => (decide st'.unidentifiedBlue.Nonempty, st'))
    buildHyp equivOracle processCE hnot_iso (by simp [hnot_unid]) horc

/-! ### Bridge to `Cslib.Automata.DA.FinAcc` and Myhill–Nerode Minimality -/

/-- Canonical conversion from `Mathlib.Computability.DFA` to `Cslib.Automata.DA.FinAcc`. -/
def dfaToCslibFinAcc (M : DFA α σ) : Cslib.Automata.DA.FinAcc σ α where
  tr := M.step
  start := M.start
  accept := M.accept

theorem dfaToCslibFinAcc_mtr (M : DFA α σ) (s : σ) (w : List α) :
    (dfaToCslibFinAcc M).mtr s w = M.evalFrom s w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [Cslib.FLTS.mtr_nil_eq, DFA.evalFrom_nil]
  | append_singleton u a ih =>
    rw [Cslib.FLTS.mtr_concat_eq, DFA.evalFrom_append_singleton, ih]
    rfl

theorem dfaToCslibFinAcc_language (M : DFA α σ) :
    Cslib.Automata.Acceptor.language (dfaToCslibFinAcc M) = M.accepts := by
  ext w
  rw [Cslib.Automata.Acceptor.mem_language, DFA.mem_accepts]
  change (dfaToCslibFinAcc M).mtr (dfaToCslibFinAcc M).start w ∈ (dfaToCslibFinAcc M).accept ↔ _
  rw [dfaToCslibFinAcc_mtr]
  rfl

/-- Myhill–Nerode minimality via `Cslib.Computability.Languages.MyhillNerode`: the DFA built from
any characteristic sample `IsCharacteristicSample M S T` is a **minimal** deterministic automaton
(`Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`) for `(M.toDFA {true}).accepts`, and its red-core
state count `S.card` equals the exact Myhill–Nerode index
`Nat.card ((M.toDFA {true}).accepts.NerodeQuotient)`. -/
theorem characteristicSample_isMinimalAutomaton {α : Type} [DecidableEq α]
    {M : TauCeti.DFAO α σ Bool} {S : Finset (List α)} {T : ObsTree α Bool}
    (hchar : IsCharacteristicSample M S T) :
    let st := RedBlueState.ofCharacteristicSample hchar
    let H := buildHypothesisDFA st (uniqueMergeTarget st)
      (fun s _ a _ => uniqueMergeTarget_mem_red st (s ++ [a]))
    let L := (M.toDFA {true}).accepts
    (dfaToCslibFinAcc H).IsMinimalAutomaton L ∧ S.card = Nat.card L.NerodeQuotient := by
  dsimp only
  set st := RedBlueState.ofCharacteristicSample hchar
  set H := buildHypothesisDFA st (uniqueMergeTarget st)
    (fun s _ a _ => uniqueMergeTarget_mem_red st (s ++ [a]))
  set L := (M.toDFA {true}).accepts
  have hlang : Cslib.Automata.Acceptor.language (dfaToCslibFinAcc H) = L := by
    rw [dfaToCslibFinAcc_language]
    exact characteristicSample_identifies_dfa hchar
  have hreg : L.IsRegular := by
    rw [Language.isRegular_iff]
    exact ⟨st.red, inferInstance, H, characteristicSample_identifies_dfa hchar⟩
  have hfin_nerode : Finite L.NerodeQuotient := hreg.finite_nerodeQuotient
  have hcons_dfa : st.tree.ConsistentWithDFA (M.toDFA {true}) :=
    ObsTree.consistentWith_iff_consistentWithDFA.mp hchar.consistent_target
  have hpair_nerode :
      (S : Set (List α)).Pairwise (fun x y => ¬ L.NerodeCongruence.r x y) := by
    intro x hx y hy hne
    exact ObsTree.not_nerodeCongruence_of_apart hcons_dfa (hchar.red_apart x hx y hy hne)
  have hle_nerode : S.card ≤ Nat.card L.NerodeQuotient := by
    have hge := Language.dfa_num_state_ge (l := L) hpair_nerode
      (M := L.NerodeCongruenceDA) (Language.nerodeCongruenceDA_language_eq L)
    simpa [Nat.card_coe_set_eq] using hge
  have hnerode_le : Nat.card L.NerodeQuotient ≤ S.card := by
    have hmin := Language.dfa_num_state_min (M := dfaToCslibFinAcc H)
    rw [hlang] at hmin
    have hst_red : st.red = S := RedBlueState.ofCharacteristicSample_red hchar
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe, hst_red] using hmin
  have hcard_eq : S.card = Nat.card L.NerodeQuotient := Nat.le_antisymm hle_nerode hnerode_le
  refine ⟨⟨hlang, ?_⟩, hcard_eq⟩
  have hst_red : st.red = S := RedBlueState.ofCharacteristicSample_red hchar
  simpa [Nat.card_eq_fintype_card, Fintype.card_coe, hst_red] using hcard_eq

/-! ### Existence of Finite Characteristic Samples for Distinguishable Finite Automata -/

/-- A `TauCeti.DFAO` is **distinguishable** (minimal on reachable states) if every two distinct
states can be separated by some suffix word `w`. -/
def IsDistinguishable (M : TauCeti.DFAO α σ Δ) : Prop :=
  ∀ q₁ q₂ : σ, q₁ ≠ q₂ → ∃ w : List α, M.output (M.evalFrom q₁ w) ≠ M.output (M.evalFrom q₂ w)

theorem isDistinguishable_iff {M : TauCeti.DFAO α σ Δ} :
    IsDistinguishable M ↔
      ∀ q₁ q₂ : σ, q₁ ≠ q₂ →
        ∃ w : List α, M.output (M.evalFrom q₁ w) ≠ M.output (M.evalFrom q₂ w) :=
  Iff.rfl

private theorem exists_stateCover_aux [Fintype σ]
    (M : TauCeti.DFAO α σ Δ) (k : ℕ) (S : Finset (List α))
    (hroot : [] ∈ S)
    (hpref : ∀ u v : List α, u <+: v → v ∈ S → u ∈ S)
    (hinj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → M.eval s₁ ≠ M.eval s₂)
    (hk : Fintype.card σ - S.card ≤ k) :
    ∃ S' : Finset (List α), IsStateCover M S' := by
  classical
  induction k generalizing S with
  | zero =>
    have hcard_eq : (S.image M.eval).card = Fintype.card σ := by
      have hinj' : Set.InjOn M.eval (S : Set (List α)) := by
        intro s₁ h₁ s₂ h₂ heq
        by_contra hne
        exact hinj s₁ h₁ s₂ h₂ hne heq
      have hle : S.card ≤ Fintype.card σ := by
        calc
          S.card = (S.image M.eval).card := (Finset.card_image_of_injOn hinj').symm
          _ ≤ Fintype.card σ := Finset.card_le_univ _
      rw [Finset.card_image_of_injOn hinj']
      omega
    have huniv : S.image M.eval = Finset.univ := Finset.eq_univ_of_card _ hcard_eq
    refine ⟨S, ⟨hroot, hpref, ?_, hinj⟩⟩
    intro w
    have hmem : M.eval w ∈ S.image M.eval := huniv ▸ Finset.mem_univ (M.eval w)
    rcases Finset.mem_image.mp hmem with ⟨s, hs, hse⟩
    exact ⟨s, hs, hse⟩
  | succ k ih =>
    by_cases hex : ∃ s ∈ S, ∃ a : α, M.eval (s ++ [a]) ∉ S.image M.eval
    · rcases hex with ⟨s, hs, a, hnot⟩
      have hns : s ++ [a] ∉ S := fun hmem =>
        hnot (Finset.mem_image.mpr ⟨s ++ [a], hmem, rfl⟩)
      have hroot' : [] ∈ insert (s ++ [a]) S := Finset.mem_insert_of_mem hroot
      have hpref' :
          ∀ u v : List α, u <+: v → v ∈ insert (s ++ [a]) S → u ∈ insert (s ++ [a]) S := by
        intro u v huv hv
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · rcases huv with ⟨t, ht⟩
          cases t using List.reverseRecOn with
          | nil =>
            simp only [List.append_nil] at ht
            subst ht
            exact Finset.mem_insert_self _ _
          | append_singleton t' b =>
            rw [← List.append_assoc] at ht
            have hu_pref : u ++ t' = s := List.append_inj_left' ht rfl
            exact Finset.mem_insert_of_mem (hpref u s ⟨t', hu_pref⟩ hs)
        · exact Finset.mem_insert_of_mem (hpref u v huv hvS)
      have hinj' : ∀ s₁ ∈ insert (s ++ [a]) S, ∀ s₂ ∈ insert (s ++ [a]) S,
          s₁ ≠ s₂ → M.eval s₁ ≠ M.eval s₂ := by
        intro s₁ h₁ s₂ h₂ hne
        rcases Finset.mem_insert.mp h₁ with rfl | h₁S <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂S
        · exact absurd rfl hne
        · intro heq
          exact hnot (Finset.mem_image.mpr ⟨s₂, h₂S, heq.symm⟩)
        · intro heq
          exact hnot (Finset.mem_image.mpr ⟨s₁, h₁S, heq⟩)
        · exact hinj s₁ h₁S s₂ h₂S hne
      have hk' : Fintype.card σ - (insert (s ++ [a]) S).card ≤ k := by
        rw [Finset.card_insert_of_notMem hns]
        have hinj_S : Set.InjOn M.eval (S : Set (List α)) := by
          intro s₁ h₁ s₂ h₂ heq
          by_contra hne
          exact hinj s₁ h₁ s₂ h₂ hne heq
        have hlt : S.card < Fintype.card σ := by
          have hsub : S.image M.eval ⊂ Finset.univ := by
            rw [Finset.ssubset_univ_iff]
            intro heq
            exact hnot (heq ▸ Finset.mem_univ _)
          calc
            S.card = (S.image M.eval).card := (Finset.card_image_of_injOn hinj_S).symm
            _ < (Finset.univ : Finset σ).card := Finset.card_lt_card hsub
            _ = Fintype.card σ := Finset.card_univ
        omega
      exact ih (insert (s ++ [a]) S) hroot' hpref' hinj' hk'
    · push Not at hex
      refine ⟨S, ⟨hroot, hpref, ?_, hinj⟩⟩
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        exact ⟨[], hroot, rfl⟩
      | append_singleton u a iha =>
        rcases iha with ⟨s, hs, hse⟩
        have hmem := hex s hs a
        rcases Finset.mem_image.mp hmem with ⟨s', hs', hse'⟩
        refine ⟨s', hs', ?_⟩
        rw [hse', TauCeti.DFAO.eval_append_singleton, hse, ← TauCeti.DFAO.eval_append_singleton]

/-- Every finite-state `TauCeti.DFAO` admits a finite prefix-closed reachable state cover. -/
theorem exists_stateCover [Finite σ] (M : TauCeti.DFAO α σ Δ) :
    ∃ S : Finset (List α), IsStateCover M S := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  exact exists_stateCover_aux M (Fintype.card σ) {[]}
    (Finset.mem_singleton_self [])
    (fun u v huv hv => by
      rw [Finset.mem_singleton] at hv ⊢
      subst hv
      exact List.prefix_nil.mp huv)
    (fun s₁ h₁ s₂ h₂ hne => by
      simp only [Finset.mem_singleton] at h₁ h₂
      exact absurd (h₁.trans h₂.symm) hne)
    (Nat.sub_le _ _)

/-- Existence of a finite characteristic sample for every distinguishable finite `TauCeti.DFAO`
over a finite alphabet `α`. -/
theorem exists_characteristicSample [Finite α] [Finite σ]
    (M : TauCeti.DFAO α σ Δ) (hdist : IsDistinguishable M) :
    ∃ (S : Finset (List α)) (T : ObsTree α Δ), IsCharacteristicSample M S T := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rcases exists_stateCover M with ⟨S, hcov⟩
  let label : List α → LabeledTrace α Δ := fun w => ⟨w, M.output (M.eval w)⟩
  let extWords : Finset (List α) :=
    S.biUnion (fun s => Finset.univ.image (fun a : α => s ++ [a]))
  let allAccess : Finset (List α) := S ∪ extWords
  let sepSuffix : List α → List α → List α := fun u v =>
    if h : M.eval u ≠ M.eval v then Classical.choose (hdist (M.eval u) (M.eval v) h) else []
  let sepWords : Finset (List α) :=
    (allAccess ×ˢ S).biUnion (fun uv =>
      {uv.1 ++ sepSuffix uv.1 uv.2, uv.2 ++ sepSuffix uv.1 uv.2})
  let allWords : Finset (List α) := allAccess ∪ sepWords
  let T : ObsTree α Δ :=
    { traces := allWords.image label
      functional := by
        intro t₁ h₁ t₂ h₂ hw
        rcases Finset.mem_image.mp h₁ with ⟨w₁, _, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨w₂, _, rfl⟩
        simp only [label] at hw ⊢
        rw [hw] }
  have hmem_T : ∀ w ∈ allWords, label w ∈ T.traces := fun w hw =>
    Finset.mem_image.mpr ⟨w, hw, rfl⟩
  have hcons : T.ConsistentWith M := by
    rw [ObsTree.consistentWith_iff]
    intro tr htr
    rcases Finset.mem_image.mp htr with ⟨w, _, rfl⟩
    rfl
  have hapart_of : ∀ u ∈ allAccess, ∀ v ∈ S, M.eval u ≠ M.eval v → T.Apart u v := by
    intro u hu v hv hne
    have hsep : sepSuffix u v = Classical.choose (hdist (M.eval u) (M.eval v) hne) := by
      dsimp only [sepSuffix]
      split_ifs
      rfl
    have hspec :
        M.output (M.evalFrom (M.eval u) (sepSuffix u v)) ≠
          M.output (M.evalFrom (M.eval v) (sepSuffix u v)) := by
      rw [hsep]
      exact Classical.choose_spec (hdist (M.eval u) (M.eval v) hne)
    have huw : u ++ sepSuffix u v ∈ allWords := by
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, by simp⟩
    have hvw : v ++ sepSuffix u v ∈ allWords := by
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, by simp⟩
    rw [ObsTree.apart_iff]
    refine ⟨sepSuffix u v, M.output (M.eval (u ++ sepSuffix u v)),
      M.output (M.eval (v ++ sepSuffix u v)), hmem_T _ huw, hmem_T _ hvw, ?_⟩
    rw [TauCeti.DFAO.eval_append, TauCeti.DFAO.eval_append]
    exact hspec
  refine ⟨S, T, ⟨hcons, hcov, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    exact ⟨M.output (M.eval s), hmem_T s (Finset.mem_union_left _ (Finset.mem_union_left _ hs))⟩
  · intro s hs a
    have hmem_ext : s ++ [a] ∈ extWords :=
      Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    exact ⟨label (s ++ [a]),
      hmem_T _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem_ext)),
      List.prefix_refl _⟩
  · intro s₁ h₁ s₂ h₂ hne
    exact hapart_of s₁ (Finset.mem_union_left _ h₁) s₂ h₂ (hcov.eval_injective s₁ h₁ s₂ h₂ hne)
  · intro s hs a _ q hq hne
    have hmem_ext : s ++ [a] ∈ extWords :=
      Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    exact hapart_of (s ++ [a]) (Finset.mem_union_right _ hmem_ext) q hq hne

end Papers.arxiv_2406_07208

end
