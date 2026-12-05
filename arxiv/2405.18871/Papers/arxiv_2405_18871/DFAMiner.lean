module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Yong Li, Sven Schewe,
   "DFAMiner: Mining minimal separating DFAs from labelled samples", arXiv:2405.18871,
   https://arxiv.org/abs/2405.18871. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2405_18871.BFSRepresentative
public import Papers.arxiv_2405_18871.Defs
public import Papers.arxiv_2405_18871.Incremental3DFA
public import Papers.arxiv_2405_18871.SATEncoding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Papers.arxiv_2405_18871.MyhillNerode

/-!
# End-to-End DFAMiner Correctness (Theorem 2) and Parity-Game Benchmark Witness

This file combines the incremental minimal 3DFA construction (`Incremental3DFA.lean`), the
double-DFA construction (`Incremental3DFA.lean`), the SAT minimisation encoding
(`SATEncoding.lean`), and the BFS representative symmetry-breaking encoding
(`BFSRepresentative.lean`) to prove **Theorem 2** (`main.tex:351-353`): all three DFAMiner
workflows terminate at the minimum separating DFA size `n*` (bounded by `1 ≤ n* ≤ |Q|`,
`main.tex:638`) and output a minimal separating DFA for any finite labelled sample `S`.

It also provides a non-degenerate intended-domain witness verifying the exact Table 1 & Table 2
benchmark instance (`main.tex:493-508, 871`, 2 colours, length 3): `#Pos = 3`, `#Neg = 5`,
`|APTA| = 15`, `|3DFA| = 8`, `|dDFA| = 12`, minimal separating DFA size `3`, together with a
concrete 3-state co-safety separating DFA satisfying `phiN`, `phiTau`, and `phiSafety` (P1–P7).

## Main definitions

* `Papers.arxiv_2405_18871.minSeparatingSize`: Minimum state count of a complete separating DFA
  for `S`.
* `Papers.arxiv_2405_18871.dfaMinerOfMulti3DFA`: Iterative SAT minimiser over any recognising
  `Multi3DFA`.
* `Papers.arxiv_2405_18871.dfaMiner3DFA`: DFAMiner workflow using the minimal 3DFA (Figure 1).
* `Papers.arxiv_2405_18871.dfaMinerDDFA`: DFAMiner workflow using the dDFA (Figure 2).
* `Papers.arxiv_2405_18871.dfaMinerRep`: DFAMiner workflow using dDFA + BFS representative
  constraints `φ^N_n ∧ φ^τ_n` (Appendix B.2).
* `Papers.arxiv_2405_18871.paritySample2_3` and `Papers.arxiv_2405_18871.parityWitnessDFA`:
  Concrete Table 1 & 2 benchmark instance and its minimal 3-state co-safety separating DFA.

## Main results

* `Papers.arxiv_2405_18871.minSeparatingSize_le_incremental3DFA` and
  `Papers.arxiv_2405_18871.minSeparatingSize_le_dDFA`: Exact upper bounds `1 ≤ n* ≤ |Q|`
  (`main.tex:638`).
* `Papers.arxiv_2405_18871.dfaMiner3DFA_isMinimalSeparatingDFA`,
  `Papers.arxiv_2405_18871.dfaMinerDDFA_isMinimalSeparatingDFA`, and
  `Papers.arxiv_2405_18871.dfaMinerRep_isMinimalSeparatingDFA`: **Theorem 2**
  (`main.tex:351-353`).
* `Papers.arxiv_2405_18871.parityWitness_summary`: Joint non-vacuity and exact Table 1 & 2
  verification (`#Pos = 3, #Neg = 5, APTA = 15, 3DFA = 8, dDFA = 12, Min-DFA = 3`, BFS-canonical
  and parity-safety P1–P7).
-/

public section

namespace Papers.arxiv_2405_18871

open Cslib.Logic.PL

universe u v

/-! ### Existence and Upper Bounds on Separating DFAs (`main.tex:638`) -/

/-- Existence of a finite complete separating DFA for any labelled sample `S` (no alphabet
finiteness or ordering required). -/
theorem exists_separatingDFA {α : Type u} (S : LabelledSample α) :
    ∃ n : ℕ, ∃ D : DFA α (Fin n), IsSeparatingDFA S D := by
  classical
  by_cases hne : S.words.Nonempty
  · let M := apta S hne
    have hsep : IsSeparatingDFA S M.toSeparatingDFA :=
      M.toSeparatingDFA_isSeparating (apta_recognises S hne)
    let e : S.prefixes ≃ Fin S.prefixes.card :=
      (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
    exact ⟨S.prefixes.card, DFA.reindex e M.toSeparatingDFA,
      (isSeparatingDFA_reindex S e M.toSeparatingDFA).mpr hsep⟩
  · refine ⟨1, ⟨fun _ _ ↦ 0, 0, ∅⟩, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exact absurd ⟨u, Finset.mem_union_left _ hu⟩ hne
    · exact absurd ⟨u, Finset.mem_union_right _ hu⟩ hne

/-- Minimum number of states of a complete separating DFA for `S`. -/
@[expose] noncomputable def minSeparatingSize {α : Type u} (S : LabelledSample α) : ℕ :=
  let _ := Classical.decPred (fun n : ℕ ↦ ∃ D : DFA α (Fin n), IsSeparatingDFA S D)
  Nat.find (exists_separatingDFA S)

theorem minSeparatingSize_spec {α : Type u} (S : LabelledSample α) :
    ∃ D : DFA α (Fin (minSeparatingSize S)), IsSeparatingDFA S D := by
  classical
  exact Nat.find_spec (exists_separatingDFA S)

theorem minSeparatingSize_le {α : Type u} {S : LabelledSample α} {n : ℕ} {D : DFA α (Fin n)}
    (hD : IsSeparatingDFA S D) :
    minSeparatingSize S ≤ n := by
  classical
  exact Nat.find_min' (exists_separatingDFA S) ⟨D, hD⟩

theorem minSeparatingSize_pos {α : Type u} (S : LabelledSample α) : 0 < minSeparatingSize S := by
  rcases minSeparatingSize_spec S with ⟨D, _⟩
  exact Fin.pos D.start

section Bounds

variable {α : Type u} [Fintype α] [LinearOrder α]

/-- Every finite labelled sample `S` admits a separating complete DFA with at most
`|(incremental3DFA S)|` states. -/
theorem exists_separatingDFA_of_incremental3DFA (S : LabelledSample α) :
    let m := (BuilderState.runAlgorithm1 S.toSortedList).states.card
    0 < m ∧ ∃ D : DFA α (Fin m), IsSeparatingDFA S D := by
  intro m
  have h0 : 0 ∈ (BuilderState.runAlgorithm1 S.toSortedList).states :=
    zero_mem_runAlgorithm1_states S.toSortedList S.toSortedList_sorted
  have hm : 0 < m := Finset.card_pos.mpr ⟨0, h0⟩
  let M := incremental3DFA S
  have hsep : IsSeparatingDFA S M.toSeparatingDFA :=
    M.toSeparatingDFA_isSeparating (incremental3DFA_isMinimal3DFA S).1
  let e : {q : ℕ // q ∈ (BuilderState.runAlgorithm1 S.toSortedList).states} ≃ Fin m :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
  refine ⟨hm, DFA.reindex e M.toSeparatingDFA, ?_⟩
  rwa [isSeparatingDFA_reindex]

/-- Every finite labelled sample `S` admits a separating complete DFA with size at most
`|D⁺| + 1 ≤ |D⁺| + |D⁻| = |Q_dDFA|` (`main.tex:638`). -/
theorem exists_separatingDFA_of_dDFA (S : LabelledSample α) :
    let mPos := (BuilderState.runAlgorithm1 S.posOnly.toSortedList).states.card
    let mNeg := (BuilderState.runAlgorithm1 S.negAsPos.toSortedList).states.card
    0 < mPos + 1 ∧ mPos + 1 ≤ mPos + mNeg ∧
      ∃ D : DFA α (Fin (mPos + 1)), IsSeparatingDFA S D := by
  intro mPos mNeg
  have h0neg : 0 ∈ (BuilderState.runAlgorithm1 S.negAsPos.toSortedList).states :=
    zero_mem_runAlgorithm1_states S.negAsPos.toSortedList S.negAsPos.toSortedList_sorted
  have hmNeg : 1 ≤ mNeg := Finset.card_pos.mpr ⟨0, h0neg⟩
  let Dpos := incremental3DFA S.posOnly
  have hsep : IsSeparatingDFA S (Multi3DFA.toSeparatingDFAOfPair Dpos) :=
    Multi3DFA.toSeparatingDFAOfPair_isSeparating (incremental3DFA_isMinimal3DFA S.posOnly).1
  let e : Option {q : ℕ // q ∈ (BuilderState.runAlgorithm1 S.posOnly.toSortedList).states} ≃
      Fin (mPos + 1) :=
    (Fintype.equivFin _).trans
      (finCongr (by rw [Fintype.card_option, Fintype.card_coe]))
  refine ⟨Nat.succ_pos mPos, Nat.add_le_add_left hmNeg mPos,
    DFA.reindex e (Multi3DFA.toSeparatingDFAOfPair Dpos), ?_⟩
  rwa [isSeparatingDFA_reindex]

theorem minSeparatingSize_le_incremental3DFA (S : LabelledSample α) :
    minSeparatingSize S ≤ (BuilderState.runAlgorithm1 S.toSortedList).states.card := by
  rcases exists_separatingDFA_of_incremental3DFA S with ⟨_, D, hD⟩
  exact minSeparatingSize_le hD

theorem minSeparatingSize_le_dDFA (S : LabelledSample α) :
    minSeparatingSize S ≤
      (BuilderState.runAlgorithm1 S.posOnly.toSortedList).states.card +
      (BuilderState.runAlgorithm1 S.negAsPos.toSortedList).states.card := by
  rcases exists_separatingDFA_of_dDFA S with ⟨_, hle, D, hD⟩
  exact le_trans (minSeparatingSize_le hD) hle

/-! ### DFAMiner SAT Minimisation Workflows and Theorem 2 (`main.tex:349-353`) -/

omit [LinearOrder α] in
/-- Exact least-`n` SAT-search characterisation for `phiN`: for any finite `Multi3DFA` recognising
`S`, `minSeparatingSize S` is the least `n > 0` for which `φ^N_n` is satisfiable. -/
theorem minSeparatingSize_sat_phiN {Q : Type v} [Fintype Q] {N : Multi3DFA α Q}
    {S : LabelledSample α} (hN : N.Recognises S) :
    (phiN N (minSeparatingSize S) (minSeparatingSize_pos S)).Satisfiable ∧
      ∀ (n : ℕ) (hn : 0 < n), n < minSeparatingSize S → ¬ (phiN N n hn).Satisfiable := by
  constructor
  · rw [phiN_satisfiable_iff_sample hN]
    exact minSeparatingSize_spec S
  · intro n hn hlt hsat
    rw [phiN_satisfiable_iff_sample hN] at hsat
    rcases hsat with ⟨D, hD⟩
    exact not_le_of_gt hlt (minSeparatingSize_le hD)

omit [LinearOrder α] in
/-- Core DFAMiner SAT minimisation step (`main.tex:349-350`): given a finite recognising
`Multi3DFA` `N` for `S`, extracts the complete DFA from a satisfying assignment of `φ^N_{n*}` at
the first satisfiable size `n* = minSeparatingSize S`. -/
@[expose] noncomputable def dfaMinerOfMulti3DFA {Q : Type v} [Fintype Q] {N : Multi3DFA α Q}
    {S : LabelledSample α} (hN : N.Recognises S) : DFA α (Fin (minSeparatingSize S)) :=
  extractDFA (minSeparatingSize_pos S)
    (Classical.choose (minSeparatingSize_sat_phiN hN).1)

omit [LinearOrder α] in
theorem dfaMinerOfMulti3DFA_isMinimalSeparatingDFA {Q : Type v} [Fintype Q] {N : Multi3DFA α Q}
    {S : LabelledSample α} (hN : N.Recognises S) :
    IsMinimalSeparatingDFA S (dfaMinerOfMulti3DFA hN) := by
  constructor
  · rw [← Multi3DFA.isSeparatingDFA_iff_of_recognises hN]
    exact extractDFA_isSeparatingDFA (Classical.choose_spec (minSeparatingSize_sat_phiN hN).1)
  · intro n D' hD'
    rw [Fintype.card_fin]
    exact minSeparatingSize_le hD'

/-- **DFAMiner (3DFA workflow, Figure 1, `main.tex:335`)**: builds the minimal 3DFA for `S` via
Algorithm 1 and runs iterative SAT minimisation on `φ^N_n`. -/
@[expose] noncomputable def dfaMiner3DFA (S : LabelledSample α) :
    DFA α (Fin (minSeparatingSize S)) :=
  dfaMinerOfMulti3DFA
    ((Multi3DFA.ofPartial3DFA_recognises_iff (incremental3DFA S) S).mpr
      (incremental3DFA_isMinimal3DFA S).1)

/-- **Theorem 2 (3DFA workflow, Section 3.2, `main.tex:351-353`)**: DFAMiner with the 3DFA
workflow outputs a minimal separating DFA for `S`. -/
theorem dfaMiner3DFA_isMinimalSeparatingDFA (S : LabelledSample α) :
    IsMinimalSeparatingDFA S (dfaMiner3DFA S) :=
  dfaMinerOfMulti3DFA_isMinimalSeparatingDFA _

/-- **DFAMiner (dDFA workflow, Figure 2, `main.tex:340-345`)**: builds the double DFA
`N = (D⁺, D⁻)` for `S` via Algorithm 1 and runs iterative SAT minimisation on `φ^N_n`. -/
@[expose] noncomputable def dfaMinerDDFA (S : LabelledSample α) :
    DFA α (Fin (minSeparatingSize S)) :=
  dfaMinerOfMulti3DFA (buildDoubleDFA_recognises S)

/-- **Theorem 2 (dDFA workflow, Section 3.2, `main.tex:351-353`)**: DFAMiner with the dDFA
workflow outputs a minimal separating DFA for `S`. -/
theorem dfaMinerDDFA_isMinimalSeparatingDFA (S : LabelledSample α) :
    IsMinimalSeparatingDFA S (dfaMinerDDFA S) :=
  dfaMinerOfMulti3DFA_isMinimalSeparatingDFA _

end Bounds

/-! ### DFAMiner with BFS Representative Constraints (Appendix B.2) -/

section RepWorkflow

/-- Exact least-`n` SAT-search characterisation for `φ^N_n ∧ φ^τ_n` over `Fin c` (`c > 0`). -/
theorem minSeparatingSize_sat_phiNRep_phiTau {Q : Type v} [Fintype Q] {c : ℕ} (hc : 0 < c)
    {N : Multi3DFA (Fin c) Q} {S : LabelledSample (Fin c)} (hN : N.Recognises S) :
    (phiNRep N (minSeparatingSize S) (minSeparatingSize_pos S) ++
        phiTau Q c (minSeparatingSize S)).Satisfiable ∧
      ∀ (n : ℕ) (hn : 0 < n), n < minSeparatingSize S →
        ¬ (phiNRep N n hn ++ phiTau Q c n).Satisfiable := by
  constructor
  · rw [phiNRep_and_phiTau_satisfiable_iff_sample hc (minSeparatingSize_pos S) hN]
    exact minSeparatingSize_spec S
  · intro n hn hlt hsat
    rw [phiNRep_and_phiTau_satisfiable_iff_sample hc hn hN] at hsat
    rcases hsat with ⟨D, hD⟩
    exact not_le_of_gt hlt (minSeparatingSize_le hD)

/-- **DFAMiner (dDFA + BFS representative workflow, Appendix B.2)**: builds the dDFA for `S` over
`Fin c` (`c > 0`) and solves `φ^N_n ∧ φ^τ_n` incrementally for `n = 1, 2, ...`. -/
@[expose] noncomputable def dfaMinerRep {c : ℕ} (hc : 0 < c) (S : LabelledSample (Fin c)) :
    DFA (Fin c) (Fin (minSeparatingSize S)) :=
  extractDFA (minSeparatingSize_pos S)
    (Classical.choose (minSeparatingSize_sat_phiNRep_phiTau hc (buildDoubleDFA_recognises S)).1 ∘
      RepVar.base)

/-- **Theorem 2 (BFS representative workflow, `main.tex:351-353, 740-743`)**: DFAMiner with
BFS symmetry-breaking constraints outputs a minimal separating DFA for `S`. -/
theorem dfaMinerRep_isMinimalSeparatingDFA {c : ℕ} (hc : 0 < c) (S : LabelledSample (Fin c)) :
    IsMinimalSeparatingDFA S (dfaMinerRep hc S) := by
  have hspec :=
    Classical.choose_spec
      (minSeparatingSize_sat_phiNRep_phiTau hc (buildDoubleDFA_recognises S)).1
  rw [CNF.eval_append, Bool.and_eq_true, eval_phiNRep] at hspec
  constructor
  · rw [← Multi3DFA.isSeparatingDFA_iff_of_recognises (buildDoubleDFA_recognises S)]
    exact extractDFA_isSeparatingDFA hspec.1
  · intro n D' hD'
    rw [Fintype.card_fin]
    exact minSeparatingSize_le hD'

end RepWorkflow

/-! ### Concrete Non-Degenerate Intended-Domain Witness (Tables 1 & 2, `main.tex:493-508, 871`) -/

/-- The 2-colour, length-3 parity-game sample from Tables 1 & 2 (`main.tex:497-505, 871`):
* `S⁺ = {000, 001, 100}` (3 words containing only even-dominant cycles),
* `S⁻ = {010, 011, 101, 110, 111}` (5 words containing an odd-dominant cycle). -/
@[expose] def paritySample2_3 : LabelledSample (Fin 2) where
  pos := {[(0 : Fin 2), 0, 0], [0, 0, 1], [1, 0, 0]}
  neg := {[(0 : Fin 2), 1, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0], [1, 1, 1]}
  disjoint := by decide

/-- Lexicographically sorted word-label list for `paritySample2_3`. -/
@[expose] def paritySorted2_3 : List (List (Fin 2) × Bool) :=
  [([(0 : Fin 2), 0, 0], true),
   ([0, 0, 1], true),
   ([0, 1, 0], false),
   ([0, 1, 1], false),
   ([1, 0, 0], true),
   ([1, 0, 1], false),
   ([1, 1, 0], false),
   ([1, 1, 1], false)]

/-- Lexicographically sorted positive-only list for `paritySample2_3.posOnly`. -/
@[expose] def paritySortedPos2_3 : List (List (Fin 2) × Bool) :=
  [([(0 : Fin 2), 0, 0], true), ([0, 0, 1], true), ([1, 0, 0], true)]

/-- Lexicographically sorted negative-as-positive list for `paritySample2_3.negAsPos`. -/
@[expose] def paritySortedNeg2_3 : List (List (Fin 2) × Bool) :=
  [([(0 : Fin 2), 1, 0], true), ([0, 1, 1], true), ([1, 0, 1], true),
   ([1, 1, 0], true), ([1, 1, 1], true)]

/-- Minimal 3-state co-safety separating DFA for `paritySample2_3` (`main.tex:499`):
state `0` is initial, state `1` records seeing one `0`, and state `2` is the accepting sink
reached upon seeing two consecutive `0`s. -/
@[expose] def parityWitnessDFA : DFA (Fin 2) (Fin 3) where
  start := 0
  step q a :=
    match q.1, a.1 with
    | 0, 0 => 1
    | 0, _ => 0
    | 1, 0 => 2
    | 1, _ => 0
    | _, _ => 2
  accept := {2}

theorem parityWitnessDFA_isSeparating : IsSeparatingDFA paritySample2_3 parityWitnessDFA := by
  constructor
  · intro u hu
    simp only [paritySample2_3, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> rfl
  · intro u hu hacc
    simp only [paritySample2_3, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      (change parityWitnessDFA.eval _ = 2 at hacc; exact absurd hacc (by decide))

theorem parityWitnessDFA_isMinimalSeparating :
    IsMinimalSeparatingDFA paritySample2_3 parityWitnessDFA := by
  refine ⟨parityWitnessDFA_isSeparating, fun n D hD ↦ ?_⟩
  rw [Fintype.card_fin]
  have h1 : D.eval [(0 : Fin 2), 0] ≠ D.eval [1, 0] := by
    intro heq
    have hacc : [(0 : Fin 2), 0, 1] ∈ D.accepts := hD.1 _ (by decide)
    have hrej : [(1 : Fin 2), 0, 1] ∉ D.accepts := hD.2 _ (by decide)
    apply hrej
    rw [DFA.mem_accepts] at hacc ⊢
    have hstep : D.eval [(0 : Fin 2), 0, 1] = D.eval [1, 0, 1] := by
      change D.eval ([(0 : Fin 2), 0] ++ [1]) = D.eval ([(1 : Fin 2), 0] ++ [1])
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton, heq]
    rwa [← hstep]
  have h2 : D.eval [(0 : Fin 2), 0] ≠ D.eval [0, 1] := by
    intro heq
    have hacc : [(0 : Fin 2), 0, 0] ∈ D.accepts := hD.1 _ (by decide)
    have hrej : [(0 : Fin 2), 1, 0] ∉ D.accepts := hD.2 _ (by decide)
    apply hrej
    rw [DFA.mem_accepts] at hacc ⊢
    have hstep : D.eval [(0 : Fin 2), 0, 0] = D.eval [0, 1, 0] := by
      change D.eval ([(0 : Fin 2), 0] ++ [0]) = D.eval ([(0 : Fin 2), 1] ++ [0])
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton, heq]
    rwa [← hstep]
  have h3 : D.eval [(1 : Fin 2), 0] ≠ D.eval [0, 1] := by
    intro heq
    have hacc : [(1 : Fin 2), 0, 0] ∈ D.accepts := hD.1 _ (by decide)
    have hrej : [(0 : Fin 2), 1, 0] ∉ D.accepts := hD.2 _ (by decide)
    apply hrej
    rw [DFA.mem_accepts] at hacc ⊢
    have hstep : D.eval [(1 : Fin 2), 0, 0] = D.eval [0, 1, 0] := by
      change D.eval ([(1 : Fin 2), 0] ++ [0]) = D.eval ([(0 : Fin 2), 1] ++ [0])
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton, heq]
    rwa [← hstep]
  let f : Fin 3 → Fin n := fun i ↦
    match i.1 with
    | 0 => D.eval [(0 : Fin 2), 0]
    | 1 => D.eval [(1 : Fin 2), 0]
    | _ => D.eval [(0 : Fin 2), 1]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h1
    · exact absurd hij h2
    · exact absurd hij.symm h1
    · rfl
    · exact absurd hij h3
    · exact absurd hij.symm h2
    · exact absurd hij.symm h3
    · rfl
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_fin] using hcard

theorem parityWitnessDFA_isBFSCanonical :
    IsBFSCanonical (by decide : 0 < 3) parityWitnessDFA := by
  refine ⟨rfl, fun j ↦ ⟨j.1 - 1, by omega⟩, fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; fin_cases j <;> simp_all [Fin.lt_def]
  · intro j hj; fin_cases j <;> simp_all [parityWitnessDFA]
  · intro j hj k hk b; fin_cases j <;> fin_cases k <;> fin_cases b <;>
      simp_all [parityWitnessDFA, Fin.lt_def]
  · intro j hj b hb; fin_cases j <;> fin_cases b <;> simp_all
  · intro j hj hj0; fin_cases j <;> simp_all [Fin.le_def]
  · intro j hj hj0 hp; fin_cases j <;> simp_all

theorem paritySorted2_3_sorted : SampleListSorted paritySorted2_3 :=
  (sampleListSorted_iff _).mpr (by decide)

theorem paritySortedPos2_3_sorted : SampleListSorted paritySortedPos2_3 :=
  (sampleListSorted_iff _).mpr (by decide)

theorem paritySortedNeg2_3_sorted : SampleListSorted paritySortedNeg2_3 :=
  (sampleListSorted_iff _).mpr (by decide)

theorem sampleOfList_paritySorted2_3 :
    sampleOfList paritySorted2_3 paritySorted2_3_sorted = paritySample2_3 := by
  ext w
  · rw [mem_sampleOfList_pos]; simp [paritySorted2_3, paritySample2_3]
  · rw [mem_sampleOfList_neg]; simp [paritySorted2_3, paritySample2_3]

theorem sampleOfList_paritySortedPos2_3 :
    sampleOfList paritySortedPos2_3 paritySortedPos2_3_sorted = paritySample2_3.posOnly := by
  ext w
  · rw [mem_sampleOfList_pos, LabelledSample.posOnly_pos]
    simp [paritySortedPos2_3, paritySample2_3]
  · rw [mem_sampleOfList_neg, LabelledSample.posOnly_neg]
    simp [paritySortedPos2_3]

theorem sampleOfList_paritySortedNeg2_3 :
    sampleOfList paritySortedNeg2_3 paritySortedNeg2_3_sorted = paritySample2_3.negAsPos := by
  ext w
  · rw [mem_sampleOfList_pos, LabelledSample.negAsPos_pos]
    simp [paritySortedNeg2_3, paritySample2_3]
  · rw [mem_sampleOfList_neg, LabelledSample.negAsPos_neg]
    simp [paritySortedNeg2_3]

theorem parityWitnessDFA_isParitySafety :
    IsParitySafetyDFA (by decide : 0 < 2) (by decide : 0 < 3) parityWitnessDFA := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; fin_cases a <;> simp_all [isOppColour_eq, parityWitnessDFA]
  · intro a ha; fin_cases a <;> simp_all [isOppColour_eq, parityWitnessDFA]
  · intro i hi a ha; fin_cases i <;> fin_cases a <;> simp_all [isOppColour_eq, parityWitnessDFA]
  · intro i hi; fin_cases i <;> simp_all [parityWitnessDFA]
  · intro a; fin_cases a <;> rfl
  · intro i hi a ha; fin_cases i <;> fin_cases a <;> simp_all [isOppColour_eq, parityWitnessDFA]
  · intro i hi; fin_cases i <;> simp_all [parityWitnessDFA]
  · simp [parityWitnessDFA]

/-- Joint non-vacuity and exact Table 1 & Table 2 benchmark verification
(`main.tex:497-505, 871`, 2 colours, length 3):
* `#Pos = 3`, `#Neg = 5`, `|APTA| = |prefixes(S)| = 15`,
* `|3DFA| = 8`, `|dDFA| = 6 + 6 = 12` computed directly by Algorithm 1,
* `minSeparatingSize S = 3`, attained by `parityWitnessDFA` which is simultaneously a minimal
  separating DFA, BFS-canonical, and parity-safety (P1–P7). -/
theorem parityWitness_summary :
    paritySample2_3.pos.card = 3 ∧
    paritySample2_3.neg.card = 5 ∧
    paritySample2_3.prefixes.card = 15 ∧
    (BuilderState.runAlgorithm1 paritySorted2_3).states.card = 8 ∧
    (BuilderState.runAlgorithm1 paritySortedPos2_3).states.card +
      (BuilderState.runAlgorithm1 paritySortedNeg2_3).states.card = 12 ∧
    minSeparatingSize paritySample2_3 = 3 ∧
    IsMinimalSeparatingDFA paritySample2_3 parityWitnessDFA ∧
    IsBFSCanonical (by decide : 0 < 3) parityWitnessDFA ∧
    IsParitySafetyDFA (by decide : 0 < 2) (by decide : 0 < 3) parityWitnessDFA := by
  have hmin : minSeparatingSize paritySample2_3 = 3 := by
    apply le_antisymm
    · exact minSeparatingSize_le parityWitnessDFA_isSeparating
    · rcases minSeparatingSize_spec paritySample2_3 with ⟨D, hD⟩
      have := parityWitnessDFA_isMinimalSeparating.2 _ D hD
      simpa only [Fintype.card_fin] using this
  refine ⟨by decide, by decide, by decide, by decide, by decide, hmin,
    parityWitnessDFA_isMinimalSeparating, parityWitnessDFA_isBFSCanonical,
    parityWitnessDFA_isParitySafety⟩

end Papers.arxiv_2405_18871
