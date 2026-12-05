module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2410.22761,
   https://arxiv.org/abs/2410.22761. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2410_22761.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity of DSA Minimization: Problem Encoding and Instance Definitions

This file defines the explicit complete-DFA encoding `EncDFA`, the decision-problem instance
`DSAMinInstance`, and the language `DSAMinimization` for Section 7 (`thm:np-complete`,
`main.tex:1791-1796`).
-/

public section

namespace Papers.arxiv_2410_22761

open Turing.MultiTapeTM

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Explicit transition-table encoding of a complete finite DFA over `Fin alphabetSize` with states
`Fin numStates`. -/
@[ext]
structure EncDFA where
  /-- Number of states `|Q|`. -/
  numStates : ℕ
  /-- Size of the input alphabet `|Σ|`. -/
  alphabetSize : ℕ
  /-- Start state index. -/
  start : ℕ
  /-- Acceptance bitvector of length `numStates`. -/
  accept : List Bool
  /-- Transition table of dimensions `numStates × alphabetSize`. -/
  transitions : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed tuple encoding of `EncDFA`. -/
enc_structure encEncDFA : EncDFA where
  numStates : encNat,
  alphabetSize : encNat,
  start : encNat,
  accept : encBits,
  transitions : (encList (encList encNat))

/-- Well-formedness predicate for an explicit `EncDFA` table. -/
structure EncDFA.IsValid (M : EncDFA) : Prop where
  /-- The start state is in range `0 .. numStates - 1`. -/
  start_lt : M.start < M.numStates
  /-- The acceptance vector has length `numStates`. -/
  length_accept : M.accept.length = M.numStates
  /-- The transition table has `numStates` rows. -/
  length_transitions : M.transitions.length = M.numStates
  /-- Every transition row has `alphabetSize` entries, each in `0 .. numStates - 1`. -/
  row_spec : ∀ row ∈ M.transitions, row.length = M.alphabetSize ∧ ∀ q ∈ row, q < M.numStates

theorem EncDFA.isValid_iff (M : EncDFA) :
    M.IsValid ↔
      M.start < M.numStates ∧
      M.accept.length = M.numStates ∧
      M.transitions.length = M.numStates ∧
      ∀ row ∈ M.transitions, row.length = M.alphabetSize ∧ ∀ q ∈ row, q < M.numStates :=
  ⟨fun h => ⟨h.start_lt, h.length_accept, h.length_transitions, h.row_spec⟩,
   fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem EncDFA.IsValid.headD_length {M : EncDFA} (hM : M.IsValid) :
    (M.transitions.headD []).length = M.alphabetSize := by
  have hpos : 0 < M.transitions.length := by
    rw [hM.length_transitions]
    exact Nat.zero_lt_of_lt hM.start_lt
  cases htr : M.transitions with
  | nil => simp [htr] at hpos
  | cons r rs =>
    simp only [List.headD_cons]
    exact (hM.row_spec r (htr ▸ List.mem_cons_self ..)).1

/-- Decode a valid `EncDFA` into a Mathlib `DFA (Fin M.alphabetSize) (Fin M.numStates)`. -/
def EncDFA.toDFA (M : EncDFA) (hM : M.IsValid) :
    DFA (Fin M.alphabetSize) (Fin M.numStates) where
  start := ⟨M.start, hM.start_lt⟩
  accept := { q | M.accept.getD q.1 false = true }
  step q a :=
    let row := M.transitions.getD q.1 []
    ⟨row.getD a.1 0, by
      have hq : q.1 < M.transitions.length := by rw [hM.length_transitions]; exact q.2
      have hrow_eq : row = M.transitions[q.1]'hq := getD_eq_getElem _ _ _ hq
      have hrow_mem : row ∈ M.transitions := hrow_eq ▸ List.getElem_mem hq
      have hrow_spec := hM.row_spec row hrow_mem
      have ha : a.1 < row.length := by rw [hrow_spec.1]; exact a.2
      have hval_eq : row.getD a.1 0 = row[a.1]'ha := getD_eq_getElem _ _ _ ha
      exact hrow_spec.2 _ (hval_eq ▸ List.getElem_mem ha)⟩

theorem EncDFA.toDFA_start (M : EncDFA) (hM : M.IsValid) :
    (M.toDFA hM).start = ⟨M.start, hM.start_lt⟩ := by rfl

theorem EncDFA.mem_toDFA_accept (M : EncDFA) (hM : M.IsValid) (q : Fin M.numStates) :
    q ∈ (M.toDFA hM).accept ↔ M.accept.getD q.1 false = true := by exact Iff.rfl

theorem EncDFA.toDFA_step_val (M : EncDFA) (hM : M.IsValid)
    (q : Fin M.numStates) (a : Fin M.alphabetSize) :
    ((M.toDFA hM).step q a).1 = (M.transitions.getD q.1 []).getD a.1 0 := by rfl

/-- Total size `|Q| + 2·|Q|·|Σ|` of a complete DFA encoded by `M`. -/
def EncDFA.totalSize (M : EncDFA) : ℕ :=
  M.numStates + 2 * M.numStates * M.alphabetSize

theorem EncDFA.totalSize_eq (M : EncDFA) :
    M.totalSize = M.numStates + 2 * M.numStates * M.alphabetSize := by rfl

theorem EncDFA.totalSize_eq_completeDFASize (M : EncDFA) (hM : M.IsValid) :
    M.totalSize = completeDFASize (M.toDFA hM) := by
  rw [EncDFA.totalSize, completeDFASize_eq]
  simp only [Fintype.card_fin]
  ring

private theorem length_frame_eq (w : List Bool) : (frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [frame_cons, List.length_cons, ih]
    omega

private theorem length_encList_ge_length {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, List.length_cons, length_frame_eq]
    omega

private theorem length_encList_encList_ge {α : Type*} (enc : α ↪ List Bool)
    (rows : List (List α)) {m : ℕ} (hm : ∀ r ∈ rows, r.length = m) :
    rows.length * (2 * m + 1) ≤ (encList (encList enc) rows).length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have hr : r.length = m := hm r (List.mem_cons_self ..)
    have hih := ih fun s hs => hm s (List.mem_cons_of_mem _ hs)
    have h1 : m ≤ (encList enc r).length := hr ▸ length_encList_ge_length enc r
    simp only [encList_cons, List.length_append, List.length_cons, length_frame_eq]
    nlinarith

theorem EncDFA.totalSize_le_enc_length (M : EncDFA) (hM : M.IsValid) :
    M.totalSize ≤ (encEncDFA M).length := by
  have h1 : M.transitions.length * (2 * M.alphabetSize + 1) ≤
      (encList (encList encNat) M.transitions).length :=
    length_encList_encList_ge encNat M.transitions (fun r hr => (hM.row_spec r hr).1)
  have h2 : (encList (encList encNat) M.transitions).length ≤ (encEncDFA M).length :=
    encEncDFA_transitions_length_le M
  rw [EncDFA.totalSize, ← hM.length_transitions]
  linarith

/-- An instance `(dfa, k)` of the **DSA Minimization** decision problem
(Theorem 4 / `thm:np-complete`, `main.tex:1791-1796`). -/
@[ext]
structure DSAMinInstance where
  /-- The input complete DFA `M`. -/
  dfa : EncDFA
  /-- The target upper bound `k` on DSA total size. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `DSAMinInstance`: encoded DFA followed by binary `k`. -/
enc_structure encDSAMinInstance : DSAMinInstance where
  dfa : encEncDFA,
  k : encNat

/-- **DSA Minimization** (`thm:np-complete`, `main.tex:1791-1796`): valid DFA `M` and positive
integer `k` such that there exists a finite-state DSA accepting `L(M)` with total size `≤ k`. -/
def DSAMinimization : Set DSAMinInstance :=
  { x | ∃ (hM : x.dfa.IsValid), 0 < x.k ∧
      ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ)
        (A : DSA (Fin x.dfa.alphabetSize) σ),
        A.accepts = (x.dfa.toDFA hM).accepts ∧ A.size ≤ x.k }

theorem mem_DSAMinimization_iff {x : DSAMinInstance} :
    x ∈ DSAMinimization ↔
      ∃ (hM : x.dfa.IsValid), 0 < x.k ∧
        ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ)
          (A : DSA (Fin x.dfa.alphabetSize) σ),
          A.accepts = (x.dfa.toDFA hM).accepts ∧ A.size ≤ x.k :=
  Iff.rfl

theorem mem_DSAMinimization_iff_exists_fin {x : DSAMinInstance} :
    x ∈ DSAMinimization ↔
      ∃ (hM : x.dfa.IsValid), 0 < x.k ∧
        ∃ (n : ℕ) (A : DSA (Fin x.dfa.alphabetSize) (Fin n)),
          A.accepts = (x.dfa.toDFA hM).accepts ∧ A.size ≤ x.k := by
  constructor
  · rintro ⟨hM, hk, σ, hfin, hdec, A, hacc, hsz⟩
    let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
    refine ⟨hM, hk, Fintype.card σ, A.reindex e, ?_, ?_⟩
    · rw [DSA.accepts_reindex, hacc]
    · rw [DSA.size_reindex]; exact hsz
  · rintro ⟨hM, hk, n, A, hacc, hsz⟩
    exact ⟨hM, hk, Fin n, inferInstance, inferInstance, A, hacc, hsz⟩

/-- Explicit transition-list encoding of a DSA witness for the `NP` verifier. -/
@[ext]
structure EncDSA where
  /-- Number of states `|Q|`. -/
  numStates : ℕ
  /-- Start state index. -/
  start : ℕ
  /-- Acceptance bitvector of length `numStates`. -/
  accept : List Bool
  /-- Transitions `((q, l), q')` with `q, q' < numStates` and `l ≠ []`. -/
  transitions : List ((ℕ × List ℕ) × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed tuple encoding of `EncDSA`. -/
enc_structure encEncDSA : EncDSA where
  numStates : encNat,
  start : encNat,
  accept : encBits,
  transitions : (encList (encPair (encPair encNat (encList encNat)) encNat))

/-- Polynomial-time decoder for `encEncDSA`. -/
def decEncDSA : Decoder encEncDSA :=
  (Decoder.nat.pair (Decoder.nat.pair (Decoder.bits.pair
    (Decoder.list ((Decoder.nat.pair (Decoder.list Decoder.nat)).pair Decoder.nat))))).map
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩)
    (fun w => (w.numStates, w.start, w.accept, w.transitions))
    (fun _ => rfl)
    (fun _ => rfl)

end Papers.arxiv_2410_22761
