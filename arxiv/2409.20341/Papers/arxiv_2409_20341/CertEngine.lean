module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20341.Transducer
public import Papers.arxiv_2409_20341.AudioTransducer

/-!
# Kernel-Checked Finite-Automaton Certificate Engine

Provides compact bit-packed balanced binary trees (`NatTree`), structural power-of-two universal
checkers (`checkRange`), bit-packed partial DFAs (`CompactDFA`) bridged to `PartialDFA`, and the
deterministic 17-state Mealy step verifier for `audioactivePlus` used to prove the Splitting
Theorem (Theorem 3) and the Cosmological Theorem (Theorem 5) of `arXiv:2409.20341` purely by
kernel reduction under standard Lean axioms (with no `native_decide`).

## Main definitions

- `NatTree`: balanced binary tree of bit-packed `Nat` leaves with $O(\log N)$ lookup `NatTree.get`.
- `checkRange`: structural power-of-two range checker (`checkRange_zero`).
- `CompactDFA`: bit-packed partial DFA over `Fin alphabetSize`, bridged via `toPartialDFASym` and
  `toPartialDFAAug`.
- `pendStep`, `pendFlush`, `runPendSteps`: deterministic 17-state Mealy machine realizing
  `ValidPlus` and `audioactivePlus` one letter at a time.
- `MealyStepCert`: compact bisimulation certificate proving
  `Min.accepts = {w | ValidPlus w ∧ audioactivePlus w ∈ Mout.accepts}` in both directions.
-/

namespace Papers.arxiv_2409_20341

public section

/-! ### Bit-packed binary trees and structural power-of-two universal checkers -/

/-- Balanced binary tree of bit-packed `Nat` leaves for $O(\log N)$ kernel lookup. -/
inductive NatTree : Type
  | leaf (v : Nat)
  | node (l r : NatTree)

/-- Bit-reversed tree indexing: `NatTree.get d idx t` walks `d` levels using the low bits of `idx`.
Leaves are arranged in bit-reversed order so each level uses only `idx &&& 1` and `idx >>> 1`. -/
@[expose] def NatTree.get : Nat → Nat → NatTree → Nat
  | 0, _, .leaf v => v
  | d + 1, idx, .node l r =>
    if idx &&& 1 == 0 then l.get d (idx >>> 1) else r.get d (idx >>> 1)
  | _, _, .leaf v => v
  | 0, _, .node l _ => l.get 0 0

/-- Extract a single bit at index `i` from a `NatTree` packing 256 bits per leaf. -/
@[expose] def NatTree.getBit256 (d : Nat) (t : NatTree) (i : Nat) : Bool :=
  ((t.get d (i >>> 8)) >>> (i &&& 255)) &&& 1 == 1

/-- Structural power-of-two checker verifying `f i = true` for every `i` with
`lo ≤ i < min hi (lo + 2 ^ d)`. Short-circuits when `lo ≥ hi`. -/
@[expose] def checkRange (f : Nat → Bool) (hi : Nat) : Nat → Nat → Bool
  | 0, lo => if lo < hi then f lo else true
  | d + 1, lo =>
    if lo < hi then
      checkRange f hi d lo && checkRange f hi d (lo + (1 <<< d))
    else true

theorem checkRange_eq_true {f : Nat → Bool} {hi d lo : Nat}
    (h : checkRange f hi d lo = true) :
    ∀ i, lo ≤ i → i < hi → i < lo + 2 ^ d → f i = true := by
  induction d generalizing lo with
  | zero =>
    intro i hlo hhi hlt
    have hi_eq : i = lo := by omega
    subst hi_eq
    simpa [checkRange, hhi] using h
  | succ d ih =>
    intro i hlo hhi hlt
    have hlo_lt : lo < hi := by omega
    simp only [checkRange, hlo_lt, ↓reduceIte, Bool.and_eq_true] at h
    have hshift : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
    rw [hshift] at h
    by_cases hmid : i < lo + 2 ^ d
    · exact ih h.1 i hlo hhi hmid
    · exact ih h.2 i (by omega) hhi (by rw [Nat.pow_succ] at hlt; omega)

theorem checkRange_zero {f : Nat → Bool} {hi d : Nat}
    (h : checkRange f hi d 0 = true) (hpow : hi ≤ 2 ^ d) :
    ∀ i, i < hi → f i = true := by
  intro i hi'
  exact checkRange_eq_true h i (Nat.zero_le i) hi' (by omega)

theorem checkRange_succ (f : Nat → Bool) (hi d lo : Nat) :
    checkRange f hi (d + 1) lo =
      if lo < hi then checkRange f hi d lo && checkRange f hi d (lo + (1 <<< d)) else true := rfl

/-- Check a boolean predicate on `0, 1, 2, 3`. -/
@[expose] def checkNat4 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3

theorem checkNat4_eq_true {f : Nat → Bool} (h : checkNat4 f = true) :
    ∀ c < 4, f c = true := by
  simp only [checkNat4, Bool.and_eq_true] at h
  intro c hc
  match c, hc with
  | 0, _ => exact h.1.1.1
  | 1, _ => exact h.1.1.2
  | 2, _ => exact h.1.2
  | 3, _ => exact h.2

/-- Check a boolean predicate on `0, 1, 2, 3, 4`. -/
@[expose] def checkNat5 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4

theorem checkNat5_eq_true {f : Nat → Bool} (h : checkNat5 f = true) :
    ∀ c < 5, f c = true := by
  simp only [checkNat5, Bool.and_eq_true] at h
  intro c hc
  match c, hc with
  | 0, _ => exact h.1.1.1.1
  | 1, _ => exact h.1.1.1.2
  | 2, _ => exact h.1.1.2
  | 3, _ => exact h.1.2
  | 4, _ => exact h.2

/-! ### Bit-packed partial DFA (`CompactDFA`) -/

/-- A bit-packed partial DFA over `Fin alphabetSize` with states `0 .. numStates - 1`.
Missing transitions are represented by any code `≥ numStates` (canonically `deadCode`). -/
structure CompactDFA : Type where
  /-- Alphabet cardinality (`4` for `Sym`, `5` for `AugSym`). -/
  alphabetSize : Nat
  /-- Number of valid automaton states (`0 .. numStates - 1`). -/
  numStates : Nat
  /-- Initial state index. -/
  start : Nat
  /-- Canonical dead-state sentinel code (`≥ numStates`). -/
  deadCode : Nat
  /-- Depth of the bit-packed transition lookup tree `transTree`. -/
  transDepth : Nat
  /-- Bit shift dividing a state index into its `transTree` leaf index. -/
  transShift : Nat
  /-- Bitmask extracting the within-leaf slot index of a state. -/
  transSlotMask : Nat
  /-- Bit width of each stored target state code. -/
  stateBits : Nat
  /-- Bitmask `(1 <<< stateBits) - 1` isolating one stored target state code. -/
  stateMask : Nat
  /-- Balanced binary tree storing the bit-packed transition table. -/
  transTree : NatTree
  /-- Depth of the acceptance bitmap tree `acceptTree`. -/
  acceptDepth : Nat
  /-- Balanced binary tree storing 256 acceptance bits per leaf. -/
  acceptTree : NatTree

/-- Normalize any state code `≥ D.numStates` to `D.deadCode`. -/
@[expose] def CompactDFA.norm (D : CompactDFA) (q : Nat) : Nat :=
  if q < D.numStates then q else D.deadCode

/-- Single transition step in `CompactDFA`, returning `< D.numStates` if defined, else
`D.deadCode`. -/
@[expose] def CompactDFA.stepNat (D : CompactDFA) (q c : Nat) : Nat :=
  if q < D.numStates then
    let word := D.transTree.get D.transDepth (q >>> D.transShift)
    let shift := ((q &&& D.transSlotMask) * D.alphabetSize + c) * D.stateBits
    let v := (word >>> shift) &&& D.stateMask
    if v < D.numStates then v else D.deadCode
  else D.deadCode

/-- Acceptance test for state `q` in `CompactDFA`. -/
@[expose] def CompactDFA.isAccept (D : CompactDFA) (q : Nat) : Bool :=
  q < D.numStates && D.acceptTree.getBit256 D.acceptDepth q

/-- Evaluate a `CompactDFA` on a list of symbol indices starting from `q`. -/
@[expose] def CompactDFA.evalNat (D : CompactDFA) : Nat → List Nat → Nat
  | q, [] => D.norm q
  | q, c :: cs => D.evalNat (D.stepNat q c) cs

/-- Whether `D` accepts a list of symbol indices. -/
@[expose] def CompactDFA.acceptsNat (D : CompactDFA) (w : List Nat) : Bool :=
  D.isAccept (D.evalNat D.start w)

theorem CompactDFA.stepNat_of_ge (D : CompactDFA) {q : Nat} (hq : ¬ q < D.numStates) (c : Nat) :
    D.stepNat q c = D.deadCode := by
  simp [CompactDFA.stepNat, hq]

theorem CompactDFA.stepNat_norm (D : CompactDFA) (q c : Nat) (hdead : D.numStates ≤ D.deadCode) :
    D.stepNat (D.norm q) c = D.stepNat q c := by
  unfold CompactDFA.norm
  split_ifs with h
  · rfl
  · rw [D.stepNat_of_ge (by omega), D.stepNat_of_ge h]

theorem CompactDFA.evalNat_norm (D : CompactDFA) (q : Nat) (w : List Nat)
    (hdead : D.numStates ≤ D.deadCode) :
    D.evalNat (D.norm q) w = D.evalNat q w := by
  cases w with
  | nil =>
    simp only [CompactDFA.evalNat, CompactDFA.norm]
    split_ifs <;> omega
  | cons c cs =>
    simp only [CompactDFA.evalNat, D.stepNat_norm q c hdead]

theorem CompactDFA.evalNat_dead (D : CompactDFA) (w : List Nat)
    (hdead : D.numStates ≤ D.deadCode) :
    D.evalNat D.deadCode w = D.deadCode := by
  induction w with
  | nil => simp [CompactDFA.evalNat, CompactDFA.norm, Nat.not_lt.mpr hdead]
  | cons c cs ih =>
    simp only [CompactDFA.evalNat, D.stepNat_of_ge (Nat.not_lt.mpr hdead), ih]

theorem CompactDFA.evalNat_append (D : CompactDFA) (q : Nat) (u v : List Nat)
    (hdead : D.numStates ≤ D.deadCode) :
    D.evalNat q (u ++ v) = D.evalNat (D.evalNat q u) v := by
  induction u generalizing q with
  | nil => exact (D.evalNat_norm q v hdead).symm
  | cons c cs ih => exact ih (D.stepNat q c)

theorem CompactDFA.evalNat_lt_or_dead (D : CompactDFA) (q : Nat) (w : List Nat) :
    D.evalNat q w < D.numStates ∨ D.evalNat q w = D.deadCode := by
  induction w generalizing q with
  | nil =>
    simp only [CompactDFA.evalNat, CompactDFA.norm]
    split_ifs with h
    · exact Or.inl h
    · exact Or.inr rfl
  | cons c cs ih => exact ih (D.stepNat q c)

theorem CompactDFA.isAccept_dead (D : CompactDFA) (hdead : D.numStates ≤ D.deadCode) :
    D.isAccept D.deadCode = false := by
  simp [CompactDFA.isAccept, Nat.not_lt.mpr hdead]

theorem CompactDFA.norm_of_lt (D : CompactDFA) {q : Nat} (hq : q < D.numStates) :
    D.norm q = q := by
  simp [CompactDFA.norm, hq]

theorem CompactDFA.norm_of_ge (D : CompactDFA) {q : Nat} (hq : ¬ q < D.numStates) :
    D.norm q = D.deadCode := by
  simp [CompactDFA.norm, hq]

theorem CompactDFA.isAccept_of_ge (D : CompactDFA) {q : Nat} (hq : ¬ q < D.numStates) :
    D.isAccept q = false := by
  simp [CompactDFA.isAccept, hq]

theorem CompactDFA.lt_numStates_of_isAccept (D : CompactDFA) {q : Nat}
    (h : D.isAccept q = true) : q < D.numStates := by
  unfold CompactDFA.isAccept at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem CompactDFA.isAccept_norm (D : CompactDFA) (hdead : D.numStates ≤ D.deadCode) (q : Nat) :
    D.isAccept (D.norm q) = D.isAccept q := by
  by_cases hq : q < D.numStates
  · rw [D.norm_of_lt hq]
  · rw [D.norm_of_ge hq, D.isAccept_dead hdead, D.isAccept_of_ge hq]

theorem CompactDFA.stepNat_lt_or_dead (D : CompactDFA) (q c : Nat) :
    D.stepNat q c < D.numStates ∨ D.stepNat q c = D.deadCode := by
  unfold CompactDFA.stepNat
  dsimp only
  split_ifs with h1 h2
  · exact Or.inl h2
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem CompactDFA.stepNat_eq_dead_of_not_lt (D : CompactDFA) {q c : Nat}
    (h : ¬ D.stepNat q c < D.numStates) : D.stepNat q c = D.deadCode :=
  (D.stepNat_lt_or_dead q c).resolve_left h

theorem CompactDFA.evalNat_nil (D : CompactDFA) (q : Nat) :
    D.evalNat q [] = D.norm q := rfl

theorem CompactDFA.evalNat_nil_of_lt (D : CompactDFA) {q : Nat} (hq : q < D.numStates) :
    D.evalNat q [] = q := by
  rw [D.evalNat_nil, D.norm_of_lt hq]

theorem CompactDFA.evalNat_cons (D : CompactDFA) (q c : Nat) (cs : List Nat) :
    D.evalNat q (c :: cs) = D.evalNat (D.stepNat q c) cs := rfl

theorem CompactDFA.evalNat_singleton (D : CompactDFA) (hdead : D.numStates ≤ D.deadCode)
    (q c : Nat) : D.evalNat q [c] = D.stepNat q c := by
  rw [D.evalNat_cons, D.evalNat_nil]
  rcases D.stepNat_lt_or_dead q c with h | h
  · exact D.norm_of_lt h
  · rw [h, D.norm_of_ge (Nat.not_lt.mpr hdead)]

theorem CompactDFA.evalNat_of_ge (D : CompactDFA) (hdead : D.numStates ≤ D.deadCode)
    {q : Nat} (hq : ¬ q < D.numStates) (w : List Nat) :
    D.evalNat q w = D.deadCode := by
  cases w with
  | nil => exact D.norm_of_ge hq
  | cons c cs => rw [D.evalNat_cons, D.stepNat_of_ge hq, D.evalNat_dead cs hdead]

theorem CompactDFA.lt_numStates_of_evalNat_lt (D : CompactDFA) (hdead : D.numStates ≤ D.deadCode)
    {q : Nat} {w : List Nat} (h : D.evalNat q w < D.numStates) : q < D.numStates := by
  by_contra hge
  rw [D.evalNat_of_ge hdead hge w] at h
  omega

theorem CompactDFA.isAccept_evalNat_nil (D : CompactDFA) (hdead : D.numStates ≤ D.deadCode)
    (q : Nat) : D.isAccept (D.evalNat q []) = D.isAccept q :=
  D.isAccept_norm hdead q

theorem CompactDFA.acceptsNat_eq_isAccept (D : CompactDFA) (w : List Nat) :
    D.acceptsNat w = D.isAccept (D.evalNat D.start w) := rfl

/-- Convert a `CompactDFA` into a `FST.PartialDFA Sym (Fin D.numStates)`. -/
def CompactDFA.toPartialDFASym (D : CompactDFA) (hstart : D.start < D.numStates) :
    FST.PartialDFA Sym (Fin D.numStates) where
  start := ⟨D.start, hstart⟩
  step q a :=
    let v := D.stepNat q.val a.toFin.val
    if hv : v < D.numStates then some ⟨v, hv⟩ else none
  accept q := D.isAccept q.val

/-- Convert a `CompactDFA` into a `FST.PartialDFA AugSym (Fin D.numStates)`. -/
def CompactDFA.toPartialDFAAug (D : CompactDFA) (hstart : D.start < D.numStates) :
    FST.PartialDFA AugSym (Fin D.numStates) where
  start := ⟨D.start, hstart⟩
  step q a :=
    let v := D.stepNat q.val a.toFin.val
    if hv : v < D.numStates then some ⟨v, hv⟩ else none
  accept q := D.isAccept q.val

private theorem toPartialDFASym_evalFrom (D : CompactDFA) (hstart : D.start < D.numStates)
    (hdead : D.numStates ≤ D.deadCode) (q : Fin D.numStates) (w : List Sym) :
    ((D.toPartialDFASym hstart).evalFrom (some q) w = none ∧
      D.evalNat q.val (w.map fun a ↦ a.toFin.val) = D.deadCode) ∨
    ∃ r : Fin D.numStates, (D.toPartialDFASym hstart).evalFrom (some q) w = some r ∧
      D.evalNat q.val (w.map fun a ↦ a.toFin.val) = r.val := by
  induction w generalizing q with
  | nil =>
    right
    exact ⟨q, rfl, by simp [CompactDFA.evalNat, CompactDFA.norm, q.isLt]⟩
  | cons a rest ih =>
    simp only [FST.PartialDFA.evalFrom_cons_some, List.map_cons, CompactDFA.evalNat]
    have hstep_def : (D.toPartialDFASym hstart).step q a =
        if hv : D.stepNat q.val a.toFin.val < D.numStates
        then some ⟨D.stepNat q.val a.toFin.val, hv⟩ else none := rfl
    rw [hstep_def]
    by_cases hv : D.stepNat q.val a.toFin.val < D.numStates
    · simp only [hv, ↓reduceDIte]
      exact ih ⟨D.stepNat q.val a.toFin.val, hv⟩
    · left
      simp only [hv, ↓reduceDIte, FST.PartialDFA.evalFrom_none, true_and]
      have hstep : D.stepNat q.val a.toFin.val = D.deadCode := by
        unfold CompactDFA.stepNat at hv ⊢
        dsimp only at hv ⊢
        simp only [q.isLt, ↓reduceIte] at hv ⊢
        split_ifs at hv ⊢ with h'
        · exact absurd h' hv
        · rfl
      rw [hstep, D.evalNat_dead _ hdead]

theorem CompactDFA.mem_accepts_toPartialDFASym_iff (D : CompactDFA)
    (hstart : D.start < D.numStates) (hdead : D.numStates ≤ D.deadCode) (w : List Sym) :
    w ∈ (D.toPartialDFASym hstart).accepts ↔
      D.acceptsNat (w.map fun a ↦ a.toFin.val) = true := by
  simp only [FST.PartialDFA.mem_accepts_iff_evalFrom, CompactDFA.acceptsNat]
  have hst : (D.toPartialDFASym hstart).start = ⟨D.start, hstart⟩ := rfl
  have hacc : ∀ q : Fin D.numStates, (D.toPartialDFASym hstart).accept q = D.isAccept q.val :=
    fun _ ↦ rfl
  rw [hst]
  rcases toPartialDFASym_evalFrom D hstart hdead ⟨D.start, hstart⟩ w with
    ⟨hnone, hev⟩ | ⟨r, hsome, hev⟩
  · rw [hnone, hev, D.isAccept_dead hdead]
  · rw [hsome, hev]; dsimp only; rw [hacc]

private theorem toPartialDFAAug_evalFrom (D : CompactDFA) (hstart : D.start < D.numStates)
    (hdead : D.numStates ≤ D.deadCode) (q : Fin D.numStates) (w : List AugSym) :
    ((D.toPartialDFAAug hstart).evalFrom (some q) w = none ∧
      D.evalNat q.val (w.map fun a ↦ a.toFin.val) = D.deadCode) ∨
    ∃ r : Fin D.numStates, (D.toPartialDFAAug hstart).evalFrom (some q) w = some r ∧
      D.evalNat q.val (w.map fun a ↦ a.toFin.val) = r.val := by
  induction w generalizing q with
  | nil =>
    right
    exact ⟨q, rfl, by simp [CompactDFA.evalNat, CompactDFA.norm, q.isLt]⟩
  | cons a rest ih =>
    simp only [FST.PartialDFA.evalFrom_cons_some, List.map_cons, CompactDFA.evalNat]
    have hstep_def : (D.toPartialDFAAug hstart).step q a =
        if hv : D.stepNat q.val a.toFin.val < D.numStates
        then some ⟨D.stepNat q.val a.toFin.val, hv⟩ else none := rfl
    rw [hstep_def]
    by_cases hv : D.stepNat q.val a.toFin.val < D.numStates
    · simp only [hv, ↓reduceDIte]
      exact ih ⟨D.stepNat q.val a.toFin.val, hv⟩
    · left
      simp only [hv, ↓reduceDIte, FST.PartialDFA.evalFrom_none, true_and]
      have hstep : D.stepNat q.val a.toFin.val = D.deadCode := by
        unfold CompactDFA.stepNat at hv ⊢
        dsimp only at hv ⊢
        simp only [q.isLt, ↓reduceIte] at hv ⊢
        split_ifs at hv ⊢ with h'
        · exact absurd h' hv
        · rfl
      rw [hstep, D.evalNat_dead _ hdead]

theorem CompactDFA.mem_accepts_toPartialDFAAug_iff (D : CompactDFA)
    (hstart : D.start < D.numStates) (hdead : D.numStates ≤ D.deadCode) (w : List AugSym) :
    w ∈ (D.toPartialDFAAug hstart).accepts ↔
      D.acceptsNat (w.map fun a ↦ a.toFin.val) = true := by
  simp only [FST.PartialDFA.mem_accepts_iff_evalFrom, CompactDFA.acceptsNat]
  have hst : (D.toPartialDFAAug hstart).start = ⟨D.start, hstart⟩ := rfl
  have hacc : ∀ q : Fin D.numStates, (D.toPartialDFAAug hstart).accept q = D.isAccept q.val :=
    fun _ ↦ rfl
  rw [hst]
  rcases toPartialDFAAug_evalFrom D hstart hdead ⟨D.start, hstart⟩ w with
    ⟨hnone, hev⟩ | ⟨r, hsome, hev⟩
  · rw [hnone, hev, D.isAccept_dead hdead]
  · rw [hsome, hev]; dsimp only; rw [hacc]

/-! ### Deterministic 17-state Mealy machine for `ValidPlus` and `audioactivePlus` -/

/-- One letter step of the 17-state deterministic Mealy machine for `Audio_+`.
State encoding:
- `0`: no symbol seen yet (only marks or empty prefix).
- `1 + 3 * a + r` (`a ∈ {0..3}, r ∈ {0..2}`): pending run of `r + 1` copies of `a`.
- `13 + a` (`a ∈ {0..3}`): last symbol was `a`, already flushed by a mark (`◇`).
- `17`: dead state (invalid input: `aaaa` or `a ◇^+ a`). -/
@[expose] def pendStep (p c : Nat) : Nat × List Nat :=
  if p >= 17 then (17, [])
  else if c == 4 then
    if p == 0 then (0, [4])
    else if p <= 12 then
      let a := (p - 1) / 3
      let r := (p - 1) % 3
      (13 + a, [r, a, 4])
    else (p, [4])
  else
    if p == 0 then (1 + 3 * c, [])
    else if p <= 12 then
      let a := (p - 1) / 3
      let r := (p - 1) % 3
      if c == a then
        if r < 2 then (1 + 3 * a + (r + 1), [])
        else (17, [])
      else (1 + 3 * c, [r, a])
    else
      let a := p - 13
      if c == a then (17, [])
      else (1 + 3 * c, [])

/-- End-of-word flush for the 17-state Mealy machine. -/
@[expose] def pendFlush (p : Nat) : List Nat :=
  if 1 <= p && p <= 12 then
    let a := (p - 1) / 3
    let r := (p - 1) % 3
    [r, a]
  else []

/-- Fold `pendStep` across a word without flushing at end of input. -/
@[expose] def runPendSteps : Nat → List Nat → Nat × List Nat
  | p, [] => (p, [])
  | p, c :: cs =>
    let step := pendStep p c
    let rest := runPendSteps step.1 cs
    (rest.1, step.2 ++ rest.2)

/-- Full Mealy run (steps followed by end-of-word flush). -/
@[expose] def runPend (p : Nat) (w : List Nat) : Nat × List Nat :=
  let res := runPendSteps p w
  (res.1, res.2 ++ pendFlush res.1)

theorem runPendSteps_nil (p : Nat) : runPendSteps p [] = (p, []) := rfl

theorem runPendSteps_cons (p c : Nat) (cs : List Nat) :
    runPendSteps p (c :: cs) =
      ((runPendSteps (pendStep p c).1 cs).1,
        (pendStep p c).2 ++ (runPendSteps (pendStep p c).1 cs).2) := rfl

theorem runPend_snd (p : Nat) (w : List Nat) :
    (runPend p w).2 = (runPendSteps p w).2 ++ pendFlush (runPendSteps p w).1 := rfl

private theorem runPendSteps_dead {p : Nat} (hp : 17 ≤ p) (w : List Nat) :
    (runPendSteps p w).1 = 17 ∨ (w = [] ∧ (runPendSteps p w).1 = p) := by
  induction w generalizing p with
  | nil => exact Or.inr ⟨rfl, rfl⟩
  | cons c cs ih =>
    have hstep : pendStep p c = (17, []) := by simp [pendStep, hp]
    simp only [runPendSteps, hstep]
    rcases ih (by omega : 17 ≤ 17) with h | ⟨_, h⟩ <;> exact Or.inl h

private theorem runPend_dead_ge {p : Nat} (hp : 17 ≤ p) (w : List Nat) :
    17 ≤ (runPendSteps p w).1 := by
  rcases runPendSteps_dead hp w with h | ⟨_, h⟩ <;> omega

private theorem validPlus_of_infix {u w : List AugSym} (hinf : u <:+: w) (hw : ValidPlus w) :
    ValidPlus u := by
  have h1 : w ∈ audioPlusTransducer.inputLang := by
    rw [FST.mem_inputLang_iff]
    exact ⟨audioactivePlus w, (translates_audioPlus_iff _ _).mpr ⟨hw, rfl⟩⟩
  rw [inputLang_audioPlus_iff] at h1
  have h2 : u ∈ audioPlusTransducer.inputLang := by
    rw [inputLang_audioPlus_iff]
    exact ⟨fun a h ↦ h1.1 a (h.trans hinf), fun a k hk h ↦ h1.2 a k hk (h.trans hinf)⟩
  rw [FST.mem_inputLang_iff] at h2
  obtain ⟨v, hv⟩ := h2
  exact ((translates_audioPlus_iff _ _).mp hv).1

private theorem sym_toFin_val_lt (a : Sym) : a.toFin.val < 4 := a.toFin.isLt

private theorem sym_ofFin_toFin_val (a : Sym) (h : a.toFin.val < 4) :
    Sym.ofFin ⟨a.toFin.val, h⟩ = a := by
  cases a <;> rfl

private theorem projSym_count_eq (r : Nat) (hr : r < 3) :
    (projSym ⟨r + 1, by omega⟩).toFin.val = r := by
  match r, hr with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

private theorem strip_eq_nil_or_head_ne_of_validPlus_sym_mark (a : Sym) (w : List AugSym) :
    ValidPlus (.sym a :: .mark :: w) ↔
      ValidPlus w ∧ (WithMark.strip w = [] ∨ (WithMark.strip w).head? ≠ some a) := by
  constructor
  · intro hval
    have hw : ValidPlus w := validPlus_of_infix ⟨[.sym a, .mark], [], by simp⟩ hval
    refine ⟨hw, ?_⟩
    have hmarks : ∀ (zs : List AugSym),
        ∃ m zs', zs = List.replicate m .mark ++ zs' ∧ ∀ r, zs' ≠ .mark :: r := by
      intro zs
      induction zs with
      | nil => exact ⟨0, [], rfl, fun _ h ↦ by cases h⟩
      | cons c zs' ihz =>
        cases c with
        | mark =>
          obtain ⟨m, r, hr, hne⟩ := ihz
          exact ⟨m + 1, r, by rw [List.replicate_succ, List.cons_append, ← hr], hne⟩
        | sym b =>
          exact ⟨0, .sym b :: zs', rfl, fun _ h ↦ by cases h⟩
    have hstrip_rep : ∀ m : ℕ, WithMark.strip (List.replicate m (WithMark.mark : AugSym)) = [] := by
      intro m
      induction m with
      | zero => rfl
      | succ j ih => simpa [List.replicate_succ] using ih
    obtain ⟨m, zs', hzs, hne_m⟩ := hmarks w
    cases zs' with
    | nil => left; simp [hzs, hstrip_rep]
    | cons z zs'' =>
      cases z with
      | mark => exact absurd rfl (hne_m zs'')
      | sym b =>
        right
        simp only [hzs, WithMark.strip_append, hstrip_rep, List.nil_append,
          WithMark.strip_sym, List.head?_cons, ne_eq, Option.some.injEq]
        intro hba
        subst b
        have hin : .sym a :: .mark :: w ∈ audioPlusTransducer.inputLang := by
          rw [FST.mem_inputLang_iff]
          exact ⟨audioactivePlus _, (translates_audioPlus_iff _ _).mpr ⟨hval, rfl⟩⟩
        rw [inputLang_audioPlus_iff] at hin
        refine hin.2 a (m + 1) (by omega) ⟨[], zs'', ?_⟩
        rw [hzs, List.replicate_succ]
        simp [List.append_assoc]
  · rintro ⟨hw, hhead⟩
    have h1 := validPlus_run_append a 1 (by decide) (.mark :: w)
      (by simpa using hhead) ((validPlus_mark_cons w).mpr hw)
    simpa using h1.1

private theorem audioactivePlus_sym_mark (a : Sym) (w : List AugSym)
    (hw : ValidPlus w) (hhead : WithMark.strip w = [] ∨ (WithMark.strip w).head? ≠ some a) :
    audioactivePlus (.sym a :: .mark :: w) = [.sym .one, .sym a, .mark] ++ audioactivePlus w := by
  have h1 := validPlus_run_append a 1 (by decide) (.mark :: w)
    (by simpa using hhead) ((validPlus_mark_cons w).mpr hw)
  simpa [projSym_one, audioactivePlus_mark_cons] using h1.2

private def prefixOfPend (p : Nat) : List AugSym :=
  if p = 0 then []
  else if p ≤ 12 then
    let a := (p - 1) / 3
    let r := (p - 1) % 3
    if ha : a < 4 then List.replicate (r + 1) (.sym (Sym.ofFin ⟨a, ha⟩)) else []
  else if p < 17 then
    let a := p - 13
    if ha : a < 4 then [.sym (Sym.ofFin ⟨a, ha⟩), .mark] else []
  else []

private def emittedOfPend (p : Nat) : List Nat :=
  if 13 ≤ p ∧ p < 17 then [0, p - 13, 4] else []

private theorem map_toFin_eq_of_sym (a : Sym) :
    AugSym.toFin (.sym a) = ⟨a.toFin.val, by have := a.toFin.isLt; omega⟩ := by
  cases a <;> rfl

private theorem augSym_toFin_sym_ofFin (a : Nat) (ha : a < 4) :
    (AugSym.toFin (.sym (Sym.ofFin ⟨a, ha⟩))).val = a := by
  match a, ha with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl

private theorem validPlus_and_out_of_run_mark (a : Sym) (r : Nat) (hr : r < 3) (ws : List AugSym) :
    (ValidPlus (List.replicate (r + 1) (.sym a) ++ .mark :: ws) ↔
      ValidPlus (.sym a :: .mark :: ws)) ∧
    (ValidPlus (.sym a :: .mark :: ws) →
      audioactivePlus (List.replicate (r + 1) (.sym a) ++ .mark :: ws) =
        [.sym (projSym ⟨r + 1, by omega⟩), .sym a, .mark] ++ audioactivePlus ws) := by
  constructor
  · constructor
    · intro hval
      have hws : ValidPlus (.mark :: ws) :=
        validPlus_of_infix ⟨List.replicate (r + 1) (.sym a), [], by simp⟩ hval
      rw [validPlus_mark_cons] at hws
      have hstrip_ne : WithMark.strip ws = [] ∨ (WithMark.strip ws).head? ≠ some a := by
        have htail : .sym a :: .mark :: ws <:+: List.replicate (r + 1) (.sym a) ++ .mark :: ws := by
          refine ⟨List.replicate r (.sym a), [], ?_⟩
          rw [List.replicate_succ', List.append_assoc]
          simp
        exact ((strip_eq_nil_or_head_ne_of_validPlus_sym_mark a ws).mp
          (validPlus_of_infix htail hval)).2
      exact (strip_eq_nil_or_head_ne_of_validPlus_sym_mark a ws).mpr ⟨hws, hstrip_ne⟩
    · intro hval
      obtain ⟨hws, hhead⟩ := (strip_eq_nil_or_head_ne_of_validPlus_sym_mark a ws).mp hval
      exact (validPlus_run_append a ⟨r + 1, by omega⟩ (show r + 1 ≤ 3 by omega) (.mark :: ws)
        (by simpa using hhead) ((validPlus_mark_cons ws).mpr hws)).1
  · intro hval
    obtain ⟨hws, hhead⟩ := (strip_eq_nil_or_head_ne_of_validPlus_sym_mark a ws).mp hval
    have h := (validPlus_run_append a ⟨r + 1, by omega⟩ (show r + 1 ≤ 3 by omega) (.mark :: ws)
      (by simpa using hhead) ((validPlus_mark_cons ws).mpr hws)).2
    simpa [audioactivePlus_mark_cons] using h

private theorem runPend_inv (w : List AugSym) :
    ∀ p : Nat, p < 17 →
      let res := runPend p (w.map fun c ↦ c.toFin.val)
      (res.1 < 17 ↔ ValidPlus (prefixOfPend p ++ w)) ∧
      (ValidPlus (prefixOfPend p ++ w) →
        emittedOfPend p ++ res.2 =
          (audioactivePlus (prefixOfPend p ++ w)).map fun c ↦ c.toFin.val) := by
  induction w with
  | nil =>
    intro p hp
    simp only [List.map_nil, runPend, runPendSteps, List.nil_append, List.append_nil]
    by_cases hp0 : p = 0
    · subst hp0
      have hnil : audioactivePlus [] = [] := rfl
      simp [prefixOfPend, emittedOfPend, pendFlush, validPlus_nil, hnil]
    · by_cases hp12 : p ≤ 12
      · set a := (p - 1) / 3
        set r := (p - 1) % 3
        have ha : a < 4 := by omega
        have hr : r < 3 := by omega
        have hpref : prefixOfPend p = List.replicate (r + 1) (.sym (Sym.ofFin ⟨a, ha⟩)) := by
          simp [prefixOfPend, hp0, hp12, ha, a, r]
        have hem : emittedOfPend p = [] := by simp [emittedOfPend]; omega
        have hfl : pendFlush p = [r, a] := by
          simp [pendFlush, show 1 ≤ p by omega, hp12, a, r]
        have hvr := validPlus_run_append (Sym.ofFin ⟨a, ha⟩) ⟨r + 1, by omega⟩
          (show r + 1 ≤ 3 by omega) [] (Or.inl rfl) validPlus_nil
        change ValidPlus (List.replicate (r + 1) (.sym (Sym.ofFin ⟨a, ha⟩)) ++ []) ∧
          audioactivePlus (List.replicate (r + 1) (.sym (Sym.ofFin ⟨a, ha⟩)) ++ []) = _ at hvr
        rw [List.append_nil] at hvr
        have hnil : audioactivePlus [] = [] := rfl
        rw [hpref, hem, hfl, List.nil_append]
        refine ⟨by simp [hp, hvr.1], fun _ ↦ ?_⟩
        rw [hvr.2, hnil, List.append_nil]
        simp [map_toFin_eq_of_sym, projSym_count_eq r hr]
      · set a := p - 13
        have ha : a < 4 := by omega
        have hpref : prefixOfPend p = [.sym (Sym.ofFin ⟨a, ha⟩), .mark] := by
          simp [prefixOfPend, hp0, hp12, hp, ha, a]
        have hem : emittedOfPend p = [0, a, 4] := by
          simp [emittedOfPend, hp, show 13 ≤ p by omega, a]
        have hfl : pendFlush p = [] := by simp [pendFlush, show ¬ p ≤ 12 by omega]
        have hval : ValidPlus [.sym (Sym.ofFin ⟨a, ha⟩), .mark] :=
          (strip_eq_nil_or_head_ne_of_validPlus_sym_mark _ []).mpr ⟨validPlus_nil, Or.inl rfl⟩
        have hout := audioactivePlus_sym_mark (Sym.ofFin ⟨a, ha⟩) [] validPlus_nil (Or.inl rfl)
        have hnil : audioactivePlus [] = [] := rfl
        rw [hpref, hem, hfl, List.append_nil]
        refine ⟨by simp [hp, hval], fun _ ↦ ?_⟩
        rw [hout, hnil, List.append_nil]
        simp only [List.map_cons, List.map_nil, augSym_toFin_sym_ofFin a ha]
        rfl
  | cons x ws ih =>
    intro p hp
    simp only [List.map_cons, runPend, runPendSteps, List.append_assoc]
    change ((runPend (pendStep p x.toFin.val).1 (ws.map fun c ↦ c.toFin.val)).1 < 17 ↔ _) ∧
      (ValidPlus _ → emittedOfPend p ++ ((pendStep p x.toFin.val).2 ++
        (runPend (pendStep p x.toFin.val).1 (ws.map fun c ↦ c.toFin.val)).2) = _)
    cases x with
    | mark =>
      have hxval : (AugSym.toFin .mark).val = 4 := rfl
      rw [hxval]
      by_cases hp0 : p = 0
      · subst hp0
        have hst : pendStep 0 4 = (0, [4]) := rfl
        rw [hst]
        obtain ⟨ih1, ih2⟩ := ih 0 (by omega)
        simp only [prefixOfPend, emittedOfPend, ↓reduceIte, List.nil_append,
          Nat.not_le.mpr (by omega : 0 < 13), false_and] at ih1 ih2 ⊢
        rw [validPlus_mark_cons, audioactivePlus_mark_cons]
        refine ⟨ih1, fun h ↦ ?_⟩
        rw [List.map_cons, hxval, List.singleton_append, ih2 h]
      · by_cases hp12 : p ≤ 12
        · set a := (p - 1) / 3
          set r := (p - 1) % 3
          have ha : a < 4 := by omega
          have hr : r < 3 := by omega
          have hst : pendStep p 4 = (13 + a, [r, a, 4]) := by
            simp [pendStep, show ¬ p ≥ 17 by omega, hp0, hp12, a, r]
          rw [hst]
          obtain ⟨ih1, ih2⟩ := ih (13 + a) (by omega)
          have hpref_p : prefixOfPend p = List.replicate (r + 1) (.sym (Sym.ofFin ⟨a, ha⟩)) := by
            simp [prefixOfPend, hp0, hp12, ha, a, r]
          have hpref_next : prefixOfPend (13 + a) = [.sym (Sym.ofFin ⟨a, ha⟩), .mark] := by
            simp [prefixOfPend, show ¬ 13 + a ≤ 12 by omega, show 13 + a < 17 by omega, ha]
          have hem_p : emittedOfPend p = [] := by simp [emittedOfPend]; omega
          have hem_next : emittedOfPend (13 + a) = [0, a, 4] := by
            simp [emittedOfPend, show 13 + a < 17 by omega]
          rw [hpref_next] at ih1 ih2
          rw [hem_next] at ih2
          rw [hpref_p, hem_p, List.nil_append]
          have hvm := validPlus_and_out_of_run_mark (Sym.ofFin ⟨a, ha⟩) r hr ws
          refine ⟨ih1.trans hvm.1.symm, fun hval ↦ ?_⟩
          have hval' : ValidPlus (.sym (Sym.ofFin ⟨a, ha⟩) :: .mark :: ws) := hvm.1.mp hval
          have hout_next := ih2 hval'
          obtain ⟨hws, hhead⟩ :=
            (strip_eq_nil_or_head_ne_of_validPlus_sym_mark (Sym.ofFin ⟨a, ha⟩) ws).mp hval'
          have hcons : ([.sym (Sym.ofFin ⟨a, ha⟩), .mark] : List AugSym) ++ ws =
              .sym (Sym.ofFin ⟨a, ha⟩) :: .mark :: ws := rfl
          rw [hcons, audioactivePlus_sym_mark _ ws hws hhead, List.map_append] at hout_next
          have htail : (runPend (13 + a) (ws.map fun c ↦ c.toFin.val)).2 =
              (audioactivePlus ws).map fun c ↦ c.toFin.val := by
            have hprefix : ([.sym .one, .sym (Sym.ofFin ⟨a, ha⟩), .mark] : List AugSym).map
                (fun c ↦ c.toFin.val) = [0, a, 4] := by
              simp only [List.map_cons, List.map_nil, augSym_toFin_sym_ofFin a ha]
              rfl
            rw [hprefix] at hout_next
            exact List.append_cancel_left hout_next
          rw [htail, hvm.2 hval', List.map_append]
          simp only [List.map_cons, List.map_nil, map_toFin_eq_of_sym, projSym_count_eq r hr,
            Sym.toFin_ofFin, hxval]
        · set a := p - 13
          have ha : a < 4 := by omega
          have hst : pendStep p 4 = (p, [4]) := by
            simp [pendStep, show ¬ p ≥ 17 by omega, hp0, hp12]
          rw [hst]
          obtain ⟨ih1, ih2⟩ := ih p hp
          have hpref_p : prefixOfPend p = [.sym (Sym.ofFin ⟨a, ha⟩), .mark] := by
            simp [prefixOfPend, hp0, hp12, hp, ha, a]
          have hem_p : emittedOfPend p = [0, a, 4] := by
            simp [emittedOfPend, hp, show 13 ≤ p by omega, a]
          rw [hpref_p] at ih1 ih2 ⊢
          rw [hem_p] at ih2 ⊢
          have hval_iff : ValidPlus ([.sym (Sym.ofFin ⟨a, ha⟩), .mark] ++ .mark :: ws) ↔
              ValidPlus ([.sym (Sym.ofFin ⟨a, ha⟩), .mark] ++ ws) := by
            simp only [List.cons_append, List.nil_append,
              strip_eq_nil_or_head_ne_of_validPlus_sym_mark, validPlus_mark_cons,
              WithMark.strip_mark]
          refine ⟨ih1.trans hval_iff.symm, fun hval ↦ ?_⟩
          have hval' := hval_iff.mp hval
          have hout_next := ih2 hval'
          obtain ⟨hws, hhead⟩ :=
            (strip_eq_nil_or_head_ne_of_validPlus_sym_mark (Sym.ofFin ⟨a, ha⟩) ws).mp
              (by simpa using hval')
          have hcons : ([.sym (Sym.ofFin ⟨a, ha⟩), .mark] : List AugSym) ++ ws =
              .sym (Sym.ofFin ⟨a, ha⟩) :: .mark :: ws := rfl
          have htail : (runPend p (ws.map fun c ↦ c.toFin.val)).2 =
              (audioactivePlus ws).map fun c ↦ c.toFin.val := by
            rw [hcons, audioactivePlus_sym_mark _ ws hws hhead, List.map_append] at hout_next
            have hprefix : ([.sym .one, .sym (Sym.ofFin ⟨a, ha⟩), .mark] : List AugSym).map
                (fun c ↦ c.toFin.val) = [0, a, 4] := by
              simp only [List.map_cons, List.map_nil, augSym_toFin_sym_ofFin a ha]
              rfl
            rw [hprefix] at hout_next
            exact List.append_cancel_left hout_next
          rw [htail]
          have hout2 := audioactivePlus_sym_mark (Sym.ofFin ⟨a, ha⟩) (.mark :: ws)
            ((validPlus_mark_cons ws).mpr hws) (by simpa using hhead)
          have hcons2 : ([.sym (Sym.ofFin ⟨a, ha⟩), .mark] : List AugSym) ++ .mark :: ws =
              .sym (Sym.ofFin ⟨a, ha⟩) :: .mark :: .mark :: ws := rfl
          rw [hcons2, hout2, audioactivePlus_mark_cons, List.map_append, List.map_cons]
          simp only [List.map_cons, List.map_nil, augSym_toFin_sym_ofFin a ha, hxval]
          rfl
    | sym b =>
      have hxb : (AugSym.toFin (.sym b)).val = b.toFin.val := by cases b <;> rfl
      have hblt : b.toFin.val < 4 := b.toFin.isLt
      rw [hxb]
      by_cases hp0 : p = 0
      · subst hp0
        have hst : pendStep 0 b.toFin.val = (1 + 3 * b.toFin.val, []) := by
          simp [pendStep, show b.toFin.val ≠ 4 by omega]
        rw [hst]
        obtain ⟨ih1, ih2⟩ := ih (1 + 3 * b.toFin.val) (by omega)
        have hpref_next : prefixOfPend (1 + 3 * b.toFin.val) = [.sym b] := by
          simp [prefixOfPend, show 1 + 3 * b.toFin.val ≤ 12 by omega, hblt]
        have hem_next : emittedOfPend (1 + 3 * b.toFin.val) = [] := by
          simp [emittedOfPend]; omega
        rw [hpref_next] at ih1 ih2
        rw [hem_next] at ih2
        simpa [prefixOfPend, emittedOfPend] using And.intro ih1 ih2
      · by_cases hp12 : p ≤ 12
        · set a := (p - 1) / 3
          set r := (p - 1) % 3
          have ha : a < 4 := by omega
          have hr : r < 3 := by omega
          have hpref_p : prefixOfPend p = List.replicate (r + 1) (.sym (Sym.ofFin ⟨a, ha⟩)) := by
            simp [prefixOfPend, hp0, hp12, ha, a, r]
          have hem_p : emittedOfPend p = [] := by simp [emittedOfPend]; omega
          rw [hpref_p, hem_p, List.nil_append]
          by_cases hba : b.toFin.val = a
          · have hsym_eq : Sym.ofFin ⟨a, ha⟩ = b := by
              have : (⟨a, ha⟩ : Fin 4) = b.toFin := Fin.ext hba.symm
              rw [this, Sym.ofFin_toFin]
            rw [hsym_eq]
            by_cases hr2 : r < 2
            · have hst : pendStep p b.toFin.val = (1 + 3 * a + (r + 1), []) := by
                simp [pendStep, show ¬ p ≥ 17 by omega, show (p - 1) / 3 ≠ 4 by omega,
                  hp0, hp12, hba, hr2, a, r]
              rw [hst]
              obtain ⟨ih1, ih2⟩ := ih (1 + 3 * a + (r + 1)) (by omega)
              have hpref_next : prefixOfPend (1 + 3 * a + (r + 1)) =
                  List.replicate (r + 2) (.sym b) := by
                unfold prefixOfPend
                have hne0 : ¬ (1 + 3 * a + (r + 1) = 0) := by omega
                have hle12 : 1 + 3 * a + (r + 1) ≤ 12 := by omega
                have hdiv : (1 + 3 * a + (r + 1) - 1) / 3 = a := by omega
                have hmod : (1 + 3 * a + (r + 1) - 1) % 3 = r + 1 := by omega
                simp only [hne0, ↓reduceIte, hle12, hdiv, hmod, ha, ↓reduceDIte, hsym_eq]
              have hem_next : emittedOfPend (1 + 3 * a + (r + 1)) = [] := by
                simp [emittedOfPend]; omega
              rw [hpref_next] at ih1 ih2
              rw [hem_next, List.nil_append] at ih2
              have happ : List.replicate (r + 1) (WithMark.sym b) ++ .sym b :: ws =
                  List.replicate (r + 2) (.sym b) ++ ws := by
                rw [List.replicate_succ' (n := r + 1), List.append_assoc, List.singleton_append]
              rw [happ, List.nil_append]
              exact ⟨ih1, ih2⟩
            · have hr_eq : r = 2 := by omega
              have hst : pendStep p b.toFin.val = (17, []) := by
                simp [pendStep, show ¬ p ≥ 17 by omega, show (p - 1) / 3 ≠ 4 by omega,
                  hp0, hp12, hba, hr2, a, r]
              rw [hst]
              have hdead := runPend_dead_ge (by omega : 17 ≤ 17) (ws.map fun c ↦ c.toFin.val)
              have hnotval : ¬ ValidPlus (List.replicate (r + 1) (.sym b) ++ .sym b :: ws) := by
                intro hval
                have hin : List.replicate (r + 1) (.sym b) ++ .sym b :: ws ∈
                    audioPlusTransducer.inputLang := by
                  rw [FST.mem_inputLang_iff]
                  exact ⟨audioactivePlus _, (translates_audioPlus_iff _ _).mpr ⟨hval, rfl⟩⟩
                rw [inputLang_audioPlus_iff] at hin
                refine hin.1 b ⟨[], ws, ?_⟩
                rw [hr_eq]
                simp
              refine ⟨⟨fun hlt ↦ by simp [runPend] at hlt; omega, fun h ↦ absurd h hnotval⟩,
                fun h ↦ absurd h hnotval⟩
          · have hsym_ne : b ≠ Sym.ofFin ⟨a, ha⟩ := by
              intro h; apply hba; rw [h]; simp
            have hst : pendStep p b.toFin.val = (1 + 3 * b.toFin.val, [r, a]) := by
              simp [pendStep, show ¬ p ≥ 17 by omega, show b.toFin.val ≠ 4 by omega,
                hp0, hp12, hba, a, r]
            rw [hst]
            obtain ⟨ih1, ih2⟩ := ih (1 + 3 * b.toFin.val) (by omega)
            have hpref_next : prefixOfPend (1 + 3 * b.toFin.val) = [.sym b] := by
              simp [prefixOfPend, show 1 + 3 * b.toFin.val ≤ 12 by omega, hblt]
            have hem_next : emittedOfPend (1 + 3 * b.toFin.val) = [] := by
              simp [emittedOfPend]; omega
            rw [hpref_next, List.singleton_append] at ih1 ih2
            rw [hem_next, List.nil_append] at ih2
            have hhead : WithMark.strip (.sym b :: ws) = [] ∨
                (WithMark.strip (.sym b :: ws)).head? ≠ some (Sym.ofFin ⟨a, ha⟩) := by
              right; simp [hsym_ne]
            have hv_iff : ValidPlus (List.replicate (r + 1) (.sym (Sym.ofFin ⟨a, ha⟩)) ++
                .sym b :: ws) ↔ ValidPlus (.sym b :: ws) := by
              constructor
              · intro hval
                exact validPlus_of_infix
                  ⟨List.replicate (r + 1) (.sym (Sym.ofFin ⟨a, ha⟩)), [], by simp⟩ hval
              · intro hval
                exact (validPlus_run_append (Sym.ofFin ⟨a, ha⟩) ⟨r + 1, by omega⟩
                  (show r + 1 ≤ 3 by omega) (.sym b :: ws) hhead hval).1
            refine ⟨ih1.trans hv_iff.symm, fun hval ↦ ?_⟩
            have hval' := hv_iff.mp hval
            have hout := (validPlus_run_append (Sym.ofFin ⟨a, ha⟩) ⟨r + 1, by omega⟩
              (show r + 1 ≤ 3 by omega) (.sym b :: ws) hhead hval').2
            change audioactivePlus (List.replicate (r + 1) (.sym (Sym.ofFin ⟨a, ha⟩)) ++
              .sym b :: ws) = _ at hout
            rw [ih2 hval', hout, List.map_append]
            simp only [List.map_cons, List.map_nil, map_toFin_eq_of_sym, projSym_count_eq r hr,
              Sym.toFin_ofFin]
        · set a := p - 13
          have ha : a < 4 := by omega
          have hpref_p : prefixOfPend p = [.sym (Sym.ofFin ⟨a, ha⟩), .mark] := by
            simp [prefixOfPend, hp0, hp12, hp, ha, a]
          have hem_p : emittedOfPend p = [0, a, 4] := by
            simp [emittedOfPend, hp, show 13 ≤ p by omega, a]
          rw [hpref_p, hem_p]
          by_cases hba : b.toFin.val = a
          · have hsym_eq : Sym.ofFin ⟨a, ha⟩ = b := by
              have : (⟨a, ha⟩ : Fin 4) = b.toFin := Fin.ext hba.symm
              rw [this, Sym.ofFin_toFin]
            rw [hsym_eq]
            have hst : pendStep p b.toFin.val = (17, []) := by
              simp [pendStep, show ¬ p ≥ 17 by omega, show p - 13 ≠ 4 by omega,
                hp0, hp12, hba, a]
            rw [hst]
            have hdead := runPend_dead_ge (by omega : 17 ≤ 17) (ws.map fun c ↦ c.toFin.val)
            have hnotval : ¬ ValidPlus ([.sym b, .mark] ++ .sym b :: ws) := by
              intro hval
              have hhead :=
                ((strip_eq_nil_or_head_ne_of_validPlus_sym_mark b (.sym b :: ws)).mp
                  (by simpa using hval)).2
              simp at hhead
            refine ⟨⟨fun hlt ↦ by simp [runPend] at hlt; omega, fun h ↦ absurd h hnotval⟩,
              fun h ↦ absurd h hnotval⟩
          · have hsym_ne : b ≠ Sym.ofFin ⟨a, ha⟩ := by
              intro h; apply hba; rw [h]; simp
            have hst : pendStep p b.toFin.val = (1 + 3 * b.toFin.val, []) := by
              simp [pendStep, show ¬ p ≥ 17 by omega, show b.toFin.val ≠ 4 by omega,
                hp0, hp12, hba, a]
            rw [hst]
            obtain ⟨ih1, ih2⟩ := ih (1 + 3 * b.toFin.val) (by omega)
            have hpref_next : prefixOfPend (1 + 3 * b.toFin.val) = [.sym b] := by
              simp [prefixOfPend, show 1 + 3 * b.toFin.val ≤ 12 by omega, hblt]
            have hem_next : emittedOfPend (1 + 3 * b.toFin.val) = [] := by
              simp [emittedOfPend]; omega
            rw [hpref_next, List.singleton_append] at ih1 ih2
            rw [hem_next, List.nil_append] at ih2
            have hhead : WithMark.strip (.sym b :: ws) = [] ∨
                (WithMark.strip (.sym b :: ws)).head? ≠ some (Sym.ofFin ⟨a, ha⟩) := by
              right; simp [hsym_ne]
            have hv_iff : ValidPlus ([.sym (Sym.ofFin ⟨a, ha⟩), .mark] ++ .sym b :: ws) ↔
                ValidPlus (.sym b :: ws) := by
              simp only [List.cons_append, List.nil_append,
                strip_eq_nil_or_head_ne_of_validPlus_sym_mark, hhead, and_true]
            refine ⟨ih1.trans hv_iff.symm, fun hval ↦ ?_⟩
            have hval' := hv_iff.mp hval
            rw [List.nil_append, ih2 hval']
            have hcons : ([.sym (Sym.ofFin ⟨a, ha⟩), .mark] : List AugSym) ++ .sym b :: ws =
                .sym (Sym.ofFin ⟨a, ha⟩) :: .mark :: .sym b :: ws := rfl
            rw [hcons, audioactivePlus_sym_mark _ _ hval' hhead, List.map_append]
            simp only [List.map_cons, List.map_nil, augSym_toFin_sym_ofFin a ha]
            rfl

/-- Exact characterization of the 17-state Mealy machine on words over `AugSym`. -/
theorem runPend_spec (w : List AugSym) :
    let res := runPend 0 (w.map fun c ↦ c.toFin.val)
    (res.1 < 17 ↔ ValidPlus w) ∧
    (ValidPlus w → res.2 = (audioactivePlus w).map fun c ↦ c.toFin.val) := by
  simpa [prefixOfPend, emittedOfPend] using runPend_inv w 0 (by omega)

/-! ### Bisimulation certificate `MealyStepCert` for `Min ↔ C_+⁻¹(Mout)` -/

/-- Packed bisimulation certificate proving that `Min` accepts a marked word `w` iff
`ValidPlus w ∧ audioactivePlus w ∈ Mout.accepts`.
Each entry `i < numStates` packs 62 bits (4 entries per 256-bit leaf, `shift = 2`, `slotMask = 3`):
- bits `0..5`: `qi` (`0..63`, normalized via `Min.norm`)
- bits `6..10`: `p` (`0..17`, where `17` is dead)
- bits `11..16`: `qo` (`0..63`, normalized via `Mout.norm`)
- bits `17 + 9 * c .. 25 + 9 * c` (`c ∈ {0..4}`): target index `nxt(i, c) < numStates`. -/
structure MealyStepCert : Type where
  /-- Number of reachable bisimulation product states in the certificate. -/
  numStates : Nat
  /-- Power-of-two depth used by `checkRange` to verify all `numStates` entries. -/
  checkDepth : Nat
  /-- Depth of the bit-packed entry lookup tree `tree`. -/
  treeDepth : Nat
  /-- Balanced binary tree packing 4 64-bit bisimulation entries per leaf. -/
  tree : NatTree

/-- Extract the 64-bit packed entry `i` from a `MealyStepCert`. -/
@[expose] def MealyStepCert.entry (cert : MealyStepCert) (i : Nat) : Nat :=
  (cert.tree.get cert.treeDepth (i >>> 2) >>> ((i &&& 3) * 64)) &&& ((1 <<< 64) - 1)

/-- Extract the 17-bit triple `(qi, p, qo)` from entry `e`. -/
@[expose] def MealyStepCert.triple (e : Nat) : Nat :=
  e &&& 131071

/-- Pack a triple `(qi, p, qo)` into 17 bits (`qi : 6`, `p : 5`, `qo : 6`). -/
@[expose] def packMealyTriple (qi p qo : Nat) : Nat :=
  qi ||| (p <<< 6) ||| (qo <<< 11)

/-- Verify a single entry `i` of `MealyStepCert`. -/
@[expose] def MealyStepCert.checkEntry (Min Mout : CompactDFA) (cert : MealyStepCert)
    (i : Nat) : Bool :=
  let e := cert.entry i
  let qi := e &&& 63
  let p := (e >>> 6) &&& 31
  let qo := (e >>> 11) &&& 63
  let accIn := Min.isAccept qi
  let qoEof := if p < 17 then Mout.evalNat qo (pendFlush p) else Mout.deadCode
  let accOut := p < 17 && Mout.isAccept qoEof
  (accIn == accOut) &&
  checkNat5 fun c ↦
    let j := (e >>> (17 + 9 * c)) &&& 511
    let qi2 := Min.stepNat qi c
    let st := pendStep p c
    let p2 := st.1
    let qo2 := if p2 < 17 then Mout.evalNat qo st.2 else Mout.deadCode
    j < cert.numStates && (MealyStepCert.triple (cert.entry j) == packMealyTriple qi2 p2 qo2)

/-- Full kernel check for `MealyStepCert`. -/
@[expose] def MealyStepCert.check (Min Mout : CompactDFA) (cert : MealyStepCert) : Bool :=
  0 < cert.numStates &&
  (MealyStepCert.triple (cert.entry 0) ==
    packMealyTriple (Min.norm Min.start) 0 (Mout.norm Mout.start)) &&
  checkRange (cert.checkEntry Min Mout) cert.numStates cert.checkDepth 0

private theorem triple_eq_mp {e qi p qo : Nat} (hqi : qi < 64) (hp : p < 32) (hqo : qo < 64)
    (h : MealyStepCert.triple e = packMealyTriple qi p qo) :
    e &&& 63 = qi ∧ ((e >>> 6) &&& 31) = p ∧ ((e >>> 11) &&& 63) = qo := by
  unfold MealyStepCert.triple packMealyTriple at h
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (· &&& 63) h
    simp only [Nat.and_assoc] at this
    have h1 : 131071 &&& 63 = 63 := by decide
    rw [h1] at this
    rw [this]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 6
    · have h63 : Nat.testBit 63 k = true := by
        match k, hk with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      have hk6 : ¬ 6 ≤ k := by omega
      have hk11 : ¬ 11 ≤ k := by omega
      simp [h63, hk6, hk11]
    · have h63 : Nat.testBit 63 k = false := Nat.testBit_lt_two_pow (by
        have : 64 ≤ 2 ^ k := Nat.le_trans (by decide : 64 ≤ 2 ^ 6)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      have hqi_bit : Nat.testBit qi k = false := Nat.testBit_lt_two_pow (by
        have : 64 ≤ 2 ^ k := Nat.le_trans (by decide : 64 ≤ 2 ^ 6)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      simp [h63, hqi_bit]
  · have := congrArg (fun x ↦ (x >>> 6) &&& 31) h
    apply Nat.eq_of_testBit_eq
    intro k
    have hk_eq := congrArg (fun x ↦ Nat.testBit x k) this
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or,
      Nat.testBit_shiftLeft] at hk_eq
    by_cases hk : k < 5
    · have h31 : Nat.testBit 31 k = true := by
        match k, hk with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
      have hmask : Nat.testBit 131071 (6 + k) = true := by
        match k, hk with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
      have hqi_bit : Nat.testBit qi (6 + k) = false := Nat.testBit_lt_two_pow (by
        have : 64 ≤ 2 ^ (6 + k) := Nat.le_trans (by decide : 64 ≤ 2 ^ 6)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      have hk11 : ¬ 11 ≤ 6 + k := by omega
      have hsub : 6 + k - 6 = k := by omega
      simp only [hmask, h31, hqi_bit, hk11, Nat.le_add_right, decide_true, decide_false,
        Bool.and_true, Bool.false_or, hsub] at hk_eq
      simpa [Nat.testBit_and, Nat.testBit_shiftRight, h31] using hk_eq
    · have h31 : Nat.testBit 31 k = false := Nat.testBit_lt_two_pow (by
        have : 32 ≤ 2 ^ k := Nat.le_trans (by decide : 32 ≤ 2 ^ 5)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      have hp_bit : Nat.testBit p k = false := Nat.testBit_lt_two_pow (by
        have : 32 ≤ 2 ^ k := Nat.le_trans (by decide : 32 ≤ 2 ^ 5)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      simp [Nat.testBit_and, h31, hp_bit]
  · have := congrArg (fun x ↦ (x >>> 11) &&& 63) h
    apply Nat.eq_of_testBit_eq
    intro k
    have hk_eq := congrArg (fun x ↦ Nat.testBit x k) this
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or,
      Nat.testBit_shiftLeft] at hk_eq
    by_cases hk : k < 6
    · have h63 : Nat.testBit 63 k = true := by
        match k, hk with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      have hmask : Nat.testBit 131071 (11 + k) = true := by
        match k, hk with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
        | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      have hqi_bit : Nat.testBit qi (11 + k) = false := Nat.testBit_lt_two_pow (by
        have : 64 ≤ 2 ^ (11 + k) := Nat.le_trans (by decide : 64 ≤ 2 ^ 6)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      have hp_bit : Nat.testBit p (11 + k - 6) = false := Nat.testBit_lt_two_pow (by
        have : 32 ≤ 2 ^ (11 + k - 6) := Nat.le_trans (by decide : 32 ≤ 2 ^ 5)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      have hsub : 11 + k - 11 = k := by omega
      simp only [hmask, h63, hqi_bit, hp_bit, Nat.le_add_right, decide_true,
        Bool.and_true, Bool.false_or, Bool.and_false, hsub] at hk_eq
      simpa [Nat.testBit_and, Nat.testBit_shiftRight, h63] using hk_eq
    · have h63 : Nat.testBit 63 k = false := Nat.testBit_lt_two_pow (by
        have : 64 ≤ 2 ^ k := Nat.le_trans (by decide : 64 ≤ 2 ^ 6)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      have hqo_bit : Nat.testBit qo k = false := Nat.testBit_lt_two_pow (by
        have : 64 ≤ 2 ^ k := Nat.le_trans (by decide : 64 ≤ 2 ^ 6)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega)
      simp [Nat.testBit_and, h63, hqo_bit]

private theorem compactDFA_stepNat_lt64 (D : CompactDFA) (hnum : D.numStates ≤ 63)
    (hdead : D.deadCode < 64) (q c : Nat) : D.stepNat q c < 64 := by
  unfold CompactDFA.stepNat
  dsimp only
  split_ifs <;> omega

private theorem compactDFA_evalNat_lt64 (D : CompactDFA) (hnum : D.numStates ≤ 63)
    (hdead : D.deadCode < 64) (q : Nat) (w : List Nat) : D.evalNat q w < 64 := by
  rcases D.evalNat_lt_or_dead q w with h | h <;> omega

private theorem pendStep_lt32 (p c : Nat) (hc : c < 5) : (pendStep p c).1 < 32 := by
  unfold pendStep
  dsimp only
  split_ifs <;> dsimp only <;> omega

/-- Soundness of `MealyStepCert`: if `cert.check Min Mout = true`, then `Min` accepts a word
`w : List AugSym` iff `ValidPlus w` and `Mout` accepts `audioactivePlus w`. -/
theorem MealyStepCert.sound (Min Mout : CompactDFA) (cert : MealyStepCert)
    (hcheck : cert.check Min Mout = true)
    (hpow : cert.numStates ≤ 2 ^ cert.checkDepth)
    (hdeadIn : Min.numStates ≤ Min.deadCode) (hdeadOut : Mout.numStates ≤ Mout.deadCode)
    (hnumIn : Min.numStates ≤ 63) (hdeadIn64 : Min.deadCode < 64)
    (hnumOut : Mout.numStates ≤ 63) (hdeadOut64 : Mout.deadCode < 64)
    (w : List AugSym) :
    Min.acceptsNat (w.map fun c ↦ c.toFin.val) = true ↔
      ValidPlus w ∧ Mout.acceptsNat ((audioactivePlus w).map fun c ↦ c.toFin.val) = true := by
  simp only [MealyStepCert.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨⟨hpos, hinit⟩, hrange⟩ := hcheck
  have hall := checkRange_zero hrange hpow
  have hwalk : ∀ (ws : List Nat), (∀ c ∈ ws, c < 5) →
      ∀ i < cert.numStates, ∀ qi p qo,
        MealyStepCert.triple (cert.entry i) = packMealyTriple qi p qo →
        qi < 64 → p < 32 → qo < 64 →
        Min.isAccept (Min.evalNat qi ws) =
          let res := runPendSteps p ws
          (res.1 < 17 &&
            Mout.isAccept (if res.1 < 17 then Mout.evalNat qo (res.2 ++ pendFlush res.1)
              else Mout.deadCode)) := by
    intro ws hws
    induction ws with
    | nil =>
      intro i hi qi p qo htr hqi hp hqo
      have hent := hall i hi
      simp only [MealyStepCert.checkEntry, Bool.and_eq_true, beq_iff_eq] at hent
      obtain ⟨hqi', hp', hqo'⟩ := triple_eq_mp hqi hp hqo htr
      rw [hqi', hp', hqo'] at hent
      simp only [CompactDFA.evalNat, runPendSteps, List.nil_append]
      have hnorm_acc : Min.isAccept (Min.norm qi) = Min.isAccept qi := by
        unfold CompactDFA.norm CompactDFA.isAccept
        split_ifs with h
        · rfl
        · simp [h, Nat.not_lt.mpr hdeadIn]
      rw [hnorm_acc, hent.1]
      rfl
    | cons c cs ih =>
      intro i hi qi p qo htr hqi hp hqo
      have hc : c < 5 := hws c (List.mem_cons_self ..)
      have hcs : ∀ x ∈ cs, x < 5 := fun x hx ↦ hws x (List.mem_cons_of_mem c hx)
      have hent := hall i hi
      simp only [MealyStepCert.checkEntry, Bool.and_eq_true, beq_iff_eq] at hent
      obtain ⟨hqi', hp', hqo'⟩ := triple_eq_mp hqi hp hqo htr
      rw [hqi', hp', hqo'] at hent
      have hstep := checkNat5_eq_true hent.2 c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstep
      set j := (cert.entry i >>> (17 + 9 * c)) &&& 511
      set qi2 := Min.stepNat qi c
      set st := pendStep p c
      set p2 := st.1
      set qo2 := if p2 < 17 then Mout.evalNat qo st.2 else Mout.deadCode
      have hqi2 : qi2 < 64 := compactDFA_stepNat_lt64 Min hnumIn hdeadIn64 qi c
      have hp2 : p2 < 32 := pendStep_lt32 p c hc
      have hqo2 : qo2 < 64 := by
        dsimp [qo2]
        split_ifs
        · exact compactDFA_evalNat_lt64 Mout hnumOut hdeadOut64 qo st.2
        · exact hdeadOut64
      have hih := ih hcs j hstep.1 qi2 p2 qo2 hstep.2 hqi2 hp2 hqo2
      simp only [CompactDFA.evalNat, runPendSteps, List.append_assoc]
      change Min.isAccept (Min.evalNat qi2 cs) =
        (decide ((runPendSteps p2 cs).1 < 17) &&
          Mout.isAccept (if (runPendSteps p2 cs).1 < 17 then
            Mout.evalNat qo (st.2 ++ ((runPendSteps p2 cs).2 ++ pendFlush (runPendSteps p2 cs).1))
          else Mout.deadCode))
      rw [hih]
      by_cases hp2_lt : p2 < 17
      · simp only [qo2, hp2_lt, ↓reduceIte]
        by_cases hrf : (runPendSteps p2 cs).1 < 17
        · simp only [hrf, decide_true, Bool.true_and, ↓reduceIte]
          rw [Mout.evalNat_append qo st.2 _ hdeadOut]
        · simp [hrf]
      · have hdead_end := runPend_dead_ge (show 17 ≤ p2 by omega) cs
        have hnot : ¬ (runPendSteps p2 cs).1 < 17 := by omega
        simp [hnot]
  have hnormIn64 : Min.norm Min.start < 64 := by
    unfold CompactDFA.norm; split_ifs <;> omega
  have hnormOut64 : Mout.norm Mout.start < 64 := by
    unfold CompactDFA.norm; split_ifs <;> omega
  have hmain := hwalk (w.map fun c ↦ c.toFin.val)
    (fun c hc ↦ by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
      exact x.toFin.isLt)
    0 hpos (Min.norm Min.start) 0 (Mout.norm Mout.start) hinit hnormIn64 (by omega) hnormOut64
  rw [Min.evalNat_norm _ _ hdeadIn] at hmain
  simp only [CompactDFA.acceptsNat]
  rw [hmain]
  obtain ⟨hspec1, hspec2⟩ := runPend_spec w
  simp only [runPend] at hspec1 hspec2
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hacc⟩
    have hval : ValidPlus w := hspec1.mp hlt
    refine ⟨hval, ?_⟩
    simp only [hlt, ↓reduceIte, Mout.evalNat_norm _ _ hdeadOut] at hacc
    rwa [← hspec2 hval]
  · rintro ⟨hval, hacc⟩
    have hlt : (runPendSteps 0 (w.map fun c ↦ c.toFin.val)).1 < 17 := hspec1.mpr hval
    refine ⟨hlt, ?_⟩
    simp only [hlt, ↓reduceIte, Mout.evalNat_norm _ _ hdeadOut]
    rwa [hspec2 hval]

end

end Papers.arxiv_2409_20341
