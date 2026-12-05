module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import PaperLib.Combinatorics.ImpartialGame.Remoteness

import Batteries.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
# Normal Nim, Bouton's XOR Theorem, and Misère Play

This module formalizes Section 1 of Aidan Hennessey, *Tree and Tripod Nim* (`arXiv:2401.07943v1`):

1. **Normal Nim & Bouton's XOR characterization**:
   - `nimDigraph`, `wellFounded_nimDigraph`, and `nimSum` on `Fin k → ℕ`;
   - `not_nimDigraph_adj_of_nimSum_eq_zero` (no legal moves between nim-sum-`0` positions) and
     `exists_nimDigraph_adj_nimSum_eq_zero` (every nonzero nim-sum position sees a nim-sum-`0`
     position);
   - `isPPosition_nimDigraph_iff` and `isNPosition_nimDigraph_iff`.
2. **Misère play on well-founded game digraphs**:
   - `IsMiserePPosition` and `IsMisereNPosition`, sink/option unfolding, digraph isomorphism
     invariance, and single-coin stack parity (`isPPosition_nimDigraph_le_one_iff`,
     `isMiserePPosition_nimDigraph_le_one_iff`).

## Main declarations

- `nimDigraph`, `nimSum`, `not_nimDigraph_adj_of_nimSum_eq_zero`,
  `exists_nimDigraph_adj_nimSum_eq_zero`, `isPPosition_nimDigraph_iff`
- `IsMiserePPosition`, `IsMisereNPosition`, `isMiserePPosition_iff`,
  `isMiserePPosition_nimDigraph_le_one_iff`

## Source correspondence

- Section 1 (`main.tex`, lines 77–186, `arXiv:2401.07943v1`): Definition 1.1 (`sees` = `G.Adj`),
  Propositions 1.1–1.2, Bouton's normal-play Nim theorem, and Subsection 1.3 (misère play).

## Formalization Notes

None.
-/

public section

open Function Relation

namespace Papers.arxiv_2401_07943

/-! ### 1. Normal Nim, Nim-Sum, and Propositions 1.1–1.2 -/

/-- The impartial game digraph of `k`-stack Nim on `Fin k → ℕ`: `s` sees `t` (`(nimDigraph k).Adj s
t`) if `t` is obtained from `s` by strictly decreasing a single stack. -/
def nimDigraph (k : ℕ) : Digraph (Fin k → ℕ) where
  Adj s t := ∃ i : Fin k, t i < s i ∧ ∀ j : Fin k, j ≠ i → t j = s j

theorem nimDigraph_def (k : ℕ) :
    nimDigraph k = ⟨fun s t ↦ ∃ i : Fin k, t i < s i ∧ ∀ j : Fin k, j ≠ i → t j = s j⟩ := by rfl

@[simp, grind =]
theorem nimDigraph_adj {k : ℕ} {s t : Fin k → ℕ} :
    (nimDigraph k).Adj s t ↔ ∃ i : Fin k, t i < s i ∧ ∀ j : Fin k, j ≠ i → t j = s j := by rfl

/-- Decreasing stack `i` of `s` to `m < s i` is a legal move in `nimDigraph k`. -/
theorem nimDigraph_adj_update {k : ℕ} (s : Fin k → ℕ) (i : Fin k) {m : ℕ} (hm : m < s i) :
    (nimDigraph k).Adj s (Function.update s i m) :=
  ⟨i, by simpa using hm, fun j hj ↦ Function.update_of_ne hj m s⟩

/-- Total number of coins across all `k` stacks of a Nim position `s`. -/
def nimTotalCoins {k : ℕ} (s : Fin k → ℕ) : ℕ := ∑ i : Fin k, s i

theorem nimTotalCoins_def {k : ℕ} (s : Fin k → ℕ) : nimTotalCoins s = ∑ i : Fin k, s i := by rfl

/-- Every legal move in `nimDigraph k` strictly decreases `nimTotalCoins`. -/
theorem nimTotalCoins_lt_of_adj {k : ℕ} {s t : Fin k → ℕ} (h : (nimDigraph k).Adj s t) :
    nimTotalCoins t < nimTotalCoins s := by
  obtain ⟨i, hlt, heq⟩ := h
  rw [nimTotalCoins_def, nimTotalCoins_def]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, hlt⟩
  by_cases hji : j = i
  · subst hji; omega
  · rw [heq j hji]

/-- Reverse adjacency of `nimDigraph k` is well-founded. -/
theorem wellFounded_nimDigraph (k : ℕ) : WellFounded (flip (nimDigraph k).Adj) :=
  Digraph.wellFounded_flip_of_measure nimTotalCoins_lt_of_adj

/-- A position `s : Fin k → ℕ` is a sink in `nimDigraph k` if and only if every stack is `0`. -/
@[simp]
theorem isSink_nimDigraph_iff {k : ℕ} {s : Fin k → ℕ} :
    (nimDigraph k).IsSink s ↔ ∀ i : Fin k, s i = 0 := by
  rw [Digraph.isSink_iff]
  constructor
  · intro h i
    by_contra hne
    exact h (Function.update s i 0) (nimDigraph_adj_update s i (Nat.pos_of_ne_zero hne))
  · intro h t ⟨i, hlt, _⟩
    rw [h i] at hlt
    exact Nat.not_lt_zero _ hlt

/-- The bitwise XOR nim-sum `s 0 ^^^ s 1 ^^^ ⋯ ^^^ s (k - 1)` of a `k`-stack Nim position. -/
def nimSum {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  (List.finRange k).foldr (fun i acc ↦ s i ^^^ acc) 0

theorem nimSum_def {k : ℕ} (s : Fin k → ℕ) :
    nimSum s = (List.finRange k).foldr (fun i acc ↦ s i ^^^ acc) 0 := by rfl

@[simp]
theorem nimSum_zero_stacks (s : Fin 0 → ℕ) : nimSum s = 0 := by rfl

@[simp]
theorem nimSum_cons {k : ℕ} (s : Fin (k + 1) → ℕ) :
    nimSum s = s 0 ^^^ nimSum (fun i : Fin k ↦ s i.succ) := by
  rw [nimSum_def, List.finRange_succ, List.foldr_cons, List.foldr_map, nimSum_def]

@[simp]
theorem nimSum_zero {k : ℕ} : nimSum (0 : Fin k → ℕ) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nimSum_cons]
    change 0 ^^^ nimSum (0 : Fin k → ℕ) = 0
    rw [ih, Nat.zero_xor]

/-- Updating stack `i` from `s i` to `m` XORs `nimSum s` with `s i ^^^ m`. -/
theorem nimSum_update {k : ℕ} (s : Fin k → ℕ) (i : Fin k) (m : ℕ) :
    nimSum (Function.update s i m) = nimSum s ^^^ s i ^^^ m := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [nimSum_cons, nimSum_cons]
    cases i using Fin.cases with
    | zero =>
      have htail : (fun j : Fin k ↦ Function.update s 0 m j.succ) = fun j ↦ s j.succ := by
        ext j; exact Function.update_of_ne (Fin.succ_ne_zero j) m s
      rw [Function.update_self, htail]
      have h1 : (s 0 ^^^ nimSum fun j : Fin k ↦ s j.succ) ^^^ s 0 =
          nimSum fun j : Fin k ↦ s j.succ := by
        rw [Nat.xor_comm (s 0), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [h1, Nat.xor_comm]
    | succ i' =>
      have htail : (fun j : Fin k ↦ Function.update s i'.succ m j.succ) =
          Function.update (fun j : Fin k ↦ s j.succ) i' m := by
        ext j
        by_cases h : j = i'
        · subst h; simp
        · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr h), Function.update_of_ne h]
      rw [Function.update_of_ne (Fin.succ_ne_zero i').symm, htail, ih]
      simp only [Nat.xor_assoc]

private lemma testBit_nimSum {k : ℕ} (s : Fin k → ℕ) (b : ℕ) :
    (nimSum s).testBit b =
      (List.finRange k).foldr (fun i acc ↦ xor ((s i).testBit b) acc) false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nimSum_cons, Nat.testBit_xor, ih, List.finRange_succ, List.foldr_cons, List.foldr_map]

private lemma exists_testBit_true_of_nimSum_testBit_true {k : ℕ} {s : Fin k → ℕ} {b : ℕ}
    (hb : (nimSum s).testBit b = true) : ∃ i : Fin k, (s i).testBit b = true := by
  by_contra! hall
  rw [testBit_nimSum] at hb
  have hfalse : ∀ l : List (Fin k),
      l.foldr (fun i acc ↦ xor ((s i).testBit b) acc) false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [hall a, ih]
  rw [hfalse] at hb
  exact Bool.false_ne_true hb

/-- There are no legal moves between Nim positions with nim-sum `0`. -/
theorem not_nimDigraph_adj_of_nimSum_eq_zero {k : ℕ} {s t : Fin k → ℕ}
    (hs : nimSum s = 0) (ht : nimSum t = 0) : ¬ (nimDigraph k).Adj s t := by
  rintro ⟨i, hlt, heq⟩
  have hupd : t = Function.update s i (t i) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [heq j hji, Function.update_of_ne hji]
  rw [hupd, nimSum_update, hs, Nat.zero_xor, Nat.xor_eq_zero_iff] at ht
  omega

/-- Every Nim position with nonzero nim-sum sees a position with nim-sum `0`. -/
theorem exists_nimDigraph_adj_nimSum_eq_zero {k : ℕ} {s : Fin k → ℕ} (hs : nimSum s ≠ 0) :
    ∃ t : Fin k → ℕ, (nimDigraph k).Adj s t ∧ nimSum t = 0 := by
  set x := nimSum s
  let bits := (Finset.range x).filter fun b ↦ x.testBit b = true
  have hbits_ne : bits.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hs
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.zero_testBit]
    by_cases hbx : b < x
    · by_contra htb
      have htb' : x.testBit b = true := Bool.eq_true_of_not_eq_false htb
      exact Finset.notMem_empty b (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbx, htb'⟩)
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by omega) (not_lt.mp hbx)))
  let b := bits.max' hbits_ne
  have hb_mem : b ∈ bits := Finset.max'_mem bits hbits_ne
  have hxb : x.testBit b = true := (Finset.mem_filter.mp hb_mem).2
  have hhigh : ∀ j, b < j → x.testBit j = false := fun j hj ↦ by
    by_contra hxj
    have hxj' : x.testBit j = true := Bool.eq_true_of_not_eq_false hxj
    by_cases hjx : j < x
    · have hmem : j ∈ bits := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjx, hxj'⟩
      exact absurd (Finset.le_max' bits j hmem) (not_le_of_gt hj)
    · have hfalse := Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by omega) (not_lt.mp hjx)))
      rw [hfalse] at hxj'; exact Bool.false_ne_true hxj'
  obtain ⟨i, hsi⟩ := exists_testBit_true_of_nimSum_testBit_true hxb
  have hlt : s i ^^^ x < s i := by
    refine Nat.lt_of_testBit b ?_ hsi fun j hj ↦ ?_
    · rw [Nat.testBit_xor, hsi, hxb]; rfl
    · rw [Nat.testBit_xor, hhigh j hj]; simp
  refine ⟨Function.update s i (s i ^^^ x), nimDigraph_adj_update s i hlt, ?_⟩
  rw [nimSum_update, Nat.xor_assoc, ← Nat.xor_assoc (s i), Nat.xor_self, Nat.zero_xor, Nat.xor_self]

/-- **Bouton's Nim Theorem**: A `k`-stack normal-play Nim position `s` is a P-position if and only
if `nimSum s = 0`. -/
theorem isPPosition_nimDigraph_iff {k : ℕ} {s : Fin k → ℕ} :
    (nimDigraph k).IsPPosition (wellFounded_nimDigraph k) s ↔ nimSum s = 0 := by
  induction s using (wellFounded_nimDigraph k).induction with
  | h s ih =>
    rw [Digraph.isPPosition_iff]
    constructor
    · intro h
      by_contra hne
      obtain ⟨t, hst, ht0⟩ := exists_nimDigraph_adj_nimSum_eq_zero hne
      exact h t hst ((ih t hst).mpr ht0)
    · intro hs0 t hst htP
      exact not_nimDigraph_adj_of_nimSum_eq_zero hs0 ((ih t hst).mp htP) hst

/-- A `k`-stack normal-play Nim position `s` is an N-position if and only if `nimSum s ≠ 0`. -/
theorem isNPosition_nimDigraph_iff {k : ℕ} {s : Fin k → ℕ} :
    (nimDigraph k).IsNPosition (wellFounded_nimDigraph k) s ↔ nimSum s ≠ 0 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, isPPosition_nimDigraph_iff]

/-! ### 2. Misère Play on Well-Founded Game Digraphs -/

section MiserePlay

variable {α β : Type*}

/-- A position `s` in a well-founded impartial game digraph `G` is a **misère P-position** if `s`
is non-terminal (not a sink) and every option of `s` is not a misère P-position. -/
def IsMiserePPosition (G : Digraph α) (hwf : WellFounded (flip G.Adj)) : α → Prop :=
  hwf.fix fun s f ↦ ¬ G.IsSink s ∧ ∀ t : α, (h : G.Adj s t) → ¬ f t h

theorem isMiserePPosition_def (G : Digraph α) (hwf : WellFounded (flip G.Adj)) (s : α) :
    IsMiserePPosition G hwf s =
      (¬ G.IsSink s ∧ ∀ t : α, G.Adj s t → ¬ IsMiserePPosition G hwf t) := by
  conv_lhs => rw [IsMiserePPosition, WellFounded.fix_eq]
  rfl

@[grind =]
theorem isMiserePPosition_iff {G : Digraph α} {hwf : WellFounded (flip G.Adj)} {s : α} :
    IsMiserePPosition G hwf s ↔
      ¬ G.IsSink s ∧ ∀ t : α, G.Adj s t → ¬ IsMiserePPosition G hwf t := by
  rw [isMiserePPosition_def]

/-- No sink (terminal position) is a misère P-position. -/
theorem not_isMiserePPosition_of_isSink {G : Digraph α} {hwf : WellFounded (flip G.Adj)} {s : α}
    (hs : G.IsSink s) : ¬ IsMiserePPosition G hwf s :=
  fun h ↦ (isMiserePPosition_iff.mp h).1 hs

/-- A position `s` in a well-founded impartial game digraph `G` is a **misère N-position** if it is
not a misère P-position (either terminal or seeing at least one misère P-position). -/
def IsMisereNPosition (G : Digraph α) (hwf : WellFounded (flip G.Adj)) (s : α) : Prop :=
  ¬ IsMiserePPosition G hwf s

theorem isMisereNPosition_def (G : Digraph α) (hwf : WellFounded (flip G.Adj)) (s : α) :
    IsMisereNPosition G hwf s = ¬ IsMiserePPosition G hwf s := by rfl

@[simp, grind =]
theorem isMisereNPosition_iff_not_isMiserePPosition {G : Digraph α}
    {hwf : WellFounded (flip G.Adj)} {s : α} :
    IsMisereNPosition G hwf s ↔ ¬ IsMiserePPosition G hwf s := by rfl

/-- Characterization of misère N-positions: `s` is a misère N-position iff `s` is a sink or sees a
misère P-position. -/
theorem isMisereNPosition_iff {G : Digraph α} {hwf : WellFounded (flip G.Adj)} {s : α} :
    IsMisereNPosition G hwf s ↔ G.IsSink s ∨ ∃ t : α, G.Adj s t ∧ IsMiserePPosition G hwf t := by
  rw [isMisereNPosition_iff_not_isMiserePPosition, isMiserePPosition_iff]
  by_cases hs : G.IsSink s <;> simp [hs]

/-- Digraph isomorphisms preserve and reflect misère P-positions. -/
theorem isMiserePPosition_iso_iff {G : Digraph α} {H : Digraph β} (φ : G.Iso H)
    (hwfG : WellFounded (flip G.Adj)) (hwfH : WellFounded (flip H.Adj)) (s : α) :
    IsMiserePPosition H hwfH (φ s) ↔ IsMiserePPosition G hwfG s := by
  induction s using hwfG.induction with
  | h s ih =>
    rw [isMiserePPosition_iff, isMiserePPosition_iff, φ.isSink_iff]
    refine and_congr_right fun _ ↦ ⟨fun h t hst ↦ ?_, fun h u hsu ↦ ?_⟩
    · exact (ih t hst).not.mp (h (φ t) (φ.map_rel_iff.mpr hst))
    · obtain ⟨t, rfl⟩ := φ.surjective u
      have hst : G.Adj s t := φ.map_rel_iff.mp hsu
      exact (ih t hst).not.mpr (h t hst)

private lemma nimSum_le_one {k : ℕ} {s : Fin k → ℕ} (hs : ∀ i, s i ≤ 1) :
    nimSum s = (Finset.univ.filter fun i : Fin k ↦ s i = 1).card % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htail := ih (s := fun i : Fin k ↦ s i.succ) (fun i ↦ hs i.succ)
    rw [nimSum_cons, Fin.univ_succ, Finset.filter_cons, htail]
    have hcard : ((Finset.univ.map (Fin.succEmb k)).filter fun i ↦ s i = 1).card =
        (Finset.univ.filter fun i : Fin k ↦ s i.succ = 1).card := by
      rw [Finset.filter_map, Finset.card_map]; rfl
    have h0 := hs 0
    set c := (Finset.univ.filter fun i : Fin k ↦ s i.succ = 1).card
    have hcard' : ((Finset.univ.map { toFun := Fin.succ, inj' := Fin.succ_injective k }).filter
        fun i ↦ s i = 1).card = c := hcard
    interval_cases h0_val : s 0
    · simp only [show ¬ (0 = 1) by decide, ↓reduceIte, Nat.zero_xor, hcard']
    · simp only [↓reduceIte, Finset.card_cons, hcard']
      rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with hm | hm
      · have : (c + 1) % 2 = 1 := by omega
        rw [hm, this]; rfl
      · have : (c + 1) % 2 = 0 := by omega
        rw [hm, this]; rfl

/-- For any `s : Fin k → ℕ` with all stack sizes at most `1`, `s` is a normal-play Nim P-position
if and only if the number of size-`1` stacks is even. -/
theorem isPPosition_nimDigraph_le_one_iff {k : ℕ} {s : Fin k → ℕ} (hs : ∀ i, s i ≤ 1) :
    (nimDigraph k).IsPPosition (wellFounded_nimDigraph k) s ↔
      Even (Finset.univ.filter fun i : Fin k ↦ s i = 1).card := by
  rw [isPPosition_nimDigraph_iff, nimSum_le_one hs, Nat.even_iff]

/-- For any `s : Fin k → ℕ` with all stack sizes at most `1`, `s` is a misère Nim P-position if
and only if the number of size-`1` stacks is odd (equivalently, `s` is a normal-play N-position). -/
theorem isMiserePPosition_nimDigraph_le_one_iff {k : ℕ} {s : Fin k → ℕ} (hs : ∀ i, s i ≤ 1) :
    IsMiserePPosition (nimDigraph k) (wellFounded_nimDigraph k) s ↔
      (nimDigraph k).IsNPosition (wellFounded_nimDigraph k) s := by
  suffices ∀ n : ℕ, ∀ t : Fin k → ℕ, (∀ i, t i ≤ 1) →
      (Finset.univ.filter fun i : Fin k ↦ t i = 1).card = n →
      (IsMiserePPosition (nimDigraph k) (wellFounded_nimDigraph k) t ↔ Odd n) by
    rw [this _ s hs rfl, Digraph.isNPosition_iff_not_isPPosition,
      isPPosition_nimDigraph_le_one_iff hs, Nat.not_even_iff_odd]
  intro n
  induction n with
  | zero =>
    intro t ht hcard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    have hsink : (nimDigraph k).IsSink t := isSink_nimDigraph_iff.mpr fun i ↦ by
      have := ht i; have := hcard (Finset.mem_univ i); omega
    exact ⟨fun h ↦ (not_isMiserePPosition_of_isSink hsink h).elim,
      fun ⟨a, ha⟩ ↦ by omega⟩
  | succ n ih =>
    intro t ht hcard
    have hpos : 0 < (Finset.univ.filter fun i : Fin k ↦ t i = 1).card := by
      rw [hcard]; exact Nat.succ_pos n
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
    have hti₀ : t i₀ = 1 := (Finset.mem_filter.mp hi₀).2
    have hnot_sink : ¬ (nimDigraph k).IsSink t := by
      rw [isSink_nimDigraph_iff]; push Not; exact ⟨i₀, by omega⟩
    have hadj_card : ∀ u : Fin k → ℕ, (nimDigraph k).Adj t u →
        (∀ i, u i ≤ 1) ∧ (Finset.univ.filter fun i : Fin k ↦ u i = 1).card = n := by
      rintro u ⟨j, hlt, heq⟩
      have htj : t j = 1 := by have := ht j; omega
      have huj : u j = 0 := by omega
      have hu_le : ∀ i, u i ≤ 1 := fun i ↦ by
        by_cases hij : i = j
        · subst hij; omega
        · rw [heq i hij]; exact ht i
      have hfilt : (Finset.univ.filter fun i : Fin k ↦ u i = 1) =
          (Finset.univ.filter fun i : Fin k ↦ t i = 1).erase j := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        by_cases hij : i = j
        · subst hij; simp [huj]
        · simp [hij, heq i hij]
      refine ⟨hu_le, ?_⟩
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, htj⟩), hcard]
      rfl
    rw [isMiserePPosition_iff]
    simp only [hnot_sink, not_false_eq_true, true_and]
    constructor
    · intro hall
      have hu := nimDigraph_adj_update t i₀ (by omega : 0 < t i₀)
      obtain ⟨hu_le, hu_card⟩ := hadj_card _ hu
      have hnot_odd : ¬ Odd n := (ih _ hu_le hu_card).not.mp (hall _ hu)
      rw [← Nat.not_even_iff_odd, not_not] at hnot_odd
      obtain ⟨a, ha⟩ := hnot_odd
      exact ⟨a, by omega⟩
    · intro hodd_succ u htu
      obtain ⟨hu_le, hu_card⟩ := hadj_card u htu
      rw [ih u hu_le hu_card]
      intro hodd_n
      obtain ⟨a, ha⟩ := hodd_succ
      obtain ⟨b, hb⟩ := hodd_n
      omega

end MiserePlay

end Papers.arxiv_2401_07943
