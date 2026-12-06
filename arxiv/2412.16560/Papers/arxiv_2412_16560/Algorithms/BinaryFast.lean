module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Schnoebelen, Isa Vialard, "On the
   piecewise complexity of words", arXiv:2412.16560, https://arxiv.org/abs/2412.16560. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16560.Algorithms.BinaryReduction
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Bit-Complexity Algorithm for Binary Words in Exponential Notation

Formalization of the Section 5.3 theorem of Philippe Schnoebelen and Isa Vialard, "On the
piecewise complexity of words" (`arXiv:2412.16560`): for binary words `u ∈ {a, b}*` given in
exponential notation `u = a₁^{n₁} a₂^{n₂} ⋯ a_k^{n_k}`, both `ρ(u)` and `h(u)` can be computed in
time `O(∑_{i=1}^k (1 + ⌊log₂ nᵢ⌋))` with arbitrary-precision exponents (no word-size cap).

The algorithm operates on canonical LSB-first binary lists (`List Bool`) inside
`Cslib.Algorithms.Lean.TimeM ℕ`, charging `1` tick per bit operation and list step. Linear
amortized bit-complexity is proved via:
* a popcount potential for arbitrary-precision addition (`addBits`) and increment (`incBits`), and
* a lockstep minimum-length comparator (`cmpBits` / `maxBits`) terminating in `O(min(|xs|, |ys|))`
  bit-steps.

## Main definitions

* `bitsToNat`, `natToBits`, `IsCanonicalBits`, `encodeExpBits`: canonical LSB-first binary encoding
  for arbitrary-precision exponents.
* `incBits`, `addBits`, `cmpBits`, `maxBits`: timed bit-level arithmetic primitives in `TimeM ℕ`.
* `rhoBitFast`, `hBitFast`: complete arbitrary-precision `TimeM ℕ` algorithms computing `ρ(u)` and
  `h(u)` in canonical binary.

## Main results

* `bitsToNat_rhoBitFast`, `bitsToNat_hBitFast`: exact correctness of `rhoBitFast` and `hBitFast`.
* `time_rhoBitFast_le`, `time_hBitFast_le`: linear bit-complexity
  `O(∑_{i=1}^k (1 + ⌊log₂ nᵢ⌋) + 1)` (Section 5.3 theorem).
-/

public section

namespace Papers.arxiv_2412_16560

open Cslib.Algorithms.Lean
open scoped TimeM

/-- Decode an LSB-first bit list into a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem bitsToNat_nil : bitsToNat [] = 0 := by rfl

theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := by rfl

/-- Canonical LSB-first binary encoding of `n : ℕ` (`0 ↦ []`, no trailing `false`). -/
def natToBits : ℕ → List Bool
  | 0 => []
  | n + 1 => (decide ((n + 1) % 2 = 1)) :: natToBits ((n + 1) / 2)

/-- Canonical bit-list invariant: no trailing `false` bit. -/
def IsCanonicalBits (bs : List Bool) : Prop :=
  bs.getLast? ≠ some false

/-- Popcount (number of `true` bits) in a bit list, used as amortized potential. -/
private def popcount : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + popcount bs

private theorem popcount_le_length (bs : List Bool) : popcount bs ≤ bs.length := by
  induction bs with
  | nil => simp [popcount]
  | cons b tl ih =>
    simp only [popcount, List.length_cons]
    cases b <;> simp <;> omega

theorem bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natToBits, bitsToNat]
    | succ m =>
      rw [natToBits, bitsToNat_cons,
        ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))]
      by_cases h : (m + 1) % 2 = 1 <;> simp [h] <;> omega

theorem isCanonicalBits_natToBits (n : ℕ) : IsCanonicalBits (natToBits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natToBits, IsCanonicalBits]
    | succ m =>
      rw [natToBits]
      by_cases hq : (m + 1) / 2 = 0
      · have hm0 : m = 0 := by omega
        subst hm0
        simp [natToBits, IsCanonicalBits]
      · have hne : natToBits ((m + 1) / 2) ≠ [] := by
          intro hnil
          have := bitsToNat_natToBits ((m + 1) / 2)
          rw [hnil, bitsToNat_nil] at this
          omega
        rw [IsCanonicalBits, List.getLast?_cons_of_ne_nil hne]
        exact ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))

theorem length_natToBits_le (n : ℕ) : (natToBits n).length ≤ 1 + Nat.log 2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natToBits]
    | succ m =>
      rw [natToBits, List.length_cons]
      by_cases hq : (m + 1) / 2 = 0
      · simp [hq, natToBits]
      · have hih := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
        have hlog : Nat.log 2 (m + 1) = Nat.log 2 ((m + 1) / 2) + 1 := by
          rw [Nat.log_eq_iff (Or.inr ⟨by decide, Nat.succ_ne_zero m⟩)]
          have hlog_q :
              2 ^ Nat.log 2 ((m + 1) / 2) ≤ (m + 1) / 2 ∧
                (m + 1) / 2 < 2 ^ (Nat.log 2 ((m + 1) / 2) + 1) :=
            (Nat.log_eq_iff (Or.inr ⟨by decide, hq⟩)).mp rfl
          constructor
          · have : 2 ^ (Nat.log 2 ((m + 1) / 2) + 1) =
              2 * 2 ^ Nat.log 2 ((m + 1) / 2) := by ring
            omega
          · have : 2 ^ (Nat.log 2 ((m + 1) / 2) + 1 + 1) =
              2 * 2 ^ (Nat.log 2 ((m + 1) / 2) + 1) := by ring
            omega
        omega

private theorem bitsToNat_eq_zero_iff {bs : List Bool} (hc : IsCanonicalBits bs) :
    bitsToNat bs = 0 ↔ bs = [] := by
  constructor
  · intro hz
    induction bs with
    | nil => rfl
    | cons b tl ih =>
      rw [bitsToNat_cons] at hz
      have hb : b = false := by cases b <;> simp_all
      subst hb
      cases tl with
      | nil => exact absurd rfl hc
      | cons c tl' =>
        have htl_c : IsCanonicalBits (c :: tl') := by simpa [IsCanonicalBits] using hc
        have hnil := ih htl_c (by omega)
        cases hnil
  · rintro rfl; rfl

private theorem bitsToNat_eq_one_iff {bs : List Bool} (hc : IsCanonicalBits bs) :
    bitsToNat bs = 1 ↔ bs = [true] := by
  constructor
  · intro h1
    cases bs with
    | nil => simp [bitsToNat] at h1
    | cons b tl =>
      rw [bitsToNat_cons] at h1
      have hb : b = true := by cases b <;> simp_all
      subst hb
      cases tl with
      | nil => rfl
      | cons c tl' =>
        have htl_c : IsCanonicalBits (c :: tl') := by simpa [IsCanonicalBits] using hc
        have := (bitsToNat_eq_zero_iff htl_c).mp (by omega)
        cases this
  · rintro rfl; rfl

private theorem bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b tl ih =>
    simp only [bitsToNat_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private theorem two_pow_pred_le_bitsToNat {bs : List Bool} (hc : IsCanonicalBits bs)
    (hne : bs ≠ []) : 2 ^ (bs.length - 1) ≤ bitsToNat bs := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b tl ih =>
    cases tl with
    | nil =>
      have hb : b = true := by
        cases b
        · exact absurd rfl hc
        · rfl
      subst hb; simp [bitsToNat]
    | cons c tl' =>
      have htl_c : IsCanonicalBits (c :: tl') := by simpa [IsCanonicalBits] using hc
      have hih := ih htl_c (List.cons_ne_nil c tl')
      simp only [bitsToNat_cons, List.length_cons, Nat.add_sub_cancel] at hih ⊢
      have hpow : 2 ^ (tl'.length + 1) = 2 * 2 ^ tl'.length := by ring
      omega

/-- Bit-level `TimeM ℕ` increment by `1` on an LSB-first binary number. -/
def incBits : List Bool → TimeM ℕ (List Bool)
  | [] => do TimeM.tick 1; pure [true]
  | false :: bs => do TimeM.tick 1; pure (true :: bs)
  | true :: bs => do
    TimeM.tick 1
    let rest ← incBits bs
    pure (false :: rest)

private theorem bitsToNat_incBits (bs : List Bool) :
    bitsToNat (incBits bs).ret = bitsToNat bs + 1 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    cases b with
    | false => simp [incBits, bitsToNat_cons]; omega
    | true => simp [incBits, bitsToNat_cons, ih]; omega

private theorem isCanonicalBits_incBits {bs : List Bool} (hc : IsCanonicalBits bs) :
    IsCanonicalBits (incBits bs).ret := by
  induction bs with
  | nil => simp [incBits, IsCanonicalBits]
  | cons b tl ih =>
    cases b with
    | false =>
      cases tl with
      | nil => simp [incBits, IsCanonicalBits]
      | cons c tl' => simpa [incBits, IsCanonicalBits] using hc
    | true =>
      have htl_c : IsCanonicalBits tl := by
        cases tl with
        | nil => simp [IsCanonicalBits]
        | cons c tl' => simpa [IsCanonicalBits] using hc
      have hne : (incBits tl).ret ≠ [] := by
        intro hnil
        have := bitsToNat_incBits tl
        rw [hnil, bitsToNat_nil] at this
        omega
      simp only [incBits, TimeM.ret_bind, TimeM.ret_pure]
      rw [IsCanonicalBits, List.getLast?_cons_of_ne_nil hne]
      exact ih htl_c

private theorem length_incBits_le (bs : List Bool) :
    (incBits bs).ret.length ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [incBits]
  | cons b tl ih =>
    cases b with
    | false => simp [incBits]
    | true =>
      simp only [incBits, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      omega

private theorem time_incBits_potential (bs : List Bool) :
    (incBits bs).time + popcount (incBits bs).ret ≤ popcount bs + 2 := by
  induction bs with
  | nil => simp [incBits, popcount]
  | cons b tl ih =>
    cases b with
    | false => simp [incBits, popcount]; omega
    | true =>
      simp only [incBits, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
        TimeM.ret_pure, popcount, ↓reduceIte, Bool.false_eq_true]
      omega

/-- Bit-level `TimeM ℕ` addition with carry on LSB-first binary numbers. -/
def addBits : List Bool → List Bool → Bool → TimeM ℕ (List Bool)
  | [], ys, false => pure ys
  | xs, [], false => pure xs
  | [], ys, true => incBits ys
  | xs, [], true => incBits xs
  | x :: xs, y :: ys, c => do
    TimeM.tick 1
    let sum := x != (y != c)
    let c' := (x && y) || (c && (x || y))
    let rest ← addBits xs ys c'
    pure (sum :: rest)

private theorem bitsToNat_addBits (xs ys : List Bool) (c : Bool) :
    bitsToNat (addBits xs ys c).ret = bitsToNat xs + bitsToNat ys + (if c then 1 else 0) := by
  induction xs generalizing ys c with
  | nil => cases c <;> simp [addBits, bitsToNat_nil, bitsToNat_incBits]
  | cons x xs ih =>
    cases ys with
    | nil => cases c <;> simp [addBits, bitsToNat_nil, bitsToNat_incBits]
    | cons y ys =>
      simp only [addBits, TimeM.ret_bind, TimeM.ret_pure, bitsToNat_cons]
      rw [ih ys]
      cases x <;> cases y <;> cases c <;> simp <;> omega

private theorem isCanonicalBits_addBits {xs ys : List Bool} (hx : IsCanonicalBits xs)
    (hy : IsCanonicalBits ys) (c : Bool) : IsCanonicalBits (addBits xs ys c).ret := by
  induction xs generalizing ys c with
  | nil =>
    cases c
    · exact hy
    · exact isCanonicalBits_incBits hy
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases c
      · exact hx
      · exact isCanonicalBits_incBits hx
    | cons y ys =>
      have hxs : IsCanonicalBits xs := by
        cases xs with
        | nil => simp [IsCanonicalBits]
        | cons _ _ => simpa [IsCanonicalBits] using hx
      have hys : IsCanonicalBits ys := by
        cases ys with
        | nil => simp [IsCanonicalBits]
        | cons _ _ => simpa [IsCanonicalBits] using hy
      simp only [addBits, TimeM.ret_bind, TimeM.ret_pure]
      set c' := (x && y) || (c && (x || y))
      have hrest_c := ih hxs hys c'
      by_cases hne : (addBits xs ys c').ret = []
      · have hval := bitsToNat_addBits xs ys c'
        rw [hne, bitsToNat_nil] at hval
        have hxs0 := (bitsToNat_eq_zero_iff hxs).mp (by omega)
        have hys0 := (bitsToNat_eq_zero_iff hys).mp (by omega)
        subst hxs0; subst hys0
        have hx_t : x = true := by cases x <;> simp_all [IsCanonicalBits]
        have hy_t : y = true := by cases y <;> simp_all [IsCanonicalBits]
        subst hx_t; subst hy_t
        have hc' : c' = true := by simp [c']
        simp [bitsToNat, hc'] at hval
      · rw [IsCanonicalBits, List.getLast?_cons_of_ne_nil hne]
        exact hrest_c

private theorem length_addBits_le (xs ys : List Bool) (c : Bool) :
    (addBits xs ys c).ret.length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing ys c with
  | nil =>
    cases c
    · simp [addBits]
    · exact (length_incBits_le ys).trans (by simp)
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases c
      · simp [addBits]
      · exact (length_incBits_le (x :: xs)).trans (by simp)
    | cons y ys =>
      simp only [addBits, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      have := ih ys ((x && y) || (c && (x || y)))
      omega

/-- Amortized popcount potential for `addBits`: cost plus output popcount depends linearly on
`ys.length` only (independent of `xs.length`). -/
private theorem time_addBits_potential (xs ys : List Bool) (c : Bool) :
    (addBits xs ys c).time + popcount (addBits xs ys c).ret ≤
      popcount xs + popcount ys + 2 * ys.length + (if c then 2 else 0) := by
  induction xs generalizing ys c with
  | nil =>
    cases c
    · simp [addBits, popcount]
    · have := time_incBits_potential ys
      simp only [addBits, popcount, zero_add, ↓reduceIte]
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases c
      · simp [addBits, popcount]
      · have hinc := time_incBits_potential (x :: xs)
        simp only [addBits, popcount, List.length_nil, mul_zero, add_zero, ↓reduceIte] at hinc ⊢
        omega
    | cons y ys =>
      simp only [addBits, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
        TimeM.ret_pure, popcount, List.length_cons]
      have hih := ih ys ((x && y) || (c && (x || y)))
      cases x <;> cases y <;> cases c <;> simp at hih ⊢ <;> omega

/-- Lockstep `TimeM ℕ` comparator on canonical LSB-first binary numbers, terminating in
`≤ min xs.length ys.length + 1` bit-steps. -/
def cmpBitsAux (acc : Ordering) : List Bool → List Bool → TimeM ℕ Ordering
  | [], [] => do TimeM.tick 1; pure acc
  | [], _ :: _ => do TimeM.tick 1; pure .lt
  | _ :: _, [] => do TimeM.tick 1; pure .gt
  | x :: xs, y :: ys => do
    TimeM.tick 1
    cmpBitsAux (if x = y then acc else if x then .gt else .lt) xs ys

/-- Compare two canonical LSB-first binary numbers in `O(min(|xs|, |ys|))` bit-steps. -/
def cmpBits (xs ys : List Bool) : TimeM ℕ Ordering :=
  cmpBitsAux .eq xs ys

private theorem time_cmpBitsAux_le (acc : Ordering) (xs ys : List Bool) :
    (cmpBitsAux acc xs ys).time ≤ min xs.length ys.length + 1 := by
  induction xs generalizing ys acc with
  | nil => cases ys <;> simp [cmpBitsAux]
  | cons x xs ih =>
    cases ys with
    | nil => simp [cmpBitsAux]
    | cons y ys =>
      simp only [cmpBitsAux, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      have := ih (if x = y then acc else if x then .gt else .lt) ys
      omega

private theorem cmpBitsAux_same_len :
    ∀ (xs ys : List Bool) (acc : Ordering), xs.length = ys.length →
      (cmpBitsAux acc xs ys).ret =
        if bitsToNat xs < bitsToNat ys then .lt
        else if bitsToNat xs = bitsToNat ys then acc
        else .gt := by
  intro xs
  induction xs with
  | nil =>
    intro ys acc hlen
    cases ys with
    | nil => simp [cmpBitsAux, bitsToNat]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ys acc hlen
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [cmpBitsAux, TimeM.ret_bind]
      rw [ih ys _ (by simpa using hlen), bitsToNat_cons, bitsToNat_cons]
      cases x <;> cases y <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add] <;>
        split_ifs <;> first | rfl | omega

private theorem cmpBitsAux_lt_len :
    ∀ (xs ys : List Bool) (acc : Ordering), xs.length < ys.length →
      (cmpBitsAux acc xs ys).ret = .lt := by
  intro xs
  induction xs with
  | nil =>
    intro ys acc hlen
    cases ys with
    | nil => simp at hlen
    | cons _ _ => simp [cmpBitsAux]
  | cons x xs ih =>
    intro ys acc hlen
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [cmpBitsAux, TimeM.ret_bind]
      exact ih ys _ (by simpa using hlen)

private theorem cmpBitsAux_gt_len :
    ∀ (xs ys : List Bool) (acc : Ordering), ys.length < xs.length →
      (cmpBitsAux acc xs ys).ret = .gt := by
  intro xs
  induction xs with
  | nil => intro ys acc hlen; simp at hlen
  | cons x xs ih =>
    intro ys acc hlen
    cases ys with
    | nil => simp [cmpBitsAux]
    | cons y ys =>
      simp only [cmpBitsAux, TimeM.ret_bind]
      exact ih ys _ (by simpa using hlen)

private theorem cmpBits_correct {xs ys : List Bool} (hx : IsCanonicalBits xs)
    (hy : IsCanonicalBits ys) :
    (cmpBits xs ys).ret = compare (bitsToNat xs) (bitsToNat ys) := by
  unfold cmpBits
  rcases lt_trichotomy xs.length ys.length with hlt | heq | hgt
  · rw [cmpBitsAux_lt_len xs ys .eq hlt]
    have hval : bitsToNat xs < bitsToNat ys := by
      have h1 := bitsToNat_lt_two_pow xs
      have hne : ys ≠ [] := by intro h; subst h; simp at hlt
      have h2 := two_pow_pred_le_bitsToNat hy hne
      have h3 : 2 ^ xs.length ≤ 2 ^ (ys.length - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact (compare_lt_iff_lt.mpr hval).symm
  · rw [cmpBitsAux_same_len xs ys .eq heq]
    split_ifs with h1 h2
    · exact (compare_lt_iff_lt.mpr h1).symm
    · exact (compare_eq_iff_eq.mpr h2).symm
    · exact (compare_gt_iff_gt.mpr (by omega)).symm
  · rw [cmpBitsAux_gt_len xs ys .eq hgt]
    have hval : bitsToNat ys < bitsToNat xs := by
      have h1 := bitsToNat_lt_two_pow ys
      have hne : xs ≠ [] := by intro h; subst h; simp at hgt
      have h2 := two_pow_pred_le_bitsToNat hx hne
      have h3 : 2 ^ ys.length ≤ 2 ^ (xs.length - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact (compare_gt_iff_gt.mpr hval).symm

/-- Bit-level `TimeM ℕ` maximum of two canonical binary numbers in `≤ ys.length + 1` bit-steps. -/
def maxBits (xs ys : List Bool) : TimeM ℕ (List Bool) := do
  let o ← cmpBits xs ys
  match o with
  | .lt => pure ys
  | _ => pure xs

private theorem bitsToNat_maxBits {xs ys : List Bool} (hx : IsCanonicalBits xs)
    (hy : IsCanonicalBits ys) :
    bitsToNat (maxBits xs ys).ret = max (bitsToNat xs) (bitsToNat ys) := by
  unfold maxBits
  simp only [TimeM.ret_bind, cmpBits_correct hx hy]
  cases h : compare (bitsToNat xs) (bitsToNat ys)
  · simp [le_of_lt (compare_lt_iff_lt.mp h)]
  · simp [compare_eq_iff_eq.mp h]
  · simp [le_of_lt (compare_gt_iff_gt.mp h)]

private theorem isCanonicalBits_maxBits {xs ys : List Bool} (hx : IsCanonicalBits xs)
    (hy : IsCanonicalBits ys) : IsCanonicalBits (maxBits xs ys).ret := by
  unfold maxBits
  simp only [TimeM.ret_bind]
  cases (cmpBits xs ys).ret <;> assumption

private theorem time_maxBits_le (xs ys : List Bool) :
    (maxBits xs ys).time ≤ ys.length + 1 := by
  unfold maxBits
  simp only [TimeM.time_bind]
  have h1 := time_cmpBitsAux_le .eq xs ys
  cases (cmpBits xs ys).ret <;> simp only [TimeM.time_pure, add_zero] <;>
    exact h1.trans (by omega)

/-- Bit-level `TimeM ℕ` encoding of `ExpBinaryWord` using canonical LSB-first binary exponents. -/
def encodeExpBits (runs : ExpBinaryWord) : List (Bool × List Bool) :=
  runs.map fun p ↦ (p.1, natToBits p.2)

private def totalPop : List (Bool × List Bool) → ℕ
  | [] => 0
  | (_, bs) :: tl => popcount bs + totalPop tl

private def totalBitWeight : List (Bool × List Bool) → ℕ
  | [] => 0
  | (_, bs) :: tl => (bs.length + 1) + totalBitWeight tl

private def totalPopNat : List (List Bool) → ℕ
  | [] => 0
  | bs :: tl => popcount bs + totalPopNat tl

private def totalWeightNat : List (List Bool) → ℕ
  | [] => 0
  | bs :: tl => (bs.length + 1) + totalWeightNat tl

private theorem totalPop_le_weight (xs : List (Bool × List Bool)) :
    totalPop xs ≤ totalBitWeight xs := by
  induction xs with
  | nil => simp [totalPop, totalBitWeight]
  | cons p tl ih =>
    rcases p with ⟨a, bs⟩
    simp only [totalPop, totalBitWeight]
    have := popcount_le_length bs
    omega

private theorem totalBitWeight_encodeExpBits (runs : ExpBinaryWord) :
    totalBitWeight (encodeExpBits runs) ≤ 2 * expBinaryBitSize runs := by
  induction runs with
  | nil => simp [encodeExpBits, totalBitWeight, expBinaryBitSize_nil]
  | cons p tl ih =>
    rcases p with ⟨a, n⟩
    simp only [encodeExpBits, List.map_cons, totalBitWeight, expBinaryBitSize_cons] at ih ⊢
    have := length_natToBits_le n
    omega

/-- Timed list reversal in `TimeM ℕ`, charging `1` step per cons cell. -/
def reverseBitAux {α : Type*} (acc : List α) : List α → TimeM ℕ (List α)
  | [] => do TimeM.tick 1; pure acc
  | x :: tl => do TimeM.tick 1; reverseBitAux (x :: acc) tl

/-- Timed list reversal in `TimeM ℕ`. -/
def reverseBit {α : Type*} (xs : List α) : TimeM ℕ (List α) :=
  reverseBitAux [] xs

private theorem ret_reverseBitAux {α : Type*} (acc xs : List α) :
    (reverseBitAux acc xs).ret = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [reverseBitAux]
  | cons x tl ih => simp [reverseBitAux, ih]

private theorem time_reverseBitAux {α : Type*} (acc xs : List α) :
    (reverseBitAux acc xs).time = xs.length + 1 := by
  induction xs generalizing acc with
  | nil => simp [reverseBitAux]
  | cons x tl ih =>
    simp only [reverseBitAux, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
    omega

private theorem totalPop_append (xs ys : List (Bool × List Bool)) :
    totalPop (xs ++ ys) = totalPop xs + totalPop ys := by
  induction xs with
  | nil => simp [totalPop]
  | cons p tl ih => rcases p with ⟨a, bs⟩; simp [totalPop, ih, Nat.add_assoc]

private theorem totalPop_reverse (xs : List (Bool × List Bool)) :
    totalPop xs.reverse = totalPop xs := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, bs⟩
    rw [List.reverse_cons, totalPop_append, ih]
    simp [totalPop, Nat.add_comm]

private theorem totalWeightNat_append (xs ys : List (List Bool)) :
    totalWeightNat (xs ++ ys) = totalWeightNat xs + totalWeightNat ys := by
  induction xs with
  | nil => simp [totalWeightNat]
  | cons bs tl ih => simp [totalWeightNat, ih, Nat.add_assoc]

private theorem totalWeightNat_reverse (xs : List (List Bool)) :
    totalWeightNat xs.reverse = totalWeightNat xs := by
  induction xs with
  | nil => rfl
  | cons bs tl ih =>
    rw [List.reverse_cons, totalWeightNat_append, ih]
    simp [totalWeightNat, Nat.add_comm]

private theorem totalWeightNat_map_snd (xs : List (Bool × List Bool)) :
    totalWeightNat (xs.map Prod.snd) = totalBitWeight xs := by
  induction xs with
  | nil => rfl
  | cons p tl ih => rcases p with ⟨a, bs⟩; simp [totalWeightNat, totalBitWeight, ih]

private theorem totalPopNat_map_snd (xs : List (Bool × List Bool)) :
    totalPopNat (xs.map Prod.snd) = totalPop xs := by
  induction xs with
  | nil => rfl
  | cons p tl ih => rcases p with ⟨a, bs⟩; simp [totalPopNat, totalPop, ih]

private theorem totalPopNat_le_weight (xs : List (List Bool)) :
    totalPopNat xs ≤ totalWeightNat xs := by
  induction xs with
  | nil => simp [totalPopNat, totalWeightNat]
  | cons bs tl ih =>
    simp only [totalPopNat, totalWeightNat]
    have := popcount_le_length bs
    omega

private theorem length_le_totalWeightNat (xs : List (List Bool)) :
    xs.length ≤ totalWeightNat xs := by
  induction xs with
  | nil => simp [totalWeightNat]
  | cons bs tl ih => simp only [List.length_cons, totalWeightNat]; omega

/-- Stage 0 (bit-level, `TimeM ℕ`): merge consecutive same-letter runs and drop zero runs. -/
def mergeRunsBitAux : Option (Bool × List Bool) → List (Bool × List Bool) →
    List (Bool × List Bool) → TimeM ℕ (List (Bool × List Bool))
  | cur, acc, [] =>
    match cur with
    | none => reverseBit acc
    | some p => reverseBit (p :: acc)
  | cur, acc, (a, bs) :: rest => do
    TimeM.tick 1
    match bs with
    | [] => mergeRunsBitAux cur acc rest
    | _ :: _ =>
      match cur with
      | none => mergeRunsBitAux (some (a, bs)) acc rest
      | some (c, curBs) =>
        if a = c then do
          let merged ← addBits curBs bs false
          mergeRunsBitAux (some (c, merged)) acc rest
        else
          mergeRunsBitAux (some (a, bs)) ((c, curBs) :: acc) rest

/-- Stage 0 (bit-level, `TimeM ℕ`) entry point. -/
def mergeRunsBit (runs : List (Bool × List Bool)) : TimeM ℕ (List (Bool × List Bool)) :=
  mergeRunsBitAux none [] runs

private theorem isAltPosRuns_append_singleton :
    ∀ {xs : ExpBinaryWord} {a : Bool} {n : ℕ}, IsAltPosRuns xs → 1 ≤ n →
      (match xs.getLast? with | some (b, _) => b ≠ a | none => True) →
      IsAltPosRuns (xs ++ [(a, n)]) := by
  intro xs
  induction xs with
  | nil => intro a n _ hn _; exact hn
  | cons p tl ih =>
    intro a n hxs hn hlast
    rcases p with ⟨b, m⟩
    cases tl with
    | nil =>
      refine ⟨hxs, ?_, hn⟩
      simpa using hlast
    | cons q tl' =>
      rcases q with ⟨c, l⟩
      rcases hxs with ⟨hm, hbc, hrest⟩
      refine ⟨hm, hbc, ih hrest hn ?_⟩
      simpa using hlast

private def CurSep : Option (Bool × List Bool) → List (Bool × List Bool) → Prop
  | some (c, _), (d, _) :: _ => d ≠ c
  | _, _ => True

private theorem mergeRunsBitAux_spec :
    ∀ (rest acc : List (Bool × List Bool)) (cur : Option (Bool × List Bool)),
      (∀ p ∈ acc, IsCanonicalBits p.2 ∧ p.2 ≠ []) →
      (∀ p ∈ rest, IsCanonicalBits p.2) →
      (match cur with | none => acc = [] | some p => IsCanonicalBits p.2 ∧ p.2 ≠ []) →
      IsAltPosRuns (acc.reverse.map fun p ↦ (p.1, bitsToNat p.2)) →
      CurSep cur acc →
      let res := (mergeRunsBitAux cur acc rest).ret
      (∀ p ∈ res, IsCanonicalBits p.2 ∧ p.2 ≠ []) ∧
      IsAltPosRuns (res.map fun p ↦ (p.1, bitsToNat p.2)) ∧
      decodeExpBinary (res.map fun p ↦ (p.1, bitsToNat p.2)) =
        decodeExpBinary ((acc.reverse ++ (match cur with | none => [] | some p => [p]) ++ rest).map
          fun p ↦ (p.1, bitsToNat p.2)) ∧
      totalWeightNat (res.map Prod.snd) ≤
        totalBitWeight acc + (match cur with | none => 0 | some p => p.2.length + 1) +
          2 * totalBitWeight rest ∧
      (mergeRunsBitAux cur acc rest).time + totalPop res ≤
        totalPop acc + (match cur with | none => 0 | some p => popcount p.2) +
          totalPop rest + 5 * totalBitWeight rest + acc.length + 2 := by
  intro rest
  induction rest with
  | nil =>
    intro acc cur hacc _ hcur halt hsep
    cases cur with
    | none =>
      simp only [mergeRunsBitAux, reverseBit, ret_reverseBitAux, List.append_nil,
        time_reverseBitAux, totalPop_reverse, totalPop, totalBitWeight]
      refine ⟨fun p hp ↦ hacc p (List.mem_reverse.mp hp), halt, trivial, ?_, by omega⟩
      rw [List.map_reverse, totalWeightNat_reverse, totalWeightNat_map_snd]
      omega
    | some p =>
      rcases p with ⟨c, curBs⟩
      dsimp only at hcur
      simp only [mergeRunsBitAux, reverseBit, ret_reverseBitAux, List.append_nil,
        time_reverseBitAux, List.length_cons, totalPop_reverse, totalPop, totalBitWeight]
      have hc_pos : 1 ≤ bitsToNat curBs := by
        have hne := hcur.2
        have := (bitsToNat_eq_zero_iff hcur.1).not.mpr hne
        omega
      refine ⟨fun q hq ↦ ?_, ?_, by simp, ?_, by omega⟩
      · rcases List.mem_cons.mp (List.mem_reverse.mp hq) with rfl | hq'
        · exact hcur
        · exact hacc q hq'
      · rw [List.reverse_cons, List.map_append, List.map_singleton]
        refine isAltPosRuns_append_singleton halt hc_pos ?_
        cases acc with
        | nil => simp
        | cons q tl =>
          rcases q with ⟨d, dBs⟩
          simpa [CurSep] using hsep
      · rw [List.map_reverse, totalWeightNat_reverse, totalWeightNat_map_snd]
        simp only [totalBitWeight]
        omega
  | cons p rest ih =>
    intro acc cur hacc hrest hcur halt hsep
    rcases p with ⟨a, bs⟩
    have hbs_c : IsCanonicalBits bs := hrest (a, bs) (List.mem_cons_self ..)
    have hrest' : ∀ q ∈ rest, IsCanonicalBits q.2 :=
      fun q hq ↦ hrest q (List.mem_cons_of_mem (a, bs) hq)
    cases bs with
    | nil =>
      simp only [mergeRunsBitAux, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
        totalPop, totalBitWeight, popcount, List.length_nil]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih acc cur hacc hrest' hcur halt hsep
      refine ⟨h1, h2, ?_, by omega, by omega⟩
      rw [h3]
      simp [decodeExpBinary_append, decodeExpBinary_cons, bitsToNat_nil]
    | cons b tl =>
      have hbs_ne : b :: tl ≠ [] := List.cons_ne_nil b tl
      cases cur with
      | none =>
        have hacc_nil : acc = [] := hcur
        subst hacc_nil
        simp only [mergeRunsBitAux, TimeM.ret_bind, TimeM.time_bind,
          TimeM.time_tick, totalPop, totalBitWeight]
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih [] (some (a, b :: tl))
          (fun _ h ↦ by cases h) hrest' ⟨hbs_c, hbs_ne⟩ trivial trivial
        simp only [totalBitWeight, totalPop, List.length_nil] at h4 h5
        refine ⟨h1, h2, ?_, by omega, by omega⟩
        rw [h3]; simp
      | some q =>
        rcases q with ⟨c, curBs⟩
        dsimp only at hcur
        by_cases hac : a = c
        · subst hac
          simp only [mergeRunsBitAux, TimeM.ret_bind, TimeM.time_bind,
            TimeM.time_tick, ↓reduceIte, totalPop, totalBitWeight]
          let merged := (addBits curBs (b :: tl) false).ret
          have hm_c : IsCanonicalBits merged := isCanonicalBits_addBits hcur.1 hbs_c false
          have hm_val : bitsToNat merged = bitsToNat curBs + bitsToNat (b :: tl) := by
            simpa [merged] using bitsToNat_addBits curBs (b :: tl) false
          have hm_ne : merged ≠ [] := by
            intro hnil
            have hcur_pos : 0 < bitsToNat curBs := by
              have := (bitsToNat_eq_zero_iff hcur.1).not.mpr hcur.2; omega
            rw [hnil, bitsToNat_nil] at hm_val; omega
          have hm_len : merged.length ≤ max curBs.length (b :: tl).length + 1 :=
            length_addBits_le curBs (b :: tl) false
          have hm_pot := time_addBits_potential curBs (b :: tl) false
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hm_pot
          have hsep' : CurSep (some (a, merged)) acc := by
            cases acc with
            | nil => trivial
            | cons r tl' => exact hsep
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih acc (some (a, merged)) hacc hrest'
            ⟨hm_c, hm_ne⟩ halt hsep'
          refine ⟨h1, h2, ?_, ?_, ?_⟩
          · rw [h3]
            simp only [List.map_append, List.map_cons, List.map_nil, decodeExpBinary_append,
              decodeExpBinary_cons, decodeExpBinary_nil, List.append_nil, hm_val,
              List.replicate_add, List.append_assoc]
          · dsimp only [merged] at hm_len h4
            omega
          · dsimp only [merged] at hm_pot h5
            omega
        · simp only [mergeRunsBitAux, TimeM.ret_bind, TimeM.time_bind,
            TimeM.time_tick, hac, ↓reduceIte, totalPop, totalBitWeight]
          have hc_pos : 1 ≤ bitsToNat curBs := by
            have := (bitsToNat_eq_zero_iff hcur.1).not.mpr hcur.2; omega
          have halt' : IsAltPosRuns (((c, curBs) :: acc).reverse.map
              fun p ↦ (p.1, bitsToNat p.2)) := by
            rw [List.reverse_cons, List.map_append, List.map_singleton]
            refine isAltPosRuns_append_singleton halt hc_pos ?_
            cases acc with
            | nil => simp
            | cons r tl' => rcases r with ⟨d, dBs⟩; simpa [CurSep] using hsep
          have hacc' : ∀ r ∈ (c, curBs) :: acc, IsCanonicalBits r.2 ∧ r.2 ≠ [] := fun r hr ↦ by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hcur
            · exact hacc r hr'
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih ((c, curBs) :: acc) (some (a, b :: tl))
            hacc' hrest' ⟨hbs_c, hbs_ne⟩ halt' (Ne.symm hac)
          refine ⟨h1, h2, ?_, ?_, ?_⟩
          · rw [h3]; simp [List.append_assoc]
          · simp only [totalBitWeight] at h4
            omega
          · simp only [totalPop, List.length_cons] at h5
            omega

/-- Stage 1 (bit-level, `TimeM ℕ`): cancel adjacent `([true], [true])` pairs using a stack and a
binary counter `cntBits`. -/
def cancelPairsBitAux (stk : List (List Bool)) (cnt : List Bool) :
    List (List Bool) → TimeM ℕ (List Bool × List (List Bool))
  | [] => do
    let rev ← reverseBit stk
    pure (cnt, rev)
  | x :: rest => do
    TimeM.tick 1
    match stk with
    | [true] :: stk' =>
      if x = [true] then do
        let cnt' ← incBits cnt
        cancelPairsBitAux stk' cnt' rest
      else
        cancelPairsBitAux (x :: [true] :: stk') cnt rest
    | _ => cancelPairsBitAux (x :: stk) cnt rest

/-- Stage 1 (bit-level, `TimeM ℕ`) entry point. -/
def cancelPairsBit (ns : List (List Bool)) : TimeM ℕ (List Bool × List (List Bool)) :=
  cancelPairsBitAux [] [] ns

private theorem cancelPairsBitAux_spec :
    ∀ (rest stk : List (List Bool)) (cnt : List Bool),
      IsCanonicalBits cnt →
      (∀ b ∈ stk, IsCanonicalBits b ∧ b ≠ []) →
      (∀ b ∈ rest, IsCanonicalBits b ∧ b ≠ []) →
      let res := (cancelPairsBitAux stk cnt rest).ret
      IsCanonicalBits res.1 ∧
      (∀ b ∈ res.2, IsCanonicalBits b ∧ b ≠ []) ∧
      bitsToNat res.1 = (cancelPairsAux (stk.map bitsToNat) (bitsToNat cnt)
        (rest.map bitsToNat)).1 ∧
      res.2.map bitsToNat = (cancelPairsAux (stk.map bitsToNat) (bitsToNat cnt)
        (rest.map bitsToNat)).2 ∧
      totalWeightNat res.2 ≤ totalWeightNat stk + totalWeightNat rest ∧
      totalPopNat res.2 ≤ totalPopNat stk + totalPopNat rest ∧
      (cancelPairsBitAux stk cnt rest).time + popcount res.1 ≤
        popcount cnt + stk.length + 4 * rest.length + 1 := by
  intro rest
  induction rest with
  | nil =>
    intro stk cnt hcnt hstk _
    simp only [cancelPairsBitAux, reverseBit, TimeM.ret_bind, TimeM.ret_pure, ret_reverseBitAux,
      List.append_nil, TimeM.time_bind, TimeM.time_pure, time_reverseBitAux, List.map_nil,
      cancelPairsAux_nil, List.map_reverse, add_zero, totalWeightNat, totalPopNat, List.length_nil,
      mul_zero]
    refine ⟨hcnt, fun b hb ↦ hstk b (List.mem_reverse.mp hb), trivial, trivial,
      by rw [totalWeightNat_reverse], ?_, by omega⟩
    have hrev : totalPopNat stk.reverse = totalPopNat stk := by
      have h1 : ∀ l : List (List Bool), totalPopNat l = totalPop (l.map fun b ↦ (false, b)) := by
        intro l; induction l with
        | nil => rfl
        | cons x tl ih => simp [totalPopNat, totalPop, ih]
      rw [h1 stk.reverse, h1 stk, List.map_reverse, totalPop_reverse]
    rw [hrev]
  | cons x tl ih =>
    intro stk cnt hcnt hstk hrest
    have hx := hrest x (List.mem_cons_self ..)
    have htl : ∀ b ∈ tl, IsCanonicalBits b ∧ b ≠ [] :=
      fun b hb ↦ hrest b (List.mem_cons_of_mem x hb)
    have hx_eq1 : x = [true] ↔ bitsToNat x = 1 := (bitsToNat_eq_one_iff hx.1).symm
    cases stk with
    | nil =>
      simp only [cancelPairsBitAux, TimeM.ret_bind, TimeM.time_bind,
        TimeM.time_tick, List.map_nil, List.map_cons, cancelPairsAux_nil_cons]
      have hstk' : ∀ b ∈ [x], IsCanonicalBits b ∧ b ≠ [] := by simpa using hx
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih [x] cnt hcnt hstk' htl
      refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
      · simp only [totalWeightNat] at h5 ⊢; omega
      · simp only [totalPopNat] at h6 ⊢; omega
      · simp only [List.length_nil, List.length_cons] at h7 ⊢; omega
    | cons s stk' =>
      have hs := hstk s (List.mem_cons_self ..)
      have hstk' : ∀ b ∈ stk', IsCanonicalBits b ∧ b ≠ [] :=
        fun b hb ↦ hstk b (List.mem_cons_of_mem s hb)
      have hs_eq1 : s = [true] ↔ bitsToNat s = 1 := (bitsToNat_eq_one_iff hs.1).symm
      by_cases hs1 : s = [true]
      · subst hs1
        by_cases hx1 : x = [true]
        · subst hx1
          simp only [cancelPairsBitAux, TimeM.ret_bind, TimeM.time_bind,
            TimeM.time_tick, ↓reduceIte, List.map_cons]
          have hcnt' : IsCanonicalBits (incBits cnt).ret := isCanonicalBits_incBits hcnt
          have hinc_val : bitsToNat (incBits cnt).ret = bitsToNat cnt + 1 := bitsToNat_incBits cnt
          have hinc_pot := time_incBits_potential cnt
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih stk' (incBits cnt).ret hcnt' hstk' htl
          rw [hinc_val] at h3 h4
          have h1val : bitsToNat [true] = 1 := rfl
          refine ⟨h1, h2, by simpa [h1val, cancelPairsAux_one_cons] using h3,
            by simpa [h1val, cancelPairsAux_one_cons] using h4, ?_, ?_, ?_⟩
          · simp only [totalWeightNat] at h5 ⊢; omega
          · simp only [totalPopNat] at h6 ⊢; omega
          · simp only [List.length_cons] at h7 ⊢; omega
        · simp only [cancelPairsBitAux, TimeM.ret_bind, TimeM.time_bind,
            TimeM.time_tick, hx1, ↓reduceIte, List.map_cons]
          have hxb : bitsToNat x ≠ 1 := fun h ↦ hx1 (hx_eq1.mpr h)
          have hstk'' : ∀ b ∈ x :: [true] :: stk', IsCanonicalBits b ∧ b ≠ [] := fun b hb ↦ by
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hx
            · exact hstk b hb'
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (x :: [true] :: stk') cnt hcnt hstk'' htl
          have h1val : bitsToNat [true] = 1 := rfl
          refine ⟨h1, h2, by simpa [h1val, hxb, cancelPairsAux_one_cons] using h3,
            by simpa [h1val, hxb, cancelPairsAux_one_cons] using h4,
            ?_, ?_, ?_⟩
          · simp only [totalWeightNat] at h5 ⊢; omega
          · simp only [totalPopNat] at h6 ⊢; omega
          · simp only [List.length_cons] at h7 ⊢; omega
      · have hsb : bitsToNat s ≠ 1 := fun h ↦ hs1 (hs_eq1.mpr h)
        have hstep_bit : cancelPairsBitAux (s :: stk') cnt (x :: tl) =
            (do TimeM.tick 1; cancelPairsBitAux (x :: s :: stk') cnt tl) := by
          cases s with
          | nil => exact absurd rfl hs.2
          | cons b1 s1 =>
            cases b1 with
            | false => rfl
            | true =>
              cases s1 with
              | nil => exact absurd rfl hs1
              | cons _ _ => rfl
        have hstep_nat : cancelPairsAux (bitsToNat s :: stk'.map bitsToNat) (bitsToNat cnt)
            (bitsToNat x :: tl.map bitsToNat) =
            cancelPairsAux (bitsToNat x :: bitsToNat s :: stk'.map bitsToNat) (bitsToNat cnt)
              (tl.map bitsToNat) := by
          cases h : bitsToNat s with
          | zero => rfl
          | succ n' =>
            cases n' with
            | zero => exact absurd h hsb
            | succ _ => rfl
        rw [hstep_bit]
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.map_cons]
        rw [hstep_nat]
        have hstk'' : ∀ b ∈ x :: s :: stk', IsCanonicalBits b ∧ b ≠ [] := fun b hb ↦ by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hx
          · exact hstk b hb'
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (x :: s :: stk') cnt hcnt hstk'' htl
        refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
        · simp only [totalWeightNat] at h5 ⊢; omega
        · simp only [totalPopNat] at h6 ⊢; omega
        · simp only [List.length_cons] at h7 ⊢; omega

/-- Stage 2 (bit-level, `TimeM ℕ`): eliminate all interior isolated `[true]` blocks in one pass. -/
def elimInteriorOnesBit : List (List Bool) → TimeM ℕ (List (List Bool))
  | [] => do TimeM.tick 1; pure []
  | [x] => do TimeM.tick 1; pure [x]
  | [x, y] => do TimeM.tick 1; pure [x, y]
  | x :: [true] :: z :: rest => do
    TimeM.tick 1
    let x' ← incBits x
    let z' ← incBits z
    let tl ← elimInteriorOnesBit (z' :: rest)
    pure (x' :: tl)
  | x :: y :: z :: rest => do
    TimeM.tick 1
    let tl ← elimInteriorOnesBit (y :: z :: rest)
    pure (x :: tl)
termination_by l => l.length

private theorem elimInteriorOnesBit_spec :
    ∀ (n : ℕ) (ns : List (List Bool)), ns.length ≤ n →
      (∀ b ∈ ns, IsCanonicalBits b ∧ b ≠ []) →
      let res := (elimInteriorOnesBit ns).ret
      (∀ b ∈ res, IsCanonicalBits b ∧ b ≠ []) ∧
      res.map bitsToNat = elimInteriorOnes (ns.map bitsToNat) ∧
      totalWeightNat res ≤ totalWeightNat ns + 2 * ns.length ∧
      (elimInteriorOnesBit ns).time + totalPopNat res ≤ totalPopNat ns + 6 * ns.length + 1 := by
  intro n
  induction n with
  | zero =>
    intro ns hlen _
    cases ns with
    | nil => simp [elimInteriorOnesBit, elimInteriorOnes_nil, totalWeightNat, totalPopNat]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ns hlen hns
    match ns with
    | [] => simp [elimInteriorOnesBit, elimInteriorOnes_nil, totalWeightNat, totalPopNat]
    | [x] =>
      simp [elimInteriorOnesBit, elimInteriorOnes_singleton, totalWeightNat, totalPopNat, hns]
      omega
    | [x, y] =>
      simp [elimInteriorOnesBit, elimInteriorOnes_pair, totalWeightNat, totalPopNat, hns]; omega
    | x :: y :: z :: rest =>
      have hx := hns x (by simp)
      have hy := hns y (by simp)
      have hz := hns z (by simp)
      have hrest : ∀ b ∈ rest, IsCanonicalBits b ∧ b ≠ [] := fun b hb ↦ hns b (by simp [hb])
      by_cases hy1 : y = [true]
      · subst hy1
        simp only [elimInteriorOnesBit, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.map_cons, add_zero]
        have hx'_c : IsCanonicalBits (incBits x).ret := isCanonicalBits_incBits hx.1
        have hz'_c : IsCanonicalBits (incBits z).ret := isCanonicalBits_incBits hz.1
        have hx'_val : bitsToNat (incBits x).ret = bitsToNat x + 1 := bitsToNat_incBits x
        have hz'_val : bitsToNat (incBits z).ret = bitsToNat z + 1 := bitsToNat_incBits z
        have hx'_ne : (incBits x).ret ≠ [] := by
          intro h; rw [h, bitsToNat_nil] at hx'_val; omega
        have hz'_ne : (incBits z).ret ≠ [] := by
          intro h; rw [h, bitsToNat_nil] at hz'_val; omega
        have hx'_len := length_incBits_le x
        have hz'_len := length_incBits_le z
        have hx'_pot := time_incBits_potential x
        have hz'_pot := time_incBits_potential z
        have hrec_in : ∀ b ∈ (incBits z).ret :: rest, IsCanonicalBits b ∧ b ≠ [] := fun b hb ↦ by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨hz'_c, hz'_ne⟩
          · exact hrest b hb'
        obtain ⟨h1, h2, h3, h4⟩ :=
          ih ((incBits z).ret :: rest) (by simp at hlen ⊢; omega) hrec_in
        refine ⟨fun b hb ↦ ?_, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨hx'_c, hx'_ne⟩
          · exact h1 b hb'
        · have h1val : bitsToNat [true] = 1 := rfl
          rw [h1val, elimInteriorOnes_cons_one_cons, hx'_val]
          congr 1
          simpa [hz'_val] using h2
        · simp only [totalWeightNat, List.length_cons] at h3 ⊢; omega
        · simp only [totalPopNat, List.length_cons] at h4 ⊢; omega
      · have hyb : bitsToNat y ≠ 1 := fun h ↦ hy1 ((bitsToNat_eq_one_iff hy.1).mp h)
        have hstep_bit : elimInteriorOnesBit (x :: y :: z :: rest) =
            (do TimeM.tick 1; let tl ← elimInteriorOnesBit (y :: z :: rest); pure (x :: tl)) := by
          cases y with
          | nil => exact absurd rfl hy.2
          | cons b1 y1 =>
            cases b1 with
            | false => simp [elimInteriorOnesBit]
            | true =>
              cases y1 with
              | nil => exact absurd rfl hy1
              | cons _ _ => simp [elimInteriorOnesBit]
        rw [hstep_bit]
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure, List.map_cons, add_zero]
        rw [elimInteriorOnes_cons_cons_cons_of_ne hyb]
        have hrec_in : ∀ b ∈ y :: z :: rest, IsCanonicalBits b ∧ b ≠ [] :=
          fun b hb ↦ hns b (List.mem_cons_of_mem x hb)
        obtain ⟨h1, h2, h3, h4⟩ := ih (y :: z :: rest) (by simp at hlen ⊢; omega) hrec_in
        refine ⟨fun b hb ↦ ?_, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact hx
          · exact h1 b hb'
        · rw [h2]; rfl
        · simp only [totalWeightNat, List.length_cons] at h3 ⊢; omega
        · simp only [totalPopNat, List.length_cons] at h4 ⊢; omega

/-- Stage 3 helper: scan the tail `z :: rest` of a reduced list of length `≥ 3`, updating both the
running maximum `curMax` and the binary count `cnt`. -/
def scanMaxTailBit (curMax cnt : List Bool) : List (List Bool) → TimeM ℕ (List Bool × List Bool)
  | [] => do TimeM.tick 1; pure (curMax, cnt)
  | [last] => do
    TimeM.tick 1
    let last' ← incBits last
    let m ← maxBits curMax last'
    pure (m, cnt)
  | w :: u :: rest => do
    TimeM.tick 1
    let cnt' ← incBits cnt
    let m' ← maxBits curMax w
    scanMaxTailBit m' cnt' (u :: rest)

private theorem scanMaxTailBit_spec :
    ∀ (xs : List (List Bool)) (curMax cnt : List Bool),
      (hne : xs ≠ []) →
      IsCanonicalBits curMax → IsCanonicalBits cnt →
      (∀ b ∈ xs, IsCanonicalBits b) →
      let res := (scanMaxTailBit curMax cnt xs).ret
      IsCanonicalBits res.1 ∧ IsCanonicalBits res.2 ∧
      bitsToNat res.1 =
        (xs.dropLast.map bitsToNat).foldl max
          (max (bitsToNat curMax) (bitsToNat (xs.getLast hne) + 1)) ∧
      bitsToNat res.2 = bitsToNat cnt + (xs.length - 1) ∧
      res.1.length ≤ max curMax.length (totalWeightNat xs) ∧
      (scanMaxTailBit curMax cnt xs).time + popcount res.2 ≤
        popcount cnt + totalPopNat xs + 2 * totalWeightNat xs + 3 * xs.length + 3 := by
  intro xs
  induction xs with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons w tl ih =>
    intro curMax cnt _ hcur hcnt hxs
    have hw_c : IsCanonicalBits w := hxs w (List.mem_cons_self ..)
    cases tl with
    | nil =>
      simp only [scanMaxTailBit, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_tick, TimeM.time_pure, add_zero, List.dropLast_singleton, List.map_nil,
        List.foldl_nil, List.getLast_singleton, List.length_singleton, Nat.sub_self,
        totalWeightNat, totalPopNat]
      have hw'_c : IsCanonicalBits (incBits w).ret := isCanonicalBits_incBits hw_c
      have hm_c : IsCanonicalBits (maxBits curMax (incBits w).ret).ret :=
        isCanonicalBits_maxBits hcur hw'_c
      have hm_val : bitsToNat (maxBits curMax (incBits w).ret).ret =
          max (bitsToNat curMax) (bitsToNat w + 1) := by
        rw [bitsToNat_maxBits hcur hw'_c, bitsToNat_incBits]
      have hw'_len := length_incBits_le w
      have hw'_pot := time_incBits_potential w
      have hm_time := time_maxBits_le curMax (incBits w).ret
      have hm_len : (maxBits curMax (incBits w).ret).ret.length ≤
          max curMax.length (w.length + 1) := by
        unfold maxBits
        simp only [TimeM.ret_bind]
        cases (cmpBits curMax (incBits w).ret).ret <;> simp only [TimeM.ret_pure] <;> omega
      exact ⟨hm_c, hcnt, hm_val, trivial, hm_len, by omega⟩
    | cons u rest =>
      have hne' : u :: rest ≠ [] := List.cons_ne_nil u rest
      have htl_c : ∀ b ∈ u :: rest, IsCanonicalBits b :=
        fun b hb ↦ hxs b (List.mem_cons_of_mem w hb)
      simp only [scanMaxTailBit, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hcnt'_c : IsCanonicalBits (incBits cnt).ret := isCanonicalBits_incBits hcnt
      have hm'_c : IsCanonicalBits (maxBits curMax w).ret := isCanonicalBits_maxBits hcur hw_c
      have hcnt'_val := bitsToNat_incBits cnt
      have hm'_val := bitsToNat_maxBits hcur hw_c
      have hcnt'_pot := time_incBits_potential cnt
      have hm'_time := time_maxBits_le curMax w
      have hm'_len : (maxBits curMax w).ret.length ≤ max curMax.length w.length := by
        unfold maxBits
        simp only [TimeM.ret_bind]
        cases (cmpBits curMax w).ret <;> simp only [TimeM.ret_pure] <;> omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (maxBits curMax w).ret (incBits cnt).ret
        hne' hm'_c hcnt'_c htl_c
      refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
      · rw [h3, hm'_val]
        simp only [List.dropLast_cons_of_ne_nil hne', List.map_cons, List.foldl_cons,
          List.getLast_cons hne']
        rw [foldl_max_eq (max (max (bitsToNat curMax) (bitsToNat w)) _),
          foldl_max_eq (max (max (bitsToNat curMax) _) (bitsToNat w))]
        congr 1
        omega
      · rw [h4, hcnt'_val]
        simp only [List.length_cons]
        omega
      · simp only [totalWeightNat] at h5 ⊢
        omega
      · simp only [totalWeightNat, totalPopNat, List.length_cons] at h6 ⊢
        omega

/-- Stage 3 (bit-level, `TimeM ℕ`): combine canceled count `cnt` and reduced list `ms` into the
exact binary representation of `ρ(u)`. -/
def evalReducedRhoBit (cnt : List Bool) : List (List Bool) → TimeM ℕ (List Bool)
  | [] => do TimeM.tick 1; pure cnt
  | [x] => do TimeM.tick 1; addBits cnt x false
  | [x, y] => do
    TimeM.tick 1
    let m ← maxBits x y
    addBits cnt m false
  | x :: y :: z :: rest => do
    TimeM.tick 1
    let x' ← incBits x
    let m0 ← maxBits x' y
    let (maxVal, finalCnt) ← scanMaxTailBit m0 cnt (z :: rest)
    addBits finalCnt maxVal false

private theorem evalReducedRhoBit_spec (cnt : List Bool) (ms : List (List Bool))
    (hcnt : IsCanonicalBits cnt) (hms : ∀ b ∈ ms, IsCanonicalBits b ∧ b ≠ []) :
    let res := (evalReducedRhoBit cnt ms).ret
    IsCanonicalBits res ∧
    bitsToNat res = bitsToNat cnt + evalReducedRho (ms.map bitsToNat) ∧
    (evalReducedRhoBit cnt ms).time + popcount res ≤
      popcount cnt + 2 * totalPopNat ms + 6 * totalWeightNat ms + 3 * ms.length + 12 := by
  match ms with
  | [] =>
    simp [evalReducedRhoBit, evalReducedRho_nil, hcnt, totalPopNat, totalWeightNat]; omega
  | [x] =>
    have hx := hms x (by simp)
    simp only [evalReducedRhoBit, List.map_singleton, evalReducedRho_singleton, TimeM.ret_bind,
      TimeM.time_bind, TimeM.time_tick, totalPopNat, totalWeightNat,
      List.length_singleton]
    have hpot := time_addBits_potential cnt x false
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hpot
    exact ⟨isCanonicalBits_addBits hcnt hx.1 false,
      by simpa using bitsToNat_addBits cnt x false, by omega⟩
  | [x, y] =>
    have hx := hms x (by simp)
    have hy := hms y (by simp)
    simp only [evalReducedRhoBit, List.map_cons, List.map_nil, evalReducedRho_cons_cons,
      List.length_nil, List.getLast_singleton, List.dropLast_singleton, List.foldl_nil,
      TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, totalPopNat,
      totalWeightNat, List.length_cons]
    have hm_c := isCanonicalBits_maxBits hx.1 hy.1
    have hm_val := bitsToNat_maxBits hx.1 hy.1
    have hm_time := time_maxBits_le x y
    have hm_len : (maxBits x y).ret.length ≤ max x.length y.length := by
      unfold maxBits; simp only [TimeM.ret_bind]
      cases (cmpBits x y).ret <;> simp only [TimeM.ret_pure] <;> omega
    have hm_pop : popcount (maxBits x y).ret ≤ popcount x + popcount y := by
      unfold maxBits; simp only [TimeM.ret_bind]
      cases (cmpBits x y).ret <;> simp only [TimeM.ret_pure] <;> omega
    have hadd_c := isCanonicalBits_addBits hcnt hm_c false
    have hadd_val := bitsToNat_addBits cnt (maxBits x y).ret false
    have hadd_pot := time_addBits_potential cnt (maxBits x y).ret false
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hadd_val hadd_pot
    refine ⟨hadd_c, ?_, by omega⟩
    rw [hadd_val, hm_val]
    omega
  | x :: y :: z :: rest =>
    have hx := hms x (by simp)
    have hy := hms y (by simp)
    have hzr : ∀ b ∈ z :: rest, IsCanonicalBits b := fun b hb ↦ (hms b (by simp [hb])).1
    simp only [evalReducedRhoBit, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have hx'_c := isCanonicalBits_incBits hx.1
    have hx'_val := bitsToNat_incBits x
    have hx'_len := length_incBits_le x
    have hx'_pot := time_incBits_potential x
    have hm0_c := isCanonicalBits_maxBits hx'_c hy.1
    have hm0_val := bitsToNat_maxBits hx'_c hy.1
    have hm0_time := time_maxBits_le (incBits x).ret y
    have hm0_len : (maxBits (incBits x).ret y).ret.length ≤ max (x.length + 1) y.length := by
      unfold maxBits; simp only [TimeM.ret_bind]
      cases (cmpBits (incBits x).ret y).ret <;> simp only [TimeM.ret_pure] <;> omega
    obtain ⟨hmax_c, hfcnt_c, hmax_val, hfcnt_val, hmax_len, hscan_pot⟩ :=
      scanMaxTailBit_spec (z :: rest) (maxBits (incBits x).ret y).ret cnt
        (List.cons_ne_nil z rest) hm0_c hcnt hzr
    let resScan := (scanMaxTailBit (maxBits (incBits x).ret y).ret cnt (z :: rest)).ret
    have hadd_c := isCanonicalBits_addBits hfcnt_c hmax_c false
    have hadd_val := bitsToNat_addBits resScan.2 resScan.1 false
    have hadd_pot := time_addBits_potential resScan.2 resScan.1 false
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hadd_val hadd_pot
    have hmax_pop : popcount resScan.1 ≤ resScan.1.length := popcount_le_length resScan.1
    refine ⟨hadd_c, ?_, ?_⟩
    · rw [hadd_val, hfcnt_val, hmax_val, hm0_val, hx'_val]
      simp only [List.map_cons, evalReducedRho_cons_cons, List.length_cons, List.length_map]
      rw [List.getLast_cons (List.cons_ne_nil (bitsToNat z) (rest.map bitsToNat)),
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil (bitsToNat z) (rest.map bitsToNat)),
        List.foldl_cons]
      have hgl : (bitsToNat z :: rest.map bitsToNat).getLast (List.cons_ne_nil _ _) =
          bitsToNat ((z :: rest).getLast (List.cons_ne_nil z rest)) := by
        simpa only [List.map_cons] using
          (List.getLast_map (f := bitsToNat) (l := z :: rest) (by simp))
      have hdl : (bitsToNat z :: rest.map bitsToNat).dropLast =
          (z :: rest).dropLast.map bitsToNat := by
        simpa only [List.map_cons] using (List.map_dropLast (f := bitsToNat) (l := z :: rest)).symm
      rw [hgl, hdl]
      have hfold_eq :
          ((z :: rest).dropLast.map bitsToNat).foldl max
            (max (max (bitsToNat x + 1) (bitsToNat y))
              (bitsToNat ((z :: rest).getLast (List.cons_ne_nil z rest)) + 1)) =
          ((z :: rest).dropLast.map bitsToNat).foldl max
            (max (max (bitsToNat x + 1)
              (bitsToNat ((z :: rest).getLast (List.cons_ne_nil z rest)) + 1)) (bitsToNat y)) := by
        congr 1; omega
      rw [← hfold_eq]
      omega
    · dsimp only [resScan] at hadd_pot hmax_pop
      simp only [totalPopNat, totalWeightNat, List.length_cons] at hmax_len hscan_pot ⊢
      omega

/-- Timed `Prod.snd` list projection in `TimeM ℕ`, charging `1` step per cons cell. -/
def mapSndBit {α β : Type*} : List (α × β) → TimeM ℕ (List β)
  | [] => do TimeM.tick 1; pure []
  | (_, b) :: tl => do
    TimeM.tick 1
    let rest ← mapSndBit tl
    pure (b :: rest)

/-- Return value of `mapSndBit`: exact `Prod.snd` projection. -/
theorem ret_mapSndBit {α β : Type*} (xs : List (α × β)) :
    (mapSndBit xs).ret = xs.map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp [mapSndBit, ih]

/-- Time cost of `mapSndBit`: `xs.length + 1` bit-steps. -/
theorem time_mapSndBit {α β : Type*} (xs : List (α × β)) :
    (mapSndBit xs).time = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp [mapSndBit, ih]
    omega

/-- Complete arbitrary-precision `TimeM ℕ` bit-level algorithm computing `ρ(u)` from canonical
LSB-first binary exponential notation. -/
def rhoBitFast (runs : List (Bool × List Bool)) : TimeM ℕ (List Bool) := do
  let merged ← mergeRunsBit runs
  let lens ← mapSndBit merged
  let (cnt, reduced1) ← cancelPairsBit lens
  let reduced2 ← elimInteriorOnesBit reduced1
  evalReducedRhoBit cnt reduced2

/-- Complete arbitrary-precision `TimeM ℕ` bit-level algorithm computing `h(u)` from canonical
LSB-first binary exponential notation. -/
def hBitFast (runs : List (Bool × List Bool)) : TimeM ℕ (List Bool) := do
  let rho ← rhoBitFast runs
  incBits rho

/-- Section 5.3 Theorem (correctness for `ρ(u)`): `rhoBitFast` outputs the exact canonical binary
representation of `ρ(u)` for every binary word given in exponential notation. -/
theorem bitsToNat_rhoBitFast (runs : ExpBinaryWord) :
    bitsToNat (rhoBitFast (encodeExpBits runs)).ret = minimalityIndex (decodeExpBinary runs) := by
  have hcan_in : ∀ p ∈ encodeExpBits runs, IsCanonicalBits p.2 := by
    intro p hp
    simp only [encodeExpBits, List.mem_map] at hp
    rcases hp with ⟨⟨a, n⟩, _, rfl⟩
    exact isCanonicalBits_natToBits n
  obtain ⟨hm_can, hm_alt, hm_dec, _, _⟩ := mergeRunsBitAux_spec (encodeExpBits runs) [] none
    (fun _ h ↦ by cases h) hcan_in rfl trivial trivial
  have hdec_in : ((encodeExpBits runs).map fun p ↦ (p.1, bitsToNat p.2)) = runs := by
    simp only [encodeExpBits, List.map_map]
    exact List.map_id'' (fun p ↦ by rcases p with ⟨a, n⟩; simp [bitsToNat_natToBits]) runs
  simp only [List.reverse_nil, List.nil_append, hdec_in] at hm_dec
  let merged := (mergeRunsBit (encodeExpBits runs)).ret
  have hmerged_can : ∀ b ∈ merged.map Prod.snd, IsCanonicalBits b ∧ b ≠ [] := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
    exact hm_can p hp
  obtain ⟨hc1_cnt, hc1_can, hc1_val, hc1_list, _, _, _⟩ :=
    cancelPairsBitAux_spec (merged.map Prod.snd) [] [] (by simp [IsCanonicalBits])
      (fun _ h ↦ by cases h) hmerged_can
  let res1 := (cancelPairsBit (merged.map Prod.snd)).ret
  obtain ⟨he_can, he_list, _, _⟩ :=
    elimInteriorOnesBit_spec res1.2.length res1.2 le_rfl hc1_can
  let res2 := (elimInteriorOnesBit res1.2).ret
  obtain ⟨_, hfin_val, _⟩ := evalReducedRhoBit_spec res1.1 res2 hc1_cnt he_can
  have hret_eq : (rhoBitFast (encodeExpBits runs)).ret =
      (evalReducedRhoBit res1.1 res2).ret := by
    simp [rhoBitFast, merged, res1, res2, ret_mapSndBit]
  rw [hret_eq, hfin_val]
  dsimp only [res2]
  rw [he_list]
  dsimp only [res1, cancelPairsBit]
  change decodeExpBinary (merged.map fun p ↦ (p.1, bitsToNat p.2)) = decodeExpBinary runs at hm_dec
  change IsAltPosRuns (merged.map fun p ↦ (p.1, bitsToNat p.2)) at hm_alt
  rw [hc1_val, hc1_list, ← hm_dec]
  have hdec_alt := decodeExpBinary_eq_altBlocks (merged.map fun p ↦ (p.1, bitsToNat p.2)) hm_alt
  have hpos := allPosRuns_map_snd_of_isAltPosRuns hm_alt
  have hmap_snd : (merged.map fun p ↦ (p.1, bitsToNat p.2)).map Prod.snd =
      (merged.map Prod.snd).map bitsToNat := by simp [List.map_map]
  cases hm_eq : merged with
  | nil =>
    simp [cancelPairsAux_nil, elimInteriorOnes_nil, evalReducedRho_nil, decodeExpBinary_nil,
      minimalityIndex_nil, bitsToNat_nil]
  | cons p tl =>
    rcases p with ⟨a, bs⟩
    rw [hm_eq] at hdec_alt hpos hmap_snd
    have hmap_cons : ((a, bs) :: tl).map (fun p ↦ (p.1, bitsToNat p.2)) =
        (a, bitsToNat bs) :: tl.map (fun p ↦ (p.1, bitsToNat p.2)) := rfl
    rw [hmap_cons] at hdec_alt ⊢
    dsimp only at hdec_alt
    rw [hdec_alt, ← hmap_cons, hmap_snd]
    rw [hmap_snd] at hpos
    have hcan := cancelPairsAux_spec a [] ((((a, bs) :: tl).map Prod.snd).map bitsToNat) 0
      (fun _ h ↦ by cases h) hpos trivial
    rcases hcan with ⟨hpos1, hno1, hrho1⟩
    simp only [List.reverse_nil, List.nil_append, zero_add] at hrho1
    have hzero : bitsToNat [] = 0 := rfl
    rw [hzero, List.map_nil, hrho1]
    congr 1
    have helim := minimalityIndex_altBlocks_elimInteriorOnes_aux a
      (cancelPairsAux [] 0 ((((a, bs) :: tl).map Prod.snd).map bitsToNat)).2.length []
      (cancelPairsAux [] 0 ((((a, bs) :: tl).map Prod.snd).map bitsToNat)).2 le_rfl hpos1 hno1
    simp only [List.nil_append] at helim
    rw [helim]
    exact evalReducedRho_eq_minimalityIndex a _
      (isInteriorGeTwoRuns_elimInteriorOnes _ _ le_rfl hpos1 hno1)

/-- Section 5.3 Theorem (correctness for `h(u)`): `hBitFast` outputs the exact canonical binary
representation of `h(u)` for every binary word given in exponential notation. -/
theorem bitsToNat_hBitFast (runs : ExpBinaryWord) :
    bitsToNat (hBitFast (encodeExpBits runs)).ret = piecewiseComplexity (decodeExpBinary runs) := by
  simp only [hBitFast, TimeM.ret_bind, bitsToNat_incBits, bitsToNat_rhoBitFast,
    piecewiseComplexity_bool]

/-- Section 5.3 Theorem (linear bit-complexity for `ρ(u)`): `rhoBitFast` computes `ρ(u)` in
`O(∑_{i=1}^k (1 + ⌊log₂ nᵢ⌋))` bit-steps with arbitrary-precision exponents (no word-size cap). -/
theorem time_rhoBitFast_le (runs : ExpBinaryWord) :
    (rhoBitFast (encodeExpBits runs)).time ≤ 176 * expBinaryBitSize runs + 18 := by
  have hcan_in : ∀ p ∈ encodeExpBits runs, IsCanonicalBits p.2 := by
    intro p hp
    simp only [encodeExpBits, List.mem_map] at hp
    rcases hp with ⟨⟨a, n⟩, _, rfl⟩
    exact isCanonicalBits_natToBits n
  obtain ⟨hm_can, _, _, hm_wt, hm_pot⟩ := mergeRunsBitAux_spec (encodeExpBits runs) [] none
    (fun _ h ↦ by cases h) hcan_in rfl trivial trivial
  simp only [totalBitWeight, totalPop, List.length_nil, zero_add] at hm_wt hm_pot
  let merged := (mergeRunsBit (encodeExpBits runs)).ret
  have hmerged_can : ∀ b ∈ merged.map Prod.snd, IsCanonicalBits b ∧ b ≠ [] := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
    exact hm_can p hp
  obtain ⟨hc1_cnt, hc1_can, _, _, hc1_wt, hc1_pop, hc1_pot⟩ :=
    cancelPairsBitAux_spec (merged.map Prod.snd) [] [] (by simp [IsCanonicalBits])
      (fun _ h ↦ by cases h) hmerged_can
  simp only [totalWeightNat, totalPopNat, zero_add] at hc1_wt hc1_pop
  simp only [popcount, List.length_nil, zero_add] at hc1_pot
  let res1 := (cancelPairsBit (merged.map Prod.snd)).ret
  obtain ⟨he_can, _, he_wt, he_pot⟩ :=
    elimInteriorOnesBit_spec res1.2.length res1.2 le_rfl hc1_can
  let res2 := (elimInteriorOnesBit res1.2).ret
  obtain ⟨_, _, hfin_pot⟩ := evalReducedRhoBit_spec res1.1 res2 hc1_cnt he_can
  have hwt_in := totalBitWeight_encodeExpBits runs
  have hpop_in := totalPop_le_weight (encodeExpBits runs)
  have hmap_time := time_mapSndBit merged
  have hlen_m : (merged.map Prod.snd).length ≤ totalWeightNat (merged.map Prod.snd) :=
    length_le_totalWeightNat _
  have hlen_1 : res1.2.length ≤ totalWeightNat res1.2 := length_le_totalWeightNat _
  have hlen_2 : res2.length ≤ totalWeightNat res2 := length_le_totalWeightNat _
  have hpop_2 : totalPopNat res2 ≤ totalWeightNat res2 := totalPopNat_le_weight _
  have hpop_m : totalPopNat (merged.map Prod.snd) = totalPop merged := totalPopNat_map_snd merged
  have htime_eq : (rhoBitFast (encodeExpBits runs)).time =
      (mergeRunsBitAux none [] (encodeExpBits runs)).time +
        (mapSndBit merged).time +
        (cancelPairsBitAux [] [] (merged.map Prod.snd)).time +
        (elimInteriorOnesBit res1.2).time +
        (evalReducedRhoBit res1.1 res2).time := by
    simp [rhoBitFast, mergeRunsBit, cancelPairsBit, merged, res1, res2, ret_mapSndBit,
      Nat.add_assoc]
  rw [htime_eq]
  dsimp only [merged, res1, res2, mergeRunsBit, cancelPairsBit] at *
  simp only [List.length_map] at hlen_m hc1_pot
  omega

/-- Section 5.3 Theorem (linear bit-complexity for `h(u)`): `hBitFast` computes `h(u)` in
`O(∑_{i=1}^k (1 + ⌊log₂ nᵢ⌋))` bit-steps with arbitrary-precision exponents (no word-size cap). -/
theorem time_hBitFast_le (runs : ExpBinaryWord) :
    (hBitFast (encodeExpBits runs)).time ≤ 176 * expBinaryBitSize runs + 20 := by
  have hcan_in : ∀ p ∈ encodeExpBits runs, IsCanonicalBits p.2 := by
    intro p hp
    simp only [encodeExpBits, List.mem_map] at hp
    rcases hp with ⟨⟨a, n⟩, _, rfl⟩
    exact isCanonicalBits_natToBits n
  obtain ⟨hm_can, _, _, hm_wt, hm_pot⟩ := mergeRunsBitAux_spec (encodeExpBits runs) [] none
    (fun _ h ↦ by cases h) hcan_in rfl trivial trivial
  simp only [totalBitWeight, totalPop, List.length_nil, zero_add] at hm_wt hm_pot
  let merged := (mergeRunsBit (encodeExpBits runs)).ret
  have hmerged_can : ∀ b ∈ merged.map Prod.snd, IsCanonicalBits b ∧ b ≠ [] := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
    exact hm_can p hp
  obtain ⟨hc1_cnt, hc1_can, _, _, hc1_wt, hc1_pop, hc1_pot⟩ :=
    cancelPairsBitAux_spec (merged.map Prod.snd) [] [] (by simp [IsCanonicalBits])
      (fun _ h ↦ by cases h) hmerged_can
  simp only [totalWeightNat, totalPopNat, zero_add] at hc1_wt hc1_pop
  simp only [popcount, List.length_nil, zero_add] at hc1_pot
  let res1 := (cancelPairsBit (merged.map Prod.snd)).ret
  obtain ⟨he_can, _, he_wt, he_pot⟩ :=
    elimInteriorOnesBit_spec res1.2.length res1.2 le_rfl hc1_can
  let res2 := (elimInteriorOnesBit res1.2).ret
  obtain ⟨_, _, hfin_pot⟩ := evalReducedRhoBit_spec res1.1 res2 hc1_cnt he_can
  have hinc_pot := time_incBits_potential (evalReducedRhoBit res1.1 res2).ret
  have hwt_in := totalBitWeight_encodeExpBits runs
  have hpop_in := totalPop_le_weight (encodeExpBits runs)
  have hmap_time := time_mapSndBit merged
  have hlen_m : (merged.map Prod.snd).length ≤ totalWeightNat (merged.map Prod.snd) :=
    length_le_totalWeightNat _
  have hlen_1 : res1.2.length ≤ totalWeightNat res1.2 := length_le_totalWeightNat _
  have hlen_2 : res2.length ≤ totalWeightNat res2 := length_le_totalWeightNat _
  have hpop_2 : totalPopNat res2 ≤ totalWeightNat res2 := totalPopNat_le_weight _
  have hpop_m : totalPopNat (merged.map Prod.snd) = totalPop merged := totalPopNat_map_snd merged
  have htime_eq : (hBitFast (encodeExpBits runs)).time =
      (mergeRunsBitAux none [] (encodeExpBits runs)).time +
        (mapSndBit merged).time +
        (cancelPairsBitAux [] [] (merged.map Prod.snd)).time +
        (elimInteriorOnesBit res1.2).time +
        (evalReducedRhoBit res1.1 res2).time +
        (incBits (evalReducedRhoBit res1.1 res2).ret).time := by
    simp [hBitFast, rhoBitFast, mergeRunsBit, cancelPairsBit, merged, res1, res2, ret_mapSndBit,
      Nat.add_assoc]
  rw [htime_eq]
  dsimp only [merged, res1, res2, mergeRunsBit, cancelPairsBit] at *
  simp only [List.length_map] at hlen_m hc1_pot
  omega

end Papers.arxiv_2412_16560
