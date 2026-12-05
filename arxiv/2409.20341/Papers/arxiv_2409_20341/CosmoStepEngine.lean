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

public import Papers.arxiv_2409_20341.Atoms

/-!
# Three-Phase Cosmological Step Verification Engine (`CosmoStepCert`)

Provides the bucketed 4-slot 2-choice Cuckoo hash set (`Bucket4Set`) backed by `NatTree` and the
3-phase inclusion certificate verifier `CosmoStepCert` used to prove
`∀ u ∈ D_in.accepts, ∀ v, u ∈ DayOne ∧ IsAtomicFactor v (audioactive u) → v ∈ D_out.accepts`
for each of the 9 steps `D_0 → D_1 → ... → D_9` of Section 3.3 of `arXiv:2409.20341` purely by
kernel reduction under standard Lean axioms (with no `native_decide`).

## Main definitions

- `Bucket4Set`: 4-slot-per-bucket 2-choice Cuckoo hash set over `NatTree` with $O(1)$ membership
  (`Bucket4Set.contains`) and power-of-two traversal (`Bucket4Set.checkAll`).
- `CosmoStepCert`: 3-phase certificate `(p0, p1, bad2)` for one step of `AtomicF ∘ Audio`.

## Main results

- `CosmoStepCert.sound`: if `cert.check Din Dout = true`, then every atomic factor of
  `audioactive u` for `u ∈ Din.accepts` is accepted by `Dout`.
-/

namespace Papers.arxiv_2409_20341

public section

/-! ### 4-slot-per-bucket 2-choice Cuckoo hash set (`Bucket4Set`) -/

/-- A 4-slot-per-bucket 2-choice Cuckoo hash set of nonzero `Nat` keys stored in a `NatTree`.
Each leaf at bucket `b < 2 ^ depth` packs 4 slots of `entryBits` bits (`0` denotes an empty slot).
Membership (`contains`) performs at most two `NatTree.get` lookups with no loops. -/
structure Bucket4Set : Type where
  /-- Tree depth (`2 ^ depth` total hash buckets). -/
  depth : Nat
  /-- Fast flag indicating that the set is empty. -/
  isEmpty : Bool
  /-- Bit width of each of the 4 slots packed into a bucket leaf. -/
  entryBits : Nat
  /-- Bitmask `(1 <<< entryBits) - 1` isolating a single slot. -/
  entryMask : Nat
  /-- First multiplicative hash constant for 2-choice Cuckoo lookup. -/
  c1 : Nat
  /-- Second multiplicative hash constant for 2-choice Cuckoo lookup. -/
  c2 : Nat
  /-- Right bit shift for the first hash function. -/
  s1 : Nat
  /-- Right bit shift for the second hash function. -/
  s2 : Nat
  /-- Balanced binary tree storing the 4-slot bucket leaves. -/
  tree : NatTree

/-- Check whether any of the 4 slots packed into leaf word `w` equals `key`. -/
@[expose] def Bucket4Set.wordHas (S : Bucket4Set) (w key : Nat) : Bool :=
  let m := S.entryMask
  let eb := S.entryBits
  ((w &&& m) == key) ||
  (((w >>> eb) &&& m) == key) ||
  (((w >>> (2 * eb)) &&& m) == key) ||
  (((w >>> (3 * eb)) &&& m) == key)

/-- $O(1)$ membership test in `Bucket4Set` (at most 2 `NatTree.get` calls). -/
@[expose] def Bucket4Set.contains (S : Bucket4Set) (key : Nat) : Bool :=
  if S.isEmpty then false
  else
    let bm := (1 <<< S.depth) - 1
    let b1 := ((key * S.c1) >>> S.s1) &&& bm
    if S.wordHas (S.tree.get S.depth b1) key then true
    else
      let b2 := ((key * S.c2) >>> S.s2) &&& bm
      S.wordHas (S.tree.get S.depth b2) key

/-- Check predicate `f` on every nonzero slot in every bucket `b < 2 ^ S.depth`. -/
@[expose] def Bucket4Set.checkBucket (S : Bucket4Set) (f : Nat → Bool) (b : Nat) : Bool :=
  let w := S.tree.get S.depth b
  let m := S.entryMask
  let eb := S.entryBits
  let k0 := w &&& m
  let k1 := (w >>> eb) &&& m
  let k2 := (w >>> (2 * eb)) &&& m
  let k3 := (w >>> (3 * eb)) &&& m
  (k0 == 0 || f k0) && (k1 == 0 || f k1) && (k2 == 0 || f k2) && (k3 == 0 || f k3)

/-- Traverse all `2 ^ S.depth` buckets using `checkRange` (depth `S.depth`). -/
@[expose] def Bucket4Set.checkAll (S : Bucket4Set) (f : Nat → Bool) : Bool :=
  if S.isEmpty then true
  else checkRange (S.checkBucket f) (1 <<< S.depth) S.depth 0

/-- Combine two half-ranges of `checkRange` into the parent range (keeps each `rfl` chunk small). -/
theorem checkRange_of_halves {f : Nat → Bool} {hi d lo : Nat}
    (h1 : checkRange f hi d lo = true)
    (h2 : checkRange f hi d (lo + (1 <<< d)) = true) :
    checkRange f hi (d + 1) lo = true := by
  rw [checkRange_succ]
  split_ifs
  · simp [h1, h2]
  · rfl

theorem Bucket4Set.checkAll_of_checkRange {S : Bucket4Set} {f : Nat → Bool}
    (h : checkRange (S.checkBucket f) (1 <<< S.depth) S.depth 0 = true) :
    S.checkAll f = true := by
  unfold Bucket4Set.checkAll
  split_ifs
  · rfl
  · exact h

private theorem and_sub_one_lt_two_pow (x d : Nat) : (x &&& ((1 <<< d) - 1)) < 2 ^ d := by
  have h1 : (1 <<< d) - 1 = 2 ^ d - 1 := by simp [Nat.shiftLeft_eq]
  rw [h1]
  have hle : x &&& (2 ^ d - 1) ≤ 2 ^ d - 1 := Nat.and_le_right
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  omega

/-- Key soundness lemma for `Bucket4Set`: if `S.checkAll f = true` and `key ≠ 0` is contained in
`S`, then `f key = true`. -/
theorem Bucket4Set.checkAll_contains {S : Bucket4Set} {f : Nat → Bool} {key : Nat}
    (hall : S.checkAll f = true) (hmem : S.contains key = true) (hne : key ≠ 0) :
    f key = true := by
  unfold Bucket4Set.contains at hmem
  cases hemp : S.isEmpty with
  | true => simp [hemp] at hmem
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hmem
    unfold Bucket4Set.checkAll at hall
    simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hall
    have hpow : (1 <<< S.depth) ≤ 2 ^ S.depth := by simp [Nat.shiftLeft_eq]
    have hrb := checkRange_zero hall hpow
    have hfrom_bucket : ∀ b < 2 ^ S.depth,
        S.wordHas (S.tree.get S.depth b) key = true → f key = true := by
      intro b hb hw
      have hbk := hrb b (by simpa [Nat.shiftLeft_eq] using hb)
      unfold Bucket4Set.checkBucket at hbk
      unfold Bucket4Set.wordHas at hw
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbk hw
      rcases hw with ((h0 | h1) | h2) | h3
      · rcases hbk.1.1.1 with hz | hf
        · exact absurd (h0.symm.trans hz) hne
        · exact h0 ▸ hf
      · rcases hbk.1.1.2 with hz | hf
        · exact absurd (h1.symm.trans hz) hne
        · exact h1 ▸ hf
      · rcases hbk.1.2 with hz | hf
        · exact absurd (h2.symm.trans hz) hne
        · exact h2 ▸ hf
      · rcases hbk.2 with hz | hf
        · exact absurd (h3.symm.trans hz) hne
        · exact h3 ▸ hf
    split_ifs at hmem with hw1
    · exact hfrom_bucket _ (and_sub_one_lt_two_pow _ S.depth) hw1
    · exact hfrom_bucket _ (and_sub_one_lt_two_pow _ S.depth) hmem

/-! ### Key packing for Phase 0 / Phase 2 (`pack0`) and Phase 1 (`pack1`) -/

/-- Pack a Phase-0 or Phase-2 state `(qi, p, qs)` into a nonzero 20-bit key (`+ 1` so `0` is empty).
Bit layout of `key - 1`: `qi : 10`, `p : 4`, `qs : 5`. -/
@[expose] def packCosmo0 (qi p qs : Nat) : Nat :=
  (qi ||| (p <<< 10) ||| (qs <<< 14)) + 1

/-- Pack a Phase-1 state `(qi, p, qs, qr, qd)` into a nonzero 35-bit key (`+ 1` so `0` is empty).
Bit layout of `key - 1`: `qi : 10`, `p : 4`, `qs : 5`, `qr : 5`, `qd : 10`. -/
@[expose] def packCosmo1 (qi p qs qr qd : Nat) : Nat :=
  (qi ||| (p <<< 10) ||| (qs <<< 14) ||| (qr <<< 19) ||| (qd <<< 24)) + 1

private theorem testBit_lt_pow {x n k : Nat} (hx : x < 2 ^ n) (hk : n ≤ k) :
    Nat.testBit x k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))

private theorem unpack_packCosmo0 {qi p qs : Nat} (hqi : qi < 1024) (hp : p < 16) (hqs : qs < 32) :
    let x := packCosmo0 qi p qs - 1
    (x &&& 1023 = qi) ∧ (((x >>> 10) &&& 15) = p) ∧ (((x >>> 14) &&& 31) = qs) := by
  have hx : packCosmo0 qi p qs - 1 = qi ||| (p <<< 10) ||| (qs <<< 14) := Nat.add_sub_cancel _ 1
  dsimp only
  rw [hx]
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 10
    · have hm : Nat.testBit 1023 k = true := by
        rw [show (1023 : Nat) = 2 ^ 10 - 1 by rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      simp [hm, show ¬ 10 ≤ k by omega, show ¬ 14 ≤ k by omega]
    · have hm : Nat.testBit 1023 k = false := by
        rw [show (1023 : Nat) = 2 ^ 10 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
      rw [hm, Bool.and_false, testBit_lt_pow (n := 10) (by omega) (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 4
    · have hm : Nat.testBit 15 k = true := by
        rw [show (15 : Nat) = 2 ^ 4 - 1 by rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      have hqi0 : Nat.testBit qi (10 + k) = false :=
        testBit_lt_pow (n := 10) (by omega) (by omega)
      simp [hm, hqi0, show ¬ 14 ≤ 10 + k by omega]
    · have hm : Nat.testBit 15 k = false := by
        rw [show (15 : Nat) = 2 ^ 4 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
      rw [hm, Bool.and_false, testBit_lt_pow (n := 4) (by omega) (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 5
    · have hm : Nat.testBit 31 k = true := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      have hqi0 : Nat.testBit qi (14 + k) = false :=
        testBit_lt_pow (n := 10) (by omega) (by omega)
      have hp0 : Nat.testBit p (14 + k - 10) = false :=
        testBit_lt_pow (n := 4) (by omega) (by omega)
      simp [hm, hqi0, hp0, show 10 ≤ 14 + k by omega]
    · have hm : Nat.testBit 31 k = false := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
      rw [hm, Bool.and_false, testBit_lt_pow (n := 5) (by omega) (by omega)]

private theorem unpack_packCosmo1 {qi p qs qr qd : Nat}
    (hqi : qi < 1024) (hp : p < 16) (hqs : qs < 32) (hqr : qr < 32) (hqd : qd < 1024) :
    let x := packCosmo1 qi p qs qr qd - 1
    (x &&& 1023 = qi) ∧ (((x >>> 10) &&& 15) = p) ∧ (((x >>> 14) &&& 31) = qs) ∧
    (((x >>> 19) &&& 31) = qr) ∧ (((x >>> 24) &&& 1023) = qd) := by
  have hx : packCosmo1 qi p qs qr qd - 1 =
      qi ||| (p <<< 10) ||| (qs <<< 14) ||| (qr <<< 19) ||| (qd <<< 24) := Nat.add_sub_cancel _ 1
  dsimp only
  rw [hx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 10
    · have hm : Nat.testBit 1023 k = true := by
        rw [show (1023 : Nat) = 2 ^ 10 - 1 by rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      simp [hm, show ¬ 10 ≤ k by omega, show ¬ 14 ≤ k by omega,
        show ¬ 19 ≤ k by omega, show ¬ 24 ≤ k by omega]
    · have hm : Nat.testBit 1023 k = false := by
        rw [show (1023 : Nat) = 2 ^ 10 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
      rw [hm, Bool.and_false, testBit_lt_pow (n := 10) (by omega) (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 4
    · have hm : Nat.testBit 15 k = true := by
        rw [show (15 : Nat) = 2 ^ 4 - 1 by rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      have hqi0 : Nat.testBit qi (10 + k) = false :=
        testBit_lt_pow (n := 10) (by omega) (by omega)
      simp [hm, hqi0, show ¬ 14 ≤ 10 + k by omega,
        show ¬ 19 ≤ 10 + k by omega, show ¬ 24 ≤ 10 + k by omega]
    · have hm : Nat.testBit 15 k = false := by
        rw [show (15 : Nat) = 2 ^ 4 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
      rw [hm, Bool.and_false, testBit_lt_pow (n := 4) (by omega) (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 5
    · have hm : Nat.testBit 31 k = true := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      have hqi0 : Nat.testBit qi (14 + k) = false :=
        testBit_lt_pow (n := 10) (by omega) (by omega)
      have hp0 : Nat.testBit p (14 + k - 10) = false :=
        testBit_lt_pow (n := 4) (by omega) (by omega)
      simp [hm, hqi0, hp0, show 10 ≤ 14 + k by omega,
        show ¬ 19 ≤ 14 + k by omega, show ¬ 24 ≤ 14 + k by omega]
    · have hm : Nat.testBit 31 k = false := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
      rw [hm, Bool.and_false, testBit_lt_pow (n := 5) (by omega) (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 5
    · have hm : Nat.testBit 31 k = true := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      have hqi0 : Nat.testBit qi (19 + k) = false :=
        testBit_lt_pow (n := 10) (by omega) (by omega)
      have hp0 : Nat.testBit p (19 + k - 10) = false :=
        testBit_lt_pow (n := 4) (by omega) (by omega)
      have hqs0 : Nat.testBit qs (19 + k - 14) = false :=
        testBit_lt_pow (n := 5) (by omega) (by omega)
      simp [hm, hqi0, hp0, hqs0, show 10 ≤ 19 + k by omega,
        show 14 ≤ 19 + k by omega, show ¬ 24 ≤ 19 + k by omega]
    · have hm : Nat.testBit 31 k = false := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
      rw [hm, Bool.and_false, testBit_lt_pow (n := 5) (by omega) (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 10
    · have hm : Nat.testBit 1023 k = true := by
        rw [show (1023 : Nat) = 2 ^ 10 - 1 by rfl, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      have hqi0 : Nat.testBit qi (24 + k) = false :=
        testBit_lt_pow (n := 10) (by omega) (by omega)
      have hp0 : Nat.testBit p (24 + k - 10) = false :=
        testBit_lt_pow (n := 4) (by omega) (by omega)
      have hqs0 : Nat.testBit qs (24 + k - 14) = false :=
        testBit_lt_pow (n := 5) (by omega) (by omega)
      have hqr0 : Nat.testBit qr (24 + k - 19) = false :=
        testBit_lt_pow (n := 5) (by omega) (by omega)
      simp [hm, hqi0, hp0, hqs0, hqr0, show 10 ≤ 24 + k by omega,
        show 14 ≤ 24 + k by omega, show 19 ≤ 24 + k by omega]
    · have hm : Nat.testBit 1023 k = false := by
        rw [show (1023 : Nat) = 2 ^ 10 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [hk]
      rw [hm, Bool.and_false, testBit_lt_pow (n := 10) (by omega) (by omega)]

/-! ### Three-phase step certificate `CosmoStepCert` -/

/-- Three-phase inclusion certificate for one step `D_in → D_out` of `AtomicF ∘ Audio`. -/
structure CosmoStepCert : Type where
  /-- Reachable Phase-0 states `(qi, p, qs)` before entering an atomic factor. -/
  p0 : Bucket4Set
  /-- Reachable Phase-1 states `(qi, p, qs, qr, qd)` while scanning a candidate atomic factor. -/
  p1 : Bucket4Set
  /-- Reachable Phase-2 states `(qi, p, qs)` after exiting an unaccepted atomic factor. -/
  bad2 : Bucket4Set

/-- Check Phase-2 propagation along emitted output chunk `out`. -/
@[expose] def checkP2Out (bad2 : Bucket4Set) (eof : Bool) (qi2 p2 qs : Nat) : List Nat → Bool
  | [] =>
    if eof then !splittingCompactDFA.isAccept qs
    else bad2.contains (packCosmo0 qi2 p2 qs)
  | y :: ys =>
    let t1 := splittingCompactDFA.stepNat qs y
    (if t1 < 21 then checkP2Out bad2 eof qi2 p2 t1 ys else true) &&
    (let m := splittingCompactDFA.stepNat qs 4
      if m < 21 then
        let t2 := splittingCompactDFA.stepNat m y
        if t2 < 21 && t2 != t1 then checkP2Out bad2 eof qi2 p2 t2 ys else true
      else true)

/-- Check Phase-1 propagation (and bad exits into Phase 2) along emitted output chunk `out`. -/
@[expose] def checkP1Out (Dout : CompactDFA) (p1 bad2 : Bucket4Set) (eof : Bool)
    (qi2 p2 qs qr qd : Nat) : List Nat → Bool
  | [] =>
    if eof then
      !(splittingCompactDFA.isAccept qs && atomCompactDFA.isAccept qr) || Dout.isAccept qd
    else
      p1.contains (packCosmo1 qi2 p2 qs qr qd)
  | y :: ys =>
    let qs' := splittingCompactDFA.stepNat qs y
    let qr' := atomCompactDFA.stepNat qr y
    (if qs' < 21 && qr' < 26 then
      checkP1Out Dout p1 bad2 eof qi2 p2 qs' qr' (Dout.stepNat qd y) ys
    else true) &&
    (if atomCompactDFA.isAccept qr && !Dout.isAccept qd then
      let m := splittingCompactDFA.stepNat qs 4
      if m < 21 then checkP2Out bad2 eof qi2 p2 m (y :: ys) else true
    else true)

/-- Check Phase-0 propagation (and entries into Phase 1) along emitted output chunk `out`. -/
@[expose] def checkP0Out (Dout : CompactDFA) (p0 p1 bad2 : Bucket4Set) (eof : Bool)
    (qi2 p2 qs : Nat) : List Nat → Bool
  | [] =>
    if eof then true
    else p0.contains (packCosmo0 qi2 p2 qs)
  | y :: ys =>
    let t1 := splittingCompactDFA.stepNat qs y
    (if t1 < 21 then checkP0Out Dout p0 p1 bad2 eof qi2 p2 t1 ys else true) &&
    (let m := splittingCompactDFA.stepNat qs 4
      if m < 21 then
        let t2 := splittingCompactDFA.stepNat m y
        (if t2 < 21 && t2 != t1 then checkP0Out Dout p0 p1 bad2 eof qi2 p2 t2 ys else true) &&
        (let qr' := atomCompactDFA.stepNat 0 y
          if t2 < 21 && qr' < 26 then
            checkP1Out Dout p1 bad2 eof qi2 p2 t2 qr' (Dout.stepNat 0 y) ys
          else true)
      else true)

/-- Check closure and EOF acceptance for a single Phase-0 key. -/
@[expose] def checkP0Entry (Din Dout : CompactDFA) (cert : CosmoStepCert) (key : Nat) : Bool :=
  let x := key - 1
  let qi := x &&& 1023
  let p := (x >>> 10) &&& 15
  let qs := (x >>> 14) &&& 31
  let okEof :=
    if Din.isAccept qi then
      checkP0Out Dout cert.p0 cert.p1 cert.bad2 true qi p qs (pendFlush p)
    else true
  okEof &&
  checkNat4 fun c ↦
    let qi2 := Din.stepNat qi c
    if qi2 < Din.numStates then
      let st := pendStep p c
      st.1 < 13 && checkP0Out Dout cert.p0 cert.p1 cert.bad2 false qi2 st.1 qs st.2
    else true

/-- Check closure and EOF acceptance for a single Phase-1 key. -/
@[expose] def checkP1Entry (Din Dout : CompactDFA) (cert : CosmoStepCert) (key : Nat) : Bool :=
  let x := key - 1
  let qi := x &&& 1023
  let p := (x >>> 10) &&& 15
  let qs := (x >>> 14) &&& 31
  let qr := (x >>> 19) &&& 31
  let qd := (x >>> 24) &&& 1023
  let okEof :=
    if Din.isAccept qi then
      checkP1Out Dout cert.p1 cert.bad2 true qi p qs qr qd (pendFlush p)
    else true
  okEof &&
  checkNat4 fun c ↦
    let qi2 := Din.stepNat qi c
    if qi2 < Din.numStates then
      let st := pendStep p c
      st.1 < 13 && checkP1Out Dout cert.p1 cert.bad2 false qi2 st.1 qs qr qd st.2
    else true

/-- Check closure and EOF rejection for a single Phase-2 bad key. -/
@[expose] def checkP2Entry (Din : CompactDFA) (cert : CosmoStepCert) (key : Nat) : Bool :=
  let x := key - 1
  let qi := x &&& 1023
  let p := (x >>> 10) &&& 15
  let qs := (x >>> 14) &&& 31
  let okEof :=
    if Din.isAccept qi then
      checkP2Out cert.bad2 true qi p qs (pendFlush p)
    else true
  okEof &&
  checkNat4 fun c ↦
    let qi2 := Din.stepNat qi c
    if qi2 < Din.numStates then
      let st := pendStep p c
      st.1 < 13 && checkP2Out cert.bad2 false qi2 st.1 qs st.2
    else true

/-- Full kernel check for `CosmoStepCert`. -/
@[expose] def CosmoStepCert.check (Din Dout : CompactDFA) (cert : CosmoStepCert) : Bool :=
  cert.p0.contains (packCosmo0 0 0 0) &&
  cert.p0.checkAll (checkP0Entry Din Dout cert) &&
  cert.p1.checkAll (checkP1Entry Din Dout cert) &&
  cert.bad2.checkAll (checkP2Entry Din cert)

theorem CosmoStepCert.check_of_parts {Din Dout : CompactDFA} {cert : CosmoStepCert}
    (hinit : cert.p0.contains (packCosmo0 0 0 0) = true)
    (hp0 : cert.p0.checkAll (checkP0Entry Din Dout cert) = true)
    (hp1 : cert.p1.checkAll (checkP1Entry Din Dout cert) = true)
    (hp2 : cert.bad2.checkAll (checkP2Entry Din cert) = true) :
    cert.check Din Dout = true := by
  simp [CosmoStepCert.check, hinit, hp0, hp1, hp2]

/-! ### Three-phase witness semantics and soundness proof -/

/-- One output-letter move in `R_split` with optional preceding mark (`◇`). -/
private def RsplitOptStep (qs y qs' : Nat) : Prop :=
  qs' < 21 ∧
    (splittingCompactDFA.stepNat qs y = qs' ∨
      (splittingCompactDFA.stepNat qs 4 < 21 ∧
        splittingCompactDFA.stepNat (splittingCompactDFA.stepNat qs 4) y = qs'))

/-- Multi-letter path in `R_split` with optional marks before each symbol. -/
private inductive RsplitOptPath : Nat → List Nat → Nat → Prop
  | nil (qs : Nat) (hqs : qs < 21) : RsplitOptPath qs [] qs
  | cons {qs y qs₁ qs₂ : Nat} {ys : List Nat} (hs : RsplitOptStep qs y qs₁)
      (hp : RsplitOptPath qs₁ ys qs₂) : RsplitOptPath qs (y :: ys) qs₂

private theorem rsplit_mark_props :
    splittingCompactDFA.stepNat 0 4 = 0 ∧
    (∀ q < 21, splittingCompactDFA.stepNat q 4 < 21 →
      splittingCompactDFA.stepNat (splittingCompactDFA.stepNat q 4) 4 =
        splittingCompactDFA.stepNat q 4 ∧
      splittingCompactDFA.isAccept q = true) := by
  refine ⟨rfl, fun q hq ↦ ?_⟩
  match q, hq with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
  | 5, _ => decide | 6, _ => decide | 7, _ => decide | 8, _ => decide | 9, _ => decide
  | 10, _ => decide | 11, _ => decide | 12, _ => decide | 13, _ => decide | 14, _ => decide
  | 15, _ => decide | 16, _ => decide | 17, _ => decide | 18, _ => decide | 19, _ => decide
  | 20, _ => decide | _ + 21, hq => omega

/-- Any `R_split` run on a marked word `z : List AugSym` starting from `qs < 21` yields an
`RsplitOptPath` along `(WithMark.strip z).map Sym.toFin.val`, up to an optional trailing mark. -/
private theorem rsplit_optPath_of_marked (z : List AugSym) :
    ∀ qs < 21,
      splittingCompactDFA.evalNat qs (z.map fun c ↦ c.toFin.val) < 21 →
      ∃ qmid < 21,
        RsplitOptPath qs ((WithMark.strip z).map fun a ↦ a.toFin.val) qmid ∧
        (splittingCompactDFA.evalNat qs (z.map fun c ↦ c.toFin.val) = qmid ∨
          splittingCompactDFA.evalNat qs (z.map fun c ↦ c.toFin.val) =
            splittingCompactDFA.stepNat qmid 4) := by
  induction z with
  | nil =>
    intro qs hqs _
    refine ⟨qs, hqs, RsplitOptPath.nil qs hqs, Or.inl ?_⟩
    exact splittingCompactDFA.evalNat_nil_of_lt hqs
  | cons x rest ih =>
    intro qs hqs hqend
    cases x with
    | sym a =>
      have ha : (AugSym.toFin (.sym a)).val = a.toFin.val := by cases a <;> rfl
      simp only [List.map_cons, CompactDFA.evalNat_cons, ha] at hqend ⊢
      set qs₁ := splittingCompactDFA.stepNat qs a.toFin.val
      have hqs₁ : qs₁ < 21 := by
        by_contra hnot
        have hdead := splittingCompactDFA.evalNat_dead (rest.map fun c ↦ c.toFin.val) (by decide)
        have hst : qs₁ = splittingCompactDFA.deadCode :=
          splittingCompactDFA.stepNat_eq_dead_of_not_lt hnot
        rw [hst, hdead] at hqend
        have : splittingCompactDFA.deadCode = 63 := rfl
        omega
      obtain ⟨qmid, hqmid, hpath, hend⟩ := ih qs₁ hqs₁ hqend
      refine ⟨qmid, hqmid, ?_, hend⟩
      simpa using RsplitOptPath.cons ⟨hqs₁, Or.inl rfl⟩ hpath
    | mark =>
      have hm : (AugSym.toFin .mark).val = 4 := rfl
      simp only [List.map_cons, CompactDFA.evalNat_cons, hm] at hqend ⊢
      set m := splittingCompactDFA.stepNat qs 4
      have hm21 : m < 21 := by
        by_contra hnot
        have hdead := splittingCompactDFA.evalNat_dead (rest.map fun c ↦ c.toFin.val) (by decide)
        have hst : m = splittingCompactDFA.deadCode :=
          splittingCompactDFA.stepNat_eq_dead_of_not_lt hnot
        rw [hst, hdead] at hqend
        have : splittingCompactDFA.deadCode = 63 := rfl
        omega
      obtain ⟨qmid, hqmid, hpath, hend⟩ := ih m hm21 hqend
      generalize hstrip_eq : (WithMark.strip rest).map (fun a ↦ a.toFin.val) = ls at hpath
      cases hpath with
      | nil _ _ =>
        refine ⟨qs, hqs, ?_, ?_⟩
        · simpa [hstrip_eq] using RsplitOptPath.nil qs hqs
        · rcases hend with h | h
          · exact Or.inr h
          · exact Or.inr (h.trans (rsplit_mark_props.2 qs hqs hm21).1)
      | @cons _ y0 qs1 _ _ hs htail =>
        refine ⟨qmid, hqmid, ?_, hend⟩
        have hs' : RsplitOptStep qs y0 qs1 := by
          rcases hs with ⟨h1, h2 | ⟨_, h3⟩⟩
          · exact ⟨h1, Or.inr ⟨hm21, h2⟩⟩
          · rw [(rsplit_mark_props.2 qs hqs hm21).1] at h3
            exact ⟨h1, Or.inr ⟨hm21, h3⟩⟩
        simpa [hstrip_eq] using RsplitOptPath.cons hs' htail

/-- Phase-2 witness: `rem` admits an `RsplitOptPath` from `qs` ending in an accepting state. -/
private def WitnessP2 (qs : Nat) (rem : List Nat) : Prop :=
  ∃ qf < 21, RsplitOptPath qs rem qf ∧ splittingCompactDFA.isAccept qf = true

/-- Phase-1 witness: `rem = y₁ ++ y₂` finishes an atom rejected by `Dout` and continues validly in
`R_split`. -/
private def WitnessP1 (Dout : CompactDFA) (qs qr qd : Nat) (rem : List Nat) : Prop :=
  ∃ y₁ y₂ : List Nat, rem = y₁ ++ y₂ ∧
    let qs' := splittingCompactDFA.evalNat qs y₁
    let qr' := atomCompactDFA.evalNat qr y₁
    let qd' := Dout.evalNat qd y₁
    qs' < 21 ∧ qr' < 26 ∧ atomCompactDFA.isAccept qr' = true ∧ Dout.isAccept qd' = false ∧
    ((y₂ = [] ∧ splittingCompactDFA.isAccept qs' = true) ∨
      (y₂ ≠ [] ∧ splittingCompactDFA.stepNat qs' 4 < 21 ∧
        WitnessP2 (splittingCompactDFA.stepNat qs' 4) y₂))

/-- Phase-0 witness: `rem = y₀ ++ (a :: y₁') ++ y₂` runs Phase 0 along `y₀`, cuts into Phase 1 at
letter `a`, and satisfies `WitnessP1`. -/
private def WitnessP0 (Dout : CompactDFA) (qs : Nat) (rem : List Nat) : Prop :=
  ∃ y₀ : List Nat, ∃ a : Nat, ∃ rest : List Nat, rem = y₀ ++ a :: rest ∧
    ∃ qs₀ < 21, RsplitOptPath qs y₀ qs₀ ∧
      let m := splittingCompactDFA.stepNat qs₀ 4
      let qs₁ := splittingCompactDFA.stepNat m a
      let qr₁ := atomCompactDFA.stepNat 0 a
      m < 21 ∧ qs₁ < 21 ∧ qr₁ < 26 ∧
      WitnessP1 Dout qs₁ qr₁ (Dout.stepNat 0 a) rest

private theorem checkP2Out_eof_sound {bad2 : Bucket4Set} {qi2 p2 qs : Nat} {out : List Nat}
    (hok : checkP2Out bad2 true qi2 p2 qs out = true) : ¬ WitnessP2 qs out := by
  induction out generalizing qs with
  | nil =>
    rintro ⟨qf, _, hpath, hacc⟩
    cases hpath
    simp [checkP2Out, hacc] at hok
  | cons y ys ih =>
    rintro ⟨qf, hqf, hpath, hacc⟩
    cases hpath with
    | cons hs htail =>
      unfold checkP2Out at hok
      dsimp only at hok
      obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
      rcases hs with ⟨hqs1, hst | ⟨hm, hst⟩⟩
      · subst hst
        simp only [hqs1, ↓reduceIte] at hok1
        exact ih hok1 ⟨qf, hqf, htail, hacc⟩
      · by_cases heq : splittingCompactDFA.stepNat (splittingCompactDFA.stepNat qs 4) y =
            splittingCompactDFA.stepNat qs y
        · rw [← hst, heq] at hqs1
          simp only [hqs1, ↓reduceIte] at hok1
          exact ih hok1 ⟨qf, hqf, by rwa [← hst, heq] at htail, hacc⟩
        · have hne : (splittingCompactDFA.stepNat (splittingCompactDFA.stepNat qs 4) y !=
              splittingCompactDFA.stepNat qs y) = true := by simp [heq]
          simp only [hm, ↓reduceIte, hst ▸ hqs1, hne, decide_true, Bool.and_self] at hok2
          exact ih (hst ▸ hok2) ⟨qf, hqf, htail, hacc⟩

private theorem checkP2Out_step_sound {bad2 : Bucket4Set} {qi2 p2 qs : Nat}
    {out rest : List Nat} (hok : checkP2Out bad2 false qi2 p2 qs out = true)
    (hw : WitnessP2 qs (out ++ rest)) :
    ∃ qs' < 21, bad2.contains (packCosmo0 qi2 p2 qs') = true ∧ WitnessP2 qs' rest := by
  induction out generalizing qs with
  | nil =>
    rcases hw with ⟨qf, hqf, hpath, hacc⟩
    have hqs : qs < 21 := by
      cases hpath with
      | nil _ h => exact h
      | @cons _ y0 _ _ _ hs _ =>
        by_contra hnot
        have h1 := splittingCompactDFA.stepNat_of_ge (by change ¬ qs < 21; exact hnot) y0
        have h4 := splittingCompactDFA.stepNat_of_ge (by change ¬ qs < 21; exact hnot) 4
        have hd : splittingCompactDFA.deadCode = 63 := rfl
        rcases hs with ⟨hlt, heq | ⟨hm, _⟩⟩
        · rw [h1, hd] at heq; omega
        · rw [h4, hd] at hm; omega
    exact ⟨qs, hqs, hok, qf, hqf, hpath, hacc⟩
  | cons y ys ih =>
    rcases hw with ⟨qf, hqf, hpath, hacc⟩
    cases hpath with
    | cons hs htail =>
      unfold checkP2Out at hok
      dsimp only at hok
      obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
      rcases hs with ⟨hqs1, hst | ⟨hm, hst⟩⟩
      · subst hst
        simp only [hqs1, ↓reduceIte] at hok1
        exact ih hok1 ⟨qf, hqf, htail, hacc⟩
      · by_cases heq : splittingCompactDFA.stepNat (splittingCompactDFA.stepNat qs 4) y =
            splittingCompactDFA.stepNat qs y
        · rw [← hst, heq] at hqs1
          simp only [hqs1, ↓reduceIte] at hok1
          exact ih hok1 ⟨qf, hqf, by rwa [← hst, heq] at htail, hacc⟩
        · have hne : (splittingCompactDFA.stepNat (splittingCompactDFA.stepNat qs 4) y !=
              splittingCompactDFA.stepNat qs y) = true := by simp [heq]
          simp only [hm, ↓reduceIte, hst ▸ hqs1, hne, decide_true, Bool.and_self] at hok2
          exact ih (hst ▸ hok2) ⟨qf, hqf, htail, hacc⟩

private theorem evalNat_norm_eq {D : CompactDFA} {q : Nat} (hq : q < D.numStates) :
    D.evalNat q [] = q :=
  D.evalNat_nil_of_lt hq

private theorem evalNat_step_cons {D : CompactDFA} {q y : Nat} {ys : List Nat} :
    D.evalNat q (y :: ys) = D.evalNat (D.stepNat q y) ys := rfl

private theorem checkP1Out_eof_sound {Dout : CompactDFA} {p1 bad2 : Bucket4Set}
    {qi2 p2 qs qr qd : Nat} {out : List Nat}
    (hdeadOut : Dout.numStates ≤ Dout.deadCode)
    (hqs : qs < 21) (hqr : qr < 26)
    (hok : checkP1Out Dout p1 bad2 true qi2 p2 qs qr qd out = true) :
    ¬ WitnessP1 Dout qs qr qd out := by
  induction out generalizing qs qr qd with
  | nil =>
    rintro ⟨y₁, y₂, hnil, hqs', hqr', haccr, hrejd, htail⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil.symm
    have hev_s : splittingCompactDFA.evalNat qs [] = qs := evalNat_norm_eq hqs
    have hev_r : atomCompactDFA.evalNat qr [] = qr := evalNat_norm_eq hqr
    have hev_d : Dout.isAccept (Dout.evalNat qd []) = Dout.isAccept qd :=
      Dout.isAccept_evalNat_nil hdeadOut qd
    rw [hev_r] at haccr
    rw [hev_s] at htail
    rw [hev_d] at hrejd
    rcases htail with ⟨_, haccs⟩ | ⟨hne, _⟩
    · simp [checkP1Out, haccs, haccr, hrejd] at hok
    · exact hne rfl
  | cons y ys ih =>
    rintro ⟨y₁, y₂, heq, hqs', hqr', haccr, hrejd, htail⟩
    unfold checkP1Out at hok
    dsimp only at hok
    obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
    cases y₁ with
    | nil =>
      have hy₂ : y₂ = y :: ys := by simpa using heq.symm
      subst hy₂
      have hev_s : splittingCompactDFA.evalNat qs [] = qs := evalNat_norm_eq hqs
      have hev_r : atomCompactDFA.evalNat qr [] = qr := evalNat_norm_eq hqr
      have hev_d : Dout.isAccept (Dout.evalNat qd []) = Dout.isAccept qd :=
        Dout.isAccept_evalNat_nil hdeadOut qd
      rw [hev_r] at haccr
      rw [hev_s] at htail
      rw [hev_d] at hrejd
      rcases htail with ⟨h0, _⟩ | ⟨_, hm, hw2⟩
      · cases h0
      · simp only [haccr, hrejd, Bool.not_false, Bool.and_self, ↓reduceIte, hm] at hok2
        exact checkP2Out_eof_sound hok2 hw2
    | cons y' y₁' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hqs1 : splittingCompactDFA.stepNat qs y < 21 := by
        by_contra hnot
        have hst : splittingCompactDFA.stepNat qs y = splittingCompactDFA.deadCode :=
          splittingCompactDFA.stepNat_eq_dead_of_not_lt hnot
        rw [evalNat_step_cons, hst, splittingCompactDFA.evalNat_dead _ (by decide)] at hqs'
        have : splittingCompactDFA.deadCode = 63 := rfl
        omega
      have hqr1 : atomCompactDFA.stepNat qr y < 26 := by
        by_contra hnot
        have hst : atomCompactDFA.stepNat qr y = atomCompactDFA.deadCode :=
          atomCompactDFA.stepNat_eq_dead_of_not_lt hnot
        rw [evalNat_step_cons, hst, atomCompactDFA.evalNat_dead _ (by decide)] at hqr'
        have : atomCompactDFA.deadCode = 31 := rfl
        omega
      simp only [hqs1, hqr1, decide_true, Bool.and_self, ↓reduceIte] at hok1
      exact ih hqs1 hqr1 hok1 ⟨y₁', y₂, rfl, hqs', hqr', haccr, hrejd, htail⟩

private theorem checkP1Out_step_sound {Dout : CompactDFA} {p1 bad2 : Bucket4Set}
    {qi2 p2 qs qr qd : Nat} {out rest : List Nat}
    (hdeadOut : Dout.numStates ≤ Dout.deadCode)
    (hnumOut : Dout.numStates ≤ 1023) (hdeadOut1024 : Dout.deadCode < 1024)
    (hqs : qs < 21) (hqr : qr < 26) (hqd : qd < 1024)
    (hok : checkP1Out Dout p1 bad2 false qi2 p2 qs qr qd out = true)
    (hw : WitnessP1 Dout qs qr qd (out ++ rest)) :
    (∃ qs' < 21, ∃ qr' < 26, ∃ qd' < 1024,
      p1.contains (packCosmo1 qi2 p2 qs' qr' qd') = true ∧ WitnessP1 Dout qs' qr' qd' rest) ∨
    (∃ qs' < 21, bad2.contains (packCosmo0 qi2 p2 qs') = true ∧ WitnessP2 qs' rest) := by
  induction out generalizing qs qr qd with
  | nil =>
    exact Or.inl ⟨qs, hqs, qr, hqr, qd, hqd, hok, hw⟩
  | cons y ys ih =>
    rcases hw with ⟨y₁, y₂, heq, hqs', hqr', haccr, hrejd, htail⟩
    unfold checkP1Out at hok
    dsimp only at hok
    obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
    cases y₁ with
    | nil =>
      have hy₂ : y₂ = y :: (ys ++ rest) := by simpa using heq.symm
      subst hy₂
      have hev_s : splittingCompactDFA.evalNat qs [] = qs := evalNat_norm_eq hqs
      have hev_r : atomCompactDFA.evalNat qr [] = qr := evalNat_norm_eq hqr
      have hev_d : Dout.isAccept (Dout.evalNat qd []) = Dout.isAccept qd :=
        Dout.isAccept_evalNat_nil hdeadOut qd
      rw [hev_r] at haccr
      rw [hev_s] at htail
      rw [hev_d] at hrejd
      rcases htail with ⟨h0, _⟩ | ⟨_, hm, hw2⟩
      · cases h0
      · simp only [haccr, hrejd, Bool.not_false, Bool.and_self, ↓reduceIte, hm] at hok2
        exact Or.inr (checkP2Out_step_sound hok2 hw2)
    | cons y' y₁' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, heq'⟩ := heq
      have hqs1 : splittingCompactDFA.stepNat qs y < 21 := by
        by_contra hnot
        have hst : splittingCompactDFA.stepNat qs y = splittingCompactDFA.deadCode :=
          splittingCompactDFA.stepNat_eq_dead_of_not_lt hnot
        rw [evalNat_step_cons, hst, splittingCompactDFA.evalNat_dead _ (by decide)] at hqs'
        have : splittingCompactDFA.deadCode = 63 := rfl
        omega
      have hqr1 : atomCompactDFA.stepNat qr y < 26 := by
        by_contra hnot
        have hst : atomCompactDFA.stepNat qr y = atomCompactDFA.deadCode :=
          atomCompactDFA.stepNat_eq_dead_of_not_lt hnot
        rw [evalNat_step_cons, hst, atomCompactDFA.evalNat_dead _ (by decide)] at hqr'
        have : atomCompactDFA.deadCode = 31 := rfl
        omega
      have hqd1 : Dout.stepNat qd y < 1024 := by
        rcases Dout.stepNat_lt_or_dead qd y with h | h <;> omega
      simp only [hqs1, hqr1, decide_true, Bool.and_self, ↓reduceIte] at hok1
      exact ih hqs1 hqr1 hqd1 hok1 ⟨y₁', y₂, heq', hqs', hqr', haccr, hrejd, htail⟩

private theorem checkP0Out_eof_sound {Dout : CompactDFA} {p0 p1 bad2 : Bucket4Set}
    {qi2 p2 qs : Nat} {out : List Nat}
    (hdeadOut : Dout.numStates ≤ Dout.deadCode)
    (hok : checkP0Out Dout p0 p1 bad2 true qi2 p2 qs out = true) :
    ¬ WitnessP0 Dout qs out := by
  induction out generalizing qs with
  | nil =>
    rintro ⟨y₀, a, rest, heq, _⟩
    have := congrArg List.length heq
    simp at this
  | cons y ys ih =>
    rintro ⟨y₀, a, rest, heq, qs₀, hqs₀, hpath, hm, hqs₁, hqr₁, hw1⟩
    unfold checkP0Out at hok
    dsimp only at hok
    obtain ⟨hok1, hok_m⟩ := (Bool.and_eq_true _ _).mp hok
    cases y₀ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      cases hpath
      simp only [hm, ↓reduceIte, Bool.and_eq_true] at hok_m
      obtain ⟨_, hok_p1⟩ := hok_m
      simp only [hqs₁, hqr₁, decide_true] at hok_p1
      exact checkP1Out_eof_sound hdeadOut hqs₁ hqr₁ hok_p1 hw1
    | cons y' y₀' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      cases hpath with
      | cons hs htail =>
        rcases hs with ⟨hqs_next, hst | ⟨hm0, hst⟩⟩
        · subst hst
          simp only [hqs_next, ↓reduceIte] at hok1
          exact ih hok1 ⟨y₀', a, rest, rfl, qs₀, hqs₀, htail, hm, hqs₁, hqr₁, hw1⟩
        · by_cases heq' : splittingCompactDFA.stepNat (splittingCompactDFA.stepNat qs 4) y =
              splittingCompactDFA.stepNat qs y
          · rw [← hst, heq'] at hqs_next
            simp only [hqs_next, ↓reduceIte] at hok1
            exact ih hok1 ⟨y₀', a, rest, rfl, qs₀, hqs₀,
              by rwa [← hst, heq'] at htail, hm, hqs₁, hqr₁, hw1⟩
          · have hne : (splittingCompactDFA.stepNat (splittingCompactDFA.stepNat qs 4) y !=
                splittingCompactDFA.stepNat qs y) = true := by simp [heq']
            simp only [hm0, ↓reduceIte, Bool.and_eq_true] at hok_m
            obtain ⟨hok2, _⟩ := hok_m
            simp only [hst ▸ hqs_next, hne, decide_true] at hok2
            exact ih (hst ▸ hok2) ⟨y₀', a, rest, rfl, qs₀, hqs₀, htail, hm, hqs₁, hqr₁, hw1⟩

private theorem checkP0Out_step_sound {Dout : CompactDFA} {p0 p1 bad2 : Bucket4Set}
    {qi2 p2 qs : Nat} {out rest : List Nat}
    (hdeadOut : Dout.numStates ≤ Dout.deadCode)
    (hnumOut : Dout.numStates ≤ 1023) (hdeadOut1024 : Dout.deadCode < 1024)
    (hqs : qs < 21)
    (hok : checkP0Out Dout p0 p1 bad2 false qi2 p2 qs out = true)
    (hw : WitnessP0 Dout qs (out ++ rest)) :
    (∃ qs' < 21, p0.contains (packCosmo0 qi2 p2 qs') = true ∧ WitnessP0 Dout qs' rest) ∨
    (∃ qs' < 21, ∃ qr' < 26, ∃ qd' < 1024,
      p1.contains (packCosmo1 qi2 p2 qs' qr' qd') = true ∧ WitnessP1 Dout qs' qr' qd' rest) ∨
    (∃ qs' < 21, bad2.contains (packCosmo0 qi2 p2 qs') = true ∧ WitnessP2 qs' rest) := by
  induction out generalizing qs with
  | nil =>
    exact Or.inl ⟨qs, hqs, hok, hw⟩
  | cons y ys ih =>
    rcases hw with ⟨y₀, a, rest', heq, qs₀, hqs₀, hpath, hm, hqs₁, hqr₁, hw1⟩
    unfold checkP0Out at hok
    dsimp only at hok
    obtain ⟨hok1, hok_m⟩ := (Bool.and_eq_true _ _).mp hok
    cases y₀ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      cases hpath
      simp only [hm, ↓reduceIte, Bool.and_eq_true] at hok_m
      obtain ⟨_, hok_p1⟩ := hok_m
      simp only [hqs₁, hqr₁, decide_true] at hok_p1
      have hqd1 : Dout.stepNat 0 y < 1024 := by
        rcases Dout.stepNat_lt_or_dead 0 y with h | h <;> omega
      rcases checkP1Out_step_sound hdeadOut hnumOut hdeadOut1024 hqs₁ hqr₁ hqd1 hok_p1 hw1 with
        h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    | cons y' y₀' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, heq'⟩ := heq
      cases hpath with
      | cons hs htail =>
        rcases hs with ⟨hqs_next, hst | ⟨hm0, hst⟩⟩
        · subst hst
          simp only [hqs_next, ↓reduceIte] at hok1
          exact ih hqs_next hok1 ⟨y₀', a, rest', heq', qs₀, hqs₀, htail, hm, hqs₁, hqr₁, hw1⟩
        · by_cases heq_t : splittingCompactDFA.stepNat (splittingCompactDFA.stepNat qs 4) y =
              splittingCompactDFA.stepNat qs y
          · rw [← hst, heq_t] at hqs_next
            simp only [hqs_next, ↓reduceIte] at hok1
            exact ih hqs_next hok1 ⟨y₀', a, rest', heq', qs₀, hqs₀,
              by rwa [← hst, heq_t] at htail, hm, hqs₁, hqr₁, hw1⟩
          · have hne : (splittingCompactDFA.stepNat (splittingCompactDFA.stepNat qs 4) y !=
                splittingCompactDFA.stepNat qs y) = true := by simp [heq_t]
            simp only [hm0, ↓reduceIte, Bool.and_eq_true] at hok_m
            obtain ⟨hok2, _⟩ := hok_m
            simp only [hst ▸ hqs_next, hne, decide_true] at hok2
            exact ih hqs_next (hst ▸ hok2)
              ⟨y₀', a, rest', heq', qs₀, hqs₀, htail, hm, hqs₁, hqr₁, hw1⟩

private theorem compactDFA_evalNat_singleton (D : CompactDFA) (hdead : D.numStates ≤ D.deadCode)
    (q c : Nat) : D.evalNat q [c] = D.stepNat q c :=
  D.evalNat_singleton hdead q c

private theorem witnessP0_of_isAtomicFactor (Dout : CompactDFA) (hDout_start : Dout.start = 0)
    (u v : List Sym) (hv_atf : IsAtomicFactor v (audioactive u))
    (hrejd : Dout.acceptsNat (v.map fun a ↦ a.toFin.val) = false) :
    WitnessP0 Dout 0 ((audioactive u).map fun a ↦ a.toFin.val) := by
  obtain ⟨hsf, hv_at⟩ := isAtomicFactor_iff.mp hv_atf
  obtain ⟨p, s, hsp⟩ := isSplittingFactor_iff.mp hsf
  have hv_ne : v ≠ [] := (isAtom_iff.mp hv_at).1
  have hy_eq : audioactive u = p ++ v ++ s := by
    simpa [List.append_assoc] using (splitsInto_iff.mp hsp).1
  have hy_day : audioactive u ∈ DayOne := audioactive_mem_dayOne u
  have hv_day : v ∈ DayOne := by
    rw [mem_dayOne_iff] at hy_day ⊢
    intro a hq
    exact hy_day a (hq.trans ⟨p, s, hy_eq.symm⟩)
  have hv_atom_acc : atomCompactDFA.acceptsNat (v.map fun a ↦ a.toFin.val) = true :=
    (atomCompactDFA_acceptsNat_iff v).mpr ⟨hv_day, hv_at⟩
  set p_m : List AugSym := WithMark.embed p
  set s_m : List AugSym := WithMark.embed s
  set z_m : List AugSym := p_m ++ [.mark] ++ WithMark.embed v ++ [.mark] ++ s_m
  have hz_strip : audioactive u = WithMark.strip z_m := by
    simp [z_m, p_m, s_m, WithMark.strip_append, WithMark.strip_embed, hy_eq, List.append_assoc]
  have hz_spl : IsSplitting z_m := by
    rw [isSplitting_iff, ← hz_strip]
    refine ⟨hy_day, ?_⟩
    have hsb : splitBlocks z_m = [p, v, s] := by
      rw [show z_m = p_m ++ [.mark] ++ (WithMark.embed v ++ [.mark] ++ s_m) by
          simp [z_m, List.append_assoc],
        splitBlocks_append_mark, splitBlocks_append_mark,
        splitBlocks_embed, splitBlocks_embed, splitBlocks_embed]
      rfl
    rw [hsb]
    exact hsp
  have hz_acc : splittingCompactDFA.acceptsNat (z_m.map fun c ↦ c.toFin.val) = true :=
    (isSplitting_iff_splittingCompactDFA z_m).mp hz_spl
  have hmap_embed : ∀ w : List Sym,
      (WithMark.embed w).map (fun c : AugSym ↦ c.toFin.val) = w.map (fun a ↦ a.toFin.val) := by
    intro w
    induction w with
    | nil => rfl
    | cons a r ih =>
      change (AugSym.toFin (.sym a)).val :: (WithMark.embed r).map (fun c : AugSym ↦ c.toFin.val) =
        a.toFin.val :: r.map (fun a ↦ a.toFin.val)
      rw [ih]; congr 1; cases a <;> rfl
  have hmark_val : (AugSym.toFin .mark).val = 4 := rfl
  set zp := p_m.map (fun c : AugSym ↦ c.toFin.val)
  set zv := v.map (fun a ↦ a.toFin.val)
  set zs := s_m.map (fun c : AugSym ↦ c.toFin.val)
  have hmap_z : z_m.map (fun c : AugSym ↦ c.toFin.val) = zp ++ [4] ++ zv ++ [4] ++ zs := by
    simp [z_m, zp, zv, zs, List.map_append, hmap_embed, hmark_val]
  rw [hmap_z, CompactDFA.acceptsNat_eq_isAccept] at hz_acc
  change splittingCompactDFA.isAccept (splittingCompactDFA.evalNat 0
    (zp ++ [4] ++ zv ++ [4] ++ zs)) = true at hz_acc
  have hdead_split : splittingCompactDFA.numStates ≤ splittingCompactDFA.deadCode := by decide
  have hdead_lt : ∀ q w, splittingCompactDFA.evalNat q w < 21 → q < 21 :=
    fun _ _ h ↦ splittingCompactDFA.lt_numStates_of_evalNat_lt hdead_split h
  have hqend21 : splittingCompactDFA.evalNat 0 (zp ++ [4] ++ zv ++ [4] ++ zs) < 21 :=
    splittingCompactDFA.lt_numStates_of_isAccept hz_acc
  set qp := splittingCompactDFA.evalNat 0 zp
  set qpm := splittingCompactDFA.stepNat qp 4
  set qpv := splittingCompactDFA.evalNat qpm zv
  set qpvm := splittingCompactDFA.stepNat qpv 4
  have hev_all : splittingCompactDFA.evalNat 0 (zp ++ [4] ++ zv ++ [4] ++ zs) =
      splittingCompactDFA.evalNat qpvm zs := by
    rw [splittingCompactDFA.evalNat_append 0 (zp ++ [4] ++ zv ++ [4]) zs hdead_split,
      splittingCompactDFA.evalNat_append 0 (zp ++ [4] ++ zv) [4] hdead_split,
      splittingCompactDFA.evalNat_append 0 (zp ++ [4]) zv hdead_split,
      splittingCompactDFA.evalNat_append 0 zp [4] hdead_split,
      compactDFA_evalNat_singleton splittingCompactDFA hdead_split,
      compactDFA_evalNat_singleton splittingCompactDFA hdead_split]
  rw [hev_all] at hz_acc hqend21
  have hqpvm21 : qpvm < 21 := hdead_lt qpvm zs hqend21
  have hqpv21 : qpv < 21 := by
    by_contra hge
    have := splittingCompactDFA.stepNat_of_ge (by change ¬ qpv < 21; exact hge) 4
    change qpvm = splittingCompactDFA.deadCode at this
    have : splittingCompactDFA.deadCode = 63 := rfl
    omega
  have hqpm21 : qpm < 21 := hdead_lt qpm zv hqpv21
  have hqp21 : qp < 21 := by
    by_contra hge
    have := splittingCompactDFA.stepNat_of_ge (by change ¬ qp < 21; exact hge) 4
    change qpm = splittingCompactDFA.deadCode at this
    have : splittingCompactDFA.deadCode = 63 := rfl
    omega
  obtain ⟨qs₀, hqs₀, hpath_p, hqp_eq⟩ := rsplit_optPath_of_marked p_m 0 (by omega) hqp21
  have hm_eq : splittingCompactDFA.stepNat qs₀ 4 = qpm := by
    rcases hqp_eq with h | h
    · exact congrArg (fun x ↦ splittingCompactDFA.stepNat x 4) h.symm
    · have h1 := congrArg (fun x ↦ splittingCompactDFA.stepNat x 4) h
      have h2 := (rsplit_mark_props.2 qs₀ hqs₀ (h ▸ hqp21)).1
      exact h2.symm.trans h1.symm
  obtain ⟨qf_s, hqf_s, hpath_s, hqs_end⟩ := rsplit_optPath_of_marked s_m qpvm hqpvm21 hqend21
  have hqf_s_acc : splittingCompactDFA.isAccept qf_s = true := by
    rcases hqs_end with h | h
    · rwa [← h]
    · exact (rsplit_mark_props.2 qf_s hqf_s (h ▸ hqend21)).2
  cases hv_cons : v with
  | nil => exact absurd hv_cons hv_ne
  | cons a₀ v_tail =>
    set y₀ := (WithMark.strip p_m).map (fun a ↦ a.toFin.val)
    set y₁' := v_tail.map (fun a ↦ a.toFin.val)
    set y₂ := (WithMark.strip s_m).map (fun a ↦ a.toFin.val)
    have hstrip_y : (audioactive u).map (fun a ↦ a.toFin.val) =
        y₀ ++ a₀.toFin.val :: (y₁' ++ y₂) := by
      rw [hz_strip]
      simp [z_m, y₀, y₁', y₂, hv_cons, WithMark.strip_append, WithMark.strip_embed,
        List.append_assoc]
    have hzv_eq : zv = a₀.toFin.val :: y₁' := by simp [zv, y₁', hv_cons]
    have hqs₁_21 : splittingCompactDFA.stepNat qpm a₀.toFin.val < 21 := by
      exact hdead_lt _ y₁' (by simpa [qpv, hzv_eq, CompactDFA.evalNat_cons] using hqpv21)
    have hqr_acc_v : atomCompactDFA.isAccept (atomCompactDFA.evalNat 0 (a₀.toFin.val :: y₁')) =
        true := by
      simpa [CompactDFA.acceptsNat_eq_isAccept, show atomCompactDFA.start = 0 from rfl, hzv_eq]
        using hv_atom_acc
    have hqr_end26 : atomCompactDFA.evalNat 0 (a₀.toFin.val :: y₁') < 26 :=
      atomCompactDFA.lt_numStates_of_isAccept hqr_acc_v
    have hdead_atom : atomCompactDFA.numStates ≤ atomCompactDFA.deadCode := by decide
    have hqr₁_26 : atomCompactDFA.stepNat 0 a₀.toFin.val < 26 := by
      by_contra hge
      have hst : atomCompactDFA.stepNat 0 a₀.toFin.val = atomCompactDFA.deadCode :=
        atomCompactDFA.stepNat_eq_dead_of_not_lt hge
      rw [evalNat_step_cons, hst, atomCompactDFA.evalNat_dead _ hdead_atom] at hqr_end26
      have : atomCompactDFA.deadCode = 31 := rfl
      omega
    have hqd_rej_v : Dout.isAccept (Dout.evalNat (Dout.stepNat 0 a₀.toFin.val) y₁') = false := by
      simpa [CompactDFA.acceptsNat_eq_isAccept, CompactDFA.evalNat_cons, hDout_start, hzv_eq]
        using hrejd
    rw [hstrip_y]
    refine ⟨y₀, a₀.toFin.val, y₁' ++ y₂, rfl, qs₀, hqs₀, hpath_p, hm_eq ▸ hqpm21,
      hm_eq ▸ hqs₁_21, hqr₁_26, y₁', y₂, rfl, ?_,
      by simpa [CompactDFA.evalNat_cons] using hqr_end26,
      by simpa [CompactDFA.evalNat_cons] using hqr_acc_v, hqd_rej_v, ?_⟩
    · simpa [hm_eq, qpv, hzv_eq, CompactDFA.evalNat_cons] using hqpv21
    · by_cases hy₂ : y₂ = []
      · left
        refine ⟨hy₂, ?_⟩
        have : splittingCompactDFA.evalNat (splittingCompactDFA.stepNat
            (splittingCompactDFA.stepNat qs₀ 4) a₀.toFin.val) y₁' = qpv := by
          simp [hm_eq, qpv, hzv_eq, CompactDFA.evalNat_cons]
        rw [this]
        exact (rsplit_mark_props.2 qpv hqpv21 hqpvm21).2
      · right
        have hqpv_eq : splittingCompactDFA.evalNat (splittingCompactDFA.stepNat
            (splittingCompactDFA.stepNat qs₀ 4) a₀.toFin.val) y₁' = qpv := by
          simp [hm_eq, qpv, hzv_eq, CompactDFA.evalNat_cons]
        rw [hqpv_eq]
        exact ⟨hy₂, hqpvm21, qf_s, hqf_s, hpath_s, hqf_s_acc⟩

/-- Soundness of `CosmoStepCert`: if `cert.check Din Dout = true`, then for every word
`u ∈ Din.accepts` with `u ∈ DayOne`, every atomic factor `v` of `audioactive u` is accepted by
`Dout`. -/
theorem CosmoStepCert.sound (Din Dout : CompactDFA) (cert : CosmoStepCert)
    (hcheck : cert.check Din Dout = true)
    (hDin_start : Din.start = 0) (hDin_num : Din.numStates ≤ 1023)
    (hDin_dead : Din.numStates ≤ Din.deadCode)
    (hDout_start : Dout.start = 0) (hDout_num : Dout.numStates ≤ 1023)
    (hDout_dead : Dout.numStates ≤ Dout.deadCode) (hDout_dead1024 : Dout.deadCode < 1024)
    (u v : List Sym)
    (hu : Din.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hu_day : u ∈ DayOne) (hv_atf : IsAtomicFactor v (audioactive u)) :
    Dout.acceptsNat (v.map fun a ↦ a.toFin.val) = true := by
  by_contra hnot_acc
  have hrejd : Dout.acceptsNat (v.map fun a ↦ a.toFin.val) = false := by
    cases h : Dout.acceptsNat (v.map fun a ↦ a.toFin.val) <;> simp_all
  simp only [CosmoStepCert.check, Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨hinit, hp0_all⟩, hp1_all⟩, hp2_all⟩ := hcheck
  have hw0_init := witnessP0_of_isAtomicFactor Dout hDout_start u v hv_atf hrejd
  have hmap_embed : ∀ w : List Sym,
      (WithMark.embed w).map (fun c : AugSym ↦ c.toFin.val) = w.map (fun a ↦ a.toFin.val) := by
    intro w
    induction w with
    | nil => rfl
    | cons a r ih =>
      change (AugSym.toFin (.sym a)).val :: (WithMark.embed r).map (fun c : AugSym ↦ c.toFin.val) =
        a.toFin.val :: r.map (fun a ↦ a.toFin.val)
      rw [ih]; congr 1; cases a <;> rfl
  -- Connect `(audioactive u).map toFin.val` to `runPend 0 (u.map toFin.val)`.
  have hpend := runPend_spec (WithMark.embed u)
  have hval_u : ValidPlus (WithMark.embed u) := by
    rw [validPlus_iff, WithMark.strip_embed, splitBlocks_embed]
    exact ⟨hu_day, by simp⟩
  have hout_u : (runPend 0 (u.map fun a ↦ a.toFin.val)).2 =
      (audioactive u).map fun a ↦ a.toFin.val := by
    have h2 := hpend.2 hval_u
    rw [hmap_embed] at h2
    have hap : audioactivePlus (WithMark.embed u) = WithMark.embed (audioactive u) :=
      audioactivePlus_embed u
    rw [hap, hmap_embed] at h2
    exact h2
  -- Walk `us = u.map toFin.val` by induction, deriving `False`.
  have hwalk : ∀ (us : List Nat), (∀ c ∈ us, c < 4) →
      ∀ qi < Din.numStates, ∀ p < 13,
        Din.isAccept (Din.evalNat qi us) = true →
        ((∃ qs < 21, cert.p0.contains (packCosmo0 qi p qs) = true ∧
            WitnessP0 Dout qs ((runPendSteps p us).2 ++ pendFlush (runPendSteps p us).1)) ∨
         (∃ qs < 21, ∃ qr < 26, ∃ qd < 1024,
            cert.p1.contains (packCosmo1 qi p qs qr qd) = true ∧
            WitnessP1 Dout qs qr qd ((runPendSteps p us).2 ++ pendFlush (runPendSteps p us).1)) ∨
         (∃ qs < 21, cert.bad2.contains (packCosmo0 qi p qs) = true ∧
            WitnessP2 qs ((runPendSteps p us).2 ++ pendFlush (runPendSteps p us).1))) →
        False := by
    intro us
    induction us with
    | nil =>
      intro _ qi hqi p hp hacc hst
      have hacc_qi : Din.isAccept qi = true := by
        rwa [Din.evalNat_nil_of_lt hqi] at hacc
      simp only [runPendSteps_nil, List.nil_append] at hst
      rcases hst with ⟨qs, hqs, hmem, hw0⟩ | ⟨qs, hqs, qr, hqr, qd, hqd, hmem, hw1⟩ |
        ⟨qs, hqs, hmem, hw2⟩
      · have hent := Bucket4Set.checkAll_contains hp0_all hmem (Nat.succ_ne_zero _)
        unfold checkP0Entry at hent; dsimp only at hent
        obtain ⟨u1, u2, u3⟩ := @unpack_packCosmo0 qi p qs (by omega) (by omega) (by omega)
        rw [u1, u2, u3, hacc_qi] at hent
        simp only [↓reduceIte, Bool.and_eq_true] at hent
        exact checkP0Out_eof_sound hDout_dead hent.1 hw0
      · have hent := Bucket4Set.checkAll_contains hp1_all hmem (Nat.succ_ne_zero _)
        unfold checkP1Entry at hent; dsimp only at hent
        obtain ⟨u1, u2, u3, u4, u5⟩ :=
          @unpack_packCosmo1 qi p qs qr qd (by omega) (by omega) (by omega) (by omega) hqd
        rw [u1, u2, u3, u4, u5, hacc_qi] at hent
        simp only [↓reduceIte, Bool.and_eq_true] at hent
        exact checkP1Out_eof_sound hDout_dead hqs hqr hent.1 hw1
      · have hent := Bucket4Set.checkAll_contains hp2_all hmem (Nat.succ_ne_zero _)
        unfold checkP2Entry at hent; dsimp only at hent
        obtain ⟨u1, u2, u3⟩ := @unpack_packCosmo0 qi p qs (by omega) (by omega) (by omega)
        rw [u1, u2, u3, hacc_qi] at hent
        simp only [↓reduceIte, Bool.and_eq_true] at hent
        exact checkP2Out_eof_sound hent.1 hw2
    | cons c cs ih =>
      intro hus qi hqi p hp hacc hst
      have hc : c < 4 := hus c (List.mem_cons_self ..)
      have hcs : ∀ x ∈ cs, x < 4 := fun x hx ↦ hus x (List.mem_cons_of_mem c hx)
      set qi2 := Din.stepNat qi c
      have hqi2 : qi2 < Din.numStates := by
        by_contra hge
        have hstep_d : qi2 = Din.deadCode := Din.stepNat_eq_dead_of_not_lt hge
        rw [CompactDFA.evalNat_cons] at hacc
        change Din.isAccept (Din.evalNat qi2 cs) = true at hacc
        rw [hstep_d, Din.evalNat_dead cs hDin_dead, Din.isAccept_dead hDin_dead] at hacc
        exact Bool.false_ne_true hacc
      set stp := pendStep p c
      simp only [runPendSteps_cons, List.append_assoc] at hst
      rcases hst with ⟨qs, hqs, hmem, hw0⟩ | ⟨qs, hqs, qr, hqr, qd, hqd, hmem, hw1⟩ |
        ⟨qs, hqs, hmem, hw2⟩
      · have hent := Bucket4Set.checkAll_contains hp0_all hmem (Nat.succ_ne_zero _)
        unfold checkP0Entry at hent; dsimp only at hent
        obtain ⟨u1, u2, u3⟩ := @unpack_packCosmo0 qi p qs (by omega) (by omega) (by omega)
        rw [u1, u2, u3] at hent
        simp only [Bool.and_eq_true] at hent
        have hsc := checkNat4_eq_true hent.2 c hc
        simp only [show Din.stepNat qi c = qi2 from rfl, hqi2, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hsc
        exact ih hcs qi2 hqi2 stp.1 hsc.1 hacc
          (checkP0Out_step_sound hDout_dead hDout_num hDout_dead1024 hqs hsc.2 hw0)
      · have hent := Bucket4Set.checkAll_contains hp1_all hmem (Nat.succ_ne_zero _)
        unfold checkP1Entry at hent; dsimp only at hent
        obtain ⟨u1, u2, u3, u4, u5⟩ :=
          @unpack_packCosmo1 qi p qs qr qd (by omega) (by omega) (by omega) (by omega) hqd
        rw [u1, u2, u3, u4, u5] at hent
        simp only [Bool.and_eq_true] at hent
        have hsc := checkNat4_eq_true hent.2 c hc
        simp only [show Din.stepNat qi c = qi2 from rfl, hqi2, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hsc
        exact ih hcs qi2 hqi2 stp.1 hsc.1 hacc
          (Or.inr (checkP1Out_step_sound hDout_dead hDout_num hDout_dead1024 hqs hqr hqd hsc.2
            hw1))
      · have hent := Bucket4Set.checkAll_contains hp2_all hmem (Nat.succ_ne_zero _)
        unfold checkP2Entry at hent; dsimp only at hent
        obtain ⟨u1, u2, u3⟩ := @unpack_packCosmo0 qi p qs (by omega) (by omega) (by omega)
        rw [u1, u2, u3] at hent
        simp only [Bool.and_eq_true] at hent
        have hsc := checkNat4_eq_true hent.2 c hc
        simp only [show Din.stepNat qi c = qi2 from rfl, hqi2, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hsc
        exact ih hcs qi2 hqi2 stp.1 hsc.1 hacc
          (Or.inr (Or.inr (checkP2Out_step_sound hsc.2 hw2)))
  have hDin_pos : 0 < Din.numStates := by
    by_contra h0
    have hge : ¬ Din.start < Din.numStates := by omega
    rw [CompactDFA.acceptsNat_eq_isAccept] at hu
    have hdead : Din.evalNat Din.start (u.map fun a ↦ a.toFin.val) = Din.deadCode :=
      Din.evalNat_of_ge hDin_dead hge _
    rw [hdead, Din.isAccept_dead hDin_dead] at hu
    exact Bool.false_ne_true hu
  rw [← hout_u] at hw0_init
  exact hwalk (u.map fun a ↦ a.toFin.val)
    (fun c hc ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact a.toFin.isLt)
    0 hDin_pos 0 (by omega)
    (by simpa [CompactDFA.acceptsNat_eq_isAccept, hDin_start] using hu)
    (Or.inl ⟨0, by omega, hinit, by simpa [runPend_snd] using hw0_init⟩)

end

end Papers.arxiv_2409_20341
