module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Count

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Wavelet Matrix Specification and 2D Range Decomposition (`arXiv:2403.09893`, §§2, 5)

This module gives the mathematical specification and correctness proofs for the Wavelet Matrix
underlying Sections 2 and 5 (`main.tex:218–232, 482–556`) of Zsuzsanna Lipták, Francesco Masillo,
and Gonzalo Navarro, *"BAT-LZ Out of Hell"* (`arXiv:2403.09893`):

* Stable MSB-first bit partitioning of a discrete `[0, n) × [0, 2^L)` grid `(j, S[j])`
  (`wmLevel`, `wmBits`, `wmZeros`, `wmRank0`, `wmRank1`).
* Exact single-level and full downward tracking (`wmStep`, `wmTrackDown`, `wmTrackDown_spec`),
  recovering both the bottom-level index `botPos` and the low-order bits of `S[j]`.
* Iterative 2D orthogonal range decomposition (`wmRangeDecomp`, `wmRangeDecomp_spec`) splitting
  `[x1, x2) × [y1, y2)` into at most `2 * L` canonical level-ranges with exact coverage.

## Main definitions

* `wmLevels`, `wmHalfBits`: canonical wavelet depth `L` (`n ≤ 2^L ≤ 2n`) and Four-Russians chunk
  width `h = max 1 (L / 2)`.
* `wmBit`, `wmLevel`, `wmBits`, `wmZeros`, `wmRank1`, `wmRank0`, `wmStep`, `wmTrackDown`,
  `wmMapRange0`, `wmMapRange1`, `WMRange`, `WMDecompState`, `wmDecompStep`, `wmRangeDecomp`,
  `WMRangeValid`.

## Main results

* `wmLevel_perm`, `wmLevel_getElem_wmStep`, `wmTrackDown_spec`: permutation, single-step, and
  full downward tracking exactness.
* `wmLevel_slice_mapRange0`, `wmLevel_slice_mapRange1`: exact slice filtering under `mapRange`.
* `wmRangeDecomp_spec`: exact 2D orthogonal range partition into `≤ 2 * L` canonical
  level-intervals.
-/

public section

namespace Papers.arxiv_2403_09893

/-! ## Level Depth and Bit-Packing Parameters -/

/-- Number of wavelet-matrix levels `L = max 1 (Nat.log 2 (n - 1) + 1)` so that `n ≤ 2^L ≤ 2n`
for every `n ≥ 1`. -/
@[expose] def wmLevels (n : ℕ) : ℕ := max 1 (Nat.log 2 (n - 1) + 1)

/-- Half-width `h = max 1 (L / 2)` for the Four-Russians popcount lookup table of size `2^h`. -/
@[expose] def wmHalfBits (L : ℕ) : ℕ := max 1 (L / 2)

/-- `wmLevels n` is always positive. -/
theorem wmLevels_pos (n : ℕ) : 0 < wmLevels n := by
  unfold wmLevels; omega

/-- Every `n` is bounded above by `2 ^ wmLevels n`. -/
theorem le_two_pow_wmLevels (n : ℕ) : n ≤ 2 ^ wmLevels n := by
  rcases n with _ | _ | n
  · simp [wmLevels]
  · simp [wmLevels]
  · unfold wmLevels
    simp only [Nat.add_sub_cancel]
    have hmax : max 1 (Nat.log 2 (n + 1) + 1) = Nat.log 2 (n + 1) + 1 := by omega
    rw [hmax]
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n + 1)
    omega

/-- For `0 < n`, `2 ^ wmLevels n ≤ 2 * n`. -/
theorem two_pow_wmLevels_le {n : ℕ} (hn : 0 < n) : 2 ^ wmLevels n ≤ 2 * n := by
  rcases n with _ | _ | n
  · omega
  · simp [wmLevels]
  · unfold wmLevels
    simp only [Nat.add_sub_cancel]
    have hmax : max 1 (Nat.log 2 (n + 1) + 1) = Nat.log 2 (n + 1) + 1 := by omega
    rw [hmax, Nat.pow_succ]
    have hle := Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
    omega

/-- Logarithmic upper bound `wmLevels n ≤ Nat.log 2 n + 1`. -/
theorem wmLevels_le_log_add_one (n : ℕ) : wmLevels n ≤ Nat.log 2 n + 1 := by
  unfold wmLevels
  have hmono : Nat.log 2 (n - 1) ≤ Nat.log 2 n := Nat.log_mono_right (Nat.sub_le n 1)
  omega

/-- `wmHalfBits L` is always positive. -/
theorem wmHalfBits_pos (L : ℕ) : 0 < wmHalfBits L := by
  unfold wmHalfBits; omega

/-- Every `L`-bit chunk fits in two `h`-bit chunks plus at most one top bit. -/
theorem wmLevels_le_two_mul_half_add_one (L : ℕ) : L ≤ 2 * wmHalfBits L + 1 := by
  unfold wmHalfBits; omega

/-- For `0 < n`, the Four-Russians popcount table size satisfies
`2 ^ wmHalfBits (wmLevels n) ≤ 2 * n`. -/
theorem two_pow_wmHalfBits_le {n : ℕ} (hn : 0 < n) :
    2 ^ wmHalfBits (wmLevels n) ≤ 2 * n := by
  have h1 : wmHalfBits (wmLevels n) ≤ wmLevels n := by
    unfold wmHalfBits
    have := wmLevels_pos n
    omega
  exact (Nat.pow_le_pow_right (by decide) h1).trans (two_pow_wmLevels_le hn)

/-! ## Wavelet Matrix Specification (§2, `main.tex:221–228`) -/

/-- The `l`-th most significant bit of `y` in an `L`-bit representation (`0 ≤ l < L`). -/
@[expose] def wmBit (L l y : ℕ) : Bool := y.testBit (L - 1 - l)

/-- Helper expressing `wmBit` via Euclidean division: `wmBit L l y = ((y / 2^(L-1-l)) % 2 == 1)`. -/
theorem wmBit_eq_div_mod (L l y : ℕ) :
    wmBit L l y = decide (y / 2 ^ (L - 1 - l) % 2 = 1) := by
  rw [wmBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : y / 2 ^ (L - 1 - l) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : y / 2 ^ (L - 1 - l) % 2 with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; rfl

/-- Sequence of `(column, value)` pairs at level `l` of the Wavelet Matrix of `S`
(`0 ≤ l ≤ L`). Level `0` is `[(0, S[0]), ..., (n-1, S[n-1])]`, and level `l + 1` stably
partitions level `l` by `wmBit L l y` (`0`-bits before `1`-bits). -/
@[expose] def wmLevel (L : ℕ) (S : List ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => (List.range S.length).zip S
  | l + 1 =>
    let prev := wmLevel L S l
    prev.filter (fun p => !wmBit L l p.2) ++ prev.filter (fun p => wmBit L l p.2)

/-- Bitvector `B_l` at level `l` (`0 ≤ l < L`). -/
@[expose] def wmBits (L : ℕ) (S : List ℕ) (l : ℕ) : List Bool :=
  (wmLevel L S l).map (fun p => wmBit L l p.2)

/-- Number of zeros `z_l = rank_0(B_l, n)` at level `l`. -/
@[expose] def wmZeros (L : ℕ) (S : List ℕ) (l : ℕ) : ℕ :=
  (wmBits L S l).count false

/-- `rank_1(B_l, pos)`: number of `1`-bits in `B_l[0..pos-1]`. -/
@[expose] def wmRank1 (L : ℕ) (S : List ℕ) (l pos : ℕ) : ℕ :=
  ((wmBits L S l).take pos).count true

/-- `rank_0(B_l, pos)`: number of `0`-bits in `B_l[0..pos-1]`. -/
@[expose] def wmRank0 (L : ℕ) (S : List ℕ) (l pos : ℕ) : ℕ :=
  ((wmBits L S l).take pos).count false

/-- One downward step in the Wavelet Matrix from `(l, pos)` to level `l + 1`. -/
@[expose] def wmStep (L : ℕ) (S : List ℕ) (l pos : ℕ) : ℕ :=
  if (wmBits L S l).getD pos false then
    wmZeros L S l + wmRank1 L S l pos
  else
    wmRank0 L S l pos

/-- Track position `pos` from level `l` down to level `L`, returning `(botPos, lowBits)` where
`botPos` is the index at level `L` and `lowBits` is the integer formed by the `L - l` bits read
along the path (`main.tex:223, 503–505`). -/
@[expose] def wmTrackDown (L : ℕ) (S : List ℕ) (l pos : ℕ) : ℕ × ℕ :=
  go l pos 0 (L - l)
where
  /-- Helper running `rem` levels from level `curL`, position `curPos`, accumulated `acc`. -/
  go (curL curPos acc : ℕ) : ℕ → ℕ × ℕ
    | 0 => (curPos, acc)
    | rem + 1 =>
      let b := (wmBits L S curL).getD curPos false
      let nxt := if b then wmZeros L S curL + wmRank1 L S curL curPos
                 else wmRank0 L S curL curPos
      go (curL + 1) nxt (acc * 2 + b.toNat) rem

/-- Map range `[sp, ep)` at level `l` to the `0`-bit subrange at level `l + 1`. -/
@[expose] def wmMapRange0 (L : ℕ) (S : List ℕ) (l sp ep : ℕ) : ℕ × ℕ :=
  (wmRank0 L S l sp, wmRank0 L S l ep)

/-- Map range `[sp, ep)` at level `l` to the `1`-bit subrange at level `l + 1`. -/
@[expose] def wmMapRange1 (L : ℕ) (S : List ℕ) (l sp ep : ℕ) : ℕ × ℕ :=
  (wmZeros L S l + wmRank1 L S l sp, wmZeros L S l + wmRank1 L S l ep)

/-! ### Fundamental Wavelet Matrix Lemmas -/

private theorem perm_filter_not_append_filter {β : Type*} (p : β → Bool) (xs : List β) :
    (xs.filter (fun x => !p x) ++ xs.filter p).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hpx : p x
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact ih.cons x
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (List.perm_middle.trans (ih.cons x))

/-- Every level `l` of the Wavelet Matrix is a permutation of level `0`. -/
theorem wmLevel_perm (L : ℕ) (S : List ℕ) (l : ℕ) :
    (wmLevel L S l).Perm (wmLevel L S 0) := by
  induction l with
  | zero => exact List.Perm.refl _
  | succ l ih => exact (perm_filter_not_append_filter _ _).trans ih

/-- Every level `l` has length `S.length`. -/
@[simp] theorem length_wmLevel (L : ℕ) (S : List ℕ) (l : ℕ) :
    (wmLevel L S l).length = S.length := by
  rw [(wmLevel_perm L S l).length_eq, wmLevel, List.length_zip, List.length_range, Nat.min_self]

/-- Every level bitvector `wmBits L S l` has length `S.length`. -/
@[simp] theorem length_wmBits (L : ℕ) (S : List ℕ) (l : ℕ) :
    (wmBits L S l).length = S.length := by
  simp [wmBits]

/-- `wmRank0` and `wmRank1` partition `pos` whenever `pos ≤ S.length`. -/
theorem wmRank0_add_wmRank1 (L : ℕ) (S : List ℕ) (l pos : ℕ) (hpos : pos ≤ S.length) :
    wmRank0 L S l pos + wmRank1 L S l pos = pos := by
  unfold wmRank0 wmRank1
  have hlen : ((wmBits L S l).take pos).length = pos := by simp; omega
  have hsum : ∀ (bs : List Bool), bs.count false + bs.count true = bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp <;> omega
  rw [hsum, hlen]

/-- `wmRank0` is bounded above by the total zero count `wmZeros`. -/
theorem wmRank0_le_wmZeros (L : ℕ) (S : List ℕ) (l pos : ℕ) :
    wmRank0 L S l pos ≤ wmZeros L S l := by
  unfold wmRank0 wmZeros
  have h := congrArg (List.count false) (List.take_append_drop pos (wmBits L S l))
  rw [List.count_append] at h
  omega

/-- `wmRank1` is monotone in `pos`. -/
theorem wmRank1_mono (L : ℕ) (S : List ℕ) (l : ℕ) {a b : ℕ} (hab : a ≤ b) :
    wmRank1 L S l a ≤ wmRank1 L S l b := by
  unfold wmRank1
  have hpre : (wmBits L S l).take a <+: (wmBits L S l).take b := by
    have h1 : (wmBits L S l).take a = ((wmBits L S l).take b).take a := by
      rw [List.take_take, Nat.min_eq_left hab]
    rw [h1]
    exact List.take_prefix _ _
  obtain ⟨rest, hrest⟩ := hpre
  rw [← hrest, List.count_append]
  omega

/-- `wmRank0` is monotone in `pos`. -/
theorem wmRank0_mono (L : ℕ) (S : List ℕ) (l : ℕ) {a b : ℕ} (hab : a ≤ b) :
    wmRank0 L S l a ≤ wmRank0 L S l b := by
  unfold wmRank0
  have hpre : (wmBits L S l).take a <+: (wmBits L S l).take b := by
    have h1 : (wmBits L S l).take a = ((wmBits L S l).take b).take a := by
      rw [List.take_take, Nat.min_eq_left hab]
    rw [h1]
    exact List.take_prefix _ _
  obtain ⟨rest, hrest⟩ := hpre
  rw [← hrest, List.count_append]
  omega

/-- `wmZeros + wmRank1` never exceeds `S.length`. -/
theorem wmZeros_add_wmRank1_le (L : ℕ) (S : List ℕ) (l pos : ℕ) :
    wmZeros L S l + wmRank1 L S l pos ≤ S.length := by
  have h1 : wmRank1 L S l pos ≤ (wmBits L S l).count true := by
    unfold wmRank1
    have h := congrArg (List.count true) (List.take_append_drop pos (wmBits L S l))
    rw [List.count_append] at h; omega
  have hsum : (wmBits L S l).count false + (wmBits L S l).count true = S.length := by
    have hs : ∀ (bs : List Bool), bs.count false + bs.count true = bs.length := by
      intro bs; induction bs with
      | nil => rfl
      | cons b bs ih => cases b <;> simp <;> omega
    rw [hs, length_wmBits]
  unfold wmZeros
  omega

private theorem count_map_eq_length_filter {β : Type*} (f : β → Bool) (b : Bool) (xs : List β) :
    (xs.map f).count b = (xs.filter (fun x => f x == b)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
    cases f x <;> cases b <;> simp

private theorem filter_getElem_of_pred {β : Type*} (p : β → Bool) (xs : List β)
    {pos : ℕ} (hpos : pos < xs.length) (hp : p xs[pos] = true) :
    have hlt : ((xs.take pos).filter p).length < (xs.filter p).length := by
      have hsplit : xs = xs.take pos ++ xs[pos] :: xs.drop (pos + 1) := by
        rw [← List.drop_eq_getElem_cons hpos, List.take_append_drop]
      conv_rhs => rw [hsplit, List.filter_append, List.filter_cons, hp]
      simp
    (xs.filter p)[((xs.take pos).filter p).length]'hlt = xs[pos] := by
  intro hlt
  have hsplit : xs = xs.take pos ++ xs[pos] :: xs.drop (pos + 1) := by
    rw [← List.drop_eq_getElem_cons hpos, List.take_append_drop]
  have hf : xs.filter p = (xs.take pos).filter p ++ xs[pos] :: (xs.drop (pos + 1)).filter p := by
    conv_lhs => rw [hsplit, List.filter_append, List.filter_cons, hp]
    simp
  simp only [hf, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

private theorem wmRank0_eq_filter_len (L : ℕ) (S : List ℕ) (l pos : ℕ) :
    wmRank0 L S l pos = ((wmLevel L S l).take pos |>.filter (fun p => !wmBit L l p.2)).length := by
  unfold wmRank0 wmBits
  rw [← List.map_take, count_map_eq_length_filter]
  exact congrArg List.length (List.filter_congr (fun x _ => by cases wmBit L l x.2 <;> rfl))

private theorem wmRank1_eq_filter_len (L : ℕ) (S : List ℕ) (l pos : ℕ) :
    wmRank1 L S l pos = ((wmLevel L S l).take pos |>.filter (fun p => wmBit L l p.2)).length := by
  unfold wmRank1 wmBits
  rw [← List.map_take, count_map_eq_length_filter]
  exact congrArg List.length (List.filter_congr (fun x _ => by cases wmBit L l x.2 <;> rfl))

private theorem wmZeros_eq_filter_len (L : ℕ) (S : List ℕ) (l : ℕ) :
    wmZeros L S l = ((wmLevel L S l).filter (fun p => !wmBit L l p.2)).length := by
  unfold wmZeros wmBits
  rw [count_map_eq_length_filter]
  exact congrArg List.length (List.filter_congr (fun x _ => by cases wmBit L l x.2 <;> rfl))

/-- `wmStep` maps any valid position `pos < S.length` to a valid position `< S.length`. -/
theorem wmStep_lt (L : ℕ) (S : List ℕ) (l : ℕ) {pos : ℕ} (hpos : pos < S.length) :
    wmStep L S l pos < S.length := by
  unfold wmStep
  have hpos_lvl : pos < (wmLevel L S l).length := by rw [length_wmLevel]; exact hpos
  have hget_bit : (wmBits L S l).getD pos false = wmBit L l (wmLevel L S l)[pos].2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_wmBits]; exact hpos),
      Option.getD_some]
    simp only [wmBits, List.getElem_map]
  rw [hget_bit]
  cases hb : wmBit L l (wmLevel L S l)[pos].2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wmRank0_eq_filter_len]
    have hsplit : wmLevel L S l = (wmLevel L S l).take pos ++
        (wmLevel L S l)[pos] :: (wmLevel L S l).drop (pos + 1) := by
      rw [← List.drop_eq_getElem_cons hpos_lvl, List.take_append_drop]
    have hlt1 : (((wmLevel L S l).take pos).filter (fun p => !wmBit L l p.2)).length <
        ((wmLevel L S l).filter (fun p => !wmBit L l p.2)).length := by
      conv_rhs => rw [hsplit, List.filter_append, List.filter_cons, hb]
      simp
    have hle2 : ((wmLevel L S l).filter (fun p => !wmBit L l p.2)).length ≤ S.length := by
      rw [← length_wmLevel L S l]; exact List.length_filter_le _ _
    omega
  · simp only [↓reduceIte]
    rw [wmZeros_eq_filter_len, wmRank1_eq_filter_len]
    have hsplit : wmLevel L S l = (wmLevel L S l).take pos ++
        (wmLevel L S l)[pos] :: (wmLevel L S l).drop (pos + 1) := by
      rw [← List.drop_eq_getElem_cons hpos_lvl, List.take_append_drop]
    have hlt1 : (((wmLevel L S l).take pos).filter (fun p => wmBit L l p.2)).length <
        ((wmLevel L S l).filter (fun p => wmBit L l p.2)).length := by
      conv_rhs => rw [hsplit, List.filter_append, List.filter_cons, hb]
      simp
    have htot : ((wmLevel L S l).filter (fun p => !wmBit L l p.2)).length +
        ((wmLevel L S l).filter (fun p => wmBit L l p.2)).length = S.length := by
      rw [← List.length_append, ← wmLevel, length_wmLevel]
    omega

/-- **Single-level Wavelet Matrix tracking (`main.tex:223`):** stepping from `(l, pos)` to
`(l + 1, wmStep L S l pos)` lands on the exact same `(col, y)` grid point. -/
theorem wmLevel_getElem_wmStep (L : ℕ) (S : List ℕ) (l : ℕ) {pos : ℕ} (hpos : pos < S.length) :
    (wmLevel L S (l + 1))[wmStep L S l pos]'(by rw [length_wmLevel]; exact wmStep_lt L S l hpos) =
      (wmLevel L S l)[pos]'(by rw [length_wmLevel]; exact hpos) := by
  have hpos_lvl : pos < (wmLevel L S l).length := by rw [length_wmLevel]; exact hpos
  have hget_bit : (wmBits L S l).getD pos false = wmBit L l (wmLevel L S l)[pos].2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_wmBits]; exact hpos),
      Option.getD_some]
    simp only [wmBits, List.getElem_map]
  by_cases hb : wmBit L l (wmLevel L S l)[pos].2 = true
  · have hstep : wmStep L S l pos = wmZeros L S l + wmRank1 L S l pos := by
      rw [wmStep, hget_bit, hb]; rfl
    have hlt : wmZeros L S l + wmRank1 L S l pos < (wmLevel L S (l + 1)).length := by
      rw [← hstep, length_wmLevel]; exact wmStep_lt L S l hpos
    have hidx : (wmLevel L S (l + 1))[wmStep L S l pos]'(by
        rw [length_wmLevel]; exact wmStep_lt L S l hpos) =
        (wmLevel L S (l + 1))[wmZeros L S l + wmRank1 L S l pos]'hlt := by
      congr 1
    rw [hidx]
    simp only [wmLevel, wmZeros_eq_filter_len, wmRank1_eq_filter_len]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact filter_getElem_of_pred (fun p => wmBit L l p.2) (wmLevel L S l) hpos_lvl hb
  · have hbf : wmBit L l (wmLevel L S l)[pos].2 = false := Bool.eq_false_iff.mpr hb
    have hstep : wmStep L S l pos = wmRank0 L S l pos := by
      rw [wmStep, hget_bit, hbf]; rfl
    have hlt : wmRank0 L S l pos < (wmLevel L S (l + 1)).length := by
      rw [← hstep, length_wmLevel]; exact wmStep_lt L S l hpos
    have hidx : (wmLevel L S (l + 1))[wmStep L S l pos]'(by
        rw [length_wmLevel]; exact wmStep_lt L S l hpos) =
        (wmLevel L S (l + 1))[wmRank0 L S l pos]'hlt := by
      congr 1
    rw [hidx]
    simp only [wmLevel, wmRank0_eq_filter_len]
    have hsplit : wmLevel L S l = (wmLevel L S l).take pos ++
        (wmLevel L S l)[pos] :: (wmLevel L S l).drop (pos + 1) := by
      rw [← List.drop_eq_getElem_cons hpos_lvl, List.take_append_drop]
    have hlt1 : (((wmLevel L S l).take pos).filter (fun p => !wmBit L l p.2)).length <
        ((wmLevel L S l).filter (fun p => !wmBit L l p.2)).length := by
      conv_rhs => rw [hsplit, List.filter_append, List.filter_cons, hbf]
      simp
    rw [List.getElem_append_left hlt1]
    exact filter_getElem_of_pred (fun p => !wmBit L l p.2) (wmLevel L S l) hpos_lvl (by simp [hbf])

private theorem mod_two_pow_succ_step (y k : ℕ) :
    y % 2 ^ (k + 1) = (y.testBit k).toNat * 2 ^ k + y % 2 ^ k := by
  have hmod2 : (y / 2 ^ k) % 2 = (y.testBit k).toNat := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hlt := Nat.mod_lt (y / 2 ^ k) (by decide : 0 < 2)
    cases h : y / 2 ^ k % 2 with
    | zero => rfl
    | succ m =>
      have hm : m = 0 := by omega
      subst hm; rfl
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdm1 := Nat.div_add_mod y (2 ^ k)
  have hdm2 := Nat.div_add_mod (y / 2 ^ k) 2
  have hlt1 := Nat.mod_lt y hpow_pos
  have hlt2 := Nat.mod_lt (y / 2 ^ k) (by decide : 0 < 2)
  have hdecomp : y = 2 ^ (k + 1) * ((y / 2 ^ k) / 2) + ((y / 2 ^ k % 2) * 2 ^ k + y % 2 ^ k) := by
    rw [Nat.pow_succ]
    calc y = 2 ^ k * (y / 2 ^ k) + y % 2 ^ k := hdm1.symm
      _ = 2 ^ k * (2 * (y / 2 ^ k / 2) + y / 2 ^ k % 2) + y % 2 ^ k := by rw [hdm2]
      _ = 2 ^ k * 2 * (y / 2 ^ k / 2) + (y / 2 ^ k % 2 * 2 ^ k + y % 2 ^ k) := by ring
  have hrem_lt : (y / 2 ^ k % 2) * 2 ^ k + y % 2 ^ k < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have hle : (y / 2 ^ k % 2) * 2 ^ k ≤ 1 * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) (by omega)
    rw [Nat.one_mul] at hle
    omega
  have hmod : y % 2 ^ (k + 1) = (y / 2 ^ k % 2) * 2 ^ k + y % 2 ^ k := by
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod, hmod2]

/-- **Wavelet Matrix downward tracking & value retrieval (`main.tex:223, 503–505`):**
tracking `(l, pos)` to the bottom level `L` returns `(botPos, lowBits)` with `botPos < S.length`,
`(wmLevel L S L)[botPos] = (wmLevel L S l)[pos]`, and
`lowBits = (wmLevel L S l)[pos].2 % 2 ^ (L - l)`. In particular, from `l = 0` with `S[pos] < 2^L`,
`lowBits = S[pos]`. -/
theorem wmTrackDown_spec (L : ℕ) (S : List ℕ) {l pos : ℕ} (hl : l ≤ L) (hpos : pos < S.length) :
    ∃ hbot : (wmTrackDown L S l pos).1 < S.length,
      (wmLevel L S L)[(wmTrackDown L S l pos).1]'(by rw [length_wmLevel]; exact hbot) =
        (wmLevel L S l)[pos]'(by rw [length_wmLevel]; exact hpos) ∧
      (wmTrackDown L S l pos).2 =
        ((wmLevel L S l)[pos]'(by rw [length_wmLevel]; exact hpos)).2 % 2 ^ (L - l) := by
  have hgo : ∀ (rem curL curPos acc : ℕ), curL + rem = L → (hcp : curPos < S.length) →
      ∃ hbot : (wmTrackDown.go L S curL curPos acc rem).1 < S.length,
        (wmLevel L S L)[(wmTrackDown.go L S curL curPos acc rem).1]'(by
            rw [length_wmLevel]; exact hbot) =
          (wmLevel L S curL)[curPos]'(by rw [length_wmLevel]; exact hcp) ∧
        (wmTrackDown.go L S curL curPos acc rem).2 =
          acc * 2 ^ rem +
            ((wmLevel L S curL)[curPos]'(by rw [length_wmLevel]; exact hcp)).2 %
              2 ^ rem := by
    intro rem
    induction rem with
    | zero =>
      intro curL curPos acc hL hcp
      have hcur : curL = L := by omega
      subst hcur
      exact ⟨hcp, rfl, by simp [wmTrackDown.go, Nat.mod_one]⟩
    | succ rem ih =>
      intro curL curPos acc hL hcp
      simp only [wmTrackDown.go]
      set b := (wmBits L S curL).getD curPos false
      set nxt := if b then wmZeros L S curL + wmRank1 L S curL curPos
                 else wmRank0 L S curL curPos
      have hnxt_eq : nxt = wmStep L S curL curPos := rfl
      have hnxt_lt : nxt < S.length := hnxt_eq ▸ wmStep_lt L S curL hcp
      obtain ⟨hbot, hget, hval⟩ := ih (curL + 1) nxt (acc * 2 + b.toNat) (by omega) hnxt_lt
      have hstep_get : (wmLevel L S (curL + 1))[nxt]'(by rw [length_wmLevel]; exact hnxt_lt) =
          (wmLevel L S curL)[curPos]'(by rw [length_wmLevel]; exact hcp) := by
        simpa only [hnxt_eq] using wmLevel_getElem_wmStep L S curL hcp
      have hb_eq : b = ((wmLevel L S curL)[curPos]'(by rw [length_wmLevel]; exact hcp)).2.testBit
          rem := by
        have hpos_bits : curPos < (wmBits L S curL).length := by rw [length_wmBits]; exact hcp
        have h1 : b = (wmBits L S curL)[curPos]'hpos_bits := by
          simp only [b, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos_bits,
            Option.getD_some]
        rw [h1]
        simp only [wmBits, List.getElem_map, wmBit]
        congr 1; omega
      refine ⟨hbot, hget.trans hstep_get, ?_⟩
      rw [hval, hstep_get, hb_eq]
      have hmod := mod_two_pow_succ_step
        ((wmLevel L S curL)[curPos]'(by rw [length_wmLevel]; exact hcp)).2 rem
      rw [hmod, Nat.pow_succ]
      ring
  obtain ⟨hbot, hget, hval⟩ := hgo (L - l) l pos 0 (by omega) hpos
  exact ⟨hbot, hget, by simpa [wmTrackDown] using hval⟩

/-! ### Exact Range Mapping and Iterative 2D Range Decomposition -/

private theorem filter_slice_eq {β : Type*} (p : β → Bool) (xs : List β) {sp ep : ℕ}
    (hsp : sp ≤ ep) :
    ((xs.filter p).drop ((xs.take sp).filter p).length).take
        (((xs.take ep).filter p).length - ((xs.take sp).filter p).length) =
      ((xs.drop sp).take (ep - sp)).filter p := by
  have htake_ep : xs.take ep = xs.take sp ++ (xs.drop sp).take (ep - sp) := by
    rw [← List.take_append_drop sp (xs.take ep), List.take_take, Nat.min_eq_left hsp,
      List.drop_take]
  have h1 : xs = xs.take sp ++ ((xs.drop sp).take (ep - sp) ++ xs.drop ep) := by
    rw [← List.append_assoc, ← htake_ep, List.take_append_drop]
  have hlen_sub : ((xs.take ep).filter p).length - ((xs.take sp).filter p).length =
      (((xs.drop sp).take (ep - sp)).filter p).length := by
    rw [htake_ep, List.filter_append, List.length_append, Nat.add_sub_cancel_left]
  have hfilt : xs.filter p = (xs.take sp).filter p ++
      (((xs.drop sp).take (ep - sp)).filter p ++ (xs.drop ep).filter p) := by
    rw [← List.filter_append, ← List.filter_append, ← h1]
  rw [hlen_sub, hfilt, List.drop_left, List.take_left]

/-- Mapping `[sp, ep)` by bit `0` yields the exact slice of `0`-bit elements in
`wmLevel L S (l + 1)`. -/
theorem wmLevel_slice_mapRange0 (L : ℕ) (S : List ℕ) (l : ℕ) {sp ep : ℕ}
    (hsp : sp ≤ ep) :
    (wmMapRange0 L S l sp ep).1 ≤ (wmMapRange0 L S l sp ep).2 ∧
    (wmMapRange0 L S l sp ep).2 ≤ S.length ∧
    ((wmLevel L S (l + 1)).drop (wmMapRange0 L S l sp ep).1).take
        ((wmMapRange0 L S l sp ep).2 - (wmMapRange0 L S l sp ep).1) =
      (((wmLevel L S l).drop sp).take (ep - sp)).filter (fun p => !wmBit L l p.2) := by
  dsimp only [wmMapRange0]
  have hle : wmRank0 L S l sp ≤ wmRank0 L S l ep := wmRank0_mono L S l hsp
  have hbound : wmRank0 L S l ep ≤ wmZeros L S l := wmRank0_le_wmZeros L S l ep
  have hz_le : wmZeros L S l ≤ S.length := by
    have := wmZeros_add_wmRank1_le L S l 0; omega
  refine ⟨hle, le_trans hbound hz_le, ?_⟩
  rw [wmLevel, wmRank0_eq_filter_len, wmRank0_eq_filter_len]
  set xs := wmLevel L S l
  set p := fun q : ℕ × ℕ => !wmBit L l q.2
  have h1 : ((xs.take sp).filter p).length ≤ (xs.filter p).length := by
    rw [← wmRank0_eq_filter_len, ← wmZeros_eq_filter_len]; exact wmRank0_le_wmZeros L S l sp
  have h2 : ((xs.take ep).filter p).length ≤ (xs.filter p).length := by
    rw [← wmRank0_eq_filter_len, ← wmZeros_eq_filter_len]; exact hbound
  rw [List.drop_append_of_le_length h1,
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  exact filter_slice_eq p xs hsp

/-- Mapping `[sp, ep)` by bit `1` yields the exact slice of `1`-bit elements in
`wmLevel L S (l + 1)`. -/
theorem wmLevel_slice_mapRange1 (L : ℕ) (S : List ℕ) (l : ℕ) {sp ep : ℕ}
    (hsp : sp ≤ ep) :
    (wmMapRange1 L S l sp ep).1 ≤ (wmMapRange1 L S l sp ep).2 ∧
    (wmMapRange1 L S l sp ep).2 ≤ S.length ∧
    ((wmLevel L S (l + 1)).drop (wmMapRange1 L S l sp ep).1).take
        ((wmMapRange1 L S l sp ep).2 - (wmMapRange1 L S l sp ep).1) =
      (((wmLevel L S l).drop sp).take (ep - sp)).filter (fun p => wmBit L l p.2) := by
  dsimp only [wmMapRange1]
  have hle : wmRank1 L S l sp ≤ wmRank1 L S l ep := wmRank1_mono L S l hsp
  have hbound : wmZeros L S l + wmRank1 L S l ep ≤ S.length := wmZeros_add_wmRank1_le L S l ep
  refine ⟨by omega, hbound, ?_⟩
  rw [wmLevel, wmZeros_eq_filter_len, wmRank1_eq_filter_len, wmRank1_eq_filter_len]
  set xs := wmLevel L S l
  set p := fun q : ℕ × ℕ => wmBit L l q.2
  rw [Nat.add_sub_add_left, ← List.drop_drop, List.drop_left]
  exact filter_slice_eq p xs hsp

/-- A canonical level-range `(level, sp, ep, yPrefix)` emitted by the iterative 2D Wavelet Matrix
range query. -/
@[ext]
structure WMRange where
  /-- Wavelet matrix level `0 ≤ level ≤ L`. -/
  level : ℕ
  /-- Inclusive start index `sp` at `level`. -/
  sp : ℕ
  /-- Exclusive end index `ep` at `level`. -/
  ep : ℕ
  /-- Top `level` bits shared by all `y`-coordinates in `[sp, ep)`. -/
  yPrefix : ℕ
  deriving DecidableEq, Repr

/-- State of the iterative 2D range decomposition across levels `0 .. L`. -/
@[ext]
structure WMDecompState where
  /-- Whether the `lo = y1` and `hi = y2 - 1` paths have diverged yet. -/
  diverged : Bool
  /-- Active left (`lo`) interval `[spL, epL)`. -/
  spL : ℕ
  /-- Exclusive end of left interval. -/
  epL : ℕ
  /-- Prefix along the `lo` path. -/
  pL : ℕ
  /-- Active right (`hi`) interval `[spR, epR)`. -/
  spR : ℕ
  /-- Exclusive end of right interval. -/
  epR : ℕ
  /-- Prefix along the `hi` path. -/
  pR : ℕ
  /-- Emitted canonical ranges completely contained inside `[y1, y2)`. -/
  emitted : List WMRange
  deriving DecidableEq, Repr

/-- One level step of iterative 2D Wavelet Matrix range decomposition
(`main.tex:225–227, 530–549`). -/
@[expose] def wmDecompStep (L : ℕ) (S : List ℕ) (lo hi l : ℕ) (st : WMDecompState) :
    WMDecompState :=
  let bL := wmBit L l lo
  let bR := wmBit L l hi
  if !st.diverged then
    if bL = bR then
      let r := if bL then wmMapRange1 L S l st.spL st.epL else wmMapRange0 L S l st.spL st.epL
      let p' := st.pL * 2 + bL.toNat
      ⟨false, r.1, r.2, p', r.1, r.2, p', st.emitted⟩
    else
      let rL := wmMapRange0 L S l st.spL st.epL
      let rR := wmMapRange1 L S l st.spR st.epR
      ⟨true, rL.1, rL.2, st.pL * 2, rR.1, rR.2, st.pR * 2 + 1, st.emitted⟩
  else
    let (spL', epL', pL', em1) :=
      if !bL then
        let r0 := wmMapRange0 L S l st.spL st.epL
        let r1 := wmMapRange1 L S l st.spL st.epL
        (r0.1, r0.2, st.pL * 2, ⟨l + 1, r1.1, r1.2, st.pL * 2 + 1⟩ :: st.emitted)
      else
        let r1 := wmMapRange1 L S l st.spL st.epL
        (r1.1, r1.2, st.pL * 2 + 1, st.emitted)
    let (spR', epR', pR', em2) :=
      if bR then
        let r0 := wmMapRange0 L S l st.spR st.epR
        let r1 := wmMapRange1 L S l st.spR st.epR
        (r1.1, r1.2, st.pR * 2 + 1, ⟨l + 1, r0.1, r0.2, st.pR * 2⟩ :: em1)
      else
        let r0 := wmMapRange0 L S l st.spR st.epR
        (r0.1, r0.2, st.pR * 2, em1)
    ⟨true, spL', epL', pL', spR', epR', pR', em2⟩

/-- Iterative 2D Wavelet Matrix orthogonal range decomposition for `[x1, x2) × [y1, y2)`
producing at most `2 * L` canonical `WMRange`s (no recursion). -/
@[expose] def wmRangeDecomp (L : ℕ) (S : List ℕ) (x1 x2 y1 y2 : ℕ) : List WMRange :=
  if y2 ≤ y1 then []
  else
    let lo := y1
    let hi := y2 - 1
    let init : WMDecompState := ⟨false, x1, x2, 0, x1, x2, 0, []⟩
    let fin := (List.range L).foldl (fun st l => wmDecompStep L S lo hi l st) init
    if !fin.diverged then
      ⟨L, fin.spL, fin.epL, fin.pL⟩ :: fin.emitted
    else
      ⟨L, fin.spL, fin.epL, fin.pL⟩ :: ⟨L, fin.spR, fin.epR, fin.pR⟩ :: fin.emitted

private theorem div_two_pow_succ_eq (y L l : ℕ) (hl : l < L) :
    y / 2 ^ (L - 1 - l) = (y / 2 ^ (L - l)) * 2 + (wmBit L l y).toNat := by
  have h1 : L - l = (L - 1 - l) + 1 := by omega
  rw [h1, Nat.pow_succ, ← Nat.div_div_eq_div_mul, wmBit_eq_div_mod]
  have hdm := Nat.div_add_mod (y / 2 ^ (L - 1 - l)) 2
  have hlt := Nat.mod_lt (y / 2 ^ (L - 1 - l)) (by decide : 0 < 2)
  cases h : y / 2 ^ (L - 1 - l) % 2 with
  | zero => simp at hdm ⊢; omega
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; simp at hdm ⊢; omega

/-- Helper predicate: every canonical range emitted by `wmRangeDecomp` is bounded and corresponds
exactly to filtering `(wmLevel L S 0)[x1..x2)` by `y / 2^(L - r.level) = r.yPrefix`. -/
structure WMRangeValid (L : ℕ) (S : List ℕ) (x1 x2 : ℕ) (r : WMRange) : Prop where
  /-- Level is at most `L`. -/
  level_le : r.level ≤ L
  /-- `sp ≤ ep`. -/
  sp_le_ep : r.sp ≤ r.ep
  /-- `ep ≤ S.length`. -/
  ep_le : r.ep ≤ S.length
  /-- The slice at `r.level` equals the prefix-filtered original slice `[x1, x2)`. -/
  slice_eq : ((wmLevel L S r.level).drop r.sp).take (r.ep - r.sp) =
    (((wmLevel L S 0).drop x1).take (x2 - x1)).filter
      (fun q => decide (q.2 / 2 ^ (L - r.level) = r.yPrefix))

private theorem wmRangeValid_step (L : ℕ) (S : List ℕ) (x1 x2 : ℕ) {l sp ep p : ℕ}
    (hl : l < L) (hv : WMRangeValid L S x1 x2 ⟨l, sp, ep, p⟩) (b : Bool) :
    let r := if b then wmMapRange1 L S l sp ep else wmMapRange0 L S l sp ep
    WMRangeValid L S x1 x2 ⟨l + 1, r.1, r.2, p * 2 + b.toNat⟩ := by
  have hsub : L - (l + 1) = L - 1 - l := by omega
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
    obtain ⟨h1, h2, hs⟩ := wmLevel_slice_mapRange0 L S l hv.sp_le_ep
    refine ⟨by dsimp only; omega, h1, h2, ?_⟩
    dsimp only
    rw [hs, hv.slice_eq, List.filter_filter]
    apply List.filter_congr
    intro q _
    have hdiv := div_two_pow_succ_eq q.2 L l hl
    rw [hsub]
    cases hb : wmBit L l q.2
    · rw [hb] at hdiv
      simp only [Bool.toNat_false, Nat.add_zero] at hdiv
      simp only [Bool.not_false, Bool.true_and]
      by_cases hq : q.2 / 2 ^ (L - l) = p
      · simp [hq, hdiv]
      · rw [decide_eq_false hq]
        symm
        exact decide_eq_false (by omega)
    · rw [hb] at hdiv
      simp only [Bool.toNat_true] at hdiv
      simp only [Bool.not_true, Bool.false_and]
      symm; exact decide_eq_false (by omega)
  · simp only [↓reduceIte, Bool.toNat_true]
    obtain ⟨h1, h2, hs⟩ := wmLevel_slice_mapRange1 L S l hv.sp_le_ep
    refine ⟨by dsimp only; omega, h1, h2, ?_⟩
    dsimp only
    rw [hs, hv.slice_eq, List.filter_filter]
    apply List.filter_congr
    intro q _
    have hdiv := div_two_pow_succ_eq q.2 L l hl
    rw [hsub]
    cases hb : wmBit L l q.2
    · rw [hb] at hdiv
      simp only [Bool.toNat_false, Nat.add_zero] at hdiv
      simp only [Bool.false_and]
      symm; exact decide_eq_false (by omega)
    · rw [hb] at hdiv
      simp only [Bool.toNat_true] at hdiv
      simp only [Bool.true_and]
      by_cases hq : q.2 / 2 ^ (L - l) = p
      · simp [hq, hdiv]
      · rw [decide_eq_false hq]
        symm
        exact decide_eq_false (by omega)

private structure WMDecompInv (L : ℕ) (S : List ℕ) (x1 x2 lo hi l : ℕ)
    (st : WMDecompState) : Prop where
  valL : WMRangeValid L S x1 x2 ⟨l, st.spL, st.epL, st.pL⟩
  valR : WMRangeValid L S x1 x2 ⟨l, st.spR, st.epR, st.pR⟩
  pL_eq : st.pL = lo / 2 ^ (L - l)
  pR_eq : st.pR = hi / 2 ^ (L - l)
  not_div : st.diverged = false → st.pL = st.pR ∧ st.emitted = []
  div_pos : st.diverged = true → 1 ≤ l
  div_lt : st.diverged = true → st.pL < st.pR
  em_valid : ∀ r ∈ st.emitted, WMRangeValid L S x1 x2 r
  em_len : st.emitted.length ≤ 2 * (l - 1)
  em_cov : ∀ y < 2 ^ L,
    (∃ r ∈ st.emitted, y / 2 ^ (L - r.level) = r.yPrefix) ↔
      (st.diverged = true ∧ st.pL < y / 2 ^ (L - l) ∧ y / 2 ^ (L - l) < st.pR)

private theorem wmDecompStep_preserves_inv (L : ℕ) (S : List ℕ) (x1 x2 lo hi l : ℕ)
    (hl : l < L) (hlo : lo ≤ hi) (st : WMDecompState)
    (hinv : WMDecompInv L S x1 x2 lo hi l st) :
    WMDecompInv L S x1 x2 lo hi (l + 1) (wmDecompStep L S lo hi l st) := by
  have hdivL := div_two_pow_succ_eq lo L l hl
  have hdivR := div_two_pow_succ_eq hi L l hl
  have hsub : L - (l + 1) = L - 1 - l := by omega
  unfold wmDecompStep
  dsimp only
  cases hdiv : st.diverged
  · simp only [Bool.not_false, ↓reduceIte]
    obtain ⟨hp_eq, hem_nil⟩ := hinv.not_div hdiv
    by_cases hbit : wmBit L l lo = wmBit L l hi
    · simp only [hbit, ↓reduceIte]
      have hv := wmRangeValid_step L S x1 x2 hl hinv.valL (wmBit L l hi)
      refine ⟨by simpa [← hbit] using hv, by simpa [← hp_eq] using hv, ?_, ?_,
        (fun _ => ⟨rfl, hem_nil⟩), (fun h => by cases h), (fun h => by cases h),
        (fun r hr => by rw [hem_nil] at hr; cases hr), (by rw [hem_nil]; simp), fun y _ => ?_⟩
      · dsimp only; rw [hsub, hdivL, hinv.pL_eq, hbit]
      · dsimp only; rw [hsub, hdivR, hp_eq, hinv.pR_eq]
      · simp [hem_nil]
    · simp only [hbit, ↓reduceIte]
      have hlo_b : wmBit L l lo = false := by
        have hle : lo / 2 ^ (L - 1 - l) ≤ hi / 2 ^ (L - 1 - l) := Nat.div_le_div_right hlo
        rw [hdivL, hdivR, ← hinv.pL_eq, ← hinv.pR_eq, hp_eq] at hle
        cases h1 : wmBit L l lo <;> cases h2 : wmBit L l hi <;> simp_all
      have hhi_b : wmBit L l hi = true := by
        cases h1 : wmBit L l hi
        · exact absurd (hlo_b.trans h1.symm) hbit
        · rfl
      have hvL := wmRangeValid_step L S x1 x2 hl hinv.valL false
      have hvR := wmRangeValid_step L S x1 x2 hl hinv.valR true
      refine ⟨by simpa using hvL, by simpa using hvR, ?_, ?_, (fun h => by cases h),
        (fun _ => by omega), (fun _ => by dsimp only; omega),
        (fun r hr => by rw [hem_nil] at hr; cases hr), (by rw [hem_nil]; simp), fun y _ => ?_⟩
      · dsimp only; rw [hsub, hdivL, hinv.pL_eq, hlo_b]; simp
      · dsimp only; rw [hsub, hdivR, hinv.pR_eq, hhi_b]; simp
      · dsimp only
        simp only [hem_nil, List.not_mem_nil, false_and, exists_false, true_and, false_iff]
        omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hlt : st.pL < st.pR := hinv.div_lt hdiv
    have hl_pos : 1 ≤ l := hinv.div_pos hdiv
    have hvL0 := wmRangeValid_step L S x1 x2 hl hinv.valL false
    have hvL1 := wmRangeValid_step L S x1 x2 hl hinv.valL true
    have hvR0 := wmRangeValid_step L S x1 x2 hl hinv.valR false
    have hvR1 := wmRangeValid_step L S x1 x2 hl hinv.valR true
    cases hbL : wmBit L l lo <;> cases hbR : wmBit L l hi
    all_goals
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, (fun h => by cases h), (fun _ => by omega),
        (fun _ => by dsimp only; omega), ?_, ?_, fun y hy => ?_⟩
      · first | simpa using hvL0 | simpa using hvL1
      · first | simpa using hvR0 | simpa using hvR1
      · dsimp only; rw [hsub, hdivL, hinv.pL_eq, hbL]; simp
      · dsimp only; rw [hsub, hdivR, hinv.pR_eq, hbR]; simp
      · intro r hr
        dsimp only at hr
        try simp only [List.mem_cons] at hr
        first
        | exact hinv.em_valid _ hr
        | (rcases hr with rfl | hr
           · first | (simpa using hvR0) | (simpa using hvL1)
           · first
             | exact hinv.em_valid _ hr
             | (rcases hr with rfl | hr
                · simpa using hvL1
                · exact hinv.em_valid _ hr))
      · have := hinv.em_len
        dsimp only
        try simp only [List.length_cons]
        omega
      · have hdivY := div_two_pow_succ_eq y L l hl
        have hcov := hinv.em_cov y hy
        simp only [hdiv, true_and] at hcov
        dsimp only
        cases hbY : wmBit L l y
        all_goals
          rw [hbY] at hdivY
          simp only [List.mem_cons, exists_eq_or_imp, Bool.toNat_false, Bool.toNat_true,
            Nat.add_zero, true_and] at hdivY ⊢
          rw [hcov, hsub, hdivY]
          omega

/-- Membership in a slice `(xs.drop sp).take (ep - sp)` characterized by index existence. -/
theorem wm_mem_slice_iff {β : Type*} (xs : List β) {sp ep : ℕ}
    (hsp : sp ≤ ep) (hep : ep ≤ xs.length) (x : β) :
    x ∈ (xs.drop sp).take (ep - sp) ↔
      ∃ (pos : ℕ), sp ≤ pos ∧ pos < ep ∧ xs[pos]? = some x := by
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk_lt : k < ep - sp := by simp at hk; omega
    have hpos_lt : sp + k < xs.length := by omega
    refine ⟨sp + k, by omega, by omega, ?_⟩
    rw [List.getElem?_eq_getElem hpos_lt]
    simp [List.getElem_take, List.getElem_drop]
  · rintro ⟨pos, h1, h2, hget⟩
    have hpos_lt : pos < xs.length := by omega
    rw [List.getElem?_eq_getElem hpos_lt, Option.some.injEq] at hget
    subst hget
    have hlt : pos - sp < ((xs.drop sp).take (ep - sp)).length := by simp; omega
    have hget' : ((xs.drop sp).take (ep - sp))[pos - sp]'hlt = xs[pos]'hpos_lt := by
      simp only [List.getElem_take, List.getElem_drop, show sp + (pos - sp) = pos by omega]
    rw [← hget']
    exact List.getElem_mem hlt

/-- **Exactness of iterative 2D Wavelet Matrix range decomposition (`main.tex:225–227, 530–549`):**
for `x1 ≤ x2 ≤ S.length`, `y2 ≤ 2^L`, and `∀ y ∈ S, y < 2^L`:
1. every emitted range `r` is valid (`WMRangeValid`);
2. `wmRangeDecomp` emits at most `2 * L` ranges (when `0 < L`);
3. a grid point `(j, S[j])` lies in `[x1, x2) × [y1, y2)` iff it occurs inside `[r.sp, r.ep)`
   at level `r.level` for some `r ∈ wmRangeDecomp L S x1 x2 y1 y2` (with top `r.level` bits equal
   to `r.yPrefix`). -/
theorem wmRangeDecomp_spec (L : ℕ) (hL : 0 < L) (S : List ℕ) (hS : ∀ y ∈ S, y < 2 ^ L)
    {x1 x2 y1 y2 : ℕ} (hx1 : x1 ≤ x2) (hx2 : x2 ≤ S.length) (hy2 : y2 ≤ 2 ^ L) :
    (∀ r ∈ wmRangeDecomp L S x1 x2 y1 y2, WMRangeValid L S x1 x2 r) ∧
    (wmRangeDecomp L S x1 x2 y1 y2).length ≤ 2 * L ∧
    (∀ (j : ℕ) (hj : j < S.length),
      (x1 ≤ j ∧ j < x2 ∧ y1 ≤ S[j] ∧ S[j] < y2) ↔
      ∃ r ∈ wmRangeDecomp L S x1 x2 y1 y2,
        ∃ pos, r.sp ≤ pos ∧ pos < r.ep ∧
          (wmLevel L S r.level)[pos]? = some (j, S[j]) ∧
          S[j] / 2 ^ (L - r.level) = r.yPrefix) := by
  unfold wmRangeDecomp
  by_cases hy : y2 ≤ y1
  · rw [ite_eq_left hy]
    refine ⟨(fun _ h => by cases h), by simp, fun j _ => ?_⟩
    simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    omega
  · rw [ite_eq_right hy]
    dsimp only
    set lo := y1
    set hi := y2 - 1
    set init : WMDecompState := ⟨false, x1, x2, 0, x1, x2, 0, []⟩
    have hlo_hi : lo ≤ hi := by omega
    have hlo_lt : lo < 2 ^ L := by omega
    have hhi_lt : hi < 2 ^ L := by omega
    have hval0 : WMRangeValid L S x1 x2 ⟨0, x1, x2, 0⟩ := by
      refine ⟨Nat.zero_le L, hx1, hx2, ?_⟩
      symm
      rw [List.filter_eq_self]
      intro q hq
      have hq0 : q ∈ wmLevel L S 0 := List.mem_of_mem_drop (List.mem_of_mem_take hq)
      have hq2 : q.2 ∈ S := (List.of_mem_zip hq0).2
      have hlt : q.2 < 2 ^ L := hS q.2 hq2
      simp [Nat.div_eq_of_lt hlt]
    have hfold : ∀ k ≤ L, WMDecompInv L S x1 x2 lo hi k
        ((List.range k).foldl (fun st l => wmDecompStep L S lo hi l st) init) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨hval0, hval0, (Nat.div_eq_of_lt hlo_lt).symm, (Nat.div_eq_of_lt hhi_lt).symm,
          (fun _ => ⟨rfl, rfl⟩), (fun h => by cases h), (fun h => by cases h),
          (fun _ h => by cases h), by simp [init], fun y _ => by simp [init]⟩
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact wmDecompStep_preserves_inv L S x1 x2 lo hi k (by omega) hlo_hi _ (ih (by omega))
    have hfin := hfold L le_rfl
    set fin := (List.range L).foldl (fun st l => wmDecompStep L S lo hi l st) init
    set ranges :=
      if !fin.diverged then ⟨L, fin.spL, fin.epL, fin.pL⟩ :: fin.emitted
      else ⟨L, fin.spL, fin.epL, fin.pL⟩ :: ⟨L, fin.spR, fin.epR, fin.pR⟩ :: fin.emitted
    have hpL : fin.pL = lo := by simpa using hfin.pL_eq
    have hpR : fin.pR = hi := by simpa using hfin.pR_eq
    have hvalid : ∀ r ∈ ranges, WMRangeValid L S x1 x2 r := by
      intro r hr
      simp only [ranges] at hr
      cases hdiv : fin.diverged
      · simp only [hdiv, Bool.not_false, ↓reduceIte, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact hfin.valL
        · exact hfin.em_valid r hr
      · simp only [hdiv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · exact hfin.valL
        · exact hfin.valR
        · exact hfin.em_valid r hr
    have hlen : ranges.length ≤ 2 * L := by
      have hem := hfin.em_len
      simp only [ranges]
      cases fin.diverged <;> simp <;> omega
    have hcov_y : ∀ y < 2 ^ L,
        (∃ r ∈ ranges, y / 2 ^ (L - r.level) = r.yPrefix) ↔ (y1 ≤ y ∧ y < y2) := by
      intro y hy_lt
      have hem := hfin.em_cov y hy_lt
      simp only [Nat.sub_self, pow_zero, Nat.div_one, hpL, hpR] at hem
      simp only [ranges]
      cases hdiv : fin.diverged
      · obtain ⟨hp_eq, hem_nil⟩ := hfin.not_div hdiv
        simp only [Bool.not_false, ↓reduceIte, hem_nil, List.mem_singleton,
          exists_eq_left, Nat.sub_self, pow_zero, Nat.div_one, hpL]
        rw [hpL, hpR] at hp_eq
        dsimp only [lo, hi] at hp_eq ⊢
        omega
      · simp only [hdiv, true_and] at hem
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          exists_eq_or_imp, Nat.sub_self, pow_zero, Nat.div_one, hpL, hpR]
        rw [hem]
        clear hem
        dsimp only [lo, hi]
        omega
    have hmem0 : ∀ (j : ℕ) (hj : j < S.length),
        (j, S[j]) ∈ ((wmLevel L S 0).drop x1).take (x2 - x1) ↔ (x1 ≤ j ∧ j < x2) := by
      intro j hj
      rw [wm_mem_slice_iff _ hx1 (by rw [length_wmLevel]; exact hx2)]
      constructor
      · rintro ⟨pos, h1, h2, hget⟩
        have hpos_lt : pos < S.length := by omega
        have hpos_lvl : pos < (wmLevel L S 0).length := by rw [length_wmLevel]; exact hpos_lt
        rw [List.getElem?_eq_getElem hpos_lvl, Option.some.injEq] at hget
        have h0 : (wmLevel L S 0)[pos]'hpos_lvl = (pos, S[pos]) := by simp [wmLevel]
        rw [h0] at hget
        have hpos_eq : pos = j := congrArg Prod.fst hget
        omega
      · rintro ⟨h1, h2⟩
        have hj_lvl : j < (wmLevel L S 0).length := by rw [length_wmLevel]; exact hj
        refine ⟨j, h1, h2, ?_⟩
        rw [List.getElem?_eq_getElem hj_lvl]
        simp [wmLevel]
    refine ⟨hvalid, hlen, fun j hj => ?_⟩
    have hSj_lt : S[j] < 2 ^ L := hS S[j] (List.getElem_mem hj)
    rw [← hcov_y S[j] hSj_lt]
    constructor
    · rintro ⟨hx1j, hxj2, r, hr_mem, hpref⟩
      have hrv := hvalid r hr_mem
      have hmem_filt : (j, S[j]) ∈ (((wmLevel L S 0).drop x1).take (x2 - x1)).filter
          (fun q => decide (q.2 / 2 ^ (L - r.level) = r.yPrefix)) := by
        rw [List.mem_filter]
        exact ⟨(hmem0 j hj).mpr ⟨hx1j, hxj2⟩, decide_eq_true hpref⟩
      rw [← hrv.slice_eq, wm_mem_slice_iff _ hrv.sp_le_ep
        (by rw [length_wmLevel]; exact hrv.ep_le)] at hmem_filt
      obtain ⟨pos, h1, h2, hget⟩ := hmem_filt
      exact ⟨r, hr_mem, pos, h1, h2, hget, hpref⟩
    · rintro ⟨r, hr_mem, pos, h1, h2, hget, hpref⟩
      have hrv := hvalid r hr_mem
      have hmem_slice : (j, S[j]) ∈ ((wmLevel L S r.level).drop r.sp).take (r.ep - r.sp) :=
        (wm_mem_slice_iff _ hrv.sp_le_ep (by rw [length_wmLevel]; exact hrv.ep_le) _).mpr
          ⟨pos, h1, h2, hget⟩
      rw [hrv.slice_eq, List.mem_filter] at hmem_slice
      obtain ⟨hx1j, hxj2⟩ := (hmem0 j hj).mp hmem_slice.1
      exact ⟨hx1j, hxj2, r, hr_mem, hpref⟩

/-! ## Semantic API Lemmas for Downstream Word-RAM Modules -/

/-- Explicit max formula for `wmLevels`. -/
theorem wmLevels_eq_max (n : ℕ) : wmLevels n = max 1 (Nat.log 2 (n - 1) + 1) := rfl

/-- Explicit half-bit formula for `wmHalfBits`. -/
theorem wmHalfBits_eq_max (L : ℕ) : wmHalfBits L = max 1 (L / 2) := rfl

/-- `wmBit L l y` extracts bit `L - 1 - l` of `y`. -/
theorem wmBit_eq_testBit (L l y : ℕ) : wmBit L l y = y.testBit (L - 1 - l) := rfl

/-- Level `0` of the wavelet matrix is `(List.range S.length).zip S`. -/
theorem wmLevel_zero (L : ℕ) (S : List ℕ) : wmLevel L S 0 = (List.range S.length).zip S := rfl

/-- Level `l + 1` of the wavelet matrix stably partitions level `l` by bit `l`. -/
theorem wmLevel_succ (L : ℕ) (S : List ℕ) (l : ℕ) :
    wmLevel L S (l + 1) =
      (wmLevel L S l).filter (fun p => !wmBit L l p.2) ++
      (wmLevel L S l).filter (fun p => wmBit L l p.2) := rfl

/-- Entry `j` of level `0` of the wavelet matrix is `(j, S[j])`. -/
theorem wmLevel_zero_getElem (L : ℕ) (S : List ℕ) {j : ℕ} (hj : j < S.length) :
    (wmLevel L S 0)[j]'(by rw [length_wmLevel]; exact hj) = (j, S[j]) := by
  simp [wmLevel]

/-- Bitvector at level `l` maps each level-`l` pair to its `l`-th bit. -/
theorem wmBits_eq_map (L : ℕ) (S : List ℕ) (l : ℕ) :
    wmBits L S l = (wmLevel L S l).map (fun p => wmBit L l p.2) := rfl

/-- Number of zero bits at level `l`. -/
theorem wmZeros_eq_count (L : ℕ) (S : List ℕ) (l : ℕ) :
    wmZeros L S l = (wmBits L S l).count false := rfl

/-- `wmRank1` counts `true` entries in the length-`k` prefix of `wmBits L S l`. -/
theorem wmRank1_eq_count (L : ℕ) (S : List ℕ) (l k : ℕ) :
    wmRank1 L S l k = ((wmBits L S l).take k).count true := rfl

/-- `wmRank1` at index `0` is `0`. -/
theorem wmRank1_zero (L : ℕ) (S : List ℕ) (l : ℕ) : wmRank1 L S l 0 = 0 := rfl

/-- `wmRank0` counts `false` entries in the length-`k` prefix of `wmBits L S l`. -/
theorem wmRank0_eq_count (L : ℕ) (S : List ℕ) (l k : ℕ) :
    wmRank0 L S l k = ((wmBits L S l).take k).count false := rfl

/-- `wmRank0` across the full level equals `wmZeros`. -/
theorem wmRank0_full (L : ℕ) (S : List ℕ) (l : ℕ) :
    wmRank0 L S l S.length = wmZeros L S l := by
  simp [wmRank0, wmZeros, List.take_of_length_le (le_of_eq (length_wmBits L S l))]

/-- `wmStep` maps a `false`-bit position to its `0`-rank. -/
theorem wmStep_of_bit_false (L : ℕ) (S : List ℕ) (l pos : ℕ)
    (hb : (wmBits L S l).getD pos false = false) :
    wmStep L S l pos = wmRank0 L S l pos := by
  unfold wmStep; rw [hb]; rfl

/-- `wmStep` maps a `true`-bit position to `wmZeros + wmRank1`. -/
theorem wmStep_of_bit_true (L : ℕ) (S : List ℕ) (l pos : ℕ)
    (hb : (wmBits L S l).getD pos false = true) :
    wmStep L S l pos = wmZeros L S l + wmRank1 L S l pos := by
  unfold wmStep; rw [hb]; rfl

/-- `wmStep` conditional expansion. -/
theorem wmStep_eq_ite (L : ℕ) (S : List ℕ) (l pos : ℕ) :
    wmStep L S l pos =
      if (wmBits L S l).getD pos false then wmZeros L S l + wmRank1 L S l pos
      else wmRank0 L S l pos := rfl

/-- Zero-branch range mapping in terms of `wmRank0`. -/
theorem wmMapRange0_eq_pair (L : ℕ) (S : List ℕ) (l sp ep : ℕ) :
    wmMapRange0 L S l sp ep = (wmRank0 L S l sp, wmRank0 L S l ep) := rfl

/-- One-branch range mapping in terms of `wmZeros` and `wmRank1`. -/
theorem wmMapRange1_eq_pair (L : ℕ) (S : List ℕ) (l sp ep : ℕ) :
    wmMapRange1 L S l sp ep = (wmZeros L S l + wmRank1 L S l sp,
      wmZeros L S l + wmRank1 L S l ep) := rfl

/-- Un-diverged `wmDecompStep` formula (`st.diverged = false`). -/
theorem wmDecompStep_not_diverged (L : ℕ) (S : List ℕ) (lo hi l : ℕ) (st : WMDecompState)
    (hd : st.diverged = false) :
    wmDecompStep L S lo hi l st =
      let bL := wmBit L l lo
      let bR := wmBit L l hi
      if bL = bR then
        let r := if bL then wmMapRange1 L S l st.spL st.epL else wmMapRange0 L S l st.spL st.epL
        let p' := st.pL * 2 + bL.toNat
        ⟨false, r.1, r.2, p', r.1, r.2, p', st.emitted⟩
      else
        let rL := wmMapRange0 L S l st.spL st.epL
        let rR := wmMapRange1 L S l st.spR st.epR
        ⟨true, rL.1, rL.2, st.pL * 2, rR.1, rR.2, st.pR * 2 + 1, st.emitted⟩ := by
  simp [wmDecompStep, hd]

/-- Un-diverged `wmDecompStep` when `lo` and `hi` share bit `l`. -/
theorem wmDecompStep_not_diverged_eq (L : ℕ) (S : List ℕ) (lo hi l : ℕ) (st : WMDecompState)
    (hd : st.diverged = false) (heq : wmBit L l lo = wmBit L l hi) :
    wmDecompStep L S lo hi l st =
      let bL := wmBit L l lo
      let r := if bL then wmMapRange1 L S l st.spL st.epL else wmMapRange0 L S l st.spL st.epL
      let p' := st.pL * 2 + bL.toNat
      ⟨false, r.1, r.2, p', r.1, r.2, p', st.emitted⟩ := by
  simp [wmDecompStep, hd, heq]

/-- Un-diverged `wmDecompStep` when `lo` and `hi` diverge at bit `l`. -/
theorem wmDecompStep_not_diverged_ne (L : ℕ) (S : List ℕ) (lo hi l : ℕ) (st : WMDecompState)
    (hd : st.diverged = false) (hne : wmBit L l lo ≠ wmBit L l hi) :
    wmDecompStep L S lo hi l st =
      let rL := wmMapRange0 L S l st.spL st.epL
      let rR := wmMapRange1 L S l st.spR st.epR
      ⟨true, rL.1, rL.2, st.pL * 2, rR.1, rR.2, st.pR * 2 + 1, st.emitted⟩ := by
  simp [wmDecompStep, hd, hne]

/-- Diverged `wmDecompStep` formula. -/
theorem wmDecompStep_diverged (L : ℕ) (S : List ℕ) (lo hi l : ℕ) (st : WMDecompState)
    (hd : st.diverged = true) :
    wmDecompStep L S lo hi l st =
      let bL := wmBit L l lo
      let bR := wmBit L l hi
      let (spL', epL', pL', em1) :=
        if !bL then
          let r0 := wmMapRange0 L S l st.spL st.epL
          let r1 := wmMapRange1 L S l st.spL st.epL
          (r0.1, r0.2, st.pL * 2, ⟨l + 1, r1.1, r1.2, st.pL * 2 + 1⟩ :: st.emitted)
        else
          let r1 := wmMapRange1 L S l st.spL st.epL
          (r1.1, r1.2, st.pL * 2 + 1, st.emitted)
      let (spR', epR', pR', em2) :=
        if bR then
          let r0 := wmMapRange0 L S l st.spR st.epR
          let r1 := wmMapRange1 L S l st.spR st.epR
          (r1.1, r1.2, st.pR * 2 + 1, ⟨l + 1, r0.1, r0.2, st.pR * 2⟩ :: em1)
        else
          let r0 := wmMapRange0 L S l st.spR st.epR
          (r0.1, r0.2, st.pR * 2, em1)
      ⟨true, spL', epL', pL', spR', epR', pR', em2⟩ := by
  simp [wmDecompStep, hd]

/-- `wmRangeDecomp` returns `[]` on an empty `y`-range (`y2 ≤ y1`). -/
theorem wmRangeDecomp_of_le (L : ℕ) (S : List ℕ) (x1 x2 y1 y2 : ℕ) (h : y2 ≤ y1) :
    wmRangeDecomp L S x1 x2 y1 y2 = [] := by
  simp [wmRangeDecomp, h]

/-- `wmRangeDecomp` on a nonempty `y`-range (`y1 < y2`) runs `L` `wmDecompStep`s. -/
theorem wmRangeDecomp_of_lt (L : ℕ) (S : List ℕ) (x1 x2 y1 y2 : ℕ) (h : y1 < y2) :
    wmRangeDecomp L S x1 x2 y1 y2 =
      let init : WMDecompState := ⟨false, x1, x2, 0, x1, x2, 0, []⟩
      let fin := (List.range L).foldl (fun st l => wmDecompStep L S y1 (y2 - 1) l st) init
      if !fin.diverged then
        ⟨L, fin.spL, fin.epL, fin.pL⟩ :: fin.emitted
      else
        ⟨L, fin.spL, fin.epL, fin.pL⟩ :: ⟨L, fin.spR, fin.epR, fin.pR⟩ :: fin.emitted := by
  have hnot : ¬y2 ≤ y1 := by omega
  simp [wmRangeDecomp, hnot]

end Papers.arxiv_2403_09893
