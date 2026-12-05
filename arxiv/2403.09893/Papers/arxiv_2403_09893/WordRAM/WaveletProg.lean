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

public import Papers.arxiv_2403_09893.WaveletMatrix
public import Papers.arxiv_2403_09893.WordRAM.MergeSort

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Bitwise

/-!
# Word-RAM `L`-Bit-Packed Wavelet Matrix & `O(1)` Four-Russians Rank (`arXiv:2403.09893`, §§2, 5)

This module implements the `O(n)`-word packed Wavelet Matrix in `Memory.Prog`, realized onto
uniform width-blind Word-RAM code (`¬ ReadsWidth`, `IsRandFree`) without any dependence on machine
word width `w`:

* Each level bitvector `B_l` (`n` bits) is packed at `L = wmLevels n` bits per word into
  `wordsB = n / L + 1` words (`L * wordsB ≤ n + L ≤ 2 * n` words across all `L` levels).
* A parallel block-rank table `bBR` (`L * wordsB ≤ 2 * n` words) stores `wmRank1 L S l (q * L)`
  at every word boundary `q`.
* A shared Four-Russians popcount table `bPop[0..2^h)` (`h = wmHalfBits L`, `2^h ≤ 2 * n` words)
  answers `wmRank1Prog` in `4` memory reads (`O(1)` time, using `L - 1 ≤ 2 * h` so every
  sub-word mask fits in `2 * h` bits).
* `wmTrackDownProg` tracks `(l, pos)` to level `L` in `≤ 6 * L` memory reads (`O(log n)` time),
  agreeing identically with `WaveletMatrix.lean`'s `wmTrackDown`.

## Main definitions

* `popcount`: binary population count on `ℕ`.
* `WMArgs`, `WMWork`, `WMValid`: word-encoded parameters, `O(n)`-word layout, and representation
  invariant against `wmBits`, `wmRank1`, and `wmZeros`.
* `wmBitProg`, `wmRank1Prog`, `wmTrackDownProg`: Word-RAM `Memory.Prog` query clients.

## Main results

* `wmBitProg_realizes`, `wmBitProg_spec`: `O(1)` bit lookup (`1` read).
* `wmRank1Prog_realizes`, `wmRank1Prog_spec`: `O(1)` `rank_1` query (`4` reads).
* `wmTrackDownProg_realizes`, `wmTrackDownProg_spec`: `O(log n)` downward tracking (`≤ 6 * L`
  reads) matching `wmTrackDown`.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Popcount and Bit-Packing Arithmetic Lemmas -/

/-- Binary population count (number of `1`-bits in the binary expansion of `x`). -/
@[expose] def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => popcount ((n + 1) / 2) + (n + 1) % 2

/-- `popcount 0 = 0`. -/
@[simp] theorem popcount_zero : popcount 0 = 0 := by rw [popcount]

/-- `popcount` recurrence valid for every `x : ℕ`. -/
theorem popcount_eq_div_add_mod (x : ℕ) : popcount x = popcount (x / 2) + x % 2 := by
  cases x with
  | zero => simp
  | succ n => rw [popcount]

/-- `popcount (x % 2^k)` counts the `true` bits among `x.testBit 0, ..., x.testBit (k - 1)`. -/
theorem popcount_mod_two_pow (x k : ℕ) :
    popcount (x % 2 ^ k) = ((List.range k).map (fun i => x.testBit i)).count true := by
  induction k generalizing x with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [popcount_eq_div_add_mod]
    have hdiv : x % 2 ^ (k + 1) / 2 = (x / 2) % 2 ^ k := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
    have hmod : x % 2 ^ (k + 1) % 2 = x % 2 := by
      rw [Nat.pow_succ', Nat.mod_mul_right_mod]
    rw [hdiv, hmod, ih (x / 2)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.count_cons]
    have hmap : ((List.range k).map ((fun i => x.testBit i) ∘ Nat.succ)) =
        (List.range k).map (fun i => (x / 2).testBit i) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, Nat.testBit_succ]
    rw [hmap, Nat.testBit_zero]
    have hlt2 : x % 2 < 2 := Nat.mod_lt x (by decide)
    by_cases h1 : x % 2 = 1
    · simp [h1]
    · have h0' : x % 2 = 0 := by omega
      simp [h0']

/-- Splitting `popcount m` at bit position `h`. -/
theorem popcount_split (m h : ℕ) : popcount m = popcount (m % 2 ^ h) + popcount (m / 2 ^ h) := by
  induction h generalizing m with
  | zero => simp [Nat.mod_one]
  | succ h ih =>
    rw [popcount_eq_div_add_mod m, ih (m / 2), Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    have hmod_step : popcount (m % 2 ^ (h + 1)) = popcount ((m / 2) % 2 ^ h) + m % 2 := by
      rw [popcount_eq_div_add_mod]
      have h1 : m % 2 ^ (h + 1) / 2 = (m / 2) % 2 ^ h := by
        rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
      have h2 : m % 2 ^ (h + 1) % 2 = m % 2 := by
        rw [Nat.pow_succ', Nat.mod_mul_right_mod]
      rw [h1, h2]
    rw [Nat.succ_eq_add_one]
    omega

/-- Population count of a `k`-bit integer is at most `k`. -/
theorem popcount_le_bits {x k : ℕ} (hx : x < 2 ^ k) : popcount x ≤ k := by
  have h1 := popcount_mod_two_pow x k
  rw [Nat.mod_eq_of_lt hx] at h1
  rw [h1]
  exact (List.count_le_length).trans (by simp)

/-- Masking with `2 ^ k - 1` equals remainder modulo `2 ^ k`. -/
theorem nat_and_two_pow_sub_one (x k : ℕ) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  cases decide (i < k) <;> simp

/-- Setting bit `r` via bitwise OR with `1 <<< r`. -/
theorem nat_or_shift_one_testBit (x r k : ℕ) :
    (x ||| (1 <<< r)).testBit k = (x.testBit k || decide (k = r)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : k = r
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Setting bit `r < L` preserves the upper bound `< 2 ^ L`. -/
theorem nat_or_shift_one_lt {x r L : ℕ} (hx : x < 2 ^ L) (hr : r < L) :
    x ||| (1 <<< r) < 2 ^ L := by
  have hsh : 1 <<< r < 2 ^ L := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hr
  exact Nat.or_lt_two_pow hx hsh

/-- Reading bit `r` via `(x >>> r) &&& 1`. -/
theorem nat_shiftRight_and_one (x r : ℕ) : (x >>> r) &&& 1 = (x.testBit r).toNat := by
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (x >>> r) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (x >>> r) % 2 with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; rfl

/-- `L - 1 ≤ 2 * wmHalfBits L` so every sub-word mask of `< L` bits fits in `2 * h` bits. -/
theorem wmLevels_sub_one_le_two_mul_half (L : ℕ) : L - 1 ≤ 2 * wmHalfBits L := by
  rw [wmHalfBits_eq_max]; omega

/-- For `0 < n`, `wmLevels n ≤ n`. -/
theorem wmLevels_le_self {n : ℕ} (hn : 0 < n) : wmLevels n ≤ n := by
  rcases n with _ | _ | n
  · omega
  · simp [wmLevels_eq_max]
  · rw [wmLevels_eq_max]
    simp only [Nat.add_sub_cancel]
    have hlog : Nat.log 2 (n + 1) ≤ n := by
      have hlt : Nat.log 2 (n + 1) < n + 1 := Nat.log_lt_self 2 (by omega)
      omega
    omega

/-! ## Word-Encoded Types and Invariants -/

/-- Arguments to `buildWMProg`. -/
@[ext]
structure WMArgs where
  /-- Base address of the input sequence `S[0..n)`. -/
  bS : ℕ
  /-- Length `n` of `S` (`0 < n`). -/
  n : ℕ
  /-- Number of levels `L = wmLevels n`. -/
  L : ℕ
  /-- Four-Russians chunk width `h = wmHalfBits L`. -/
  h : ℕ
  /-- Popcount table size `powH = 2 ^ h`. -/
  powH : ℕ
  /-- Words per level `wordsB = n / L + 1`. -/
  wordsB : ℕ
  deriving DecidableEq, Repr

/-- Faithful 6-word encoding of `WMArgs`. -/
word_enc_structure encWMArgs : WMArgs where
  bS : wordWords,
  n : wordWords,
  L : wordWords,
  h : wordWords,
  powH : wordWords,
  wordsB : wordWords

/-- Registered `WordEncoding` for `WMArgs`. -/
instance instWordEncodingWMArgs : WordEncoding WMArgs := ⟨6, encWMArgs⟩

/-- Allocated `O(n)`-word packed Wavelet Matrix workspace. -/
@[ext]
structure WMWork where
  /-- Length `n` of `S`. -/
  n : ℕ
  /-- Number of levels `L = wmLevels n`. -/
  L : ℕ
  /-- Four-Russians chunk width `h = wmHalfBits L`. -/
  h : ℕ
  /-- Popcount table size `powH = 2 ^ h`. -/
  powH : ℕ
  /-- Chunk mask `maskH = 2 ^ h - 1`. -/
  maskH : ℕ
  /-- Words per level `wordsB = n / L + 1`. -/
  wordsB : ℕ
  /-- Base address of Four-Russians popcount table `bPop[0..powH)`. -/
  bPop : ℕ
  /-- Base address of `L`-bit-packed bitvectors `bB[0..L * wordsB)`. -/
  bB : ℕ
  /-- Base address of word-boundary rank table `bBR[0..L * wordsB)`. -/
  bBR : ℕ
  /-- Base address of per-level zero counts `bZ[0..L)`. -/
  bZ : ℕ
  /-- Base address of bottom-level `Dbot[0..n)` array. -/
  bDbot : ℕ
  deriving DecidableEq, Repr

/-- Faithful 11-word encoding of `WMWork`. -/
word_enc_structure encWMWork : WMWork where
  n : wordWords,
  L : wordWords,
  h : wordWords,
  powH : wordWords,
  maskH : wordWords,
  wordsB : wordWords,
  bPop : wordWords,
  bB : wordWords,
  bBR : wordWords,
  bZ : wordWords,
  bDbot : wordWords

/-- Registered `WordEncoding` for `WMWork`. -/
instance instWordEncodingWMWork : WordEncoding WMWork := ⟨11, encWMWork⟩

/-- Representation invariant stating that `wm` faithfully encodes the Wavelet Matrix of `S` in
memory state `s` (independent of `bDbot` contents so `D`-array updates preserve `WMValid`). -/
structure WMValid (wm : WMWork) (S : List ℕ) (s : Memory.State) : Prop where
  /-- `S` has length `wm.n`. -/
  hn_eq : S.length = wm.n
  /-- `n > 0`. -/
  hn_pos : 0 < wm.n
  /-- `L > 0`. -/
  hL_pos : 0 < wm.L
  /-- `n ≤ 2 ^ L`. -/
  hn_le : wm.n ≤ 2 ^ wm.L
  /-- Every value of `S` fits in `L` bits. -/
  hS_lt : ∀ y ∈ S, y < 2 ^ wm.L
  /-- `h = wmHalfBits L`. -/
  hh_eq : wm.h = wmHalfBits wm.L
  /-- `powH = 2 ^ h`. -/
  hpowH : wm.powH = 2 ^ wm.h
  /-- `maskH = powH - 1`. -/
  hmaskH : wm.maskH = wm.powH - 1
  /-- `wordsB = n / L + 1`. -/
  hwordsB : wm.wordsB = wm.n / wm.L + 1
  /-- `bB` begins immediately after `bPop`. -/
  hbB : wm.bB = wm.bPop + wm.powH
  /-- `bBR` begins immediately after `bB`. -/
  hbBR : wm.bBR = wm.bB + wm.L * wm.wordsB
  /-- `bZ` begins immediately after `bBR`. -/
  hbZ : wm.bZ = wm.bBR + wm.L * wm.wordsB
  /-- `bDbot` begins immediately after `bZ`. -/
  hbDbot : wm.bDbot = wm.bZ + wm.L
  /-- All arrays lie below `s.frontier`. -/
  hfr : wm.bDbot + wm.n ≤ s.frontier
  /-- `bPop[x] = popcount x` for all `x < 2 ^ h`. -/
  hPop : ∀ x < wm.powH, s.mem (wm.bPop + x) = popcount x
  /-- Packed bitvector words agree bit-for-bit with `wmBits`. -/
  hBits : ∀ l < wm.L, ∀ q < wm.wordsB,
    s.mem (wm.bB + (l * wm.wordsB + q)) < 2 ^ wm.L ∧
    ∀ i < wm.L, (s.mem (wm.bB + (l * wm.wordsB + q))).testBit i =
      (wmBits wm.L S l).getD (q * wm.L + i) false
  /-- Block-rank table agrees with `wmRank1` at every block start `q * L ≤ n`. -/
  hBR : ∀ l < wm.L, ∀ q < wm.wordsB, q * wm.L ≤ wm.n →
    s.mem (wm.bBR + (l * wm.wordsB + q)) = wmRank1 wm.L S l (q * wm.L)
  /-- Per-level zero counts agree with `wmZeros`. -/
  hZ : ∀ l < wm.L, s.mem (wm.bZ + l) = wmZeros wm.L S l

/-- Transport `WMValid` across any memory transition preserving `[wm.bPop, wm.bDbot)` and
non-decreasing frontier (in particular, all `Dbot` updates and allocations above `bDbot`). -/
theorem WMValid.of_frame {wm : WMWork} {S : List ℕ} {s s' : Memory.State}
    (hv : WMValid wm S s) (hfr : s.frontier ≤ s'.frontier)
    (hmem : ∀ a, wm.bPop ≤ a → a < wm.bDbot → s'.mem a = s.mem a) : WMValid wm S s' := by
  have hbB := hv.hbB; have hbBR := hv.hbBR; have hbZ := hv.hbZ; have hbD := hv.hbDbot
  have hmul : ∀ l < wm.L, ∀ q < wm.wordsB, l * wm.wordsB + q < wm.L * wm.wordsB :=
    fun l hl q hq => by
      have h1 : (l + 1) * wm.wordsB ≤ wm.L * wm.wordsB := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
  refine ⟨hv.hn_eq, hv.hn_pos, hv.hL_pos, hv.hn_le, hv.hS_lt, hv.hh_eq, hv.hpowH, hv.hmaskH,
    hv.hwordsB, hbB, hbBR, hbZ, hbD, le_trans hv.hfr hfr, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hmem _ (by omega) (by omega)]; exact hv.hPop x hx
  · intro l hl q hq
    have hlt := hmul l hl q hq
    rw [hmem _ (by omega) (by omega)]; exact hv.hBits l hl q hq
  · intro l hl q hq hle
    have hlt := hmul l hl q hq
    rw [hmem _ (by omega) (by omega)]; exact hv.hBR l hl q hq hle
  · intro l hl
    rw [hmem _ (by omega) (by omega)]; exact hv.hZ l hl

/-- Transport `iterationSafe` along an environment projection. -/
theorem iterationSafe_map_wm {δ₁ δ₂ σ : Type} (f : δ₁ → δ₂)
    (body : δ₂ × σ → Memory.Prog σ) (safe : ℕ → δ₂ × σ → Memory.State → Prop)
    (w : ℕ) (d : δ₁) (n : ℕ) (a : σ) (s : Memory.State)
    (h : iterationSafe body safe w (f d) n a s) :
    iterationSafe (fun x => body (f x.1, x.2)) (fun w x s => safe w (f x.1, x.2) s) w d n a s := by
  induction n generalizing a s with
  | zero => trivial
  | succ n ih => exact ⟨h.1, ih _ _ h.2⟩

/-- Lift a per-step invariant to `ValidHistory` for `iterate`. -/
theorem validHistory_iterate_wm {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (w : ℕ) (d : δ) (I : ℕ → σ → Memory.State → Prop)
    (hstep : ∀ rem a s, I (rem + 1) a s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (body (d, a))) ∧
      I rem ((Memory.spec 0).clientResult s (body (d, a)))
            ((Memory.spec 0).clientState s (body (d, a)))) :
    ∀ m a s, I m a s →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (iterate body d m a)) := by
  intro m; induction m with
  | zero => intro _ _ _; exact validHistory_pure w _ _
  | succ m ih =>
    intro a s hI; obtain ⟨hv1, hI'⟩ := hstep m a s hI
    exact validHistory_bind_step hv1 (ih _ _ hI')

/-! ## `O(1)` Bit Access, `O(1)` Rank, and `O(log n)` Downward Tracking -/

/-- Read `B_l[pos]` (`0` or `1`) in `1` memory read (`O(1)` time, read-only). -/
def wmBitProg (x : WMWork × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let wm := x.1
  let l := x.2.1
  let pos := x.2.2
  let q := pos / wm.L
  let r := pos % wm.L
  let word ← Memory.read (wm.bB + (l * wm.wordsB + q))
  pure ((word >>> r) &&& 1)

/-- Domain predicate for `wmBitProg`. -/
def WMBitSafe (w : ℕ) (x : WMWork × (ℕ × ℕ)) (_ : Memory.State) : Prop :=
  let wm := x.1
  let l := x.2.1
  let pos := x.2.2
  wm.L ≠ 0 ∧ Fits w 1 ∧ Fits w (wm.bB + (l * wm.wordsB + pos / wm.L))

/-- Word-RAM realization certificate for `wmBitProg` (`work = 0`). -/
theorem wmBitProg_realizes :
    Realizes .exact wmBitProg (appendWords encWMWork (appendWords wordWords wordWords)) wordWords
      WMBitSafe (fun _ _ => 0) := by
  unfold wmBitProg
  realize
  all_goals
    rcases h with ⟨hL, h1, haddr⟩
    assumption

/-- Exactness and `1`-read cost of `wmBitProg`. -/
theorem wmBitProg_spec {w : ℕ} (wm : WMWork) (S : List ℕ) (s : Memory.State)
    (hv : WMValid wm S s) {l pos : ℕ} (hl : l < wm.L) (hpos : pos < wm.n)
    (hfit : Fits w s.frontier) (hfit1 : Fits w 1) :
    WMBitSafe w (wm, (l, pos)) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (wmBitProg (wm, (l, pos)))) ∧
      memoryCost (wmBitProg (wm, (l, pos))) s ≤ 1 ∧
      (Memory.spec 0).clientState s (wmBitProg (wm, (l, pos))) = s ∧
      (Memory.spec 0).clientResult s (wmBitProg (wm, (l, pos))) =
        ((wmBits wm.L S l).getD pos false).toNat := by
  have hL := hv.hL_pos
  have hq : pos / wm.L < wm.wordsB := by
    rw [hv.hwordsB]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hpos))
  have hr : pos % wm.L < wm.L := Nat.mod_lt pos hL
  have hmul : l * wm.wordsB + pos / wm.L < wm.L * wm.wordsB := by
    have h1 : (l + 1) * wm.wordsB ≤ wm.L * wm.wordsB := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have haddr : wm.bB + (l * wm.wordsB + pos / wm.L) < s.frontier := by
    have := hv.hbBR; have := hv.hbZ; have := hv.hbDbot; have := hv.hfr; omega
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [WMBitSafe]; exact ⟨by omega, hfit1, hfit.of_le (by omega)⟩
  · unfold wmBitProg; exact validHistory_read_bind haddr (validHistory_pure w _ _)
  · unfold wmBitProg; dsimp only
    exact memoryCost_read_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le
  · change ((s.mem (wm.bB + (l * wm.wordsB + pos / wm.L)) >>> (pos % wm.L)) &&& 1) = _
    rw [nat_shiftRight_and_one, (hv.hBits l hl (pos / wm.L) hq).2 (pos % wm.L) hr]
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- Compute `rank_1(B_l, pos)` in `4` memory reads (`O(1)` time, read-only) using the shared
Four-Russians popcount table `bPop[0..2^h)`. -/
def wmRank1Prog (x : WMWork × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let wm := x.1
  let l := x.2.1
  let pos := x.2.2
  let q := pos / wm.L
  let r := pos % wm.L
  let baseRank ← Memory.read (wm.bBR + (l * wm.wordsB + q))
  let word ← Memory.read (wm.bB + (l * wm.wordsB + q))
  let m := word &&& ((1 <<< r) - 1)
  let p0 ← Memory.read (wm.bPop + (m &&& wm.maskH))
  let p1 ← Memory.read (wm.bPop + (m >>> wm.h))
  pure (baseRank + p0 + p1)

/-- Domain predicate for `wmRank1Prog`. -/
def WMRank1Safe (w : ℕ) (x : WMWork × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let wm := x.1
  let l := x.2.1
  let pos := x.2.2
  let q := pos / wm.L
  let r := pos % wm.L
  let baseRank := s.mem (wm.bBR + (l * wm.wordsB + q))
  let word := s.mem (wm.bB + (l * wm.wordsB + q))
  let m := word &&& ((1 <<< r) - 1)
  let p0 := s.mem (wm.bPop + (m &&& wm.maskH))
  let p1 := s.mem (wm.bPop + (m >>> wm.h))
  wm.L ≠ 0 ∧ 1 ≤ 1 <<< r ∧ Fits w (1 <<< r) ∧
  Fits w (wm.bBR + (l * wm.wordsB + q)) ∧ Fits w (wm.bB + (l * wm.wordsB + q)) ∧
  Fits w (wm.bPop + (m &&& wm.maskH)) ∧ Fits w (wm.bPop + (m >>> wm.h)) ∧
  Fits w (baseRank + p0 + p1)

/-- Word-RAM realization certificate for `wmRank1Prog` (`work = 0`). -/
theorem wmRank1Prog_realizes :
    Realizes .exact wmRank1Prog (appendWords encWMWork (appendWords wordWords wordWords)) wordWords
      WMRank1Safe (fun _ _ => 0) := by
  unfold wmRank1Prog
  realize
  all_goals
    rcases h with ⟨hL, hsh1, hfit_sh, hBR, hB, hP0, hP1, hsum⟩
    assumption

/-- `wmRank1Prog` is read-only and leaves the memory state unchanged. -/
theorem clientState_wmRank1Prog (x : WMWork × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (wmRank1Prog x) = s := by
  rfl

/-- Exactness and `4`-read cost of `wmRank1Prog` for any `l < wm.L` and `pos ≤ wm.n`. -/
theorem wmRank1Prog_spec {w : ℕ} (wm : WMWork) (S : List ℕ) (s : Memory.State)
    (hv : WMValid wm S s) {l pos : ℕ} (hl : l < wm.L) (hpos : pos ≤ wm.n)
    (hfit_fr : Fits w s.frontier) (hfit_pow : Fits w (2 ^ wm.L)) :
    WMRank1Safe w (wm, (l, pos)) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (wmRank1Prog (wm, (l, pos)))) ∧
      memoryCost (wmRank1Prog (wm, (l, pos))) s ≤ 4 ∧
      (Memory.spec 0).clientState s (wmRank1Prog (wm, (l, pos))) = s ∧
      (Memory.spec 0).clientResult s (wmRank1Prog (wm, (l, pos))) = wmRank1 wm.L S l pos := by
  have hL := hv.hL_pos
  set q := pos / wm.L
  set r := pos % wm.L
  have hq : q < wm.wordsB := by
    rw [hv.hwordsB]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hpos)
  have hr : r < wm.L := Nat.mod_lt pos hL
  have hqL_le : q * wm.L ≤ wm.n := by
    have h1 := Nat.div_add_mod pos wm.L
    have h2 : q * wm.L + r = pos := by rw [Nat.mul_comm]; exact h1
    omega
  have hmul : l * wm.wordsB + q < wm.L * wm.wordsB := by
    have h1 : (l + 1) * wm.wordsB ≤ wm.L * wm.wordsB := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have haddrBR : wm.bBR + (l * wm.wordsB + q) < s.frontier := by
    have := hv.hbZ; have := hv.hbDbot; have := hv.hfr; omega
  have haddrB : wm.bB + (l * wm.wordsB + q) < s.frontier := by
    have := hv.hbBR; have := hv.hbZ; have := hv.hbDbot; have := hv.hfr; omega
  have hsh_eq : 1 <<< r = 2 ^ r := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hsh_pos : 1 ≤ 1 <<< r := by rw [hsh_eq]; exact Nat.one_le_two_pow
  have hsh_le : 1 <<< r ≤ 2 ^ wm.L := by
    rw [hsh_eq]; exact Nat.pow_le_pow_right (by decide) (le_of_lt hr)
  set word := s.mem (wm.bB + (l * wm.wordsB + q))
  set m := word &&& ((1 <<< r) - 1)
  have hm_eq : m = word % 2 ^ r := by
    dsimp only [m]; rw [hsh_eq, nat_and_two_pow_sub_one]
  have hr_le_2h : r ≤ 2 * wm.h := by
    have := wmLevels_sub_one_le_two_mul_half wm.L; rw [← hv.hh_eq] at this; omega
  have hm_lt : m < 2 ^ (2 * wm.h) := by
    rw [hm_eq]
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos r))
      (Nat.pow_le_pow_right (by decide) hr_le_2h)
  have hm0_eq : m &&& wm.maskH = m % 2 ^ wm.h := by
    rw [hv.hmaskH, hv.hpowH, nat_and_two_pow_sub_one]
  have hm0_lt : m &&& wm.maskH < wm.powH := by
    rw [hm0_eq, hv.hpowH]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hm1_eq : m >>> wm.h = m / 2 ^ wm.h := Nat.shiftRight_eq_div_pow m wm.h
  have hm1_lt : m >>> wm.h < wm.powH := by
    rw [hm1_eq, hv.hpowH]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.two_mul]
    exact hm_lt
  have haddrP0 : wm.bPop + (m &&& wm.maskH) < s.frontier := by
    have := hv.hbB; have := hv.hbBR; have := hv.hbZ; have := hv.hbDbot; have := hv.hfr; omega
  have haddrP1 : wm.bPop + (m >>> wm.h) < s.frontier := by
    have := hv.hbB; have := hv.hbBR; have := hv.hbZ; have := hv.hbDbot; have := hv.hfr; omega
  have hbase_eq : s.mem (wm.bBR + (l * wm.wordsB + q)) = wmRank1 wm.L S l (q * wm.L) :=
    hv.hBR l hl q hq hqL_le
  have hp0_eq : s.mem (wm.bPop + (m &&& wm.maskH)) = popcount (m % 2 ^ wm.h) := by
    rw [hv.hPop _ hm0_lt, hm0_eq]
  have hp1_eq : s.mem (wm.bPop + (m >>> wm.h)) = popcount (m / 2 ^ wm.h) := by
    rw [hv.hPop _ hm1_lt, hm1_eq]
  have hrank_eq : s.mem (wm.bBR + (l * wm.wordsB + q)) +
      s.mem (wm.bPop + (m &&& wm.maskH)) + s.mem (wm.bPop + (m >>> wm.h)) =
      wmRank1 wm.L S l pos := by
    rw [hbase_eq, hp0_eq, hp1_eq, Nat.add_assoc, ← popcount_split m wm.h, hm_eq,
      popcount_mod_two_pow]
    have hpos_eq : q * wm.L + r = pos := by rw [Nat.mul_comm]; exact Nat.div_add_mod pos wm.L
    have hsplit : (wmBits wm.L S l).take pos =
        (wmBits wm.L S l).take (q * wm.L) ++ ((wmBits wm.L S l).drop (q * wm.L)).take r := by
      rw [← hpos_eq, List.take_add]
    rw [wmRank1_eq_count, wmRank1_eq_count, hsplit, List.count_append]
    congr 1
    have hlen_bits : (wmBits wm.L S l).length = wm.n := by rw [length_wmBits, hv.hn_eq]
    have hseg_eq : ((wmBits wm.L S l).drop (q * wm.L)).take r =
        (List.range r).map (fun i => word.testBit i) := by
      refine List.ext_getElem (by simp [hlen_bits]; omega) fun i hi1 hi2 => ?_
      have hir : i < r := by simpa using hi2
      rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
      have hbit := (hv.hBits l hl q hq).2 i (by omega)
      rw [hbit, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlen_bits]; omega), Option.getD_some]
    rw [hseg_eq]
  have hrank_le : wmRank1 wm.L S l pos ≤ wm.n := by
    rw [wmRank1_eq_count]
    exact List.count_le_length.trans (by rw [List.length_take, length_wmBits, hv.hn_eq]; omega)
  have hfit_sum : Fits w (s.mem (wm.bBR + (l * wm.wordsB + q)) +
      s.mem (wm.bPop + (m &&& wm.maskH)) + s.mem (wm.bPop + (m >>> wm.h))) := by
    rw [hrank_eq]
    have := hv.hfr; exact hfit_fr.of_le (by omega)
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [WMRank1Safe]
    have hP0_le : wm.bPop + (m &&& wm.maskH) ≤ s.frontier := le_of_lt haddrP0
    have hP1_le : wm.bPop + (m >>> wm.h) ≤ s.frontier := le_of_lt haddrP1
    exact ⟨by omega, hsh_pos, hfit_pow.of_le hsh_le, hfit_fr.of_le (le_of_lt haddrBR),
      hfit_fr.of_le (le_of_lt haddrB), hfit_fr.of_le hP0_le, hfit_fr.of_le hP1_le, hfit_sum⟩
  · unfold wmRank1Prog; dsimp only
    exact validHistory_read_bind haddrBR (validHistory_read_bind haddrB
      (validHistory_read_bind haddrP0 (validHistory_read_bind haddrP1 (validHistory_pure w _ _))))
  · unfold wmRank1Prog; dsimp only
    exact memoryCost_read_bind_le (k := 3) fun _ _ =>
      memoryCost_read_bind_le (k := 2) fun _ _ =>
      memoryCost_read_bind_le (k := 1) fun _ _ =>
      memoryCost_read_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le
  · change s.mem (wm.bBR + (l * wm.wordsB + q)) +
      s.mem (wm.bPop + (m &&& wm.maskH)) + s.mem (wm.bPop + (m >>> wm.h)) = _
    exact hrank_eq

/-- State of downward tracking through the Wavelet Matrix. -/
@[ext]
structure TrackState where
  /-- Current level `l ≤ wm.L`. -/
  lvl : ℕ
  /-- Current position `pos < wm.n` at level `lvl`. -/
  pos : ℕ
  /-- Accumulated low-order bits read so far. -/
  acc : ℕ
  deriving DecidableEq, Repr

/-- Faithful 3-word encoding of `TrackState`. -/
word_enc_structure encTrackState : TrackState where
  lvl : wordWords,
  pos : wordWords,
  acc : wordWords

/-- Registered `WordEncoding` for `TrackState`. -/
instance instWordEncodingTrackState : WordEncoding TrackState := ⟨3, encTrackState⟩

private def wmTrackStepProg (x : WMWork × TrackState) : Memory.Prog TrackState := do
  let wm := x.1
  let st := x.2
  let b ← wmBitProg (wm, (st.lvl, st.pos))
  let r1 ← wmRank1Prog (wm, (st.lvl, st.pos))
  if b = 1 then
    let z ← Memory.read (wm.bZ + st.lvl)
    pure ⟨st.lvl + 1, z + r1, st.acc + st.acc + 1⟩
  else
    pure ⟨st.lvl + 1, st.pos - r1, st.acc + st.acc⟩

private abbrev WMTrackStepSafe (w : ℕ) (x : WMWork × TrackState) (s : Memory.State) : Prop :=
  let wm := x.1
  let st := x.2
  let b := (Memory.spec 0).clientResult s (wmBitProg (wm, (st.lvl, st.pos)))
  let r1 := (Memory.spec 0).clientResult s (wmRank1Prog (wm, (st.lvl, st.pos)))
  WMBitSafe w (wm, (st.lvl, st.pos)) s ∧
  WMRank1Safe w (wm, (st.lvl, st.pos)) s ∧
  Fits w (st.lvl + 1) ∧ Fits w (st.acc + st.acc + 1) ∧
  (b = 1 → Fits w (wm.bZ + st.lvl) ∧ Fits w (s.mem (wm.bZ + st.lvl) + r1)) ∧
  (b ≠ 1 → r1 ≤ st.pos)

private theorem wmBitProg_state (wm : WMWork) (l pos : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (wmBitProg (wm, (l, pos))) = s := rfl

private theorem wmRank1Prog_state (wm : WMWork) (l pos : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (wmRank1Prog (wm, (l, pos))) = s := rfl

private theorem wmTrackStepProg_realizes :
    Realizes .exact wmTrackStepProg (appendWords encWMWork encTrackState) encTrackState
      WMTrackStepSafe (fun _ _ => 0) := by
  unfold wmTrackStepProg
  realize [wmBitProg_realizes, wmRank1Prog_realizes]
  all_goals
    rcases h with ⟨hB, hR, hL, hA, h1, h0⟩
    first
    | assumption
    | exact hA.of_le (by omega)
    | (obtain ⟨_, _⟩ := h1 ‹_›; assumption)
    | exact h0 ‹_›

/-- Track position `pos` at level `l` down to level `wm.L`, returning `(botPos, lowBits)` matching
`wmTrackDown wm.L S l pos` in `≤ 6 * (wm.L - l)` memory reads (read-only). -/
def wmTrackDownProg (x : WMWork × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let wm := x.1
  let l := x.2.1
  let pos := x.2.2
  let st ← iterate wmTrackStepProg wm (wm.L - l) ⟨l, pos, 0⟩
  pure (st.pos, st.acc)

/-- Domain predicate for `wmTrackDownProg`. -/
def WMTrackDownSafe (w : ℕ) (x : WMWork × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  x.2.1 ≤ x.1.L ∧
    iterationSafe wmTrackStepProg WMTrackStepSafe w x.1 (x.1.L - x.2.1) ⟨x.2.1, x.2.2, 0⟩ s

/-- Word-RAM realization certificate for `wmTrackDownProg` (`work = 0`). -/
theorem wmTrackDownProg_realizes :
    Realizes .exact wmTrackDownProg
      (appendWords encWMWork (appendWords wordWords wordWords))
      (appendWords wordWords wordWords)
      WMTrackDownSafe (fun _ _ => 0) := by
  unfold wmTrackDownProg
  realize [wmTrackStepProg_realizes]
  · exact h.1
  · exact iterationSafe_map_wm (f := Prod.fst) wmTrackStepProg WMTrackStepSafe w d
      (d.1.L - d.2.1) ⟨d.2.1, d.2.2, 0⟩ s h.2

/-- `wmTrackDownProg` is read-only and leaves the memory state unchanged. -/
theorem clientState_wmTrackDownProg (x : WMWork × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (wmTrackDownProg x) = s := by
  have hbit : ∀ y t, (Memory.spec 0).clientState t (wmBitProg y) = t := fun _ _ => rfl
  have hstep : ∀ st t, (Memory.spec 0).clientState t (wmTrackStepProg (x.1, st)) = t := by
    intro st t
    unfold wmTrackStepProg; dsimp only
    rw [clientState_bind, clientState_bind, hbit, clientState_wmRank1Prog]
    split_ifs <;> rfl
  have hit : ∀ n st t, (Memory.spec 0).clientState t (iterate wmTrackStepProg x.1 n st) = t := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro st t
      change (Memory.spec 0).clientState t
        (wmTrackStepProg (x.1, st) >>= iterate wmTrackStepProg x.1 n) = t
      rw [clientState_bind, hstep, ih]
  unfold wmTrackDownProg; dsimp only
  rw [clientState_bind, hit, clientState_pure]

/-- Exactness, read-only frame, and `≤ 6 * wm.L` read cost of `wmTrackDownProg`. -/
theorem wmTrackDownProg_spec {w : ℕ} (wm : WMWork) (S : List ℕ) (s : Memory.State)
    (hv : WMValid wm S s) {l pos : ℕ} (hl : l ≤ wm.L) (hpos : pos < wm.n)
    (hfit_fr : Fits w s.frontier) (hfit_pow : Fits w (2 ^ wm.L)) (hfit1 : Fits w 1) :
    WMTrackDownSafe w (wm, (l, pos)) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (wmTrackDownProg (wm, (l, pos)))) ∧
      memoryCost (wmTrackDownProg (wm, (l, pos))) s ≤ 6 * wm.L ∧
      (Memory.spec 0).clientState s (wmTrackDownProg (wm, (l, pos))) = s ∧
      (Memory.spec 0).clientResult s (wmTrackDownProg (wm, (l, pos))) =
        wmTrackDown wm.L S l pos := by
  have hSlen := hv.hn_eq
  let Inv : ℕ → TrackState → Memory.State → Prop := fun rem st t =>
    t = s ∧ st.lvl + rem = wm.L ∧ st.pos < wm.n ∧ st.acc < 2 ^ (st.lvl - l) ∧
    l ≤ st.lvl ∧ wmTrackDown.go wm.L S st.lvl st.pos st.acc rem = wmTrackDown wm.L S l pos
  have hstep : ∀ rem st t, Inv (rem + 1) st t →
      WMTrackStepSafe w (wm, st) t ∧
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (wmTrackStepProg (wm, st))) ∧
      memoryCost (wmTrackStepProg (wm, st)) t ≤ 6 ∧
      Inv rem ((Memory.spec 0).clientResult t (wmTrackStepProg (wm, st)))
              ((Memory.spec 0).clientState t (wmTrackStepProg (wm, st))) := by
    intro rem st t hI
    obtain ⟨ht, hsum, hpos_s, hacc_lt, hl_le, hgo_eq⟩ := hI
    subst t
    have hlt : st.lvl < wm.L := by omega
    obtain ⟨hsB, hvB, hmcB, hstB, hresB⟩ :=
      wmBitProg_spec wm S s hv hlt hpos_s hfit_fr hfit1
    obtain ⟨hsR, hvR, hmcR, hstR, hresR⟩ :=
      wmRank1Prog_spec wm S s hv hlt (le_of_lt hpos_s) hfit_fr hfit_pow
    have hZ_eq : s.mem (wm.bZ + st.lvl) = wmZeros wm.L S st.lvl := hv.hZ st.lvl hlt
    have hZ_addr : wm.bZ + st.lvl < s.frontier := by
      have := hv.hbDbot; have := hv.hfr; omega
    have hr1_le : wmRank1 wm.L S st.lvl st.pos ≤ st.pos := by
      have := wmRank0_add_wmRank1 wm.L S st.lvl st.pos (by omega); omega
    have hacc_bound : st.acc + st.acc + 1 < 2 ^ (st.lvl + 1 - l) := by
      have hsub : st.lvl + 1 - l = (st.lvl - l) + 1 := by omega
      rw [hsub, Nat.pow_succ]; omega
    have hacc_le_pow : st.acc + st.acc + 1 ≤ 2 ^ wm.L :=
      le_of_lt (lt_of_lt_of_le hacc_bound (Nat.pow_le_pow_right (by decide) (by omega)))
    have hzr1_le : wmZeros wm.L S st.lvl + wmRank1 wm.L S st.lvl st.pos ≤ wm.n := by
      have := wmZeros_add_wmRank1_le wm.L S st.lvl st.pos; omega
    have hsafe : WMTrackStepSafe w (wm, st) s := by
      dsimp only [WMTrackStepSafe]
      rw [hresB, hresR, hZ_eq]
      have hL_lt_pow : wm.L < 2 ^ wm.L := Nat.lt_two_pow_self
      exact ⟨hsB, hsR, hfit_pow.of_le (by omega),
        hfit_pow.of_le hacc_le_pow,
        fun _ => ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by have := hv.hfr; omega)⟩,
        fun _ => hr1_le⟩
    have hvh : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (wmTrackStepProg (wm, st))) := by
      unfold wmTrackStepProg; dsimp only
      refine validHistory_bind_step hvB ?_
      rw [hstB]
      refine validHistory_bind_step hvR ?_
      rw [hstR]
      exact validHistory_ite
        (fun _ => validHistory_read_bind hZ_addr (validHistory_pure w _ _))
        (fun _ => validHistory_pure w _ _)
    have hmc : memoryCost (wmTrackStepProg (wm, st)) s ≤ 6 := by
      unfold wmTrackStepProg; dsimp only
      rw [memoryCost_bind', hstB, memoryCost_bind', hstR, memoryCost_ite]
      split_ifs
      · rw [memoryCost_bind', memoryCost_read, memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    set b := (wmBits wm.L S st.lvl).getD st.pos false
    have hnxt_pos_lt : wmStep wm.L S st.lvl st.pos < wm.n := by
      have := wmStep_lt wm.L S st.lvl (by omega : st.pos < S.length); omega
    have hr0_eq : st.pos - wmRank1 wm.L S st.lvl st.pos = wmRank0 wm.L S st.lvl st.pos := by
      have := wmRank0_add_wmRank1 wm.L S st.lvl st.pos (by omega); omega
    have hres_st :
        (Memory.spec 0).clientResult s (wmTrackStepProg (wm, st)) =
          ⟨st.lvl + 1, wmStep wm.L S st.lvl st.pos, st.acc * 2 + b.toNat⟩ ∧
        (Memory.spec 0).clientState s (wmTrackStepProg (wm, st)) = s := by
      unfold wmTrackStepProg; dsimp only
      rw [clientResult_bind, hstB, hresB, clientResult_bind, hstR, hresR,
        clientState_bind, hstB, hresB, clientState_bind, hstR, hresR]
      cases hb : b
      · simp only [b] at hb
        rw [ite_eq_right (by decide : ¬(Bool.toNat false = 1)), clientResult_pure,
          clientState_pure]
        refine ⟨?_, rfl⟩
        ext
        · rfl
        · rw [wmStep_of_bit_false _ _ _ _ hb, hr0_eq]
        · simp only [Bool.toNat_false, Nat.add_zero]; omega
      · simp only [b] at hb
        rw [ite_eq_left (by decide : Bool.toNat true = 1), clientResult_bind, clientState_read,
          clientResult_read, hZ_eq, clientResult_pure, clientState_bind, clientState_read,
          clientState_pure]
        refine ⟨?_, rfl⟩
        ext
        · rfl
        · rw [wmStep_of_bit_true _ _ _ _ hb]
        · simp only [Bool.toNat_true]; omega
    refine ⟨hsafe, hvh, hmc, ?_⟩
    rw [hres_st.1, hres_st.2]
    dsimp only [Inv]
    have hb_le1 : b.toNat ≤ 1 := by cases b <;> decide
    refine ⟨rfl, by omega, hnxt_pos_lt, by omega, by omega, ?_⟩
    rw [← hgo_eq]; rfl
  have hinit : Inv (wm.L - l) ⟨l, pos, 0⟩ s := by
    dsimp only [Inv]
    exact ⟨rfl, by omega, hpos, by simp, le_rfl, rfl⟩
  have hsafe_it := iterationSafe_of_stepInv wmTrackStepProg WMTrackStepSafe w wm Inv
    (fun rem st t hI => let h := hstep rem st t hI; ⟨h.1, h.2.2.2⟩) hinit
  have hvh_it := validHistory_iterate_wm wmTrackStepProg w wm Inv
    (fun rem st t hI => let h := hstep rem st t hI; ⟨h.2.1, h.2.2.2⟩)
    (wm.L - l) ⟨l, pos, 0⟩ s hinit
  have hmc_it : ∀ rem st t, Inv rem st t →
      memoryCost (iterate wmTrackStepProg wm rem st) t ≤ 6 * rem := by
    intro rem; induction rem with
    | zero => intro _ _ _; simp [iterate]
    | succ rem ih =>
      intro st t hI; obtain ⟨_, _, hmc1, hI'⟩ := hstep rem st t hI
      change memoryCost (wmTrackStepProg (wm, st) >>= iterate wmTrackStepProg wm rem) t ≤ _
      rw [memoryCost_bind']; have h2 := ih _ _ hI'; omega
  obtain ⟨hst_end, _, _, _, _, hgo_end⟩ :=
    iterate_invariant_of wmTrackStepProg wm Inv
      (fun rem st t hI => (hstep rem st t hI).2.2.2) hinit
  refine ⟨⟨hl, hsafe_it⟩, ?_, ?_, ?_, ?_⟩
  · unfold wmTrackDownProg; dsimp only
    exact validHistory_bind_step hvh_it (validHistory_pure w _ _)
  · unfold wmTrackDownProg; dsimp only
    rw [memoryCost_bind', memoryCost_pure]
    have := hmc_it (wm.L - l) ⟨l, pos, 0⟩ s hinit; omega
  · unfold wmTrackDownProg; dsimp only
    rw [clientState_bind, clientState_pure]; exact hst_end
  · unfold wmTrackDownProg; dsimp only
    rw [clientResult_bind, clientResult_pure]
    simpa [wmTrackDown.go] using hgo_end

/-! ## Shared Word-RAM Loop Primitives (`popTbl`, `copyWords`, `fillConst`, `writeOpt`) -/

/-- One step populating the Four-Russians popcount table `bPop[i] = popcount i`. -/
@[expose] def popTblStep (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let bPop := x.1
  let i := x.2
  if i = 0 then
    Memory.write bPop 0
    pure 1
  else
    let half ← Memory.read (bPop + (i >>> 1))
    Memory.write (bPop + i) (half + (i &&& 1))
    pure (i + 1)

/-- Semantic expansion of `popTblStep` into its `i = 0` and `i ≠ 0` branches. -/
theorem popTblStep_eq_ite (x : ℕ × ℕ) :
    popTblStep x =
      if x.2 = 0 then (Memory.write x.1 0 >>= fun _ => pure 1)
      else (Memory.read (x.1 + (x.2 >>> 1)) >>= fun half =>
        Memory.write (x.1 + x.2) (half + (x.2 &&& 1)) >>= fun _ => pure (x.2 + 1)) := rfl

/-- Domain predicate for `popTblStep`. -/
def PopTblStepSafe (w : ℕ) (x : ℕ × ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧ Fits w (x.1 + x.2) ∧ Fits w (x.2 + 1) ∧
  (x.2 ≠ 0 → Fits w (s.mem (x.1 + (x.2 >>> 1)) + (x.2 &&& 1)))

/-- Word-RAM realization certificate for `popTblStep` (`work = 0`). -/
theorem popTblStep_realizes :
    Realizes .exact popTblStep (appendWords wordWords wordWords) wordWords
      PopTblStepSafe (fun _ _ => 0) := by
  unfold popTblStep
  realize
  all_goals
    rcases h with ⟨h1, haddr, hi1, hsum⟩
    first
    | assumption
    | exact haddr.of_le (by omega)
    | exact (hsum ‹_›).of_le (by omega)

/-- Correctness and `≤ 2 * powH` memory cost of populating `bPop[0..powH)`. -/
theorem buildPopTbl_spec {w : ℕ} (bPop powH : ℕ) (s₀ : Memory.State)
    (hpow : bPop + powH ≤ s₀.frontier) (hfit : Fits w s₀.frontier) (hfit1 : Fits w 1) :
    let p := iterate popTblStep bPop powH 0
    let s' := (Memory.spec 0).clientState s₀ p
    iterationSafe popTblStep PopTblStepSafe w bPop powH 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 2 * powH ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(bPop ≤ a ∧ a < bPop + powH) → s'.mem a = s₀.mem a) ∧
      (∀ x < powH, s'.mem (bPop + x) = popcount x) := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem idx s =>
    idx + rem = powH ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(bPop ≤ a ∧ a < bPop + powH) → s.mem a = s₀.mem a) ∧
    (∀ x < idx, s.mem (bPop + x) = popcount x)
  have hstep : ∀ rem idx s, Inv (rem + 1) idx s →
      PopTblStepSafe w (bPop, idx) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (popTblStep (bPop, idx))) ∧
      Inv rem ((Memory.spec 0).clientResult s (popTblStep (bPop, idx)))
              ((Memory.spec 0).clientState s (popTblStep (bPop, idx))) := by
    intro rem idx s ⟨hsum, hsfr, hframe, hpop⟩
    have hidx : idx < powH := by omega
    have hsh : idx >>> 1 = idx / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hand : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
    have hpop_le : ∀ x, popcount x ≤ x := fun x => by
      induction x using Nat.strong_induction_on with
      | _ x ih =>
        cases x with
        | zero => simp
        | succ k =>
          rw [popcount_eq_div_add_mod]
          have := ih ((k + 1) / 2) (by omega); omega
    by_cases hi0 : idx = 0
    · subst hi0
      have hres : (Memory.spec 0).clientResult s (popTblStep (bPop, 0)) = 1 := rfl
      have hst : (Memory.spec 0).clientState s (popTblStep (bPop, 0)) =
          ⟨Function.update s.mem bPop 0, s.frontier⟩ := rfl
      refine ⟨⟨hfit1, hfit.of_le (by omega), hfit1, fun h => absurd rfl h⟩, ?_, ?_⟩
      · unfold popTblStep; dsimp only; rw [ite_eq_left rfl]
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega)) (validHistory_pure w _ _)
      · rw [hres, hst]; dsimp only [Inv]
        refine ⟨by omega, hsfr,
          fun a ha => by rw [Function.update_of_ne (by omega)]; exact hframe a ha,
          fun x hx => ?_⟩
        have hx0 : x = 0 := by omega
        subst hx0; rw [Nat.add_zero, Function.update_self]; simp
    · have hhalf_lt : idx / 2 < idx := by omega
      have hhalf_eq : s.mem (bPop + (idx >>> 1)) = popcount (idx / 2) := by
        rw [hsh]; exact hpop _ hhalf_lt
      have hval_eq : s.mem (bPop + (idx >>> 1)) + (idx &&& 1) = popcount idx := by
        rw [hhalf_eq, hand, ← popcount_eq_div_add_mod]
      have hres : (Memory.spec 0).clientResult s (popTblStep (bPop, idx)) = idx + 1 := by
        unfold popTblStep; dsimp only; rw [ite_eq_right hi0]; rfl
      have hst : (Memory.spec 0).clientState s (popTblStep (bPop, idx)) =
          ⟨Function.update s.mem (bPop + idx) (popcount idx), s.frontier⟩ := by
        unfold popTblStep; dsimp only; rw [ite_eq_right hi0]
        change (⟨Function.update s.mem (bPop + idx)
          (s.mem (bPop + (idx >>> 1)) + (idx &&& 1)), s.frontier⟩ : Memory.State) = _
        rw [hval_eq]
      have hfit_val : Fits w (s.mem (bPop + (idx >>> 1)) + (idx &&& 1)) := by
        rw [hval_eq]; have := hpop_le idx; exact hfit.of_le (by omega)
      refine ⟨⟨hfit1, hfit.of_le (by omega), hfit.of_le (by omega),
        fun _ => hfit_val⟩, ?_, ?_⟩
      · unfold popTblStep; dsimp only; rw [ite_eq_right hi0]
        exact validHistory_read_bind (by rw [hsh]; omega)
          (validHistory_write_bind (by omega) hfit_val (validHistory_pure w _ _))
      · rw [hres, hst]; dsimp only [Inv]
        refine ⟨by omega, hsfr,
          fun a ha => by rw [Function.update_of_ne (by omega)]; exact hframe a ha,
          fun x hx => ?_⟩
        by_cases hxi : x = idx
        · subst hxi; simp
        · rw [Function.update_of_ne (by omega)]; exact hpop x (by omega)
  have hinit : Inv powH 0 s₀ := ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun _ h => by omega⟩
  have hsafe := iterationSafe_of_stepInv popTblStep PopTblStepSafe w bPop Inv
    (fun rem idx s hI => let h := hstep rem idx s hI; ⟨h.1, h.2.2⟩) hinit
  have hvh := validHistory_iterate_wm popTblStep w bPop Inv
    (fun rem idx s hI => (hstep rem idx s hI).2) powH 0 s₀ hinit
  have hmc : memoryCost (iterate popTblStep bPop powH 0) s₀ ≤ 2 * powH := by
    refine memoryCost_iterate_le_of popTblStep 2 bPop (fun idx s => ?_) powH 0 s₀
    unfold popTblStep; dsimp only
    exact memoryCost_ite_le
      (by
        have h1 : memoryCost (Memory.write bPop 0 >>= fun _ => pure 1) s ≤ 1 :=
          memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le
        exact h1.trans (by decide))
      (memoryCost_read_bind_le (k := 1) fun _ _ =>
        memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
  obtain ⟨hsum, hfr', hframe', hpop'⟩ :=
    iterate_invariant_of popTblStep bPop Inv (fun rem idx s hI => (hstep rem idx s hI).2.2) hinit
  exact ⟨hsafe, hvh, hmc, hfr', hframe', fun x hx => hpop' x (by omega)⟩

/-- One step copying a word from `src + i` to `dst + i`. -/
@[expose] def copyWordsStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (x.1.1 + x.2)
  Memory.write (x.1.2 + x.2) v
  pure (x.2 + 1)

/-- Semantic expansion of `copyWordsStep`. -/
theorem copyWordsStep_eq_bind (x : (ℕ × ℕ) × ℕ) :
    copyWordsStep x =
      (Memory.read (x.1.1 + x.2) >>= fun v =>
        Memory.write (x.1.2 + x.2) v >>= fun _ => pure (x.2 + 1)) := rfl

/-- Domain predicate for `copyWordsStep`. -/
def CopyWordsSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.1 + x.2) ∧ Fits w (x.1.2 + x.2) ∧ Fits w (x.2 + 1)

/-- Word-RAM realization certificate for `copyWordsStep` (`work = 0`). -/
theorem copyWordsStep_realizes :
    Realizes .exact copyWordsStep
      (appendWords (appendWords wordWords wordWords) wordWords) wordWords
      CopyWordsSafe (fun _ _ => 0) := by
  unfold copyWordsStep
  realize
  all_goals
    rcases h with ⟨_, _, _⟩
    assumption

/-- Correctness and `≤ 2 * len` memory cost of copying `src[0..len)` to disjoint `dst[0..len)`. -/
theorem copyWords_spec {w : ℕ} (src dst len : ℕ) (s₀ : Memory.State)
    (hsrc : src + len ≤ s₀.frontier) (hdst : dst + len ≤ s₀.frontier)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (hfit_fr : Fits w s₀.frontier) (hvals : ∀ i < len, Fits w (s₀.mem (src + i))) :
    let p := iterate copyWordsStep (src, dst) len 0
    let s' := (Memory.spec 0).clientState s₀ p
    iterationSafe copyWordsStep CopyWordsSafe w (src, dst) len 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 2 * len ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(dst ≤ a ∧ a < dst + len) → s'.mem a = s₀.mem a) ∧
      (∀ i < len, s'.mem (dst + i) = s₀.mem (src + i)) := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem i s =>
    i + rem = len ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(dst ≤ a ∧ a < dst + len) → s.mem a = s₀.mem a) ∧
    (∀ j < i, s.mem (dst + j) = s₀.mem (src + j))
  have hstep : ∀ rem i s, Inv (rem + 1) i s →
      CopyWordsSafe w ((src, dst), i) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (copyWordsStep ((src, dst), i))) ∧
      Inv rem ((Memory.spec 0).clientResult s (copyWordsStep ((src, dst), i)))
              ((Memory.spec 0).clientState s (copyWordsStep ((src, dst), i))) := by
    intro rem i s ⟨hsum, hsfr, hframe, hcp⟩
    have hi : i < len := by omega
    have hsrci : s.mem (src + i) = s₀.mem (src + i) := hframe _ (by omega)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [CopyWordsSafe]
      exact ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩
    · unfold copyWordsStep; dsimp only
      exact validHistory_read_bind (by omega)
        (validHistory_write_bind (by omega) (hsrci ▸ hvals i hi) (validHistory_pure w _ _))
    · change Inv rem (i + 1) ⟨Function.update s.mem (dst + i) (s.mem (src + i)), s.frontier⟩
      dsimp only [Inv]
      refine ⟨by omega, hsfr,
        fun a ha => by rw [Function.update_of_ne (by omega)]; exact hframe a ha,
        fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hsrci]
      · rw [Function.update_of_ne (by omega)]; exact hcp j (by omega)
  have hinit : Inv len 0 s₀ := ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun _ h => by omega⟩
  have hsafe := iterationSafe_of_stepInv copyWordsStep CopyWordsSafe w (src, dst) Inv
    (fun rem i s hI => let h := hstep rem i s hI; ⟨h.1, h.2.2⟩) hinit
  have hvh := validHistory_iterate_wm copyWordsStep w (src, dst) Inv
    (fun rem i s hI => (hstep rem i s hI).2) len 0 s₀ hinit
  have hmc : memoryCost (iterate copyWordsStep (src, dst) len 0) s₀ ≤ 2 * len := by
    refine memoryCost_iterate_le_of copyWordsStep 2 (src, dst) (fun i s => ?_) len 0 s₀
    unfold copyWordsStep; dsimp only
    exact memoryCost_read_bind_le (k := 1) fun _ _ =>
      memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le
  obtain ⟨hsum, hfr', hframe', hcp'⟩ :=
    iterate_invariant_of copyWordsStep (src, dst) Inv
      (fun rem i s hI => (hstep rem i s hI).2.2) hinit
  exact ⟨hsafe, hvh, hmc, hfr', hframe', fun i hi => hcp' i (by omega)⟩

/-- One step filling `dst + i` with a constant word `val`. -/
@[expose] def fillConstStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  Memory.write (x.1.1 + x.2) x.1.2
  pure (x.2 + 1)

/-- Domain predicate for `fillConstStep`. -/
def FillConstSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.1 + x.2) ∧ Fits w (x.2 + 1)

/-- Word-RAM realization certificate for `fillConstStep` (`work = 0`). -/
theorem fillConstStep_realizes :
    Realizes .exact fillConstStep
      (appendWords (appendWords wordWords wordWords) wordWords) wordWords
      FillConstSafe (fun _ _ => 0) := by
  unfold fillConstStep
  realize
  all_goals
    rcases h with ⟨_, _⟩
    assumption

/-- Correctness and `≤ len` memory cost of filling `dst[0..len)` with `val`. -/
theorem fillConst_spec {w : ℕ} (dst val len : ℕ) (s₀ : Memory.State)
    (hdst : dst + len ≤ s₀.frontier) (hfit_fr : Fits w s₀.frontier) (hfit_val : Fits w val) :
    let p := iterate fillConstStep (dst, val) len 0
    let s' := (Memory.spec 0).clientState s₀ p
    iterationSafe fillConstStep FillConstSafe w (dst, val) len 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ len ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(dst ≤ a ∧ a < dst + len) → s'.mem a = s₀.mem a) ∧
      (∀ i < len, s'.mem (dst + i) = val) := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem i s =>
    i + rem = len ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(dst ≤ a ∧ a < dst + len) → s.mem a = s₀.mem a) ∧
    (∀ j < i, s.mem (dst + j) = val)
  have hstep : ∀ rem i s, Inv (rem + 1) i s →
      FillConstSafe w ((dst, val), i) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (fillConstStep ((dst, val), i))) ∧
      Inv rem ((Memory.spec 0).clientResult s (fillConstStep ((dst, val), i)))
              ((Memory.spec 0).clientState s (fillConstStep ((dst, val), i))) := by
    intro rem i s ⟨hsum, hsfr, hframe, hfl⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [FillConstSafe]
      exact ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩
    · unfold fillConstStep; dsimp only
      exact validHistory_write_bind (by omega) hfit_val (validHistory_pure w _ _)
    · change Inv rem (i + 1) ⟨Function.update s.mem (dst + i) val, s.frontier⟩
      dsimp only [Inv]
      refine ⟨by omega, hsfr,
        fun a ha => by rw [Function.update_of_ne (by omega)]; exact hframe a ha,
        fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne (by omega)]; exact hfl j (by omega)
  have hinit : Inv len 0 s₀ := ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun _ h => by omega⟩
  have hsafe := iterationSafe_of_stepInv fillConstStep FillConstSafe w (dst, val) Inv
    (fun rem i s hI => let h := hstep rem i s hI; ⟨h.1, h.2.2⟩) hinit
  have hvh := validHistory_iterate_wm fillConstStep w (dst, val) Inv
    (fun rem i s hI => (hstep rem i s hI).2) len 0 s₀ hinit
  have hmc : memoryCost (iterate fillConstStep (dst, val) len 0) s₀ ≤ len := by
    have h := memoryCost_iterate_le_of fillConstStep 1 (dst, val) (fun i s => by
      unfold fillConstStep; dsimp only
      exact memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le) len 0 s₀
    simpa using h
  obtain ⟨hsum, hfr', hframe', hfl'⟩ :=
    iterate_invariant_of fillConstStep (dst, val) Inv
      (fun rem i s hI => (hstep rem i s hI).2.2) hinit
  exact ⟨hsafe, hvh, hmc, hfr', hframe', fun i hi => hfl' i (by omega)⟩

/-- Conditionally write `val` to `addr` when `cond = 0`. -/
@[expose] def writeOptProg (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  if x.1.1 = 0 then do
    Memory.write x.1.2 x.2
    pure 0
  else pure 0

/-- Semantic expansion of `writeOptProg` into its guarded-write conditional. -/
theorem writeOptProg_eq_ite (x : (ℕ × ℕ) × ℕ) :
    writeOptProg x =
      if x.1.1 = 0 then (Memory.write x.1.2 x.2 >>= fun _ => pure 0) else pure 0 := rfl

/-- When the guard is `0`, `writeOptProg` performs `Memory.write`. -/
theorem writeOptProg_of_zero {x : (ℕ × ℕ) × ℕ} (h : x.1.1 = 0) :
    writeOptProg x = (Memory.write x.1.2 x.2 >>= fun _ => pure 0) := by
  simp [writeOptProg, h]

/-- When the guard is nonzero, `writeOptProg` is a no-op returning `0`. -/
theorem writeOptProg_of_ne_zero {x : (ℕ × ℕ) × ℕ} (h : x.1.1 ≠ 0) :
    writeOptProg x = pure 0 := by
  simp [writeOptProg, h]

/-- Word-RAM realization certificate for `writeOptProg` (`work = 0`). -/
theorem writeOptProg_realizes :
    Realizes .exact writeOptProg
      (appendWords (appendWords wordWords wordWords) wordWords) wordWords
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold writeOptProg
  realize

end Papers.arxiv_2403_09893
