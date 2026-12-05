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

public import Papers.arxiv_2403_09893.WordRAM.WaveletProg

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Bitwise

/-!
# Word-RAM `O(n log n)` Packed Wavelet Matrix Construction (`arXiv:2403.09893`, §§2, 5)

This module implements `buildWMProg`, which constructs the `O(n)`-word packed Wavelet Matrix
workspace (`WMWork`) for `S[0..n)` in `O(n log n)` memory operations (`≤ 10 * n` allocated words,
zero dynamic allocation during level construction) and initializes `bDbot[0..n)` to `n`.

## Main definitions

* `WMLevelEnv`, `PartState`: word-encoded level-construction environment and partition cursor state.
* `buildWMProg`, `BuildWMSafe`: `O(n log n)` packed Wavelet Matrix builder and domain predicate.

## Main results

* `buildWMProg_realizes`: Word-RAM realization certificate (`Realizes .exact`, `work = 0`).
* `buildWMProg_spec`: establishes `WMValid wm S s'`, initial `bDbot[0..n) = n`, `≤ 10 * n` word
  allocation, frame preservation on `[0, s₀.frontier)`, and `O(n log n)` memory cost.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Level Bit-Packing and Stable Partitioning -/

/-- Environment for building a single Wavelet Matrix level `l`. -/
@[ext]
structure WMLevelEnv where
  /-- Length `n`. -/
  n : ℕ
  /-- Total levels `L`. -/
  L : ℕ
  /-- Words per level `wordsB`. -/
  wordsB : ℕ
  /-- Base address of packed bitvectors `bB`. -/
  bB : ℕ
  /-- Base address of block-rank table `bBR`. -/
  bBR : ℕ
  /-- Base address of zero counts `bZ`. -/
  bZ : ℕ
  /-- Current-level values `bCur[0..n)`. -/
  bCur : ℕ
  /-- Scratch next-level values `bNxt[0..n)`. -/
  bNxt : ℕ
  /-- Level index `l < L`. -/
  lvl : ℕ
  deriving DecidableEq, Repr

/-- Faithful 9-word encoding of `WMLevelEnv`. -/
word_enc_structure encWMLevelEnv : WMLevelEnv where
  n : wordWords,
  L : wordWords,
  wordsB : wordWords,
  bB : wordWords,
  bBR : wordWords,
  bZ : wordWords,
  bCur : wordWords,
  bNxt : wordWords,
  lvl : wordWords

/-- Registered `WordEncoding` for `WMLevelEnv`. -/
instance instWordEncodingWMLevelEnv : WordEncoding WMLevelEnv := ⟨9, encWMLevelEnv⟩

private def packBitsStep (x : WMLevelEnv × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let e := x.1
  let pos := x.2.1
  let ones := x.2.2
  let q := pos / e.L
  let r := pos % e.L
  let shift := e.L - 1 - e.lvl
  let y ← Memory.read (e.bCur + pos)
  let bit := (y >>> shift) &&& 1
  let _ ← writeOptProg ((r, e.bBR + (e.lvl * e.wordsB + q)), ones)
  if bit = 1 then
    let w ← Memory.read (e.bB + (e.lvl * e.wordsB + q))
    Memory.write (e.bB + (e.lvl * e.wordsB + q)) (w ||| (1 <<< r))
    pure (pos + 1, ones + 1)
  else
    pure (pos + 1, ones)

private abbrev PackBitsStepSafe (w : ℕ) (x : WMLevelEnv × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let e := x.1
  let pos := x.2.1
  let ones := x.2.2
  let q := pos / e.L
  let r := pos % e.L
  let bw := s.mem (e.bB + (e.lvl * e.wordsB + q))
  e.L ≠ 0 ∧ e.lvl + 1 ≤ e.L ∧
  e.bB + (e.lvl * e.wordsB + q) ≠ e.bBR + (e.lvl * e.wordsB + q) ∧
  Fits w 1 ∧ Fits w (e.bCur + pos) ∧
  Fits w (e.bBR + (e.lvl * e.wordsB + q)) ∧ Fits w (e.bB + (e.lvl * e.wordsB + q)) ∧
  Fits w (1 <<< r) ∧ Fits w (bw ||| (1 <<< r)) ∧ Fits w (pos + 1) ∧ Fits w (ones + 1)

private theorem packBitsStep_realizes :
    Realizes .exact packBitsStep
      (appendWords encWMLevelEnv (appendWords wordWords wordWords))
      (appendWords wordWords wordWords)
      PackBitsStepSafe (fun _ _ => 0) := by
  unfold packBitsStep
  realize [writeOptProg_realizes]
  all_goals
    rcases h with ⟨hL, hlv, hne, h1, hCur, hBR, hB, hsh, hor, hp1, ho1⟩
    first
    | assumption
    | omega
    | (have hst : ((Memory.spec 0).clientState s
           (writeOptProg ((d.2.1 % d.1.L, d.1.bBR + (d.1.lvl * d.1.wordsB + d.2.1 / d.1.L)),
             d.2.2))).mem (d.1.bB + (d.1.lvl * d.1.wordsB + d.2.1 / d.1.L)) =
           s.mem (d.1.bB + (d.1.lvl * d.1.wordsB + d.2.1 / d.1.L)) := by
         rw [writeOptProg_eq_ite]; dsimp only; split_ifs
         · exact Function.update_of_ne hne _ _
         · rfl
       rw [hst]; exact hor)

private theorem packBits_spec {w : ℕ} (e : WMLevelEnv) (S : List ℕ) (s₀ : Memory.State)
    (hn_eq : S.length = e.n) (hL_pos : 0 < e.L) (hlvl : e.lvl < e.L)
    (hwordsB : e.wordsB = e.n / e.L + 1)
    (hbBR : e.bB + e.L * e.wordsB ≤ e.bBR)
    (hcur_disj : e.bBR + e.L * e.wordsB ≤ e.bCur ∨ e.bCur + e.n ≤ e.bB)
    (hfr_B : e.bBR + e.L * e.wordsB ≤ s₀.frontier) (hfr_cur : e.bCur + e.n ≤ s₀.frontier)
    (hfit_fr : Fits w s₀.frontier) (hfit_pow : Fits w (2 ^ e.L)) (hfit1 : Fits w 1)
    (hcur : ∀ (pos : ℕ) (hpos : pos < e.n),
      s₀.mem (e.bCur + pos) =
        ((wmLevel e.L S e.lvl)[pos]'(by rw [length_wmLevel, hn_eq]; exact hpos)).2)
    (hzero : ∀ q < e.wordsB, s₀.mem (e.bB + (e.lvl * e.wordsB + q)) = 0) :
    let p := iterate packBitsStep e e.n (0, 0)
    let res := (Memory.spec 0).clientResult s₀ p
    let s' := (Memory.spec 0).clientState s₀ p
    iterationSafe packBitsStep PackBitsStepSafe w e e.n (0, 0) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 4 * e.n ∧
      res.2 = wmRank1 e.L S e.lvl e.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(e.bB + e.lvl * e.wordsB ≤ a ∧ a < e.bB + (e.lvl + 1) * e.wordsB) →
        ¬(e.bBR + e.lvl * e.wordsB ≤ a ∧ a < e.bBR + (e.lvl + 1) * e.wordsB) →
        s'.mem a = s₀.mem a) ∧
      (∀ q < e.wordsB,
        s'.mem (e.bB + (e.lvl * e.wordsB + q)) < 2 ^ e.L ∧
        ∀ i < e.L, (s'.mem (e.bB + (e.lvl * e.wordsB + q))).testBit i =
          (wmBits e.L S e.lvl).getD (q * e.L + i) false) ∧
      (∀ q < e.wordsB, q * e.L < e.n →
        s'.mem (e.bBR + (e.lvl * e.wordsB + q)) = wmRank1 e.L S e.lvl (q * e.L)) := by
  have hmul : ∀ q < e.wordsB, e.lvl * e.wordsB + q < e.L * e.wordsB := fun q hq => by
    have h1 : (e.lvl + 1) * e.wordsB ≤ e.L * e.wordsB := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hblk_end : (e.lvl + 1) * e.wordsB = e.lvl * e.wordsB + e.wordsB := by
    rw [Nat.add_mul, Nat.one_mul]
  let Inv : ℕ → (ℕ × ℕ) → Memory.State → Prop := fun rem st s =>
    st.1 + rem = e.n ∧ st.2 = wmRank1 e.L S e.lvl st.1 ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(e.bB + e.lvl * e.wordsB ≤ a ∧ a < e.bB + (e.lvl + 1) * e.wordsB) →
      ¬(e.bBR + e.lvl * e.wordsB ≤ a ∧ a < e.bBR + (e.lvl + 1) * e.wordsB) →
      s.mem a = s₀.mem a) ∧
    (∀ q < e.wordsB,
      s.mem (e.bB + (e.lvl * e.wordsB + q)) < 2 ^ e.L ∧
      ∀ i < e.L, (s.mem (e.bB + (e.lvl * e.wordsB + q))).testBit i =
        if q * e.L + i < st.1 then (wmBits e.L S e.lvl).getD (q * e.L + i) false else false) ∧
    (∀ q < e.wordsB, q * e.L < st.1 →
      s.mem (e.bBR + (e.lvl * e.wordsB + q)) = wmRank1 e.L S e.lvl (q * e.L))
  have hstep : ∀ rem st s, Inv (rem + 1) st s →
      PackBitsStepSafe w (e, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (packBitsStep (e, st))) ∧
      Inv rem ((Memory.spec 0).clientResult s (packBitsStep (e, st)))
              ((Memory.spec 0).clientState s (packBitsStep (e, st))) := by
    intro rem ⟨pos, ones⟩ s ⟨hsum, hones, hsfr, hframe, hbits, hbr⟩
    dsimp only at hsum hones hbits hbr
    have hpos : pos < e.n := by omega
    have htot_pos : 0 < e.L * e.wordsB := Nat.mul_pos hL_pos (by rw [hwordsB]; exact Nat.succ_pos _)
    have hblk_le : (e.lvl + 1) * e.wordsB ≤ e.L * e.wordsB := Nat.mul_le_mul_right _ (by omega)
    let q := pos / e.L
    let r := pos % e.L
    have hq : q < e.wordsB := by
      rw [hwordsB]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hpos))
    have hr : r < e.L := Nat.mod_lt pos hL_pos
    have hqL_add : q * e.L + r = pos := by rw [Nat.mul_comm]; exact Nat.div_add_mod pos e.L
    have hmul_q := hmul q hq
    have hq_blk : e.lvl * e.wordsB + q < (e.lvl + 1) * e.wordsB := by
      rw [hblk_end]; exact Nat.add_lt_add_left hq _
    have haddrB : e.bB + (e.lvl * e.wordsB + q) < s.frontier := by omega
    have haddrBR : e.bBR + (e.lvl * e.wordsB + q) < s.frontier := by omega
    have haddrCur : e.bCur + pos < s.frontier := by omega
    have hne_B_BR : e.bB + (e.lvl * e.wordsB + q) ≠ e.bBR + (e.lvl * e.wordsB + q) := by omega
    have hsh_lt : 1 <<< r < 2 ^ e.L := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hr
    have hbw_lt : s.mem (e.bB + (e.lvl * e.wordsB + q)) < 2 ^ e.L := (hbits q hq).1
    have hor_lt : s.mem (e.bB + (e.lvl * e.wordsB + q)) ||| (1 <<< r) < 2 ^ e.L :=
      nat_or_shift_one_lt hbw_lt hr
    have hones_le : ones ≤ pos := by
      rw [hones, wmRank1_eq_count]
      exact List.count_le_length.trans (by rw [List.length_take]; exact Nat.min_le_left _ _)
    have hcur_eq : s.mem (e.bCur + pos) =
        ((wmLevel e.L S e.lvl)[pos]'(by rw [length_wmLevel, hn_eq]; exact hpos)).2 := by
      rw [hframe _ (by omega) (by omega)]; exact hcur pos hpos
    have hbit_eq : ((s.mem (e.bCur + pos) >>> (e.L - 1 - e.lvl)) &&& 1) =
        ((wmBits e.L S e.lvl).getD pos false).toNat := by
      rw [nat_shiftRight_and_one, hcur_eq]
      have hlen_b : (wmBits e.L S e.lvl).length = e.n := by rw [length_wmBits, hn_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen_b]; exact hpos),
        Option.getD_some]
      simp [wmBits_eq_map, wmBit_eq_testBit]
    have hrank_succ : wmRank1 e.L S e.lvl (pos + 1) =
        wmRank1 e.L S e.lvl pos + ((wmBits e.L S e.lvl).getD pos false).toNat := by
      rw [wmRank1_eq_count, wmRank1_eq_count]
      have hlen_b : (wmBits e.L S e.lvl).length = e.n := by rw [length_wmBits, hn_eq]
      rw [List.take_add_one, List.count_append,
        List.getElem?_eq_getElem (by rw [hlen_b]; exact hpos)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen_b]; exact hpos),
        Option.getD_some]
      cases (wmBits e.L S e.lvl)[pos]'(by rw [hlen_b]; exact hpos) <;> simp
    have hsafe : PackBitsStepSafe w (e, (pos, ones)) s := by
      dsimp only [PackBitsStepSafe]
      exact ⟨by omega, by omega, hne_B_BR, hfit1, hfit_fr.of_le (by omega),
        hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
        hfit_pow.of_le (le_of_lt hsh_lt), hfit_pow.of_le (le_of_lt hor_lt),
        hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩
    let s1 : Memory.State :=
      if r = 0 then ⟨Function.update s.mem (e.bBR + (e.lvl * e.wordsB + q)) ones, s.frontier⟩
      else s
    have hst_opt : (Memory.spec 0).clientState s
        (writeOptProg ((r, e.bBR + (e.lvl * e.wordsB + q)), ones)) = s1 := by
      rw [writeOptProg_eq_ite]; dsimp only [s1]; split_ifs <;> rfl
    have hs1_B : s1.mem (e.bB + (e.lvl * e.wordsB + q)) =
        s.mem (e.bB + (e.lvl * e.wordsB + q)) := by
      dsimp only [s1]; split_ifs
      · exact Function.update_of_ne hne_B_BR _ _
      · rfl
    have hvh : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (packBitsStep (e, (pos, ones)))) := by
      unfold packBitsStep; dsimp only
      refine validHistory_read_bind haddrCur ?_
      refine validHistory_bind_step (by
        rw [writeOptProg_eq_ite]; dsimp only
        exact validHistory_ite
          (fun _ => validHistory_write_bind haddrBR (hfit_fr.of_le (by omega))
            (validHistory_pure w _ _))
          (fun _ => validHistory_pure w _ _)) ?_
      rw [hst_opt]
      have hs1fr : s1.frontier = s.frontier := by dsimp only [s1]; split_ifs <;> rfl
      exact validHistory_ite
        (fun _ => validHistory_read_bind (by rw [hs1fr]; exact haddrB)
          (validHistory_write_bind (by rw [hs1fr]; exact haddrB)
            (by rw [hs1_B]; exact hfit_pow.of_le (le_of_lt hor_lt))
            (validHistory_pure w _ _)))
        (fun _ => validHistory_pure w _ _)
    set b := (wmBits e.L S e.lvl).getD pos false
    have hs1_br : ∀ q' < e.wordsB, q' * e.L < pos + 1 →
        s1.mem (e.bBR + (e.lvl * e.wordsB + q')) = wmRank1 e.L S e.lvl (q' * e.L) := by
      intro q' hq' hlt'
      by_cases hqeq : q' * e.L = pos
      · have hr0 : r = 0 := by
          change pos % e.L = 0; rw [← hqeq, Nat.mul_mod_left]
        have hq'q : q' = q := by
          have : q' * e.L = q * e.L := by omega
          exact Nat.eq_of_mul_eq_mul_right hL_pos this
        subst hq'q
        dsimp only [s1]; rw [ite_eq_left hr0]; dsimp only
        rw [Function.update_self, hqeq, hones]
      · have hlt_old : q' * e.L < pos := by omega
        have hs1_same : s1.mem (e.bBR + (e.lvl * e.wordsB + q')) =
            s.mem (e.bBR + (e.lvl * e.wordsB + q')) := by
          dsimp only [s1]; split_ifs with hr0
          · have hne_q' : q' ≠ q := by
              intro heq; subst heq; omega
            exact Function.update_of_ne (by omega) _ _
          · rfl
        rw [hs1_same]; exact hbr q' hq' hlt_old
    have hs1_frame : ∀ a,
        ¬(e.bB + e.lvl * e.wordsB ≤ a ∧ a < e.bB + (e.lvl + 1) * e.wordsB) →
        ¬(e.bBR + e.lvl * e.wordsB ≤ a ∧ a < e.bBR + (e.lvl + 1) * e.wordsB) →
        s1.mem a = s₀.mem a := by
      intro a h1 h2
      have hsame : s1.mem a = s.mem a := by
        dsimp only [s1]; split_ifs
        · exact Function.update_of_ne (fun heq => h2
            ⟨by rw [heq]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _,
             by rw [heq]; exact Nat.add_lt_add_left hq_blk _⟩) _ _
        · rfl
      rw [hsame]; exact hframe a h1 h2
    have hs1_bits : ∀ q' < e.wordsB,
        s1.mem (e.bB + (e.lvl * e.wordsB + q')) = s.mem (e.bB + (e.lvl * e.wordsB + q')) := by
      intro q' hq'; dsimp only [s1]; split_ifs
      · have hlt_br : e.bB + (e.lvl * e.wordsB + q') < e.bBR := by have := hmul q' hq'; omega
        exact Function.update_of_ne
          (Nat.ne_of_lt (lt_of_lt_of_le hlt_br (Nat.le_add_right _ _))) _ _
      · rfl
    have hs1_fr : s1.frontier = s₀.frontier := by
      dsimp only [s1]; split_ifs <;> exact hsfr
    have hstep_run :
        (Memory.spec 0).clientResult s (packBitsStep (e, (pos, ones))) =
          (pos + 1, ones + b.toNat) ∧
        (Memory.spec 0).clientState s (packBitsStep (e, (pos, ones))) =
          if b then
            ⟨Function.update s1.mem (e.bB + (e.lvl * e.wordsB + q))
              (s.mem (e.bB + (e.lvl * e.wordsB + q)) ||| (1 <<< r)), s1.frontier⟩
          else s1 := by
      unfold packBitsStep; dsimp only
      rw [clientResult_bind, clientState_read, clientResult_read,
        clientResult_bind, hst_opt,
        clientState_bind, clientState_read, clientResult_read,
        clientState_bind, hst_opt, hbit_eq]
      cases hb : b
      · rw [ite_eq_right (by decide : ¬(Bool.toNat false = 1)), clientResult_pure,
          clientState_pure]
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_left (by decide : Bool.toNat true = 1), clientResult_bind, clientState_read,
          clientResult_read, clientResult_bind, clientState_write, clientResult_pure,
          clientState_bind, clientState_read, clientResult_read, clientState_bind,
          clientState_write, clientState_pure, hs1_B]
        exact ⟨rfl, rfl⟩
    refine ⟨hsafe, hvh, ?_⟩
    rw [hstep_run.1, hstep_run.2]
    dsimp only [Inv]
    cases hb : b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
      refine ⟨by omega, by rw [hrank_succ, hones, hb]; simp, hs1_fr, hs1_frame, fun q' hq' => ?_,
        hs1_br⟩
      rw [hs1_bits q' hq']
      refine ⟨(hbits q' hq').1, fun i hi => ?_⟩
      rw [(hbits q' hq').2 i hi]
      by_cases hlt : q' * e.L + i < pos
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · by_cases heq : q' * e.L + i = pos
        · rw [ite_eq_right hlt, ite_eq_left (by omega), heq]; exact hb.symm
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    · simp only [↓reduceIte, Bool.toNat_true]
      refine ⟨by omega, by rw [hrank_succ, hones, hb]; simp, hs1_fr, fun a h1 h2 => ?_,
        fun q' hq' => ?_, fun q' hq' hlt' => ?_⟩
      · rw [Function.update_of_ne (fun heq => h1
          ⟨by rw [heq]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _,
           by rw [heq]; exact Nat.add_lt_add_left hq_blk _⟩)]
        exact hs1_frame a h1 h2
      · by_cases hqq' : q' = q
        · subst hqq'
          rw [Function.update_self]
          refine ⟨hor_lt, fun i hi => ?_⟩
          rw [nat_or_shift_one_testBit, (hbits q hq).2 i hi]
          by_cases hir : i = r
          · subst hir
            simp only [decide_true, Bool.or_true, hqL_add, Nat.lt_succ_self, ↓reduceIte]
            exact hb.symm
          · have hne_pos : q * e.L + i ≠ pos := by omega
            simp only [decide_eq_false hir, Bool.or_false]
            by_cases hlt : q * e.L + i < pos
            · rw [ite_eq_left hlt, ite_eq_left (by omega)]
            · rw [ite_eq_right hlt, ite_eq_right (by omega)]
        · rw [Function.update_of_ne (by omega), hs1_bits q' hq']
          refine ⟨(hbits q' hq').1, fun i hi => ?_⟩
          rw [(hbits q' hq').2 i hi]
          have hne_pos : q' * e.L + i ≠ pos := by
            intro heq
            have hqeq : q' = pos / e.L := by
              have h1 : (q' * e.L + i) / e.L = q' := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hL_pos,
                  Nat.div_eq_of_lt hi, Nat.zero_add]
              rw [heq] at h1; exact h1.symm
            exact hqq' hqeq
          by_cases hlt : q' * e.L + i < pos
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      · have := hmul q' hq'; rw [Function.update_of_ne (by omega)]
        exact hs1_br q' hq' hlt'
  have hinit : Inv e.n (0, 0) s₀ := by
    refine ⟨Nat.zero_add _, by rw [wmRank1_zero], rfl, fun _ _ _ => rfl, fun q hq => ?_,
      fun _ _ h => by omega⟩
    rw [hzero q hq]
    exact ⟨Nat.two_pow_pos _, fun i _ => by simp⟩
  have hsafe := iterationSafe_of_stepInv packBitsStep PackBitsStepSafe w e Inv
    (fun rem st s hI => let h := hstep rem st s hI; ⟨h.1, h.2.2⟩) hinit
  have hvh := validHistory_iterate_wm packBitsStep w e Inv
    (fun rem st s hI => (hstep rem st s hI).2) e.n (0, 0) s₀ hinit
  have hmc : memoryCost (iterate packBitsStep e e.n (0, 0)) s₀ ≤ 4 * e.n := by
    refine memoryCost_iterate_le_of packBitsStep 4 e (fun st s => ?_) e.n (0, 0) s₀
    unfold packBitsStep; dsimp only
    refine memoryCost_read_bind_le (k := 3) fun x s' => ?_
    rw [memoryCost_bind']
    have h1 : memoryCost
        (writeOptProg ((st.1 % e.L, e.bBR + (e.lvl * e.wordsB + st.1 / e.L)), st.2)) s' ≤ 1 := by
      rw [writeOptProg_eq_ite]; dsimp only
      exact memoryCost_ite_le
        (memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
        (by rw [memoryCost_pure]; decide)
    have h2 : ∀ s'', memoryCost
        (if ((x >>> (e.L - 1 - e.lvl)) &&& 1) = 1 then do
          let w ← Memory.read (e.bB + (e.lvl * e.wordsB + st.1 / e.L))
          Memory.write (e.bB + (e.lvl * e.wordsB + st.1 / e.L)) (w ||| (1 <<< (st.1 % e.L)))
          pure (st.1 + 1, st.2 + 1)
         else pure (st.1 + 1, st.2)) s'' ≤ 2 := fun s'' =>
      memoryCost_ite_le
        (memoryCost_read_bind_le (k := 1) fun _ _ =>
          memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
        (by rw [memoryCost_pure]; decide)
    have h2' := h2 ((Memory.spec 0).clientState s'
      (writeOptProg ((st.1 % e.L, e.bBR + (e.lvl * e.wordsB + st.1 / e.L)), st.2)))
    omega
  obtain ⟨hsum, hones', hfr', hframe', hbits', hbr'⟩ :=
    iterate_invariant_of packBitsStep e Inv (fun rem st s hI => (hstep rem st s hI).2.2) hinit
  have hpos_end :
      ((Memory.spec 0).clientResult s₀ (iterate packBitsStep e e.n (0, 0))).1 = e.n := by
    omega
  rw [hpos_end] at hones' hbits' hbr'
  refine ⟨hsafe, hvh, hmc, hones', hfr', hframe', fun q hq => ?_, hbr'⟩
  refine ⟨(hbits' q hq).1, fun i hi => ?_⟩
  rw [(hbits' q hq).2 i hi]
  by_cases hlt : q * e.L + i < e.n
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    have hlen_b : (wmBits e.L S e.lvl).length = e.n := by rw [length_wmBits, hn_eq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen_b]; omega)]
    rfl

/-- State of the stable level-partition pass. -/
@[ext]
structure PartState where
  /-- Input cursor `pos ≤ n`. -/
  pos : ℕ
  /-- Output cursor for `0`-bits (`≤ z_l`). -/
  c0 : ℕ
  /-- Output cursor for `1`-bits (`z_l ≤ c1 ≤ n`). -/
  c1 : ℕ
  deriving DecidableEq, Repr

/-- Faithful 3-word encoding of `PartState`. -/
word_enc_structure encPartState : PartState where
  pos : wordWords,
  c0 : wordWords,
  c1 : wordWords

/-- Registered `WordEncoding` for `PartState`. -/
instance instWordEncodingPartState : WordEncoding PartState := ⟨3, encPartState⟩

private def partLevelStep (x : WMLevelEnv × PartState) : Memory.Prog PartState := do
  let e := x.1
  let st := x.2
  let shift := e.L - 1 - e.lvl
  let y ← Memory.read (e.bCur + st.pos)
  if ((y >>> shift) &&& 1) = 0 then
    Memory.write (e.bNxt + st.c0) y
    pure ⟨st.pos + 1, st.c0 + 1, st.c1⟩
  else
    Memory.write (e.bNxt + st.c1) y
    pure ⟨st.pos + 1, st.c0, st.c1 + 1⟩

private abbrev PartLevelStepSafe (w : ℕ) (x : WMLevelEnv × PartState)
    (_ : Memory.State) : Prop :=
  let e := x.1
  let st := x.2
  e.lvl + 1 ≤ e.L ∧ Fits w 1 ∧ Fits w (e.bCur + st.pos) ∧ Fits w (e.bNxt + st.c0) ∧
  Fits w (e.bNxt + st.c1) ∧ Fits w (st.pos + 1) ∧ Fits w (st.c0 + 1) ∧ Fits w (st.c1 + 1)

private theorem partLevelStep_realizes :
    Realizes .exact partLevelStep (appendWords encWMLevelEnv encPartState) encPartState
      PartLevelStepSafe (fun _ _ => 0) := by
  unfold partLevelStep
  realize
  all_goals
    rcases h with ⟨hlv, h1, hCur, hN0, hN1, hp1, hc0, hc1⟩
    first
    | assumption
    | omega

private theorem partLevel_spec {w : ℕ} (e : WMLevelEnv) (S : List ℕ) (s₀ : Memory.State)
    (hn_eq : S.length = e.n) (hlvl : e.lvl < e.L)
    (hcur_fr : e.bCur + e.n ≤ s₀.frontier) (hnxt_fr : e.bNxt + e.n ≤ s₀.frontier)
    (hdisj : e.bCur + e.n ≤ e.bNxt ∨ e.bNxt + e.n ≤ e.bCur)
    (hfit_fr : Fits w s₀.frontier) (hfit_pow : Fits w (2 ^ e.L)) (hfit1 : Fits w 1)
    (hS_lt : ∀ y ∈ S, y < 2 ^ e.L)
    (hcur : ∀ (pos : ℕ) (hpos : pos < e.n),
      s₀.mem (e.bCur + pos) =
        ((wmLevel e.L S e.lvl)[pos]'(by rw [length_wmLevel, hn_eq]; exact hpos)).2) :
    let z := wmZeros e.L S e.lvl
    let p := iterate partLevelStep e e.n ⟨0, 0, z⟩
    let s' := (Memory.spec 0).clientState s₀ p
    iterationSafe partLevelStep PartLevelStepSafe w e e.n ⟨0, 0, z⟩ s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 2 * e.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(e.bNxt ≤ a ∧ a < e.bNxt + e.n) → s'.mem a = s₀.mem a) ∧
      memSlice s'.mem e.bNxt e.n = (wmLevel e.L S (e.lvl + 1)).map Prod.snd := by
  let z := wmZeros e.L S e.lvl
  have hz_len : z = ((wmLevel e.L S e.lvl).filter (fun p => !wmBit e.L e.lvl p.2)).length := by
    dsimp only [z]
    rw [wmZeros_eq_count, wmBits_eq_map, List.count_eq_length_filter, List.filter_map,
      List.length_map]
    simp only [beq_false]; rfl
  have hsum_flt : ((wmLevel e.L S e.lvl).filter (fun p => !wmBit e.L e.lvl p.2)).length +
      ((wmLevel e.L S e.lvl).filter (fun p => wmBit e.L e.lvl p.2)).length = e.n := by
    have hlen : (wmLevel e.L S (e.lvl + 1)).length = e.n := by rw [length_wmLevel, hn_eq]
    rw [wmLevel_succ, List.length_append] at hlen; exact hlen
  have h1_len : e.n - z =
      ((wmLevel e.L S e.lvl).filter (fun p => wmBit e.L e.lvl p.2)).length := by omega
  have hz_le : z ≤ e.n := by omega
  let Inv : ℕ → PartState → Memory.State → Prop := fun rem st s =>
    st.pos + rem = e.n ∧
    st.c0 = (((wmLevel e.L S e.lvl).take st.pos).filter (fun p => !wmBit e.L e.lvl p.2)).length ∧
    st.c1 =
      z + (((wmLevel e.L S e.lvl).take st.pos).filter (fun p => wmBit e.L e.lvl p.2)).length ∧
    st.c0 ≤ z ∧ st.c1 ≤ e.n ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(e.bNxt ≤ a ∧ a < e.bNxt + e.n) → s.mem a = s₀.mem a) ∧
    memSlice s.mem e.bNxt st.c0 =
      (((wmLevel e.L S e.lvl).take st.pos).filter (fun p => !wmBit e.L e.lvl p.2)).map Prod.snd ∧
    memSlice s.mem (e.bNxt + z) (st.c1 - z) =
      (((wmLevel e.L S e.lvl).take st.pos).filter (fun p => wmBit e.L e.lvl p.2)).map Prod.snd
  have hstep : ∀ rem st s, Inv (rem + 1) st s →
      PartLevelStepSafe w (e, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (partLevelStep (e, st))) ∧
      Inv rem ((Memory.spec 0).clientResult s (partLevelStep (e, st)))
              ((Memory.spec 0).clientState s (partLevelStep (e, st))) := by
    intro rem st s ⟨hsum, hc0_eq, hc1_eq, hc0_le, hc1_le, hsfr, hframe, hsl0, hsl1⟩
    have hpos : st.pos < e.n := by omega
    have hlen_lvl : (wmLevel e.L S e.lvl).length = e.n := by rw [length_wmLevel, hn_eq]
    set item := (wmLevel e.L S e.lvl)[st.pos]'(by rw [hlen_lvl]; exact hpos)
    have htake : (wmLevel e.L S e.lvl).take (st.pos + 1) =
        (wmLevel e.L S e.lvl).take st.pos ++ [item] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hlen_lvl]; exact hpos)]; rfl
    have hy_eq : s.mem (e.bCur + st.pos) = item.2 := by
      rw [hframe _ (by omega)]; exact hcur st.pos hpos
    have hy_lt : item.2 < 2 ^ e.L := by
      have hmem : item ∈ wmLevel e.L S e.lvl := List.getElem_mem _
      have hmem0 : item ∈ wmLevel e.L S 0 := (wmLevel_perm e.L S e.lvl).mem_iff.mp hmem
      exact hS_lt item.2 (List.of_mem_zip hmem0).2
    have hbit_eq : ((item.2 >>> (e.L - 1 - e.lvl)) &&& 1) = (wmBit e.L e.lvl item.2).toNat := by
      rw [nat_shiftRight_and_one]; rfl
    have hflt_le : ∀ (p : ℕ × ℕ → Bool),
        (((wmLevel e.L S e.lvl).take (st.pos + 1)).filter p).length ≤
        ((wmLevel e.L S e.lvl).filter p).length := fun p => by
      have h1 : (wmLevel e.L S e.lvl) =
          (wmLevel e.L S e.lvl).take (st.pos + 1) ++ (wmLevel e.L S e.lvl).drop (st.pos + 1) :=
        (List.take_append_drop _ _).symm
      conv_rhs => rw [h1, List.filter_append, List.length_append]
      omega
    have hsafe : PartLevelStepSafe w (e, st) s := by
      dsimp only [PartLevelStepSafe]
      exact ⟨by omega, hfit1, hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
        hfit_fr.of_le (by omega), hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
        hfit_fr.of_le (by omega)⟩
    cases hb : wmBit e.L e.lvl item.2
    · have hc0_lt : st.c0 < z := by
        have h1 := hflt_le (fun p => !wmBit e.L e.lvl p.2)
        rw [htake, List.filter_append, List.length_append] at h1
        simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte, List.filter_nil,
          List.length_singleton] at h1
        omega
      have hcond : ((s.mem (e.bCur + st.pos) >>> (e.L - 1 - e.lvl)) &&& 1) = 0 := by
        rw [hy_eq, hbit_eq, hb]; rfl
      have hvh : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (partLevelStep (e, st))) := by
        unfold partLevelStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        rw [ite_eq_left hcond]
        exact validHistory_write_bind (by omega)
          (by rw [hy_eq]; exact hfit_pow.of_le (le_of_lt hy_lt))
          (validHistory_pure w _ _)
      have hres : (Memory.spec 0).clientResult s (partLevelStep (e, st)) =
          ⟨st.pos + 1, st.c0 + 1, st.c1⟩ := by
        unfold partLevelStep; dsimp only
        rw [clientResult_bind, clientState_read, clientResult_read, ite_eq_left hcond]; rfl
      have hst : (Memory.spec 0).clientState s (partLevelStep (e, st)) =
          ⟨Function.update s.mem (e.bNxt + st.c0) item.2, s.frontier⟩ := by
        unfold partLevelStep; dsimp only
        rw [clientState_bind, clientState_read, clientResult_read, ite_eq_left hcond,
          clientState_bind, clientState_write, clientState_pure, hy_eq]
      refine ⟨hsafe, hvh, ?_⟩
      rw [hres, hst]; dsimp only [Inv]
      refine ⟨by omega, ?_, ?_, by omega, hc1_le, hsfr,
        fun a ha => by rw [Function.update_of_ne (by omega)]; exact hframe a ha, ?_, ?_⟩
      · rw [htake, List.filter_append, List.length_append]
        simp [hb, hc0_eq]
      · rw [htake, List.filter_append, List.length_append]
        simp [hb, hc1_eq]
      · rw [memSlice_succ, Function.update_self,
          memSlice_congr (fun k hk => Function.update_of_ne (by omega) _ _), hsl0,
          htake, List.filter_append, List.map_append]
        simp [hb]
      · rw [memSlice_congr (fun k hk => Function.update_of_ne (by omega) _ _), hsl1,
          htake, List.filter_append, List.map_append]
        simp [hb]
    · have hc1_lt : st.c1 < e.n := by
        have h1 := hflt_le (fun p => wmBit e.L e.lvl p.2)
        rw [htake, List.filter_append, List.length_append] at h1
        simp only [List.filter_cons, hb, ↓reduceIte, List.filter_nil, List.length_singleton] at h1
        omega
      have hcond : ((s.mem (e.bCur + st.pos) >>> (e.L - 1 - e.lvl)) &&& 1) ≠ 0 := by
        rw [hy_eq, hbit_eq, hb]; decide
      have hvh : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (partLevelStep (e, st))) := by
        unfold partLevelStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        rw [ite_eq_right hcond]
        exact validHistory_write_bind (by omega)
          (by rw [hy_eq]; exact hfit_pow.of_le (le_of_lt hy_lt))
          (validHistory_pure w _ _)
      have hres : (Memory.spec 0).clientResult s (partLevelStep (e, st)) =
          ⟨st.pos + 1, st.c0, st.c1 + 1⟩ := by
        unfold partLevelStep; dsimp only
        rw [clientResult_bind, clientState_read, clientResult_read, ite_eq_right hcond]; rfl
      have hst : (Memory.spec 0).clientState s (partLevelStep (e, st)) =
          ⟨Function.update s.mem (e.bNxt + st.c1) item.2, s.frontier⟩ := by
        unfold partLevelStep; dsimp only
        rw [clientState_bind, clientState_read, clientResult_read, ite_eq_right hcond,
          clientState_bind, clientState_write, clientState_pure, hy_eq]
      refine ⟨hsafe, hvh, ?_⟩
      rw [hres, hst]; dsimp only [Inv]
      refine ⟨by omega, ?_, ?_, hc0_le, by omega, hsfr,
        fun a ha => by rw [Function.update_of_ne (by omega)]; exact hframe a ha, ?_, ?_⟩
      · rw [htake, List.filter_append, List.length_append]
        simp [hb, hc0_eq]
      · rw [htake, List.filter_append, List.length_append]
        simp [hb, hc1_eq]; omega
      · rw [memSlice_congr (fun k hk => Function.update_of_ne (by omega) _ _), hsl0,
          htake, List.filter_append, List.map_append]
        simp [hb]
      · have hsub : st.c1 + 1 - z = (st.c1 - z) + 1 := by omega
        have hidx : e.bNxt + z + (st.c1 - z) = e.bNxt + st.c1 := by omega
        rw [hsub, memSlice_succ, hidx, Function.update_self,
          memSlice_congr (fun k hk => Function.update_of_ne (by omega) _ _), hsl1,
          htake, List.filter_append, List.map_append]
        simp [hb]
  have hinit : Inv e.n ⟨0, 0, z⟩ s₀ := by
    refine ⟨Nat.zero_add _, by simp, by simp, Nat.zero_le _, hz_le, rfl, fun _ _ => rfl,
      by simp [memSlice_zero], by simp [memSlice_zero]⟩
  have hsafe := iterationSafe_of_stepInv partLevelStep PartLevelStepSafe w e Inv
    (fun rem st s hI => let h := hstep rem st s hI; ⟨h.1, h.2.2⟩) hinit
  have hvh := validHistory_iterate_wm partLevelStep w e Inv
    (fun rem st s hI => (hstep rem st s hI).2) e.n ⟨0, 0, z⟩ s₀ hinit
  have hmc : memoryCost (iterate partLevelStep e e.n ⟨0, 0, z⟩) s₀ ≤ 2 * e.n := by
    refine memoryCost_iterate_le_of partLevelStep 2 e (fun st s => ?_) e.n ⟨0, 0, z⟩ s₀
    unfold partLevelStep; dsimp only
    exact memoryCost_read_bind_le (k := 1) fun _ _ =>
      memoryCost_ite_le
        (memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
        (memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
  obtain ⟨hsum, hc0', hc1', _, _, hfr', hframe', hsl0', hsl1'⟩ :=
    iterate_invariant_of partLevelStep e Inv (fun rem st s hI => (hstep rem st s hI).2.2) hinit
  have hpos_end :
      ((Memory.spec 0).clientResult s₀ (iterate partLevelStep e e.n ⟨0, 0, z⟩)).pos =
        e.n := by omega
  have htake_all : (wmLevel e.L S e.lvl).take e.n = wmLevel e.L S e.lvl :=
    List.take_of_length_le (by rw [length_wmLevel, hn_eq])
  dsimp only [z] at hpos_end hc0' hc1' hsl0' hsl1'
  rw [hpos_end, htake_all] at hc0' hc1' hsl0' hsl1'
  have hc0_z :
      ((Memory.spec 0).clientResult s₀ (iterate partLevelStep e e.n ⟨0, 0, z⟩)).c0 = z := by
    dsimp only [z]; rw [hc0', ← hz_len]
  have hc1_n :
      ((Memory.spec 0).clientResult s₀ (iterate partLevelStep e e.n ⟨0, 0, z⟩)).c1 = e.n := by
    dsimp only [z]; rw [hc1', ← h1_len]; omega
  dsimp only [z] at hc0_z hc1_n
  rw [hc0_z] at hsl0'
  rw [hc1_n] at hsl1'
  refine ⟨hsafe, hvh, hmc, hfr', hframe', ?_⟩
  have hn_split : e.n = z + (e.n - z) := by omega
  conv_lhs => arg 3; rw [hn_split]
  rw [memSlice_add, hsl0', hsl1', ← List.map_append]
  rfl

/-! ## Level Builder and Full `buildWMProg` -/

private def buildLevelStep (x : WMLevelEnv × ℕ) : Memory.Prog ℕ := do
  let e0 := x.1
  let lvl := x.2
  let e : WMLevelEnv := ⟨e0.n, e0.L, e0.wordsB, e0.bB, e0.bBR, e0.bZ, e0.bCur, e0.bNxt, lvl⟩
  let r ← iterate packBitsStep e e.n (0, 0)
  let ones := r.2
  let z := e.n - ones
  Memory.write (e.bZ + lvl) z
  let _ ← writeOptProg ((e.n % e.L, e.bBR + (lvl * e.wordsB + e.n / e.L)), ones)
  let _ ← iterate partLevelStep e e.n ⟨0, 0, z⟩
  let _ ← iterate copyWordsStep (e.bNxt, e.bCur) e.n 0
  pure (lvl + 1)

private abbrev BuildLevelStepSafe (w : ℕ) (x : WMLevelEnv × ℕ) (s : Memory.State) : Prop :=
  let e0 := x.1
  let lvl := x.2
  let e : WMLevelEnv := ⟨e0.n, e0.L, e0.wordsB, e0.bB, e0.bBR, e0.bZ, e0.bCur, e0.bNxt, lvl⟩
  let r := (Memory.spec 0).clientResult s (iterate packBitsStep e e.n (0, 0))
  let s1 := (Memory.spec 0).clientState s (iterate packBitsStep e e.n (0, 0))
  let z := e.n - r.2
  let s2 : Memory.State := ⟨Function.update s1.mem (e.bZ + lvl) z, s1.frontier⟩
  let s2' := (Memory.spec 0).clientState s2
    (writeOptProg ((e.n % e.L, e.bBR + (lvl * e.wordsB + e.n / e.L)), r.2))
  let s3 := (Memory.spec 0).clientState s2' (iterate partLevelStep e e.n ⟨0, 0, z⟩)
  e.L ≠ 0 ∧ r.2 ≤ e.n ∧ Fits w 0 ∧ Fits w (e.bZ + lvl) ∧ Fits w (lvl + 1) ∧
  Fits w (e.bBR + (lvl * e.wordsB + e.n / e.L)) ∧
  iterationSafe packBitsStep PackBitsStepSafe w e e.n (0, 0) s ∧
  iterationSafe partLevelStep PartLevelStepSafe w e e.n ⟨0, 0, z⟩ s2' ∧
  iterationSafe copyWordsStep CopyWordsSafe w (e.bNxt, e.bCur) e.n 0 s3

private theorem buildLevelStep_realizes :
    Realizes .exact buildLevelStep (appendWords encWMLevelEnv wordWords) wordWords
      BuildLevelStepSafe (fun _ _ => 0) := by
  unfold buildLevelStep
  realize [packBitsStep_realizes, writeOptProg_realizes, partLevelStep_realizes,
    copyWordsStep_realizes]
  all_goals
    rcases h with ⟨hL, hone, h0, hZ, hlv1, hBR, hPack, hPart, hCopy⟩
    first
    | assumption
    | exact iterationSafe_map_wm (f := fun d' : WMLevelEnv × ℕ =>
        (⟨d'.1.n, d'.1.L, d'.1.wordsB, d'.1.bB, d'.1.bBR, d'.1.bZ, d'.1.bCur, d'.1.bNxt,
          d'.2⟩ : WMLevelEnv))
        packBitsStep PackBitsStepSafe w _ d.1.n (0, 0) s hPack
    | exact iterationSafe_map_wm
        (f := fun d' : (((WMLevelEnv × ℕ) × (ℕ × ℕ)) × Unit) × ℕ =>
          (⟨d'.1.1.1.1.n, d'.1.1.1.1.L, d'.1.1.1.1.wordsB, d'.1.1.1.1.bB, d'.1.1.1.1.bBR,
            d'.1.1.1.1.bZ, d'.1.1.1.1.bCur, d'.1.1.1.1.bNxt, d'.1.1.1.2⟩ : WMLevelEnv))
        partLevelStep PartLevelStepSafe w _ d.1.n _ _ hPart
    | (apply iterationSafe_map_wm
        (f := fun d' : ((((WMLevelEnv × ℕ) × (ℕ × ℕ)) × Unit) × ℕ) × PartState =>
          (d'.1.1.1.1.1.bNxt, d'.1.1.1.1.1.bCur))
        copyWordsStep CopyWordsSafe; exact hCopy)

private def allocWMProg (args : WMArgs) : Memory.Prog (WMWork × (ℕ × ℕ)) := do
  let totB := args.L * args.wordsB
  let bPop ← Memory.allocDirty args.powH
  let bB ← Memory.allocDirty totB
  let bBR ← Memory.allocDirty totB
  let bZ ← Memory.allocDirty args.L
  let bDbot ← Memory.allocDirty args.n
  let bCur ← Memory.allocDirty args.n
  let bNxt ← Memory.allocDirty args.n
  pure (⟨args.n, args.L, args.h, args.powH, args.powH - 1, args.wordsB,
    bPop, bB, bBR, bZ, bDbot⟩, (bCur, bNxt))

private theorem allocWMProg_realizes :
    Realizes .exact allocWMProg encWMArgs
      (appendWords encWMWork (appendWords wordWords wordWords))
      (fun w args _ => 1 ≤ args.powH ∧ Fits w (args.L * args.wordsB)) (fun _ _ => 0) := by
  unfold allocWMProg
  realize
  all_goals
    rcases h with ⟨h1, h2⟩
    assumption

/-- Build the `O(n)`-word packed Wavelet Matrix for `S[0..n)` at `args.bS` in `O(n log n)` memory
operations, initializing `bDbot[0..n)` to `n`. -/
def buildWMProg (args : WMArgs) : Memory.Prog WMWork := do
  let totB := args.L * args.wordsB
  let r ← allocWMProg args
  let wm := r.1
  let bCur := r.2.1
  let bNxt := r.2.2
  let _ ← iterate popTblStep wm.bPop args.powH 0
  let _ ← iterate fillConstStep (wm.bB, 0) totB 0
  let _ ← iterate copyWordsStep (args.bS, bCur) args.n 0
  let _ ← iterate fillConstStep (wm.bDbot, args.n) args.n 0
  let env : WMLevelEnv := ⟨args.n, args.L, args.wordsB, wm.bB, wm.bBR, wm.bZ, bCur, bNxt, 0⟩
  let _ ← iterate buildLevelStep env args.L 0
  pure wm

/-- Domain predicate for `buildWMProg`. -/
def BuildWMSafe (w : ℕ) (args : WMArgs) (s₀ : Memory.State) : Prop :=
  let totB := args.L * args.wordsB
  let r := (Memory.spec 0).clientResult s₀ (allocWMProg args)
  let sA := (Memory.spec 0).clientState s₀ (allocWMProg args)
  let wm := r.1
  let bCur := r.2.1
  let bNxt := r.2.2
  let s1 := (Memory.spec 0).clientState sA (iterate popTblStep wm.bPop args.powH 0)
  let s1b := (Memory.spec 0).clientState s1 (iterate fillConstStep (wm.bB, 0) totB 0)
  let s2 := (Memory.spec 0).clientState s1b (iterate copyWordsStep (args.bS, bCur) args.n 0)
  let s3 := (Memory.spec 0).clientState s2 (iterate fillConstStep (wm.bDbot, args.n) args.n 0)
  let env : WMLevelEnv := ⟨args.n, args.L, args.wordsB, wm.bB, wm.bBR, wm.bZ, bCur, bNxt, 0⟩
  1 ≤ args.powH ∧ Fits w totB ∧
  iterationSafe popTblStep PopTblStepSafe w wm.bPop args.powH 0 sA ∧
  iterationSafe fillConstStep FillConstSafe w (wm.bB, 0) totB 0 s1 ∧
  iterationSafe copyWordsStep CopyWordsSafe w (args.bS, bCur) args.n 0 s1b ∧
  iterationSafe fillConstStep FillConstSafe w (wm.bDbot, args.n) args.n 0 s2 ∧
  iterationSafe buildLevelStep BuildLevelStepSafe w env args.L 0 s3

private theorem popTblStep_cost_pos (x : ℕ × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (popTblStep x) s := by
  rw [popTblStep_eq_ite]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write]; omega
  · rw [memoryCost_bind', memoryCost_read]; omega

private theorem buildLevelStep_cost_pos (x : WMLevelEnv × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (buildLevelStep x) s := by
  unfold buildLevelStep; dsimp only
  rw [memoryCost_bind', memoryCost_bind', memoryCost_write]
  omega

private theorem buildWMProg_realizes_work :
    Realizes .exact buildWMProg encWMArgs encWMWork BuildWMSafe (fun d _ => d.powH + d.L) := by
  unfold buildWMProg
  realize [allocWMProg_realizes, popTblStep_realizes, copyWordsStep_realizes,
    fillConstStep_realizes, buildLevelStep_realizes]
  all_goals
    rcases h with ⟨hpow1, htot, h1, h1b, h2, h3, h4⟩
    first
    | exact hpow1
    | exact htot
    | exact Nat.add_le_add (iterationWork_zero _ _ _ _ _).le (iterationWork_zero _ _ _ _ _).le
    | exact iterationSafe_map_wm
        (f := fun d' : WMArgs × (WMWork × (ℕ × ℕ)) => d'.2.1.bPop)
        popTblStep PopTblStepSafe w _ d.powH 0 _ h1
    | exact iterationSafe_map_wm
        (f := fun d' : (WMArgs × (WMWork × (ℕ × ℕ))) × ℕ => (d'.1.2.1.bB, 0))
        fillConstStep FillConstSafe w _ (d.L * d.wordsB) 0 _ h1b
    | exact iterationSafe_map_wm
        (f := fun d' : ((WMArgs × (WMWork × (ℕ × ℕ))) × ℕ) × ℕ =>
          (d'.1.1.1.bS, d'.1.1.2.2.1))
        copyWordsStep CopyWordsSafe w _ d.n 0 _ h2
    | exact iterationSafe_map_wm
        (f := fun d' : (((WMArgs × (WMWork × (ℕ × ℕ))) × ℕ) × ℕ) × ℕ =>
          (d'.1.1.1.2.1.bDbot, d'.1.1.1.1.n))
        fillConstStep FillConstSafe w _ d.n 0 _ h3
    | (apply iterationSafe_map_wm
        (f := fun d' : ((((WMArgs × (WMWork × (ℕ × ℕ))) × ℕ) × ℕ) × ℕ) × ℕ =>
          (⟨d'.1.1.1.1.1.n, d'.1.1.1.1.1.L, d'.1.1.1.1.1.wordsB,
            d'.1.1.1.1.2.1.bB, d'.1.1.1.1.2.1.bBR, d'.1.1.1.1.2.1.bZ,
            d'.1.1.1.1.2.2.1, d'.1.1.1.1.2.2.2, 0⟩ : WMLevelEnv))
        buildLevelStep BuildLevelStepSafe; exact h4)

/-- Word-RAM realization certificate for `buildWMProg` (`work = 0`). -/
theorem buildWMProg_realizes :
    Realizes .exact buildWMProg encWMArgs encWMWork BuildWMSafe (fun _ _ => 0) :=
  buildWMProg_realizes_work.mono_mul 2 fun args s => by
    unfold buildWMProg; dsimp only
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_bind', memoryCost_pure]
    have hle1 := iterationWork_zero_le popTblStep popTblStep_cost_pos
      ((Memory.spec 0).clientResult s (allocWMProg args)).1.bPop args.powH 0
      ((Memory.spec 0).clientState s (allocWMProg args))
    have hle2 := iterationWork_zero_le buildLevelStep buildLevelStep_cost_pos
      ⟨args.n, args.L, args.wordsB,
        ((Memory.spec 0).clientResult s (allocWMProg args)).1.bB,
        ((Memory.spec 0).clientResult s (allocWMProg args)).1.bBR,
        ((Memory.spec 0).clientResult s (allocWMProg args)).1.bZ,
        ((Memory.spec 0).clientResult s (allocWMProg args)).2.1,
        ((Memory.spec 0).clientResult s (allocWMProg args)).2.2, 0⟩ args.L 0
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState
            ((Memory.spec 0).clientState
              ((Memory.spec 0).clientState s (allocWMProg args))
              (iterate popTblStep
                ((Memory.spec 0).clientResult s (allocWMProg args)).1.bPop args.powH 0))
            (iterate fillConstStep
              (((Memory.spec 0).clientResult s (allocWMProg args)).1.bB, 0)
              (args.L * args.wordsB) 0))
          (iterate copyWordsStep
            (args.bS, ((Memory.spec 0).clientResult s (allocWMProg args)).2.1) args.n 0))
        (iterate fillConstStep
          (((Memory.spec 0).clientResult s (allocWMProg args)).1.bDbot, args.n) args.n 0))
    rw [iterationWork_zero] at hle1 hle2
    omega

/-- **End-to-end correctness and `O(n log n)`-time / `O(n)`-space complexity of `buildWMProg`:**
for any sequence `S` of length `n = args.n > 0` with `∀ y ∈ S, y < 2 ^ args.L`,
`L = wmLevels n`, `h = wmHalfBits L`, `powH = 2 ^ h`, `wordsB = n / L + 1`:
1. `buildWMProg` is safe (`BuildWMSafe`) and produces a `ValidHistory`;
2. it allocates `≤ 10 * n` words (`s'.frontier ≤ s₀.frontier + 10 * n`);
3. it preserves all memory at addresses `< s₀.frontier`;
4. the returned `WMWork` satisfies `WMValid wm S s'` and `s'.mem (wm.bDbot + bpos) = n` for
   `bpos < n`;
5. total memory cost is `≤ 10 * n * (L + 1) + 10`. -/
theorem buildWMProg_spec {w : ℕ} (args : WMArgs) (S : List ℕ) (s₀ : Memory.State)
    (hn_eq : S.length = args.n) (hn_pos : 0 < args.n)
    (hL_eq : args.L = wmLevels args.n) (hh_eq : args.h = wmHalfBits args.L)
    (hpowH : args.powH = 2 ^ args.h) (hwordsB : args.wordsB = args.n / args.L + 1)
    (hS_lt : ∀ y ∈ S, y < 2 ^ args.L)
    (hbS : args.bS + args.n ≤ s₀.frontier)
    (hS_mem : ∀ (i : ℕ) (hi : i < args.n), s₀.mem (args.bS + i) = S[i]'(by omega))
    (hfit_end : Fits w (s₀.frontier + 10 * args.n))
    (hfit_pow : Fits w (2 ^ args.L)) (hfit1 : Fits w 1) :
    let wm := (Memory.spec 0).clientResult s₀ (buildWMProg args)
    let s' := (Memory.spec 0).clientState s₀ (buildWMProg args)
    BuildWMSafe w args s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (buildWMProg args)) ∧
      memoryCost (buildWMProg args) s₀ ≤ 10 * args.n * (args.L + 1) + 10 ∧
      s'.frontier ≤ s₀.frontier + 10 * args.n ∧
      (∀ a < s₀.frontier, s'.mem a = s₀.mem a) ∧
      WMValid wm S s' ∧
      (∀ bpos < args.n, s'.mem (wm.bDbot + bpos) = args.n) ∧
      wm.L = args.L ∧ wm.bPop = s₀.frontier := by
  have hL_pos : 0 < args.L := by rw [hL_eq]; exact wmLevels_pos args.n
  have hL_le_n : args.L ≤ args.n := by rw [hL_eq]; exact wmLevels_le_self hn_pos
  have hn_le_pow : args.n ≤ 2 ^ args.L := by rw [hL_eq]; exact le_two_pow_wmLevels args.n
  have hpowH_pos : 1 ≤ args.powH := by rw [hpowH]; exact Nat.one_le_two_pow
  have hpowH_le : args.powH ≤ 2 * args.n := by
    rw [hpowH, hh_eq, hL_eq]; exact two_pow_wmHalfBits_le hn_pos
  have htotB_pos : 0 < args.L * args.wordsB :=
    Nat.mul_pos hL_pos (by rw [hwordsB]; exact Nat.succ_pos _)
  set totB := args.L * args.wordsB with htotB_eq
  have htotB_le : totB ≤ 2 * args.n := by
    rw [htotB_eq, hwordsB, Nat.mul_add, Nat.mul_one]
    have h1 : args.L * (args.n / args.L) ≤ args.n := Nat.mul_div_le args.n args.L
    omega
  set bPop := s₀.frontier with hbPop_eq
  set bB := bPop + args.powH with hbB_eq
  set bBR := bB + totB with hbBR_eq
  set bZ := bBR + totB with hbZ_eq
  set bDbot := bZ + args.L with hbDbot_eq
  set bCur := bDbot + args.n with hbCur_eq
  set bNxt := bCur + args.n with hbNxt_eq
  set frA := bNxt + args.n with hfrA_eq
  have hfrA_le : frA ≤ s₀.frontier + 10 * args.n := by omega
  have hfit_frA : Fits w frA := hfit_end.of_le hfrA_le
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  let sA : Memory.State := ⟨s₀.mem, frA⟩
  -- Phase 1: popTbl
  obtain ⟨hs1, hv1, hmc1, hfr1, hframe1, hpop1⟩ :=
    buildPopTbl_spec (w := w) bPop args.powH sA (by dsimp only [sA]; omega) hfit_frA hfit1
  let s1 := (Memory.spec 0).clientState sA (iterate popTblStep bPop args.powH 0)
  -- Phase 1b: zero bB[0..totB)
  obtain ⟨hs1b, hv1b, hmc1b, hfr1b, hframe1b, hzero1b⟩ :=
    fillConst_spec (w := w) bB 0 totB s1 (by rw [hfr1]; dsimp only [sA]; omega)
      (by rw [hfr1]; exact hfit_frA) hfit0
  let s1b := (Memory.spec 0).clientState s1 (iterate fillConstStep (bB, 0) totB 0)
  have hs1b_S : ∀ (i : ℕ) (hi : i < args.n), s1b.mem (args.bS + i) = S[i]'(by omega) :=
    fun i hi => by
      rw [hframe1b _ (by omega), hframe1 _ (by omega)]; exact hS_mem i hi
  -- Phase 2: copy S -> bCur
  obtain ⟨hs2, hv2, hmc2, hfr2, hframe2, hcp2⟩ :=
    copyWords_spec (w := w) args.bS bCur args.n s1b
      (by rw [hfr1b, hfr1]; dsimp only [sA]; omega)
      (by rw [hfr1b, hfr1]; dsimp only [sA]; omega)
      (Or.inl (by omega))
      (by rw [hfr1b, hfr1]; exact hfit_frA)
      (fun i hi => by
        rw [hs1b_S i hi]; exact hfit_pow.of_le (le_of_lt (hS_lt _ (List.getElem_mem _))))
  let s2 := (Memory.spec 0).clientState s1b (iterate copyWordsStep (args.bS, bCur) args.n 0)
  -- Phase 3: fill bDbot with n
  obtain ⟨hs3, hv3, hmc3, hfr3, hframe3, hfl3⟩ :=
    fillConst_spec (w := w) bDbot args.n args.n s2
      (by rw [hfr2, hfr1b, hfr1]; dsimp only [sA]; omega)
      (by rw [hfr2, hfr1b, hfr1]; exact hfit_frA)
      (hfit_frA.of_le (by omega))
  let s3 := (Memory.spec 0).clientState s2 (iterate fillConstStep (bDbot, args.n) args.n 0)
  -- Phase 4: build L levels
  let env : WMLevelEnv := ⟨args.n, args.L, args.wordsB, bB, bBR, bZ, bCur, bNxt, 0⟩
  let InvL : ℕ → ℕ → Memory.State → Prop := fun rem lvl s =>
    lvl + rem = args.L ∧ s.frontier = frA ∧
    (∀ a < bB, s.mem a = s3.mem a) ∧
    (∀ a, bDbot ≤ a → a < bDbot + args.n → s.mem a = args.n) ∧
    (∀ l, lvl ≤ l → l < args.L → ∀ q < args.wordsB,
      s.mem (bB + (l * args.wordsB + q)) = 0) ∧
    (∀ l < lvl, ∀ q < args.wordsB,
      s.mem (bB + (l * args.wordsB + q)) < 2 ^ args.L ∧
      ∀ i < args.L, (s.mem (bB + (l * args.wordsB + q))).testBit i =
        (wmBits args.L S l).getD (q * args.L + i) false) ∧
    (∀ l < lvl, ∀ q < args.wordsB, q * args.L ≤ args.n →
      s.mem (bBR + (l * args.wordsB + q)) = wmRank1 args.L S l (q * args.L)) ∧
    (∀ l < lvl, s.mem (bZ + l) = wmZeros args.L S l) ∧
    (∀ (pos : ℕ) (hpos : pos < args.n),
      s.mem (bCur + pos) =
        ((wmLevel args.L S lvl)[pos]'(by rw [length_wmLevel, hn_eq]; exact hpos)).2)
  have hmul_tot : ∀ l < args.L, ∀ q < args.wordsB, l * args.wordsB + q < totB :=
    fun l hl q hq => by
      have h1 : (l + 1) * args.wordsB ≤ args.L * args.wordsB := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; exact lt_of_lt_of_le (by omega) h1
  have hstepL : ∀ rem lvl s, InvL (rem + 1) lvl s →
      BuildLevelStepSafe w (env, lvl) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (buildLevelStep (env, lvl))) ∧
      memoryCost (buildLevelStep (env, lvl)) s ≤ 8 * args.n + 2 ∧
      InvL rem ((Memory.spec 0).clientResult s (buildLevelStep (env, lvl)))
               ((Memory.spec 0).clientState s (buildLevelStep (env, lvl))) := by
    intro rem lvl s ⟨hsum, hsfr, hpre, hdbot, hzero_hi, hbits_lo, hbr_lo, hz_lo, hcur_lvl⟩
    have hlvl : lvl < args.L := by omega
    let e : WMLevelEnv := ⟨args.n, args.L, args.wordsB, bB, bBR, bZ, bCur, bNxt, lvl⟩
    have hblk_le : (lvl + 1) * args.wordsB ≤ totB := Nat.mul_le_mul_right _ (by omega)
    have hblk_end : (lvl + 1) * args.wordsB = lvl * args.wordsB + args.wordsB := by
      rw [Nat.add_mul, Nat.one_mul]
    -- 4a: packBits
    obtain ⟨hsP, hvP, hmcP, honesP, hfrP, hframeP, hbitsP, hbrP⟩ :=
      packBits_spec (w := w) e S s hn_eq hL_pos hlvl hwordsB (le_refl bBR)
        (Or.inl (by dsimp only [e]; omega))
        (by rw [hsfr]; dsimp only [e]; omega)
        (by rw [hsfr]; dsimp only [e]; omega)
        (hsfr.symm ▸ hfit_frA) hfit_pow hfit1 hcur_lvl (hzero_hi lvl le_rfl hlvl)
    dsimp only [e] at honesP hfrP hframeP hbitsP hbrP hmcP
    let rP := (Memory.spec 0).clientResult s (iterate packBitsStep e args.n (0, 0))
    let sP := (Memory.spec 0).clientState s (iterate packBitsStep e args.n (0, 0))
    have hones_le : rP.2 ≤ args.n := by
      rw [honesP, wmRank1_eq_count]
      exact List.count_le_length.trans (by rw [List.length_take, length_wmBits, hn_eq]; omega)
    have hz_eq : args.n - rP.2 = wmZeros args.L S lvl := by
      rw [honesP]
      have hsumZ := wmRank0_add_wmRank1 args.L S lvl args.n (by rw [hn_eq])
      have hr0 : wmRank0 args.L S lvl args.n = wmZeros args.L S lvl := by
        rw [← hn_eq]; exact wmRank0_full args.L S lvl
      omega
    -- 4b: write bZ + lvl and optional bBR
    let sZ : Memory.State := ⟨Function.update sP.mem (bZ + lvl) (args.n - rP.2), sP.frontier⟩
    let sZ' := (Memory.spec 0).clientState sZ
      (writeOptProg ((args.n % args.L, bBR + (lvl * args.wordsB + args.n / args.L)), rP.2))
    have hq_end : args.n / args.L < args.wordsB := by rw [hwordsB]; omega
    have hmul_end : lvl * args.wordsB + args.n / args.L < totB := hmul_tot lvl hlvl _ hq_end
    have hsZ'_fr : sZ'.frontier = frA := by
      dsimp only [sZ', sZ]; rw [writeOptProg_eq_ite]; dsimp only
      split_ifs <;> exact hfrP.trans hsfr
    have hsZ'_ne : ∀ a, a ≠ bBR + (lvl * args.wordsB + args.n / args.L) →
        sZ'.mem a = sZ.mem a := fun a hne => by
      dsimp only [sZ']; rw [writeOptProg_eq_ite]; dsimp only
      split_ifs
      · exact Function.update_of_ne hne _ _
      · rfl
    have hsZ'_cur : ∀ (pos : ℕ) (hpos : pos < args.n),
        sZ'.mem (bCur + pos) =
          ((wmLevel args.L S lvl)[pos]'(by rw [length_wmLevel, hn_eq]; exact hpos)).2 := by
      intro pos hpos
      rw [hsZ'_ne _ (by omega)]
      dsimp only [sZ]
      rw [Function.update_of_ne (by omega), hframeP _ (by omega) (by omega)]
      exact hcur_lvl pos hpos
    -- 4c: partLevel
    obtain ⟨hsPt, hvPt, hmcPt, hfrPt, hframePt, hslicePt⟩ :=
      partLevel_spec (w := w) e S sZ' hn_eq hlvl
        (by rw [hsZ'_fr]; dsimp only [e]; omega)
        (by rw [hsZ'_fr])
        (Or.inl (le_refl bNxt)) (hsZ'_fr.symm ▸ hfit_frA) hfit_pow hfit1 hS_lt hsZ'_cur
    rw [← hz_eq] at hsPt hvPt hmcPt hfrPt hframePt hslicePt
    dsimp only [e] at hframePt hmcPt
    let sPt := (Memory.spec 0).clientState sZ'
      (iterate partLevelStep e args.n ⟨0, 0, args.n - rP.2⟩)
    -- 4d: copy bNxt -> bCur
    have hnxt_fit : ∀ i < args.n, Fits w (sPt.mem (bNxt + i)) := fun i hi => by
      have hi' : i < (memSlice sPt.mem bNxt args.n).length := by simp [hi]
      have hmem : sPt.mem (bNxt + i) ∈ (wmLevel args.L S (lvl + 1)).map Prod.snd := by
        rw [← hslicePt, ← getElem_memSlice sPt.mem bNxt args.n i hi']
        exact List.getElem_mem hi'
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hp_eq⟩ := hmem
      rw [← hp_eq]
      have hp0 : p ∈ wmLevel args.L S 0 := (wmLevel_perm args.L S (lvl + 1)).mem_iff.mp hp
      exact hfit_pow.of_le (le_of_lt (hS_lt p.2 (List.of_mem_zip hp0).2))
    obtain ⟨hsCp, hvCp, hmcCp, hfrCp, hframeCp, hcpCp⟩ :=
      copyWords_spec (w := w) bNxt bCur args.n sPt
        (by rw [hfrPt, hsZ'_fr])
        (by rw [hfrPt, hsZ'_fr]; omega)
        (Or.inr (le_refl bNxt))
        (by rw [hfrPt, hsZ'_fr]; exact hfit_frA) hnxt_fit
    let sEnd := (Memory.spec 0).clientState sPt (iterate copyWordsStep (bNxt, bCur) args.n 0)
    have hsafe : BuildLevelStepSafe w (env, lvl) s := by
      dsimp only [BuildLevelStepSafe, env]
      exact ⟨by omega, hones_le, hfit0, hfit_frA.of_le (by omega), hfit_frA.of_le (by omega),
        hfit_frA.of_le (by omega), hsP, hsPt, hsCp⟩
    have hvh : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (buildLevelStep (env, lvl))) := by
      unfold buildLevelStep; dsimp only [env]
      refine validHistory_bind_step hvP ?_
      refine validHistory_write_bind (by rw [hfrP, hsfr]; omega) (hfit_frA.of_le (by omega)) ?_
      refine validHistory_bind_step (by
        rw [writeOptProg_eq_ite]; dsimp only
        exact validHistory_ite
          (fun _ => validHistory_write_bind (by dsimp only [sZ]; rw [hfrP, hsfr]; omega)
            (hfit_frA.of_le (by change rP.2 ≤ frA; omega)) (validHistory_pure w _ _))
          (fun _ => validHistory_pure w _ _)) ?_
      refine validHistory_bind_step hvPt ?_
      exact validHistory_bind_step hvCp (validHistory_pure w _ _)
    have hmc : memoryCost (buildLevelStep (env, lvl)) s ≤ 8 * args.n + 2 := by
      unfold buildLevelStep; dsimp only [env]
      rw [memoryCost_bind', memoryCost_bind', memoryCost_write, memoryCost_bind']
      have hmc_if : memoryCost
          (writeOptProg ((args.n % args.L, bBR + (lvl * args.wordsB + args.n / args.L)), rP.2))
          sZ ≤ 1 := by
        rw [writeOptProg_eq_ite]; dsimp only
        exact memoryCost_ite_le
          (memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
          (by rw [memoryCost_pure]; decide)
      rw [memoryCost_bind', memoryCost_bind', memoryCost_pure]
      change memoryCost (iterate packBitsStep e args.n (0, 0)) s +
        (1 + (memoryCost (writeOptProg ((args.n % args.L,
            bBR + (lvl * args.wordsB + args.n / args.L)), rP.2)) sZ +
          (memoryCost (iterate partLevelStep e args.n ⟨0, 0, args.n - rP.2⟩) sZ' +
            (memoryCost (iterate copyWordsStep (bNxt, bCur) args.n 0) sPt + 0)))) ≤
        8 * args.n + 2
      dsimp only [e]
      omega
    have hres_end : (Memory.spec 0).clientResult s (buildLevelStep (env, lvl)) = lvl + 1 := by
      unfold buildLevelStep; dsimp only [env]
      rw [clientResult_bind, clientResult_bind, clientState_write, clientResult_bind,
        clientResult_bind, clientResult_bind, clientResult_pure]
    have hst_end : (Memory.spec 0).clientState s (buildLevelStep (env, lvl)) = sEnd := by
      unfold buildLevelStep; dsimp only [env]
      rw [clientState_bind, clientState_bind, clientState_write, clientState_bind,
        clientState_bind, clientState_bind, clientState_pure]
    have hpres_lt_bCur : ∀ a < bCur, sEnd.mem a = sZ'.mem a := fun a ha => by
      rw [hframeCp a (by omega), hframePt a (by omega)]
    have hpres_lt_bBR : ∀ a < bBR, sZ'.mem a = sP.mem a := fun a ha => by
      rw [hsZ'_ne a (Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _)))]
      dsimp only [sZ]
      exact Function.update_of_ne (by omega) _ _
    refine ⟨hsafe, hvh, hmc, ?_⟩
    rw [hres_end, hst_end]; dsimp only [InvL]
    refine ⟨by omega, hfrCp.trans (hfrPt.trans hsZ'_fr), fun a ha => ?_, fun a h1 h2 => ?_,
      fun l hl1 hl2 q hq => ?_, fun l hl q hq => ?_, fun l hl q hq hqle => ?_, fun l hl => ?_,
      fun pos hpos => ?_⟩
    · rw [hpres_lt_bCur a (by omega), hpres_lt_bBR a (by omega), hframeP a (by omega) (by omega)]
      exact hpre a ha
    · rw [hpres_lt_bCur a (by omega), hsZ'_ne a (by omega)]
      dsimp only [sZ]
      rw [Function.update_of_ne (by omega), hframeP a (by omega) (by omega)]
      exact hdbot a h1 h2
    · have hlt_tot := hmul_tot l hl2 q hq
      have hge_lvl : (lvl + 1) * args.wordsB ≤ l * args.wordsB + q := by
        have h1 : (lvl + 1) * args.wordsB ≤ l * args.wordsB := Nat.mul_le_mul_right _ hl1
        omega
      rw [hpres_lt_bCur _ (by omega), hpres_lt_bBR _ (by omega), hframeP _ (by omega) (by omega)]
      exact hzero_hi l (by omega) hl2 q hq
    · have hlt_tot := hmul_tot l (by omega) q hq
      rw [hpres_lt_bCur _ (by omega), hpres_lt_bBR _ (by omega)]
      by_cases hll : l = lvl
      · subst hll; exact hbitsP q hq
      · have hlt_blk : l * args.wordsB + q < lvl * args.wordsB := by
          have h1 : (l + 1) * args.wordsB ≤ lvl * args.wordsB := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [hframeP _ (by omega) (by omega)]
        exact hbits_lo l (by omega) q hq
    · have hlt_tot := hmul_tot l (by omega) q hq
      rw [hpres_lt_bCur _ (by omega)]
      by_cases hll : l = lvl
      · subst hll
        by_cases hq_lt : q * args.L < args.n
        · have hne_addr : bBR + (l * args.wordsB + q) ≠
              bBR + (l * args.wordsB + args.n / args.L) ∨ args.n % args.L ≠ 0 := by
            by_cases hmod : args.n % args.L = 0
            · left; intro heq
              have hqeq : q = args.n / args.L := by omega
              subst hqeq
              have := Nat.div_add_mod args.n args.L
              rw [Nat.mul_comm] at hq_lt; omega
            · exact Or.inr hmod
          have h1 : sZ'.mem (bBR + (l * args.wordsB + q)) =
              sZ.mem (bBR + (l * args.wordsB + q)) := by
            dsimp only [sZ']; rw [writeOptProg_eq_ite]; dsimp only
            split_ifs with hmod
            · rcases hne_addr with hne | hne
              · exact Function.update_of_ne hne _ _
              · exact absurd hmod hne
            · rfl
          rw [h1]; dsimp only [sZ]; rw [Function.update_of_ne (by omega)]
          exact hbrP q hq hq_lt
        · have hq_eq_n : q * args.L = args.n := by omega
          have hmod0 : args.n % args.L = 0 := by rw [← hq_eq_n, Nat.mul_mod_left]
          have hq_div : q = args.n / args.L := by
            rw [← hq_eq_n, Nat.mul_div_cancel _ hL_pos]
          dsimp only [sZ']; rw [writeOptProg_of_zero hmod0]
          rw [clientState_bind, clientState_write, clientState_pure, ← hq_div]
          dsimp only; rw [Function.update_self, hq_eq_n, honesP]
      · have hlt_blk : l * args.wordsB + q < lvl * args.wordsB := by
          have h1 : (l + 1) * args.wordsB ≤ lvl * args.wordsB := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [hsZ'_ne _ (by omega)]; dsimp only [sZ]
        rw [Function.update_of_ne (by omega), hframeP _ (by omega) (by omega)]
        exact hbr_lo l (by omega) q hq hqle
    · rw [hpres_lt_bCur _ (by omega), hsZ'_ne _ (by omega)]
      by_cases hll : l = lvl
      · subst hll; dsimp only [sZ]; rw [Function.update_self, hz_eq]
      · dsimp only [sZ]; rw [Function.update_of_ne (by omega), hframeP _ (by omega) (by omega)]
        exact hz_lo l (by omega)
    · rw [hcpCp pos hpos]
      have hpos' : pos < (memSlice sPt.mem bNxt args.n).length := by simp [hpos]
      rw [← getElem_memSlice sPt.mem bNxt args.n pos hpos']
      have heq_el : (memSlice sPt.mem bNxt args.n)[pos]'hpos' =
          ((wmLevel args.L S (lvl + 1)).map Prod.snd)[pos]'(by
            rw [List.length_map, length_wmLevel, hn_eq]; exact hpos) := by
        congr 1
      rw [heq_el, List.getElem_map]
  have hinitL : InvL args.L 0 s3 := by
    refine ⟨Nat.zero_add _, hfr3.trans (hfr2.trans (hfr1b.trans hfr1)), fun _ _ => rfl,
      fun a h1 h2 => by
        have h := hfl3 (a - bDbot) (by omega)
        rwa [show bDbot + (a - bDbot) = a by omega] at h,
      fun l _ hl q hq => by
        have hlt_tot := hmul_tot l hl q hq
        rw [hframe3 _ (by omega), hframe2 _ (by omega)]
        exact hzero1b _ hlt_tot,
      fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun pos hpos => ?_⟩
    rw [hframe3 _ (by omega), hcp2 pos hpos, hs1b_S pos hpos]
    rw [wmLevel_zero_getElem args.L S (by omega)]
  have hs4 := iterationSafe_of_stepInv buildLevelStep BuildLevelStepSafe w env InvL
    (fun rem lvl s hI => let h := hstepL rem lvl s hI; ⟨h.1, h.2.2.2⟩) hinitL
  have hv4 := validHistory_iterate_wm buildLevelStep w env InvL
    (fun rem lvl s hI => let h := hstepL rem lvl s hI; ⟨h.2.1, h.2.2.2⟩) args.L 0 s3 hinitL
  have hmc4 : ∀ rem lvl s, InvL rem lvl s →
      memoryCost (iterate buildLevelStep env rem lvl) s ≤ (8 * args.n + 2) * rem := by
    intro rem; induction rem with
    | zero => intro _ _ _; simp [iterate]
    | succ rem ih =>
      intro lvl s hI; obtain ⟨_, _, hmc1, hI'⟩ := hstepL rem lvl s hI
      change memoryCost (buildLevelStep (env, lvl) >>= iterate buildLevelStep env rem) s ≤ _
      rw [memoryCost_bind']; have h2 := ih _ _ hI'
      rw [Nat.mul_succ]; omega
  obtain ⟨hsum4, hfr4, hpre4, hdbot4, _, hbits4, hbr4, hz4, _⟩ :=
    iterate_invariant_of buildLevelStep env InvL
      (fun rem lvl s hI => (hstepL rem lvl s hI).2.2.2) hinitL
  let s4 := (Memory.spec 0).clientState s3 (iterate buildLevelStep env args.L 0)
  have hlvl_end : ((Memory.spec 0).clientResult s3 (iterate buildLevelStep env args.L 0)) =
      args.L := by omega
  rw [hlvl_end] at hbits4 hbr4 hz4
  -- Assemble buildWMProg results
  have halloc_res : (Memory.spec 0).clientResult s₀ (allocWMProg args) =
      (⟨args.n, args.L, args.h, args.powH, args.powH - 1, args.wordsB,
        bPop, bB, bBR, bZ, bDbot⟩, (bCur, bNxt)) := by
    unfold allocWMProg
    simp only [clientResult_bind, clientResult_allocDirty, clientResult_pure]
    rfl
  have halloc_st : (Memory.spec 0).clientState s₀ (allocWMProg args) = sA := by
    unfold allocWMProg
    rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_pure]
  have halloc_vh : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (allocWMProg args)) := by
    unfold allocWMProg; dsimp only
    refine validHistory_allocDirty_bind (hfit_frA.of_le (by omega)) ?_
    refine validHistory_allocDirty_bind (hfit_frA.of_le (by dsimp only; omega)) ?_
    refine validHistory_allocDirty_bind (hfit_frA.of_le (by dsimp only; omega)) ?_
    refine validHistory_allocDirty_bind (hfit_frA.of_le (by dsimp only; omega)) ?_
    refine validHistory_allocDirty_bind (hfit_frA.of_le (by dsimp only; omega)) ?_
    refine validHistory_allocDirty_bind (hfit_frA.of_le (by dsimp only; omega)) ?_
    exact validHistory_allocDirty_bind (hfit_frA.of_le (by dsimp only; omega))
      (validHistory_pure w _ _)
  have halloc_mc : memoryCost (allocWMProg args) s₀ ≤ 7 := by
    unfold allocWMProg; dsimp only
    rw [memoryCost_bind', memoryCost_allocDirty,
      memoryCost_bind', memoryCost_allocDirty,
      memoryCost_bind', memoryCost_allocDirty,
      memoryCost_bind', memoryCost_allocDirty,
      memoryCost_bind', memoryCost_allocDirty,
      memoryCost_bind', memoryCost_allocDirty,
      memoryCost_bind', memoryCost_allocDirty, memoryCost_pure]
  have hres_wm : (Memory.spec 0).clientResult s₀ (buildWMProg args) =
      ⟨args.n, args.L, args.h, args.powH, args.powH - 1, args.wordsB,
        bPop, bB, bBR, bZ, bDbot⟩ := by
    unfold buildWMProg; dsimp only
    rw [clientResult_bind, halloc_st, halloc_res]
    simp only [clientResult_bind, clientResult_pure]
  have hst_wm : (Memory.spec 0).clientState s₀ (buildWMProg args) = s4 := by
    unfold buildWMProg; dsimp only
    rw [clientState_bind, halloc_st, halloc_res,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [BuildWMSafe]
    rw [halloc_st, halloc_res]
    exact ⟨hpowH_pos, hfit_frA.of_le (by omega), hs1, hs1b, hs2, hs3, hs4⟩
  · unfold buildWMProg; dsimp only
    refine validHistory_bind_step halloc_vh ?_
    rw [halloc_st, halloc_res]
    refine validHistory_bind_step hv1 ?_
    refine validHistory_bind_step hv1b ?_
    refine validHistory_bind_step hv2 ?_
    refine validHistory_bind_step hv3 ?_
    exact validHistory_bind_step hv4 (validHistory_pure w _ _)
  · unfold buildWMProg; dsimp only
    rw [memoryCost_bind', halloc_st, halloc_res,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_pure]
    have h4c := hmc4 args.L 0 s3 hinitL
    have hmul_le : (8 * args.n + 2) * args.L ≤ 10 * args.n * args.L := by
      have : 8 * args.n + 2 ≤ 10 * args.n := by omega
      exact Nat.mul_le_mul_right _ this
    have h10 : 10 * args.n * (args.L + 1) = 10 * args.n * args.L + 10 * args.n := by
      rw [Nat.mul_add, Nat.mul_one]
    change memoryCost (allocWMProg args) s₀ +
      (memoryCost (iterate popTblStep bPop args.powH 0) sA +
        (memoryCost (iterate fillConstStep (bB, 0) totB 0) s1 +
          (memoryCost (iterate copyWordsStep (args.bS, bCur) args.n 0) s1b +
            (memoryCost (iterate fillConstStep (bDbot, args.n) args.n 0) s2 +
              (memoryCost (iterate buildLevelStep env args.L 0) s3 + 0))))) ≤
      10 * args.n * (args.L + 1) + 10
    omega
  · rw [hst_wm, hfr4]; exact hfrA_le
  · intro a ha
    rw [hst_wm, hpre4 a (by omega), hframe3 a (by omega), hframe2 a (by omega),
      hframe1b a (by omega), hframe1 a (by omega)]
  · rw [hres_wm, hst_wm]
    refine ⟨hn_eq, hn_pos, hL_pos, hn_le_pow, hS_lt, hh_eq, hpowH, rfl, hwordsB,
      rfl, rfl, rfl, rfl, by dsimp only; rw [hfr4]; omega, ?_, hbits4, hbr4, hz4⟩
    intro x hx
    dsimp only at hx ⊢
    rw [hpre4 _ (by omega), hframe3 _ (by omega), hframe2 _ (by omega), hframe1b _ (by omega)]
    exact hpop1 x hx
  · intro bpos hbpos
    rw [hres_wm, hst_wm]; dsimp only
    exact hdbot4 _ (by omega) (by omega)
  · rw [hres_wm]
  · rw [hres_wm]

end Papers.arxiv_2403_09893
