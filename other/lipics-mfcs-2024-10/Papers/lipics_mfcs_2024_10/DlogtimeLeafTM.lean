module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.DlogtimeLeafOps
public import «Papers».lipics_mfcs_2024_10.DlogtimePosFO

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete `DlogLeafOp` Decider TM Library (`DlogtimeLeafTM`)

Implements and verifies the complete `TMBlock leafK` decider for all 16 atomic predicates of
`DlogLeafOp` (`LeafSlotOp`, `decideLeafSlotOp`, `haltsWith_decideLeafSlotOp`,
`decideDlogLeafOp`, `haltsWith_decideDlogLeafOp`), built on the slot extraction and combinator
primitives in `DlogtimeLeafOps`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Complete `DlogLeafOp` Decider (`LeafSlotOp`, `decideLeafSlotOp`) -/

/-- Non-dependent slot-addressed form of `DlogLeafOp` (`(useB, slotIdx) : Bool × ℕ`). -/
inductive LeafSlotOp : Type
  | eqVar (a b : Bool × ℕ)
  | neVar (a b : Bool × ℕ)
  | leVar (a b : Bool × ℕ)
  | ltVar (a b : Bool × ℕ)
  | bitVar (a b : Bool × ℕ)
  | nbitVar (a b : Bool × ℕ)
  | eqConst (a : Bool × ℕ) (c : ℕ)
  | eqN (a : Bool × ℕ)
  | addEq (a b c : Bool × ℕ)
  | ltTwoPow (mult : ℕ) (a : Bool × ℕ)
  | geTwoPow (mult : ℕ) (a : Bool × ℕ)
  | lt2r (kDeg : ℕ) (a : Bool × ℕ)
  | ge2r (kDeg : ℕ) (a : Bool × ℕ)
  | ltR (kDeg : ℕ) (a : Bool × ℕ)
  | geR (kDeg : ℕ) (a : Bool × ℕ)
  | mulTile (kDeg : ℕ) (x y z W k P i : Bool × ℕ)
  deriving DecidableEq

/-- Lower a `DlogLeafOp arity` using a static variable-to-slot map `loc`. -/
@[expose] def DlogLeafOp.toLeafSlotOp {arity : ℕ} (loc : Fin arity → Bool × ℕ) :
    DlogLeafOp arity → LeafSlotOp
  | .eqVar i j => .eqVar (loc i) (loc j)
  | .neVar i j => .neVar (loc i) (loc j)
  | .leVar i j => .leVar (loc i) (loc j)
  | .ltVar i j => .ltVar (loc i) (loc j)
  | .bitVar i j => .bitVar (loc i) (loc j)
  | .nbitVar i j => .nbitVar (loc i) (loc j)
  | .eqConst i c => .eqConst (loc i) c
  | .eqN i => .eqN (loc i)
  | .addEq i j k => .addEq (loc i) (loc j) (loc k)
  | .ltTwoPow m i => .ltTwoPow m (loc i)
  | .geTwoPow m i => .geTwoPow m (loc i)
  | .lt2r kDeg i => .lt2r kDeg (loc i)
  | .ge2r kDeg i => .ge2r kDeg (loc i)
  | .ltR kDeg i => .ltR kDeg (loc i)
  | .geR kDeg i => .geR kDeg (loc i)
  | .mulTile kDeg ix iy iz iW ik iP ii =>
      .mulTile kDeg (loc ix) (loc iy) (loc iz) (loc iW) (loc ik) (loc iP) (loc ii)

/-- Evaluate a `LeafSlotOp` against `(n, B, a', b')`. -/
@[expose] def LeafSlotOp.eval (n B a' b' : ℕ) : LeafSlotOp → Bool
  | .eqVar p q =>
      decide (binChunk (if p.1 then b' else a') B p.2 = binChunk (if q.1 then b' else a') B q.2)
  | .neVar p q =>
      decide (binChunk (if p.1 then b' else a') B p.2 ≠ binChunk (if q.1 then b' else a') B q.2)
  | .leVar p q =>
      decide (binChunk (if p.1 then b' else a') B p.2 ≤ binChunk (if q.1 then b' else a') B q.2)
  | .ltVar p q =>
      decide (binChunk (if p.1 then b' else a') B p.2 < binChunk (if q.1 then b' else a') B q.2)
  | .bitVar p q =>
      (binChunk (if p.1 then b' else a') B p.2).testBit
        (binChunk (if q.1 then b' else a') B q.2)
  | .nbitVar p q =>
      !(binChunk (if p.1 then b' else a') B p.2).testBit
        (binChunk (if q.1 then b' else a') B q.2)
  | .eqConst p c => decide (binChunk (if p.1 then b' else a') B p.2 = c)
  | .eqN p => decide (binChunk (if p.1 then b' else a') B p.2 = n)
  | .addEq p q r =>
      decide (binChunk (if p.1 then b' else a') B p.2 +
        binChunk (if q.1 then b' else a') B q.2 = binChunk (if r.1 then b' else a') B r.2)
  | .ltTwoPow mult p =>
      decide (binChunk (if p.1 then b' else a') B p.2 < 2 ^ (mult * (binLen n + 2)))
  | .geTwoPow mult p =>
      decide (2 ^ (mult * (binLen n + 2)) ≤ binChunk (if p.1 then b' else a') B p.2)
  | .lt2r kDeg p =>
      let M := kDeg * (binLen n + 2)
      let r := max 1 (Nat.sqrt M) + 2
      decide (binChunk (if p.1 then b' else a') B p.2 < 2 * r)
  | .ge2r kDeg p =>
      let M := kDeg * (binLen n + 2)
      let r := max 1 (Nat.sqrt M) + 2
      decide (2 * r ≤ binChunk (if p.1 then b' else a') B p.2)
  | .ltR kDeg p =>
      let M := kDeg * (binLen n + 2)
      let r := max 1 (Nat.sqrt M) + 2
      decide (binChunk (if p.1 then b' else a') B p.2 < r)
  | .geR kDeg p =>
      let M := kDeg * (binLen n + 2)
      let r := max 1 (Nat.sqrt M) + 2
      decide (r ≤ binChunk (if p.1 then b' else a') B p.2)
  | .mulTile kDeg px py pz pW pk pP pi =>
      let M := kDeg * (binLen n + 2)
      let b := max 1 (Nat.sqrt M)
      let r := b + 2
      let x := binChunk (if px.1 then b' else a') B px.2
      let y := binChunk (if py.1 then b' else a') B py.2
      let z := binChunk (if pz.1 then b' else a') B pz.2
      let W := binChunk (if pW.1 then b' else a') B pW.2
      let k := binChunk (if pk.1 then b' else a') B pk.2
      let P := binChunk (if pP.1 then b' else a') B pP.2
      let i := binChunk (if pi.1 then b' else a') B pi.2
      let Sk := binChunk W (4 * b) k
      let ck := binChunk W (4 * b) (2 * r + k)
      let ck1 := binChunk W (4 * b) (2 * r + k + 1)
      let c0 := binChunk W (4 * b) (2 * r)
      let c2r := binChunk W (4 * b) (4 * r)
      let zk := if k < r then binChunk z b k else 0
      let P0 := binChunk P (4 * b) 0
      let Pr := binChunk P (4 * b) r
      let Pi := binChunk P (4 * b) i
      let Pi1 := binChunk P (4 * b) (i + 1)
      let term := if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0
      decide (c0 = 0 ∧ c2r = 0 ∧ ck + Sk = zk + ck1 * 2 ^ b ∧ P0 = 0 ∧ Pr = Sk ∧ Pi1 = Pi + term)

theorem LeafSlotOp.eval_toLeafSlotOp {arity : ℕ} (loc : Fin arity → Bool × ℕ)
    (n B a' b' : ℕ) (op : DlogLeafOp arity) :
    (op.toLeafSlotOp loc).eval n B a' b' =
      op.eval n (fun i ↦ binChunk (if (loc i).1 then b' else a') B (loc i).2) := by
  cases op <;> simp [DlogLeafOp.toLeafSlotOp, LeafSlotOp.eval, DlogLeafOp.eval]

namespace TMBlock

/-- Helper TM block checking `x < r` / `r ≤ x` / `x < 2 * r` / `2 * r ≤ x` for
`r = max 1 (Nat.sqrt (kDeg * (binLen n + 2))) + 2`. -/
@[expose] def cmp2rOrRBlock (double? ge? : Bool) (kDeg : ℕ) (a : Bool × ℕ) : TMBlock leafK :=
  let xt := toLeaf mtXT; let yt := toLeaf mtYT; let zt := toLeaf mtZT
  seq (extractSlot a.1 a.2 xt)
    (seq (buildLinearUnary lfULen lfIdA (2 * kDeg) kDeg)
      (seq (workUnarySqrtMax1 lfIdA lfIdB)
        (seq (appendUnaryConst lfIdB 2)
          (seq (workUnaryToBin lfIdB zt)
            (seq (if double? then workBinDouble zt yt else copyWork zt yt)
              (seq (workBinCmp xt yt lfCmpF)
                (seq (flagToOutF lfCmpF (if ge? then (fun s ↦ decide (s = .blank || s = .one))
                    else (fun s ↦ decide (s = .zero))))
                  (seq (clearWork xt)
                    (seq (clearWork yt)
                      (seq (clearWork zt)
                        (seq (clearWork lfIdA) (clearWork lfIdB))))))))))))

/-- Compiled `TMBlock leafK` decider for any `LeafSlotOp`. -/
@[expose] def decideLeafSlotOp : LeafSlotOp → TMBlock leafK
  | .eqVar a b =>
      let xt := toLeaf mtXT; let yt := toLeaf mtYT
      seq (extractSlot a.1 a.2 xt) (seq (extractSlot b.1 b.2 yt)
        (seq (workBinCmp xt yt lfCmpF)
          (seq (flagToOutF lfCmpF (fun s ↦ decide (s = .blank)))
            (seq (clearWork xt) (clearWork yt)))))
  | .neVar a b =>
      let xt := toLeaf mtXT; let yt := toLeaf mtYT
      seq (extractSlot a.1 a.2 xt) (seq (extractSlot b.1 b.2 yt)
        (seq (workBinCmp xt yt lfCmpF)
          (seq (flagToOutF lfCmpF (fun s ↦ decide (s ≠ .blank)))
            (seq (clearWork xt) (clearWork yt)))))
  | .leVar a b =>
      let xt := toLeaf mtXT; let yt := toLeaf mtYT
      seq (extractSlot a.1 a.2 xt) (seq (extractSlot b.1 b.2 yt)
        (seq (workBinCmp xt yt lfCmpF)
          (seq (flagToOutF lfCmpF (fun s ↦ decide (s = .blank || s = .zero)))
            (seq (clearWork xt) (clearWork yt)))))
  | .ltVar a b =>
      let xt := toLeaf mtXT; let yt := toLeaf mtYT
      seq (extractSlot a.1 a.2 xt) (seq (extractSlot b.1 b.2 yt)
        (seq (workBinCmp xt yt lfCmpF)
          (seq (flagToOutF lfCmpF (fun s ↦ decide (s = .zero)))
            (seq (clearWork xt) (clearWork yt)))))
  | .bitVar a b =>
      let xt := toLeaf mtXT; let yt := toLeaf mtYT
      seq (extractSlot a.1 a.2 xt) (seq (extractSlot b.1 b.2 yt)
        (seq (workBitAtBinIdx xt yt lfOkF)
          (seq (flagToOutF lfOkF (fun s ↦ decide (s = .one)))
            (seq (clearWork xt) (clearWork yt)))))
  | .nbitVar a b =>
      let xt := toLeaf mtXT; let yt := toLeaf mtYT
      seq (extractSlot a.1 a.2 xt) (seq (extractSlot b.1 b.2 yt)
        (seq (workBitAtBinIdx xt yt lfOkF)
          (seq (flagToOutF lfOkF (fun s ↦ decide (s ≠ .one)))
            (seq (clearWork xt) (clearWork yt)))))
  | .eqConst a c =>
      let xt := toLeaf mtXT
      seq (extractSlot a.1 a.2 xt)
        (seq (checkBinConstEq xt c) (clearWork xt))
  | .eqN a =>
      let xt := toLeaf mtXT
      seq (extractSlot a.1 a.2 xt)
        (seq (workBinCmp xt lfNT lfCmpF)
          (seq (flagToOutF lfCmpF (fun s ↦ decide (s = .blank)))
            (clearWork xt)))
  | .addEq a b c =>
      let xt := toLeaf mtXT; let yt := toLeaf mtYT; let zt := toLeaf mtZT
      seq (extractSlot a.1 a.2 xt) (seq (extractSlot b.1 b.2 yt) (seq (extractSlot c.1 c.2 zt)
        (seq (workBinAddEq xt yt zt lfOkF)
          (seq (flagToOutF lfOkF (fun s ↦ decide (s = .blank)))
            (seq (clearWork xt) (seq (clearWork yt) (clearWork zt)))))))
  | .ltTwoPow mult a =>
      let xt := toLeaf mtXT
      seq (extractSlot a.1 a.2 xt)
        (seq (checkLtTwoPowTape xt mult) (clearWork xt))
  | .geTwoPow mult a =>
      let xt := toLeaf mtXT
      notOutF (seq (extractSlot a.1 a.2 xt)
        (seq (checkLtTwoPowTape xt mult) (clearWork xt)))
  | .lt2r kDeg a => cmp2rOrRBlock true false kDeg a
  | .ge2r kDeg a => cmp2rOrRBlock true true kDeg a
  | .ltR kDeg a => cmp2rOrRBlock false false kDeg a
  | .geR kDeg a => cmp2rOrRBlock false true kDeg a
  | .mulTile kDeg px py pz pW pk pP pi =>
      seq (extractSlot px.1 px.2 (toLeaf mtXT))
        (seq (extractSlot py.1 py.2 (toLeaf mtYT))
          (seq (extractSlot pz.1 pz.2 (toLeaf mtZT))
            (seq (extractSlot pW.1 pW.2 (toLeaf mtWT))
              (seq (extractSlot pk.1 pk.2 (toLeaf mtKT))
                (seq (extractSlot pP.1 pP.2 (toLeaf mtPT))
                  (seq (extractSlot pi.1 pi.2 (toLeaf mtIT))
                    (seq (buildLinearUnary lfULen (toLeaf mtUM) (2 * kDeg) kDeg)
                      (seq (liftTMBlock mulTileCheck)
                        (seq (clearWork (toLeaf mtXT))
                          (seq (clearWork (toLeaf mtYT))
                            (seq (clearWork (toLeaf mtZT))
                              (seq (clearWork (toLeaf mtWT))
                                (seq (clearWork (toLeaf mtKT))
                                  (seq (clearWork (toLeaf mtPT))
                                    (seq (clearWork (toLeaf mtIT))
                                      (clearWork (toLeaf mtUM)))))))))))))))))

/-- Compile a `DlogLeafOp arity` via `loc` into a `TMBlock leafK`. -/
@[expose] def decideDlogLeafOp {arity : ℕ} (loc : Fin arity → Bool × ℕ) (op : DlogLeafOp arity) :
    TMBlock leafK :=
  decideLeafSlotOp (op.toLeafSlotOp loc)

/-- Linear constant factor (in `binLen n + 1`) for `decideLeafSlotOp`. -/
@[expose] def leafSlotOpConst (wA0 wA1 fm : ℕ) : LeafSlotOp → ℕ
  | .eqVar a b | .neVar a b | .leVar a b | .ltVar a b | .bitVar a b | .nbitVar a b =>
      200 * (wA0 + wA1 + fm + binLen a.2 + binLen b.2 + 10)
  | .eqConst a c => 200 * (wA0 + wA1 + fm + binLen a.2 + binLen c + 10)
  | .eqN a => 200 * (wA0 + wA1 + fm + binLen a.2 + 10)
  | .addEq a b c => 250 * (wA0 + wA1 + fm + binLen a.2 + binLen b.2 + binLen c.2 + 10)
  | .ltTwoPow mult a | .geTwoPow mult a =>
      200 * (wA0 + wA1 + fm + (mult + 1) ^ 2 + binLen a.2 + 10)
  | .lt2r kDeg a | .ge2r kDeg a | .ltR kDeg a | .geR kDeg a =>
      400 * (wA0 + wA1 + fm + (kDeg + 1) ^ 2 + binLen a.2 + 10)
  | .mulTile kDeg px py pz pW pk pP pi =>
      6000 * (wA0 + wA1 + fm + (kDeg + 1) ^ 2 + binLen px.2 + binLen py.2 + binLen pz.2 +
        binLen pW.2 + binLen pk.2 + binLen pP.2 + binLen pi.2 + 10)

private lemma mul_binLen_add_two_le (c n : ℕ) : c * (binLen n + 2) ≤ 2 * c * (binLen n + 1) := by
  have : binLen n + 2 ≤ 2 * (binLen n + 1) := by omega
  calc c * (binLen n + 2) ≤ c * (2 * (binLen n + 1)) := Nat.mul_le_mul_left c this
    _ = 2 * c * (binLen n + 1) := by ring

private lemma le_mul_binLen_add_one (c n : ℕ) : c ≤ c * (binLen n + 1) :=
  Nat.le_mul_of_pos_right c (Nat.succ_pos _)

private lemma max_one_binLen_le (k : ℕ) : max 1 (binLen k) ≤ binLen k + 1 := by omega

private lemma toLeaf_ne_hi {j : Fin leafK} (hj : 25 ≤ j.1) (i : Fin mtK) : toLeaf i ≠ j :=
  fun h ↦ by have := toLeaf_lt_25 i; rw [h] at this; omega

private lemma wt_toLeaf_hi {j : Fin leafK} (hj : 25 ≤ j.1) (i : Fin mtK)
    (ts : RATMTapes leafK) (f : ℤ → RATMSym) (hd : ℤ) :
    (setWorkTape ts (toLeaf i) f hd).workTapes j = ts.workTapes j :=
  workTapes_setWorkTape_ne (toLeaf_ne_hi hj i).symm f hd

private lemma wh_toLeaf_hi {j : Fin leafK} (hj : 25 ≤ j.1) (i : Fin mtK)
    (ts : RATMTapes leafK) (f : ℤ → RATMSym) (hd : ℤ) :
    (setWorkTape ts (toLeaf i) f hd).workHeads j = ts.workHeads j :=
  workHeads_setWorkTape_ne (toLeaf_ne_hi hj i).symm f hd

private lemma haltsWith_extractSlot_toLeaf (dst : Fin mtK) (useB : Bool) (slotIdx : ℕ)
    (inp : ℕ → RATMSym) (t₀ wA B a' b' : ℕ) (hB : 1 ≤ B) (ts ts' : RATMTapes leafK)
    (hhi : ∀ j : Fin leafK, 25 ≤ j.1 →
      ts'.workTapes j = ts.workTapes j ∧ ts'.workHeads j = ts.workHeads j)
    (hA : IsBinTape (ts.workTapes lfA) wA a') (hAhd : ts.workHeads lfA = 0)
    (hB_t : IsBinTape (ts.workTapes lfB) wA b') (hBhd : ts.workHeads lfB = 0)
    (hUB : IsUnaryTape (ts.workTapes lfUB) B) (hUBhd : ts.workHeads lfUB = 0)
    (hIdA_b : IsBlankTape (ts.workTapes lfIdA)) (hIdA_h : ts.workHeads lfIdA = 0)
    (hT1_b : IsBlankTape (ts.workTapes lfTmp1)) (hT1_h : ts.workHeads lfTmp1 = 0)
    (hdst_b : IsBlankTape (ts'.workTapes (toLeaf dst))) (hdst_h : ts'.workHeads (toLeaf dst) = 0) :
    ∃ f_d, IsBinTape f_d B (binChunk (if useB then b' else a') B slotIdx) ∧
      (extractSlot useB slotIdx (toLeaf dst)).HaltsWith inp t₀ ts'
        (25 * wA + 22 * B + 21 * max 1 (binLen slotIdx) + 47)
        (setWorkTape ts' (toLeaf dst) f_d 0) :=
  haltsWith_extractSlot
    (toLeaf_ne_hi (by decide) dst) (toLeaf_ne_hi (by decide) dst)
    (toLeaf_ne_hi (by decide) dst) (toLeaf_ne_hi (by decide) dst)
    (toLeaf_ne_hi (by decide) dst) useB slotIdx inp t₀ wA B a' b' hB ts'
    ((hhi lfA (by decide)).1 ▸ hA) ((hhi lfA (by decide)).2 ▸ hAhd)
    ((hhi lfB (by decide)).1 ▸ hB_t) ((hhi lfB (by decide)).2 ▸ hBhd)
    ((hhi lfUB (by decide)).1 ▸ hUB) ((hhi lfUB (by decide)).2 ▸ hUBhd)
    ((hhi lfIdA (by decide)).1 ▸ hIdA_b) ((hhi lfIdA (by decide)).2 ▸ hIdA_h)
    ((hhi lfTmp1 (by decide)).1 ▸ hT1_b) ((hhi lfTmp1 (by decide)).2 ▸ hT1_h)
    hdst_b hdst_h

private theorem haltsWith_decideCmpPair (accept : RATMSym → Bool)
    (evalPair : ℕ → ℕ → Bool)
    (hacc : ∀ u v, accept (cmpSym u v) = evalPair u v)
    (a b : Bool × ℕ) (inp : ℕ → RATMSym) (t₀ n fm : ℕ) (tag : DCLTag)
    (e a' b' wA wE : ℕ) (hfm : 1 ≤ fm) (ts : RATMTapes leafK)
    (hinv : LeafHeaderState n fm tag e a' b' wA wE ts) :
    let xt := toLeaf mtXT; let yt := toLeaf mtYT
    let B := fm * (binLen n + 2)
    let x := binChunk (if a.1 then b' else a') B a.2
    let y := binChunk (if b.1 then b' else a') B b.2
    (seq (extractSlot a.1 a.2 xt) (seq (extractSlot b.1 b.2 yt)
      (seq (workBinCmp xt yt lfCmpF)
        (seq (flagToOutF lfCmpF accept)
          (seq (clearWork xt) (clearWork yt)))))).HaltsWith
      inp t₀ ts (50 * wA + 62 * B + 21 * max 1 (binLen a.2) + 21 * max 1 (binLen b.2) + 125)
      (setWorkTape ts lfOutF (flagSym (evalPair x y)) 0) := by
  rcases hinv with ⟨hNT, hNThd, hUL, hULhd, hUB, hUBhd, hTag, hTaghd, hE, hEhd,
    hA, hAhd, hB, hBhd, hmt, hIdA, hIdB, hT1, hT2, hIdx⟩
  let xt := toLeaf mtXT; let yt := toLeaf mtYT; let B := fm * (binLen n + 2)
  let x := binChunk (if a.1 then b' else a') B a.2
  let y := binChunk (if b.1 then b' else a') B b.2
  have hB1 : 1 ≤ B := Nat.mul_pos hfm (by omega)
  obtain ⟨fx, hfx, ha1⟩ := haltsWith_extractSlot (dst := xt) (by decide) (by decide) (by decide)
    (by decide) (by decide) a.1 a.2 inp t₀ wA B a' b' hB1 ts hA hAhd hB hBhd hUB hUBhd
    hIdA.1 hIdA.2 hT1.1 hT1.2 (hmt mtXT).1 (hmt mtXT).2
  refine haltsWith_mono (haltsWith_seq_of ha1
    (b₂ := 25 * wA + 40 * B + 21 * max 1 (binLen b.2) + 78) fun s1 _ _ ↦ ?_) (by omega)
  let ts1 := setWorkTape ts xt fx 0
  obtain ⟨fy, hfy, ha2⟩ := haltsWith_extractSlot (dst := yt) (by decide) (by decide) (by decide)
    (by decide) (by decide) b.1 b.2 inp (t₀ + s1) wA B a' b' hB1 ts1
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hA)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hAhd)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hB)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hBhd)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hUB)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hUBhd)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hIdA.1)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hIdA.2)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hT1.1)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hT1.2)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtYT).1)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtYT).2)
  refine haltsWith_mono (haltsWith_seq_of ha2 (b₂ := 14 * B + 22) fun s2 _ _ ↦ ?_) (by omega)
  let ts2 := setWorkTape ts1 yt fy 0
  have ha3 := haltsWith_workBinCmp (by decide : xt ≠ yt) (by decide : xt ≠ lfCmpF)
    (by decide : yt ≠ lfCmpF) inp (t₀ + s1 + s2) B B x y ts2
    (by dsimp only [ts2, ts1]; rw [workTapes_setWorkTape_ne (by decide),
      workTapes_setWorkTape_self]; exact hfx)
    (by dsimp only [ts2, ts1]; rw [workHeads_setWorkTape_ne (by decide),
      workHeads_setWorkTape_self])
    (by dsimp only [ts2]; rw [workTapes_setWorkTape_self]; exact hfy)
    (by dsimp only [ts2]; rw [workHeads_setWorkTape_self])
    (by dsimp only [ts2, ts1]; rw [workTapes_setWorkTape_ne (by decide),
      workTapes_setWorkTape_ne (by decide)]; exact (hmt mtCmpF).1)
    (by dsimp only [ts2, ts1]; rw [workHeads_setWorkTape_ne (by decide),
      workHeads_setWorkTape_ne (by decide)]; exact (hmt mtCmpF).2)
  have ha4 : ∀ t3, (flagToOutF lfCmpF accept).HaltsWith inp t3
      (setWorkTape ts2 lfCmpF (Function.update (ts2.workTapes lfCmpF) 0 (cmpSym x y)) 0) 1
      (setWorkTape ts2 lfOutF (flagSym (evalPair x y)) 0) := fun t3 ↦ by
    have hf := haltsWith_flagToOutF (by decide : lfCmpF ≠ lfOutF) accept inp t3 ts2
      (cmpSym x y)
      (by dsimp only [ts2, ts1]; rw [workTapes_setWorkTape_ne (by decide),
        workTapes_setWorkTape_ne (by decide)]; exact (hmt mtCmpF).1)
      (by dsimp only [ts2, ts1]; rw [workHeads_setWorkTape_ne (by decide),
        workHeads_setWorkTape_ne (by decide)]; exact (hmt mtCmpF).2)
      (by dsimp only [ts2, ts1]; rw [workTapes_setWorkTape_ne (by decide),
        workTapes_setWorkTape_ne (by decide)]; exact (hmt mtOutF).1)
      (by dsimp only [ts2, ts1]; rw [workHeads_setWorkTape_ne (by decide),
        workHeads_setWorkTape_ne (by decide)]; exact (hmt mtOutF).2)
    rwa [hacc x y] at hf
  have ha5 : ∀ t4, (clearWork xt).HaltsWith inp t4
      (setWorkTape ts2 lfOutF (flagSym (evalPair x y)) 0) (4 * B + 5)
      (setWorkTape (setWorkTape ts yt fy 0) lfOutF (flagSym (evalPair x y)) 0) := fun t4 ↦ by
    have hcomm : setWorkTape ts2 lfOutF (flagSym (evalPair x y)) 0 =
        setWorkTape (setWorkTape (setWorkTape ts yt fy 0) lfOutF (flagSym (evalPair x y)) 0)
          xt fx 0 := by
      dsimp only [ts2, ts1]
      rw [setWorkTape_comm (by decide : xt ≠ yt),
        setWorkTape_comm (by decide : xt ≠ lfOutF)]
    rw [hcomm]
    exact haltsWith_clearBin xt inp t4 B x _ fx hfx
      (by repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtXT).1)
      (by repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtXT).2)
  have ha6 : ∀ t5, (clearWork yt).HaltsWith inp t5
      (setWorkTape (setWorkTape ts yt fy 0) lfOutF (flagSym (evalPair x y)) 0) (4 * B + 5)
      (setWorkTape ts lfOutF (flagSym (evalPair x y)) 0) := fun t5 ↦ by
    have hcomm : setWorkTape (setWorkTape ts yt fy 0) lfOutF (flagSym (evalPair x y)) 0 =
        setWorkTape (setWorkTape ts lfOutF (flagSym (evalPair x y)) 0) yt fy 0 :=
      setWorkTape_comm (by decide : yt ≠ lfOutF) ts fy 0 (flagSym (evalPair x y)) 0
    rw [hcomm]
    exact haltsWith_clearBin yt inp t5 B y _ fy hfy
      (by rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtYT).1)
      (by rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtYT).2)
  exact haltsWith_mono (haltsWith_seq_any ha3 fun t3 ↦
    haltsWith_seq_any (ha4 t3) fun t4 ↦ haltsWith_seq_any (ha5 t4) ha6) (by omega)

private theorem haltsWith_decideBitPair (negate? : Bool)
    (a b : Bool × ℕ) (inp : ℕ → RATMSym) (t₀ n fm : ℕ) (tag : DCLTag)
    (e a' b' wA wE : ℕ) (hfm : 1 ≤ fm) (ts : RATMTapes leafK)
    (hinv : LeafHeaderState n fm tag e a' b' wA wE ts) :
    let xt := toLeaf mtXT; let yt := toLeaf mtYT
    let B := fm * (binLen n + 2)
    let x := binChunk (if a.1 then b' else a') B a.2
    let y := binChunk (if b.1 then b' else a') B b.2
    let evalB := if negate? then !(x.testBit y) else x.testBit y
    let accept : RATMSym → Bool := if negate? then (fun s ↦ decide (s ≠ .one))
        else (fun s ↦ decide (s = .one))
    (seq (extractSlot a.1 a.2 xt) (seq (extractSlot b.1 b.2 yt)
      (seq (workBitAtBinIdx xt yt lfOkF)
        (seq (flagToOutF lfOkF accept)
          (seq (clearWork xt) (clearWork yt)))))).HaltsWith
      inp t₀ ts (50 * wA + 73 * B + 21 * max 1 (binLen a.2) + 21 * max 1 (binLen b.2) + 125)
      (setWorkTape ts lfOutF (flagSym evalB) 0) := by
  rcases hinv with ⟨hNT, hNThd, hUL, hULhd, hUB, hUBhd, hTag, hTaghd, hE, hEhd,
    hA, hAhd, hB, hBhd, hmt, hIdA, hIdB, hT1, hT2, hIdx⟩
  let xt := toLeaf mtXT; let yt := toLeaf mtYT; let B := fm * (binLen n + 2)
  let x := binChunk (if a.1 then b' else a') B a.2
  let y := binChunk (if b.1 then b' else a') B b.2
  have hB1 : 1 ≤ B := Nat.mul_pos hfm (by omega)
  obtain ⟨fx, hfx, ha1⟩ := haltsWith_extractSlot (dst := xt) (by decide) (by decide) (by decide)
    (by decide) (by decide) a.1 a.2 inp t₀ wA B a' b' hB1 ts hA hAhd hB hBhd hUB hUBhd
    hIdA.1 hIdA.2 hT1.1 hT1.2 (hmt mtXT).1 (hmt mtXT).2
  refine haltsWith_mono (haltsWith_seq_of ha1
    (b₂ := 25 * wA + 51 * B + 21 * max 1 (binLen b.2) + 78) fun s1 _ _ ↦ ?_) (by omega)
  let ts1 := setWorkTape ts xt fx 0
  obtain ⟨fy, hfy, ha2⟩ := haltsWith_extractSlot (dst := yt) (by decide) (by decide) (by decide)
    (by decide) (by decide) b.1 b.2 inp (t₀ + s1) wA B a' b' hB1 ts1
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hA)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hAhd)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hB)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hBhd)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hUB)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hUBhd)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hIdA.1)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hIdA.2)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hT1.1)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hT1.2)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtYT).1)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtYT).2)
  refine haltsWith_mono (haltsWith_seq_of ha2 (b₂ := 29 * B + 31) fun s2 _ _ ↦ ?_) (by omega)
  let ts2 := setWorkTape ts1 yt fy 0
  obtain ⟨fy', hfy', ha3⟩ := haltsWith_workBitAtBinIdx (by decide : xt ≠ yt)
    (by decide : xt ≠ lfOkF) (by decide : yt ≠ lfOkF) inp (t₀ + s1 + s2) B B x y ts2
    (by dsimp only [ts2, ts1]; rw [workTapes_setWorkTape_ne (by decide),
      workTapes_setWorkTape_self]; exact hfx)
    (by dsimp only [ts2, ts1]; rw [workHeads_setWorkTape_ne (by decide),
      workHeads_setWorkTape_self])
    (by dsimp only [ts2]; rw [workTapes_setWorkTape_self]; exact hfy)
    (by dsimp only [ts2]; rw [workHeads_setWorkTape_self])
    (by dsimp only [ts2, ts1]; rw [workTapes_setWorkTape_ne (by decide),
      workTapes_setWorkTape_ne (by decide)]; exact (hmt mtOkF).1)
    (by dsimp only [ts2, ts1]; rw [workHeads_setWorkTape_ne (by decide),
      workHeads_setWorkTape_ne (by decide)]; exact (hmt mtOkF).2)
  have hbit : (decide ((if bitOf x y = 1 then RATMSym.one else RATMSym.zero) = .one)) =
      x.testBit y := by
    have htb : bitOf x y = 1 ↔ x.testBit y = true := by
      simp only [bitOf, Nat.testBit_eq_decide_div_mod_eq]
      cases decide (x / 2 ^ y % 2 = 1) <;> simp
    cases h : x.testBit y <;> simp [htb, h]
  let accept : RATMSym → Bool := if negate? then (fun s ↦ decide (s ≠ .one))
      else (fun s ↦ decide (s = .one))
  let evalB := if negate? then !(x.testBit y) else x.testBit y
  have hev : accept (if bitOf x y = 1 then RATMSym.one else RATMSym.zero) = evalB := by
    cases negate?
    · simpa [accept, evalB] using hbit
    · have : decide ((if bitOf x y = 1 then RATMSym.one else RATMSym.zero) ≠ .one) =
          !(decide ((if bitOf x y = 1 then RATMSym.one else RATMSym.zero) = .one)) := by
        split_ifs <;> decide
      simpa [accept, evalB, this] using congrArg Bool.not hbit
  have hcomm3 : setWorkTape (setWorkTape ts2 lfOkF
      (Function.update (ts2.workTapes lfOkF) 0
        (if bitOf x y = 1 then RATMSym.one else RATMSym.zero)) 0) yt fy' 0 =
      setWorkTape (setWorkTape ts2 yt fy' 0) lfOkF
        (Function.update ((setWorkTape ts2 yt fy' 0).workTapes lfOkF) 0
          (if bitOf x y = 1 then RATMSym.one else RATMSym.zero)) 0 := by
    rw [setWorkTape_comm (by decide : lfOkF ≠ yt)]
    conv_rhs => rw [workTapes_setWorkTape_ne (by decide : lfOkF ≠ yt)]
  rw [hcomm3] at ha3
  have ha4 : ∀ t3, (flagToOutF lfOkF accept).HaltsWith inp t3 _ 1
      (setWorkTape (setWorkTape ts2 yt fy' 0) lfOutF (flagSym evalB) 0) := fun t3 ↦ by
    have hf := haltsWith_flagToOutF (by decide : lfOkF ≠ lfOutF) accept inp t3
      (setWorkTape ts2 yt fy' 0) (if bitOf x y = 1 then RATMSym.one else RATMSym.zero)
      (by dsimp only [ts2, ts1]
          repeat (rw [workTapes_setWorkTape_ne (by decide)])
          exact (hmt mtOkF).1)
      (by dsimp only [ts2, ts1]
          repeat (rw [workHeads_setWorkTape_ne (by decide)])
          exact (hmt mtOkF).2)
      (by dsimp only [ts2, ts1]
          repeat (rw [workTapes_setWorkTape_ne (by decide)])
          exact (hmt mtOutF).1)
      (by dsimp only [ts2, ts1]
          repeat (rw [workHeads_setWorkTape_ne (by decide)])
          exact (hmt mtOutF).2)
    rwa [hev] at hf
  have hts2_over : setWorkTape ts2 yt fy' 0 = setWorkTape ts1 yt fy' 0 := by
    dsimp only [ts2]; rw [setWorkTape_overwrite]
  have ha5 : ∀ t4, (clearWork xt).HaltsWith inp t4
      (setWorkTape (setWorkTape ts2 yt fy' 0) lfOutF (flagSym evalB) 0) (4 * B + 5)
      (setWorkTape (setWorkTape ts yt fy' 0) lfOutF (flagSym evalB) 0) := fun t4 ↦ by
    rw [hts2_over]
    have hcomm : setWorkTape (setWorkTape ts1 yt fy' 0) lfOutF (flagSym evalB) 0 =
        setWorkTape (setWorkTape (setWorkTape ts yt fy' 0) lfOutF (flagSym evalB) 0)
          xt fx 0 := by
      dsimp only [ts1]
      rw [setWorkTape_comm (by decide : xt ≠ yt),
        setWorkTape_comm (by decide : xt ≠ lfOutF)]
    rw [hcomm]
    exact haltsWith_clearBin xt inp t4 B x _ fx hfx
      (by repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtXT).1)
      (by repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtXT).2)
  have ha6 : ∀ t5, (clearWork yt).HaltsWith inp t5
      (setWorkTape (setWorkTape ts yt fy' 0) lfOutF (flagSym evalB) 0) (4 * B + 5)
      (setWorkTape ts lfOutF (flagSym evalB) 0) := fun t5 ↦ by
    have hcomm : setWorkTape (setWorkTape ts yt fy' 0) lfOutF (flagSym evalB) 0 =
        setWorkTape (setWorkTape ts lfOutF (flagSym evalB) 0) yt fy' 0 :=
      setWorkTape_comm (by decide : yt ≠ lfOutF) ts fy' 0 (flagSym evalB) 0
    rw [hcomm]
    exact haltsWith_clearBin yt inp t5 B (y - min y B) _ fy' hfy'
      (by rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtYT).1)
      (by rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtYT).2)
  exact haltsWith_mono (haltsWith_seq_any ha3 fun t3 ↦
    haltsWith_seq_any (ha4 t3) fun t4 ↦ haltsWith_seq_any (ha5 t4) ha6) (by omega)

private theorem haltsWith_cmp2rOrRBlock (double? ge? : Bool) (kDeg : ℕ) (a : Bool × ℕ)
    (inp : ℕ → RATMSym) (t₀ n fm : ℕ) (tag : DCLTag) (e a' b' wA wE : ℕ)
    (hfm : 1 ≤ fm) (ts : RATMTapes leafK)
    (hinv : LeafHeaderState n fm tag e a' b' wA wE ts) :
    let B := fm * (binLen n + 2)
    let x := binChunk (if a.1 then b' else a') B a.2
    let M := kDeg * (binLen n + 2)
    let r := max 1 (Nat.sqrt M) + 2
    let tgt := if double? then 2 * r else r
    let ok := if ge? then decide (tgt ≤ x) else decide (x < tgt)
    (cmp2rOrRBlock double? ge? kDeg a).HaltsWith inp t₀ ts
      (25 * wA + 36 * B + 21 * max 1 (binLen a.2) + 120 * M +
        8 * (kDeg + 1) ^ 2 * (binLen n + 2) + 400)
      (setWorkTape ts lfOutF (flagSym ok) 0) := by
  rcases hinv with ⟨hNT, hNThd, hUL, hULhd, hUB, hUBhd, hTag, hTaghd, hE, hEhd,
    hA, hAhd, hB, hBhd, hmt, hIdA, hIdB, hT1, hT2, hIdx⟩
  let xt := toLeaf mtXT; let yt := toLeaf mtYT; let zt := toLeaf mtZT
  let B := fm * (binLen n + 2); let x := binChunk (if a.1 then b' else a') B a.2
  let M := kDeg * (binLen n + 2); let r := max 1 (Nat.sqrt M) + 2
  have hB1 : 1 ≤ B := Nat.mul_pos hfm (by omega)
  have hM_eq : 2 * kDeg + kDeg * binLen n = M := by ring
  have h4M : 4 * (2 * kDeg) + 5 + kDeg * (4 * M + 6 * binLen n + 10) ≤
      8 * (kDeg + 1) ^ 2 * (binLen n + 2) + 15 := by
    have : M = 2 * kDeg + kDeg * binLen n := hM_eq.symm
    nlinarith
  have hsqrt : Nat.sqrt M ≤ M := Nat.sqrt_le_self M
  have hr_le : r ≤ M + 3 := by dsimp only [r]; omega
  obtain ⟨fx, hfx, ha1⟩ := haltsWith_extractSlot (dst := xt) (by decide) (by decide) (by decide)
    (by decide) (by decide) a.1 a.2 inp t₀ wA B a' b' hB1 ts hA hAhd hB hBhd hUB hUBhd
    hIdA.1 hIdA.2 hT1.1 hT1.2 (hmt mtXT).1 (hmt mtXT).2
  refine haltsWith_mono (haltsWith_seq_of ha1
    (b₂ := 14 * B + 120 * M + 8 * (kDeg + 1) ^ 2 * (binLen n + 2) + 353)
    fun s1 _ _ ↦ ?_) (by omega)
  let ts1 := setWorkTape ts xt fx 0
  obtain ⟨f_m, hf_m, ha2⟩ := haltsWith_buildLinearUnary (by decide : lfULen ≠ lfIdA)
    inp (t₀ + s1) (2 * kDeg) kDeg (binLen n) ts1
    (fun j hj ↦ by
      dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; simp [hUL.1 j hj])
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]
        exact hUL.2 (-1) (Or.inl (by decide)))
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]
        exact hUL.2 (binLen n : ℤ) (Or.inr le_rfl))
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hULhd)
    (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hIdA.1)
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hIdA.2)
  rw [hM_eq, setWorkTape_swap_unchanged (by decide : lfIdA ≠ lfULen) ts1 f_m 0
    (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hULhd)] at ha2
  refine haltsWith_mono (haltsWith_seq_of ha2 (b₂ := 14 * B + 100 * M + 330)
    fun s2 _ _ ↦ ?_) (by omega)
  let ts2 := setWorkTape ts1 lfIdA f_m 0
  obtain ⟨f_b, hf_b, ha3⟩ := haltsWith_workUnarySqrtMax1 (by decide : lfIdA ≠ lfIdB)
    inp (t₀ + s1 + s2) M ts2
    (by dsimp only [ts2]; rw [workTapes_setWorkTape_self]; exact hM_eq ▸ hf_m)
    (by dsimp only [ts2]; rw [workHeads_setWorkTape_self])
    (by dsimp only [ts2, ts1]; repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact hIdB.1)
    (by dsimp only [ts2, ts1]; repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact hIdB.2)
  rw [setWorkTape_swap_unchanged (by decide : lfIdB ≠ lfIdA) ts2 f_b 0
    (by dsimp only [ts2]; rw [workHeads_setWorkTape_self])] at ha3
  refine haltsWith_mono (haltsWith_seq_of ha3 (b₂ := 14 * B + 70 * M + 300)
    fun s3 _ _ ↦ ?_) (by omega)
  let ts3 := setWorkTape ts2 lfIdB f_b 0
  obtain ⟨f_r, hf_r, ha4⟩ := haltsWith_appendUnaryConst lfIdB 2 inp (t₀ + s1 + s2 + s3)
    (max 1 (Nat.sqrt M)) ts3
    (by dsimp only [ts3]; rw [workTapes_setWorkTape_self]; exact hf_b)
    (by dsimp only [ts3]; rw [workHeads_setWorkTape_self])
  have hf_r' : IsUnaryTape f_r r := by simpa [r] using hf_r
  have hts3_over : setWorkTape ts3 lfIdB f_r 0 = setWorkTape ts2 lfIdB f_r 0 := by
    dsimp only [ts3]; rw [setWorkTape_overwrite]
  rw [hts3_over] at ha4
  refine haltsWith_mono (haltsWith_seq_of ha4 (b₂ := 14 * B + 60 * M + 280)
    fun s4 _ _ ↦ ?_) (by omega)
  let ts4 := setWorkTape ts2 lfIdB f_r 0
  obtain ⟨w_r, f_zr, hwr_le, hfzr, ha5⟩ := haltsWith_workUnaryToBin (by decide : lfIdB ≠ zt)
    inp (t₀ + s1 + s2 + s3 + s4) r ts4
    (by dsimp only [ts4]; rw [workTapes_setWorkTape_self]; exact hf_r')
    (by dsimp only [ts4]; rw [workHeads_setWorkTape_self])
    (by dsimp only [ts4, ts2, ts1]
        repeat (rw [workTapes_setWorkTape_ne (by decide)])
        exact (hmt mtZT).1)
    (by dsimp only [ts4, ts2, ts1]
        repeat (rw [workHeads_setWorkTape_ne (by decide)])
        exact (hmt mtZT).2)
  rw [setWorkTape_swap_unchanged (by decide : zt ≠ lfIdB) ts4 f_zr 0
    (by dsimp only [ts4]; rw [workHeads_setWorkTape_self])] at ha5
  refine haltsWith_mono (haltsWith_seq_of ha5 (b₂ := 14 * B + 40 * M + 200)
    fun s5 _ _ ↦ ?_) (by omega)
  let ts5 := setWorkTape ts4 zt f_zr 0
  have hstep6 : ∃ w_tgt f_yt, w_tgt ≤ r + 1 ∧
      IsBinTape f_yt w_tgt (if double? then 2 * r else r) ∧
      (if double? then workBinDouble zt yt else copyWork zt yt).HaltsWith inp
        (t₀ + s1 + s2 + s3 + s4 + s5) ts5 (6 * r + 18) (setWorkTape ts5 yt f_yt 0) := by
    cases double?
    · obtain ⟨fy, hfy, _, hc⟩ := haltsWith_copyWork (by decide : zt ≠ yt) inp
        (t₀ + s1 + s2 + s3 + s4 + s5) w_r r ts5
        (by dsimp only [ts5]; rw [workTapes_setWorkTape_self]; exact hfzr)
        (by dsimp only [ts5]; rw [workHeads_setWorkTape_self])
        (by dsimp only [ts5, ts4, ts2, ts1]
            repeat (rw [workTapes_setWorkTape_ne (by decide)])
            exact (hmt mtYT).1)
        (by dsimp only [ts5, ts4, ts2, ts1]
            repeat (rw [workHeads_setWorkTape_ne (by decide)])
            exact (hmt mtYT).2)
      rw [setWorkTape_swap_unchanged (by decide : yt ≠ zt) ts5 fy 0
        (by dsimp only [ts5]; rw [workHeads_setWorkTape_self])] at hc
      exact ⟨w_r, fy, by omega, hfy, haltsWith_mono hc (by omega)⟩
    · obtain ⟨fy, hfy, hd⟩ := haltsWith_workBinDouble (by decide : zt ≠ yt) inp
        (t₀ + s1 + s2 + s3 + s4 + s5) w_r r ts5
        (by dsimp only [ts5]; rw [workTapes_setWorkTape_self]; exact hfzr)
        (by dsimp only [ts5]; rw [workHeads_setWorkTape_self])
        (by dsimp only [ts5, ts4, ts2, ts1]
            repeat (rw [workTapes_setWorkTape_ne (by decide)])
            exact (hmt mtYT).1)
        (by dsimp only [ts5, ts4, ts2, ts1]
            repeat (rw [workHeads_setWorkTape_ne (by decide)])
            exact (hmt mtYT).2)
      rw [setWorkTape_swap_unchanged (by decide : yt ≠ zt) ts5 fy 0
        (by dsimp only [ts5]; rw [workHeads_setWorkTape_self])] at hd
      exact ⟨w_r + 1, fy, by omega, hfy, haltsWith_mono hd (by omega)⟩
  rcases hstep6 with ⟨w_tgt, f_yt, hwtgt_le, hfyt, ha6⟩
  refine haltsWith_mono (haltsWith_seq_of ha6 (b₂ := 14 * B + 30 * M + 150)
    fun s6 _ _ ↦ ?_) (by omega)
  let ts6 := setWorkTape ts5 yt f_yt 0
  let tgt := if double? then 2 * r else r
  let ok := if ge? then decide (tgt ≤ x) else decide (x < tgt)
  let accept : RATMSym → Bool :=
    if ge? then (fun s ↦ decide (s = .blank || s = .one))
    else (fun s ↦ decide (s = .zero))
  have hacc : accept (cmpSym x tgt) = ok := by
    cases ge? <;> by_cases hx1 : x = tgt <;> by_cases hx2 : x < tgt <;>
      simp [accept, ok, cmpSym, hx1, hx2]; omega
  have ha7 := haltsWith_workBinCmp (by decide : xt ≠ yt) (by decide : xt ≠ lfCmpF)
    (by decide : yt ≠ lfCmpF) inp (t₀ + s1 + s2 + s3 + s4 + s5 + s6) B w_tgt x tgt ts6
    (by
      dsimp only [ts6, ts5, ts4, ts2, ts1]
      repeat (rw [workTapes_setWorkTape_ne (by decide)])
      rw [workTapes_setWorkTape_self]; exact hfx)
    (by
      dsimp only [ts6, ts5, ts4, ts2, ts1]
      repeat (rw [workHeads_setWorkTape_ne (by decide)])
      rw [workHeads_setWorkTape_self])
    (by dsimp only [ts6]; rw [workTapes_setWorkTape_self]; exact hfyt)
    (by dsimp only [ts6]; rw [workHeads_setWorkTape_self])
    (by
      dsimp only [ts6, ts5, ts4, ts2, ts1]
      repeat (rw [workTapes_setWorkTape_ne (by decide)])
      exact (hmt mtCmpF).1)
    (by
      dsimp only [ts6, ts5, ts4, ts2, ts1]
      repeat (rw [workHeads_setWorkTape_ne (by decide)])
      exact (hmt mtCmpF).2)
  have ha8 : ∀ t8, (flagToOutF lfCmpF accept).HaltsWith inp t8 _ 1
      (setWorkTape ts6 lfOutF (flagSym ok) 0) := fun t8 ↦ by
    have hf := haltsWith_flagToOutF (by decide : lfCmpF ≠ lfOutF) accept inp t8 ts6
      (cmpSym x tgt)
      (by
        dsimp only [ts6, ts5, ts4, ts2, ts1]
        repeat (rw [workTapes_setWorkTape_ne (by decide)])
        exact (hmt mtCmpF).1)
      (by
        dsimp only [ts6, ts5, ts4, ts2, ts1]
        repeat (rw [workHeads_setWorkTape_ne (by decide)])
        exact (hmt mtCmpF).2)
      (by
        dsimp only [ts6, ts5, ts4, ts2, ts1]
        repeat (rw [workTapes_setWorkTape_ne (by decide)])
        exact (hmt mtOutF).1)
      (by
        dsimp only [ts6, ts5, ts4, ts2, ts1]
        repeat (rw [workHeads_setWorkTape_ne (by decide)])
        exact (hmt mtOutF).2)
    rwa [hacc] at hf
  have ha9 : ∀ t9, (clearWork xt).HaltsWith inp t9
      (setWorkTape ts6 lfOutF (flagSym ok) 0) (4 * B + 5)
      (setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts lfIdA f_m 0)
        lfIdB f_r 0) zt f_zr 0) yt f_yt 0) lfOutF (flagSym ok) 0) := fun t9 ↦ by
    have hcomm : setWorkTape ts6 lfOutF (flagSym ok) 0 =
        setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts
          lfIdA f_m 0) lfIdB f_r 0) zt f_zr 0) yt f_yt 0) lfOutF (flagSym ok) 0)
          xt fx 0 := by
      dsimp only [ts6, ts5, ts4, ts2, ts1]
      rw [setWorkTape_comm (by decide : xt ≠ lfIdA),
        setWorkTape_comm (by decide : xt ≠ lfIdB),
        setWorkTape_comm (by decide : xt ≠ zt),
        setWorkTape_comm (by decide : xt ≠ yt),
        setWorkTape_comm (by decide : xt ≠ lfOutF)]
    rw [hcomm]
    exact haltsWith_clearBin xt inp t9 B x _ fx hfx
      (by repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtXT).1)
      (by repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtXT).2)
  have ha10 : ∀ t10, (clearWork yt).HaltsWith inp t10 _ (4 * (r + 1) + 5)
      (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts lfIdA f_m 0)
        lfIdB f_r 0) zt f_zr 0) lfOutF (flagSym ok) 0) := fun t10 ↦ by
    have hc := haltsWith_clearBin yt inp t10 w_tgt tgt
      (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts lfIdA f_m 0)
        lfIdB f_r 0) zt f_zr 0) lfOutF (flagSym ok) 0) f_yt hfyt
      (by repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtYT).1)
      (by repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtYT).2)
    rw [setWorkTape_comm (by decide : lfOutF ≠ yt)] at hc
    exact haltsWith_mono hc (by omega)
  have ha11 : ∀ t11, (clearWork zt).HaltsWith inp t11 _ (4 * r + 5)
      (setWorkTape (setWorkTape (setWorkTape ts lfIdA f_m 0)
        lfIdB f_r 0) lfOutF (flagSym ok) 0) := fun t11 ↦ by
    have hc := haltsWith_clearBin zt inp t11 w_r r
      (setWorkTape (setWorkTape (setWorkTape ts lfIdA f_m 0)
        lfIdB f_r 0) lfOutF (flagSym ok) 0) f_zr hfzr
      (by repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtZT).1)
      (by repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtZT).2)
    rw [setWorkTape_comm (by decide : lfOutF ≠ zt)] at hc
    exact haltsWith_mono hc (by omega)
  have ha12 : ∀ t12, (clearWork lfIdA).HaltsWith inp t12 _ (4 * M + 5)
      (setWorkTape (setWorkTape ts lfIdB f_r 0) lfOutF (flagSym ok) 0) := fun t12 ↦ by
    have hc := haltsWith_clearUnary lfIdA inp t12 M
      (setWorkTape (setWorkTape ts lfIdB f_r 0) lfOutF (flagSym ok) 0) f_m (hM_eq ▸ hf_m)
      (by repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact hIdA.1)
      (by repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact hIdA.2)
    rw [setWorkTape_comm (by decide : lfOutF ≠ lfIdA),
      setWorkTape_comm (by decide : lfIdB ≠ lfIdA)] at hc
    exact hc
  have ha13 : ∀ t13, (clearWork lfIdB).HaltsWith inp t13 _ (4 * r + 5)
      (setWorkTape ts lfOutF (flagSym ok) 0) := fun t13 ↦ by
    have hc := haltsWith_clearUnary lfIdB inp t13 r
      (setWorkTape ts lfOutF (flagSym ok) 0) f_r hf_r'
      (by rw [workTapes_setWorkTape_ne (by decide)]; exact hIdB.1)
      (by rw [workHeads_setWorkTape_ne (by decide)]; exact hIdB.2)
    rwa [setWorkTape_comm (by decide : lfOutF ≠ lfIdB)] at hc
  exact haltsWith_mono (haltsWith_seq_any ha7 fun t8 ↦
    haltsWith_seq_any (ha8 t8) fun t9 ↦ haltsWith_seq_any (ha9 t9) fun t10 ↦
      haltsWith_seq_any (ha10 t10) fun t11 ↦ haltsWith_seq_any (ha11 t11) fun t12 ↦
        haltsWith_seq_any (ha12 t12) ha13) (by omega)

private lemma cmp2r_step_le (wA fm kDeg n idx : ℕ) :
    25 * wA + 36 * (fm * (binLen n + 2)) + 21 * max 1 (binLen idx) +
        120 * (kDeg * (binLen n + 2)) + 8 * (kDeg + 1) ^ 2 * (binLen n + 2) + 400 ≤
      200 * wA + 200 * (fm * (binLen n + 2)) +
        400 * (0 + 0 + fm + (kDeg + 1) ^ 2 + binLen idx + 10) * (binLen n + 1) + 5500 := by
  have hmax_a := max_one_binLen_le idx
  have hsq : 120 * (kDeg * (binLen n + 2)) + 8 * (kDeg + 1) ^ 2 * (binLen n + 2) +
      21 * max 1 (binLen idx) + 400 ≤
      400 * (0 + 0 + fm + (kDeg + 1) ^ 2 + binLen idx + 10) * (binLen n + 1) + 5500 := by
    have : kDeg ≤ (kDeg + 1) ^ 2 := by nlinarith
    nlinarith [hmax_a]
  omega

private lemma setWorkTape_perm_mulTile (ts : RATMTapes leafK)
    (fx fy fz fW fk fP fi fmT fl : ℤ → RATMSym) :
    setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape
      (setWorkTape (setWorkTape ts (toLeaf mtXT) fx 0) (toLeaf mtYT) fy 0)
        (toLeaf mtZT) fz 0) (toLeaf mtWT) fW 0) (toLeaf mtKT) fk 0)
          (toLeaf mtPT) fP 0) (toLeaf mtIT) fi 0) (toLeaf mtUM) fmT 0) lfOutF fl 0 =
    setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape
      (setWorkTape (setWorkTape ts lfOutF fl 0) (toLeaf mtUM) fmT 0)
        (toLeaf mtIT) fi 0) (toLeaf mtPT) fP 0) (toLeaf mtKT) fk 0)
          (toLeaf mtWT) fW 0) (toLeaf mtZT) fz 0) (toLeaf mtYT) fy 0) (toLeaf mtXT) fx 0 := by
  refine RATMTapes.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) rfl rfl <;>
    · fin_cases j <;> rfl

private theorem haltsWith_decideMulTile (kDeg : ℕ) (px py pz pW pk pP pi : Bool × ℕ)
    (inp : ℕ → RATMSym) (t₀ n fm : ℕ) (tag : DCLTag) (e a' b' wA wE : ℕ)
    (hfm : 1 ≤ fm) (ts : RATMTapes leafK)
    (hinv : LeafHeaderState n fm tag e a' b' wA wE ts) :
    let B := fm * (binLen n + 2)
    let op := LeafSlotOp.mulTile kDeg px py pz pW pk pP pi
    (decideLeafSlotOp op).HaltsWith inp t₀ ts
      (200 * wA + 200 * B + leafSlotOpConst 0 0 fm op * (binLen n + 1) + 5500)
      (setWorkTape ts lfOutF (flagSym (op.eval n B a' b')) 0) := by
  rcases hinv with ⟨hNT, hNThd, hUL, hULhd, hUB, hUBhd, hTag, hTaghd, hE, hEhd,
    hA, hAhd, hB, hBhd, hmt, hIdA, hIdB, hT1, hT2, hIdx⟩
  let B := fm * (binLen n + 2)
  have hB1 : 1 ≤ B := Nat.mul_pos hfm (by omega)
  let M := kDeg * (binLen n + 2)
  let vx := binChunk (if px.1 then b' else a') B px.2
  let vy := binChunk (if py.1 then b' else a') B py.2
  let vz := binChunk (if pz.1 then b' else a') B pz.2
  let vW := binChunk (if pW.1 then b' else a') B pW.2
  let vk := binChunk (if pk.1 then b' else a') B pk.2
  let vP := binChunk (if pP.1 then b' else a') B pP.2
  let vi := binChunk (if pi.1 then b' else a') B pi.2
  let bd9 := 598 * B + 2204 * M + 4540
  let bd8 := bd9 + 8 * (kDeg + 1) ^ 2 * (binLen n + 2) + 15
  let bd7 := 25 * wA + 22 * B + 21 * max 1 (binLen pi.2) + 47 + bd8
  let bd6 := 25 * wA + 22 * B + 21 * max 1 (binLen pP.2) + 47 + bd7
  let bd5 := 25 * wA + 22 * B + 21 * max 1 (binLen pk.2) + 47 + bd6
  let bd4 := 25 * wA + 22 * B + 21 * max 1 (binLen pW.2) + 47 + bd5
  let bd3 := 25 * wA + 22 * B + 21 * max 1 (binLen pz.2) + 47 + bd4
  let bd2 := 25 * wA + 22 * B + 21 * max 1 (binLen py.2) + 47 + bd3
  obtain ⟨fx, hfx, ha1⟩ := haltsWith_extractSlot (dst := toLeaf mtXT) (by decide) (by decide)
    (by decide) (by decide) (by decide) px.1 px.2 inp t₀ wA B a' b' hB1 ts hA hAhd hB hBhd
    hUB hUBhd hIdA.1 hIdA.2 hT1.1 hT1.2 (hmt mtXT).1 (hmt mtXT).2
  refine haltsWith_mono (haltsWith_seq_of ha1 (b₂ := bd2) fun s1 _ _ ↦ ?_) ?_
  · let ts1 := setWorkTape ts (toLeaf mtXT) fx 0
    have hi1 : ∀ j : Fin leafK, 25 ≤ j.1 →
        ts1.workTapes j = ts.workTapes j ∧ ts1.workHeads j = ts.workHeads j := fun j hj ↦
      ⟨wt_toLeaf_hi hj _ _ _ _, wh_toLeaf_hi hj _ _ _ _⟩
    obtain ⟨fy, hfy, ha2⟩ := haltsWith_extractSlot_toLeaf mtYT py.1 py.2 inp (t₀ + s1)
      wA B a' b' hB1 ts ts1 hi1 hA hAhd hB hBhd hUB hUBhd hIdA.1 hIdA.2 hT1.1 hT1.2
      (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtYT).1)
      (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtYT).2)
    refine haltsWith_seq_of ha2 (b₂ := bd3) fun s2 _ _ ↦ ?_
    let ts2 := setWorkTape ts1 (toLeaf mtYT) fy 0
    have hi2 : ∀ j : Fin leafK, 25 ≤ j.1 →
        ts2.workTapes j = ts.workTapes j ∧ ts2.workHeads j = ts.workHeads j := fun j hj ↦
      ⟨(wt_toLeaf_hi hj _ _ _ _).trans (hi1 j hj).1,
       (wh_toLeaf_hi hj _ _ _ _).trans (hi1 j hj).2⟩
    obtain ⟨fz, hfz, ha3⟩ := haltsWith_extractSlot_toLeaf mtZT pz.1 pz.2 inp (t₀ + s1 + s2)
      wA B a' b' hB1 ts ts2 hi2 hA hAhd hB hBhd hUB hUBhd hIdA.1 hIdA.2 hT1.1 hT1.2
      (by dsimp only [ts2, ts1]; repeat (rw [workTapes_setWorkTape_ne (by decide)])
          exact (hmt mtZT).1)
      (by dsimp only [ts2, ts1]; repeat (rw [workHeads_setWorkTape_ne (by decide)])
          exact (hmt mtZT).2)
    refine haltsWith_seq_of ha3 (b₂ := bd4) fun s3 _ _ ↦ ?_
    let ts3 := setWorkTape ts2 (toLeaf mtZT) fz 0
    have hi3 : ∀ j : Fin leafK, 25 ≤ j.1 →
        ts3.workTapes j = ts.workTapes j ∧ ts3.workHeads j = ts.workHeads j := fun j hj ↦
      ⟨(wt_toLeaf_hi hj _ _ _ _).trans (hi2 j hj).1,
       (wh_toLeaf_hi hj _ _ _ _).trans (hi2 j hj).2⟩
    obtain ⟨fW, hfW, ha4⟩ := haltsWith_extractSlot_toLeaf mtWT pW.1 pW.2 inp
      (t₀ + s1 + s2 + s3) wA B a' b' hB1 ts ts3 hi3 hA hAhd hB hBhd hUB hUBhd
      hIdA.1 hIdA.2 hT1.1 hT1.2
      (by dsimp only [ts3, ts2, ts1]; repeat (rw [workTapes_setWorkTape_ne (by decide)])
          exact (hmt mtWT).1)
      (by dsimp only [ts3, ts2, ts1]; repeat (rw [workHeads_setWorkTape_ne (by decide)])
          exact (hmt mtWT).2)
    refine haltsWith_seq_of ha4 (b₂ := bd5) fun s4 _ _ ↦ ?_
    let ts4 := setWorkTape ts3 (toLeaf mtWT) fW 0
    have hi4 : ∀ j : Fin leafK, 25 ≤ j.1 →
        ts4.workTapes j = ts.workTapes j ∧ ts4.workHeads j = ts.workHeads j := fun j hj ↦
      ⟨(wt_toLeaf_hi hj _ _ _ _).trans (hi3 j hj).1,
       (wh_toLeaf_hi hj _ _ _ _).trans (hi3 j hj).2⟩
    obtain ⟨fk, hfk, ha5⟩ := haltsWith_extractSlot_toLeaf mtKT pk.1 pk.2 inp
      (t₀ + s1 + s2 + s3 + s4) wA B a' b' hB1 ts ts4 hi4 hA hAhd hB hBhd hUB hUBhd
      hIdA.1 hIdA.2 hT1.1 hT1.2
      (by dsimp only [ts4, ts3, ts2, ts1]; repeat (rw [workTapes_setWorkTape_ne (by decide)])
          exact (hmt mtKT).1)
      (by dsimp only [ts4, ts3, ts2, ts1]; repeat (rw [workHeads_setWorkTape_ne (by decide)])
          exact (hmt mtKT).2)
    refine haltsWith_seq_of ha5 (b₂ := bd6) fun s5 _ _ ↦ ?_
    let ts5 := setWorkTape ts4 (toLeaf mtKT) fk 0
    have hi5 : ∀ j : Fin leafK, 25 ≤ j.1 →
        ts5.workTapes j = ts.workTapes j ∧ ts5.workHeads j = ts.workHeads j := fun j hj ↦
      ⟨(wt_toLeaf_hi hj _ _ _ _).trans (hi4 j hj).1,
       (wh_toLeaf_hi hj _ _ _ _).trans (hi4 j hj).2⟩
    obtain ⟨fP, hfP, ha6⟩ := haltsWith_extractSlot_toLeaf mtPT pP.1 pP.2 inp
      (t₀ + s1 + s2 + s3 + s4 + s5) wA B a' b' hB1 ts ts5 hi5 hA hAhd hB hBhd hUB hUBhd
      hIdA.1 hIdA.2 hT1.1 hT1.2
      (by dsimp only [ts5, ts4, ts3, ts2, ts1]
          repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtPT).1)
      (by dsimp only [ts5, ts4, ts3, ts2, ts1]
          repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtPT).2)
    refine haltsWith_seq_of ha6 (b₂ := bd7) fun s6 _ _ ↦ ?_
    let ts6 := setWorkTape ts5 (toLeaf mtPT) fP 0
    have hi6 : ∀ j : Fin leafK, 25 ≤ j.1 →
        ts6.workTapes j = ts.workTapes j ∧ ts6.workHeads j = ts.workHeads j := fun j hj ↦
      ⟨(wt_toLeaf_hi hj _ _ _ _).trans (hi5 j hj).1,
       (wh_toLeaf_hi hj _ _ _ _).trans (hi5 j hj).2⟩
    obtain ⟨fi, hfi, ha7⟩ := haltsWith_extractSlot_toLeaf mtIT pi.1 pi.2 inp
      (t₀ + s1 + s2 + s3 + s4 + s5 + s6) wA B a' b' hB1 ts ts6 hi6 hA hAhd hB hBhd
      hUB hUBhd hIdA.1 hIdA.2 hT1.1 hT1.2
      (by dsimp only [ts6, ts5, ts4, ts3, ts2, ts1]
          repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtIT).1)
      (by dsimp only [ts6, ts5, ts4, ts3, ts2, ts1]
          repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtIT).2)
    refine haltsWith_seq_of ha7 (b₂ := bd8) fun s7 _ _ ↦ ?_
    let ts7 := setWorkTape ts6 (toLeaf mtIT) fi 0
    have hM_eq : 2 * kDeg + kDeg * binLen n = M := by ring
    obtain ⟨fmT, hfmT, ha8⟩ := haltsWith_buildLinearUnary
      (by decide : lfULen ≠ toLeaf mtUM) inp (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7)
      (2 * kDeg) kDeg (binLen n) ts7
      (fun j hj ↦ by
        dsimp only [ts7, ts6, ts5, ts4, ts3, ts2, ts1]
        repeat (rw [wt_toLeaf_hi (by decide)])
        rw [hUL.1 j hj]; decide)
      (by dsimp only [ts7, ts6, ts5, ts4, ts3, ts2, ts1]
          repeat (rw [wt_toLeaf_hi (by decide)])
          exact hUL.2 (-1) (Or.inl (by decide)))
      (by dsimp only [ts7, ts6, ts5, ts4, ts3, ts2, ts1]
          repeat (rw [wt_toLeaf_hi (by decide)])
          exact hUL.2 (binLen n : ℤ) (Or.inr le_rfl))
      (by dsimp only [ts7, ts6, ts5, ts4, ts3, ts2, ts1]
          repeat (rw [wh_toLeaf_hi (by decide)]); exact hULhd)
      (by dsimp only [ts7, ts6, ts5, ts4, ts3, ts2, ts1]
          repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtUM).1)
      (by dsimp only [ts7, ts6, ts5, ts4, ts3, ts2, ts1]
          repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtUM).2)
    rw [hM_eq, setWorkTape_swap_unchanged (by decide : toLeaf mtUM ≠ lfULen) ts7 fmT 0
      (by dsimp only [ts7, ts6, ts5, ts4, ts3, ts2, ts1]
          repeat (rw [wh_toLeaf_hi (by decide)]); exact hULhd)] at ha8
    have h4M : 4 * (2 * kDeg) + 5 + kDeg * (4 * M + 6 * binLen n + 10) ≤
        8 * (kDeg + 1) ^ 2 * (binLen n + 2) + 15 := by
      have : M = 2 * kDeg + kDeg * binLen n := hM_eq.symm
      nlinarith
    refine haltsWith_mono (haltsWith_seq_of ha8 (b₂ := bd9) fun s8 _ _ ↦ ?_) (by omega)
    let ts8 := setWorkTape ts7 (toLeaf mtUM) fmT 0
    have hpres : ∀ i : Fin mtK, i ≠ mtXT → i ≠ mtYT → i ≠ mtZT → i ≠ mtWT →
        i ≠ mtKT → i ≠ mtPT → i ≠ mtIT → i ≠ mtUM →
        (projTapes ts8).workTapes i = ts.workTapes (toLeaf i) ∧
        (projTapes ts8).workHeads i = ts.workHeads (toLeaf i) := by
      intro i h1 h2 h3 h4 h5 h6 h7 h8
      have hn : ∀ j : Fin mtK, i ≠ j → toLeaf i ≠ toLeaf j := fun _ hj ↦ toLeaf_ne_of_ne hj
      simp only [projTapes, ts8, ts7, ts6, ts5, ts4, ts3, ts2, ts1]
      rw [workTapes_setWorkTape_ne (hn _ h8), workTapes_setWorkTape_ne (hn _ h7),
        workTapes_setWorkTape_ne (hn _ h6), workTapes_setWorkTape_ne (hn _ h5),
        workTapes_setWorkTape_ne (hn _ h4), workTapes_setWorkTape_ne (hn _ h3),
        workTapes_setWorkTape_ne (hn _ h2), workTapes_setWorkTape_ne (hn _ h1),
        workHeads_setWorkTape_ne (hn _ h8), workHeads_setWorkTape_ne (hn _ h7),
        workHeads_setWorkTape_ne (hn _ h6), workHeads_setWorkTape_ne (hn _ h5),
        workHeads_setWorkTape_ne (hn _ h4), workHeads_setWorkTape_ne (hn _ h3),
        workHeads_setWorkTape_ne (hn _ h2), workHeads_setWorkTape_ne (hn _ h1)]
      exact ⟨rfl, rfl⟩
    have hk : ∀ i : Fin mtK, (i ≠ mtXT ∧ i ≠ mtYT ∧ i ≠ mtZT ∧ i ≠ mtWT ∧ i ≠ mtKT ∧
        i ≠ mtPT ∧ i ≠ mtIT ∧ i ≠ mtUM) →
        IsBlankTape ((projTapes ts8).workTapes i) ∧ (projTapes ts8).workHeads i = 0 := by
      intro i ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      have ⟨e1, e2⟩ := hpres i h1 h2 h3 h4 h5 h6 h7 h8
      rw [e1, e2]; exact hmt i
    have hscr8 : TileScratchBlank (projTapes ts8) :=
      ⟨hk _ (by decide), hk _ (by decide), hk _ (by decide), hk _ (by decide),
       hk _ (by decide), hk _ (by decide), hk _ (by decide), hk _ (by decide),
       hk _ (by decide), hk _ (by decide)⟩
    have pt_x : (projTapes ts8).workTapes mtXT = fx ∧ (projTapes ts8).workHeads mtXT = 0 := by
      dsimp only [projTapes, ts8, ts7, ts6, ts5, ts4, ts3, ts2, ts1]
      simp [toLeaf, mtXT, mtYT, mtZT, mtWT, mtKT, mtPT, mtIT, mtUM, Fin.ext_iff]
    have pt_y : (projTapes ts8).workTapes mtYT = fy ∧ (projTapes ts8).workHeads mtYT = 0 := by
      dsimp only [projTapes, ts8, ts7, ts6, ts5, ts4, ts3, ts2]
      simp [toLeaf, mtYT, mtZT, mtWT, mtKT, mtPT, mtIT, mtUM]
    have pt_z : (projTapes ts8).workTapes mtZT = fz ∧ (projTapes ts8).workHeads mtZT = 0 := by
      dsimp only [projTapes, ts8, ts7, ts6, ts5, ts4, ts3]
      simp [toLeaf, mtZT, mtWT, mtKT, mtPT, mtIT, mtUM]
    have pt_W : (projTapes ts8).workTapes mtWT = fW ∧ (projTapes ts8).workHeads mtWT = 0 := by
      dsimp only [projTapes, ts8, ts7, ts6, ts5, ts4]
      simp [toLeaf, mtWT, mtKT, mtPT, mtIT, mtUM]
    have pt_k : (projTapes ts8).workTapes mtKT = fk ∧ (projTapes ts8).workHeads mtKT = 0 := by
      dsimp only [projTapes, ts8, ts7, ts6, ts5]
      simp [toLeaf, mtKT, mtPT, mtIT, mtUM]
    have pt_P : (projTapes ts8).workTapes mtPT = fP ∧ (projTapes ts8).workHeads mtPT = 0 := by
      dsimp only [projTapes, ts8, ts7, ts6]
      simp [toLeaf, mtPT, mtIT, mtUM]
    have pt_i : (projTapes ts8).workTapes mtIT = fi ∧ (projTapes ts8).workHeads mtIT = 0 := by
      dsimp only [projTapes, ts8, ts7]
      simp [toLeaf, mtIT, mtUM]
    obtain ⟨fout, ok, hok_iff, hfout, ha9_mt⟩ := haltsWith_mulTileCheck inp
      (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8) M B B B B B B B
      vx vy vz vW vk vP vi (projTapes ts8)
      (pt_x.1.symm ▸ hfx) pt_x.2 (pt_y.1.symm ▸ hfy) pt_y.2 (pt_z.1.symm ▸ hfz) pt_z.2
      (pt_W.1.symm ▸ hfW) pt_W.2 (pt_k.1.symm ▸ hfk) pt_k.2 (pt_P.1.symm ▸ hfP) pt_P.2
      (pt_i.1.symm ▸ hfi) pt_i.2
      (by dsimp only [projTapes, ts8]; rw [workTapes_setWorkTape_self]; exact hM_eq ▸ hfmT)
      (by dsimp only [projTapes, ts8]; rw [workHeads_setWorkTape_self])
      (hk _ (by decide)).1 (hk _ (by decide)).2 (hk _ (by decide)).1 (hk _ (by decide)).2
      (hk _ (by decide)).1 (hk _ (by decide)).2 (hk _ (by decide)).1 (hk _ (by decide)).2
      (hk _ (by decide)).1 (hk _ (by decide)).2 (hk _ (by decide)).1 (hk _ (by decide)).2
      (hk _ (by decide)).1 (hk _ (by decide)).2 hscr8
    have ha9 := haltsWith_liftTMBlock ha9_mt
    rw [mergeTapes_setWorkTape_toLeaf] at ha9
    let ev := (LeafSlotOp.mulTile kDeg px py pz pW pk pP pi).eval n B a' b'
    have hok_eq : ok = ev := Bool.eq_iff_iff.mpr (by
      dsimp only [ev, LeafSlotOp.eval, MulTilePred] at hok_iff ⊢
      simpa [vx, vy, vz, vW, vk, vP, vi, M] using hok_iff)
    have hf_eq : fout = flagSym ev := by rw [← hok_eq]; exact isFlagTape_eq_flagSym hfout
    rw [hf_eq] at ha9
    let fl := flagSym ev
    let m8 := setWorkTape ts lfOutF fl 0
    let m7 := setWorkTape m8 (toLeaf mtUM) fmT 0
    let m6 := setWorkTape m7 (toLeaf mtIT) fi 0
    let m5 := setWorkTape m6 (toLeaf mtPT) fP 0
    let m4 := setWorkTape m5 (toLeaf mtKT) fk 0
    let m3 := setWorkTape m4 (toLeaf mtWT) fW 0
    let m2 := setWorkTape m3 (toLeaf mtZT) fz 0
    let m1 := setWorkTape m2 (toLeaf mtYT) fy 0
    have hc1 : ∀ t, (clearWork (toLeaf mtXT)).HaltsWith inp t
        (setWorkTape ts8 lfOutF fl 0) (4 * B + 5) m1 := fun t ↦ by
      rw [show setWorkTape ts8 lfOutF fl 0 = setWorkTape m1 (toLeaf mtXT) fx 0 from
        setWorkTape_perm_mulTile ts fx fy fz fW fk fP fi fmT fl]
      exact haltsWith_clearBin (toLeaf mtXT) inp t B vx m1 fx hfx
        (by dsimp only [m1, m2, m3, m4, m5, m6, m7, m8]
            repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtXT).1)
        (by dsimp only [m1, m2, m3, m4, m5, m6, m7, m8]
            repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtXT).2)
    have hc2 : ∀ t, (clearWork (toLeaf mtYT)).HaltsWith inp t m1 (4 * B + 5) m2 := fun t ↦
      haltsWith_clearBin (toLeaf mtYT) inp t B vy m2 fy hfy
        (by dsimp only [m2, m3, m4, m5, m6, m7, m8]
            repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtYT).1)
        (by dsimp only [m2, m3, m4, m5, m6, m7, m8]
            repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtYT).2)
    have hc3 : ∀ t, (clearWork (toLeaf mtZT)).HaltsWith inp t m2 (4 * B + 5) m3 := fun t ↦
      haltsWith_clearBin (toLeaf mtZT) inp t B vz m3 fz hfz
        (by dsimp only [m3, m4, m5, m6, m7, m8]
            repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtZT).1)
        (by dsimp only [m3, m4, m5, m6, m7, m8]
            repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtZT).2)
    have hc4 : ∀ t, (clearWork (toLeaf mtWT)).HaltsWith inp t m3 (4 * B + 5) m4 := fun t ↦
      haltsWith_clearBin (toLeaf mtWT) inp t B vW m4 fW hfW
        (by dsimp only [m4, m5, m6, m7, m8]
            repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtWT).1)
        (by dsimp only [m4, m5, m6, m7, m8]
            repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtWT).2)
    have hc5 : ∀ t, (clearWork (toLeaf mtKT)).HaltsWith inp t m4 (4 * B + 5) m5 := fun t ↦
      haltsWith_clearBin (toLeaf mtKT) inp t B vk m5 fk hfk
        (by dsimp only [m5, m6, m7, m8]
            repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtKT).1)
        (by dsimp only [m5, m6, m7, m8]
            repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtKT).2)
    have hc6 : ∀ t, (clearWork (toLeaf mtPT)).HaltsWith inp t m5 (4 * B + 5) m6 := fun t ↦
      haltsWith_clearBin (toLeaf mtPT) inp t B vP m6 fP hfP
        (by dsimp only [m6, m7, m8]
            repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtPT).1)
        (by dsimp only [m6, m7, m8]
            repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtPT).2)
    have hc7 : ∀ t, (clearWork (toLeaf mtIT)).HaltsWith inp t m6 (4 * B + 5) m7 := fun t ↦
      haltsWith_clearBin (toLeaf mtIT) inp t B vi m7 fi hfi
        (by dsimp only [m7, m8]
            repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtIT).1)
        (by dsimp only [m7, m8]
            repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtIT).2)
    have hc8 : ∀ t, (clearWork (toLeaf mtUM)).HaltsWith inp t m7 (4 * M + 5) m8 := fun t ↦
      haltsWith_clearUnary (toLeaf mtUM) inp t M m8 fmT (hM_eq ▸ hfmT)
        (by dsimp only [m8]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtUM).1)
        (by dsimp only [m8]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtUM).2)
    exact haltsWith_mono (haltsWith_seq_any ha9 fun t1 ↦
      haltsWith_seq_any (hc1 t1) fun t2 ↦ haltsWith_seq_any (hc2 t2) fun t3 ↦
        haltsWith_seq_any (hc3 t3) fun t4 ↦ haltsWith_seq_any (hc4 t4) fun t5 ↦
          haltsWith_seq_any (hc5 t5) fun t6 ↦ haltsWith_seq_any (hc6 t6) fun t7 ↦
            haltsWith_seq_any (hc7 t7) hc8) (by dsimp only [bd9]; omega)
  · have hx1 := max_one_binLen_le px.2; have hy1 := max_one_binLen_le py.2
    have hz1 := max_one_binLen_le pz.2; have hW1 := max_one_binLen_le pW.2
    have hk1 := max_one_binLen_le pk.2; have hP1 := max_one_binLen_le pP.2
    have hi1 := max_one_binLen_le pi.2
    dsimp only [leafSlotOpConst, LeafSlotOp.eval]
    simp only [Nat.zero_add, bd2, bd3, bd4, bd5, bd6, bd7, bd8, bd9]
    have hk2 : kDeg ≤ (kDeg + 1) ^ 2 := by nlinarith
    have hbn2 : binLen n + 2 ≤ 2 * (binLen n + 1) := by omega
    have hB2 : B ≤ 2 * fm * (binLen n + 1) := by
      calc B = fm * (binLen n + 2) := rfl
        _ ≤ fm * (2 * (binLen n + 1)) := Nat.mul_le_mul_left fm hbn2
        _ = 2 * fm * (binLen n + 1) := by ring
    have hM2 : M ≤ 2 * (kDeg + 1) ^ 2 * (binLen n + 1) := by
      calc M = kDeg * (binLen n + 2) := rfl
        _ ≤ (kDeg + 1) ^ 2 * (2 * (binLen n + 1)) := Nat.mul_le_mul hk2 hbn2
        _ = 2 * (kDeg + 1) ^ 2 * (binLen n + 1) := by ring
    have hk3 : 8 * (kDeg + 1) ^ 2 * (binLen n + 2) ≤
        16 * (kDeg + 1) ^ 2 * (binLen n + 1) := by
      calc 8 * (kDeg + 1) ^ 2 * (binLen n + 2)
          ≤ 8 * (kDeg + 1) ^ 2 * (2 * (binLen n + 1)) := Nat.mul_le_mul_left _ hbn2
        _ = 16 * (kDeg + 1) ^ 2 * (binLen n + 1) := by ring
    let S := binLen px.2 + binLen py.2 + binLen pz.2 + binLen pW.2 +
      binLen pk.2 + binLen pP.2 + binLen pi.2
    have hS : 21 * S ≤ 21 * S * (binLen n + 1) := le_mul_binLen_add_one _ n
    have h1 : 552 * B ≤ 1104 * fm * (binLen n + 1) := by
      calc 552 * B ≤ 552 * (2 * fm * (binLen n + 1)) := Nat.mul_le_mul_left 552 hB2
        _ = 1104 * fm * (binLen n + 1) := by ring
    have h2 : 2204 * M ≤ 4408 * (kDeg + 1) ^ 2 * (binLen n + 1) := by
      calc 2204 * M ≤ 2204 * (2 * (kDeg + 1) ^ 2 * (binLen n + 1)) := Nat.mul_le_mul_left _ hM2
        _ = 4408 * (kDeg + 1) ^ 2 * (binLen n + 1) := by ring
    have hbig : 1104 * fm + 4424 * (kDeg + 1) ^ 2 + 21 * S ≤
        6000 * (fm + (kDeg + 1) ^ 2 + S + 10) := by omega
    have hmul := Nat.mul_le_mul_right (binLen n + 1) hbig
    have heq0 : (1104 * fm + 4424 * (kDeg + 1) ^ 2 + 21 * S) * (binLen n + 1) =
        1104 * fm * (binLen n + 1) + 4408 * (kDeg + 1) ^ 2 * (binLen n + 1) +
          16 * (kDeg + 1) ^ 2 * (binLen n + 1) + 21 * S * (binLen n + 1) := by ring
    have heq1 : 6000 * (fm + (kDeg + 1) ^ 2 + S + 10) * (binLen n + 1) =
        6000 * (fm + (kDeg + 1) ^ 2 + binLen px.2 + binLen py.2 + binLen pz.2 +
          binLen pW.2 + binLen pk.2 + binLen pP.2 + binLen pi.2 + 10) *
          (binLen n + 1) := by ring
    omega

theorem haltsWith_decideLeafSlotOp (op : LeafSlotOp) (inp : ℕ → RATMSym)
    (t₀ n fm : ℕ) (tag : DCLTag) (e a' b' wA wE : ℕ) (hfm : 1 ≤ fm) (ts : RATMTapes leafK)
    (hinv : LeafHeaderState n fm tag e a' b' wA wE ts) :
    let B := fm * (binLen n + 2)
    (decideLeafSlotOp op).HaltsWith inp t₀ ts
      (200 * wA + 200 * B + leafSlotOpConst 0 0 fm op * (binLen n + 1) + 5500)
      (setWorkTape ts lfOutF (flagSym (op.eval n B a' b')) 0) := by
  have hinv0 := hinv
  rcases hinv with ⟨hNT, hNThd, hUL, hULhd, hUB, hUBhd, hTag, hTaghd, hE, hEhd,
    hA, hAhd, hB, hBhd, hmt, hIdA, hIdB, hT1, hT2, hIdx⟩
  let B := fm * (binLen n + 2)
  have hB1 : 1 ≤ B := Nat.mul_pos hfm (by omega)
  cases op with
  | eqVar a b =>
      refine haltsWith_mono (haltsWith_decideCmpPair _ (fun u v ↦ decide (u = v))
        (fun u v ↦ ?_) a b inp t₀ n fm tag e a' b' wA wE hfm ts hinv0) ?_
      · by_cases h1 : u = v <;> by_cases h2 : u < v <;> simp [cmpSym, h1, h2]
      · have hmax_a := max_one_binLen_le a.2
        have hmax_b := max_one_binLen_le b.2
        dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
        have hmul := le_mul_binLen_add_one (200 * (fm + binLen a.2 + binLen b.2 + 10)) n
        omega
  | neVar a b =>
      refine haltsWith_mono (haltsWith_decideCmpPair _ (fun u v ↦ decide (u ≠ v))
        (fun u v ↦ ?_) a b inp t₀ n fm tag e a' b' wA wE hfm ts hinv0) ?_
      · by_cases h1 : u = v <;> by_cases h2 : u < v <;> simp [cmpSym, h1, h2]
      · have hmax_a := max_one_binLen_le a.2
        have hmax_b := max_one_binLen_le b.2
        dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
        have hmul := le_mul_binLen_add_one (200 * (fm + binLen a.2 + binLen b.2 + 10)) n
        omega
  | leVar a b =>
      refine haltsWith_mono (haltsWith_decideCmpPair _ (fun u v ↦ decide (u ≤ v))
        (fun u v ↦ ?_) a b inp t₀ n fm tag e a' b' wA wE hfm ts hinv0) ?_
      · by_cases h1 : u = v <;> by_cases h2 : u < v <;>
          simp [cmpSym, h1, h2] <;> omega
      · have hmax_a := max_one_binLen_le a.2
        have hmax_b := max_one_binLen_le b.2
        dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
        have hmul := le_mul_binLen_add_one (200 * (fm + binLen a.2 + binLen b.2 + 10)) n
        omega
  | ltVar a b =>
      refine haltsWith_mono (haltsWith_decideCmpPair _ (fun u v ↦ decide (u < v))
        (fun u v ↦ ?_) a b inp t₀ n fm tag e a' b' wA wE hfm ts hinv0) ?_
      · by_cases h1 : u = v <;> by_cases h2 : u < v <;>
          simp [cmpSym, h1, h2]
      · have hmax_a := max_one_binLen_le a.2
        have hmax_b := max_one_binLen_le b.2
        dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
        have hmul := le_mul_binLen_add_one (200 * (fm + binLen a.2 + binLen b.2 + 10)) n
        omega
  | bitVar a b =>
      refine haltsWith_mono (haltsWith_decideBitPair false a b inp t₀ n fm tag e a' b' wA wE
        hfm ts hinv0) ?_
      have hmax_a := max_one_binLen_le a.2
      have hmax_b := max_one_binLen_le b.2
      dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
      have hmul := le_mul_binLen_add_one (200 * (fm + binLen a.2 + binLen b.2 + 10)) n
      omega
  | nbitVar a b =>
      refine haltsWith_mono (haltsWith_decideBitPair true a b inp t₀ n fm tag e a' b' wA wE
        hfm ts hinv0) ?_
      have hmax_a := max_one_binLen_le a.2
      have hmax_b := max_one_binLen_le b.2
      dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
      have hmul := le_mul_binLen_add_one (200 * (fm + binLen a.2 + binLen b.2 + 10)) n
      omega
  | eqConst a c =>
      let xt := toLeaf mtXT; let x := binChunk (if a.1 then b' else a') B a.2
      obtain ⟨fx, hfx, ha1⟩ := haltsWith_extractSlot (dst := xt) (by decide) (by decide) (by decide)
        (by decide) (by decide) a.1 a.2 inp t₀ wA B a' b' hB1 ts hA hAhd hB hBhd hUB hUBhd
        hIdA.1 hIdA.2 hT1.1 hT1.2 (hmt mtXT).1 (hmt mtXT).2
      refine haltsWith_mono (haltsWith_seq_of ha1
        (b₂ := 2 * max B (max 1 (binLen c)) + 6 * B + 9 * max 1 (binLen c) + 27)
        fun s1 _ _ ↦ ?_) ?_
      · let ts1 := setWorkTape ts xt fx 0
        have ha2 := haltsWith_checkBinConstEq (by decide : xt ≠ lfTmp1)
          (by decide : xt ≠ lfCmpF) (by decide : xt ≠ lfOutF) c inp (t₀ + s1) B x ts1
          (by dsimp only [ts1]; rw [workTapes_setWorkTape_self]; exact hfx)
          (by dsimp only [ts1]; rw [workHeads_setWorkTape_self])
          (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hT1.1)
          (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hT1.2)
          (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtCmpF).1)
          (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtCmpF).2)
          (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtOutF).1)
          (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtOutF).2)
        have ha3 : ∀ t2, (clearWork xt).HaltsWith inp t2
            (setWorkTape ts1 lfOutF (flagSym (decide (x = c))) 0) (4 * B + 5)
            (setWorkTape ts lfOutF (flagSym (decide (x = c))) 0) := fun t2 ↦ by
          have hc := haltsWith_clearBin xt inp t2 B x
            (setWorkTape ts lfOutF (flagSym (decide (x = c))) 0) fx hfx
            (by rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtXT).1)
            (by rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtXT).2)
          rwa [setWorkTape_comm (by decide : lfOutF ≠ xt)] at hc
        exact haltsWith_mono (haltsWith_seq_any ha2 ha3) (by omega)
      · have hmax_a := max_one_binLen_le a.2
        have hmax_c := max_one_binLen_le c
        dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
        have hmul := le_mul_binLen_add_one (200 * (fm + binLen a.2 + binLen c + 10)) n
        omega
  | eqN a =>
      let xt := toLeaf mtXT; let x := binChunk (if a.1 then b' else a') B a.2
      obtain ⟨fx, hfx, ha1⟩ := haltsWith_extractSlot (dst := xt) (by decide) (by decide) (by decide)
        (by decide) (by decide) a.1 a.2 inp t₀ wA B a' b' hB1 ts hA hAhd hB hBhd hUB hUBhd
        hIdA.1 hIdA.2 hT1.1 hT1.2 (hmt mtXT).1 (hmt mtXT).2
      refine haltsWith_mono (haltsWith_seq_of ha1
        (b₂ := 2 * max B (binLen n) + 6 * B + 2 * binLen n + 17)
        fun s1 _ _ ↦ ?_) ?_
      · let ts1 := setWorkTape ts xt fx 0
        have ha2 := haltsWith_workBinCmp (by decide : xt ≠ lfNT) (by decide : xt ≠ lfCmpF)
          (by decide : lfNT ≠ lfCmpF) inp (t₀ + s1) B (binLen n) x n ts1
          (by dsimp only [ts1]; rw [workTapes_setWorkTape_self]; exact hfx)
          (by dsimp only [ts1]; rw [workHeads_setWorkTape_self])
          (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hNT)
          (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hNThd)
          (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtCmpF).1)
          (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtCmpF).2)
        have ha3 : ∀ t2, (flagToOutF lfCmpF (fun s ↦ decide (s = .blank))).HaltsWith inp t2
            (setWorkTape ts1 lfCmpF (Function.update (ts1.workTapes lfCmpF) 0 (cmpSym x n)) 0)
            1 (setWorkTape ts1 lfOutF (flagSym (decide (x = n))) 0) := fun t2 ↦ by
          have hcmp_eq : decide (cmpSym x n = .blank) = decide (x = n) := by
            by_cases h : x = n <;> simp [cmpSym, h]; split_ifs <;> simp
          have hf := haltsWith_flagToOutF (by decide : lfCmpF ≠ lfOutF)
            (fun s ↦ decide (s = .blank)) inp t2 ts1 (cmpSym x n)
            (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtCmpF).1)
            (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtCmpF).2)
            (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtOutF).1)
            (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtOutF).2)
          rwa [hcmp_eq] at hf
        have ha4 : ∀ t3, (clearWork xt).HaltsWith inp t3
            (setWorkTape ts1 lfOutF (flagSym (decide (x = n))) 0) (4 * B + 5)
            (setWorkTape ts lfOutF (flagSym (decide (x = n))) 0) := fun t3 ↦ by
          have hc := haltsWith_clearBin xt inp t3 B x
            (setWorkTape ts lfOutF (flagSym (decide (x = n))) 0) fx hfx
            (by rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtXT).1)
            (by rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtXT).2)
          rwa [setWorkTape_comm (by decide : lfOutF ≠ xt)] at hc
        exact haltsWith_mono (haltsWith_seq_any ha2 fun t2 ↦ haltsWith_seq_any (ha3 t2) ha4)
          (by omega)
      · have hmax_a := max_one_binLen_le a.2
        have hB_def : B = fm * (binLen n + 2) := rfl
        have hmax_B : max B (binLen n) ≤ B := max_le le_rfl (by nlinarith)
        dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
        have hmul := le_mul_binLen_add_one (200 * (fm + binLen a.2 + 10)) n
        nlinarith [hmax_a, hB_def, hmax_B, hmul]
  | addEq a b c =>
      let xt := toLeaf mtXT; let yt := toLeaf mtYT; let zt := toLeaf mtZT
      let x := binChunk (if a.1 then b' else a') B a.2
      let y := binChunk (if b.1 then b' else a') B b.2
      let z := binChunk (if c.1 then b' else a') B c.2
      obtain ⟨fx, hfx, ha1⟩ := haltsWith_extractSlot (dst := xt) (by decide) (by decide) (by decide)
        (by decide) (by decide) a.1 a.2 inp t₀ wA B a' b' hB1 ts hA hAhd hB hBhd hUB hUBhd
        hIdA.1 hIdA.2 hT1.1 hT1.2 (hmt mtXT).1 (hmt mtXT).2
      refine haltsWith_mono (haltsWith_seq_of ha1
        (b₂ := 50 * wA + 76 * B + 21 * max 1 (binLen b.2) + 21 * max 1 (binLen c.2) + 126)
        fun s1 _ _ ↦ ?_) ?_
      · let ts1 := setWorkTape ts xt fx 0
        obtain ⟨fy, hfy, ha2⟩ := haltsWith_extractSlot (dst := yt) (by decide) (by decide)
          (by decide) (by decide) (by decide) b.1 b.2 inp (t₀ + s1) wA B a' b' hB1 ts1
          (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hA)
          (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hAhd)
          (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hB)
          (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hBhd)
          (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hUB)
          (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hUBhd)
          (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hIdA.1)
          (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hIdA.2)
          (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hT1.1)
          (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hT1.2)
          (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtYT).1)
          (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtYT).2)
        refine haltsWith_mono (haltsWith_seq_of ha2
          (b₂ := 25 * wA + 54 * B + 21 * max 1 (binLen c.2) + 79)
          fun s2 _ _ ↦ ?_) (by omega)
        let ts2 := setWorkTape ts1 yt fy 0
        obtain ⟨fz, hfz, ha3⟩ := haltsWith_extractSlot (dst := zt) (by decide) (by decide)
          (by decide) (by decide) (by decide) c.1 c.2 inp (t₀ + s1 + s2) wA B a' b' hB1 ts2
          (by dsimp only [ts2, ts1]; repeat (rw [wt_toLeaf_hi (by decide)]); exact hA)
          (by dsimp only [ts2, ts1]; repeat (rw [wh_toLeaf_hi (by decide)]); exact hAhd)
          (by dsimp only [ts2, ts1]; repeat (rw [wt_toLeaf_hi (by decide)]); exact hB)
          (by dsimp only [ts2, ts1]; repeat (rw [wh_toLeaf_hi (by decide)]); exact hBhd)
          (by dsimp only [ts2, ts1]; repeat (rw [wt_toLeaf_hi (by decide)]); exact hUB)
          (by dsimp only [ts2, ts1]; repeat (rw [wh_toLeaf_hi (by decide)]); exact hUBhd)
          (by dsimp only [ts2, ts1]; repeat (rw [wt_toLeaf_hi (by decide)]); exact hIdA.1)
          (by dsimp only [ts2, ts1]; repeat (rw [wh_toLeaf_hi (by decide)]); exact hIdA.2)
          (by dsimp only [ts2, ts1]; repeat (rw [wt_toLeaf_hi (by decide)]); exact hT1.1)
          (by dsimp only [ts2, ts1]; repeat (rw [wh_toLeaf_hi (by decide)]); exact hT1.2)
          (by dsimp only [ts2, ts1]
              repeat (rw [workTapes_setWorkTape_ne (by decide)]); exact (hmt mtZT).1)
          (by dsimp only [ts2, ts1]
              repeat (rw [workHeads_setWorkTape_ne (by decide)]); exact (hmt mtZT).2)
        refine haltsWith_mono (haltsWith_seq_of ha3 (b₂ := 32 * B + 32) fun s3 _ _ ↦ ?_)
          (by omega)
        let ts3 := setWorkTape ts2 zt fz 0
        obtain ⟨res, hres, ha4⟩ := haltsWith_workBinAddEq (by decide : xt ≠ yt)
          (by decide : xt ≠ zt) (by decide : xt ≠ lfOkF) (by decide : yt ≠ zt)
          (by decide : yt ≠ lfOkF) (by decide : zt ≠ lfOkF) inp (t₀ + s1 + s2 + s3) B B B x y z
          ts3
          (by dsimp only [ts3, ts2, ts1]; repeat (rw [workTapes_setWorkTape_ne (by decide)])
              rw [workTapes_setWorkTape_self]; exact hfx)
          (by dsimp only [ts3, ts2, ts1]; repeat (rw [workHeads_setWorkTape_ne (by decide)])
              rw [workHeads_setWorkTape_self])
          (by dsimp only [ts3, ts2]; repeat (rw [workTapes_setWorkTape_ne (by decide)])
              rw [workTapes_setWorkTape_self]; exact hfy)
          (by dsimp only [ts3, ts2]; repeat (rw [workHeads_setWorkTape_ne (by decide)])
              rw [workHeads_setWorkTape_self])
          (by dsimp only [ts3]; rw [workTapes_setWorkTape_self]; exact hfz)
          (by dsimp only [ts3]; rw [workHeads_setWorkTape_self])
          (by dsimp only [ts3, ts2, ts1]; repeat (rw [workTapes_setWorkTape_ne (by decide)])
              exact (hmt mtOkF).1)
          (by dsimp only [ts3, ts2, ts1]; repeat (rw [workHeads_setWorkTape_ne (by decide)])
              exact (hmt mtOkF).2)
        have ha5 : ∀ t5, (flagToOutF lfOkF (fun s ↦ decide (s = .blank))).HaltsWith inp t5
            (setWorkTape ts3 lfOkF (Function.update (ts3.workTapes lfOkF) 0 res) 0) 1
            (setWorkTape ts3 lfOutF (flagSym (decide (x + y = z))) 0) := fun t5 ↦ by
          have hf := haltsWith_flagToOutF (by decide : lfOkF ≠ lfOutF)
            (fun s ↦ decide (s = .blank)) inp t5 ts3 res
            (by dsimp only [ts3, ts2, ts1]; repeat (rw [workTapes_setWorkTape_ne (by decide)])
                exact (hmt mtOkF).1)
            (by dsimp only [ts3, ts2, ts1]; repeat (rw [workHeads_setWorkTape_ne (by decide)])
                exact (hmt mtOkF).2)
            (by dsimp only [ts3, ts2, ts1]; repeat (rw [workTapes_setWorkTape_ne (by decide)])
                exact (hmt mtOutF).1)
            (by dsimp only [ts3, ts2, ts1]; repeat (rw [workHeads_setWorkTape_ne (by decide)])
                exact (hmt mtOutF).2)
          simpa [hres] using hf
        let fl := flagSym (decide (x + y = z))
        let mid1 := setWorkTape (setWorkTape (setWorkTape ts yt fy 0) zt fz 0) lfOutF fl 0
        let mid2 := setWorkTape (setWorkTape ts zt fz 0) lfOutF fl 0
        have ha6 : ∀ t6, (clearWork xt).HaltsWith inp t6
            (setWorkTape ts3 lfOutF fl 0) (4 * B + 5) mid1 := fun t6 ↦ by
          have hcomm : setWorkTape ts3 lfOutF fl 0 = setWorkTape mid1 xt fx 0 := by
            dsimp only [mid1, ts3, ts2, ts1]
            rw [setWorkTape_comm (by decide : xt ≠ yt), setWorkTape_comm (by decide : xt ≠ zt),
              setWorkTape_comm (by decide : xt ≠ lfOutF)]
          rw [hcomm]
          exact haltsWith_clearBin xt inp t6 B x mid1 fx hfx
            (by dsimp only [mid1]; repeat (rw [workTapes_setWorkTape_ne (by decide)])
                exact (hmt mtXT).1)
            (by dsimp only [mid1]; repeat (rw [workHeads_setWorkTape_ne (by decide)])
                exact (hmt mtXT).2)
        have ha7 : ∀ t7, (clearWork yt).HaltsWith inp t7 mid1 (4 * B + 5) mid2 := fun t7 ↦ by
          have hcomm : mid1 = setWorkTape mid2 yt fy 0 := by
            dsimp only [mid1, mid2]
            rw [setWorkTape_comm (by decide : yt ≠ zt), setWorkTape_comm (by decide : yt ≠ lfOutF)]
          rw [hcomm]
          exact haltsWith_clearBin yt inp t7 B y mid2 fy hfy
            (by dsimp only [mid2]; repeat (rw [workTapes_setWorkTape_ne (by decide)])
                exact (hmt mtYT).1)
            (by dsimp only [mid2]; repeat (rw [workHeads_setWorkTape_ne (by decide)])
                exact (hmt mtYT).2)
        have ha8 : ∀ t8, (clearWork zt).HaltsWith inp t8 mid2 (4 * B + 5)
            (setWorkTape ts lfOutF fl 0) := fun t8 ↦ by
          have hc := haltsWith_clearBin zt inp t8 B z (setWorkTape ts lfOutF fl 0) fz hfz
            (by rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtZT).1)
            (by rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtZT).2)
          rwa [setWorkTape_comm (by decide : lfOutF ≠ zt)] at hc
        exact haltsWith_mono (haltsWith_seq_any ha4 fun t5 ↦ haltsWith_seq_any (ha5 t5)
          fun t6 ↦ haltsWith_seq_any (ha6 t6) fun t7 ↦
            haltsWith_seq_any (ha7 t7) ha8) (by omega)
      · have hmax_a := max_one_binLen_le a.2
        have hmax_b := max_one_binLen_le b.2
        have hmax_c := max_one_binLen_le c.2
        dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
        have hmul := le_mul_binLen_add_one
          (250 * (fm + binLen a.2 + binLen b.2 + binLen c.2 + 10)) n
        omega
  | ltTwoPow mult a =>
      let xt := toLeaf mtXT; let x := binChunk (if a.1 then b' else a') B a.2
      obtain ⟨fx, hfx, ha1⟩ := haltsWith_extractSlot (dst := xt) (by decide) (by decide) (by decide)
        (by decide) (by decide) a.1 a.2 inp t₀ wA B a' b' hB1 ts hA hAhd hB hBhd hUB hUBhd
        hIdA.1 hIdA.2 hT1.1 hT1.2 (hmt mtXT).1 (hmt mtXT).2
      refine haltsWith_mono (haltsWith_seq_of ha1
        (b₂ := 16 * (mult + 1) ^ 2 * (binLen n + 2) + 8 * B + 35)
        fun s1 _ _ ↦ ?_) ?_
      · let ts1 := setWorkTape ts xt fx 0
        have ha2 := haltsWith_checkLtTwoPowTape (by decide : xt ≠ lfULen)
          (by decide : xt ≠ lfTmp1) (by decide : xt ≠ lfOutF) mult inp (t₀ + s1) B x n ts1
          (by dsimp only [ts1]; rw [workTapes_setWorkTape_self]; exact hfx)
          (by dsimp only [ts1]; rw [workHeads_setWorkTape_self])
          (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hUL)
          (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hULhd)
          (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hT1.1)
          (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hT1.2)
          (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtOutF).1)
          (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtOutF).2)
        have ha3 : ∀ t2, (clearWork xt).HaltsWith inp t2
            (setWorkTape ts1 lfOutF (flagSym (decide (x < 2 ^ (mult * (binLen n + 2))))) 0)
            (4 * B + 5)
            (setWorkTape ts lfOutF (flagSym (decide (x < 2 ^ (mult * (binLen n + 2))))) 0) :=
          fun t2 ↦ by
            have hc := haltsWith_clearBin xt inp t2 B x
              (setWorkTape ts lfOutF (flagSym (decide (x < 2 ^ (mult * (binLen n + 2))))) 0) fx hfx
              (by rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtXT).1)
              (by rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtXT).2)
            rwa [setWorkTape_comm (by decide : lfOutF ≠ xt)] at hc
        exact haltsWith_mono (haltsWith_seq_any ha2 ha3) (by omega)
      · have hmax_a := max_one_binLen_le a.2
        dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
        have h1 : 16 * (mult + 1) ^ 2 * (binLen n + 2) + 21 * max 1 (binLen a.2) ≤
            200 * (fm + (mult + 1) ^ 2 + binLen a.2 + 10) * (binLen n + 1) := by
          nlinarith [hmax_a]
        omega
  | geTwoPow mult a =>
      let xt := toLeaf mtXT; let x := binChunk (if a.1 then b' else a') B a.2
      obtain ⟨fx, hfx, ha1⟩ := haltsWith_extractSlot (dst := xt) (by decide) (by decide) (by decide)
        (by decide) (by decide) a.1 a.2 inp t₀ wA B a' b' hB1 ts hA hAhd hB hBhd hUB hUBhd
        hIdA.1 hIdA.2 hT1.1 hT1.2 (hmt mtXT).1 (hmt mtXT).2
      have hsub : (seq (extractSlot a.1 a.2 xt)
          (seq (checkLtTwoPowTape xt mult) (clearWork xt))).HaltsWith inp t₀ ts
          (200 * wA + 200 * B +
            leafSlotOpConst 0 0 fm (.geTwoPow mult a) * (binLen n + 1) + 5000)
          (setWorkTape ts lfOutF (flagSym (decide (x < 2 ^ (mult * (binLen n + 2))))) 0) := by
        refine haltsWith_mono (haltsWith_seq_of ha1
          (b₂ := 16 * (mult + 1) ^ 2 * (binLen n + 2) + 8 * B + 35)
          fun s1 _ _ ↦ ?_) ?_
        · let ts1 := setWorkTape ts xt fx 0
          have ha2 := haltsWith_checkLtTwoPowTape (by decide : xt ≠ lfULen)
            (by decide : xt ≠ lfTmp1) (by decide : xt ≠ lfOutF) mult inp (t₀ + s1) B x n ts1
            (by dsimp only [ts1]; rw [workTapes_setWorkTape_self]; exact hfx)
            (by dsimp only [ts1]; rw [workHeads_setWorkTape_self])
            (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hUL)
            (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hULhd)
            (by dsimp only [ts1]; rw [wt_toLeaf_hi (by decide)]; exact hT1.1)
            (by dsimp only [ts1]; rw [wh_toLeaf_hi (by decide)]; exact hT1.2)
            (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtOutF).1)
            (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtOutF).2)
          have ha3 : ∀ t2, (clearWork xt).HaltsWith inp t2
              (setWorkTape ts1 lfOutF (flagSym (decide (x < 2 ^ (mult * (binLen n + 2))))) 0)
              (4 * B + 5)
              (setWorkTape ts lfOutF (flagSym (decide (x < 2 ^ (mult * (binLen n + 2))))) 0) :=
            fun t2 ↦ by
              have hc := haltsWith_clearBin xt inp t2 B x
                (setWorkTape ts lfOutF (flagSym (decide (x < 2 ^ (mult * (binLen n + 2))))) 0)
                fx hfx
                (by rw [workTapes_setWorkTape_ne (by decide)]; exact (hmt mtXT).1)
                (by rw [workHeads_setWorkTape_ne (by decide)]; exact (hmt mtXT).2)
              rwa [setWorkTape_comm (by decide : lfOutF ≠ xt)] at hc
          exact haltsWith_mono (haltsWith_seq_any ha2 ha3) (by omega)
        · have hmax_a := max_one_binLen_le a.2
          dsimp only [leafSlotOpConst]; simp only [Nat.zero_add]
          have h1 : 16 * (mult + 1) ^ 2 * (binLen n + 2) + 21 * max 1 (binLen a.2) ≤
              200 * (fm + (mult + 1) ^ 2 + binLen a.2 + 10) * (binLen n + 1) := by
            nlinarith [hmax_a]
          omega
      have hnot := haltsWith_notOutF hsub
      have hneg : (!decide (x < 2 ^ (mult * (binLen n + 2)))) =
          decide (2 ^ (mult * (binLen n + 2)) ≤ x) := by
        by_cases h : x < 2 ^ (mult * (binLen n + 2)) <;> simp [h]; omega
      rw [hneg] at hnot
      refine haltsWith_mono hnot ?_
      dsimp only [leafSlotOpConst]; omega
  | lt2r kDeg a =>
      exact haltsWith_mono (by simpa [decideLeafSlotOp, LeafSlotOp.eval] using
        haltsWith_cmp2rOrRBlock true false kDeg a inp t₀ n fm tag e a' b' wA wE hfm ts hinv0)
        (cmp2r_step_le wA fm kDeg n a.2)
  | ge2r kDeg a =>
      exact haltsWith_mono (by simpa [decideLeafSlotOp, LeafSlotOp.eval] using
        haltsWith_cmp2rOrRBlock true true kDeg a inp t₀ n fm tag e a' b' wA wE hfm ts hinv0)
        (cmp2r_step_le wA fm kDeg n a.2)
  | ltR kDeg a =>
      exact haltsWith_mono (by simpa [decideLeafSlotOp, LeafSlotOp.eval] using
        haltsWith_cmp2rOrRBlock false false kDeg a inp t₀ n fm tag e a' b' wA wE hfm ts hinv0)
        (cmp2r_step_le wA fm kDeg n a.2)
  | geR kDeg a =>
      exact haltsWith_mono (by simpa [decideLeafSlotOp, LeafSlotOp.eval] using
        haltsWith_cmp2rOrRBlock false true kDeg a inp t₀ n fm tag e a' b' wA wE hfm ts hinv0)
        (cmp2r_step_le wA fm kDeg n a.2)
  | mulTile kDeg px py pz pW pk pP pi =>
      exact haltsWith_decideMulTile kDeg px py pz pW pk pP pi inp t₀ n fm tag e a' b' wA wE
        hfm ts hinv0

theorem haltsWith_decideDlogLeafOp {arity : ℕ} (loc : Fin arity → Bool × ℕ)
    (op : DlogLeafOp arity) (inp : ℕ → RATMSym) (t₀ n fm : ℕ) (tag : DCLTag)
    (e a' b' wA wE : ℕ) (hfm : 1 ≤ fm) (ts : RATMTapes leafK)
    (hinv : LeafHeaderState n fm tag e a' b' wA wE ts) :
    let B := fm * (binLen n + 2)
    let env := fun i ↦ binChunk (if (loc i).1 then b' else a') B (loc i).2
    (decideDlogLeafOp loc op).HaltsWith inp t₀ ts
      (200 * wA + 200 * B + leafSlotOpConst 0 0 fm (op.toLeafSlotOp loc) * (binLen n + 1) + 5500)
      (setWorkTape ts lfOutF (flagSym (op.eval n env)) 0) := by
  simpa [decideDlogLeafOp, LeafSlotOp.eval_toLeafSlotOp] using
    haltsWith_decideLeafSlotOp (op.toLeafSlotOp loc) inp t₀ n fm tag e a' b' wA wE hfm ts hinv

end TMBlock
end Papers.lipics_mfcs_2024_10
