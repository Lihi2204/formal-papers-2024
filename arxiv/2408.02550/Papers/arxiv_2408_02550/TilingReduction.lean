module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PeriodicBorder
public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Tiling Reduction: Binary Bounded Tiling to Periodic Bounded Tiling

Formalization of Section 3 of Michał Makowski's paper
*On the Complexity of the Conditional Independence Implication Problem With Bounded Cardinalities*
(`arXiv:2408.02550v1`), constructing the polynomial-time many-one reductions from
`Binary Bounded Tiling` to `Periodic Bounded Tiling` and `Power-of-two Periodic Bounded Tiling`.

## Main declarations

- `reduceBinaryToPeriodic`, `mem_binaryBoundedTilingLang_iff_reduceBinaryToPeriodic`.
- `reduceBinaryToPowTwoPeriodic`, `mem_binaryBoundedTilingLang_iff_reduceBinaryToPowTwoPeriodic`.
- `encodePeriodicOutput`, `encodePeriodicOutput_spec` (polynomial-time computability proofs live in
  `TilingReductionPoly`).

## Source correspondence

- `ci-conexptime.tex`, Section 3 (`Final conversion` and
  `Variant with only powers of two` `\label{section:powers-of-two}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open Computability

private lemma normalizeBinaryInst_size_ge_six (inst : BinaryBoundedTilingInst) :
    6 ≤ (normalizeBinaryInst inst).size := by
  rw [normalizeBinaryInst_def]
  by_cases h6 : 6 ≤ inst.size
  · simp [h6]
  · simp only [h6, ↓reduceIte]; omega

private def prodStartPred {D₁ D₂ : TilingSystem} (start₁ : Fin D₁.numTiles)
    (end₂ : Fin D₂.numTiles) (q : Fin (prodTilingSystem D₁ D₂).numTiles) : Bool :=
  decide ((finProdFinEquiv.symm q).1 = start₁ ∧ (finProdFinEquiv.symm q).2 = end₂)

private def prodFinalPred {D₁ D₂ : TilingSystem}
    (start₂ : Fin D₂.numTiles) (q : Fin (prodTilingSystem D₁ D₂).numTiles) : Bool :=
  decide ((finProdFinEquiv.symm q).2 = start₂)

/-- Polynomial-time many-one reduction from `Binary Bounded Tiling` to
`Periodic Bounded Tiling` (`Section 3`, `Final conversion`). -/
def reduceBinaryToPeriodic (inst : BinaryBoundedTilingInst) : PeriodicBoundedTilingInst :=
  if inst.size = 0 then
    { D := ⟨1, fun _ _ ↦ false, fun _ _ ↦ false⟩
      targetTile := ⟨0, Nat.one_pos⟩
      maxWidth := 0
      maxHeight := 0 }
  else
    let inst' := normalizeBinaryInst inst
    have hsize6 : 6 ≤ inst'.size := normalizeBinaryInst_size_ge_six inst
    let p := chooseCounterParams inst'.size
    have hp := chooseCounterParams_spec hsize6
    let C := counterTilingSystem p.1 p.2 hp.1 hp.2.1
    let D' := prodTilingSystem inst'.D C
    { D := periodicBorderSystem D' (prodStartPred inst'.startTile counterEndTile)
        (prodFinalPred counterStartTile)
      targetTile := borderCenterTile
      maxWidth := inst'.size + 1
      maxHeight := inst'.size + 1 }

/-- Polynomial-time many-one reduction from `Binary Bounded Tiling` to
`Power-of-two Periodic Bounded Tiling` (`Section 3`). -/
def reduceBinaryToPowTwoPeriodic (inst : BinaryBoundedTilingInst) : PowTwoPeriodicTilingInst :=
  if inst.size = 0 then
    { expWidth := 0
      expHeight := 0
      D := ⟨1, fun _ _ ↦ false, fun _ _ ↦ false⟩
      targetTile := ⟨0, Nat.one_pos⟩ }
  else
    let r := reduceBinaryToPeriodic inst
    let e := (encodeBinaryNat (normalizeBinaryInst inst).size).length
    { expWidth := e
      expHeight := e
      D := r.D
      targetTile := r.targetTile }

section ReductionCorrectness

private lemma counterDims_of_prod {D₁ : TilingSystem} {b k' : ℕ} {hb : 0 < b}
    {hk' : k' < 2 ^ b} {size' : ℕ} (hdim : k' + b + 2 = size') {W' H' : ℕ}
    (f' : Fin W' → Fin H' →
      Fin (prodTilingSystem D₁ (counterTilingSystem b k' hb hk')).numTiles)
    (hf' : IsValidTiling (prodTilingSystem D₁ (counterTilingSystem b k' hb hk')) f')
    (hW : 0 < W') (hH : 0 < H')
    (hEnd : (finProdFinEquiv.symm (f' ⟨0, hW⟩ ⟨0, hH⟩)).2 = counterEndTile)
    (hStart : (finProdFinEquiv.symm (f' ⟨W' - 1, Nat.sub_lt hW Nat.one_pos⟩
      ⟨H' - 1, Nat.sub_lt hH Nat.one_pos⟩)).2 = counterStartTile) :
    W' = size' ∧ H' = size' := by
  rw [isValidTiling_prodTilingSystem_iff] at hf'
  obtain ⟨hW', hH'⟩ := counterTiling_exact_size hW hH
    (fun m n ↦ (finProdFinEquiv.symm (f' m n)).2) hf'.2 hStart hEnd
  exact ⟨by omega, by omega⟩

/-- Correctness of `reduceBinaryToPeriodic`: `inst ∈ binaryBoundedTilingLang` iff
`reduceBinaryToPeriodic inst ∈ periodicBoundedTilingLang`. -/
theorem mem_binaryBoundedTilingLang_iff_reduceBinaryToPeriodic
    (inst : BinaryBoundedTilingInst) :
    inst ∈ binaryBoundedTilingLang ↔ reduceBinaryToPeriodic inst ∈ periodicBoundedTilingLang := by
  by_cases h0 : inst.size = 0
  · simp [reduceBinaryToPeriodic, h0]
  · rw [mem_binaryBoundedTilingLang_iff_normalizeBinaryInst h0]
    unfold reduceBinaryToPeriodic; simp only [h0, ↓reduceIte]
    set inst' := normalizeBinaryInst inst
    set p := chooseCounterParams inst'.size
    have hp := chooseCounterParams_spec (normalizeBinaryInst_size_ge_six inst)
    set C := counterTilingSystem p.1 p.2 hp.1 hp.2.1
    set D' := prodTilingSystem inst'.D C
    let S := prodStartPred inst'.startTile (counterEndTile (hb := hp.1) (hk' := hp.2.1))
    let F := prodFinalPred (D₁ := inst'.D) (counterStartTile (hb := hp.1) (hk' := hp.2.1))
    have hsizeD' : ∀ {W' H' : ℕ} (f' : Fin W' → Fin H' → Fin D'.numTiles),
        IsValidTiling D' f' → ∀ (hW : 0 < W') (hH : 0 < H'),
        S (f' ⟨0, hW⟩ ⟨0, hH⟩) = true →
        F (f' ⟨W' - 1, Nat.sub_lt hW Nat.one_pos⟩ ⟨H' - 1, Nat.sub_lt hH Nat.one_pos⟩) = true →
        W' = inst'.size ∧ H' = inst'.size := by
      intro W' H' f' hf' hW hH hS hF
      simp only [S, F, prodStartPred, prodFinalPred, decide_eq_true_eq] at hS hF
      exact counterDims_of_prod hp.2.2 f' hf' hW hH hS.2 hF
    rw [mem_periodicBoundedTilingLang_iff]; dsimp only
    have hsize6 : 6 ≤ inst'.size := normalizeBinaryInst_size_ge_six inst
    have hdim : p.2 + p.1 + 2 = inst'.size := hp.2.2
    rw [periodicBorderSystem_iff D' S F (by omega) hsizeD', mem_binaryBoundedTilingLang_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hk0, f, hf, hf0⟩
      obtain ⟨c, hc, hcStart, hcEnd⟩ := counterTiling_exists hp.1 hp.2.1
      let c' (x y : Fin inst'.size) : Fin C.numTiles :=
        c ⟨x.1, hdim.symm ▸ x.2⟩ ⟨y.1, hdim.symm ▸ y.2⟩
      have hc' : IsValidTiling C c' := by
        rw [isValidTiling_def] at hc ⊢
        exact ⟨fun m hm n ↦ hc.1 m (hdim.symm ▸ hm) ⟨n.1, hdim.symm ▸ n.2⟩,
          fun m n hn ↦ hc.2 ⟨m.1, hdim.symm ▸ m.2⟩ n (hdim.symm ▸ hn)⟩
      let f' (x y : Fin inst'.size) : Fin D'.numTiles := finProdFinEquiv (f x y, c' x y)
      have hf' : IsValidTiling D' f' := by
        rw [isValidTiling_prodTilingSystem_iff]; simpa [f'] using ⟨hf, hc'⟩
      refine ⟨hk0, f', hf', ?_, ?_⟩
      · dsimp only [S, prodStartPred, f', c']; rw [Equiv.symm_apply_apply, decide_eq_true_eq]
        exact ⟨by simpa [inst'] using hf0, by simpa using hcEnd⟩
      · dsimp only [F, prodFinalPred, f', c']; rw [Equiv.symm_apply_apply, decide_eq_true_eq]
        have hlast : (⟨inst'.size - 1, hdim.symm ▸ Nat.sub_lt hk0 Nat.one_pos⟩ :
            Fin (p.2 + p.1 + 2)) = ⟨p.2 + p.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only [C] at hcStart ⊢
        rw [hlast]; exact hcStart
    · rintro ⟨hk0, f', hf', hS, _⟩
      rw [isValidTiling_prodTilingSystem_iff] at hf'
      simp only [S, prodStartPred, decide_eq_true_eq] at hS
      exact ⟨hk0, fun m n ↦ (finProdFinEquiv.symm (f' m n)).1, hf'.1, hS.1⟩

/-- Correctness of `reduceBinaryToPowTwoPeriodic`: `inst ∈ binaryBoundedTilingLang` iff
`reduceBinaryToPowTwoPeriodic inst ∈ powTwoPeriodicTilingLang`. -/
theorem mem_binaryBoundedTilingLang_iff_reduceBinaryToPowTwoPeriodic
    (inst : BinaryBoundedTilingInst) :
    inst ∈ binaryBoundedTilingLang ↔
      reduceBinaryToPowTwoPeriodic inst ∈ powTwoPeriodicTilingLang := by
  by_cases h0 : inst.size = 0
  · simp only [mem_binaryBoundedTilingLang_iff, h0, Nat.lt_irrefl,
      reduceBinaryToPowTwoPeriodic, ↓reduceIte, mem_powTwoPeriodicTilingLang_iff,
      mem_periodicBoundedTilingLang_iff]
    refine ⟨fun ⟨hk, _⟩ ↦ hk.elim, fun ⟨W, H, hW, _, hH, _, g, hg, i, j, _⟩ ↦ ?_⟩
    have hwrap := ((isPeriodicTiling_def _ _).mp hg).2.1 hW ⟨0, hH⟩; simp at hwrap
  · have hred : reduceBinaryToPowTwoPeriodic inst =
        { expWidth := (encodeBinaryNat (normalizeBinaryInst inst).size).length
          expHeight := (encodeBinaryNat (normalizeBinaryInst inst).size).length
          D := (reduceBinaryToPeriodic inst).D
          targetTile := (reduceBinaryToPeriodic inst).targetTile } := by
      unfold reduceBinaryToPowTwoPeriodic; simp only [h0, ↓reduceIte]
    rw [mem_binaryBoundedTilingLang_iff_reduceBinaryToPeriodic, hred,
      mem_powTwoPeriodicTilingLang_iff, mem_periodicBoundedTilingLang_iff,
      mem_periodicBoundedTilingLang_iff]
    dsimp only
    set inst' := normalizeBinaryInst inst
    set p := chooseCounterParams inst'.size
    have hsize6 : 6 ≤ inst'.size := normalizeBinaryInst_size_ge_six inst
    have hp := chooseCounterParams_spec hsize6
    set D' := prodTilingSystem inst'.D (counterTilingSystem p.1 p.2 hp.1 hp.2.1)
    let S := prodStartPred inst'.startTile (counterEndTile (hb := hp.1) (hk' := hp.2.1))
    let F := prodFinalPred (D₁ := inst'.D) (counterStartTile (hb := hp.1) (hk' := hp.2.1))
    have hr1 : reduceBinaryToPeriodic inst =
        { D := periodicBorderSystem D' S F, targetTile := borderCenterTile,
          maxWidth := inst'.size + 1, maxHeight := inst'.size + 1 } := by
      unfold reduceBinaryToPeriodic; simp only [h0, ↓reduceIte]; rfl
    rw [hr1]
    dsimp only
    set e := (encodeBinaryNat inst'.size).length
    have he_ge : inst'.size + 1 ≤ 2 ^ e := by
      have hlt := natOfBits_lt_two_pow (encodeBinaryNat inst'.size)
      rw [natOfBits_encodeBinaryNat] at hlt
      exact hlt
    have he_lt : 2 ^ e < 2 * (inst'.size + 1) := by
      have hpow_le : 2 ^ e ≤ 2 ^ (Nat.log 2 inst'.size + 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (length_encodeBinaryNat_le inst'.size)
      have hpow := Nat.pow_log_le_self 2 (by omega : inst'.size ≠ 0)
      rw [pow_succ'] at hpow_le
      have hmul : 2 ^ Nat.log 2 inst'.size ≤ inst'.size := hpow
      omega
    have hsizeD' : ∀ {W' H' : ℕ} (f' : Fin W' → Fin H' → Fin D'.numTiles),
        IsValidTiling D' f' → ∀ (hW : 0 < W') (hH : 0 < H'),
        S (f' ⟨0, hW⟩ ⟨0, hH⟩) = true →
        F (f' ⟨W' - 1, Nat.sub_lt hW Nat.one_pos⟩ ⟨H' - 1, Nat.sub_lt hH Nat.one_pos⟩) = true →
        W' = inst'.size ∧ H' = inst'.size := by
      intro W' H' f' hf' hW hH hS hF
      simp only [S, F, prodStartPred, prodFinalPred, decide_eq_true_eq] at hS hF
      exact counterDims_of_prod hp.2.2 f' hf' hW hH hS.2 hF
    refine ⟨fun ⟨W, H, hW, hWk, hH, hHk, g, hg, i, j, hc⟩ ↦
      ⟨W, H, hW, hWk.trans he_ge, hH, hHk.trans he_ge, g, hg, i, j, hc⟩,
      fun ⟨W, H, hW, hWe, hH, hHe, g, hg, i, j, hc⟩ ↦ ?_⟩
    have hdim : p.2 + p.1 + 2 = inst'.size := hp.2.2
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      periodicBorderSystem_divides D' S F (by omega) hsizeD' g hg i j hc
    have h1 : ∀ k d, 0 < k * d → k * d < 2 * (inst'.size + 1) → k = inst'.size + 1 →
        d = 1 := fun k d hpos hlt hk ↦ by
      subst hk; have hd0 := Nat.pos_of_mul_pos_left hpos
      by_contra hne; have h2d : 2 ≤ d := by omega
      have hle := Nat.mul_le_mul_left (inst'.size + 1) h2d
      rw [Nat.mul_comm] at hle; omega
    have hW_eq : W = inst'.size + 1 := by
      have ha_pos : 0 < (inst'.size + 1) * a := ha ▸ hW
      have ha_lt : (inst'.size + 1) * a < 2 * (inst'.size + 1) := (ha ▸ hWe).trans_lt he_lt
      rw [ha, h1 _ a ha_pos ha_lt rfl, Nat.mul_one]
    have hH_eq : H = inst'.size + 1 := by
      have hb_pos : 0 < (inst'.size + 1) * b := hb ▸ hH
      have hb_lt : (inst'.size + 1) * b < 2 * (inst'.size + 1) := (hb ▸ hHe).trans_lt he_lt
      rw [hb, h1 _ b hb_pos hb_lt rfl, Nat.mul_one]
    subst hW_eq hH_eq
    exact ⟨inst'.size + 1, inst'.size + 1, hW, le_rfl, hH, le_rfl, g, hg, i, j, hc⟩

end ReductionCorrectness

section EncodingHelpers

/-- Polynomial-time conversion from unary `ℕ` to binary `encodeBinaryNat`. -/
lemma computableInPolyTime_unaryToBinary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (natOfBits p.2 + 1)
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    have hval : ComputableInPolyTime
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        encodeBinaryNat (fun p : (ℕ × ℕ) × List Bool ↦ natOfBits p.2) :=
      (computableInPolyTime_snd _ _).comp
        (computableInPolyTime_stripTrailingFalse.reencode fun L ↦
          (stripTrailingFalse_eq_encodeBinaryNat L).symm)
    have hencBin : ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
        encodeBinaryNat :=
      (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
    exact ((hval.prodMk (computableInPolyTime_const _ encodeBinaryNat 1)).comp
      computableInPolyTime_add_binary).comp hencBin
  have hbound : ComputableInPolyTime unaryUnit unaryUnit id :=
    (computableInPolyTime_length unaryUnit).of_eq length_unaryUnit
  have hinv : ∀ n k, iterUnary step (fun _ ↦ encodeBinaryNat 0) n k = encodeBinaryNat k := by
    intro n k; induction k with
    | zero => rw [iterUnary_zero]
    | succ k ih => rw [iterUnary_succ]; dsimp only [step]; rw [ih, natOfBits_encodeBinaryNat]
  have hiter := hbound.iterate_unary
    (computableInPolyTime_const unaryUnit (id : List Bool → List Bool) (encodeBinaryNat 0))
    hstep (Polynomial.X + Polynomial.C 1) fun n j hj ↦ by
      rw [hinv n j, length_unaryUnit]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hj_le : (encodeBinaryNat j).length ≤ j := by
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        · exact (length_encodeBinaryNat_le j).trans (by have := Nat.log_lt_self 2 hj0; omega)
      have hjn : j ≤ n := by simpa using hj
      exact hj_le.trans (by omega)
  rcases computableInPolyTime_iff.mp hiter with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun n ↦ ?_ }⟩
  have hout := M.outputsFun n; dsimp only [id_eq] at hout ⊢; rw [hinv n n] at hout; exact hout

/-- Polynomial-time binary-to-unary conversion bounded by a polynomial-time unary function. -/
lemma computableInPolyTime_binaryToUnaryOfBound {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {f B : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hb : ComputableInPolyTime ea unaryUnit B) (hle : ∀ x, f x ≤ B x) :
    ComputableInPolyTime ea unaryUnit f := by
  have hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p : α × ℕ ↦ decide (p.2 < f p.1)) :=
    (((computableInPolyTime_snd ea unaryUnit).comp computableInPolyTime_unaryToBinary).prodMk
      ((computableInPolyTime_fst ea unaryUnit).comp hf)).comp computableInPolyTime_lt_binary
  refine (hb.count_lt hP).of_eq fun x ↦ ?_
  have hcnt : ∀ m k, k ≤ m → ((List.range m).filter fun i ↦ decide (i < k)).length = k := by
    intro m; induction m with
    | zero => intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; rfl
    | succ m ih =>
      intro k hk; rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil]
      by_cases hkm : k = m + 1
      · subst hkm; rw [List.filter_eq_self.mpr fun i hi ↦
          decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.mp hi))]; simp
      · have hnlt : ¬ (m < k) := by omega
        simp [hnlt, ih k (by omega)]
  exact hcnt (B x) (f x) (hle x)

/-- Length of the leading delimited binary nat item in `L`. -/
def parseNumLen (L : List Bool) : ℕ :=
  ((List.range L.length).filter fun p ↦
    (List.range (p + 1)).all fun q ↦ L.getD (2 * q) false).length

/-- Raw bit payload of the leading delimited binary nat item in `L`. -/
def parseNumBits (L : List Bool) : List Bool :=
  (List.range (parseNumLen L)).map fun q ↦ L.getD (2 * q + 1) false

/-- Suffix of `L` after dropping the leading delimited binary nat item. -/
def parseDropHead (L : List Bool) : List Bool :=
  let off := 2 * parseNumLen L + 2
  (List.range (L.length - off)).map fun i ↦ L.getD (off + i) false

/-- Clamped unary value of the leading delimited binary nat item in `L`. -/
def parseNumUnary (L : List Bool) : ℕ := min (natOfBits (parseNumBits L)) L.length

/-- Tail of `L` after skipping the encoded `TilingSystem` prefix. -/
def parseTail (L : List Bool) : List Bool :=
  let off := 2 * parseNumLen L + 2 + 2 * parseNumUnary L * parseNumUnary L
  (List.range (L.length - off)).map fun i ↦ L.getD (off + i) false

/-- Polynomial-time computability of `parseNumLen`. -/
lemma computableInPolyTime_parseNumLen :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit parseNumLen := by
  have h2q : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      encodeBool (fun y : (List Bool × ℕ) × ℕ ↦ y.1.1.getD (2 * y.2) false) :=
    (((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).prodMk
      (((computableInPolyTime_const _ unaryUnit 2).prodMk (computableInPolyTime_snd _ _)).comp
        computableInPolyTime_mul_unary)).comp computableInPolyTime_list_getD
  have hall : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun x : List Bool × ℕ ↦ (List.range (x.2 + 1)).all fun q ↦ x.1.getD (2 * q) false) :=
    ((computableInPolyTime_snd _ _).comp computableInPolyTime_succ_unary).forall_lt h2q
  exact (computableInPolyTime_length (id : List Bool → List Bool)).count_lt hall

/-- Polynomial-time computability of `parseNumBits`. -/
lemma computableInPolyTime_parseNumBits :
    ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) parseNumBits := by
  have h2q1 : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun x : List Bool × ℕ ↦ x.1.getD (2 * x.2 + 1) false) :=
    ((computableInPolyTime_fst _ _).prodMk
      ((((computableInPolyTime_const _ unaryUnit 2).prodMk (computableInPolyTime_snd _ _)).comp
        computableInPolyTime_mul_unary).comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_list_getD
  exact computableInPolyTime_parseNumLen.build_bool_list h2q1

/-- Polynomial-time computability of `parseDropHead`. -/
lemma computableInPolyTime_parseDropHead :
    ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) parseDropHead := by
  have hoff : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ 2 * parseNumLen L + 2) :=
    ((((computableInPolyTime_const _ unaryUnit 2).prodMk computableInPolyTime_parseNumLen).comp
      computableInPolyTime_mul_unary).prodMk
      (computableInPolyTime_const _ unaryUnit 2)).comp computableInPolyTime_add_unary
  have hbound := ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk hoff).comp
    computableInPolyTime_sub_unary
  have helem : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun x : List Bool × ℕ ↦ x.1.getD (2 * parseNumLen x.1 + 2 + x.2) false) :=
    ((computableInPolyTime_fst _ _).prodMk
      ((((computableInPolyTime_fst _ _).comp hoff).prodMk (computableInPolyTime_snd _ _)).comp
        computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
  exact hbound.build_bool_list helem

/-- Polynomial-time computability of `parseNumUnary`. -/
lemma computableInPolyTime_parseNumUnary :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit parseNumUnary := by
  have hnatOfBits : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
    computableInPolyTime_stripTrailingFalse.reencode fun L ↦
      (stripTrailingFalse_eq_encodeBinaryNat L).symm
  have hbits := computableInPolyTime_parseNumBits.comp hnatOfBits
  have hlenBin := (computableInPolyTime_length (id : List Bool → List Bool)).comp
    computableInPolyTime_unaryToBinary
  have hmin : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat parseNumUnary :=
    (((hbits.prodMk hlenBin).comp computableInPolyTime_le_binary).ite
      hbits hlenBin).of_eq fun L ↦ by
      dsimp only [Function.comp_apply, id_eq, parseNumUnary]; split_ifs with h
      · exact (Nat.min_eq_left (of_decide_eq_true h)).symm
      · exact (Nat.min_eq_right
          (Nat.le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h)))).symm
  exact computableInPolyTime_binaryToUnaryOfBound hmin
    (computableInPolyTime_length (id : List Bool → List Bool)) (fun L ↦ Nat.min_le_right _ _)

/-- Polynomial-time computability of `parseTail`. -/
lemma computableInPolyTime_parseTail :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) parseTail := by
  have hoff : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ 2 * parseNumLen L + 2 + 2 * parseNumUnary L * parseNumUnary L) :=
    (((((computableInPolyTime_const _ unaryUnit 2).prodMk computableInPolyTime_parseNumLen).comp
      computableInPolyTime_mul_unary).prodMk (computableInPolyTime_const _ unaryUnit 2)).comp
      computableInPolyTime_add_unary).prodMk
      ((((computableInPolyTime_const _ unaryUnit 2).prodMk computableInPolyTime_parseNumUnary).comp
        computableInPolyTime_mul_unary).prodMk computableInPolyTime_parseNumUnary |>.comp
        computableInPolyTime_mul_unary) |>.comp computableInPolyTime_add_unary
  have hbound := ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk hoff).comp
    computableInPolyTime_sub_unary
  have helem : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun x : List Bool × ℕ ↦
        x.1.getD (2 * parseNumLen x.1 + 2 +
          2 * parseNumUnary x.1 * parseNumUnary x.1 + x.2) false) :=
    ((computableInPolyTime_fst _ _).prodMk
      ((((computableInPolyTime_fst _ _).comp hoff).prodMk (computableInPolyTime_snd _ _)).comp
        computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
  exact hbound.build_bool_list helem

private lemma encodeBinaryNatList_singleton_props (n : ℕ) (rest : List Bool) :
    let L := encodeBinaryNatList [n] ++ rest
    let p₀ := (encodeBinaryNat n).length
    (encodeBinaryNatList [n]).length = 2 * p₀ + 2 ∧ parseNumLen L = p₀ ∧
    parseNumBits L = encodeBinaryNat n ∧ parseDropHead L = rest ∧
    ∀ i, L.getD (2 * p₀ + 2 + i) false = rest.getD i false := by
  intro L p₀
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hlen : (encodeBinaryNatList [n]).length = 2 * p₀ + 2 := by
    rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil, List.length_append, hfm]
    simp [p₀]
  have hget : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  have hL : L = (encodeBinaryNat n).flatMap (fun b ↦ [true, b]) ++ ([false, false] ++ rest) := by
    simp [L, encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_assoc]
  have hbits0 : ∀ q < p₀, L.getD (2 * q) false = true ∧
      L.getD (2 * q + 1) false = (encodeBinaryNat n).getD q false := by
    intro q hq; rw [hL]; exact (hget _ _ q).1 hq
  have hp0_0 : L.getD (2 * p₀) false = false := by
    rw [hL]; simpa using (hget (encodeBinaryNat n) ([false, false] ++ rest) 0).2
  have hrest : ∀ i, L.getD (2 * p₀ + 2 + i) false = rest.getD i false := by
    intro i; rw [hL]
    simpa [show 2 * p₀ + 2 + i = 2 * p₀ + (i + 2) by omega] using
      (hget (encodeBinaryNat n) ([false, false] ++ rest) (i + 2)).2
  have hLlen : L.length = 2 * p₀ + 2 + rest.length := by rw [List.length_append, hlen]
  have hpLen : parseNumLen L = p₀ := by
    unfold parseNumLen
    have hfilt : ∀ m ≤ L.length, ((List.range m).filter fun p ↦
        (List.range (p + 1)).all fun q ↦ L.getD (2 * q) false).length = min m p₀ := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm; rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
          List.filter_nil]
        by_cases hmp : m < p₀
        · have hall : ((List.range (m + 1)).all fun q ↦ L.getD (2 * q) false) = true := by
            rw [List.all_eq_true]; intro q hq; rw [List.mem_range] at hq
            exact (hbits0 q (by omega)).1
          simp only [hall, ↓reduceIte, List.length_singleton, ihm (by omega)]; omega
        · have hall : ((List.range (m + 1)).all fun q ↦ L.getD (2 * q) false) = false := by
            rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]; push Not
            exact ⟨p₀, List.mem_range.mpr (by omega), by rw [hp0_0]; decide⟩
          simp only [hall, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero,
            ihm (by omega)]; omega
    rw [hfilt L.length le_rfl]; omega
  have hpBits : parseNumBits L = encodeBinaryNat n := by
    unfold parseNumBits; rw [hpLen]
    apply List.ext_getElem (by simp [p₀]) fun q h1 h2 ↦ by
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      have hg := (hbits0 q h1).2
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 2 * q + 1 < L.length),
        List.getElem?_eq_getElem h1] using hg
  have hpDrop : parseDropHead L = rest := by
    unfold parseDropHead; rw [hpLen]
    apply List.ext_getElem (by simp [hLlen]) fun i h1 h2 ↦ by
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 2 * p₀ + 2 + i < L.length),
        List.getElem?_eq_getElem (by omega : i < rest.length)] using hrest i
  exact ⟨hlen, hpLen, hpBits, hpDrop, hrest⟩

private lemma list_getD_append_eq (xs ys : List Bool) (i : ℕ) :
    (xs ++ ys).getD i false =
      if i < xs.length then xs.getD i false else ys.getD (i - xs.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl

private lemma flatMap_finRange_getD (N : ℕ) (f : Fin N → Fin N → Bool) (a b : Fin N) :
    ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ f i j).getD
      (a.1 * N + b.1) false = f a b := by
  have haux : ∀ (l : List (Fin N)) (idx : ℕ),
      (l.flatMap fun i ↦ (List.finRange N).map fun j ↦ f i j).getD idx false =
        if h : idx / N < l.length then f l[idx / N] ⟨idx % N, Nat.mod_lt _ (Fin.pos a)⟩
        else false := by
    intro l; induction l with
    | nil => intro idx; simp
    | cons x xs ih =>
      intro idx; rw [List.flatMap_cons, list_getD_append_eq]
      simp only [List.length_map, List.length_finRange, List.length_cons]
      by_cases hlt : idx < N
      · simp [hlt, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      · have hdiv : idx / N = (idx - N) / N + 1 := by
          conv_lhs => rw [show idx = (idx - N) + N by omega]
          rw [Nat.add_div_right _ (Fin.pos a)]
        have hmod : idx % N = (idx - N) % N := by
          conv_lhs => rw [show idx = (idx - N) + N by omega]
          rw [Nat.add_mod_right]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim), ih (idx - N)]
        simp only [hdiv]
        split_ifs with h1 h2 <;> try omega
        · congr 1; exact Fin.ext hmod.symm
        · rfl
  rw [haux]
  have hdiv : (a.1 * N + b.1) / N = a.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (Fin.pos a), Nat.div_eq_of_lt b.2, Nat.add_zero]
  have hmod : (a.1 * N + b.1) % N = b.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  simp [hdiv, hmod]

private lemma parseBinaryBoundedTilingInst_eq (inst : BinaryBoundedTilingInst) :
    let L := encodeBinaryBoundedTilingInst inst
    let N := inst.D.numTiles
    let p₀ := (encodeBinaryNat N).length
    parseNumLen L = p₀ ∧ parseNumBits L = encodeBinaryNat N ∧ parseNumUnary L = N ∧
    parseNumBits (parseTail L) = encodeBinaryNat inst.startTile.1 ∧
    parseNumBits (parseDropHead (parseTail L)) = encodeBinaryNat inst.size ∧
    (∀ a b : Fin N, L.getD (2 * p₀ + 2 + a.1 * N + b.1) false = inst.D.horiz a b) ∧
    (∀ a b : Fin N, L.getD (2 * p₀ + 2 + N * N + a.1 * N + b.1) false = inst.D.vert a b) := by
  intro L N p₀
  let H := (List.finRange N).flatMap fun a ↦ (List.finRange N).map fun b ↦ inst.D.horiz a b
  let V := (List.finRange N).flatMap fun a ↦ (List.finRange N).map fun b ↦ inst.D.vert a b
  let T := encodeBinaryNatList [inst.startTile.1, inst.size]
  have hL : L = encodeBinaryNatList [N] ++ (H ++ V ++ T) := by
    rw [show L = encodeBinaryBoundedTilingInst inst from rfl,
      encodeBinaryBoundedTilingInst_def, encodeTilingSystem_def]
    simp only [H, V, T, N, encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_assoc]
  obtain ⟨hlen0, hpLen, hpBits, _, hrest⟩ := encodeBinaryNatList_singleton_props N (H ++ V ++ T)
  rw [← hL] at hpLen hpBits hrest
  have hlenH : H.length = N * N := by simp [H, List.length_flatMap]
  have hlenV : V.length = N * N := by simp [V, List.length_flatMap]
  have hpUnary : parseNumUnary L = N := by
    unfold parseNumUnary; rw [hpBits, natOfBits_encodeBinaryNat]
    have : N ≤ N * N := Nat.le_mul_self N
    rw [hL, List.length_append, List.length_append, List.length_append, hlen0, hlenH, hlenV]
    exact Nat.min_eq_left (by omega)
  have hpTail : parseTail L = T := by
    unfold parseTail; rw [hpLen, hpUnary]
    have hLlen : L.length = 2 * p₀ + 2 + 2 * N * N + T.length := by
      rw [hL, List.length_append, List.length_append, List.length_append, hlen0, hlenH, hlenV]
      ring
    apply List.ext_getElem (by simp [hLlen, p₀]) fun i h1 h2 ↦ by
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      have hg := hrest (H.length + V.length + i)
      rw [show 2 * p₀ + 2 + (H.length + V.length + i) = 2 * p₀ + 2 + 2 * N * N + i by
        rw [hlenH, hlenV]; ring] at hg
      have hHV : (H ++ V ++ T).getD (H.length + V.length + i) false = T.getD i false := by
        rw [list_getD_append_eq (H ++ V) T (H.length + V.length + i)]
        simp only [List.length_append, show ¬ (H.length + V.length + i < H.length + V.length) by
          omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hHV] at hg; dsimp only [p₀] at hg
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem
          (by omega : 2 * (encodeBinaryNat N).length + 2 + 2 * N * N + i < L.length),
        List.getElem?_eq_getElem (by omega : i < T.length)] using hg
  have hT_eq : T = encodeBinaryNatList [inst.startTile.1] ++ encodeBinaryNatList [inst.size] := by
    simp [T, encodeBinaryNatList_cons, encodeBinaryNatList_nil]
  obtain ⟨_, _, hsBits, hkDrop, _⟩ :=
    encodeBinaryNatList_singleton_props inst.startTile.1 (encodeBinaryNatList [inst.size])
  rw [← hT_eq] at hsBits hkDrop
  obtain ⟨_, _, hkBits, _, _⟩ := encodeBinaryNatList_singleton_props inst.size []
  rw [List.append_nil] at hkBits
  refine ⟨hpLen, hpBits, hpUnary, by rw [hpTail, hsBits], by rw [hpTail, hkDrop, hkBits],
    fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have hg := hrest (a.1 * N + b.1)
    have hltH : a.1 * N + b.1 < H.length := by rw [hlenH]; nlinarith [a.2, b.2]
    rw [show 2 * p₀ + 2 + a.1 * N + b.1 = 2 * p₀ + 2 + (a.1 * N + b.1) by omega, hg,
      List.append_assoc, list_getD_append_eq]
    simp only [hltH, ↓reduceIte]; exact flatMap_finRange_getD N inst.D.horiz a b
  · have hg := hrest (H.length + (a.1 * N + b.1))
    rw [hlenH] at hg
    have hltV : a.1 * N + b.1 < V.length := by rw [hlenV]; nlinarith [a.2, b.2]
    have hgeH : ¬ (N * N + (a.1 * N + b.1) < N * N) := by omega
    rw [show 2 * p₀ + 2 + N * N + a.1 * N + b.1 =
      2 * p₀ + 2 + (N * N + (a.1 * N + b.1)) by omega,
      hg, List.append_assoc, list_getD_append_eq, hlenH]
    simp only [hgeH, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [list_getD_append_eq]; simp only [hltV, ↓reduceIte]
    exact flatMap_finRange_getD N inst.D.vert a b

/-- Bit list of the parsed `size` field in an encoded `BinaryBoundedTilingInst`. -/
def parseInstSizeBits (L : List Bool) : List Bool :=
  parseNumBits (parseDropHead (parseTail L))

/-- Definitional unfolding of `parseInstSizeBits`. -/
lemma parseInstSizeBits_def (L : List Bool) :
    parseInstSizeBits L = parseNumBits (parseDropHead (parseTail L)) := by
  unfold parseInstSizeBits; rfl

/-- Parsed `size` field of an encoded `BinaryBoundedTilingInst`. -/
def parseInstSize (L : List Bool) : ℕ :=
  natOfBits (parseInstSizeBits L)

/-- Definitional unfolding of `parseInstSize`. -/
lemma parseInstSize_def (L : List Bool) :
    parseInstSize L = natOfBits (parseInstSizeBits L) := by
  unfold parseInstSize; rfl

/-- Clamped unary representation of the parsed `startTile` field. -/
def parseStartTileUnary (L : List Bool) : ℕ :=
  min (natOfBits (parseNumBits (parseTail L))) L.length

/-- Definitional unfolding of `parseStartTileUnary`. -/
lemma parseStartTileUnary_def (L : List Bool) :
    parseStartTileUnary L = min (natOfBits (parseNumBits (parseTail L))) L.length := by
  unfold parseStartTileUnary; rfl

/-- Normalized grid size extracted from raw encoding bits `L`. -/
def normSize (L : List Bool) : ℕ :=
  if decide (parseInstSize L < 6) = true then parseInstSize L + 6 else parseInstSize L

/-- Definitional unfolding of `normSize`. -/
lemma normSize_def (L : List Bool) :
    normSize L =
      if decide (parseInstSize L < 6) = true then parseInstSize L + 6 else parseInstSize L := by
  unfold normSize; rfl

/-- Normalized tile count extracted from raw encoding bits `L`. -/
def normNumTiles (L : List Bool) : ℕ :=
  if decide (parseInstSize L < 6) = true then parseNumUnary L + 12 else parseNumUnary L

/-- Definitional unfolding of `normNumTiles`. -/
lemma normNumTiles_def (L : List Bool) :
    normNumTiles L =
      if decide (parseInstSize L < 6) = true then parseNumUnary L + 12 else parseNumUnary L := by
  unfold normNumTiles; rfl

/-- Counter bit-width extracted from raw encoding bits `L`. -/
def counterBitsLen (L : List Bool) : ℕ :=
  (encodeBinaryNat (normSize L)).length

/-- Definitional unfolding of `counterBitsLen`. -/
lemma counterBitsLen_def (L : List Bool) :
    counterBitsLen L = (encodeBinaryNat (normSize L)).length := by
  unfold counterBitsLen; rfl

/-- Initial counter value bitstring extracted from raw encoding bits `L`. -/
def counterInitBits (L : List Bool) : List Bool :=
  encodeBinaryNat (normSize L - (counterBitsLen L + 2))

/-- Definitional unfolding of `counterInitBits`. -/
lemma counterInitBits_def (L : List Bool) :
    counterInitBits L = encodeBinaryNat (normSize L - (counterBitsLen L + 2)) := by
  unfold counterInitBits; rfl

/-- Total tile count of the bordered product tiling system computed on raw encoding bits `L`. -/
def borderNumTiles (L : List Bool) : ℕ :=
  normNumTiles L * (2 * counterBitsLen L + 40) + 5

/-- Definitional unfolding of `borderNumTiles`. -/
lemma borderNumTiles_def (L : List Bool) :
    borderNumTiles L = normNumTiles L * (2 * counterBitsLen L + 40) + 5 := by
  unfold borderNumTiles; rfl

/-- Entry `(idx / M, idx % M)` of the flattened `horiz`/`vert` matrix of the reduced tiling
system. -/
def reduceBorderEntry (L : List Bool) (isVert : Bool) (idx : ℕ) : Bool :=
  let p₀ := parseNumLen L
  let N := parseNumUnary L
  let s₀ := parseStartTileUnary L
  let isSmall := decide (parseInstSize L < 6)
  let b := counterBitsLen L
  let cBits := counterInitBits L
  let numC := 2 * b + 40
  let numD' := normNumTiles L * numC
  let M := borderNumTiles L
  let p := idx / M
  let q := idx % M
  let evalD (a bIdx : ℕ) : Bool :=
    if isSmall then
      if a < N then
        if bIdx < N then
          let base := if isVert then 2 * p₀ + 2 + N * N else 2 * p₀ + 2
          L.getD (base + a * N + bIdx) false
        else
          let j := bIdx - N
          if isVert then decide (j = 6) else decide (j = 0)
      else
        let i := a - N
        if bIdx < N then false
        else
          let j := bIdx - N
          if isVert then
            if i < 6 then decide (j = i) else decide (j = i + 1 ∧ j < 12)
          else
            if i < 6 then decide (j = i + 1 ∧ j < 6) else decide (j = i ∨ j = 0)
    else
      let base := if isVert then 2 * p₀ + 2 + N * N else 2 * p₀ + 2
      L.getD (base + a * N + bIdx) false
  if p < numD' then
    let d₁ := p / numC
    let c₁ := p % numC
    if q < numD' then
      let d₂ := q / numC
      let c₂ := q % numC
      let hC := if isVert then counterVertOfNat b cBits c₁ c₂ else counterHorizOfNat b c₁ c₂
      evalD d₁ d₂ && hC
    else
      let j := q - numD'
      if isVert then
        if j = 1 ∨ j = 3 then true
        else if j = 4 then decide (c₁ = 39 + (b - 1))
        else false
      else decide (j = 2)
  else
    let i := p - numD'
    if q < numD' then
      let d₂ := q / numC
      let c₂ := q % numC
      if isVert then
        if i = 1 ∨ i = 4 then true
        else if i = 3 then decide (d₂ = s₀ ∧ c₂ = 2)
        else false
      else decide (i = 2)
    else
      let j := q - numD'
      if isVert then decide ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ (j = 0 ∨ j = 2)))
      else decide ((i = 0 ∧ j = 3) ∨ (i = 1 ∧ (j = 1 ∨ j = 4)) ∨
        (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 0))

/-- Definitional unfolding of `reduceBorderEntry`. -/
lemma reduceBorderEntry_def (L : List Bool) (isVert : Bool) (idx : ℕ) :
    reduceBorderEntry L isVert idx =
      let p₀ := parseNumLen L; let N := parseNumUnary L; let s₀ := parseStartTileUnary L
      let isSmall := decide (parseInstSize L < 6); let b := counterBitsLen L
      let cBits := counterInitBits L; let numC := 2 * b + 40
      let numD' := normNumTiles L * numC; let M := borderNumTiles L
      let p := idx / M; let q := idx % M
      let evalD (a bIdx : ℕ) : Bool :=
        if isSmall then
          if a < N then
            if bIdx < N then
              L.getD ((if isVert then 2 * p₀ + 2 + N * N else 2 * p₀ + 2) + a * N + bIdx) false
            else if isVert then decide (bIdx - N = 6) else decide (bIdx - N = 0)
          else if bIdx < N then false
          else if isVert then
            if a - N < 6 then decide (bIdx - N = a - N)
            else decide (bIdx - N = a - N + 1 ∧ bIdx - N < 12)
          else
            if a - N < 6 then decide (bIdx - N = a - N + 1 ∧ bIdx - N < 6)
            else decide (bIdx - N = a - N ∨ bIdx - N = 0)
        else L.getD ((if isVert then 2 * p₀ + 2 + N * N else 2 * p₀ + 2) + a * N + bIdx) false
      if p < numD' then
        let d₁ := p / numC; let c₁ := p % numC
        if q < numD' then
          let d₂ := q / numC; let c₂ := q % numC
          evalD d₁ d₂ && (if isVert then counterVertOfNat b cBits c₁ c₂
            else counterHorizOfNat b c₁ c₂)
        else
          let j := q - numD'
          if isVert then
            if j = 1 ∨ j = 3 then true
            else if j = 4 then decide (c₁ = 39 + (b - 1)) else false
          else decide (j = 2)
      else
        let i := p - numD'
        if q < numD' then
          let d₂ := q / numC; let c₂ := q % numC
          if isVert then
            if i = 1 ∨ i = 4 then true
            else if i = 3 then decide (d₂ = s₀ ∧ c₂ = 2) else false
          else decide (i = 2)
        else
          let j := q - numD'
          if isVert then decide ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ (j = 0 ∨ j = 2)))
          else decide ((i = 0 ∧ j = 3) ∨ (i = 1 ∧ (j = 1 ∨ j = 4)) ∨
            (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 0)) := by
  unfold reduceBorderEntry; rfl

/-- Bitstring-level encoder for the outputs of `reduceBinaryToPeriodic` and
`reduceBinaryToPowTwoPeriodic`. -/
def encodePeriodicOutput (L : List Bool) (isPowTwo : Bool) : List Bool :=
  if parseInstSize L = 0 then
    if isPowTwo then
      [false, false] ++ encodeTilingSystem ⟨1, fun _ _ ↦ false, fun _ _ ↦ false⟩ ++
        encodeBinaryNatList [0]
    else
      encodeTilingSystem ⟨1, fun _ _ ↦ false, fun _ _ ↦ false⟩ ++ encodeBinaryNatList [0, 0, 0]
  else
    let b := counterBitsLen L
    let numD' := normNumTiles L * (2 * b + 40)
    let M := borderNumTiles L
    let header := encodeBinaryNatList [M]
    let hTable := (List.range (M * M)).map fun idx ↦ reduceBorderEntry L false idx
    let vTable := (List.range (M * M)).map fun idx ↦ reduceBorderEntry L true idx
    if isPowTwo then
      List.replicate b true ++ [false] ++ List.replicate b true ++ [false] ++
        header ++ hTable ++ vTable ++ encodeBinaryNatList [numD']
    else
      header ++ hTable ++ vTable ++ encodeBinaryNatList [numD', normSize L + 1, normSize L + 1]

/-- Definitional unfolding of `encodePeriodicOutput`. -/
lemma encodePeriodicOutput_def (L : List Bool) (isPowTwo : Bool) :
    encodePeriodicOutput L isPowTwo =
      if parseInstSize L = 0 then
        if isPowTwo then
          [false, false] ++ encodeTilingSystem ⟨1, fun _ _ ↦ false, fun _ _ ↦ false⟩ ++
            encodeBinaryNatList [0]
        else
          encodeTilingSystem ⟨1, fun _ _ ↦ false, fun _ _ ↦ false⟩ ++
            encodeBinaryNatList [0, 0, 0]
      else
        let b := counterBitsLen L
        let numD' := normNumTiles L * (2 * b + 40)
        let M := borderNumTiles L
        let header := encodeBinaryNatList [M]
        let hTable := (List.range (M * M)).map fun idx ↦ reduceBorderEntry L false idx
        let vTable := (List.range (M * M)).map fun idx ↦ reduceBorderEntry L true idx
        if isPowTwo then
          List.replicate b true ++ [false] ++ List.replicate b true ++ [false] ++
            header ++ hTable ++ vTable ++ encodeBinaryNatList [numD']
        else
          header ++ hTable ++ vTable ++
            encodeBinaryNatList [numD', normSize L + 1, normSize L + 1] := by
  unfold encodePeriodicOutput; rfl

private lemma finSumFinEquiv_symm_val {m n : ℕ} (i : Fin (m + n)) :
    match finSumFinEquiv.symm i with
    | .inl a => a.1 = i.1 ∧ i.1 < m
    | .inr b => b.1 = i.1 - m ∧ ¬ (i.1 < m) := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  cases s <;> simp [finSumFinEquiv]

private lemma finProdFinEquiv_symm_val {m n : ℕ} (hn : 0 < n) (i : Fin (m * n)) :
    (finProdFinEquiv.symm i).1.1 = i.1 / n ∧ (finProdFinEquiv.symm i).2.1 = i.1 % n := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hsum : (finProdFinEquiv (a, b)).1 = b.1 + n * a.1 := by simp [finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rw [hsum, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt b.2, Nat.zero_add]
  · rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]

private lemma encodeBinaryNat_length_eq_log_add_one {n : ℕ} (hn : n ≠ 0) :
    (encodeBinaryNat n).length = Nat.log 2 n + 1 := by
  have h1 : (encodeBinaryNat n).length ≤ Nat.log 2 n + 1 := length_encodeBinaryNat_le n
  have hlt : n < 2 ^ (encodeBinaryNat n).length := by
    have := natOfBits_lt_two_pow (encodeBinaryNat n)
    rwa [natOfBits_encodeBinaryNat] at this
  have h2 : Nat.log 2 n < (encodeBinaryNat n).length := Nat.log_lt_of_lt_pow hn hlt
  omega

private lemma padTilingSystem_eval_eq (D : TilingSystem) (pad : ℕ)
    (a b : Fin (D.numTiles + 2 * pad)) (isV : Bool) :
    (if isV then (padTilingSystem D pad).vert a b
      else (padTilingSystem D pad).horiz a b) =
      if ha : a.1 < D.numTiles then
        if hb : b.1 < D.numTiles then
          if isV then D.vert ⟨a.1, ha⟩ ⟨b.1, hb⟩ else D.horiz ⟨a.1, ha⟩ ⟨b.1, hb⟩
        else if isV then decide (b.1 - D.numTiles = pad) else decide (b.1 - D.numTiles = 0)
      else if b.1 < D.numTiles then false
      else
        let i := a.1 - D.numTiles; let j := b.1 - D.numTiles
        if isV then
          if i < pad then decide (j = i) else decide (j = i + 1 ∧ j < 2 * pad)
        else
          if i < pad then decide (j = i + 1 ∧ j < pad) else decide (j = i ∨ j = 0) := by
  have hs1 := finSumFinEquiv_symm_val (m := D.numTiles) (n := 2 * pad) a
  have hs2 := finSumFinEquiv_symm_val (m := D.numTiles) (n := 2 * pad) b
  change (if isV then match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
      | .inl d₁, .inl d₂ => D.vert d₁ d₂ | .inl _, .inr i => decide (i.1 = pad)
      | .inr i, .inr j =>
        if i.1 < pad then decide (j.1 = i.1) else decide (j.1 = i.1 + 1 ∧ j.1 < 2 * pad)
      | _, _ => false
    else match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
      | .inl d₁, .inl d₂ => D.horiz d₁ d₂ | .inl _, .inr i => decide (i.1 = 0)
      | .inr i, .inr j =>
        if i.1 < pad then decide (j.1 = i.1 + 1 ∧ j.1 < pad) else decide (j.1 = i.1 ∨ j.1 = 0)
      | _, _ => false) = _
  cases h1 : finSumFinEquiv.symm a <;> cases h2 : finSumFinEquiv.symm b <;>
    rw [h1] at hs1 <;> rw [h2] at hs2
  · simp only [hs1.2, hs2.2, ↓reduceDIte]
    have hx : _ = (⟨a.1, hs1.2⟩ : Fin D.numTiles) := Fin.ext hs1.1
    have hy : _ = (⟨b.1, hs2.2⟩ : Fin D.numTiles) := Fin.ext hs2.1
    cases isV <;> simp [hx, hy]
  · simp only [hs1.2, hs2.2, ↓reduceDIte]; cases isV <;> simp [hs2.1]
  · simp only [hs1.2, hs2.2, ↓reduceDIte]; cases isV <;> rfl
  · simp only [hs1.2, hs2.2, ↓reduceDIte]; cases isV <;> simp [hs1.1, hs2.1]

private lemma evalD_eq_normInst (inst : BinaryBoundedTilingInst) (L : List Bool)
    (hpLen : parseNumLen L = (encodeBinaryNat inst.D.numTiles).length)
    (hH_get : ∀ a b : Fin inst.D.numTiles,
      L.getD (2 * (encodeBinaryNat inst.D.numTiles).length + 2 +
        a.1 * inst.D.numTiles + b.1) false = inst.D.horiz a b)
    (hV_get : ∀ a b : Fin inst.D.numTiles,
      L.getD (2 * (encodeBinaryNat inst.D.numTiles).length + 2 +
        inst.D.numTiles * inst.D.numTiles + a.1 * inst.D.numTiles + b.1) false = inst.D.vert a b)
    (isV : Bool) (d₁ d₂ : Fin (normalizeBinaryInst inst).D.numTiles) :
    (if decide (inst.size < 6) = true then
      if d₁.1 < inst.D.numTiles then
        if d₂.1 < inst.D.numTiles then
          L.getD ((if isV then 2 * parseNumLen L + 2 +
            inst.D.numTiles * inst.D.numTiles else 2 * parseNumLen L + 2) +
            d₁.1 * inst.D.numTiles + d₂.1) false
        else if isV then decide (d₂.1 - inst.D.numTiles = 6)
        else decide (d₂.1 - inst.D.numTiles = 0)
      else if d₂.1 < inst.D.numTiles then false
      else
        let i := d₁.1 - inst.D.numTiles; let j := d₂.1 - inst.D.numTiles
        if isV then if i < 6 then decide (j = i) else decide (j = i + 1 ∧ j < 12)
        else if i < 6 then decide (j = i + 1 ∧ j < 6) else decide (j = i ∨ j = 0)
    else L.getD ((if isV then 2 * parseNumLen L + 2 +
      inst.D.numTiles * inst.D.numTiles else 2 * parseNumLen L + 2) +
      d₁.1 * inst.D.numTiles + d₂.1) false) =
    if isV then (normalizeBinaryInst inst).D.vert d₁ d₂
    else (normalizeBinaryInst inst).D.horiz d₁ d₂ := by
  by_cases h6 : 6 ≤ inst.size
  · have hnot6 : decide (inst.size < 6) = false := by simp [show ¬ inst.size < 6 by omega]
    have hinst : normalizeBinaryInst inst = inst := by simp [normalizeBinaryInst_def, h6]
    have hnt : (normalizeBinaryInst inst).D.numTiles = inst.D.numTiles :=
      congrArg (·.D.numTiles) hinst
    simp only [hnot6, Bool.false_eq_true, ↓reduceIte]
    have hd1' : d₁.1 < inst.D.numTiles := hnt ▸ d₁.2
    have hd2' : d₂.1 < inst.D.numTiles := hnt ▸ d₂.2
    have hv_eq : (if isV then (normalizeBinaryInst inst).D.vert d₁ d₂
        else (normalizeBinaryInst inst).D.horiz d₁ d₂) =
        if isV then inst.D.vert ⟨d₁.1, hd1'⟩ ⟨d₂.1, hd2'⟩
        else inst.D.horiz ⟨d₁.1, hd1'⟩ ⟨d₂.1, hd2'⟩ := by
      have hfun : ∀ (inst₀ : BinaryBoundedTilingInst) (hEq : inst₀ = inst)
          (x y : Fin inst₀.D.numTiles),
          (if isV then inst₀.D.vert x y else inst₀.D.horiz x y) =
            if isV then inst.D.vert ⟨x.1, by rw [← hEq]; exact x.2⟩
              ⟨y.1, by rw [← hEq]; exact y.2⟩
            else inst.D.horiz ⟨x.1, by rw [← hEq]; exact x.2⟩
              ⟨y.1, by rw [← hEq]; exact y.2⟩ := fun _ hEq _ _ ↦ by subst hEq; rfl
      exact hfun _ hinst d₁ d₂
    rw [hv_eq, hpLen]; cases isV
    · simpa using hH_get ⟨d₁.1, hd1'⟩ ⟨d₂.1, hd2'⟩
    · simpa using hV_get ⟨d₁.1, hd1'⟩ ⟨d₂.1, hd2'⟩
  · have hyes6 : decide (inst.size < 6) = true := by simp [show inst.size < 6 by omega]
    have hinst : (normalizeBinaryInst inst).D = padTilingSystem inst.D 6 := by
      simp [normalizeBinaryInst_def, h6]
    have hnt : (normalizeBinaryInst inst).D.numTiles = inst.D.numTiles + 2 * 6 := by
      rw [hinst, padTilingSystem_def]
    simp only [hyes6, ↓reduceIte]
    let e₁ : Fin (inst.D.numTiles + 2 * 6) := ⟨d₁.1, hnt ▸ d₁.2⟩
    let e₂ : Fin (inst.D.numTiles + 2 * 6) := ⟨d₂.1, hnt ▸ d₂.2⟩
    have hv_eq : (if isV then (normalizeBinaryInst inst).D.vert d₁ d₂
        else (normalizeBinaryInst inst).D.horiz d₁ d₂) =
        if isV then (padTilingSystem inst.D 6).vert e₁ e₂
        else (padTilingSystem inst.D 6).horiz e₁ e₂ := by
      have hfun : ∀ (D₀ : TilingSystem) (hEq : D₀ = padTilingSystem inst.D 6)
          (x y : Fin D₀.numTiles),
          (if isV then D₀.vert x y else D₀.horiz x y) =
            if isV then (padTilingSystem inst.D 6).vert
              ⟨x.1, by rw [← hEq]; exact x.2⟩ ⟨y.1, by rw [← hEq]; exact y.2⟩
            else (padTilingSystem inst.D 6).horiz
              ⟨x.1, by rw [← hEq]; exact x.2⟩ ⟨y.1, by rw [← hEq]; exact y.2⟩ :=
        fun _ hEq _ _ ↦ by subst hEq; rfl
      exact hfun _ hinst d₁ d₂
    rw [hv_eq, padTilingSystem_eval_eq inst.D 6 e₁ e₂ isV, hpLen]
    by_cases ha : d₁.1 < inst.D.numTiles <;> by_cases hb : d₂.1 < inst.D.numTiles <;>
      simp only [e₁, e₂, ha, hb, ↓reduceIte, ↓reduceDIte]
    · cases isV
      · simpa using hH_get ⟨d₁.1, ha⟩ ⟨d₂.1, hb⟩
      · simpa using hV_get ⟨d₁.1, ha⟩ ⟨d₂.1, hb⟩

private lemma reduceBorderEntry_eq_periodicBorder (inst : BinaryBoundedTilingInst)
    (L : List Bool) (hpLen : parseNumLen L = (encodeBinaryNat inst.D.numTiles).length)
    (hpUnary : parseNumUnary L = inst.D.numTiles)
    (hs_val : parseStartTileUnary L = inst.startTile.1)
    (hk_val : parseInstSize L = inst.size)
    (hH_get : ∀ a b : Fin inst.D.numTiles,
      L.getD (2 * (encodeBinaryNat inst.D.numTiles).length + 2 +
        a.1 * inst.D.numTiles + b.1) false = inst.D.horiz a b)
    (hV_get : ∀ a b : Fin inst.D.numTiles,
      L.getD (2 * (encodeBinaryNat inst.D.numTiles).length + 2 +
        inst.D.numTiles * inst.D.numTiles + a.1 * inst.D.numTiles + b.1) false = inst.D.vert a b)
    (hnormSize : normSize L = (normalizeBinaryInst inst).size)
    (hN'_eq : normNumTiles L = (normalizeBinaryInst inst).D.numTiles)
    (hb_eq : counterBitsLen L = (chooseCounterParams (normalizeBinaryInst inst).size).1)
    (hstart' : (normalizeBinaryInst inst).startTile.1 = inst.startTile.1)
    (isV : Bool) :
    let inst' := normalizeBinaryInst inst
    let p := chooseCounterParams inst'.size
    let hp := chooseCounterParams_spec (normalizeBinaryInst_size_ge_six inst)
    let C := counterTilingSystem p.1 p.2 hp.1 hp.2.1
    let D' := prodTilingSystem inst'.D C
    let S := prodStartPred inst'.startTile (counterEndTile (hb := hp.1) (hk' := hp.2.1))
    let F := prodFinalPred (D₁ := inst'.D) (counterStartTile (hb := hp.1) (hk' := hp.2.1))
    let D'' := periodicBorderSystem D' S F
    ∀ (a b : Fin D''.numTiles),
      reduceBorderEntry L isV (a.1 * D''.numTiles + b.1) =
        if isV then D''.vert a b else D''.horiz a b := by
  intro inst' p hp C D' S F D'' a b
  have hM_eq : borderNumTiles L = D''.numTiles := by
    unfold borderNumTiles; rw [hN'_eq, hb_eq]; rfl
  have hMpos : 0 < D''.numTiles := by
    have hnt : D''.numTiles = D'.numTiles + 5 := by simp [D'', periodicBorderSystem_def]
    omega
  have hCpos : 0 < C.numTiles := by
    have hnt : C.numTiles = 2 * p.1 + 40 := by simp [C, counterTilingSystem_def]
    omega
  have hD'nt : D'.numTiles = inst'.D.numTiles * (2 * p.1 + 40) := by
    simp [D', prodTilingSystem_def, C, counterTilingSystem_def]
  have hdiv : (a.1 * D''.numTiles + b.1) / D''.numTiles = a.1 := by
    have hsum : a.1 * D''.numTiles + b.1 = b.1 + D''.numTiles * a.1 := by ring
    rw [hsum, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt b.2, Nat.zero_add]
  have hmod : (a.1 * D''.numTiles + b.1) % D''.numTiles = b.1 := by
    have hsum : a.1 * D''.numTiles + b.1 = b.1 + D''.numTiles * a.1 := by ring
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
  have hC_num : C.numTiles = 2 * p.1 + 40 := by simp [C, counterTilingSystem_def]
  have hLHS_eq : (if isV then D''.vert a b else D''.horiz a b) =
      if isV then borderVertAux D' S F (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
      else borderHorizAux D' (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) := rfl
  unfold reduceBorderEntry
  simp only [hpUnary, hs_val, hN'_eq, hb_eq, hM_eq, hdiv, hmod,
    counterHorizOfNat_eq_counterHorizTile]
  rw [hk_val, ← hD'nt, hLHS_eq]
  have hs1 := finSumFinEquiv_symm_val (m := D'.numTiles) (n := 5) a
  have hs2 := finSumFinEquiv_symm_val (m := D'.numTiles) (n := 5) b
  cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
    rw [ha] at hs1 <;> rw [hb] at hs2
  · rename_i p₁ p₂
    obtain ⟨hd1, hc1⟩ := finProdFinEquiv_symm_val hCpos p₁
    obtain ⟨hd2, hc2⟩ := finProdFinEquiv_symm_val hCpos p₂
    simp only [hs1.2, hs2.2, ↓reduceIte]
    have hLHS' : (if isV then borderVertAux D' S F (.inl p₁) (.inl p₂)
        else borderHorizAux D' (.inl p₁) (.inl p₂)) =
        if isV then D'.vert p₁ p₂ else D'.horiz p₁ p₂ := by
      cases isV <;> simp [borderHorizAux_def, borderVertAux_def]
    rw [hLHS']
    have hdim : p.2 + p.1 + 2 = inst'.size := hp.2.2
    have hsz : normSize L - (counterBitsLen L + 2) = p.2 := by
      rw [hnormSize, hb_eq]
      exact (Nat.eq_sub_of_add_eq' (show (p.1 + 2) + p.2 = inst'.size by omega)).symm
    have hProd : (if isV then D'.vert p₁ p₂ else D'.horiz p₁ p₂) =
        ((if isV then inst'.D.vert (finProdFinEquiv.symm p₁).1 (finProdFinEquiv.symm p₂).1
          else inst'.D.horiz (finProdFinEquiv.symm p₁).1 (finProdFinEquiv.symm p₂).1) &&
        (if isV then C.vert (finProdFinEquiv.symm p₁).2 (finProdFinEquiv.symm p₂).2
          else C.horiz (finProdFinEquiv.symm p₁).2 (finProdFinEquiv.symm p₂).2)) := by
      cases isV <;> rfl
    have hd1' : a.1 / (2 * p.1 + 40) = (finProdFinEquiv.symm p₁).1.1 := by
      rw [← hs1.1, ← hC_num, hd1]
    have hd2' : b.1 / (2 * p.1 + 40) = (finProdFinEquiv.symm p₂).1.1 := by
      rw [← hs2.1, ← hC_num, hd2]
    have hc1'' : a.1 % (2 * p.1 + 40) = p₁.1 % C.numTiles := by
      rw [← hs1.1, ← hC_num]
    have hc2'' : b.1 % (2 * p.1 + 40) = p₂.1 % C.numTiles := by
      rw [← hs2.1, ← hC_num]
    have hDe := evalD_eq_normInst inst L hpLen hH_get hV_get isV
      (finProdFinEquiv.symm p₁).1 (finProdFinEquiv.symm p₂).1
    have hCe : (if isV then counterVertOfNat p.1 (counterInitBits L)
        (p₁.1 % C.numTiles) (p₂.1 % C.numTiles)
        else counterHorizTile (counterTileOfNat p.1 (p₁.1 % C.numTiles))
          (counterTileOfNat p.1 (p₂.1 % C.numTiles))) =
        (if isV then C.vert (finProdFinEquiv.symm p₁).2 (finProdFinEquiv.symm p₂).2
        else C.horiz (finProdFinEquiv.symm p₁).2 (finProdFinEquiv.symm p₂).2) := by
      cases isV
      · change counterHorizTile (counterTileOfNat p.1 (p₁.1 % C.numTiles))
            (counterTileOfNat p.1 (p₂.1 % C.numTiles)) =
          counterHorizTile (counterTileOfNat p.1 (finProdFinEquiv.symm p₁).2.1)
            (counterTileOfNat p.1 (finProdFinEquiv.symm p₂).2.1)
        rw [hc1, hc2]
      · simp only [↓reduceIte]
        change counterVertOfNat p.1 (counterInitBits L) (p₁.1 % C.numTiles) (p₂.1 % C.numTiles) =
          counterVertTile p.2 (counterTileOfNat p.1 (finProdFinEquiv.symm p₁).2.1)
            (counterTileOfNat p.1 (finProdFinEquiv.symm p₂).2.1)
        rw [counterInitBits, hsz, hc1, hc2, counterVertOfNat_eq_counterVertTile]
    rw [hProd, hd1', hd2', hc1'', hc2'', hDe, hCe]
  · rename_i p₁ j₂
    obtain ⟨_, hc1⟩ := finProdFinEquiv_symm_val hCpos p₁
    simp only [hs1.2, hs2.2, ↓reduceIte]; rw [← hs1.1, ← hs2.1]
    have hcm : p₁.1 % (2 * p.1 + 40) = (finProdFinEquiv.symm p₁).2.1 :=
      (congrArg (p₁.1 % ·) hC_num.symm).trans hc1.symm
    rcases j₂ with ⟨jv, hjv⟩
    cases isV
    · rw [borderHorizAux_def]; interval_cases jv <;> rfl
    · rw [borderVertAux_def, hcm]
      have hcS : (counterStartTile (hb := hp.1) (hk' := hp.2.1) : Fin C.numTiles).1 =
          39 + (p.1 - 1) := counterStartTile_val
      rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4) with
        rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · simp only [↓reduceIte]
        change decide ((finProdFinEquiv.symm p₁).2.1 = 39 + (p.1 - 1)) = F p₁
        dsimp only [F, prodFinalPred]
        rw [decide_eq_decide, Fin.ext_iff, hcS]
  · rename_i i₁ p₂
    obtain ⟨hd2, hc2⟩ := finProdFinEquiv_symm_val hCpos p₂
    simp only [hs1.2, hs2.2, ↓reduceIte]; rw [← hs1.1, ← hs2.1]
    have hdm : p₂.1 / (2 * p.1 + 40) = (finProdFinEquiv.symm p₂).1.1 :=
      (congrArg (p₂.1 / ·) hC_num.symm).trans hd2.symm
    have hcm : p₂.1 % (2 * p.1 + 40) = (finProdFinEquiv.symm p₂).2.1 :=
      (congrArg (p₂.1 % ·) hC_num.symm).trans hc2.symm
    rcases i₁ with ⟨iv, hiv⟩
    cases isV
    · rw [borderHorizAux_def]; interval_cases iv <;> rfl
    · rw [borderVertAux_def, hdm, hcm]
      have hcE : (counterEndTile (hb := hp.1) (hk' := hp.2.1) : Fin C.numTiles).1 = 2 :=
        counterEndTile_val
      rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4) with
        rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · simp only [↓reduceIte]
        change decide ((finProdFinEquiv.symm p₂).1.1 = inst.startTile.1 ∧
            (finProdFinEquiv.symm p₂).2.1 = 2) = S p₂
        dsimp only [S, prodStartPred]
        rw [decide_eq_decide, Fin.ext_iff, Fin.ext_iff, hcE, hstart']
      · rfl
  · rename_i i₁ j₂
    simp only [hs1.2, hs2.2, ↓reduceIte]; rw [← hs1.1, ← hs2.1]
    rcases i₁ with ⟨iv, hiv⟩; rcases j₂ with ⟨jv, hjv⟩
    cases isV
    · rw [borderHorizAux_def]; interval_cases iv <;> interval_cases jv <;> rfl
    · rw [borderVertAux_def]; interval_cases iv <;> interval_cases jv <;> rfl

/-- Specification equating `encodePeriodicOutput` on `encodeBinaryBoundedTilingInst inst` with
the canonical encodings of `reduceBinaryToPeriodic inst` and `reduceBinaryToPowTwoPeriodic inst`. -/
lemma encodePeriodicOutput_spec (inst : BinaryBoundedTilingInst) :
    encodePeriodicBoundedTilingInst (reduceBinaryToPeriodic inst) =
      encodePeriodicOutput (encodeBinaryBoundedTilingInst inst) false ∧
    encodePowTwoPeriodicTilingInst (reduceBinaryToPowTwoPeriodic inst) =
      encodePeriodicOutput (encodeBinaryBoundedTilingInst inst) true := by
  set L := encodeBinaryBoundedTilingInst inst
  obtain ⟨hpLen, hpBits, hpUnary, hsBits, hkBits, hH_get, hV_get⟩ :=
    parseBinaryBoundedTilingInst_eq inst
  have hk_val : parseInstSize L = inst.size := by
    unfold parseInstSize parseInstSizeBits; rw [hkBits, natOfBits_encodeBinaryNat]
  have hs_val : parseStartTileUnary L = inst.startTile.1 := by
    unfold parseStartTileUnary; rw [hsBits, natOfBits_encodeBinaryNat]
    have hlt := inst.startTile.2; have hnu : parseNumUnary L = inst.D.numTiles := hpUnary
    unfold parseNumUnary at hnu
    have hle_nu : min (natOfBits (parseNumBits L)) L.length ≤ L.length := Nat.min_le_right _ _
    rw [hnu] at hle_nu; exact Nat.min_eq_left (by omega)
  change parseNumLen L = (encodeBinaryNat inst.D.numTiles).length at hpLen
  change parseNumUnary L = inst.D.numTiles at hpUnary
  change ∀ a b : Fin inst.D.numTiles,
    L.getD (2 * (encodeBinaryNat inst.D.numTiles).length + 2 + a.1 * inst.D.numTiles + b.1) false =
      inst.D.horiz a b at hH_get
  change ∀ a b : Fin inst.D.numTiles,
    L.getD (2 * (encodeBinaryNat inst.D.numTiles).length + 2 +
      inst.D.numTiles * inst.D.numTiles + a.1 * inst.D.numTiles + b.1) false =
      inst.D.vert a b at hV_get
  by_cases h0 : inst.size = 0
  · have hr1 : reduceBinaryToPeriodic inst =
        { D := ⟨1, fun _ _ ↦ false, fun _ _ ↦ false⟩, targetTile := ⟨0, Nat.one_pos⟩,
          maxWidth := 0, maxHeight := 0 } := by
      unfold reduceBinaryToPeriodic; simp only [h0, ↓reduceIte]
    have hr2 : reduceBinaryToPowTwoPeriodic inst =
        { expWidth := 0, expHeight := 0, D := ⟨1, fun _ _ ↦ false, fun _ _ ↦ false⟩,
          targetTile := ⟨0, Nat.one_pos⟩ } := by
      unfold reduceBinaryToPowTwoPeriodic; simp only [h0, ↓reduceIte]
    rw [hr1, hr2, encodePeriodicBoundedTilingInst_def, encodePowTwoPeriodicTilingInst_def]
    unfold encodePeriodicOutput
    simp only [hk_val, h0, ↓reduceIte, Bool.false_eq_true, List.replicate_zero, List.nil_append,
      List.cons_append, and_self]
  · set inst' := normalizeBinaryInst inst
    set p := chooseCounterParams inst'.size
    have hsize6 : 6 ≤ inst'.size := normalizeBinaryInst_size_ge_six inst
    have hp := chooseCounterParams_spec hsize6
    set C := counterTilingSystem p.1 p.2 hp.1 hp.2.1
    set D' := prodTilingSystem inst'.D C
    let S := prodStartPred inst'.startTile (counterEndTile (hb := hp.1) (hk' := hp.2.1))
    let F := prodFinalPred (D₁ := inst'.D) (counterStartTile (hb := hp.1) (hk' := hp.2.1))
    set D'' := periodicBorderSystem D' S F
    have hr1 : reduceBinaryToPeriodic inst =
        { D := D'', targetTile := borderCenterTile,
          maxWidth := inst'.size + 1, maxHeight := inst'.size + 1 } := by
      unfold reduceBinaryToPeriodic; simp only [h0, ↓reduceIte]; rfl
    have hr2 : reduceBinaryToPowTwoPeriodic inst =
        { expWidth := (encodeBinaryNat inst'.size).length,
          expHeight := (encodeBinaryNat inst'.size).length,
          D := D'', targetTile := borderCenterTile } := by
      unfold reduceBinaryToPowTwoPeriodic; simp only [h0, ↓reduceIte]; rw [hr1]
    have hnormSize : normSize L = inst'.size := by
      unfold normSize; rw [hk_val]; dsimp only [inst']; rw [normalizeBinaryInst_def]
      by_cases h6 : 6 ≤ inst.size <;> simp [h6, show ¬ inst.size < 6 ↔ 6 ≤ inst.size by omega]
    have hb_eq : counterBitsLen L = p.1 := by
      unfold counterBitsLen; rw [hnormSize]; dsimp only [p]
      rw [chooseCounterParams_def, encodeBinaryNat_length_eq_log_add_one (by omega)]
    have hN'_eq : normNumTiles L = inst'.D.numTiles := by
      unfold normNumTiles; rw [hk_val, hpUnary]; dsimp only [inst']; rw [normalizeBinaryInst_def]
      by_cases h6 : 6 ≤ inst.size
      · simp [h6, show ¬ inst.size < 6 by omega]
      · simp [h6, padTilingSystem_def, show inst.size < 6 by omega]
    have hstart' : inst'.startTile.1 = inst.startTile.1 := by
      dsimp only [inst']; rw [normalizeBinaryInst_def]
      rw [apply_ite (fun t : BinaryBoundedTilingInst ↦ t.startTile.1)]
      split_ifs <;> simp [finSumFinEquiv]
    have hM_eq : borderNumTiles L = D''.numTiles := by
      unfold borderNumTiles; rw [hN'_eq, hb_eq]; rfl
    have hcenter_eq : (borderCenterTile (D' := D') (S := S) (F := F)).1 = D'.numTiles :=
      borderCenterTile_val
    have hMpos : 0 < D''.numTiles := by
      have hnt : D''.numTiles = D'.numTiles + 5 := by simp [D'', periodicBorderSystem_def]
      omega
    have hD'nt : D'.numTiles = inst'.D.numTiles * (2 * p.1 + 40) := by
      simp [D', prodTilingSystem_def, C, counterTilingSystem_def]
    have hEntry : ∀ (isV : Bool) (a b : Fin D''.numTiles),
        (if isV then D''.vert a b else D''.horiz a b) =
          reduceBorderEntry L isV (a.1 * D''.numTiles + b.1) := fun isV a b ↦
      (reduceBorderEntry_eq_periodicBorder inst L hpLen hpUnary hs_val hk_val
        hH_get hV_get hnormSize hN'_eq hb_eq hstart' isV a b).symm
    have hList : ∀ isV : Bool,
        ((List.finRange D''.numTiles).flatMap fun a ↦
          (List.finRange D''.numTiles).map fun b ↦
            if isV then D''.vert a b else D''.horiz a b) =
        (List.range (D''.numTiles * D''.numTiles)).map (fun idx ↦ reduceBorderEntry L isV idx) := by
      intro isV; apply List.ext_getElem (by simp [List.length_flatMap]) fun idx h1 h2 ↦ by
        simp only [List.length_map, List.length_range] at h2
        have hget1 := flatMap_finRange_getD D''.numTiles
          (fun a b ↦ if isV then D''.vert a b else D''.horiz a b)
          ⟨idx / D''.numTiles, Nat.div_lt_of_lt_mul h2⟩ ⟨idx % D''.numTiles, Nat.mod_lt _ hMpos⟩
        dsimp only at hget1
        have hdiv_mod : idx / D''.numTiles * D''.numTiles + idx % D''.numTiles = idx := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod idx D''.numTiles
        rw [hdiv_mod] at hget1
        have hget2 : ((List.finRange D''.numTiles).flatMap fun a ↦
            (List.finRange D''.numTiles).map fun b ↦
              if isV then D''.vert a b else D''.horiz a b).getD idx false =
            ((List.finRange D''.numTiles).flatMap fun a ↦
              (List.finRange D''.numTiles).map fun b ↦
                if isV then D''.vert a b else D''.horiz a b)[idx] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
        rw [← hget2, hget1, hEntry, hdiv_mod]; simp
    have hH_eq : ((List.finRange D''.numTiles).flatMap fun a ↦
        (List.finRange D''.numTiles).map fun b ↦ D''.horiz a b) =
        (List.range (D''.numTiles * D''.numTiles)).map (fun idx ↦ reduceBorderEntry L false idx) :=
      by simpa using hList false
    have hV_eq : ((List.finRange D''.numTiles).flatMap fun a ↦
        (List.finRange D''.numTiles).map fun b ↦ D''.vert a b) =
        (List.range (D''.numTiles * D''.numTiles)).map (fun idx ↦ reduceBorderEntry L true idx) :=
      by simpa using hList true
    have hlog_eq : (encodeBinaryNat inst'.size).length = p.1 := by
      dsimp only [p]; rw [chooseCounterParams_def, encodeBinaryNat_length_eq_log_add_one (by omega)]
    rw [hr1, hr2, encodePeriodicBoundedTilingInst_def, encodePowTwoPeriodicTilingInst_def]
    dsimp only; rw [encodeTilingSystem_def]; unfold encodePeriodicOutput
    simp only [hk_val, h0, ↓reduceIte, Bool.false_eq_true]
    rw [hcenter_eq, hlog_eq, hH_eq, hV_eq, hM_eq, hnormSize, hb_eq, hN'_eq, hD'nt]
    simp only [List.append_assoc, and_self]

end EncodingHelpers

end Papers.arxiv_2408_02550
