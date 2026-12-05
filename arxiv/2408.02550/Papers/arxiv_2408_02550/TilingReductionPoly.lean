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

public import Papers.arxiv_2408_02550.TilingReduction

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Computability of Tiling Reductions

Proves polynomial-time computability of `reduceBinaryToPeriodic` and
`reduceBinaryToPowTwoPeriodic` and derives polynomial-time many-one reducibility from
`Binary Bounded Tiling` to `Periodic Bounded Tiling` and
`Power-of-two Periodic Bounded Tiling` (`Section 3`).

## Main declarations

- `computableInPolyTime_reduceBinaryToPeriodic`, `polyTimeManyOneReducible_binary_periodic`.
- `computableInPolyTime_reduceBinaryToPowTwoPeriodic`,
  `polyTimeManyOneReducible_binary_powTwoPeriodic`.

## Source correspondence

- `ci-conexptime.tex`, Section 3 (`Final conversion` and
  `Variant with only powers of two` `\label{section:powers-of-two}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open Computability

section PolyTimeProofs

private lemma pcomp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTime ea ec (fun x ↦ g (f x)) :=
  (hf.comp hg).of_eq fun _ ↦ Function.comp_apply

private lemma pcomp_eq {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ} {h : α → γ}
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime eb ec g)
    (heq : ∀ x, g (f x) = h x) : ComputableInPolyTime ea ec h :=
  (hf.comp hg).of_eq fun x ↦ Function.comp_apply.trans (heq x)

private lemma natOfBits_poly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

private lemma encBin_poly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_parseInstSize :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat parseInstSize := by
  have h1 := pcomp computableInPolyTime_parseTail computableInPolyTime_parseDropHead
  have h2 := pcomp_eq h1 computableInPolyTime_parseNumBits
    (fun L ↦ (parseInstSizeBits_def L).symm)
  exact pcomp_eq h2 natOfBits_poly (fun L ↦ (parseInstSize_def L).symm)

private lemma computableInPolyTime_parseStartTileUnary :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit parseStartTileUnary := by
  have hs0 := pcomp (pcomp computableInPolyTime_parseTail computableInPolyTime_parseNumBits)
    natOfBits_poly
  have hlenBin := pcomp_eq (computableInPolyTime_length (id : List Bool → List Bool))
    computableInPolyTime_unaryToBinary (fun _ ↦ rfl) (h := List.length)
  have hle := pcomp (hs0.prodMk hlenBin) computableInPolyTime_le_binary
  have hite := hle.ite hs0 hlenBin
  have hmin : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat
      parseStartTileUnary :=
    hite.of_eq fun L ↦ by
      rw [parseStartTileUnary_def]; split_ifs with h
      · exact (Nat.min_eq_left (of_decide_eq_true h)).symm
      · exact (Nat.min_eq_right
          (Nat.le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h)))).symm
  exact computableInPolyTime_binaryToUnaryOfBound hmin (computableInPolyTime_length _)
    (fun L ↦ by rw [parseStartTileUnary_def]; exact Nat.min_le_right _ _)

private lemma computableInPolyTime_isSmall :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L ↦ decide (parseInstSize L < 6)) :=
  (computableInPolyTime_parseInstSize.prodMk
    (computableInPolyTime_const _ encodeBinaryNat 6)).comp computableInPolyTime_lt_binary

private lemma computableInPolyTime_normSizeBin :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat normSize := by
  have hadd : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat
      (fun L ↦ parseInstSize L + 6) :=
    (computableInPolyTime_parseInstSize.prodMk
      (computableInPolyTime_const _ encodeBinaryNat 6)).comp computableInPolyTime_add_binary
  exact (computableInPolyTime_isSmall.ite hadd computableInPolyTime_parseInstSize).of_eq
    fun L ↦ (normSize_def L).symm

private lemma computableInPolyTime_normNumTiles :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit normNumTiles := by
  have hadd : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ parseNumUnary L + 12) :=
    (computableInPolyTime_parseNumUnary.prodMk
      (computableInPolyTime_const _ unaryUnit 12)).comp computableInPolyTime_add_unary
  exact (computableInPolyTime_isSmall.ite hadd computableInPolyTime_parseNumUnary).of_eq
    fun L ↦ (normNumTiles_def L).symm

private lemma computableInPolyTime_counterBitsLen :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit counterBitsLen :=
  (computableInPolyTime_normSizeBin.comp computableInPolyTime_natBitLength_binary).of_eq
    fun L ↦ (counterBitsLen_def L).symm

private lemma computableInPolyTime_counterInitBits :
    ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) counterInitBits := by
  have hbBin : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat counterBitsLen :=
    (computableInPolyTime_counterBitsLen.comp computableInPolyTime_unaryToBinary).of_eq
      fun _ ↦ rfl
  have hb2 : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat
      (fun L ↦ counterBitsLen L + 2) :=
    (hbBin.prodMk (computableInPolyTime_const _ encodeBinaryNat 2)).comp
      computableInPolyTime_add_binary
  have hsub : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat
      (fun L ↦ normSize L - (counterBitsLen L + 2)) :=
    (computableInPolyTime_normSizeBin.prodMk hb2).comp computableInPolyTime_sub_binary
  exact (hsub.comp encBin_poly).of_eq fun L ↦ (counterInitBits_def L).symm

private lemma computableInPolyTime_numC :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ 2 * counterBitsLen L + 40) :=
  ((((computableInPolyTime_const _ unaryUnit 2).prodMk
    computableInPolyTime_counterBitsLen).comp computableInPolyTime_mul_unary).prodMk
    (computableInPolyTime_const _ unaryUnit 40)).comp computableInPolyTime_add_unary

private lemma computableInPolyTime_normDNumTiles_u :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ normNumTiles L * (2 * counterBitsLen L + 40)) :=
  (computableInPolyTime_normNumTiles.prodMk computableInPolyTime_numC).comp
    computableInPolyTime_mul_unary

private lemma computableInPolyTime_borderNumTiles :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit borderNumTiles :=
  ((computableInPolyTime_normDNumTiles_u.prodMk (computableInPolyTime_const _ unaryUnit 5)).comp
    computableInPolyTime_add_unary).of_eq fun L ↦ (borderNumTiles_def L).symm

private def evalDEntry (L : List Bool) (isVert : Bool) (idx : ℕ) : Bool :=
  let numC := 2 * counterBitsLen L + 40; let M := borderNumTiles L
  let a := idx / M / numC; let d₂ := idx % M / numC; let N := parseNumUnary L
  let base := if isVert then 2 * parseNumLen L + 2 + N * N else 2 * parseNumLen L + 2
  if decide (parseInstSize L < 6) = true then
    if a < N then
      if d₂ < N then L.getD (base + a * N + d₂) false
      else if isVert then decide (d₂ - N = 6) else decide (d₂ - N = 0)
    else if d₂ < N then false
    else if isVert then
      if a - N < 6 then decide (d₂ - N = a - N)
      else decide (d₂ - N = a - N + 1 ∧ d₂ - N < 12)
    else
      if a - N < 6 then decide (d₂ - N = a - N + 1 ∧ d₂ - N < 6)
      else decide (d₂ - N = a - N ∨ d₂ - N = 0)
  else L.getD (base + a * N + d₂) false

private def counterEntry (L : List Bool) (isVert : Bool) (idx : ℕ) : Bool :=
  let numC := 2 * counterBitsLen L + 40; let M := borderNumTiles L
  let c₁ := idx / M % numC; let c₂ := idx % M % numC
  if isVert then counterVertOfNat (counterBitsLen L) (counterInitBits L) c₁ c₂
  else counterHorizOfNat (counterBitsLen L) c₁ c₂

private lemma uAdd_poly {f g : List Bool × ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit f)
    (hg : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit g) :
    ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma uSub_poly {f g : List Bool × ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit f)
    (hg : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit g) :
    ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma uMul_poly {f g : List Bool × ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit f)
    (hg : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit g) :
    ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma uDiv_poly {f g : List Bool × ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit f)
    (hg : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit g) :
    ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma uMod_poly {f g : List Bool × ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit f)
    (hg : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit g) :
    ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma bEq_poly {f g : List Bool × ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit f)
    (hg : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit g) :
    ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma bLt_poly {f g : List Bool × ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit f)
    (hg : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit g) :
    ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma bLe_poly {f g : List Bool × ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit f)
    (hg : ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit g) :
    ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma bEqB_poly {f g : List Bool × ℕ → Bool}
    (hf : ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool f)
    (hg : ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool g) :
    ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.beq_bool hg).of_eq fun x ↦ by cases f x <;> cases g x <;> rfl
private lemma bAnd_poly {P Q : List Bool × ℕ → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool (fun x ↦ decide (P x)))
    (hQ : ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool (fun x ↦ decide (Q x))) :
    ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool (fun x ↦ decide (P x ∧ Q x)) :=
  (hP.and hQ).of_eq fun x ↦ by simp
private lemma bOr_poly {P Q : List Bool × ℕ → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool (fun x ↦ decide (P x)))
    (hQ : ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool (fun x ↦ decide (Q x))) :
    ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool (fun x ↦ decide (P x ∨ Q x)) :=
  (hP.or hQ).of_eq fun x ↦ by simp
private lemma fst_u {f : List Bool → ℕ}
    (hf : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit f) :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun x ↦ f x.1) :=
  (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit).comp hf

private lemma computableInPolyTime_evalDEntry (isVert : Bool) :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p : List Bool × ℕ ↦ evalDEntry p.1 isVert p.2) := by
  let ea := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hL : ComputableInPolyTime ea id Prod.fst := computableInPolyTime_fst _ _
  have hidx : ComputableInPolyTime ea unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hp₀ := fst_u computableInPolyTime_parseNumLen
  have hN := fst_u computableInPolyTime_parseNumUnary
  have hisSmall : ComputableInPolyTime ea encodeBool (fun x ↦ decide (parseInstSize x.1 < 6)) :=
    hL.comp computableInPolyTime_isSmall
  have hnumC := fst_u computableInPolyTime_numC
  have hM := fst_u computableInPolyTime_borderNumTiles
  have hd₁ := uDiv_poly (uDiv_poly hidx hM) hnumC
  have hd₂ := uDiv_poly (uMod_poly hidx hM) hnumC
  have hbase : ComputableInPolyTime ea unaryUnit fun x ↦
      (if isVert then 2 * parseNumLen x.1 + 2 + parseNumUnary x.1 * parseNumUnary x.1
       else 2 * parseNumLen x.1 + 2) := by
    cases isVert
    · exact uAdd_poly (uMul_poly (computableInPolyTime_const ea unaryUnit 2) hp₀)
        (computableInPolyTime_const ea unaryUnit 2)
    · exact uAdd_poly (uAdd_poly (uMul_poly (computableInPolyTime_const ea unaryUnit 2) hp₀)
        (computableInPolyTime_const ea unaryUnit 2)) (uMul_poly hN hN)
  have hraw : ComputableInPolyTime ea encodeBool fun x ↦
      x.1.getD ((if isVert then 2 * parseNumLen x.1 + 2 + parseNumUnary x.1 * parseNumUnary x.1
        else 2 * parseNumLen x.1 + 2) +
        x.2 / borderNumTiles x.1 / (2 * counterBitsLen x.1 + 40) * parseNumUnary x.1 +
        x.2 % borderNumTiles x.1 / (2 * counterBitsLen x.1 + 40)) false :=
    (hL.prodMk (uAdd_poly (uAdd_poly hbase (uMul_poly hd₁ hN)) hd₂)).comp
      computableInPolyTime_list_getD
  have hi := uSub_poly hd₁ hN; have hj := uSub_poly hd₂ hN
  have hER : ComputableInPolyTime ea encodeBool fun x ↦
      if isVert then decide (x.2 % borderNumTiles x.1 / (2 * counterBitsLen x.1 + 40) -
        parseNumUnary x.1 = 6)
      else decide (x.2 % borderNumTiles x.1 / (2 * counterBitsLen x.1 + 40) -
        parseNumUnary x.1 = 0) := by
    cases isVert
    · exact bEq_poly hj (computableInPolyTime_const ea unaryUnit 0)
    · exact bEq_poly hj (computableInPolyTime_const ea unaryUnit 6)
  have hDiag : ComputableInPolyTime ea encodeBool fun x ↦
      let i := x.2 / borderNumTiles x.1 / (2 * counterBitsLen x.1 + 40) - parseNumUnary x.1
      let j := x.2 % borderNumTiles x.1 / (2 * counterBitsLen x.1 + 40) - parseNumUnary x.1
      if isVert then if i < 6 then decide (j = i) else decide (j = i + 1 ∧ j < 12)
      else if i < 6 then decide (j = i + 1 ∧ j < 6) else decide (j = i ∨ j = 0) := by
    cases isVert
    · exact ((bLt_poly hi (computableInPolyTime_const ea unaryUnit 6)).ite
        (bAnd_poly (bEq_poly hj (uAdd_poly hi (computableInPolyTime_const ea unaryUnit 1)))
          (bLt_poly hj (computableInPolyTime_const ea unaryUnit 6)))
        (bOr_poly (bEq_poly hj hi) (bEq_poly hj (computableInPolyTime_const ea unaryUnit 0)))).of_eq
        fun _ ↦ by simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    · exact ((bLt_poly hi (computableInPolyTime_const ea unaryUnit 6)).ite
        (bEq_poly hj hi)
        (bAnd_poly (bEq_poly hj (uAdd_poly hi (computableInPolyTime_const ea unaryUnit 1)))
          (bLt_poly hj (computableInPolyTime_const ea unaryUnit 12)))).of_eq
        fun _ ↦ by simp only [↓reduceIte, decide_eq_true_eq]
  have hSmall := (bLt_poly hd₁ hN).ite ((bLt_poly hd₂ hN).ite hraw hER)
    ((bLt_poly hd₂ hN).ite (computableInPolyTime_const ea encodeBool false) hDiag)
  exact (hisSmall.ite hSmall hraw).of_eq fun _ ↦ by simp only [evalDEntry, decide_eq_true_eq]

private lemma computableInPolyTime_counterEntry (isVert : Bool) :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p : List Bool × ℕ ↦ counterEntry p.1 isVert p.2) := by
  let ea := encodeProdList (id : List Bool → List Bool) unaryUnit
  let uC (c : ℕ) : ComputableInPolyTime ea unaryUnit (fun _ ↦ c) :=
    computableInPolyTime_const ea unaryUnit c
  have hL : ComputableInPolyTime ea id Prod.fst := computableInPolyTime_fst _ _
  have hidx : ComputableInPolyTime ea unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hb := fst_u computableInPolyTime_counterBitsLen
  have hM := fst_u computableInPolyTime_borderNumTiles
  have hcBits : ComputableInPolyTime ea id (fun x ↦ counterInitBits x.1) :=
    hL.comp computableInPolyTime_counterInitBits
  have hnumC := fst_u computableInPolyTime_numC
  have hc₁ := uMod_poly (uDiv_poly hidx hM) hnumC
  have hc₂ := uMod_poly (uMod_poly hidx hM) hnumC
  let isUL {n} (hn : ComputableInPolyTime ea unaryUnit n) :=
    bOr_poly (bEq_poly hn (uC 0)) (bLe_poly (uAdd_poly (uC 40) (uMul_poly (uC 2) hb)) hn)
  let isBR {n} (hn : ComputableInPolyTime ea unaryUnit n) := bEq_poly hn (uC 1)
  let isStar {n} (hn : ComputableInPolyTime ea unaryUnit n) := bEq_poly hn (uC 2)
  let isBody {n} (hn : ComputableInPolyTime ea unaryUnit n) :=
    bAnd_poly (bLe_poly (uC 3) hn) (bLt_poly hn (uC 39))
  let isPad {n} (hn : ComputableInPolyTime ea unaryUnit n) :=
    bAnd_poly (bLe_poly (uC 39) hn) (bLt_poly hn (uAdd_poly (uC 39) hb))
  let isInit {n} (hn : ComputableInPolyTime ea unaryUnit n) :=
    bAnd_poly (bLe_poly (uAdd_poly (uC 39) hb) hn)
      (bLt_poly hn (uAdd_poly (uC 40) (uMul_poly (uC 2) hb)))
  let aIdx {n} (hn : ComputableInPolyTime ea unaryUnit n) :=
    uDiv_poly (uSub_poly hn (uC 3)) (uC 12)
  let rIdx {n} (hn : ComputableInPolyTime ea unaryUnit n) :=
    uMod_poly (uDiv_poly (uSub_poly hn (uC 3)) (uC 4)) (uC 3)
  let inBw {n} (hn : ComputableInPolyTime ea unaryUnit n) :=
    bEq_poly (uMod_poly (uDiv_poly (uSub_poly hn (uC 3)) (uC 2)) (uC 2)) (uC 1)
  let bw {n} (hn : ComputableInPolyTime ea unaryUnit n) :=
    bEq_poly (uMod_poly (uSub_poly hn (uC 3)) (uC 2)) (uC 1)
  let bNe {f g} (hf : ComputableInPolyTime ea unaryUnit f)
      (hg : ComputableInPolyTime ea unaryUnit g) :
      ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≠ g x)) :=
    (bEq_poly hf hg).not.of_eq fun x ↦ by simp
  let bF := computableInPolyTime_const ea encodeBool false
  let bT := computableInPolyTime_const ea encodeBool true
  cases isVert
  · have hH1 := (isUL hc₁).and (isUL hc₂)
    have hH2 := (isUL hc₁).and (isPad hc₂)
    have hH3 := ((isUL hc₁).and (isInit hc₂)).and
      (bEq_poly (uSub_poly hc₂ (uAdd_poly (uC 39) hb)) (uC 0))
    have hH4 := ((isUL hc₁).and (isBody hc₂)).and
      (bAnd_poly (bEq_poly (aIdx hc₂) (uC 0))
        (bAnd_poly (bNe (rIdx hc₂) (uC 0))
          (bAnd_poly (bEqB_poly (inBw hc₂) bF) (bEqB_poly (bw hc₂) bF))))
    have hH5 := ((isInit hc₁).and (isInit hc₂)).and
      (bEq_poly (uAdd_poly (uSub_poly hc₁ (uAdd_poly (uC 39) hb)) (uC 1))
        (uSub_poly hc₂ (uAdd_poly (uC 39) hb)))
    have hH6 := ((isBody hc₁).and (isBody hc₂)).and
      (bAnd_poly (bNe (rIdx hc₁) (uC 0))
        (bAnd_poly (bNe (aIdx hc₂) (uC 0))
          (bAnd_poly (bEq_poly (rIdx hc₁) (aIdx hc₂)) (bEqB_poly (inBw hc₁) (bw hc₂)))))
    have hH7 := ((isBody hc₁).and (isBR hc₂)).and (bEq_poly (rIdx hc₁) (uC 0))
    have hH8 := ((isStar hc₁).and (isBody hc₂)).and
      (bAnd_poly (bEq_poly (aIdx hc₂) (uC 2)) (bEqB_poly (bw hc₂) bT))
    have hH9 := (isBR hc₁).and (isBR hc₂)
    exact (((((((((hH1.or hH2).or hH3).or hH4).or hH5).or hH6).or hH7).or hH8).or hH9).of_eq
      fun _ ↦ by simp only [counterEntry, Bool.false_eq_true, ↓reduceIte, counterHorizOfNat_def])
  · let bXor {f g : List Bool × ℕ → Bool} (hf : ComputableInPolyTime ea encodeBool f)
        (hg : ComputableInPolyTime ea encodeBool g) :
        ComputableInPolyTime ea encodeBool (fun x ↦ xor (f x) (g x)) :=
      (hf.beq_bool hg).not.of_eq fun x ↦ by cases f x <;> cases g x <;> rfl
    let bImp {f g : List Bool × ℕ → Bool} (hf : ComputableInPolyTime ea encodeBool f)
        (hg : ComputableInPolyTime ea encodeBool g) :
        ComputableInPolyTime ea encodeBool (fun x ↦ !f x || g x) :=
      (hf.not.or hg).of_eq fun x ↦ by cases f x <;> cases g x <;> rfl
    let mkStep {bit : List Bool × ℕ → Bool} (hbit : ComputableInPolyTime ea encodeBool bit) :=
      bAnd_poly (bEqB_poly (bEq_poly (aIdx hc₁) (uC 2)) (bXor hbit (inBw hc₁)))
        (bAnd_poly (bEqB_poly (bw hc₁) (hbit.not.and (inBw hc₁)))
          ((bImp (bEq_poly (rIdx hc₁) (uC 0)) (inBw hc₁)).of_eq fun x ↦ by
            set v := (x.2 / borderNumTiles x.1 % (2 * counterBitsLen x.1 + 40) - 3) / 4 % 3
            set w := (x.2 / borderNumTiles x.1 % (2 * counterBitsLen x.1 + 40) - 3) / 2 % 2
            change (!decide (v = 0) || decide (w = 1)) = decide (v = 0 → decide (w = 1) = true)
            by_cases hv : v = 0 <;> by_cases hw : w = 1 <;> simp [hv, hw]))
    have hV1 := (isUL hc₁).and (isUL hc₂)
    have hV2 := ((isPad hc₁).and (isPad hc₂)).and
      (bEq_poly (uAdd_poly (uSub_poly hc₁ (uC 39)) (uC 1)) (uSub_poly hc₂ (uC 39)))
    have hV3 := ((isInit hc₁).and (isPad hc₂)).and
      (bAnd_poly (bEq_poly (uSub_poly hc₁ (uAdd_poly (uC 39) hb)) hb)
        (bEq_poly (uSub_poly hc₂ (uC 39)) (uC 0)))
    have hV4 := ((isInit hc₁).and (isUL hc₂)).and
      (bLt_poly (uSub_poly hc₁ (uAdd_poly (uC 39) hb)) hb)
    have hV5 := ((isBody hc₁).and (isUL hc₂)).and
      (bAnd_poly (bEq_poly (aIdx hc₁) (uC 0))
        (bAnd_poly (bNe (rIdx hc₁) (uC 0))
          (bAnd_poly (bEqB_poly (inBw hc₁) bF) (bEqB_poly (bw hc₁) bF))))
    have hV6 := (isStar hc₁).and (isUL hc₂)
    have hbit7 : ComputableInPolyTime ea encodeBool fun x ↦
        (counterInitBits x.1).getD
          (counterBitsLen x.1 -
            (x.2 % borderNumTiles x.1 % (2 * counterBitsLen x.1 + 40) -
              (39 + counterBitsLen x.1) + 1)) false :=
      (hcBits.prodMk (uSub_poly hb
        (uAdd_poly (uSub_poly hc₂ (uAdd_poly (uC 39) hb)) (uC 1)))).comp
        computableInPolyTime_list_getD
    have hV7 := (((isBody hc₁).and (isInit hc₂)).and
      (bAnd_poly (bNe (aIdx hc₁) (uC 0))
        (bLt_poly (uSub_poly hc₂ (uAdd_poly (uC 39) hb)) hb))).and (mkStep hbit7)
    have hV8 := ((isBR hc₁).and (isInit hc₂)).and
      (bEq_poly (uSub_poly hc₂ (uAdd_poly (uC 39) hb)) hb)
    have hV9 := (((isBody hc₁).and (isBody hc₂)).and
      (bAnd_poly (bNe (aIdx hc₁) (uC 0)) (bNe (rIdx hc₂) (uC 0)))).and
      (mkStep (bEq_poly (rIdx hc₂) (uC 2)))
    have hV10 := ((isBR hc₁).and (isBody hc₂)).and (bEq_poly (rIdx hc₂) (uC 0))
    have hV11 := (isBR hc₁).and (isBR hc₂)
    exact (((((((((((hV1.or hV2).or hV3).or hV4).or hV5).or hV6).or hV7).or hV8).or hV9).or
      hV10).or hV11).of_eq fun _ ↦ by
        simp only [counterEntry, ↓reduceIte, counterVertOfNat_def, decide_eq_true_eq])

private lemma computableInPolyTime_reduceBorderEntry (isVert : Bool) :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p : List Bool × ℕ ↦ reduceBorderEntry p.1 isVert p.2) := by
  let ea := encodeProdList (id : List Bool → List Bool) unaryUnit
  let uC (c : ℕ) : ComputableInPolyTime ea unaryUnit (fun _ ↦ c) :=
    computableInPolyTime_const ea unaryUnit c
  have hidx : ComputableInPolyTime ea unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hs₀ := fst_u computableInPolyTime_parseStartTileUnary
  have hb := fst_u computableInPolyTime_counterBitsLen
  have hnumC := fst_u computableInPolyTime_numC
  have hnumD' := fst_u computableInPolyTime_normDNumTiles_u
  have hM := fst_u computableInPolyTime_borderNumTiles
  have hp := uDiv_poly hidx hM; have hq := uMod_poly hidx hM
  have hc₁ := uMod_poly hp hnumC; have hd₂ := uDiv_poly hq hnumC; have hc₂ := uMod_poly hq hnumC
  have hj := uSub_poly hq hnumD'; have hi := uSub_poly hp hnumD'
  have hB1 : ComputableInPolyTime ea encodeBool fun x ↦
      let j := x.2 % borderNumTiles x.1 - normNumTiles x.1 * (2 * counterBitsLen x.1 + 40)
      let c₁ := x.2 / borderNumTiles x.1 % (2 * counterBitsLen x.1 + 40)
      if isVert then
        if j = 1 ∨ j = 3 then true
        else if j = 4 then decide (c₁ = 39 + (counterBitsLen x.1 - 1)) else false
      else decide (j = 2) := by
    cases isVert
    · exact bEq_poly hj (uC 2)
    · exact (((bEq_poly hj (uC 1)).or (bEq_poly hj (uC 3))).ite
        (computableInPolyTime_const ea encodeBool true)
        ((bEq_poly hj (uC 4)).ite
          (bEq_poly hc₁ (uAdd_poly (uC 39) (uSub_poly hb (uC 1))))
          (computableInPolyTime_const ea encodeBool false))).of_eq
        fun _ ↦ by simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
  have hB2 : ComputableInPolyTime ea encodeBool fun x ↦
      let numC := 2 * counterBitsLen x.1 + 40
      let i := x.2 / borderNumTiles x.1 - normNumTiles x.1 * numC
      let d₂ := x.2 % borderNumTiles x.1 / numC; let c₂ := x.2 % borderNumTiles x.1 % numC
      if isVert then
        if i = 1 ∨ i = 4 then true
        else if i = 3 then decide (d₂ = parseStartTileUnary x.1 ∧ c₂ = 2) else false
      else decide (i = 2) := by
    cases isVert
    · exact bEq_poly hi (uC 2)
    · exact (((bEq_poly hi (uC 1)).or (bEq_poly hi (uC 4))).ite
        (computableInPolyTime_const ea encodeBool true)
        ((bEq_poly hi (uC 3)).ite
          (bAnd_poly (bEq_poly hd₂ hs₀) (bEq_poly hc₂ (uC 2)))
          (computableInPolyTime_const ea encodeBool false))).of_eq
        fun _ ↦ by simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
  have hB3 : ComputableInPolyTime ea encodeBool fun x ↦
      let i := x.2 / borderNumTiles x.1 - normNumTiles x.1 * (2 * counterBitsLen x.1 + 40)
      let j := x.2 % borderNumTiles x.1 - normNumTiles x.1 * (2 * counterBitsLen x.1 + 40)
      if isVert then decide ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ (j = 0 ∨ j = 2)))
      else decide ((i = 0 ∧ j = 3) ∨ (i = 1 ∧ (j = 1 ∨ j = 4)) ∨
        (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 0)) := by
    cases isVert
    · exact bOr_poly (bAnd_poly (bEq_poly hi (uC 0)) (bEq_poly hj (uC 3)))
        (bOr_poly (bAnd_poly (bEq_poly hi (uC 1))
          (bOr_poly (bEq_poly hj (uC 1)) (bEq_poly hj (uC 4))))
          (bOr_poly (bAnd_poly (bEq_poly hi (uC 3)) (bEq_poly hj (uC 1)))
            (bAnd_poly (bEq_poly hi (uC 4)) (bEq_poly hj (uC 0)))))
    · exact bOr_poly (bAnd_poly (bEq_poly hi (uC 0)) (bEq_poly hj (uC 2)))
        (bAnd_poly (bEq_poly hi (uC 2))
          (bOr_poly (bEq_poly hj (uC 0)) (bEq_poly hj (uC 2))))
  have hMid := (computableInPolyTime_evalDEntry isVert).and
    (computableInPolyTime_counterEntry isVert)
  exact ((bLt_poly hp hnumD').ite
    ((bLt_poly hq hnumD').ite hMid hB1)
    ((bLt_poly hq hnumD').ite hB2 hB3)).of_eq fun _ ↦ by
    simp only [reduceBorderEntry_def, evalDEntry, counterEntry, decide_eq_true_eq]

private lemma encodeBinaryNatList_singleton_poly {α : Type} (ea : α → List Bool)
    {f : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryNatList [f x]) := by
  have h1 : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat
      (fun q : α × ℕ ↦ f q.1) :=
    (computableInPolyTime_fst ea unaryUnit).comp hf
  have h2 : ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ (List.range 1).map fun _ ↦ f x) :=
    ComputableInPolyTime.build_binaryNatList (computableInPolyTime_const ea unaryUnit 1) h1
  have hencList : ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      encodeBinaryNatList :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  exact (h2.comp hencList).of_eq fun x ↦ by simp

private def borderTable (isVert : Bool) (L : List Bool) : List Bool :=
  (List.range (borderNumTiles L * borderNumTiles L)).map fun idx ↦ reduceBorderEntry L isVert idx

private lemma borderTable_poly (isVert : Bool) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (borderTable isVert) := by
  have hB : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ borderNumTiles L * borderNumTiles L) :=
    (computableInPolyTime_borderNumTiles.prodMk computableInPolyTime_borderNumTiles).comp
      computableInPolyTime_mul_unary
  exact (hB.build_bool_list (computableInPolyTime_reduceBorderEntry isVert)).of_eq
    fun _ ↦ by unfold borderTable; rfl

private def encodeBorderBody (L : List Bool) : List Bool :=
  encodeBinaryNatList [borderNumTiles L] ++ borderTable false L ++ borderTable true L

private lemma encodeBorderBody_poly :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      encodeBorderBody := by
  have hMBin : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat borderNumTiles :=
    (computableInPolyTime_borderNumTiles.comp computableInPolyTime_unaryToBinary).of_eq
      fun _ ↦ rfl
  have hHeader := encodeBinaryNatList_singleton_poly (id : List Bool → List Bool) hMBin
  have hHH : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ encodeBinaryNatList [borderNumTiles L] ++ borderTable false L) :=
    (hHeader.prodMk (borderTable_poly false)).comp computableInPolyTime_list_append
  exact ((hHH.prodMk (borderTable_poly true)).comp computableInPolyTime_list_append).of_eq
    fun _ ↦ by dsimp only [Function.comp_apply]; unfold encodeBorderBody; rfl

private def normDNumTiles (L : List Bool) : ℕ :=
  normNumTiles L * (2 * counterBitsLen L + 40)

private lemma normDNumTiles_poly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat normDNumTiles :=
  (computableInPolyTime_normDNumTiles_u.comp computableInPolyTime_unaryToBinary).of_eq
    fun _ ↦ by dsimp only [Function.comp_apply]; unfold normDNumTiles; rfl

private lemma computableInPolyTime_encodePeriodicOutput (isPowTwo : Bool) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ encodePeriodicOutput L isPowTwo) := by
  have hkZero : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L ↦ decide (parseInstSize L = 0)) :=
    (computableInPolyTime_parseInstSize.prodMk
      (computableInPolyTime_const (id : List Bool → List Bool) encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binary
  let zeroSys : List Bool := encodeTilingSystem ⟨1, fun _ _ ↦ false, fun _ _ ↦ false⟩
  cases isPowTwo
  · have hSizeAdd1 : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat
        (fun L ↦ normSize L + 1) :=
      (computableInPolyTime_normSizeBin.prodMk
        (computableInPolyTime_const (id : List Bool → List Bool) encodeBinaryNat 1)).comp
        computableInPolyTime_add_binary
    have hF0 := encodeBinaryNatList_singleton_poly (id : List Bool → List Bool) normDNumTiles_poly
    have hF1 := encodeBinaryNatList_singleton_poly (id : List Bool → List Bool) hSizeAdd1
    have hF01 : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (fun L ↦ encodeBinaryNatList [normDNumTiles L] ++ encodeBinaryNatList [normSize L + 1]) :=
      (hF0.prodMk hF1).comp computableInPolyTime_list_append
    have hFooter : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (fun L ↦ encodeBinaryNatList [normDNumTiles L, normSize L + 1, normSize L + 1]) :=
      ((hF01.prodMk hF1).comp computableInPolyTime_list_append).of_eq fun L ↦ by
        dsimp only [Function.comp_apply]
        simp only [encodeBinaryNatList_cons, encodeBinaryNatList_nil,
          List.append_nil, List.append_assoc]
    have hNonZero : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (fun L ↦ encodeBorderBody L ++
          encodeBinaryNatList [normDNumTiles L, normSize L + 1, normSize L + 1]) :=
      (encodeBorderBody_poly.prodMk hFooter).comp computableInPolyTime_list_append
    refine (hkZero.ite
      (computableInPolyTime_const (id : List Bool → List Bool) (id : List Bool → List Bool)
        (zeroSys ++ encodeBinaryNatList [0, 0, 0]))
      hNonZero).of_eq fun L ↦ ?_
    rw [encodePeriodicOutput_def]; dsimp only [zeroSys]
    by_cases h0 : parseInstSize L = 0
    · simp [h0]
    · simp [h0, encodeBorderBody, borderTable, normDNumTiles, List.append_assoc]
  · have hRep : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (fun L ↦ List.replicate (counterBitsLen L) true ++ [false]) :=
      (((computableInPolyTime_counterBitsLen.prodMk
        (computableInPolyTime_const (id : List Bool → List Bool) encodeBool true)).comp
        computableInPolyTime_list_replicate).prodMk
        (computableInPolyTime_const (id : List Bool → List Bool) (id : List Bool → List Bool)
          [false])).comp computableInPolyTime_list_append
    have hRep2 : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (fun L ↦ (List.replicate (counterBitsLen L) true ++ [false]) ++
          (List.replicate (counterBitsLen L) true ++ [false])) :=
      (hRep.prodMk hRep).comp computableInPolyTime_list_append
    have hFooter :=
      encodeBinaryNatList_singleton_poly (id : List Bool → List Bool) normDNumTiles_poly
    have hBF : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (fun L ↦ encodeBorderBody L ++ encodeBinaryNatList [normDNumTiles L]) :=
      (encodeBorderBody_poly.prodMk hFooter).comp computableInPolyTime_list_append
    have hFull : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (fun L ↦ ((List.replicate (counterBitsLen L) true ++ [false]) ++
          (List.replicate (counterBitsLen L) true ++ [false])) ++
          (encodeBorderBody L ++ encodeBinaryNatList [normDNumTiles L])) :=
      (hRep2.prodMk hBF).comp computableInPolyTime_list_append
    refine (hkZero.ite
      (computableInPolyTime_const (id : List Bool → List Bool) (id : List Bool → List Bool)
        ([false, false] ++ zeroSys ++ encodeBinaryNatList [0]))
      hFull).of_eq fun L ↦ ?_
    rw [encodePeriodicOutput_def]; dsimp only [zeroSys]
    by_cases h0 : parseInstSize L = 0
    · simp [h0]
    · simp [h0, encodeBorderBody, borderTable, normDNumTiles, List.append_assoc]

/-- `reduceBinaryToPeriodic` is computable in polynomial time. -/
theorem computableInPolyTime_reduceBinaryToPeriodic :
    ComputableInPolyTime encodeBinaryBoundedTilingInst encodePeriodicBoundedTilingInst
      reduceBinaryToPeriodic :=
  (computableInPolyTime_encodePeriodicOutput false).reencode fun inst ↦
    (encodePeriodicOutput_spec inst).1

/-- `Binary Bounded Tiling` is polynomial-time many-one reducible to `Periodic Bounded Tiling`. -/
theorem polyTimeManyOneReducible_binary_periodic :
    PolyTimeManyOneReducible encodeBinaryBoundedTilingInst encodePeriodicBoundedTilingInst
      binaryBoundedTilingLang periodicBoundedTilingLang :=
  polyTimeManyOneReducible_iff.mpr
    ⟨reduceBinaryToPeriodic, computableInPolyTime_reduceBinaryToPeriodic,
      mem_binaryBoundedTilingLang_iff_reduceBinaryToPeriodic⟩

/-- `reduceBinaryToPowTwoPeriodic` is computable in polynomial time. -/
theorem computableInPolyTime_reduceBinaryToPowTwoPeriodic :
    ComputableInPolyTime encodeBinaryBoundedTilingInst encodePowTwoPeriodicTilingInst
      reduceBinaryToPowTwoPeriodic :=
  (computableInPolyTime_encodePeriodicOutput true).reencode fun inst ↦
    (encodePeriodicOutput_spec inst).2

/-- `Binary Bounded Tiling` is polynomial-time many-one reducible to
`Power-of-two Periodic Bounded Tiling`. -/
theorem polyTimeManyOneReducible_binary_powTwoPeriodic :
    PolyTimeManyOneReducible encodeBinaryBoundedTilingInst encodePowTwoPeriodicTilingInst
      binaryBoundedTilingLang powTwoPeriodicTilingLang :=
  polyTimeManyOneReducible_iff.mpr
    ⟨reduceBinaryToPowTwoPeriodic, computableInPolyTime_reduceBinaryToPowTwoPeriodic,
      mem_binaryBoundedTilingLang_iff_reduceBinaryToPowTwoPeriodic⟩

end PolyTimeProofs

end Papers.arxiv_2408_02550
