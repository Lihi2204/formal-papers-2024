module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Threshold
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2408_07810.AlgorithmCore
public import Papers.arxiv_2408_07810.GapAndColoopShifts
public import Papers.arxiv_2408_07810.ShiftedWords

import PaperLib.Combinatorics.Matroid.ShiftedDuality
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Papers.arxiv_2408_07810.IsoAndBlockCounting
import Papers.arxiv_2408_07810.MainCharacterization
import Papers.arxiv_2408_07810.UniformAsummability

/-!
# Polynomial-Time Decision Language `Computability.InP` for Threshold Matroids

Formalizes the bit-packed Turing-machine polynomial-time decidability (`Computability.InP`) and
end-to-end equivalence with `Matroid.IsThreshold` for Section 6.3 of
Ethan Partida, *Shifted and threshold matroids* (`arXiv:2408.07810v2`,
`submission.tex`, lines 871–886), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_07810.matroidBasesOfBits`
- `Papers.arxiv_2408_07810.isValidPositiveRankMatroidInput`
- `Papers.arxiv_2408_07810.thresholdPatternInputBool`
- `Papers.arxiv_2408_07810.computableInPolyTime_thresholdDecider`
- `Papers.arxiv_2408_07810.thresholdPatternLanguage_inP`
- `Papers.arxiv_2408_07810.isValidPositiveRankMatroidInput_iff`
- `Papers.arxiv_2408_07810.thresholdPatternInputBool_iff`
- `Papers.arxiv_2408_07810.thresholdMatroidAlgo_eq_true_iff_isThreshold`
- `Papers.arxiv_2408_07810.thresholdPatternInputBool_iff_isThreshold`
- `Papers.arxiv_2408_07810.thresholdMatroidLanguage_inP`
- `Papers.arxiv_2408_07810.thresholdPatternLanguage_pos_witness_246`
- `Papers.arxiv_2408_07810.thresholdPatternLanguage_neg_witness_2468`
-/

public section

namespace Papers.arxiv_2408_07810

open Matroid

/-! ### Bit-Packed Matroid Representation and Polynomial-Time Decider -/

/-- Membership of element `i` in chunk `r` of a bit-packed matroid basis list. -/
def inChunkBool (n : ℕ) (bits : List Bool) (r i : ℕ) : Bool :=
  bits.getD (r * n + i) false

/-- Cardinality of chunk `r` over `0, ..., n - 1`. -/
def chunkCard (n : ℕ) (bits : List Bool) (r : ℕ) : ℕ :=
  ((List.range n).filter fun i ↦ inChunkBool n bits r i).length

private def isExchangeChunkBool (n : ℕ) (bits : List Bool) (r₁ r₃ b₁ b₂ : ℕ) : Bool :=
  (List.range n).all fun x ↦
    inChunkBool n bits r₃ x ==
      (decide (x = b₂) || (inChunkBool n bits r₁ x && !decide (x = b₁)))

/-- Existence of a chunk matching `insert b₂ (B_{r₁} \ {b₁})`. -/
def hasSwapChunkBool (n : ℕ) (bits : List Bool) (r₁ b₁ b₂ : ℕ) : Bool :=
  (List.range (bits.length / n)).any fun r₃ ↦ isExchangeChunkBool n bits r₁ r₃ b₁ b₂

/-- Decodes `bits` into a list of `Finset (Fin n)` bases by `n`-bit chunks. -/
def matroidBasesOfBits (n : ℕ) (bits : List Bool) : List (Finset (Fin n)) :=
  (List.range (bits.length / n)).map fun r ↦
    Finset.univ.filter fun i : Fin n ↦ inChunkBool n bits r i.val

/-- Valid positive-rank matroid input check on `(n, bits)`. -/
def isValidPositiveRankMatroidInput (n : ℕ) (bits : List Bool) : Bool :=
  let m := bits.length / n; let k := chunkCard n bits 0
  decide (0 < n) && decide (0 < bits.length) && decide (bits.length % n = 0) &&
    decide (0 < k) && (List.range m).all (fun r ↦ decide (chunkCard n bits r = k)) &&
    (List.range m).all fun r₁ ↦ (List.range m).all fun r₂ ↦ (List.range n).all fun b₁ ↦
      !(inChunkBool n bits r₁ b₁ && !inChunkBool n bits r₂ b₁) ||
        (List.range n).any fun b₂ ↦
          inChunkBool n bits r₂ b₂ && !inChunkBool n bits r₁ b₂ &&
            hasSwapChunkBool n bits r₁ b₁ b₂

/-- Mutual basis-exchange shiftedness check on packed input `p`. -/
def isShiftedInputBool (p : ℕ × List Bool) : Bool :=
  let n := p.1; let m := p.2.length / n
  (List.range m).all fun r₁ ↦ (List.range m).all fun r₂ ↦ (List.range n).all fun b₁ ↦
    !(inChunkBool n p.2 r₁ b₁ && !inChunkBool n p.2 r₂ b₁) || (List.range n).all fun b₂ ↦
      !(inChunkBool n p.2 r₂ b₂ && !inChunkBool n p.2 r₁ b₂) ||
        (hasSwapChunkBool n p.2 r₁ b₁ b₂ || hasSwapChunkBool n p.2 r₂ b₂ b₁)

/-- Vicinal preorder `i ≤_V j` computed directly via basis exchange on `p`. -/
def vicinalLeInputBool (p : ℕ × List Bool) (i j : ℕ) : Bool :=
  (List.range (p.2.length / p.1)).all fun r ↦
    !(inChunkBool p.1 p.2 r j && !inChunkBool p.1 p.2 r i) ||
      hasSwapChunkBool p.1 p.2 r j i

/-- Strict tie-broken vicinal order `i <_V j` on `0, ..., p.1 - 1`. -/
def vicinalLtInputBool (p : ℕ × List Bool) (i j : ℕ) : Bool :=
  vicinalLeInputBool p i j && (!vicinalLeInputBool p j i || decide (i < j))

/-- Position of `i` in the strict linear order `vicinalLtInputBool p`. -/
def posOfInput (p : ℕ × List Bool) (i : ℕ) : ℕ :=
  ((List.range p.1).filter fun x ↦ vicinalLtInputBool p x i).length

/-- Gale order comparison of chunks `r₁` and `r₂` mapped through `posOfInput p`. -/
def phiGaleLeInputBool (p : ℕ × List Bool) (r₁ r₂ : ℕ) : Bool :=
  (List.range p.1).all fun t ↦
    decide (((List.range p.1).filter fun y ↦
        inChunkBool p.1 p.2 r₁ y && decide (t ≤ posOfInput p y)).length ≤
      ((List.range p.1).filter fun y ↦
        inChunkBool p.1 p.2 r₂ y && decide (t ≤ posOfInput p y)).length)

/-- Checks whether chunk `r` maps to the componentwise-maximum defining basis. -/
def bestBasisIdxBool (p : ℕ × List Bool) (r : ℕ) : Bool :=
  (List.range (p.2.length / p.1)).all fun r' ↦ phiGaleLeInputBool p r' r

/-- Membership of index `t` in the defining basis `T` on packed input `p`. -/
def inDefiningBasisBool (p : ℕ × List Bool) (t : ℕ) : Bool :=
  (List.range (p.2.length / p.1)).any fun r ↦
    bestBasisIdxBool p r && (List.range p.1).any fun y ↦
      inChunkBool p.1 p.2 r y && decide (posOfInput p y = t)

/-- Number of initial-prefix coloops of `T` on packed input `p`. -/
def coloopCountInput (p : ℕ × List Bool) : ℕ :=
  ((List.range p.1).filter fun t ↦
    (List.range (t + 1)).all fun j ↦ inDefiningBasisBool p j).length

/-- Membership of `y` in the coloop-shifted defining basis `T'` on packed input `p`. -/
def inReducedTBool (p : ℕ × List Bool) (y : ℕ) : Bool :=
  inDefiningBasisBool p (y + coloopCountInput p)

/-- Combined polynomial-time threshold-pattern decider on `ℕ × List Bool`. -/
def thresholdPatternInputBool (p : ℕ × List Bool) : Bool :=
  let m' := p.1 - coloopCountInput p; let nb := runCountMem (inReducedTBool p) m'
  isShiftedInputBool p && (decide (nb ≤ 2) || (decide (nb = 3) &&
    (secondRunCardOneMem (inReducedTBool p) m' ||
      secondRunCardOneMem (fun y ↦ !(inReducedTBool p y)) m')))

section PolyTime
open Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma pLift {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) eb (fun q ↦ f q.1) :=
  pfst.comp hf

private lemma pAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pSub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pDiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pMod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma pLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pLt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pInChunk {α αΓ : Type} {ea : α → List αΓ} {fn fr fi : α → ℕ}
    {fb : α → List Bool} (hn : ComputableInPolyTime ea unaryUnit fn)
    (hb : ComputableInPolyTime ea (id : List Bool → List Bool) fb)
    (hr : ComputableInPolyTime ea unaryUnit fr) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ inChunkBool (fn x) (fb x) (fr x) (fi x)) :=
  (hb.prodMk (pAdd (pMul hr hn) hi)).comp computableInPolyTime_list_getD

private lemma pHasSwap {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fr₁ fb₁ fb₂ : α → ℕ} {fb : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hb : ComputableInPolyTime ea (id : List Bool → List Bool) fb)
    (hr₁ : ComputableInPolyTime ea unaryUnit fr₁)
    (hb₁ : ComputableInPolyTime ea unaryUnit fb₁)
    (hb₂ : ComputableInPolyTime ea unaryUnit fb₂) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ hasSwapChunkBool (fn x) (fb x) (fr₁ x) (fb₁ x) (fb₂ x)) :=
  (pDiv (hb.comp (computableInPolyTime_length id)) hn).exists_lt
    ((pLift hn).forall_lt
      ((pInChunk (pLift (pLift hn)) (pLift (pLift hb)) (pLift psnd) psnd).beq_bool
        ((pEq psnd (pLift (pLift hb₂))).or
          ((pInChunk (pLift (pLift hn)) (pLift (pLift hb)) (pLift (pLift hr₁)) psnd).and
            (pEq psnd (pLift (pLift hb₁))).not))))

private lemma pVicLe {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fp : α → ℕ × List Bool} {fi fj : α → ℕ}
    (hp : ComputableInPolyTime ea (encodeProdList unaryUnit id) fp)
    (hi : ComputableInPolyTime ea unaryUnit fi) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBool (fun x ↦ vicinalLeInputBool (fp x) (fi x) (fj x)) :=
  (pDiv ((hp.comp psnd).comp (computableInPolyTime_length id)) (hp.comp pfst)).forall_lt
    (((pInChunk ((pLift hp).comp pfst) ((pLift hp).comp psnd) psnd (pLift hj)).and
      (pInChunk ((pLift hp).comp pfst) ((pLift hp).comp psnd) psnd (pLift hi)).not).not.or
      (pHasSwap ((pLift hp).comp pfst) ((pLift hp).comp psnd) psnd (pLift hj) (pLift hi)))

private lemma pPosOf {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fp : α → ℕ × List Bool} {fi : α → ℕ}
    (hp : ComputableInPolyTime ea (encodeProdList unaryUnit id) fp)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ posOfInput (fp x) (fi x)) :=
  (hp.comp pfst).count_lt ((pVicLe (pLift hp) psnd (pLift hi)).and
    ((pVicLe (pLift hp) (pLift hi) psnd).not.or (pLt psnd (pLift hi))))

private lemma pBestBasis {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fp : α → ℕ × List Bool} {fr : α → ℕ}
    (hp : ComputableInPolyTime ea (encodeProdList unaryUnit id) fp)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea encodeBool (fun x ↦ bestBasisIdxBool (fp x) (fr x)) :=
  (pDiv ((hp.comp psnd).comp (computableInPolyTime_length id)) (hp.comp pfst)).forall_lt
    ((pLift (hp.comp pfst)).forall_lt (pLe
      ((pLift (pLift (hp.comp pfst))).count_lt
        ((pInChunk ((pLift (pLift (pLift hp))).comp pfst)
          ((pLift (pLift (pLift hp))).comp psnd) (pLift (pLift psnd)) psnd).and
          (pLe (pLift psnd) (pPosOf (pLift (pLift (pLift hp))) psnd))))
      ((pLift (pLift (hp.comp pfst))).count_lt
        ((pInChunk ((pLift (pLift (pLift hp))).comp pfst)
          ((pLift (pLift (pLift hp))).comp psnd) (pLift (pLift (pLift hr))) psnd).and
          (pLe (pLift psnd) (pPosOf (pLift (pLift (pLift hp))) psnd))))))

private lemma pInDef {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fp : α → ℕ × List Bool} {ft : α → ℕ}
    (hp : ComputableInPolyTime ea (encodeProdList unaryUnit id) fp)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea encodeBool (fun x ↦ inDefiningBasisBool (fp x) (ft x)) :=
  (pDiv ((hp.comp psnd).comp (computableInPolyTime_length id)) (hp.comp pfst)).exists_lt
    ((pBestBasis (pLift hp) psnd).and ((pLift (hp.comp pfst)).exists_lt
      ((pInChunk ((pLift (pLift hp)).comp pfst) ((pLift (pLift hp)).comp psnd)
        (pLift psnd) psnd).and
        (pEq (pPosOf (pLift (pLift hp)) psnd) (pLift (pLift ht))))))

private lemma pRunCount {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α × ℕ → Bool} {fb : α → ℕ}
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool f)
    (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ runCountMem (fun y ↦ f (x, y)) (fb x)) :=
  (hb.count_lt (hf.and ((pEq psnd (pconst 0)).or
    ((pfst.prodMk (pSub psnd (pconst 1))).comp hf).not))).of_eq fun x ↦ by
    rw [runCountMem_def]
    exact congrArg List.length (List.filter_congr fun i _ ↦ by
      simp [isRunStartMem_apply])

private lemma pSecondRunOne {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α × ℕ → Bool} {fb : α → ℕ}
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool f)
    (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ secondRunCardOneMem (fun y ↦ f (x, y)) (fb x)) :=
  (pEq (hb.count_lt (hf.and
    (pEq (pRunCount (((pfst.comp pfst).prodMk psnd).comp hf) (pAdd psnd (pconst 1))) (pconst 2))))
    (pconst 1)).of_eq fun x ↦ by
    rw [secondRunCardOneMem_apply, secondRunCardMem_def]
    rfl

/-- The combined matroid-validity + threshold-pattern decider is computable in polynomial
time. -/
theorem computableInPolyTime_thresholdDecider :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) encodeBool
      (fun p ↦ isValidPositiveRankMatroidInput p.1 p.2 && thresholdPatternInputBool p) := by
  have hp := computableInPolyTime_id (encodeProdList unaryUnit (id : List Bool → List Bool))
  have hn : ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      unaryUnit Prod.fst := pfst
  have hb : ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.snd := psnd
  have hm := pDiv (hb.comp (computableInPolyTime_length id)) hn
  have hk := hn.count_lt (pInChunk (pLift hn) (pLift hb) (pconst 0) psnd)
  have hdiff3 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {fp : α → ℕ × List Bool} {fr₁ fr₂ fb₁ : α → ℕ}
      (hfp : ComputableInPolyTime ea (encodeProdList unaryUnit id) fp)
      (h1 : ComputableInPolyTime ea unaryUnit fr₁) (h2 : ComputableInPolyTime ea unaryUnit fr₂)
      (hb1 : ComputableInPolyTime ea unaryUnit fb₁) :
      ComputableInPolyTime ea encodeBool (fun x ↦
        inChunkBool (fp x).1 (fp x).2 (fr₁ x) (fb₁ x) &&
          !inChunkBool (fp x).1 (fp x).2 (fr₂ x) (fb₁ x)) :=
    (pInChunk (hfp.comp pfst) (hfp.comp psnd) h1 hb1).and
      (pInChunk (hfp.comp pfst) (hfp.comp psnd) h2 hb1).not
  have hvalid : ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      encodeBool (fun p : ℕ × List Bool ↦ isValidPositiveRankMatroidInput p.1 p.2) :=
    (((((pLt (pconst 0) hn).and
      (pLt (pconst 0) (hb.comp (computableInPolyTime_length id)))).and
      (pEq (pMod (hb.comp (computableInPolyTime_length id)) hn) (pconst 0))).and
      (pLt (pconst 0) hk)).and
      ((hm.forall_lt (pEq ((pLift hn).count_lt
        (pInChunk (pLift (pLift hn)) (pLift (pLift hb)) (pLift psnd) psnd)) (pLift hk))).and
        (hm.forall_lt ((pLift hm).forall_lt ((pLift (pLift hn)).forall_lt
          ((hdiff3 (pLift (pLift (pLift hp))) (pLift (pLift psnd)) (pLift psnd) psnd).not.or
            ((pLift (pLift (pLift hn))).exists_lt
              ((hdiff3 (pLift (pLift (pLift (pLift hp)))) (pLift (pLift psnd))
                (pLift (pLift (pLift psnd))) psnd).and
                (pHasSwap ((pLift (pLift (pLift (pLift hp)))).comp pfst)
                  ((pLift (pLift (pLift (pLift hp)))).comp psnd)
                  (pLift (pLift (pLift psnd))) (pLift psnd) psnd))))))))).of_eq fun p ↦ by
      rw [Bool.eq_iff_iff]
      simp only [isValidPositiveRankMatroidInput, List.all_eq_true, List.any_eq_true,
        Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        Bool.not_eq_false', decide_eq_true_eq, Function.comp_apply, id_eq]
      dsimp only [chunkCard]
      tauto
  have hsh : ComputableInPolyTime _ encodeBool isShiftedInputBool :=
    hm.forall_lt ((pLift hm).forall_lt ((pLift (pLift hn)).forall_lt
      ((hdiff3 (pLift (pLift (pLift hp))) (pLift (pLift psnd)) (pLift psnd) psnd).not.or
        ((pLift (pLift (pLift hn))).forall_lt
          ((hdiff3 (pLift (pLift (pLift (pLift hp)))) (pLift (pLift psnd))
            (pLift (pLift (pLift psnd))) psnd).not.or
            ((pHasSwap ((pLift (pLift (pLift (pLift hp)))).comp pfst)
                ((pLift (pLift (pLift (pLift hp)))).comp psnd) (pLift (pLift (pLift psnd)))
                (pLift psnd) psnd).or
              (pHasSwap ((pLift (pLift (pLift (pLift hp)))).comp pfst)
                ((pLift (pLift (pLift (pLift hp)))).comp psnd) (pLift (pLift psnd)) psnd
                (pLift psnd))))))))
  have hcol : ComputableInPolyTime _ unaryUnit coloopCountInput :=
    hn.count_lt ((pAdd psnd (pconst 1)).forall_lt (pInDef (pLift (pLift hp)) psnd))
  have hinR : ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit id) unaryUnit)
      encodeBool (fun q : (ℕ × List Bool) × ℕ ↦ inReducedTBool q.1 q.2) :=
    pInDef (pLift hp) (pAdd psnd (pLift hcol))
  have hm' := pSub hn hcol; have hnb := pRunCount hinR hm'
  exact (hvalid.and (hsh.and ((pLe hnb (pconst 2)).or ((pEq hnb (pconst 3)).and
    ((pSecondRunOne hinR hm').or (pSecondRunOne hinR.not hm')))))).of_eq fun p ↦ by
      simp [isValidPositiveRankMatroidInput, chunkCard, isShiftedInputBool,
        thresholdPatternInputBool, coloopCountInput, Bool.and_assoc]

/-- The threshold-pattern recognition language on `ℕ × List Bool` belongs to
`Computability.InP`. -/
theorem thresholdPatternLanguage_inP :
    InP (encodeProdList unaryUnit (id : List Bool → List Bool))
      {p : ℕ × List Bool | isValidPositiveRankMatroidInput p.1 p.2 = true ∧
        thresholdPatternInputBool p = true} := by
  convert InP.of_bool_computableInPolyTime _ computableInPolyTime_thresholdDecider using 1
  ext p; simp [Bool.and_eq_true]

end PolyTime

/-! ### Bit-Chunk Soundness, Equivalence with `Matroid.IsThreshold`, and `InP` -/

private lemma length_filter_range_eq_card_fin {m : ℕ} (q : ℕ → Bool) (p : Fin m → Bool)
    (hpq : ∀ i (hi : i < m), q i = p ⟨i, hi⟩) :
    ((List.range m).filter q).length = (Finset.univ.filter fun i : Fin m ↦ p i = true).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun i hi ↦ ⟨i, (List.mem_range.mp (List.mem_filter.mp
      (List.mem_toFinset.mp hi)).1)⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) fun j hj ↦ ?_
  · have hm := List.mem_filter.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hpq i (List.mem_range.mp hm.1)).symm.trans hm.2⟩
  · refine ⟨j.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt, ?_⟩),
      rfl⟩
    exact (hpq j.val j.isLt).trans (Finset.mem_filter.mp hj).2

private abbrev bitChunk (n : ℕ) (bits : List Bool) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ inChunkBool n bits r i.val

private lemma mem_bitChunk {n : ℕ} {bits : List Bool} {r : ℕ} {x : Fin n} :
    x ∈ bitChunk n bits r ↔ inChunkBool n bits r x.val = true := by
  simp [bitChunk]

private lemma card_bitChunk {n : ℕ} (bits : List Bool) (r : ℕ) :
    (bitChunk n bits r).card = chunkCard n bits r :=
  (length_filter_range_eq_card_fin _ _ fun _ _ ↦ rfl).symm

private lemma mem_matroidBasesOfBits_iff {n : ℕ} {bits : List Bool} {B : Finset (Fin n)} :
    B ∈ matroidBasesOfBits n bits ↔ ∃ r < bits.length / n, bitChunk n bits r = B := by
  simp [matroidBasesOfBits, bitChunk]

private lemma isExchangeChunkBool_iff {n : ℕ} {bits : List Bool} {r₁ r₃ : ℕ} {b₁ b₂ : Fin n}
    (hb1 : b₁ ∈ bitChunk n bits r₁) :
    isExchangeChunkBool n bits r₁ r₃ b₁.val b₂.val = true ↔
      bitChunk n bits r₃ = insert b₂ ((bitChunk n bits r₁).erase b₁) := by
  simp only [isExchangeChunkBool, List.all_eq_true, List.mem_range, Bool.beq_eq_decide_eq,
    Fin.forall_iff, Finset.ext_iff, Finset.mem_insert, Finset.mem_erase, mem_bitChunk,
    ne_eq, Fin.ext_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have h1 : x = b₁.val → inChunkBool n bits r₁ x = true := fun h ↦ by
    simpa [h] using mem_bitChunk.mp hb1
  cases inChunkBool n bits r₃ x <;> cases inChunkBool n bits r₁ x <;>
    by_cases hxb2 : x = b₂.val <;> by_cases hxb1 : x = b₁.val <;>
    simp_all

private lemma hasSwapChunkBool_iff {n : ℕ} {bits : List Bool} {r₁ : ℕ} {b₁ b₂ : Fin n}
    (hb1 : b₁ ∈ bitChunk n bits r₁) :
    hasSwapChunkBool n bits r₁ b₁.val b₂.val = true ↔
      insert b₂ ((bitChunk n bits r₁).erase b₁) ∈ matroidBasesOfBits n bits := by
  simp only [hasSwapChunkBool, List.any_eq_true, List.mem_range, isExchangeChunkBool_iff hb1,
    mem_matroidBasesOfBits_iff]

/-- Exact validity characterization for `isValidPositiveRankMatroidInput`. -/
theorem isValidPositiveRankMatroidInput_iff (n : ℕ) (bits : List Bool) :
    isValidPositiveRankMatroidInput n bits = true ↔
      0 < n ∧ 0 < bits.length ∧ bits.length % n = 0 ∧
        ∃ k > 0, (∀ B ∈ matroidBasesOfBits n bits, B.card = k) ∧
          ∃! M : Matroid (Fin n), M.E = Set.univ ∧
            (∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔
              B ∈ matroidBasesOfBits n bits) ∧ M.rank = k := by
  let m := bits.length / n; let k := chunkCard n bits 0
  constructor
  · intro hv
    simp only [isValidPositiveRankMatroidInput, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_true] at hv
    obtain ⟨⟨⟨⟨⟨hn, hbl⟩, hmod⟩, hk⟩, hcards⟩, hexch⟩ := hv
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hbl (Nat.dvd_of_mod_eq_zero hmod)) hn
    let ℬ : Set (Set (Fin n)) := {S | ∃ B ∈ matroidBasesOfBits n bits, (B : Set (Fin n)) = S}
    have hℬ_card (B : Finset (Fin n)) (hB : B ∈ matroidBasesOfBits n bits) : B.card = k := by
      obtain ⟨r, hr, rfl⟩ := mem_matroidBasesOfBits_iff.mp hB; rw [card_bitChunk, hcards r hr]
    obtain ⟨M, ⟨hME, hMB, hrk⟩, huniq⟩ :=
      existsUnique_matroid_of_isBase_exchange Set.finite_univ k ℬ
        ⟨(bitChunk n bits 0 : Set (Fin n)), bitChunk n bits 0,
          mem_matroidBasesOfBits_iff.mpr ⟨0, hm_pos, rfl⟩, rfl⟩
        (fun S ⟨B, hB, heq⟩ ↦
          ⟨heq ▸ Set.subset_univ _, heq ▸ by rw [Set.ncard_coe_finset, hℬ_card B hB]⟩)
        fun _ ⟨B₁, hB₁, h1eq⟩ _ ⟨B₂, hB₂, h2eq⟩ b₁ hb₁ ↦ by
          subst h1eq; subst h2eq
          obtain ⟨r₁, hr₁, rfl⟩ := mem_matroidBasesOfBits_iff.mp hB₁
          obtain ⟨r₂, hr₂, rfl⟩ := mem_matroidBasesOfBits_iff.mp hB₂
          have hb1 : b₁ ∈ bitChunk n bits r₁ := Finset.mem_coe.mp hb₁.1
          have h1 := mem_bitChunk.mp hb1
          have h2 : inChunkBool n bits r₂ b₁.val = false :=
            Bool.eq_false_iff.mpr fun hm ↦ hb₁.2 (Finset.mem_coe.mpr (mem_bitChunk.mpr hm))
          rcases hexch r₁ hr₁ r₂ hr₂ b₁.val b₁.isLt with hx | ⟨b₂, hb2lt, ⟨hb2r2, hb2r1⟩, hsw⟩
          · simp [h1, h2] at hx
          · refine ⟨⟨b₂, hb2lt⟩, ⟨Finset.mem_coe.mpr (mem_bitChunk.mpr hb2r2),
              fun hm ↦ by simp [mem_bitChunk.mp (Finset.mem_coe.mp hm)] at hb2r1⟩, ?_⟩
            refine ⟨insert ⟨b₂, hb2lt⟩ ((bitChunk n bits r₁).erase b₁),
              (hasSwapChunkBool_iff hb1 (b₂ := ⟨b₂, hb2lt⟩)).mp hsw, ?_⟩
            simp [Finset.coe_insert, Finset.coe_erase]
    refine ⟨hn, hbl, hmod, k, hk, hℬ_card, M, ⟨hME, fun B ↦ ?_, hrk⟩,
      fun M' ⟨hME', hMB', hrk'⟩ ↦ huniq M' ⟨hME', fun S ↦ ?_, hrk'⟩⟩
    · rw [hMB]; exact ⟨fun ⟨B', hB', heq⟩ ↦ (Finset.coe_injective heq) ▸ hB', fun hB ↦ ⟨B, hB, rfl⟩⟩
    · let Bf := (Set.toFinite S).toFinset
      have hBf : (Bf : Set (Fin n)) = S := (Set.toFinite S).coe_toFinset
      rw [← hBf, hMB']
      exact ⟨fun hB ↦ ⟨Bf, hB, rfl⟩, fun ⟨B', hB', heq⟩ ↦ (Finset.coe_injective heq) ▸ hB'⟩
  · rintro ⟨hn, hbl, hmod, k', hk', hcards, M, ⟨hME, hbases, hrk⟩, _⟩
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hbl (Nat.dvd_of_mod_eq_zero hmod)) hn
    have hk_eq : k = k' := by
      simpa [k, card_bitChunk] using
        (hcards (bitChunk n bits 0) (mem_matroidBasesOfBits_iff.mpr ⟨0, hm_pos, rfl⟩))
    simp only [isValidPositiveRankMatroidInput, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_true]
    refine ⟨⟨⟨⟨⟨hn, hbl⟩, hmod⟩, by change 0 < k; rw [hk_eq]; exact hk'⟩, fun r hr ↦ ?_⟩,
      fun r₁ hr₁ r₂ hr₂ b₁ hb1lt ↦ ?_⟩
    · rw [← card_bitChunk, hcards _ (mem_matroidBasesOfBits_iff.mpr ⟨r, hr, rfl⟩), ← hk_eq]
    · by_cases h1 : inChunkBool n bits r₁ b₁ = true
      · by_cases h2 : inChunkBool n bits r₂ b₁ = true
        · exact Or.inl (Or.inr h2)
        · right
          have hb1 : (⟨b₁, hb1lt⟩ : Fin n) ∈ bitChunk n bits r₁ := mem_bitChunk.mpr h1
          have hB1 : M.IsBase (bitChunk n bits r₁ : Set (Fin n)) :=
            (hbases _).mpr (mem_matroidBasesOfBits_iff.mpr ⟨r₁, hr₁, rfl⟩)
          have hB2 : M.IsBase (bitChunk n bits r₂ : Set (Fin n)) :=
            (hbases _).mpr (mem_matroidBasesOfBits_iff.mpr ⟨r₂, hr₂, rfl⟩)
          obtain ⟨b₂, hb₂, hins⟩ := hB1.exchange hB2
            ⟨Finset.mem_coe.mpr hb1, fun hm ↦ h2 (mem_bitChunk.mp (Finset.mem_coe.mp hm))⟩
          have hins' :
              insert b₂ ((bitChunk n bits r₁).erase ⟨b₁, hb1lt⟩) ∈ matroidBasesOfBits n bits :=
            (hbases _).mp (by simpa [Finset.coe_insert, Finset.coe_erase] using hins)
          exact ⟨b₂.val, b₂.isLt, ⟨mem_bitChunk.mp (Finset.mem_coe.mp hb₂.1),
            Bool.eq_false_iff.mpr fun hm ↦ hb₂.2 (Finset.mem_coe.mpr (mem_bitChunk.mpr hm))⟩,
            by simpa [hasSwapChunkBool, List.any_eq_true] using
              (hasSwapChunkBool_iff hb1).mpr hins'⟩
      · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr h1))

/-- Exact soundness and completeness of `thresholdPatternInputBool` on any valid input `p`. -/
theorem thresholdPatternInputBool_iff {p : ℕ × List Bool}
    (hv : isValidPositiveRankMatroidInput p.1 p.2 = true)
    {M : Matroid (Fin p.1)} (hME : M.E = Set.univ)
    (hbases : ∀ B : Finset (Fin p.1), M.IsBase (B : Set (Fin p.1)) ↔
      B ∈ matroidBasesOfBits p.1 p.2) :
    thresholdPatternInputBool p = true ↔
      M.IsShifted ∧ ∃ T : Finset (Fin p.1), M.IsIso (Matroid.lowerSchubertMatroid T) ∧
        let T' := FlaggedWeyl.reducedColoopShift T
        (blocks T').length ≤ 2 ∨
          ((blocks T').length = 3 ∧ (block1Card T' = 1 ∨ gap1Card T' = 1)) := by
  obtain ⟨hn, hbl, hmod, k, hk, hcards, _⟩ := (isValidPositiveRankMatroidInput_iff p.1 p.2).mp hv
  have _ : M.Finite := ⟨hME ▸ Set.finite_univ⟩
  let n := p.1; let bits := p.2; let m := bits.length / n
  have hsh_iff : isShiftedInputBool p = true ↔ M.IsShifted := by
    rw [bases_isShifted_iff hME hbases]
    simp only [isShiftedInputBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false']
    constructor
    · intro h B₁ hB₁ B₂ hB₂ b₁ hb₁ b₂ hb₂
      obtain ⟨r₁, hr₁, rfl⟩ := mem_matroidBasesOfBits_iff.mp hB₁
      obtain ⟨r₂, hr₂, rfl⟩ := mem_matroidBasesOfBits_iff.mp hB₂
      have hb1 := (Finset.mem_sdiff.mp hb₁).1; have hb2 := (Finset.mem_sdiff.mp hb₂).1
      rcases h r₁ hr₁ r₂ hr₂ b₁.val b₁.isLt with hx | hx
      · simp [mem_bitChunk.mp hb1,
          Bool.eq_false_iff.mpr (mem_bitChunk.not.mp (Finset.mem_sdiff.mp hb₁).2)] at hx
      · rcases hx b₂.val b₂.isLt with hy | hsw
        · simp [mem_bitChunk.mp hb2,
            Bool.eq_false_iff.mpr (mem_bitChunk.not.mp (Finset.mem_sdiff.mp hb₂).2)] at hy
        · exact hsw.imp (hasSwapChunkBool_iff hb1).mp (hasSwapChunkBool_iff hb2).mp
    · intro h r₁ hr₁ r₂ hr₂ b₁ hb1lt; by_cases h1 : inChunkBool n bits r₁ b₁ = true
      · by_cases h2 : inChunkBool n bits r₂ b₁ = true; · exact Or.inl (Or.inr h2)
        · refine Or.inr fun b₂ hb2lt ↦ ?_; by_cases h3 : inChunkBool n bits r₂ b₂ = true
          · by_cases h4 : inChunkBool n bits r₁ b₂ = true; · exact Or.inl (Or.inr h4)
            · have hb1 : (⟨b₁, hb1lt⟩ : Fin n) ∈ bitChunk n bits r₁ := mem_bitChunk.mpr h1
              have hb2 : (⟨b₂, hb2lt⟩ : Fin n) ∈ bitChunk n bits r₂ := mem_bitChunk.mpr h3
              exact Or.inr ((h _ (mem_matroidBasesOfBits_iff.mpr ⟨r₁, hr₁, rfl⟩)
                _ (mem_matroidBasesOfBits_iff.mpr ⟨r₂, hr₂, rfl⟩)
                ⟨b₁, hb1lt⟩ (Finset.mem_sdiff.mpr ⟨hb1, mem_bitChunk.not.mpr h2⟩)
                ⟨b₂, hb2lt⟩ (Finset.mem_sdiff.mpr ⟨hb2, mem_bitChunk.not.mpr h4⟩)).imp
                (hasSwapChunkBool_iff hb1).mpr (hasSwapChunkBool_iff hb2).mpr)
          · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr h3))
      · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr h1))
  by_cases hsh_b : isShiftedInputBool p = true
  · have hsh : M.IsShifted := hsh_iff.mp hsh_b
    have hvic_iff (i j : Fin n) : vicinalLeInputBool p i.val j.val = true ↔ M.VicinalLe i j := by
      rw [Matroid.vicinalLe_iff_exchange, hME]
      simp only [Set.mem_univ, true_and, vicinalLeInputBool, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false']
      constructor
      · intro h B hB hjB hiB
        let Bf := (Set.toFinite B).toFinset
        have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
        obtain ⟨r, hr, hr_eq⟩ := mem_matroidBasesOfBits_iff.mp ((hbases Bf).mp (hBf ▸ hB))
        have hjc : j ∈ bitChunk n bits r := hr_eq ▸ Finset.mem_coe.mp (hBf.symm ▸ hjB)
        have hic : inChunkBool n bits r i.val = false :=
          Bool.eq_false_iff.mpr (mem_bitChunk.not.mp fun hm ↦
            hiB (hBf ▸ Finset.mem_coe.mpr (hr_eq ▸ hm)))
        rcases h r hr with hx | hsw
        · simp [n, bits, mem_bitChunk.mp hjc, hic] at hx
        · have hins := (hbases (insert i ((bitChunk n bits r).erase j))).mpr
            ((hasSwapChunkBool_iff hjc).mp hsw)
          have hset : insert i (B \ {j}) =
              ((insert i ((bitChunk n bits r).erase j) : Finset (Fin n)) : Set (Fin n)) := by
            rw [← hBf, ← hr_eq, Finset.coe_insert, Finset.coe_erase]
          rwa [hset]
      · intro h r hr; by_cases hjc : inChunkBool n bits r j.val = true
        · by_cases hic : inChunkBool n bits r i.val = true; · exact Or.inl (Or.inr hic)
          · have hjc' : j ∈ bitChunk n bits r := mem_bitChunk.mpr hjc
            have hins : M.IsBase
                ((insert i ((bitChunk n bits r).erase j) : Finset (Fin n)) : Set (Fin n)) := by
              simpa [Finset.coe_insert, Finset.coe_erase] using h _
                ((hbases _).mpr (mem_matroidBasesOfBits_iff.mpr ⟨r, hr, rfl⟩))
                (Finset.mem_coe.mpr hjc') fun hm ↦ hic (mem_bitChunk.mp (Finset.mem_coe.mp hm))
            exact Or.inr ((hasSwapChunkBool_iff hjc').mpr ((hbases _).mp hins))
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hjc))
    let lt (x y : Fin n) : Bool := vicinalLtInputBool p x.val y.val
    have htot := (isVicinalTotal_iff_isShifted M).mpr hsh
    rw [Matroid.isVicinalTotal_iff] at htot
    have hl_irrefl (x : Fin n) : lt x x = false := by
      simp [lt, vicinalLtInputBool, (hvic_iff x x).mpr (VicinalLe.refl (hME ▸ Set.mem_univ _))]
    have hl_trans (x y z : Fin n) : lt x y = true → lt y z = true → lt x z = true := by
      simp only [lt, vicinalLtInputBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, hvic_iff]
      rintro ⟨hxy, h1⟩ ⟨hyz, h2⟩; refine ⟨hxy.trans hyz, ?_⟩
      by_cases hzx : M.VicinalLe z x
      · exact Or.inr ((h1.resolve_left (by simp [(hvic_iff y x).mpr (hyz.trans hzx)])).trans
          (h2.resolve_left (by simp [(hvic_iff z y).mpr (hzx.trans hxy)])))
      · exact Or.inl (Bool.eq_false_iff.mpr ((hvic_iff z x).not.mpr hzx))
    have hl_tot (x y : Fin n) (hxy : x ≠ y) : lt x y = true ∨ lt y x = true := by
      simp only [lt, vicinalLtInputBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, hvic_iff]
      rcases @htot x y (hME ▸ Set.mem_univ _) (hME ▸ Set.mem_univ _) with h1 | h2
      · by_cases h2 : M.VicinalLe y x
        · exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hxy)).imp
            (fun h ↦ ⟨h1, Or.inr h⟩) fun h ↦ ⟨h2, Or.inr h⟩
        · exact Or.inl ⟨h1, Or.inl (Bool.eq_false_iff.mpr ((hvic_iff y x).not.mpr h2))⟩
      · by_cases h1 : M.VicinalLe x y
        · exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hxy)).imp
            (fun h ↦ ⟨h1, Or.inr h⟩) fun h ↦ ⟨h2, Or.inr h⟩
        · exact Or.inr ⟨h2, Or.inl (Bool.eq_false_iff.mpr ((hvic_iff x y).not.mpr h1))⟩
    have hrk_eq (x : Fin n) :
        posOfInput p x.val = (Finset.univ.filter fun z : Fin n ↦ lt z x = true).card := by
      rw [posOfInput]
      exact length_filter_range_eq_card_fin (fun z ↦ vicinalLtInputBool p z x.val)
        (fun z : Fin n ↦ lt z x) fun _ _ ↦ rfl
    have hrk_lt (x : Fin n) : posOfInput p x.val < n := by
      rw [hrk_eq x]
      have hss : (Finset.univ.filter fun z : Fin n ↦ lt z x = true) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun heq ↦ by
          have hm : x ∈ Finset.univ.filter (fun z : Fin n ↦ lt z x = true) :=
            heq.symm ▸ Finset.mem_univ x
          have hfl := (Finset.mem_filter.mp hm).2
          rw [hl_irrefl] at hfl
          cases hfl
      simpa using Finset.card_lt_card hss
    have hrk_mono (x y : Fin n) (hxy : lt x y = true) :
        posOfInput p x.val < posOfInput p y.val := by
      rw [hrk_eq x, hrk_eq y]; refine Finset.card_lt_card ⟨fun z hz ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hl_trans z x y (Finset.mem_filter.mp hz).2 hxy⟩,
        Finset.not_subset.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, fun hm ↦ by
          have := (Finset.mem_filter.mp hm).2; rw [hl_irrefl] at this; cases this⟩⟩
    let φ_fn : Fin n → Fin n := fun x ↦ ⟨posOfInput p x.val, hrk_lt x⟩
    let φ : Equiv.Perm (Fin n) := Equiv.ofBijective φ_fn
      ((Fintype.bijective_iff_injective_and_card φ_fn).mpr ⟨fun x y heq ↦ by_contra fun hne ↦ by
        have : posOfInput p x.val = posOfInput p y.val := congrArg Fin.val heq
        rcases hl_tot x y hne with h | h <;> have := hrk_mono _ _ h <;> omega, rfl⟩)
    have hφ_val (x : Fin n) : (φ x).val = posOfInput p x.val := rfl
    have hφ_mono (i j : Fin n) (hij : i ≤ j) : M.VicinalLe (φ.symm i) (φ.symm j) := by
      by_contra hnot
      have hle : posOfInput p (φ.symm i).val ≤ posOfInput p (φ.symm j).val := by
        simpa [← hφ_val] using Fin.le_def.mp hij
      have hlt_yx : lt (φ.symm j) (φ.symm i) = true := by
        have hji := (@htot _ _ (hME ▸ Set.mem_univ _) (hME ▸ Set.mem_univ _)).resolve_left hnot
        simp [lt, vicinalLtInputBool, (hvic_iff _ _).mpr hji,
          Bool.eq_false_iff.mpr ((hvic_iff _ _).not.mpr hnot)]
      have := hrk_mono _ _ hlt_yx; omega
    obtain ⟨T, e, hiso_iff⟩ := exists_definingBasis_of_perm hME φ hφ_mono
    obtain ⟨r₀, hr₀, hr₀eq⟩ := mem_matroidBasesOfBits_iff.mp
      ((hbases _).mp ((hiso_iff (T.image φ.symm)).mp
        (by convert Finset.GaleLe.refl T using 1; ext x; simp)))
    have hphi_iff (r₁ : ℕ) (hr₁ : r₁ < m) (r₂ : ℕ) (hr₂ : r₂ < m) :
        phiGaleLeInputBool p r₁ r₂ = true ↔
          ((bitChunk n bits r₁).image φ).GaleLe ((bitChunk n bits r₂).image φ) := by
      have hc1 : ((bitChunk n bits r₁).image φ).card = k := by
        rw [Finset.card_image_of_injective _ φ.injective]
        exact hcards _ (mem_matroidBasesOfBits_iff.mpr ⟨r₁, hr₁, rfl⟩)
      have hc2 : ((bitChunk n bits r₂).image φ).card = k := by
        rw [Finset.card_image_of_injective _ φ.injective]
        exact hcards _ (mem_matroidBasesOfBits_iff.mpr ⟨r₂, hr₂, rfl⟩)
      rw [Finset.galeLe_iff_card_filter_ge]
      simp only [hc1, hc2, true_and, phiGaleLeInputBool, List.all_eq_true, List.mem_range,
        decide_eq_true_eq, Fin.forall_iff]
      refine forall₂_congr fun t ht ↦ ?_
      have hflt (r : ℕ) : ((List.range n).filter fun y ↦
          inChunkBool n bits r y && decide (t ≤ posOfInput p y)).length =
          (((bitChunk n bits r).image φ).filter ((⟨t, ht⟩ : Fin n) ≤ ·)).card := by
        rw [length_filter_range_eq_card_fin
          (fun y ↦ inChunkBool n bits r y && decide (t ≤ posOfInput p y))
          (fun y : Fin n ↦ inChunkBool n bits r y.val && decide (t ≤ posOfInput p y.val))
          (fun _ _ ↦ rfl)]
        refine Finset.card_bij (fun y _ ↦ φ y) (fun y hy ↦ ?_)
          (fun _ _ _ _ h ↦ φ.injective h) fun z hz ↦ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
            decide_eq_true_eq, Finset.mem_image, Fin.le_def, hφ_val] at hy ⊢
          exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
        · simp only [Finset.mem_filter, Finset.mem_image] at hz
          obtain ⟨⟨y, hyc, rfl⟩, hyz⟩ := hz
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hyc.2, by simpa [Fin.le_def, hφ_val] using hyz⟩⟩, rfl⟩
      rw [hflt r₁, hflt r₂]
    have hbest_iff (r : ℕ) (hr : r < m) :
        bestBasisIdxBool p r = true ↔ (bitChunk n bits r).image φ = T := by
      simp only [bestBasisIdxBool, List.all_eq_true, List.mem_range]
      refine ⟨fun h ↦ Finset.GaleLe.antisymm ((hiso_iff _).mpr ((hbases _).mpr
          (mem_matroidBasesOfBits_iff.mpr ⟨r, hr, rfl⟩))) ?_,
        fun heq r' hr' ↦ (hphi_iff r' hr' r hr).mpr (heq ▸ (hiso_iff _).mpr
          ((hbases _).mpr (mem_matroidBasesOfBits_iff.mpr ⟨r', hr', rfl⟩)))⟩
      have h0r := (hphi_iff r₀ hr₀ r hr).mp (h r₀ hr₀)
      have hr0_img : (bitChunk n bits r₀).image φ = T := by
        change (bitChunk p.1 p.2 r₀).image φ = T
        simp [hr₀eq, Finset.image_image]
      rwa [hr0_img] at h0r
    have hinDef (t : Fin n) : inDefiningBasisBool p t.val = true ↔ t ∈ T := by
      simp only [inDefiningBasisBool, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨fun ⟨r, hr, hbr, y, hy, hyc, hpy⟩ ↦ (hbest_iff r hr).mp hbr ▸
        (Fin.ext (by simpa [hφ_val] using hpy) : φ ⟨y, hy⟩ = t) ▸
        Finset.mem_image_of_mem φ (mem_bitChunk.mpr hyc), fun ht ↦ ?_⟩
      have hr0_img : (bitChunk p.1 p.2 r₀).image φ = T := by simp [hr₀eq, Finset.image_image]
      obtain ⟨y, hy, hyt⟩ := Finset.mem_image.mp (hr0_img.symm ▸ ht)
      exact ⟨r₀, hr₀, (hbest_iff r₀ hr₀).mpr hr0_img,
        y.val, y.isLt, mem_bitChunk.mp hy, by simpa [hφ_val] using congrArg Fin.val hyt⟩
    have hcol : coloopCountInput p = (FlaggedWeyl.initialPrefixFinset T).card := by
      rw [coloopCountInput, length_filter_range_eq_card_fin
        (fun t ↦ (List.range (t + 1)).all fun j ↦ inDefiningBasisBool p j)
        (fun t : Fin n ↦ (List.range (t.val + 1)).all fun j ↦ inDefiningBasisBool p j)
        fun _ _ ↦ rfl]
      congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true,
        List.mem_range, FlaggedWeyl.mem_initialPrefixFinset_iff]
      exact ⟨fun h j hj ↦ (hinDef j).mp (h j.val (by have := Fin.le_def.mp hj; omega)),
        fun h j hj ↦ (hinDef ⟨j, by omega⟩).mpr
          (h ⟨j, by omega⟩ (Fin.le_def.mpr (by dsimp; omega)))⟩
    have hred (i : ℕ) (hi : i < p.1 - (FlaggedWeyl.initialPrefixFinset T).card) :
        inReducedTBool p i = decide (⟨i, hi⟩ ∈ FlaggedWeyl.reducedColoopShift T) := by
      simp only [inReducedTBool, FlaggedWeyl.mem_reducedColoopShift_iff,
        FlaggedWeyl.reducedColumn_eq_sdiff_initialPrefixFinset, Finset.mem_sdiff,
        FlaggedWeyl.mem_initialPrefixFinset_iff_val_lt]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      have hle : ¬ i + (FlaggedWeyl.initialPrefixFinset T).card <
          (FlaggedWeyl.initialPrefixFinset T).card := by omega
      have hadd : (⟨i + coloopCountInput p, by omega⟩ : Fin n) =
          ⟨i + (FlaggedWeyl.initialPrefixFinset T).card, by omega⟩ := Fin.ext (by simp [hcol])
      rw [← hadd]
      exact ⟨fun h ↦ ⟨(hinDef _).mp h, hle⟩, fun h ↦ (hinDef _).mpr h.1⟩
    have hredC (i : ℕ) (hi : i < p.1 - (FlaggedWeyl.initialPrefixFinset T).card) :
        (!inReducedTBool p i) = decide (⟨i, hi⟩ ∈ Finset.univ \ FlaggedWeyl.reducedColoopShift T) :=
      by
        rw [hred i hi]
        by_cases hm : (⟨i, hi⟩ : Fin (p.1 - (FlaggedWeyl.initialPrefixFinset T).card)) ∈
          FlaggedWeyl.reducedColoopShift T <;> simp [hm]
    simp only [thresholdPatternInputBool, hsh_b, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, secondRunCardOneMem_apply, hcol,
      runCountMem_eq_length_blocks (FlaggedWeyl.reducedColoopShift T) (inReducedTBool p) hred,
      secondRunCardMem_eq_block1Card (FlaggedWeyl.reducedColoopShift T) (inReducedTBool p) hred,
      secondRunCardMem_eq_block1Card (Finset.univ \ FlaggedWeyl.reducedColoopShift T)
        (fun y ↦ !(inReducedTBool p y)) hredC,
      gap1Card_def, block1Card_def, ← gaps_eq_blocks_sdiff]
    exact ⟨fun hT ↦ ⟨hsh, T, ⟨e⟩, hT⟩, fun ⟨_, T₀, hiso₀, hT₀⟩ ↦
      ((lowerSchubertMatroid_isIso_iff_eq T T₀).mp ((IsIso.symm ⟨e⟩).trans hiso₀)) ▸ hT₀⟩
  · have hns : ¬ M.IsShifted := fun h ↦ hsh_b (hsh_iff.mpr h)
    simp [thresholdPatternInputBool, Bool.eq_false_iff.mpr hsh_b, hns]

private lemma isThreshold_iff_blockSpec_of_iso {α : Type*} {M : Matroid α}
    (hk : 0 < M.rank) {n : ℕ} {T : Finset (Fin n)}
    (hTiso : M.IsIso (Matroid.lowerSchubertMatroid T)) :
    M.IsThreshold ↔
      let T' := FlaggedWeyl.reducedColoopShift T
      (blocks T').length ≤ 2 ∨
        ((blocks T').length = 3 ∧ (block1Card T' = 1 ∨ gap1Card T' = 1)) := by
  have hMsh : M.IsShifted := (Matroid.isShifted_iff M).mpr ⟨n, T, hTiso⟩
  have hcol : (M ／ M.coloops).IsIso
      (Matroid.lowerSchubertMatroid (FlaggedWeyl.reducedColoopShift T)) := by
    have h1 : (M ／ M.coloops).IsIso
        (Matroid.lowerSchubertMatroid T ／ (Matroid.lowerSchubertMatroid T).coloops) :=
      hTiso.contract_coloops
    rw [Matroid.lowerSchubertMatroid_coloops_eq] at h1
    exact h1.trans ⟨Matroid.lowerSchubertMatroidContractColoopsIso T⟩
  rw [main_characterization_iff M hk hMsh hcol]
  let T' := FlaggedWeyl.reducedColoopShift T
  change ((blocks T').length ≤ 2 ∨ _) ↔
    ((blocks T').length ≤ 2 ∨
      ((blocks T').length = 3 ∧ (block1Card T' = 1 ∨ gap1Card T' = 1)))
  constructor
  · rintro (h2 | ⟨h3, hb, hb1 | ⟨hg, hg1⟩⟩)
    · exact Or.inl h2
    · refine Or.inr ⟨h3, Or.inl ?_⟩
      rw [block1Card_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
      exact hb1
    · refine Or.inr ⟨h3, Or.inr ?_⟩
      rw [gap1Card_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
      exact hg1
  · rintro (h2 | ⟨h3, hb1 | hg1⟩)
    · exact Or.inl h2
    · have hb : 1 < (blocks T').length := by omega
      refine Or.inr ⟨h3, hb, Or.inl ?_⟩
      rw [block1Card_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] at hb1
      exact hb1
    · have hb : 1 < (blocks T').length := by omega
      have hne' : T'.Nonempty := length_blocks_pos_iff.mp (by omega)
      have : NeZero (n - (FlaggedWeyl.initialPrefixFinset T).card) :=
        ⟨(Nat.zero_lt_of_lt hne'.choose.isLt).ne'⟩
      have h0' : (0 : Fin (n - (FlaggedWeyl.initialPrefixFinset T).card)) ∉ T' :=
        FlaggedWeyl.zero_notMem_reducedColoopShift T
      have hg : 1 < (gaps T').length := lt_length_gaps_of_zero_notMem h0' (by omega)
      refine Or.inr ⟨h3, hb, Or.inr ⟨hg, ?_⟩⟩
      rw [gap1Card_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg] at hg1
      exact hg1

/-- End-to-end threshold equivalence for `thresholdMatroidAlgo`. -/
theorem thresholdMatroidAlgo_eq_true_iff_isThreshold {n k : ℕ} (hk : 0 < k)
    (bases : List (Finset (Fin n))) (M : Matroid (Fin n)) (hME : M.E = Set.univ)
    (hbases : ∀ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ↔ B ∈ bases)
    (hcard : ∀ B ∈ bases, B.card = k) :
    (thresholdMatroidAlgo bases).1 = true ↔ M.IsThreshold := by
  have _ : M.Finite := ⟨hME ▸ Set.finite_univ⟩
  have hrk : 0 < M.rank := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    let Bf := (Set.toFinite B).toFinset
    have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
    have hB_in := (hbases Bf).mp (hBf ▸ hB)
    rw [← hB.ncard_eq_rank, ← hBf, Set.ncard_coe_finset, hcard Bf hB_in]; exact hk
  rw [thresholdMatroidAlgo_eq_true_iff bases M hME hbases hcard]
  exact ⟨fun ⟨_, _, hiso, hpat⟩ ↦ (isThreshold_iff_blockSpec_of_iso hrk hiso).mpr hpat,
    fun hth ↦ by
      have hsh : M.IsShifted := isShifted_of_isThreshold hth
      obtain ⟨m, Tm, ⟨e⟩⟩ := (Matroid.isShifted_iff M).mp hsh
      have hmn : m = n := by
        have hnc := e.ncard_image (Set.Subset.refl _)
        rw [Matroid.Iso.image_ground, Matroid.lowerSchubertMatroid_ground, hME, Set.ncard_univ,
          Set.ncard_univ, Nat.card_fin, Nat.card_fin] at hnc
        exact hnc
      subst hmn
      exact ⟨hsh, Tm, ⟨e⟩, (isThreshold_iff_blockSpec_of_iso hrk ⟨e⟩).mp hth⟩⟩

/-- End-to-end threshold equivalence for `thresholdPatternInputBool`. -/
theorem thresholdPatternInputBool_iff_isThreshold {p : ℕ × List Bool}
    (hv : isValidPositiveRankMatroidInput p.1 p.2 = true)
    {M : Matroid (Fin p.1)} (hME : M.E = Set.univ)
    (hbases : ∀ B : Finset (Fin p.1),
      M.IsBase (B : Set (Fin p.1)) ↔ B ∈ matroidBasesOfBits p.1 p.2) :
    thresholdPatternInputBool p = true ↔ M.IsThreshold := by
  obtain ⟨_, _, _, k, hk, hcards, _⟩ := (isValidPositiveRankMatroidInput_iff p.1 p.2).mp hv
  have _ : M.Finite := ⟨hME ▸ Set.finite_univ⟩
  have hrk : 0 < M.rank := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    let Bf := (Set.toFinite B).toFinset
    have hBf : (Bf : Set (Fin p.1)) = B := (Set.toFinite B).coe_toFinset
    have hB_in := (hbases Bf).mp (hBf ▸ hB)
    rw [← hB.ncard_eq_rank, ← hBf, Set.ncard_coe_finset, hcards Bf hB_in]; exact hk
  rw [thresholdPatternInputBool_iff hv hME hbases]
  exact ⟨fun ⟨_, _, hiso, hpat⟩ ↦ (isThreshold_iff_blockSpec_of_iso hrk hiso).mpr hpat,
    fun hth ↦ by
      have hsh : M.IsShifted := isShifted_of_isThreshold hth
      obtain ⟨m, Tm, ⟨e⟩⟩ := (Matroid.isShifted_iff M).mp hsh
      have hmn : m = p.1 := by
        have hnc := e.ncard_image (Set.Subset.refl _)
        rw [Matroid.Iso.image_ground, Matroid.lowerSchubertMatroid_ground, hME, Set.ncard_univ,
          Set.ncard_univ, Nat.card_fin, Nat.card_fin] at hnc
        exact hnc
      subst hmn
      exact ⟨hsh, Tm, ⟨e⟩, (isThreshold_iff_blockSpec_of_iso hrk ⟨e⟩).mp hth⟩⟩

/-- **Polynomial-time decidability of threshold matroids**: the
language of bit-packed matroids `(n, bits)` representing a threshold matroid on `Fin n` belongs to
`Computability.InP`. -/
theorem thresholdMatroidLanguage_inP :
    Computability.InP
      (Computability.encodeProdList Computability.unaryUnit (id : List Bool → List Bool))
      {p : ℕ × List Bool |
        0 < p.1 ∧ 0 < p.2.length ∧ p.2.length % p.1 = 0 ∧
          ∃ M : Matroid (Fin p.1),
            M.E = Set.univ ∧
            (∀ B : Finset (Fin p.1),
              M.IsBase (B : Set (Fin p.1)) ↔ B ∈ matroidBasesOfBits p.1 p.2) ∧
            M.IsThreshold} := by
  have heq :
      {p : ℕ × List Bool |
        0 < p.1 ∧ 0 < p.2.length ∧ p.2.length % p.1 = 0 ∧
          ∃ M : Matroid (Fin p.1),
            M.E = Set.univ ∧
            (∀ B : Finset (Fin p.1),
              M.IsBase (B : Set (Fin p.1)) ↔ B ∈ matroidBasesOfBits p.1 p.2) ∧
            M.IsThreshold} =
        {p : ℕ × List Bool |
          isValidPositiveRankMatroidInput p.1 p.2 = true ∧
            thresholdPatternInputBool p = true} := by
    ext p; constructor
    · rintro ⟨hn, hbl, hmod, M, hME, hbases, hth⟩
      have _ : M.Finite := ⟨hME ▸ Set.finite_univ⟩
      have hk : 0 < M.rank := hth.rank_pos
      have hcards : ∀ B ∈ matroidBasesOfBits p.1 p.2, B.card = M.rank := fun B hB ↦ by
        have hBs := (hbases B).mpr hB
        rw [← Set.ncard_coe_finset B, hBs.ncard_eq_rank]
      have hv : isValidPositiveRankMatroidInput p.1 p.2 = true :=
        (isValidPositiveRankMatroidInput_iff p.1 p.2).mpr
          ⟨hn, hbl, hmod, M.rank, hk, hcards, M, ⟨hME, hbases, rfl⟩,
            fun M' ⟨hME', hbases', _⟩ ↦ Matroid.ext_isBase (hME'.trans hME.symm) fun B _ ↦ by
              let Bf := (Set.toFinite B).toFinset
              have hBf : (Bf : Set (Fin p.1)) = B := (Set.toFinite B).coe_toFinset
              rw [← hBf, hbases' Bf, hbases Bf]⟩
      exact ⟨hv, (thresholdPatternInputBool_iff_isThreshold hv hME hbases).mpr hth⟩
    · rintro ⟨hv, hpat⟩
      obtain ⟨hn, hbl, hmod, _, _, _, M, ⟨hME, hbases, _⟩, _⟩ :=
        (isValidPositiveRankMatroidInput_iff p.1 p.2).mp hv
      exact ⟨hn, hbl, hmod, M, hME, hbases,
        (thresholdPatternInputBool_iff_isThreshold hv hME hbases).mp hpat⟩
  rw [heq]; exact thresholdPatternLanguage_inP

/-- Encodes a list of `Finset (Fin n)` bases as packed `n`-bit indicator chunks. -/
def bitsOfBases (n : ℕ) (bases : List (Finset (Fin n))) : List Bool :=
  bases.flatMap fun B ↦ (List.finRange n).map fun i ↦ decide (i ∈ B)

private lemma length_bitsOfBases (n : ℕ) (bases : List (Finset (Fin n))) :
    (bitsOfBases n bases).length = bases.length * n := by
  induction bases with
  | nil => simp [bitsOfBases]
  | cons B rest ih => simp [bitsOfBases, Nat.succ_mul, Nat.add_comm]

private lemma getD_bitsOfBases {n : ℕ} (bases : List (Finset (Fin n))) {r : ℕ}
    (hr : r < bases.length) (i : Fin n) :
    (bitsOfBases n bases).getD (r * n + i.val) false = decide (i ∈ bases[r]) := by
  induction bases generalizing r with
  | nil => simp at hr
  | cons B rest ih =>
    have hpre : ((List.finRange n).map fun j ↦ decide (j ∈ B)).length = n := by simp
    cases r with
    | zero =>
      simp only [bitsOfBases, List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simp
    | succ r =>
      simp only [bitsOfBases, List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hpre, Nat.succ_mul]; omega)]
      rw [hpre, show (r + 1) * n + i.val - n = r * n + i.val by rw [Nat.succ_mul]; omega]
      exact ih (Nat.succ_lt_succ_iff.mp hr)

/-- Round-trip decoding of `bitsOfBases` when `0 < n`. -/
theorem matroidBasesOfBits_bitsOfBases {n : ℕ} (hn : 0 < n) (bases : List (Finset (Fin n))) :
    matroidBasesOfBits n (bitsOfBases n bases) = bases := by
  have hdiv : (bitsOfBases n bases).length / n = bases.length := by
    rw [length_bitsOfBases, Nat.mul_div_cancel _ hn]
  refine List.ext_getElem (by simp [matroidBasesOfBits, hdiv]) fun r hr1 hr2 ↦ ?_
  simp only [matroidBasesOfBits, List.getElem_map, List.getElem_range]
  ext i
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [inChunkBool, getD_bitsOfBases bases hr2 i, decide_eq_true_eq]

private lemma lowerSchubertWitness {n : ℕ} (hn : 0 < n) (T : Finset (Fin n)) (hk : 0 < T.card) :
    let bases := (Finset.univ.filter fun B : Finset (Fin n) ↦ B.GaleLe T).toList
    let p : ℕ × List Bool := (n, bitsOfBases n bases)
    isValidPositiveRankMatroidInput p.1 p.2 = true ∧
      thresholdPatternInputBool p = isThresholdBlockSpec T := by
  intro bases p
  have hbases (B : Finset (Fin n)) :
      (Matroid.lowerSchubertMatroid T).IsBase (B : Set (Fin n)) ↔ B ∈ bases := by
    rw [Matroid.lowerSchubertMatroid_isBase_coe_iff, Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Finset.mem_univ _, h⟩, fun h ↦ h.2⟩
  have hne : bases ≠ [] := fun hemp ↦ by
    have := (hbases T).mp (Matroid.lowerSchubertMatroid_isBase_self T); simp [hemp] at this
  have hcard (B : Finset (Fin n)) (hB : B ∈ bases) : B.card = T.card := by
    have := (hbases B).mpr hB; rw [Matroid.lowerSchubertMatroid_isBase_coe_iff] at this
    exact this.card_eq
  have hv : isValidPositiveRankMatroidInput n (bitsOfBases n bases) = true := by
    rw [isValidPositiveRankMatroidInput_iff]
    have hdec := matroidBasesOfBits_bitsOfBases hn bases
    have hbl : 0 < (bitsOfBases n bases).length := by
      rw [length_bitsOfBases]; exact Nat.mul_pos (List.length_pos_iff_ne_nil.mpr hne) hn
    refine ⟨hn, hbl, by rw [length_bitsOfBases, Nat.mul_mod_left], T.card, hk,
      by simpa [hdec], Matroid.lowerSchubertMatroid T,
      ⟨Matroid.lowerSchubertMatroid_ground T, by simpa [hdec] using hbases,
        by simp [Matroid.lowerSchubertMatroid_rank]⟩,
      fun M' ⟨hME', hB', _⟩ ↦ Matroid.ext_isBase
        (by simp [hME', Matroid.lowerSchubertMatroid_ground]) fun B _ ↦ by
          let Bf := (Set.toFinite B).toFinset
          have hBf : (Bf : Set (Fin n)) = B := (Set.toFinite B).coe_toFinset
          rw [← hBf, hB', hdec, hbases]⟩
  refine ⟨hv, Bool.eq_iff_iff.mpr ?_⟩
  rw [thresholdPatternInputBool_iff hv (Matroid.lowerSchubertMatroid_ground T)
    (fun B ↦ (hbases B).trans (by rw [matroidBasesOfBits_bitsOfBases hn])),
    isThresholdBlockSpec_eq_true_iff]
  exact ⟨fun ⟨_, T₀, hiso, hT⟩ ↦ ((lowerSchubertMatroid_isIso_iff_eq T T₀).mp hiso) ▸ hT,
    fun hT ↦ ⟨Matroid.isShifted_lowerSchubertMatroid T, T, Matroid.isIso_refl _, hT⟩⟩

/-- Positive witness in `InP`: `{1, 3, 5}` on `Fin 6` is a valid threshold shifted matroid. -/
theorem thresholdPatternLanguage_pos_witness_246 :
    ∃ p : ℕ × List Bool, p.1 = 6 ∧ isValidPositiveRankMatroidInput p.1 p.2 = true ∧
      thresholdPatternInputBool p = true := by
  let T : Finset (Fin 6) := {1, 3, 5}
  obtain ⟨hv, hth⟩ := lowerSchubertWitness (by decide : 0 < 6) T (by decide)
  refine ⟨_, rfl, hv, hth.trans ?_⟩
  have hlen : (blocks (FlaggedWeyl.reducedColoopShift T)).length = 3 := by
    rw [length_blocks_reducedColoopShift_of_zero_notMem (by decide : (0 : Fin 6) ∉ T), blocks_def]
    decide
  have hb1 : block1Card (FlaggedWeyl.reducedColoopShift T) = 1 := by
    have hlt : 1 < (blocks (FlaggedWeyl.reducedColoopShift T)).length := by omega
    have hbT : blocks T = [{1}, {3}, {5}] := by rw [blocks_def]; decide
    have hltT : 1 < (blocks T).length := by rw [hbT]; decide
    rw [block1Card_def, show (blocks _).getD 1 ∅ = (blocks _)[1]'hlt by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt],
      card_getElem_blocks_reducedColoopShift_of_zero_notMem (by decide : (0 : Fin 6) ∉ T) hltT]
    simp [hbT]
  rw [isThresholdBlockSpec_eq_true_iff]
  exact Or.inr ⟨hlen, Or.inl hb1⟩

/-- Negative witness in `InP`: `{1, 3, 5, 7}` on `Fin 8` is a valid non-threshold shifted
matroid. -/
theorem thresholdPatternLanguage_neg_witness_2468 :
    ∃ p : ℕ × List Bool, p.1 = 8 ∧ isValidPositiveRankMatroidInput p.1 p.2 = true ∧
      thresholdPatternInputBool p = false := by
  let T : Finset (Fin 8) := {1, 3, 5, 7}
  obtain ⟨hv, hth⟩ := lowerSchubertWitness (by decide : 0 < 8) T (by decide)
  refine ⟨_, rfl, hv, hth.trans (Bool.eq_false_iff.mpr fun h ↦ ?_)⟩
  have hlen : (blocks (FlaggedWeyl.reducedColoopShift T)).length = 4 := by
    rw [length_blocks_reducedColoopShift_of_zero_notMem (by decide : (0 : Fin 8) ∉ T), blocks_def]
    decide
  rw [isThresholdBlockSpec_eq_true_iff] at h; omega

end Papers.arxiv_2408_07810
