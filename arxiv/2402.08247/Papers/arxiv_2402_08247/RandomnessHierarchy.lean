module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ang Li, "Introenumerability,
   Autoreducibility, and Randomness", arXiv:2402.08247 (v1), https://arxiv.org/abs/2402.08247v1,
   DOI: https://doi.org/10.1017/jsl.2023.95. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08247.Defs
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.RecursiveIn

import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
import Papers.arxiv_2402_08247.ArithmeticalHierarchy
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.Bitwise

/-!
# Weak $n$-Randomness Hierarchy and Left-C.E. / $\Delta^0_n$ Sequence Predicates

The implication hierarchy between $n$-randomness and weak $n$-randomness (Nies, *Computability
and Randomness*, Proposition 3.6.2, via uniform arithmetical measure-bound predicates and finite
intersections), nullity of the set of non-weakly-`n`-random sequences, together with left-c.e.,
relativized left-c.e., and $\Delta^0_n$ sequence predicates and non-weak-$2$-randomness of
$\Delta^0_2$ sequences for Ang Li, *Introenumerability, Autoreducibility, and Randomness*
(`arXiv:2402.08247v1`).

## Main declarations

- `IsNRandom.isWeaklyNRandom`, `IsWeaklyNRandom.isNRandom`, `IsNRandom.two_isWeaklyNRandom_two`,
  `IsNRandom.two_isMartinLofRandom`, `fairCoinMeasure_not_isWeaklyNRandom`: hierarchy between
  $n$-randomness and weak $n$-randomness, and measure-`1` typicality of weak $n$-randomness.
- `dyadicRatApprox`, `cantorRealVal`, `IsLeftCEIn`, `IsLeftCESeq`, `IsLeftCEJumpSeq`,
  `IsDeltaTwoSeq`, `IsDeltaThreeSeq`: rational approximations, Cantor real evaluation,
  relativized left-c.e. sequences, and $\Delta^0_2$/$\Delta^0_3$ sequences.
- `IsDeltaTwoSeq.not_isWeaklyNRandom_two`, `IsDeltaTwoSeq.not_isNRandom_two`: non-randomness of
  $\Delta^0_2$ sequences at level $2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08247v1`), Section 3
(lines 220–270).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08247

open Computability Encodable Denumerable TauCeti.ArithmeticalHierarchy
open PiNat (wordCylinder measurableSet_wordCylinder)
open MeasureTheory (measure_mono measure_ne_top prob_le_one tendsto_measure_iInter_atTop
  prob_compl_eq_one_sub)
open scoped ENNReal

/-! ### Helper combinators -/
section Helpers
variable {α β : Type*} [Primcodable α] [Primcodable β]
private abbrev pFst : Primrec (Prod.fst : α × β → α) := Primrec.fst
private abbrev pSnd : Primrec (Prod.snd : α × β → β) := Primrec.snd
private abbrev pEnc : Primrec (encode : α → ℕ) := Primrec.encode
private abbrev pGetD : Primrec₂ (Option.getD : Option α → α → α) := Primrec.option_getD
private abbrev pLen : Primrec (List.length : List α → ℕ) := Primrec.list_length
private abbrev pAdd : Primrec₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add
private abbrev pMul : Primrec₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul
private abbrev pPow : Primrec₂ (· ^ · : ℕ → ℕ → ℕ) := Primrec.nat_pow
private abbrev pSucc : Primrec Nat.succ := Primrec.succ
private abbrev pAnd : Primrec₂ (· && ·) := Primrec.and
private abbrev pEq [DecidableEq α] : Primrec₂ (fun a b : α ↦ decide (a = b)) := Primrec.eq.decide
private abbrev pLt : Primrec₂ (fun a b : ℕ ↦ decide (a < b)) := Primrec.nat_lt.decide
private abbrev cFst : Computable (Prod.fst : α × β → α) := Computable.fst
private abbrev cSnd : Computable (Prod.snd : α × β → β) := Computable.snd
private abbrev cUnp : Computable Nat.unpair := Primrec.unpair.to_comp
private abbrev cDec : Computable (decode : ℕ → Option α) := Primrec.decode.to_comp
private abbrev cGetD : Computable (fun p : Option α × α ↦ p.1.getD p.2) := pGetD.to_comp
private abbrev cLen : Computable (List.length : List α → ℕ) := pLen.to_comp
private abbrev cAdd : Computable₂ (· + · : ℕ → ℕ → ℕ) := pAdd.to_comp
private abbrev cMul : Computable₂ (· * · : ℕ → ℕ → ℕ) := pMul.to_comp
private abbrev cPow : Computable₂ (· ^ · : ℕ → ℕ → ℕ) := pPow.to_comp
private abbrev cSucc : Computable Nat.succ := pSucc.to_comp
private abbrev cAnd : Computable₂ (· && ·) := pAnd.to_comp
private abbrev cNot : Computable not := Primrec.not.to_comp
private abbrev cEq [DecidableEq α] : Computable₂ (fun a b : α ↦ decide (a = b)) :=
  Primrec.eq.decide.to_comp
private abbrev cLe : Computable₂ (fun a b : ℕ ↦ decide (a ≤ b)) := Primrec.nat_le.decide.to_comp
private abbrev cLt : Computable₂ (fun a b : ℕ ↦ decide (a < b)) := pLt.to_comp
private abbrev cIsSome : Computable (Option.isSome : Option α → Bool) :=
  Primrec.option_isSome.to_comp
end Helpers

private noncomputable abbrev inv2 : ℝ≥0∞ := 2⁻¹
private lemma two_pow_ne0 (k : ℕ) : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
private lemma two_pow_neT (k : ℕ) : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
private lemma inv2_pow_neT (k : ℕ) : inv2 ^ k ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
private lemma two_pow_mul_inv2_pow (k : ℕ) : ((2 ^ k : ℕ) : ℝ≥0∞) * inv2 ^ k = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.inv_pow,
    ENNReal.mul_inv_cancel (two_pow_ne0 k) (two_pow_neT k)]
private lemma mul_inv2_pow_mul_pow (a b c : ℕ) :
    ((a : ℝ≥0∞) * inv2 ^ b) * (2 : ℝ≥0∞) ^ (b + c) = ((a * 2 ^ c : ℕ) : ℝ≥0∞) := by
  rw [← ENNReal.inv_pow, pow_add, ← mul_assoc, mul_assoc (a : ℝ≥0∞),
    ENNReal.inv_mul_cancel (two_pow_ne0 b) (two_pow_neT b), mul_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

private lemma code_mem_iff_exists_evaln {α : Type*} [Primcodable α] {P : α → Prop}
    {c : Nat.Partrec.Code} (hc : c.eval = fun n ↦ (decode (α := α) n : Part α).bind fun a ↦
      Part.map encode (Part.assert (P a) fun _ ↦ Part.some ())) (x : α) :
    P x ↔ ∃ t : ℕ, (c.evaln t (encode x)).isSome = true := by
  have ha : (c.eval (encode x)).Dom ↔ P x := by
    have h0 := congr_fun hc (encode x)
    simp only [encodek, Part.coe_some, Part.bind_some] at h0; rw [h0]; simp [Part.assert]
  rw [← ha, Part.dom_iff_mem]
  exact ⟨fun ⟨y, hy⟩ ↦ let ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      ⟨t, Option.isSome_iff_exists.mpr ⟨y, ht⟩⟩,
    fun ⟨t, ht⟩ ↦ let ⟨y, hy⟩ := Option.isSome_iff_exists.mp ht
      ⟨y, Nat.Partrec.Code.evaln_sound hy⟩⟩

private lemma rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {R : α × β → Prop} (hR : REPred R) : REPred (fun a : α ↦ ∃ b : β, R (a, b)) := by
  have hS : IsSigma ∅ 1 (fun q : α × ℕ ↦ ∃ b ∈ decode (α := β) q.2, R (q.1, b)) := by
    rw [isSigma_one_empty_iff_rePred]
    refine (Partrec.bind (cDec.comp cSnd).ofOption
      (hR.comp ((cFst.comp cFst).pair cSnd)).to₂).dom_re.of_eq fun q ↦ ?_
    cases decode (α := β) q.2 <;> simp [Part.assert]
  exact (isSigma_one_empty_iff_rePred.mp hS.exists_nat).of_eq fun a ↦
    ⟨fun ⟨_, b, _, hb⟩ ↦ ⟨b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨encode b, b, encodek b, hb⟩⟩

private lemma rePred_of_computable {α : Type*} [Primcodable α] {p : α → Bool}
    (hp : Computable p) : REPred (fun a : α ↦ p a = true) :=
  (Computable.computablePred (hp.of_eq fun a ↦ by cases p a <;> rfl)).to_re

/-! ### Hierarchy of $n$-randomness and weak $n$-randomness -/

section RandomnessHierarchy

private lemma eq_zero_of_forall_le_inv2_pow {x : ℝ≥0∞} (h : ∀ m : ℕ, x ≤ inv2 ^ m) : x = 0 :=
  nonpos_iff_eq_zero.mp
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) h)

private noncomputable def dVal (num exp : ℕ) : ℝ≥0∞ := (num : ℝ≥0∞) * inv2 ^ exp
private def dLtB (num exp k N : ℕ) : Bool := decide (num * 2 ^ N < k * 2 ^ exp)
private lemma dVal_lt_mul_inv2_pow {num exp k N : ℕ} :
    dVal num exp < (k : ℝ≥0∞) * inv2 ^ N ↔ dLtB num exp k N = true := by
  simp only [dVal, dLtB, decide_eq_true_eq]
  rw [← ENNReal.mul_lt_mul_iff_left (mul_ne_zero (two_pow_ne0 exp) (two_pow_ne0 N))
      (ENNReal.mul_ne_top (two_pow_neT exp) (two_pow_neT N)),
    show ((num : ℝ≥0∞) * inv2 ^ exp) * ((2 : ℝ≥0∞) ^ exp * (2 : ℝ≥0∞) ^ N) =
      ((num * 2 ^ N : ℕ) : ℝ≥0∞) by rw [← pow_add]; exact mul_inv2_pow_mul_pow num exp N,
    show ((k : ℝ≥0∞) * inv2 ^ N) * ((2 : ℝ≥0∞) ^ exp * (2 : ℝ≥0∞) ^ N) =
      ((k * 2 ^ exp : ℕ) : ℝ≥0∞) by
      rw [mul_comm ((2 : ℝ≥0∞) ^ exp), ← pow_add]; exact mul_inv2_pow_mul_pow k N exp,
    Nat.cast_lt]

private lemma dVal_lt_iff_exists_not_lt {x : ℝ≥0∞} {a e : ℕ} (ha : 0 < a) :
    x < dVal a e ↔ ∃ j : ℕ, ¬ (dVal (a * 2 ^ (j + 1) - 1) (e + j + 1) < x) := by
  simp only [not_lt]
  have hstep : ∀ j : ℕ, dVal (a * 2 ^ (j + 1) - 1) (e + j + 1) + inv2 ^ (e + j + 1) = dVal a e :=
    fun j ↦ by
      have hsub : (((a * 2 ^ (j + 1) - 1 : ℕ) : ℝ≥0∞) + 1) = ((a * 2 ^ (j + 1) : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Nat.sub_add_cancel
          (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ha.ne' (pow_ne_zero _ two_ne_zero)))
      simp only [dVal]
      calc ((a * 2 ^ (j + 1) - 1 : ℕ) : ℝ≥0∞) * inv2 ^ (e + j + 1) + inv2 ^ (e + j + 1)
          = (((a * 2 ^ (j + 1) - 1 : ℕ) : ℝ≥0∞) + 1) * inv2 ^ (e + j + 1) := by ring
        _ = (a : ℝ≥0∞) * (((2 ^ (j + 1) : ℕ) : ℝ≥0∞) * inv2 ^ (j + 1)) * inv2 ^ e := by
            rw [hsub, Nat.cast_mul, show e + j + 1 = (j + 1) + e by omega, pow_add]; ring
        _ = _ := by rw [two_pow_mul_inv2_pow, mul_one]
  refine ⟨fun hlt ↦ ?_, fun ⟨j, hle⟩ ↦ hle.trans_lt ((ENNReal.lt_add_right
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (inv2_pow_neT _))
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))).trans_eq (hstep j))⟩
  have ht : Filter.Tendsto (fun j : ℕ ↦ inv2 ^ (e + j + 1)) Filter.atTop (nhds 0) :=
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := inv2) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat (e + 1))).congr fun j ↦ by
        dsimp only [Function.comp_apply]; congr 1; omega
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr (ne_of_gt
    (tsub_pos_of_lt hlt))))).exists
  have hlt1 : x + (dVal a e - x) < dVal (a * 2 ^ (j + 1) - 1) (e + j + 1) + (dVal a e - x) := by
    conv_lhs => rw [add_tsub_cancel_of_le hlt.le, ← hstep j]
    exact ENNReal.add_lt_add_left
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (inv2_pow_neT _)) hj
  exact ⟨j, (lt_of_add_lt_add_right hlt1).le⟩

private def finCylGtB (L : List (List Bool)) (num exp : ℕ) : Bool :=
  dLtB num exp (coveredWordsOfLength L (maxLenList L)).length (maxLenList L)

private lemma primrec_finCylGtB :
    Primrec (fun q : List (List Bool) × (ℕ × ℕ) ↦ finCylGtB q.1 q.2.1 q.2.2) :=
  have hm := primrec_maxLenList.comp (pFst (α := List (List Bool)) (β := ℕ × ℕ))
  (pLt.comp (pMul.comp (pFst.comp pFst) (pPow.comp (Primrec.const 2) (pSnd.comp pSnd)))
    (pMul.comp (pFst.comp pSnd) (pPow.comp (Primrec.const 2) (pSnd.comp pFst)))).comp
    (pSnd.pair ((pLen.comp (primrec_coveredWordsOfLength.comp pFst hm)).pair hm))

private lemma isSigma_zero_measure_gt_dyadic {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 0 F) :
    IsSigma ∅ 0 (fun p : α × (ℕ × ℕ) ↦ dVal p.2.1 p.2.2 < fairCoinMeasure (F p.1)) := by
  obtain ⟨len, R, hlen, hR, hmem⟩ := hF
  obtain ⟨Lfn, hL, hL_eq⟩ : ∃ Lfn : α → List (List Bool), Computable Lfn ∧
      ∀ a, Lfn a = (wordsOfLength (len a)).filterMap fun σ ↦ if R (a, σ) then some σ else none := by
    have hw : Computable (fun q : α × ℕ ↦ (wordsOfLength (len q.1))[q.2]?.getD []) :=
      cGetD.comp ((Primrec.list_getElem?.to_comp.comp
        (primrec_wordsOfLength.to_comp.comp (hlen.comp cFst)) cSnd).pair (Computable.const []))
    let step : α → ℕ × List (List Bool) → List (List Bool) := fun a p ↦
      if R (a, (wordsOfLength (len a))[p.1]?.getD []) then
        p.2 ++ [(wordsOfLength (len a))[p.1]?.getD []]
      else p.2
    have hstep : Computable₂ step :=
      (Computable.cond (hR.comp (cFst.pair (hw.comp (cFst.pair (cFst.comp cSnd)))))
        (Primrec.list_append.to_comp.comp (cSnd.comp cSnd)
          (Primrec.list_cons.to_comp.comp (hw.comp (cFst.pair (cFst.comp cSnd)))
            (Computable.const ([] : List (List Bool)))))
        (cSnd.comp cSnd)).of_eq fun r ↦ by
        dsimp only [Function.uncurry, step]
        cases R (r.1, (wordsOfLength (len r.1))[r.2.1]?.getD []) <;> rfl
    refine ⟨_, (Computable.nat_rec (cLen.comp (primrec_wordsOfLength.to_comp.comp hlen))
      (Computable.const ([] : List (List Bool))) hstep).of_eq fun a ↦ ?_, fun _ ↦ rfl⟩
    have htake : ∀ k ≤ (wordsOfLength (len a)).length,
        Nat.rec ([] : List (List Bool)) (fun i acc ↦ step a (i, acc)) k =
          ((wordsOfLength (len a)).take k).filterMap
            fun σ ↦ if R (a, σ) then some σ else none := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.take_succ_eq_append_getElem (by omega), List.filterMap_append,
          List.filterMap_cons, List.filterMap_nil, ← ih (by omega)]
        dsimp only [step]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        cases R (a, (wordsOfLength (len a))[k]'(by omega)) <;> simp
    simpa using htake (wordsOfLength (len a)).length le_rfl
  obtain ⟨finB, hfinB, hfinB_eq⟩ : ∃ finB : α × (ℕ × ℕ) → Bool, Computable finB ∧
      ∀ p, finB p = finCylGtB (Lfn p.1) p.2.1 p.2.2 :=
    ⟨_, primrec_finCylGtB.to_comp.comp ((hL.comp cFst).pair cSnd), fun _ ↦ rfl⟩
  refine isSigma_zero_iff.mpr ⟨finB, hfinB.computableIn, fun p ↦ ?_⟩
  have hFEq : F p.1 = ⋃ σ ∈ Lfn p.1, wordCylinder σ := by
    ext X; simp only [hmem p.1, hL_eq, Set.mem_iUnion, List.mem_filterMap,
      mem_wordsOfLength, exists_prop]
    refine ⟨fun hR' ↦ ⟨prefixWord X (len p.1),
        ⟨prefixWord X (len p.1), length_prefixWord X _, by simp [hR']⟩, by simp⟩,
      fun ⟨σ, ⟨τ, hl, hite⟩, hXσ⟩ ↦ ?_⟩
    split_ifs at hite with hRt; injection hite with hite; subst hite
    exact ((hl ▸ mem_wordCylinder_iff_prefixWord.mp hXσ).symm) ▸ hRt
  simp only [hfinB_eq, hFEq, fairCoinMeasure_biUnion_eq_coveredWordsOfLength_maxLenList, finCylGtB,
    dVal_lt_mul_inv2_pow]

private def allEvalnSome (c : Nat.Partrec.Code) (u : ℕ × ℕ) (L : List (List Bool)) : Bool :=
  L.all fun σ ↦ (c.evaln u.2 (Nat.pair u.1 (encode σ))).isSome

private lemma primrec_allEvalnSome (c : Nat.Partrec.Code) : Primrec₂ (allEvalnSome c) :=
  let h : PrimrecRel (fun (σ : List Bool) (u : ℕ × ℕ) ↦
      (c.evaln u.2 (Nat.pair u.1 (encode σ))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((pSnd.comp pSnd).pair (Primrec.const c)).pair
        (pEnc.comp (Primrec.pair (pFst.comp pSnd) (pEnc.comp pFst)))))) (Primrec.const true)
  (h.forall_mem_list.decide.comp pSnd pFst).of_eq fun ⟨u, L⟩ ↦
    Bool.eq_iff_iff.mpr (by simp [allEvalnSome, List.all_eq_true])

private lemma isSigma_one_measure_gt_dyadic {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} (hF : IsUniformLightfaceSigma0 1 F) :
    IsSigma ∅ 1 (fun p : α × (ℕ × ℕ) ↦ dVal p.2.1 p.2.2 < fairCoinMeasure (F p.1)) := by
  rw [isSigma_one_empty_iff_rePred]
  obtain ⟨W, hW, hFEq⟩ := hF; obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hW
  have hb : Primrec (fun q : (α × (ℕ × ℕ)) × (List (List Bool) × ℕ) ↦
      allEvalnSome c (encode q.1.1, q.2.2) q.2.1 && finCylGtB q.2.1 q.1.2.1 q.1.2.2) :=
    pAnd.comp ((primrec_allEvalnSome c).comp ((pEnc.comp (pFst.comp pFst)).pair (pSnd.comp pSnd))
      (pFst.comp pSnd)) (primrec_finCylGtB.comp ((pFst.comp pSnd).pair (pSnd.comp pFst)))
  have hre : REPred (fun q : (α × (ℕ × ℕ)) × (List (List Bool) × ℕ) ↦
      (∀ x ∈ q.2.1, (c.evaln q.2.2 (Nat.pair (encode q.1.1) (encode x))).isSome = true) ∧
        finCylGtB q.2.1 q.1.2.1 q.1.2.2 = true) :=
    (rePred_of_computable hb.to_comp).of_eq fun q ↦ by simp [allEvalnSome, List.all_eq_true]
  refine (rePred_exists hre).of_eq fun p ↦ ?_
  simp only [finCylGtB]; refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨⟨L, T⟩, hallL, hnum⟩
    have hsub : (⋃ σ ∈ L, wordCylinder σ) ⊆ F p.1 := fun X hX ↦ by
      rcases Set.mem_iUnion₂.mp hX with ⟨σ, hσL, hXσ⟩
      have his := hallL σ hσL; rw [← encode_prod_val] at his; rw [hFEq p.1]
      exact Set.mem_iUnion₂.mpr ⟨σ, (code_mem_iff_exists_evaln hc (p.1, σ)).mpr ⟨T, his⟩, hXσ⟩
    rw [← dVal_lt_mul_inv2_pow, ← fairCoinMeasure_biUnion_eq_coveredWordsOfLength_maxLenList]
      at hnum
    exact lt_of_lt_of_le hnum (measure_mono hsub)
  · let L : ℕ → List (List Bool) := fun s ↦ ((List.range (s + 1)).map
      fun m ↦ (decode (α := List Bool) (Nat.unpair m).1).getD []).filter
        fun σ ↦ (c.evaln s (encode (p.1, σ))).isSome
    have hLm : ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ → (⋃ σ ∈ L s₁, wordCylinder σ) ⊆ ⋃ σ ∈ L s₂, wordCylinder σ :=
      fun s₁ s₂ hle X hX ↦ by
        rcases Set.mem_iUnion₂.mp hX with ⟨σ, hσ, hXσ⟩
        simp only [L, List.mem_filter, List.mem_map, List.mem_range, Option.isSome_iff_exists] at hσ
        rcases hσ with ⟨⟨m, hm, rfl⟩, y, hy⟩
        exact Set.mem_iUnion₂.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m, List.mem_range.mpr
          (by omega), rfl⟩, Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono hle hy⟩⟩,
          hXσ⟩
    have hFEq' : F p.1 = ⋃ s : ℕ, ⋃ σ ∈ L s, wordCylinder σ := by
      ext X; rw [hFEq p.1]; simp only [Set.mem_iUnion, exists_prop, code_mem_iff_exists_evaln hc]
      refine ⟨fun ⟨σ, ⟨t, ht⟩, hXσ⟩ ↦ ⟨max (Nat.pair (encode σ) 0) t, σ, ?_, hXσ⟩,
        fun ⟨s, σ, hσ, hXσ⟩ ↦ ?_⟩
      · simp only [L, List.mem_filter, List.mem_map, List.mem_range]
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ht
        refine ⟨⟨Nat.pair (encode σ) 0, by omega, by simp [Nat.unpair_pair, encodek]⟩,
          Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono (le_max_right _ _) hy⟩⟩
      · simp only [L, List.mem_filter] at hσ; exact ⟨σ, ⟨s, hσ.2⟩, hXσ⟩
    rw [hFEq', Monotone.measure_iUnion hLm] at hlt; obtain ⟨s, hs⟩ := lt_iSup_iff.mp hlt
    rw [fairCoinMeasure_biUnion_eq_coveredWordsOfLength_maxLenList, dVal_lt_mul_inv2_pow] at hs
    refine ⟨(L s, s), ⟨fun σ hσ ↦ ?_, hs⟩⟩
    exact (List.mem_filter.mp hσ).2

private def maxListNat : List ℕ → ℕ | [] => 0 | x :: xs => max x (maxListNat xs)

private lemma primrec_maxListNat : Primrec maxListNat :=
  (Primrec.list_rec Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (pFst.comp pSnd) (pSnd.comp (pSnd.comp pSnd))).to₂).of_eq fun l ↦ by
    induction l with | nil => rfl | cons x xs ih => dsimp only; exact congrArg (max x) ih

private lemma le_maxListNat {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ maxListNat l := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    exacts [Nat.le_max_left _ _, (ih h).trans (Nat.le_max_right _ _)]

private lemma primrec_all_id : Primrec (fun l : List Bool ↦ l.all id) :=
  ((PrimrecRel.forall_mem_list (Primrec.eq (α := Bool))).decide.comp Primrec.id
    (Primrec.const true)).of_eq fun l ↦ Bool.eq_iff_iff.mpr (by simp [List.all_eq_true])

private lemma computable_range_map {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → ℕ → β} (hf : Computable (fun p : α × ℕ ↦ f p.1 p.2)) :
    Computable (fun p : α × ℕ ↦ (List.range p.2).map (f p.1)) := by
  have hstep : Computable (fun q : (α × ℕ) × (ℕ × List β) ↦ q.2.2 ++ [f q.1.1 q.2.1]) :=
    Primrec.list_append.to_comp.comp (cSnd.comp cSnd) (Primrec.list_cons.to_comp.comp
      (hf.comp ((cFst.comp cFst).pair (cFst.comp cSnd))) (Computable.const ([] : List β)))
  refine (Computable.nat_rec cSnd (Computable.const ([] : List β)) hstep.to₂).of_eq fun ⟨a, n⟩ ↦ ?_
  induction n with | zero => simp [Nat.rec_zero] | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton] at ih ⊢
    exact congrArg (· ++ [f a n]) ih

private lemma finInter_range_zero {α : Type*} [Primcodable α]
    {V : α × ℕ → Set (ℕ → Bool)} (hV : IsUniformLightfaceSigma0 0 V) :
    IsUniformLightfaceSigma0 0 (fun q : α × ℕ ↦ ⋂ i ∈ Finset.range (q.2 + 1), V (q.1, i)) := by
  obtain ⟨len, R, hlen, hR, hmem⟩ := hV
  obtain ⟨lenFn, hlen', hlen_eq⟩ : ∃ lenFn : α × ℕ → ℕ, Computable lenFn ∧
      ∀ q, lenFn q = maxListNat ((List.range (q.2 + 1)).map fun i ↦ len (q.1, i)) :=
    ⟨_, primrec_maxListNat.to_comp.comp
      ((computable_range_map (f := fun a i ↦ len (a, i)) hlen).comp (cFst.pair (cSucc.comp cSnd))),
      fun _ ↦ rfl⟩
  obtain ⟨allFn, hallEnd, hall_eq⟩ : ∃ allFn : (α × ℕ) × List Bool → Bool, Computable allFn ∧
      ∀ p, allFn p = ((List.range (p.1.2 + 1)).map fun i ↦
        R ((p.1.1, i), p.2.take (len (p.1.1, i)))).all id := by
    have hitem : Computable (fun r : ((α × ℕ) × List Bool) × ℕ ↦
        R ((r.1.1.1, r.2), r.1.2.take (len (r.1.1.1, r.2)))) :=
      hR.comp (((cFst.comp (cFst.comp cFst)).pair cSnd).pair (Primrec.list_take.to_comp.comp
        (hlen.comp ((cFst.comp (cFst.comp cFst)).pair cSnd)) (cSnd.comp cFst)))
    exact ⟨_, primrec_all_id.to_comp.comp
      ((computable_range_map (f := fun p i ↦ R ((p.1.1, i), p.2.take (len (p.1.1, i)))) hitem).comp
        (Computable.id.pair (cSucc.comp (cSnd.comp cFst)))), fun _ ↦ rfl⟩
  refine ⟨lenFn, allFn, hlen', hallEnd, fun q X ↦ ?_⟩
  simp only [hall_eq, hlen_eq, List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, id_eq, Set.mem_iInter, Finset.mem_range]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  have hle : len (q.1, i) ≤
      maxListNat ((List.range (q.2 + 1)).map fun j ↦ len (q.1, j)) :=
    le_maxListNat (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  rw [hmem (q.1, i) X, take_prefixWord X hle]

private lemma finInter_range_one {α : Type*} [Primcodable α]
    {V : α × ℕ → Set (ℕ → Bool)} (hV : IsUniformLightfaceSigma0 1 V) :
    IsUniformLightfaceSigma0 1 (fun q : α × ℕ ↦ ⋂ i ∈ Finset.range (q.2 + 1), V (q.1, i)) := by
  obtain ⟨W, hW, hVEq⟩ := hV; obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hW
  let fitem : ℕ × (((ℕ × List Bool) × List (List Bool)) × ℕ) → Bool := fun q ↦
    (c.evaln q.2.2 (Nat.pair (Nat.pair q.2.1.1.1 q.1) (encode (q.2.1.2[q.1]?.getD [])))).isSome &&
      decide (q.2.1.2[q.1]?.getD [] <+: q.2.1.1.2)
  have hfitem : Primrec fitem :=
    have hwi : Primrec (fun q : ℕ × (((ℕ × List Bool) × List (List Bool)) × ℕ) ↦
        q.2.1.2[q.1]?.getD []) :=
      pGetD.comp (Primrec.list_getElem?.comp (pSnd.comp (pFst.comp pSnd)) pFst) (Primrec.const [])
    pAnd.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((pSnd.comp pSnd).pair (Primrec.const c)).pair (pEnc.comp (Primrec.pair
      (pEnc.comp (Primrec.pair (pFst.comp (pFst.comp (pFst.comp pSnd))) pFst)) (pEnc.comp hwi))))))
      (List.primrecRel_isPrefix.decide.comp hwi (pSnd.comp (pFst.comp (pFst.comp pSnd))))
  let allItem : ℕ → ((ℕ × List Bool) × List (List Bool)) × ℕ → Bool :=
    fun n u ↦ (List.range n).all fun i ↦ fitem (i, u)
  let hitem : PrimrecRel (fun (i : ℕ) (u : ((ℕ × List Bool) × List (List Bool)) × ℕ) ↦
      fitem (i, u) = true) :=
    Primrec.eq.comp hfitem (Primrec.const true)
  have hallItem : Primrec₂ allItem :=
    (hitem.forall_mem_list.decide.comp (Primrec.list_range.comp pFst) pSnd).to₂.of_eq fun n u ↦
      Bool.eq_iff_iff.mpr (by simp [allItem, List.all_eq_true])
  have hfbool : Primrec (fun r : ((α × ℕ) × List Bool) × (List (List Bool) × ℕ) ↦
      decide (r.2.1.length = r.1.1.2 + 1) &&
        allItem (r.1.1.2 + 1) (((encode r.1.1.1, r.1.2), r.2.1), r.2.2)) :=
    pAnd.comp (pEq.comp (pLen.comp (pFst.comp pSnd)) (pSucc.comp (pSnd.comp (pFst.comp pFst))))
      (hallItem.comp (pSucc.comp (pSnd.comp (pFst.comp pFst))) ((((pEnc.comp (pFst.comp (pFst.comp
        pFst))).pair (pSnd.comp pFst)).pair (pFst.comp pSnd)).pair (pSnd.comp pSnd)))
  have hpre : REPred (fun r : ((α × ℕ) × List Bool) × (List (List Bool) × ℕ) ↦
      r.2.1.length = r.1.1.2 + 1 ∧ ∀ i < r.1.1.2 + 1,
        (c.evaln r.2.2 (encode ((r.1.1.1, i), r.2.1[i]?.getD []))).isSome = true ∧
          r.2.1[i]?.getD [] <+: r.1.2) :=
    (rePred_of_computable hfbool.to_comp).of_eq fun r ↦ by
      have hencNat : ∀ i : ℕ, encode i = i := fun _ ↦ rfl
      simp [allItem, fitem, List.all_eq_true, List.mem_range, encode_prod_val, hencNat]
  refine ⟨{r : (α × ℕ) × List Bool | ∃ w : List (List Bool) × ℕ, w.1.length = r.1.2 + 1 ∧
      ∀ i < r.1.2 + 1, (c.evaln w.2 (encode ((r.1.1, i), w.1[i]?.getD []))).isSome = true ∧
        w.1[i]?.getD [] <+: r.2}, rePred_exists hpre, fun q ↦ ?_⟩
  ext X; simp only [Set.mem_iInter, Finset.mem_range, hVEq, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_prop, code_mem_iff_exists_evaln hc]
  refine ⟨fun hall ↦ ?_, fun ⟨τ, ⟨⟨l, T⟩, hlen, hall⟩, hXτ⟩ i hi ↦ ?_⟩
  · choose σ hT hXσ using fun i (hi : i < q.2 + 1) ↦ hall i hi
    choose T hTev using fun i (hi : i < q.2 + 1) ↦ hT i hi
    let l := (List.range (q.2 + 1)).map fun i ↦ if hi : i < q.2 + 1 then σ i hi else []
    have hlg : ∀ i (hi : i < q.2 + 1), l[i]'(by simp [l]; omega) = σ i hi := fun i hi ↦ by
      simp only [l, List.getElem_map, List.getElem_range, dite_eq_left hi]
    let Tm := (Finset.range (q.2 + 1)).sup fun i ↦ if hi : i < q.2 + 1 then T i hi else 0
    refine ⟨prefixWord X (maxLenList l), ⟨(l, Tm), by simp [l], fun i hi ↦ ?_⟩, by simp⟩
    have hltl : i < l.length := by simp [l]; omega
    rw [List.getElem?_eq_getElem hltl, hlg i hi, Option.getD_some]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hTev i hi); have hTl : T i hi ≤ Tm := by
      have hs := Finset.le_sup (f := fun j ↦ if hj : j < q.2 + 1 then T j hj else 0)
        (Finset.mem_range.mpr hi); rwa [dite_eq_left hi] at hs
    refine ⟨Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono hTl hy⟩, ?_⟩
    rw [← mem_wordCylinder_iff_prefixWord.mp (hXσ i hi)]; exact List.prefix_iff_eq_take.mpr
      (by rw [length_prefixWord]; exact (take_prefixWord X
        (length_le_maxLenList (hlg i hi ▸ List.getElem_mem hltl))).symm)
  · obtain ⟨hev, hpre⟩ := hall i hi; have hltl : i < l.length := by dsimp only at hlen; omega
    rw [List.getElem?_eq_getElem hltl, Option.getD_some] at hev hpre
    have hsp : l[i] <+: prefixWord X τ.length := by
      rw [mem_wordCylinder_iff_prefixWord.mp hXτ]; exact hpre
    exact ⟨l[i], ⟨T, hev⟩, mem_wordCylinder_iff_prefixWord.mpr
      ((take_prefixWord X (by simpa using List.IsPrefix.length_le hsp)).symm.trans
        (List.prefix_iff_eq_take.mp hsp).symm)⟩

private lemma finInter_range_succ_succ {m : ℕ} {α : Type*} [Primcodable α]
    {V : α × ℕ → Set (ℕ → Bool)} (hV : IsUniformLightfaceSigma0 (m + 2) V) :
    IsUniformLightfaceSigma0 (m + 2)
      (fun q : α × ℕ ↦ ⋂ i ∈ Finset.range (q.2 + 1), V (q.1, i)) := by
  obtain ⟨G, hG, hVEq⟩ := hV; let Hinner : ((α × ℕ) × ℕ) × ℕ → Set (ℕ → Bool) := fun r ↦
    match decode (α := List ℕ) r.1.2 with
    | some f => if f.length = r.1.1.2 + 1 then
        (G ((r.1.1.1, min r.2 r.1.1.2), f[min r.2 r.1.1.2]?.getD 0))ᶜ else Set.univ
    | none => Set.univ
  have hHinner : IsUniformLightfaceSigma0 (m + 1) Hinner := by
    have hd : Computable (fun r : ((α × ℕ) × ℕ) × ℕ ↦ decode (α := List ℕ) r.1.2) :=
      cDec.comp (cSnd.comp cFst)
    have hidx : Computable (fun r : ((α × ℕ) × ℕ) × ℕ ↦ min r.2 r.1.1.2) :=
      Primrec.nat_min.to_comp.comp cSnd (cSnd.comp (cFst.comp cFst))
    have hG' := hG.preimage (((cFst.comp (cFst.comp cFst)).pair hidx).pair (cGetD.comp
      ((Primrec.list_getElem?.to_comp.comp
        (cGetD.comp (hd.pair (Computable.const ([] : List ℕ)))) hidx).pair (Computable.const 0))))
    let R₂ : (ℕ × ℕ) × ℕ → Bool := fun q ↦ match decode (α := List ℕ) q.1.2 with
      | some f => !(decide (f.length = q.1.1 + 1)) | none => true
    have hd₀ : Computable (fun q : (ℕ × ℕ) × ℕ ↦ decode (α := List ℕ) q.1.2) :=
      cDec.comp (cSnd.comp cFst)
    have hR₂ : Computable R₂ := (cNot.comp (cAnd.comp (cIsSome.comp hd₀)
      (cEq.comp ((cLen (α := ℕ)).comp (cGetD.comp (hd₀.pair (Computable.const ([] : List ℕ)))))
        (cSucc.comp (cFst.comp cFst))))).of_eq fun q ↦ by
      dsimp only [R₂]; cases decode (α := List ℕ) q.1.2 <;> simp
    let proj : (((α × ℕ) × ℕ) × ℕ) × List Bool → (ℕ × ℕ) × ℕ :=
      fun t ↦ ((t.1.1.1.2, t.1.1.2), t.1.2)
    have hB₂ : IsUniformLightfaceSigma0 0
        (fun r : ((α × ℕ) × ℕ) × ℕ ↦ {_X | R₂ (proj (r, [])) = true}) :=
      ⟨fun _ ↦ 0, fun t ↦ R₂ (proj t), Computable.const 0, hR₂.comp
        (((cSnd.comp (cFst.comp (cFst.comp cFst))).pair (cSnd.comp (cFst.comp cFst))).pair
          (cSnd.comp cFst)), fun _ _ ↦ by simp [prefixWord_zero]⟩
    refine (hG'.union (hB₂.of_le (Nat.zero_le _))).of_eq fun r ↦ ?_
    ext X; simp only [Hinner, proj, R₂, Set.mem_union]
    cases decode (α := List ℕ) r.1.2 with | none => simp | some f =>
      simp only; by_cases h1 : f.length = r.1.1.2 + 1 <;> simp [h1]
  refine ⟨fun p : (α × ℕ) × ℕ ↦ ⋂ j : ℕ, (Hinner (p, j))ᶜ,
    hHinner.iUnion_nat_pos.of_eq fun _ ↦ by ext X; simp, fun q ↦ ?_⟩
  ext X; simp only [Set.mem_iInter, Finset.mem_range, hVEq, Set.mem_iUnion, Set.mem_compl_iff,
    Hinner]
  refine ⟨fun hall ↦ ?_, fun ⟨idx, hidx⟩ i hi ↦ ?_⟩
  · choose g hg using hall
    let f : List ℕ := (List.range (q.2 + 1)).map fun i ↦ if hi : i < q.2 + 1 then g i hi else 0
    refine ⟨encode f, fun j ↦ ?_⟩
    have hm : min j q.2 < q.2 + 1 := Nat.lt_succ_of_le (Nat.min_le_right j q.2)
    simp only [encodek, show f.length = q.2 + 1 by simp [f], ↓reduceIte]
    rw [show f[min j q.2]?.getD 0 = g (min j q.2) hm by simp [f, Nat.lt_succ_iff.mp hm]]
    exact fun hmem ↦ hmem (hg (min j q.2) hm)
  · have h1 := hidx i; cases hd : decode (α := List ℕ) idx with
    | none => simp only [hd] at h1; exact False.elim (h1 (Set.mem_univ X))
    | some f =>
      simp only [hd] at h1
      by_cases hl : f.length = q.2 + 1
      · simp only [hl, Nat.min_eq_left (Nat.lt_succ_iff.mp hi), ↓reduceIte] at h1
        exact ⟨f[i]?.getD 0, Classical.not_not.mp h1⟩
      · simp only [hl, ↓reduceIte] at h1; exact False.elim (h1 (Set.mem_univ X))

private lemma isUniformLightfaceSigma0_finInter_range :
    ∀ {n : ℕ} {α : Type*} [Primcodable α] {V : α × ℕ → Set (ℕ → Bool)},
      IsUniformLightfaceSigma0 n V →
        IsUniformLightfaceSigma0 n (fun q : α × ℕ ↦ ⋂ i ∈ Finset.range (q.2 + 1), V (q.1, i))
  | 0, _, _, _, hV => finInter_range_zero hV
  | 1, _, _, _, hV => finInter_range_one hV
  | _ + 2, _, _, _, hV => finInter_range_succ_succ hV

private lemma isSigma_succ_succ_measure_gt_dyadic.{u} {n : ℕ}
    (ih : ∀ {β : Type u} [Primcodable β] {G : β → Set (ℕ → Bool)},
      IsUniformLightfaceSigma0 (n + 1) G → IsSigma ∅ (n + 1)
        (fun q : β × (ℕ × ℕ) ↦ dVal q.2.1 q.2.2 < fairCoinMeasure (G q.1)))
    {α : Type u} [Primcodable α] {F : α → Set (ℕ → Bool)}
    (hF : IsUniformLightfaceSigma0 (n + 2) F) :
    IsSigma ∅ (n + 2) (fun p : α × (ℕ × ℕ) ↦ dVal p.2.1 p.2.2 < fairCoinMeasure (F p.1)) := by
  obtain ⟨G, hG, hFEq⟩ := hF
  let H : α × ℕ → Set (ℕ → Bool) := fun q ↦ ⋂ i ∈ Finset.range (q.2 + 1), (G (q.1, i))ᶜ
  have hH : IsUniformLightfaceSigma0 (n + 1) H := isUniformLightfaceSigma0_finInter_range hG
  have hHEq : ∀ (a : α) (N : ℕ), (H (a, N))ᶜ = ⋃ i ∈ Finset.range (N + 1), G (a, i) := fun a N ↦ by
    ext X; simp [H]
  have hUm : ∀ a : α, Monotone (fun N : ℕ ↦ (H (a, N))ᶜ) := fun a _ _ hle X hX ↦ by
    dsimp only at hX ⊢; rw [hHEq] at hX ⊢; rcases Set.mem_iUnion₂.mp hX with ⟨i, hi, hXi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_succ hle)), hXi⟩
  have hFEq' : ∀ a : α, F a = ⋃ N : ℕ, (H (a, N))ᶜ := fun a ↦ by
    ext X; rw [hFEq a]; simp only [Set.mem_iUnion, hHEq, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨i, h⟩ ↦ ⟨i, i, Nat.lt_succ_self i, h⟩, fun ⟨_, i, _, h⟩ ↦ ⟨i, h⟩⟩
  let f : ((α × (ℕ × ℕ)) × ℕ) × ℕ → (α × ℕ) × (ℕ × ℕ) := fun r ↦ ((r.1.1.1, r.1.2),
    ((2 ^ r.1.1.2.2 - r.1.1.2.1) * 2 ^ (r.2 + 1) - 1, r.1.1.2.2 + r.2 + 1))
  have hf : Computable f := by
    have hn := cFst.comp (cSnd.comp (cFst.comp (cFst (α := (α × (ℕ × ℕ)) × ℕ) (β := ℕ))))
    have he := cSnd.comp (cSnd.comp (cFst.comp (cFst (α := (α × (ℕ × ℕ)) × ℕ) (β := ℕ))))
    exact ((cFst.comp (cFst.comp cFst)).pair (cSnd.comp cFst)).pair
      ((Primrec.nat_sub.to_comp.comp (cMul.comp (Primrec.nat_sub.to_comp.comp
        (cPow.comp (Computable.const 2) he) hn) (cPow.comp (Computable.const 2) (cSucc.comp cSnd)))
        (Computable.const 1)).pair (cAdd.comp (cAdd.comp he cSnd) (Computable.const 1)))
  have hQpos := (isPi_not_iff.mpr ((@ih (α × ℕ) _ H hH).preimage hf.computableIn)).sigma_succ
  have hQlt : IsSigma ∅ (n + 2) (fun q : ((α × (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.1.2.1 < 2 ^ q.1.1.2.2) :=
    IsSigma.of_le (isSigma_zero_iff.mpr ⟨_, (cLt.comp (cFst.comp (cSnd.comp (cFst.comp cFst)))
      (cPow.comp (Computable.const 2) (cSnd.comp (cSnd.comp (cFst.comp cFst))))).computableIn,
      fun _ ↦ by simp⟩) (Nat.zero_le _)
  have hEqN : n + 1 + 1 = n + 2 := by omega
  refine IsSigma.of_eq (q := fun p : α × (ℕ × ℕ) ↦ dVal p.2.1 p.2.2 < fairCoinMeasure (F p.1))
    (hEqN ▸ (IsSigma.and hQlt hQpos).exists_nat.exists_nat) fun p ↦ ?_
  rw [hFEq' p.1, (hUm p.1).measure_iUnion, lt_iSup_iff]; refine exists_congr fun N ↦ ?_
  rw [prob_compl_eq_one_sub (hH.measurableSet (p.1, N))]
  have hHle : fairCoinMeasure (H (p.1, N)) ≤ 1 := prob_le_one
  have hHne : fairCoinMeasure (H (p.1, N)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hHle
  by_cases hlt1 : p.2.1 < 2 ^ p.2.2
  · have hdtop : dVal p.2.1 p.2.2 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (inv2_pow_neT _)
    have h1sub : (1 : ℝ≥0∞) - dVal p.2.1 p.2.2 = dVal (2 ^ p.2.2 - p.2.1) p.2.2 := by
      apply ENNReal.sub_eq_of_eq_add hdtop; simp only [dVal]
      calc (1 : ℝ≥0∞) = (((2 ^ p.2.2 - p.2.1) + p.2.1 : ℕ) : ℝ≥0∞) * inv2 ^ p.2.2 := by
            rw [Nat.sub_add_cancel hlt1.le, two_pow_mul_inv2_pow]
        _ = _ := by rw [Nat.cast_add]; ring
    have hdle : dVal p.2.1 p.2.2 ≤ 1 :=
      (mul_le_mul_left (Nat.cast_le.mpr hlt1.le) _).trans_eq (two_pow_mul_inv2_pow p.2.2)
    have hlt_iff : dVal p.2.1 p.2.2 < 1 - fairCoinMeasure (H (p.1, N)) ↔
        fairCoinMeasure (H (p.1, N)) < dVal (2 ^ p.2.2 - p.2.1) p.2.2 := by
      rw [← h1sub, ← ENNReal.add_lt_add_iff_left hHne, add_tsub_cancel_of_le hHle, add_comm,
        ← add_tsub_cancel_of_le hdle, ENNReal.add_lt_add_iff_left hdtop,
        ENNReal.add_sub_cancel_left hdtop]
    rw [hlt_iff, dVal_lt_iff_exists_not_lt (Nat.sub_pos_of_lt hlt1)]; dsimp only [f]; simp [hlt1]
  · have h1le : (1 : ℝ≥0∞) ≤ dVal p.2.1 p.2.2 := (two_pow_mul_inv2_pow p.2.2).symm.trans_le
      (mul_le_mul_left (Nat.cast_le.mpr (not_lt.mp hlt1)) _)
    dsimp only [f]; simp [hlt1, not_lt.mpr (le_trans tsub_le_self h1le)]

private lemma isSigma_empty_measure_gt_dyadic :
    ∀ (n : ℕ) {α : Type*} [Primcodable α] {F : α → Set (ℕ → Bool)}, IsUniformLightfaceSigma0 n F →
        IsSigma ∅ n (fun p : α × (ℕ × ℕ) ↦ dVal p.2.1 p.2.2 < fairCoinMeasure (F p.1))
  | 0, _, _, _, hF => isSigma_zero_measure_gt_dyadic hF
  | 1, _, _, _, hF => isSigma_one_measure_gt_dyadic hF
  | n + 2, _, _, _, hF =>
    isSigma_succ_succ_measure_gt_dyadic (isSigma_empty_measure_gt_dyadic (n + 1)) hF

/-- Every `(n + 1)`-random sequence is weakly `(n + 1)`-random (Nies 2012, Proposition 3.6.2). -/
theorem IsNRandom.isWeaklyNRandom {n : ℕ} {X : ℕ → Bool}
    (hX : IsNRandom (n + 1) X) : IsWeaklyNRandom (n + 1) X := by
  intro S hS hS0 hXS; obtain ⟨V, hV, hSEq⟩ := isLightfacePi0_succ_iff.mp hS
  let H : ℕ → Set (ℕ → Bool) := fun k ↦ ⋂ i ∈ Finset.range (k + 1), V i
  have hHa : Antitone H := fun _ _ hle ↦
    Set.biInter_subset_biInter_left (Finset.range_mono (Nat.succ_le_succ hle))
  have hHi : (⋂ k : ℕ, H k) = S := by
    ext Y; rw [hSEq]; simp only [H, Set.mem_iInter, Finset.mem_range]
    exact ⟨fun h i ↦ h i i (Nat.lt_succ_self i), fun h _ i _ ↦ h i⟩
  have hHu : IsUniformLightfaceSigma0 n H :=
    (isUniformLightfaceSigma0_finInter_range (hV.preimage cSnd)).preimage
      ((Computable.const ()).pair Computable.id)
  have ht := tendsto_measure_iInter_atTop (fun k ↦ (hHu.measurableSet k).nullMeasurableSet)
    hHa ⟨0, measure_ne_top fairCoinMeasure (H 0)⟩
  rw [hHi, hS0] at ht; let R : ℕ × ℕ → Prop := fun p ↦ ¬ (dVal 1 p.1 < fairCoinMeasure (H p.2))
  have hRs : IsSigma ∅ (n + 1) R :=
    (isPi_not_iff.mpr ((isSigma_empty_measure_gt_dyadic n hHu).preimage
      (cSnd.pair ((Computable.const 1).pair cFst)).computableIn)).sigma_succ
  have hex : ∀ m : ℕ, ∃ k : ℕ, R (m, k) := fun m ↦ by
    obtain ⟨k, hk⟩ :=
      (ht.eventually (gt_mem_nhds (ENNReal.pow_pos (a := inv2) (by norm_num) m))).exists
    exact ⟨k, by simpa [R, dVal] using hk.le⟩
  let G : ℕ → Set (ℕ → Bool) := fun m ↦ ⋃ k : ℕ, H k ∩ {Y : ℕ → Bool | R (m, k)}
  have hGm : ∀ m : ℕ, fairCoinMeasure (G m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := fun m ↦ by
    classical
    set k₀ := Nat.find (hex m) with hk₀_def
    have hsub : G m ⊆ H k₀ := fun Y hY ↦ by
      rcases Set.mem_iUnion.mp hY with ⟨k, hYk, hRk⟩; exact hHa (Nat.find_min' (hex m) hRk) hYk
    have hk₀ : R (m, k₀) := hk₀_def ▸ Nat.find_spec (hex m)
    simp only [R, dVal, Nat.cast_one, one_mul, not_lt] at hk₀; exact (measure_mono hsub).trans hk₀
  refine hX G (((hHu.preimage cSnd).succ).inter
    (isUniformLightfaceSigma0_of_isSigma_empty hRs)).iUnion_nat_pos
    hGm (Set.mem_iInter.mpr fun m ↦ ?_)
  obtain ⟨k₀, hk₀⟩ := hex m; exact Set.mem_iUnion.mpr ⟨k₀, (hHi ▸ Set.iInter_subset H k₀) hXS, hk₀⟩

/-- Every weakly `(n + 1)`-random sequence is `n`-random (Nies 2012, Proposition 3.6.2). -/
theorem IsWeaklyNRandom.isNRandom {n : ℕ} {X : ℕ → Bool}
    (hX : IsWeaklyNRandom (n + 1) X) : IsNRandom n X := fun G hG hGm hmem ↦
  hX (⋂ m : ℕ, G m) (isLightfacePi0_succ_iff.mpr ⟨G, hG, rfl⟩)
    (eq_zero_of_forall_le_inv2_pow fun m ↦ (measure_mono (Set.iInter_subset G m)).trans (hGm m))
    hmem

/-- Every `2`-random sequence is weakly `2`-random. -/
theorem IsNRandom.two_isWeaklyNRandom_two {X : ℕ → Bool}
    (hX : IsNRandom 2 X) : IsWeaklyNRandom 2 X := hX.isWeaklyNRandom

/-- Every `2`-random sequence is Martin-Löf random. -/
theorem IsNRandom.two_isMartinLofRandom {X : ℕ → Bool}
    (hX : IsNRandom 2 X) : IsMartinLofRandom X :=
  isNRandom_one_iff_isMartinLofRandom.mp hX.isWeaklyNRandom.isNRandom

/-- The set of sequences in Cantor space `ℕ → Bool` failing to be weakly `n`-random has
fair-coin measure `0`. -/
theorem fairCoinMeasure_not_isWeaklyNRandom (n : ℕ) :
    fairCoinMeasure {X : ℕ → Bool | ¬ IsWeaklyNRandom n X} = 0 := by
  let NullPi : Set (Set (ℕ → Bool)) :=
    {S : Set (ℕ → Bool) | IsLightfacePi0 n S ∧ fairCoinMeasure S = 0}
  have hNullPi_count : NullPi.Countable :=
    (countable_isLightfacePi0 n).mono fun _ hS ↦ hS.1
  have heq : {X : ℕ → Bool | ¬ IsWeaklyNRandom n X} = ⋃ S ∈ NullPi, S := by
    ext X
    simp only [Set.mem_ofPred_eq, isWeaklyNRandom_iff, Set.mem_iUnion, exists_prop, NullPi]
    push Not
    exact ⟨fun ⟨S, hSpi, hS0, hXS⟩ ↦ ⟨S, ⟨hSpi, hS0⟩, hXS⟩,
      fun ⟨S, ⟨hSpi, hS0⟩, hXS⟩ ↦ ⟨S, hSpi, hS0, hXS⟩⟩
  rw [heq, MeasureTheory.measure_biUnion_null_iff hNullPi_count]
  exact fun _ hS ↦ hS.2

end RandomnessHierarchy

/-! ### Left-c.e., relativized left-c.e., and $\Delta^0_n$ sequence predicates -/

section EffectivePredicates

/-- Rational partial sum $\sum_{i < s} b(s, i) 2^{-(i + 1)}$ of a stage bit approximation `b`. -/
@[expose] def dyadicRatApprox (b : ℕ → ℕ → Bool) (s : ℕ) : ℚ :=
  ∑ i ∈ Finset.range s, if b s i then (1 / 2 : ℚ) ^ (i + 1) else 0

/-- Definitional unfolding of `dyadicRatApprox`. -/
theorem dyadicRatApprox_def (b : ℕ → ℕ → Bool) (s : ℕ) :
    dyadicRatApprox b s = ∑ i ∈ Finset.range s, if b s i then (1 / 2 : ℚ) ^ (i + 1) else 0 := rfl

/-- Real number $\sum_{i = 0}^{\infty} X(i) 2^{-(i + 1)} \in [0, 1]$ represented by `X`. -/
@[expose] noncomputable def cantorRealVal (X : ℕ → Bool) : ℝ :=
  ∑' i : ℕ, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0

/-- Definitional unfolding of `cantorRealVal`. -/
theorem cantorRealVal_def (X : ℕ → Bool) :
    cantorRealVal X = ∑' i : ℕ, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0 := rfl

/-- A sequence `X : ℕ → Bool` is *left-c.e. relative to an oracle `O : ℕ →. ℕ`* if `X` is not
eventually all `true` and there exists an `O`-computable bit array `b : ℕ → ℕ → Bool` whose
dyadic rational approximations `dyadicRatApprox b s` are monotone in `s`, bounded above by
`cantorRealVal X`, and converge to `cantorRealVal X`. -/
@[expose] def IsLeftCEIn (O : ℕ →. ℕ) (X : ℕ → Bool) : Prop :=
  (∀ k : ℕ, ∃ m ≥ k, X m = false) ∧ ∃ b : ℕ → ℕ → Bool, ComputableIn₂ {O} b ∧
    Monotone (dyadicRatApprox b) ∧ (∀ s : ℕ, (dyadicRatApprox b s : ℝ) ≤ cantorRealVal X) ∧
    Filter.Tendsto (fun s : ℕ ↦ (dyadicRatApprox b s : ℝ)) Filter.atTop (nhds (cantorRealVal X))

/-- Definitional unfolding of `IsLeftCEIn`. -/
theorem isLeftCEIn_def (O : ℕ →. ℕ) (X : ℕ → Bool) :
    IsLeftCEIn O X = ((∀ k : ℕ, ∃ m ≥ k, X m = false) ∧ ∃ b : ℕ → ℕ → Bool, ComputableIn₂ {O} b ∧
      Monotone (dyadicRatApprox b) ∧ (∀ s : ℕ, (dyadicRatApprox b s : ℝ) ≤ cantorRealVal X) ∧
      Filter.Tendsto (fun s : ℕ ↦ (dyadicRatApprox b s : ℝ)) Filter.atTop
        (nhds (cantorRealVal X))) := rfl

/-- Characterization of `IsLeftCEIn`. -/
@[simp, grind =] theorem isLeftCEIn_iff {O : ℕ →. ℕ} {X : ℕ → Bool} :
    IsLeftCEIn O X ↔ (∀ k : ℕ, ∃ m ≥ k, X m = false) ∧ ∃ b : ℕ → ℕ → Bool, ComputableIn₂ {O} b ∧
      Monotone (dyadicRatApprox b) ∧ (∀ s : ℕ, (dyadicRatApprox b s : ℝ) ≤ cantorRealVal X) ∧
      Filter.Tendsto (fun s : ℕ ↦ (dyadicRatApprox b s : ℝ)) Filter.atTop
        (nhds (cantorRealVal X)) := Iff.rfl

/-- A sequence `X : ℕ → Bool` is *left-c.e.* (`IsLeftCEIn (∅ : Set ℕ).oracle`). -/
@[expose] def IsLeftCESeq (X : ℕ → Bool) : Prop := IsLeftCEIn (∅ : Set ℕ).oracle X

/-- Definitional unfolding of `IsLeftCESeq`. -/
theorem isLeftCESeq_def (X : ℕ → Bool) : IsLeftCESeq X = IsLeftCEIn (∅ : Set ℕ).oracle X := rfl

/-- Characterization of `IsLeftCESeq`. -/
@[simp, grind =] theorem isLeftCESeq_iff {X : ℕ → Bool} :
    IsLeftCESeq X ↔ IsLeftCEIn (∅ : Set ℕ).oracle X := Iff.rfl

/-- A sequence `X : ℕ → Bool` is *left-$\emptyset'$-c.e.* (`IsLeftCEIn (∅ : Set ℕ).jump.oracle`).
-/
@[expose] def IsLeftCEJumpSeq (X : ℕ → Bool) : Prop := IsLeftCEIn (∅ : Set ℕ).jump.oracle X

/-- Definitional unfolding of `IsLeftCEJumpSeq`. -/
theorem isLeftCEJumpSeq_def (X : ℕ → Bool) :
    IsLeftCEJumpSeq X = IsLeftCEIn (∅ : Set ℕ).jump.oracle X := rfl

/-- Characterization of `IsLeftCEJumpSeq`. -/
@[simp, grind =] theorem isLeftCEJumpSeq_iff {X : ℕ → Bool} :
    IsLeftCEJumpSeq X ↔ IsLeftCEIn (∅ : Set ℕ).jump.oracle X := Iff.rfl

/-- A sequence `X : ℕ → Bool` is *$\Delta^0_2$* (limit-computable). -/
@[expose] def IsDeltaTwoSeq (X : ℕ → Bool) : Prop :=
  ∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, f s n = X n

/-- Definitional unfolding of `IsDeltaTwoSeq`. -/
theorem isDeltaTwoSeq_def (X : ℕ → Bool) :
    IsDeltaTwoSeq X =
      (∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, f s n = X n) := rfl

/-- Characterization of `IsDeltaTwoSeq`. -/
@[simp, grind =] theorem isDeltaTwoSeq_iff {X : ℕ → Bool} :
    IsDeltaTwoSeq X ↔
      ∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, f s n = X n := Iff.rfl

/-- A sequence `X : ℕ → Bool` is *$\Delta^0_3$* ($\emptyset'$-limit-computable). -/
@[expose] def IsDeltaThreeSeq (X : ℕ → Bool) : Prop :=
  ∃ f : ℕ → ℕ → Bool, ComputableIn₂ {(∅ : Set ℕ).jump.oracle} f ∧
    ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, f s n = X n

/-- Definitional unfolding of `IsDeltaThreeSeq`. -/
theorem isDeltaThreeSeq_def (X : ℕ → Bool) :
    IsDeltaThreeSeq X = (∃ f : ℕ → ℕ → Bool, ComputableIn₂ {(∅ : Set ℕ).jump.oracle} f ∧
      ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, f s n = X n) := rfl

/-- Characterization of `IsDeltaThreeSeq`. -/
@[simp, grind =] theorem isDeltaThreeSeq_iff {X : ℕ → Bool} :
    IsDeltaThreeSeq X ↔ ∃ f : ℕ → ℕ → Bool, ComputableIn₂ {(∅ : Set ℕ).jump.oracle} f ∧
      ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, f s n = X n := Iff.rfl

/-- No $\Delta^0_2$ sequence is weakly `2`-random (since `{X}` is a null $\Pi^0_2$ class). -/
theorem IsDeltaTwoSeq.not_isWeaklyNRandom_two {X : ℕ → Bool} (hX : IsDeltaTwoSeq X) :
    ¬ IsWeaklyNRandom 2 X := by
  intro hw2; obtain ⟨f, hf, hlim⟩ := hX; let pred : (ℕ × List Bool) × ℕ → Bool := fun p ↦
    decide (p.1.1.unpair.2 ≤ p.1.2.length) && decide (p.1.1.unpair.2 ≤ p.2) &&
      decide (p.1.2[p.1.1.unpair.1]? = some (f p.2 p.1.1.unpair.1))
  have hcomp : Computable pred :=
    have hu := cUnp.comp ((cFst (α := ℕ) (β := List Bool)).comp cFst)
    cAnd.comp (cAnd.comp (cLe.comp (cSnd.comp hu) (cLen.comp (cSnd.comp cFst)))
      (cLe.comp (cSnd.comp hu) cSnd))
      (cEq.comp (Primrec.list_getElem?.to_comp.comp (cSnd.comp cFst) (cFst.comp hu))
        (Primrec.option_some.to_comp.comp (hf.comp cSnd (cFst.comp hu))))
  have hpi2 : IsLightfacePi0 2 {X} := by
    refine (isLightfacePi0_two_of_rePred
      (rePred_exists (rePred_of_computable hcomp))).of_eq fun _ ↦ ?_
    ext Y; simp only [pred, Set.mem_compl_iff]; refine not_congr ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hall ↦ funext fun n ↦ ?_, fun hYX k ↦ ?_⟩
    · obtain ⟨s₁, hs₁⟩ := hlim n
      obtain ⟨m, s, ⟨hlen, hsge⟩, hget⟩ := hall (Nat.pair n (max (n + 1) s₁))
      rw [Nat.unpair_pair] at hlen hsge hget; simp only [length_prefixWord] at hlen hget
      rw [List.getElem?_eq_getElem (by rw [length_prefixWord]; omega), getElem_prefixWord,
        Option.some.injEq] at hget
      exact hget.trans (hs₁ s (le_trans (le_max_right _ _) hsge))
    · subst hYX; obtain ⟨s₀, hs₀⟩ := hlim (Nat.unpair k).1
      let m := max ((Nat.unpair k).1 + 1) (max (Nat.unpair k).2 s₀)
      refine ⟨m, m, ⟨by simp [m], by omega⟩, ?_⟩
      rw [List.getElem?_eq_getElem (by simp [m]), getElem_prefixWord, hs₀ m (by omega)]
  exact hw2 {X} hpi2 (fairCoinMeasure_singleton X) rfl

/-- No $\Delta^0_2$ sequence is `2`-random. -/
theorem IsDeltaTwoSeq.not_isNRandom_two {X : ℕ → Bool} (hX : IsDeltaTwoSeq X) : ¬ IsNRandom 2 X :=
  fun h2 ↦ hX.not_isWeaklyNRandom_two h2.two_isWeaklyNRandom_two

end EffectivePredicates

end Papers.arxiv_2402_08247
