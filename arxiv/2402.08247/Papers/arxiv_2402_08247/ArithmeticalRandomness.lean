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
public import Papers.arxiv_2402_08247.RandomnessHierarchy

import PaperLib.Computability.TuringDegree.DeltaTwo
import Papers.arxiv_2402_08247.ArithmeticalHierarchy
import Papers.arxiv_2402_08247.LeftmostRandomness
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.SingleOracle.Code
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Universal $\Sigma^0_2$ Test and Left-$\emptyset'$-C.E. $2$-Random Witnesses

Explicit construction of a universal uniform lightface $\Sigma^0_2$ test `universalSigmaTwoTest`
via $\emptyset'$-computable stabilization of finite $\Pi^0_1$ stage approximations, and existence
of a $2$-random sequence that is left-c.e. relative to $\emptyset'$ (`IsLeftCEJumpSeq`) and
$\Delta^0_3$ (`IsDeltaThreeSeq`) for Ang Li, *Introenumerability, Autoreducibility, and
Randomness* (`arXiv:2402.08247v1`).

## Main declarations

- `trimmedSigmaTwoOpen`, `universalSigmaTwoTest`, `universalSigmaTwoTest_def`: universal
  uniform lightface $\Sigma^0_2$ test.
- `isUniformLightfaceSigma0_universalSigmaTwoTest`, `fairCoinMeasure_universalSigmaTwoTest_le`,
  `subset_universalSigmaTwoTest_of_isUniformLightfaceSigma0_two`,
  `isNRandom_two_iff_not_mem_universalSigmaTwoTest`: universality of `universalSigmaTwoTest`.
- `exists_isNRandom_two_and_isLeftCEJumpSeq`, `exists_isNRandom_two_and_isDeltaThreeSeq`:
  existence of a left-$\emptyset'$-c.e. (and $\Delta^0_3$) $2$-random sequence (Chaitin's
  $\Omega^{\emptyset'}$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08247v1`), Section 3,
Theorem 3.4 (lines 263–270).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08247

open Computability Encodable Denumerable TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single
open PiNat (wordCylinder measurableSet_wordCylinder mem_wordCylinder_iff)
open MeasureTheory (measure_mono measure_ne_top prob_le_one tendsto_measure_iInter_atTop
  measure_sdiff measure_union_le measure_biUnion_finset_le measure_empty measure_iUnion_le)
open scoped ENNReal

/-! ### Helper combinators -/
section Helpers
variable {α β : Type*} [Primcodable α] [Primcodable β] {O : Set (ℕ →. ℕ)}
private abbrev pFst : Primrec (Prod.fst : α × β → α) := Primrec.fst
private abbrev pSnd : Primrec (Prod.snd : α × β → β) := Primrec.snd
private abbrev pEnc : Primrec (encode : α → ℕ) := Primrec.encode
private abbrev pDec : Primrec (decode : ℕ → Option α) := Primrec.decode
private abbrev pGetD : Primrec₂ (Option.getD : Option α → α → α) := Primrec.option_getD
private abbrev pLen : Primrec (List.length : List α → ℕ) := Primrec.list_length
private abbrev pAdd : Primrec₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add
private abbrev pMul : Primrec₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul
private abbrev pPow : Primrec₂ (· ^ · : ℕ → ℕ → ℕ) := Primrec.nat_pow
private abbrev pSucc : Primrec Nat.succ := Primrec.succ
private abbrev pAnd : Primrec₂ (· && ·) := Primrec.and
private abbrev pEq [DecidableEq α] : Primrec₂ (fun a b : α ↦ decide (a = b)) := Primrec.eq.decide
private abbrev cFst : Computable (Prod.fst : α × β → α) := Computable.fst
private abbrev cSnd : Computable (Prod.snd : α × β → β) := Computable.snd
private abbrev cUnp : Computable Nat.unpair := Primrec.unpair.to_comp
private abbrev cDec : Computable (decode : ℕ → Option α) := pDec.to_comp
private abbrev cGetD : Computable (fun p : Option α × α ↦ p.1.getD p.2) := pGetD.to_comp
private abbrev cLen : Computable (List.length : List α → ℕ) := pLen.to_comp
private abbrev cAdd : Computable₂ (· + · : ℕ → ℕ → ℕ) := pAdd.to_comp
private abbrev cMul : Computable₂ (· * · : ℕ → ℕ → ℕ) := pMul.to_comp
private abbrev cPow : Computable₂ (· ^ · : ℕ → ℕ → ℕ) := pPow.to_comp
private abbrev cSucc : Computable Nat.succ := pSucc.to_comp
private abbrev cAnd : Computable₂ (· && ·) := pAnd.to_comp
private abbrev cOr : Computable₂ (· || ·) := Primrec.or.to_comp
private abbrev cNot : Computable not := Primrec.not.to_comp
private abbrev cEq [DecidableEq α] : Computable₂ (fun a b : α ↦ decide (a = b)) := pEq.to_comp
private abbrev cLe : Computable₂ (fun a b : ℕ ↦ decide (a ≤ b)) := Primrec.nat_le.decide.to_comp
private abbrev cIsSome : Computable (Option.isSome : Option α → Bool) :=
  Primrec.option_isSome.to_comp
private abbrev ciFst : ComputableIn O (Prod.fst : α × β → α) := ComputableIn.fst
private abbrev ciSnd : ComputableIn O (Prod.snd : α × β → β) := ComputableIn.snd
end Helpers

private noncomputable abbrev inv2 : ℝ≥0∞ := 2⁻¹
private noncomputable abbrev jOrcl : ℕ →. ℕ := (∅ : Set ℕ).jump.oracle
private lemma two_pow_ne0 (k : ℕ) : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
private lemma two_pow_neT (k : ℕ) : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
private lemma two_pow_mul_inv2_pow (k : ℕ) : ((2 ^ k : ℕ) : ℝ≥0∞) * inv2 ^ k = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.inv_pow,
    ENNReal.mul_inv_cancel (two_pow_ne0 k) (two_pow_neT k)]
private lemma mul_inv2_pow_mul_pow (a b c : ℕ) :
    ((a : ℝ≥0∞) * inv2 ^ b) * (2 : ℝ≥0∞) ^ (b + c) = ((a * 2 ^ c : ℕ) : ℝ≥0∞) := by
  rw [← ENNReal.inv_pow, pow_add, ← mul_assoc, mul_assoc (a : ℝ≥0∞),
    ENNReal.inv_mul_cancel (two_pow_ne0 b) (two_pow_neT b), mul_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
private lemma computableIn_of_eq {O : Set (ℕ →. ℕ)} {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : ComputableIn O f) (h : ∀ a, f a = g a) : ComputableIn O g :=
  hf.of_eq fun a ↦ congrArg Part.some (h a)
private lemma computableIn_range_flatMap {O : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {g : α × ℕ → List β} (hg : ComputableIn O g) :
    ComputableIn O (fun q : α × ℕ ↦ (List.range q.2).flatMap fun k ↦ g (q.1, k)) := by
  refine computableIn_of_eq (Primrec.list_flatten.to_comp.computableIn.comp
    (ComputableIn₂.list_range_map (f := fun a k ↦ g (a, k)) hg)) fun q ↦ ?_
  generalize q.2 = n; induction n with | zero => simp | succ n ih =>
    simp [List.range_succ, List.flatMap_append, ih]
private lemma computable_range_flatMap {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α × ℕ → List β} (hg : Computable g) :
    Computable (fun q : α × ℕ ↦ (List.range q.2).flatMap fun k ↦ g (q.1, k)) :=
  (computableIn_range_flatMap (O := {fun _ : ℕ ↦ (Part.none : Part ℕ)})
    hg.computableIn).partrec_of_const

/-! ### Universal $\Sigma^0_2$ test and left-$\emptyset'$-c.e. $2$-random witness -/

section UniversalSigmaTwo

private def sigmaTwoOpen (e r k : ℕ) : Set (ℕ → Bool) :=
  ⋃ (σ : List Bool) (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval (encode ((r, k), σ))).Dom),
    wordCylinder σ
private def sigmaTwoFam (e r : ℕ) : Set (ℕ → Bool) := ⋃ k : ℕ, (sigmaTwoOpen e r k)ᶜ
private def sigmaTwoRawOpenList (e r k s : ℕ) : List (List Bool) :=
  (List.range (s + 1)).filterMap fun m ↦ match decode (α := List Bool) m with
    | some σ => if encode σ = m ∧ ((Denumerable.ofNat Nat.Partrec.Code e).evaln s
        (Nat.pair (Nat.pair r k) m)).isSome then some σ else none
    | none => none
private lemma mem_sigmaTwoRawOpenList_iff {e r k s : ℕ} {σ : List Bool} :
    σ ∈ sigmaTwoRawOpenList e r k s ↔ encode σ ≤ s ∧
      ((Denumerable.ofNat Nat.Partrec.Code e).evaln s (encode ((r, k), σ))).isSome = true := by
  have hr : encode r = r := rfl; have hk : encode k = k := rfl
  simp only [sigmaTwoRawOpenList, List.mem_filterMap, List.mem_range, Nat.lt_succ_iff,
    encode_prod_val, hr, hk]
  refine ⟨fun ⟨m, hms, hmatch⟩ ↦ ?_, fun ⟨hle, his⟩ ↦ ⟨encode σ, hle, by simp [encodek, his]⟩⟩
  cases hd : decode (α := List Bool) m with
  | none => simp [hd] at hmatch
  | some τ =>
    simp only [hd] at hmatch; split_ifs at hmatch with his; injection hmatch with hmatch
    subst hmatch; exact ⟨his.1 ▸ hms, his.1 ▸ his.2⟩

private lemma primrec_sigmaTwoRawOpenList :
    Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ sigmaTwoRawOpenList q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hfst3 : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1) := pFst.comp (pFst.comp pFst)
  have harg : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
      Nat.pair (Nat.pair p.1.1.1.2 p.1.1.2) p.2) :=
    (pEnc.comp ((pEnc.comp ((pSnd.comp hfst3).pair
      (pSnd.comp (pFst.comp pFst)))).pair pSnd)).of_eq fun _ ↦ rfl
  have hev : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
      ((Denumerable.ofNat Nat.Partrec.Code p.1.1.1.1).evaln p.1.2
        (Nat.pair (Nat.pair p.1.1.1.2 p.1.1.2) p.2)).isSome) :=
    Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((pSnd.comp pFst).pair ((Primrec.ofNat Nat.Partrec.Code).comp (pFst.comp hfst3))).pair harg))
  have hdec : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decode (α := List Bool) p.2) :=
    pDec.comp pSnd
  have hσ := Primrec.option_getD_default.comp hdec
  let item : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ → Option (List Bool) := fun p ↦
    match decode (α := List Bool) p.2 with
    | some σ => if encode σ = p.2 ∧ ((Denumerable.ofNat Nat.Partrec.Code p.1.1.1.1).evaln p.1.2
        (Nat.pair (Nat.pair p.1.1.1.2 p.1.1.2) p.2)).isSome then some σ else none
    | none => none
  have hitem : Primrec item :=
    (Primrec.cond (pAnd.comp (Primrec.option_isSome.comp hdec)
        (pAnd.comp (pEq.comp (pEnc.comp hσ) pSnd) hev))
      (Primrec.option_some.comp hσ) (Primrec.const (none : Option (List Bool)))).of_eq fun p ↦ by
      dsimp only [item]; cases decode (α := List Bool) p.2 <;> simp
  exact Primrec.listFilterMap (Primrec.list_range.comp (pSucc.comp pSnd)) hitem.to₂

private def sigmaTwoFinList (e r N s : ℕ) : List (List Bool) :=
  (List.range (N + 1)).flatMap fun k ↦ cylinderDiffList [] (sigmaTwoRawOpenList e r k s)

private lemma computable_sigmaTwoFinList :
    Computable (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ sigmaTwoFinList q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hraw := primrec_sigmaTwoRawOpenList.to_comp.comp
    (((cFst.comp (cFst.comp cFst)).pair cSnd).pair
      ((cSnd (α := (ℕ × ℕ) × ℕ) (β := ℕ)).comp (cFst (β := ℕ))))
  have hg := (Primrec.to_comp primrec_cylinderDiffList).comp ((Computable.const []).pair hraw)
  refine ((computable_range_flatMap hg).comp
    ((Computable.id (α := ((ℕ × ℕ) × ℕ) × ℕ)).pair (cSucc.comp (cSnd.comp cFst)))).of_eq
    fun q ↦ ?_
  simp only [sigmaTwoFinList]; rfl

private lemma biUnion_sigmaTwoFinList (e r N s : ℕ) :
    (⋃ ρ ∈ sigmaTwoFinList e r N s, wordCylinder ρ) =
      ⋃ k ∈ Finset.range (N + 1), (⋃ σ ∈ sigmaTwoRawOpenList e r k s, wordCylinder σ)ᶜ := by
  ext X; simp only [sigmaTwoFinList, List.mem_flatMap, List.mem_range, Finset.mem_range,
    Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨ρ, ⟨k, hk, hρ⟩, hXρ⟩ ↦ ⟨k, hk, fun hmem ↦ ?_⟩, fun ⟨k, hk, hnot⟩ ↦ ?_⟩
  · have hd : X ∈ wordCylinder [] \ (⋃ σ ∈ sigmaTwoRawOpenList e r k s, wordCylinder σ) := by
      rw [wordCylinder_diff_biUnion_eq_cylinderDiffList]; exact Set.mem_iUnion₂.mpr ⟨ρ, hρ, hXρ⟩
    exact hd.2 hmem
  · have hd : X ∈ wordCylinder [] \ (⋃ σ ∈ sigmaTwoRawOpenList e r k s, wordCylinder σ) :=
      ⟨mem_wordCylinder_iff.mpr (by simp), hnot⟩
    rw [wordCylinder_diff_biUnion_eq_cylinderDiffList] at hd
    rcases Set.mem_iUnion₂.mp hd with ⟨ρ, hρ, hXρ⟩; exact ⟨ρ, ⟨k, hk, hρ⟩, hXρ⟩

private def sigmaTwoKSet (e r N s : ℕ) : Set (ℕ → Bool) :=
  ⋃ ρ ∈ sigmaTwoFinList e r N s, wordCylinder ρ

private def sigmaTwoBudgetBool (L : List (List Bool)) (r N : ℕ) : Bool :=
  decide ((coveredWordsOfLength L (maxLenList L)).length * 2 ^ (r + N + 3) ≤
    (2 ^ (N + 2) + 1) * 2 ^ (maxLenList L))

private lemma computable_sigmaTwoBudgetBool :
    Computable (fun q : (List (List Bool) × ℕ) × ℕ ↦ sigmaTwoBudgetBool q.1.1 q.1.2 q.2) :=
  have hm : Computable (fun q : (List (List Bool) × ℕ) × ℕ ↦ maxLenList q.1.1) :=
    primrec_maxLenList.to_comp.comp (cFst.comp cFst)
  cLe.comp (cMul.comp (cLen.comp (primrec_coveredWordsOfLength.to_comp.comp (cFst.comp cFst) hm))
    (cPow.comp (Computable.const 2)
      (cAdd.comp (cAdd.comp (cSnd.comp cFst) cSnd) (Computable.const 3))))
    (cMul.comp (cAdd.comp (cPow.comp (Computable.const 2) (cAdd.comp cSnd (Computable.const 2)))
      (Computable.const 1)) (cPow.comp (Computable.const 2) hm))

private lemma sigmaTwoBudgetBool_eq_true_iff {L : List (List Bool)} {r N : ℕ} :
    sigmaTwoBudgetBool L r N = true ↔ fairCoinMeasure (⋃ ρ ∈ L, wordCylinder ρ) ≤
      inv2 ^ (r + 1) + inv2 ^ (r + N + 3) := by
  rw [fairCoinMeasure_biUnion_eq_coveredWordsOfLength_maxLenList]
  simp only [sigmaTwoBudgetBool, decide_eq_true_eq]
  have hrhs : inv2 ^ (r + 1) + inv2 ^ (r + N + 3) =
      (((2 ^ (N + 2) + 1 : ℕ) : ℝ≥0∞)) * inv2 ^ (r + N + 3) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      show inv2 ^ (r + N + 3) = inv2 ^ (r + 1) * inv2 ^ (N + 2) by rw [← pow_add]; congr 1; omega,
      ← mul_assoc, mul_right_comm ((2 ^ (N + 2) : ℕ) : ℝ≥0∞), two_pow_mul_inv2_pow, one_mul]
  rw [hrhs, ← ENNReal.mul_le_mul_iff_left (mul_ne_zero (two_pow_ne0 _) (two_pow_ne0 _))
    (ENNReal.mul_ne_top (two_pow_neT _) (two_pow_neT _)),
    show ((coveredWordsOfLength L (maxLenList L)).length : ℝ≥0∞) *
      inv2 ^ maxLenList L * ((2 : ℝ≥0∞) ^ maxLenList L * (2 : ℝ≥0∞) ^ (r + N + 3)) =
      (((coveredWordsOfLength L (maxLenList L)).length * 2 ^ (r + N + 3) : ℕ) : ℝ≥0∞) by
      rw [← pow_add, mul_inv2_pow_mul_pow],
    show (((2 ^ (N + 2) + 1 : ℕ) : ℝ≥0∞) * inv2 ^ (r + N + 3)) *
      ((2 : ℝ≥0∞) ^ maxLenList L * (2 : ℝ≥0∞) ^ (r + N + 3)) =
      (((2 ^ (N + 2) + 1) * 2 ^ maxLenList L : ℕ) : ℝ≥0∞) by
      rw [mul_comm ((2 : ℝ≥0∞) ^ maxLenList L), ← pow_add, mul_inv2_pow_mul_pow], Nat.cast_le]

private def goodStepAux (L₁ L₂ : List (List Bool)) (r N : ℕ) : Bool :=
  let m₁ := maxLenList L₁; let m₂ := maxLenList L₂
  decide ((coveredWordsOfLength L₁ m₁).length * 2 ^ (m₂ + (r + N + 3)) ≤
    (coveredWordsOfLength L₂ m₂).length * 2 ^ (m₁ + (r + N + 3)) + 2 ^ (m₁ + m₂))

private lemma primrec_goodStepAux :
    Primrec (fun q : (List (List Bool) × List (List Bool)) × (ℕ × ℕ) ↦
      goodStepAux q.1.1 q.1.2 q.2.1 q.2.2) :=
  have hm₁ : Primrec (fun q : (List (List Bool) × List (List Bool)) × (ℕ × ℕ) ↦ maxLenList q.1.1) :=
    primrec_maxLenList.comp (pFst.comp pFst)
  have hm₂ : Primrec (fun q : (List (List Bool) × List (List Bool)) × (ℕ × ℕ) ↦ maxLenList q.1.2) :=
    primrec_maxLenList.comp (pSnd.comp pFst)
  have hrN3 := pAdd.comp (pAdd.comp (pFst.comp pSnd) (pSnd.comp pSnd)) (Primrec.const 3)
  Primrec.nat_le.decide.comp
    (pMul.comp (pLen.comp (primrec_coveredWordsOfLength.comp (pFst.comp pFst) hm₁))
      (pPow.comp (Primrec.const 2) (pAdd.comp hm₂ hrN3)))
    (pAdd.comp (pMul.comp (pLen.comp (primrec_coveredWordsOfLength.comp (pSnd.comp pFst) hm₂))
      (pPow.comp (Primrec.const 2) (pAdd.comp hm₁ hrN3)))
      (pPow.comp (Primrec.const 2) (pAdd.comp hm₁ hm₂)))

private lemma goodStepAux_eq_true_iff {e r N s s' : ℕ} :
    goodStepAux (sigmaTwoFinList e r N s) (sigmaTwoFinList e r N s') r N = true ↔
      fairCoinMeasure (sigmaTwoKSet e r N s) ≤
        fairCoinMeasure (sigmaTwoKSet e r N s') + inv2 ^ (r + N + 3) := by
  simp only [sigmaTwoKSet, fairCoinMeasure_biUnion_eq_coveredWordsOfLength_maxLenList,
    goodStepAux, decide_eq_true_eq]
  set L₁ := sigmaTwoFinList e r N s; set L₂ := sigmaTwoFinList e r N s'
  set m₁ := maxLenList L₁; set m₂ := maxLenList L₂
  set c₁ := (coveredWordsOfLength L₁ m₁).length; set c₂ := (coveredWordsOfLength L₂ m₂).length
  set F := (2 : ℝ≥0∞) ^ (m₁ + (m₂ + (r + N + 3)))
  rw [← ENNReal.mul_le_mul_iff_left (two_pow_ne0 _) (two_pow_neT _), add_mul,
    show (c₁ : ℝ≥0∞) * inv2 ^ m₁ * F = ((c₁ * 2 ^ (m₂ + (r + N + 3)) : ℕ) : ℝ≥0∞) from
      mul_inv2_pow_mul_pow _ _ _,
    show (c₂ : ℝ≥0∞) * inv2 ^ m₂ * F = ((c₂ * 2 ^ (m₁ + (r + N + 3)) : ℕ) : ℝ≥0∞) by
      rw [show F = (2 : ℝ≥0∞) ^ (m₂ + (m₁ + (r + N + 3))) by ring]; exact mul_inv2_pow_mul_pow _ _
        _,
    show inv2 ^ (r + N + 3) * F = ((2 ^ (m₁ + m₂) : ℕ) : ℝ≥0∞) by
      rw [← one_mul (inv2 ^ (r + N + 3)), ← Nat.cast_one (R := ℝ≥0∞),
        show F = (2 : ℝ≥0∞) ^ ((r + N + 3) + (m₁ + m₂)) by ring, mul_inv2_pow_mul_pow, one_mul],
    ← Nat.cast_add, Nat.cast_le]

private def GoodApprox (e r N s : ℕ) : Prop :=
  ∀ s' : ℕ, s ≤ s' → goodStepAux (sigmaTwoFinList e r N s) (sigmaTwoFinList e r N s') r N = true

private lemma sigmaTwoKSet_anti_of_le {e r N₁ N₂ s₁ s₂ : ℕ} (hN : N₁ ≤ N₂) (hs : s₁ ≤ s₂) :
    sigmaTwoKSet e r N₁ s₂ ⊆ sigmaTwoKSet e r N₂ s₁ := by
  intro X hX; simp only [sigmaTwoKSet, biUnion_sigmaTwoFinList, Set.mem_iUnion, Finset.mem_range,
    Set.mem_compl_iff, exists_prop] at hX ⊢
  rcases hX with ⟨k, hk, hnot⟩
  refine ⟨k, lt_of_lt_of_le hk (Nat.succ_le_succ hN), fun ⟨σ, hσ, hXσ⟩ ↦ hnot ?_⟩
  obtain ⟨henc, his⟩ := mem_sigmaTwoRawOpenList_iff.mp hσ
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp his
  exact ⟨σ, mem_sigmaTwoRawOpenList_iff.mpr ⟨henc.trans hs, Option.isSome_iff_exists.mpr
    ⟨w, Nat.Partrec.Code.evaln_mono hs hw⟩⟩, hXσ⟩

private lemma exists_goodApprox (e r N : ℕ) : ∃ s : ℕ, GoodApprox e r N s := by
  by_contra hnot; simp only [GoodApprox] at hnot; push Not at hnot
  let a : ℕ → ℝ≥0∞ := fun s ↦ fairCoinMeasure (sigmaTwoKSet e r N s)
  let ε : ℝ≥0∞ := inv2 ^ (r + N + 3)
  have hstep : ∀ s : ℕ, ∃ s' : ℕ, s ≤ s' ∧ a s' + ε ≤ a s := fun s ↦ by
    obtain ⟨s', hle, hbad⟩ := hnot s
    exact ⟨s', hle, (lt_of_not_ge fun h ↦ hbad (goodStepAux_eq_true_iff.mpr h)).le⟩
  choose f hfge hfdec using hstep; let seq : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ prev ↦ f prev) k
  have hbound : ∀ k : ℕ, a (seq k) + (k : ℝ≥0∞) * ε ≤ a 0 := fun k ↦ by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      calc a (seq (k + 1)) + ((k + 1 : ℕ) : ℝ≥0∞) * ε
          = (a (f (seq k)) + ε) + (k : ℝ≥0∞) * ε := by rw [Nat.cast_succ, add_mul, one_mul]; ring
        _ ≤ a (seq k) + (k : ℝ≥0∞) * ε := add_le_add_left (hfdec (seq k)) _
        _ ≤ a 0 := ih
  let K := 2 ^ (r + N + 3) + 1; have hgt1 : (1 : ℝ≥0∞) < (K : ℝ≥0∞) * ε := by
    rw [show (K : ℝ≥0∞) * ε = 1 + ε by
      simp only [K, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ε, two_pow_mul_inv2_pow]]
    exact ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.pow_pos (by norm_num) _).ne'
  exact not_lt_of_ge (le_add_self.trans ((hbound K).trans prob_le_one)) hgt1

private noncomputable def sGood (e r N : ℕ) : ℕ := by
  classical exact Nat.find (exists_goodApprox e r N)

private lemma goodApprox_sGood (e r N : ℕ) : GoodApprox e r N (sGood e r N) := by
  classical exact Nat.find_spec (exists_goodApprox e r N)

private lemma computableIn_find_of_computableIn {Z : Set ℕ} {α : Type*} [Primcodable α]
    {p : α × ℕ → Bool} (hp : ComputableIn {Z.oracle} p)
    (hex : ∀ a : α, ∃ s : ℕ, p (a, s) = true) :
    ComputableIn {Z.oracle} (fun a : α ↦ Nat.find (hex a)) := by
  classical
  refine (Nat.RecursiveIn.rfind (cNot.computableIn.comp hp)).of_eq fun m ↦ ?_
  cases e : decode (α := α) m with
  | none => simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
  | some a =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some, encode_nat]
    have hrfind : (Nat.rfind fun y ↦ Part.some (decide (encode (!p (a, y)) = 0))) =
        Nat.rfind fun y ↦ Part.some (p (a, y)) := by
      congr 1; funext y; cases p (a, y) <;> rfl
    rw [hrfind, Part.eq_some_iff]
    exact Nat.mem_rfind.2 ⟨by simp [Nat.find_spec (hex a)],
      fun {y} hy ↦ by simp [Bool.eq_false_iff.2 (Nat.find_min (hex a) hy)]⟩

private lemma computableIn_sGood :
    ComputableIn {jOrcl} (fun q : (ℕ × ℕ) × ℕ ↦ sGood q.1.1 q.1.2 q.2) := by
  classical
  let Z := (∅ : Set ℕ).jump
  let gbFn : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ → Bool := fun r ↦ !(decide (r.1.2 ≤ r.2)) ||
    goodStepAux (sigmaTwoFinList r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2)
      (sigmaTwoFinList r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.2) r.1.1.1.2 r.1.1.2
  have hgb : ComputableIn {(∅ : Set ℕ).oracle} gbFn :=
    (cOr.comp (cNot.comp (cLe.comp (cSnd.comp cFst) cSnd)) (primrec_goodStepAux.to_comp.comp
      (((computable_sigmaTwoFinList.comp cFst).pair
        (computable_sigmaTwoFinList.comp ((cFst.comp cFst).pair cSnd))).pair
        ((cSnd.comp (cFst.comp (cFst.comp cFst))).pair (cSnd.comp (cFst.comp cFst)))))).computableIn
  have hpi : IsPi ∅ 1 (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ GoodApprox r.1.1.1 r.1.1.2 r.1.2 r.2) :=
    IsPi.of_eq (Z := ∅) (n := 1)
      ((isSigma_zero_iff.mpr ⟨gbFn, hgb, fun _ ↦ Iff.rfl⟩).pi_succ).forall_nat fun q ↦ by
      simp [gbFn, GoodApprox, imp_iff_not_or]
  obtain ⟨red, hred_comp, _, hred_iff⟩ := (isSigma_not_iff.mpr hpi).oneOneReducible_jump (Z := ∅)
  let ok : ((ℕ × ℕ) × ℕ) × ℕ → Bool := fun r ↦ !(decide (Z.indicator 1 (red r) = 1))
  have hok_iff : ∀ q s, ok (q, s) = true ↔ GoodApprox q.1.1 q.1.2 q.2 s := fun q s ↦ by
    have hri := hred_iff (q, s); dsimp only [ok]; by_cases hmem : red (q, s) ∈ Z
    · rw [Set.indicator_of_mem hmem]; simp [hri.mpr hmem]
    · rw [Set.indicator_of_notMem hmem]; simp [Classical.not_not.mp (mt hri.mp hmem)]
  exact (computableIn_find_of_computableIn (cNot.computableIn.comp (cEq.computableIn.comp
      ((Z.computableIn_indicator.comp hred_comp.computableIn).pair (ComputableIn.const 1))))
    fun q ↦ ⟨sGood q.1.1 q.1.2 q.2, (hok_iff q _).mpr (goodApprox_sGood q.1.1 q.1.2 q.2)⟩).of_eq
    fun q ↦ congrArg Part.some (Nat.find_congr' fun {s} ↦ hok_iff q s)

private noncomputable def trimmedSigmaTwoItem (e r N : ℕ) : List (List Bool) :=
  let L := sigmaTwoFinList e (r + 1) N (sGood e (r + 1) N)
  if sigmaTwoBudgetBool L r N then L else []

private noncomputable def trimmedSigmaTwoStageList (e r M : ℕ) : List (List Bool) :=
  (List.range M).flatMap (trimmedSigmaTwoItem e r)

private def condListBool (b : Bool) (L₁ L₂ : List (List Bool)) : List (List Bool) :=
  if b then L₁ else L₂

private lemma computable_condListBool :
    Computable (fun q : (Bool × List (List Bool)) × List (List Bool) ↦
      condListBool q.1.1 q.1.2 q.2) :=
  (Computable.cond (cFst.comp cFst) (cSnd.comp cFst) cSnd).of_eq fun q ↦ by
    cases q.1.1 <;> rfl

private lemma computableIn_trimmedSigmaTwoItem :
    ComputableIn {jOrcl} (fun q : (ℕ × ℕ) × ℕ ↦ trimmedSigmaTwoItem q.1.1 q.1.2 q.2) := by
  have hargs : ComputableIn {jOrcl} (fun r : (ℕ × ℕ) × ℕ ↦ ((r.1.1, r.1.2 + 1), r.2)) :=
    ((ciFst.comp ciFst).pair (cAdd.computableIn.comp
      ((ciSnd.comp ciFst).pair (ComputableIn.const 1)))).pair ciSnd
  have hL :=
    computable_sigmaTwoFinList.computableIn.comp (hargs.pair (computableIn_sGood.comp hargs))
  have hb := computable_sigmaTwoBudgetBool.computableIn.comp
    ((hL.pair (ciSnd.comp ciFst)).pair ciSnd)
  exact computableIn_of_eq (computable_condListBool.computableIn.comp
    ((hb.pair hL).pair (ComputableIn.const ([] : List (List Bool))))) fun _ ↦ rfl

private lemma computableIn_trimmedSigmaTwoStageList :
    ComputableIn {jOrcl} (fun q : (ℕ × ℕ) × ℕ ↦ trimmedSigmaTwoStageList q.1.1 q.1.2 q.2) :=
  (computableIn_range_flatMap computableIn_trimmedSigmaTwoItem).of_eq fun _ ↦ rfl

/-- Stage-trimmed $\Sigma^0_2$ open set generated by code `e` at level `r`. -/
noncomputable def trimmedSigmaTwoOpen (e r : ℕ) : Set (ℕ → Bool) :=
  ⋃ M : ℕ, ⋃ ρ ∈ trimmedSigmaTwoStageList e r M, wordCylinder ρ

/-- Universal uniform lightface $\Sigma^0_2$ test `U₂ m = ⋃ e, trimmedSigmaTwoOpen e (m + e + 1)`.
-/
@[expose] noncomputable def universalSigmaTwoTest (m : ℕ) : Set (ℕ → Bool) :=
  ⋃ e : ℕ, trimmedSigmaTwoOpen e (m + e + 1)

/-- Definitional unfolding of `universalSigmaTwoTest`. -/
theorem universalSigmaTwoTest_def (m : ℕ) :
    universalSigmaTwoTest m = ⋃ e : ℕ, trimmedSigmaTwoOpen e (m + e + 1) := rfl

private lemma tsum_two_inv_ennreal_shift (k : ℕ) : (∑' j : ℕ, inv2 ^ (k + j + 1)) = inv2 ^ k := by
  have htsum : (∑' j : ℕ, inv2 ^ j) = 2 := by
    rw [ENNReal.tsum_geometric,
      ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm, inv_inv]
  rw [show (∑' j : ℕ, inv2 ^ (k + j + 1)) = (inv2 ^ k * inv2) * ∑' j : ℕ, inv2 ^ j by
      rw [← ENNReal.tsum_mul_left]; congr 1; ext j; ring,
    htsum, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

private lemma fairCoinMeasure_trimmedSigmaTwoOpen_le (e r : ℕ) :
    fairCoinMeasure (trimmedSigmaTwoOpen e r) ≤ inv2 ^ r := by
  let A : ℕ → Set (ℕ → Bool) := fun N ↦ ⋃ ρ ∈ trimmedSigmaTwoItem e r N, wordCylinder ρ
  let bud : ℕ → Bool := fun N ↦
    sigmaTwoBudgetBool (sigmaTwoFinList e (r + 1) N (sGood e (r + 1) N)) r N
  have h2inv1 : inv2 ≤ 1 := ENNReal.inv_le_one.mpr (by norm_num)
  have hstep_le : ∀ M : ℕ, fairCoinMeasure
      (⋃ ρ ∈ trimmedSigmaTwoStageList e r M, wordCylinder ρ) ≤ inv2 ^ r := fun M ↦ by
    have hstage_eq : (⋃ ρ ∈ trimmedSigmaTwoStageList e r M, wordCylinder ρ) =
        ⋃ N ∈ Finset.range M, A N := by
      ext X; simp only [trimmedSigmaTwoStageList, A, List.mem_flatMap, List.mem_range,
        Finset.mem_range, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨ρ, ⟨N, hN, hρ⟩, hX⟩ ↦ ⟨N, hN, ρ, hρ, hX⟩,
        fun ⟨N, hN, ρ, hρ, hX⟩ ↦ ⟨ρ, ⟨N, hN, hρ⟩, hX⟩⟩
    rw [hstage_eq]; by_cases hex : ∃ N ∈ Finset.range M, bud N = true
    · classical
      let S := (Finset.range M).filter fun N ↦ bud N = true
      have hSne : S.Nonempty := let ⟨N, hNM, hNb⟩ := hex; ⟨N, Finset.mem_filter.mpr ⟨hNM, hNb⟩⟩
      let N₀ := S.max' hSne
      have hN₀_bud : bud N₀ = true := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hAN_eq : ∀ N, bud N = true → A N = sigmaTwoKSet e (r + 1) N (sGood e (r + 1) N) :=
        fun N hNb ↦ by simp [A, trimmedSigmaTwoItem, bud, hNb, sigmaTwoKSet]
      have hsub_cov : (⋃ N ∈ Finset.range M, A N) ⊆ A N₀ ∪ ⋃ N ∈ Finset.range N₀, (A N \ A N₀) :=
        fun X hX ↦ by
          rcases Set.mem_iUnion₂.mp hX with ⟨N, hNM, hXN⟩; by_cases hXb : bud N = true
          · rcases eq_or_lt_of_le (Finset.le_max' S N (Finset.mem_filter.mpr ⟨hNM, hXb⟩)) with
              heqN | hltN₀
            · change N = N₀ at heqN; exact Or.inl (heqN ▸ hXN)
            · exact by_cases (fun h : X ∈ A N₀ ↦ Or.inl h)
                (fun h ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨N, Finset.mem_range.mpr hltN₀, hXN, h⟩))
          · simp [A, trimmedSigmaTwoItem, bud, hXb] at hXN
      have hAN₀_le : fairCoinMeasure (A N₀) ≤ inv2 ^ (r + 1) + inv2 ^ (r + 3) :=
        (hAN_eq N₀ hN₀_bud) ▸ (sigmaTwoBudgetBool_eq_true_iff.mp hN₀_bud).trans
          (add_le_add le_rfl (pow_le_pow_of_le_one bot_le h2inv1 (by omega)))
      have herr_le : ∀ N ∈ Finset.range N₀, fairCoinMeasure (A N \ A N₀) ≤ inv2 ^ (r + N + 3) :=
        fun N hN ↦ by
          have hltN₀ : N < N₀ := Finset.mem_range.mp hN; by_cases hNb : bud N = true
          · let s' := max (sGood e (r + 1) N) (sGood e (r + 1) N₀)
            have hsub_diff : A N \ A N₀ ⊆
                sigmaTwoKSet e (r + 1) N (sGood e (r + 1) N) \ sigmaTwoKSet e (r + 1) N s' := by
              rw [hAN_eq N hNb, hAN_eq N₀ hN₀_bud]
              exact Set.sdiff_subset_sdiff_right
                (sigmaTwoKSet_anti_of_le hltN₀.le (le_max_right _ _))
            have hsdiff := measure_sdiff
              (s₁ := sigmaTwoKSet e (r + 1) N (sGood e (r + 1) N))
              (s₂ := sigmaTwoKSet e (r + 1) N s')
              (sigmaTwoKSet_anti_of_le le_rfl (le_max_left _ _))
              (MeasurableSet.biUnion (Set.to_countable _)
                fun ρ _ ↦ measurableSet_wordCylinder ρ).nullMeasurableSet
              (measure_ne_top fairCoinMeasure _)
            have hstep1 : fairCoinMeasure (sigmaTwoKSet e (r + 1) N (sGood e (r + 1) N)) ≤
                fairCoinMeasure (sigmaTwoKSet e (r + 1) N s') + inv2 ^ (r + N + 3) :=
              (goodStepAux_eq_true_iff.mp (goodApprox_sGood e (r + 1) N s' (le_max_left _ _))).trans
                (add_le_add le_rfl (by rw [show (r + 1) + N + 3 = (r + N + 3) + 1 by omega]
                                       exact pow_le_pow_of_le_one bot_le h2inv1 (Nat.le_succ _)))
            exact (measure_mono hsub_diff).trans
              (hsdiff.le.trans (tsub_le_iff_right.mpr (hstep1.trans_eq (add_comm _ _))))
          · simp [A, trimmedSigmaTwoItem, bud, hNb]
      have hsum_err : (∑ N ∈ Finset.range N₀, inv2 ^ (r + N + 3)) ≤ inv2 ^ (r + 2) := by
        rw [show (∑ N ∈ Finset.range N₀, inv2 ^ (r + N + 3)) =
              ∑ N ∈ Finset.range N₀, inv2 ^ ((r + 2) + N + 1) from
            Finset.sum_congr rfl fun N _ ↦ by congr 1; omega, ← tsum_two_inv_ennreal_shift (r + 2)]
        exact Summable.sum_le_tsum (Finset.range N₀) (fun _ _ ↦ bot_le) CompleteLattice.summable
      have h2m : ∀ k : ℕ, inv2 ^ k = 2 * inv2 ^ (k + 1) := fun k ↦ by
        rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]
      have h78 : inv2 ^ (r + 1) + inv2 ^ (r + 3) + inv2 ^ (r + 2) ≤ inv2 ^ r := by
        have h1 : inv2 ^ (r + 1) = 4 * inv2 ^ (r + 3) := by rw [h2m (r + 1), h2m (r + 2)]; ring
        rw [h1, h2m (r + 2), h2m r, h1, show (4 : ℝ≥0∞) * inv2 ^ (r + 3) + inv2 ^ (r + 3) +
          2 * inv2 ^ (r + 3) = 7 * inv2 ^ (r + 3) by ring,
          show (2 : ℝ≥0∞) * (4 * inv2 ^ (r + 3)) = 8 * inv2 ^ (r + 3) by ring]
        exact mul_le_mul_left (by norm_num) _
      exact (measure_mono hsub_cov).trans ((measure_union_le _ _).trans
        ((add_le_add_right (measure_biUnion_finset_le _ _) _).trans
        ((add_le_add hAN₀_le (Finset.sum_le_sum herr_le)).trans
        ((add_le_add_right hsum_err _).trans h78))))
    · push Not at hex
      have hemp : (⋃ N ∈ Finset.range M, A N) = ∅ := by
        ext X; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_empty_iff_false,
          iff_false, not_exists, not_and]
        exact fun N hNM ↦ by simp [A, trimmedSigmaTwoItem, bud,
          Bool.eq_false_iff.mpr (hex N (Finset.mem_range.mpr hNM))]
      rw [hemp, measure_empty]; exact bot_le
  have hmono : Monotone (fun M : ℕ ↦ ⋃ ρ ∈ trimmedSigmaTwoStageList e r M, wordCylinder ρ) :=
    fun _ _ hle _ hX ↦ by
      rcases Set.mem_iUnion₂.mp hX with ⟨ρ, hρ, hXρ⟩
      rcases List.mem_flatMap.mp hρ with ⟨N, hN, hρN⟩
      exact Set.mem_iUnion₂.mpr ⟨ρ, List.mem_flatMap.mpr
        ⟨N, List.mem_range.mpr (by have := List.mem_range.mp hN; omega), hρN⟩, hXρ⟩
  dsimp only [trimmedSigmaTwoOpen]; rw [hmono.measure_iUnion]; exact iSup_le hstep_le

/-- `universalSigmaTwoTest` is a uniform lightface $\Sigma^0_2$ sequence. -/
theorem isUniformLightfaceSigma0_universalSigmaTwoTest :
    IsUniformLightfaceSigma0 2 universalSigmaTwoTest := by
  let Z := (∅ : Set ℕ).jump
  have harg : Computable (fun q : (ℕ × (ℕ × ℕ)) × ℕ ↦ ((q.1.2.1, q.1.1 + q.1.2.1 + 1), q.1.2.2)) :=
    ((cFst.comp (cSnd.comp cFst)).pair (cAdd.comp
      (cAdd.comp (cFst.comp cFst) (cFst.comp (cSnd.comp cFst))) (Computable.const 1))).pair
      (cSnd.comp (cSnd.comp cFst))
  have hmem1 : IsSigma Z 1 (fun q : (ℕ × (ℕ × ℕ)) × ℕ ↦
      (decode (α := List Bool) q.2).isSome = true ∧ (decode (α := List Bool) q.2).getD [] ∈
          trimmedSigmaTwoStageList q.1.2.1 (q.1.1 + q.1.2.1 + 1) q.1.2.2) := by
    have hl := computableIn_trimmedSigmaTwoStageList.comp harg.computableIn
    have hdec : ComputableIn {Z.oracle} (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ decode (α := List Bool) q.2) :=
      (cDec (α := List Bool)).computableIn.comp ciSnd
    have hget := (pGetD (α := List Bool)).to_comp.computableIn.comp
      (hdec.pair (ComputableIn.const ([] : List Bool)))
    have hexMem : Computable (fun p : List (List Bool) × List Bool ↦ decide (p.2 ∈ p.1)) :=
      ((PrimrecRel.exists_mem_list (Primrec.eq (α := List Bool))).decide.to_comp).of_eq
        fun _ ↦ by simp
    exact (isSigma_zero_iff.mpr ⟨_, cAnd.computableIn.comp ((cIsSome.computableIn.comp hdec).pair
      (hexMem.computableIn.comp (hl.pair hget))), fun _ ↦ by simp⟩).one_of_zero
  have hdec0 := (pDec (α := List Bool)).comp
    (pSnd.comp (pFst (α := (ℕ × ℕ × ℕ) × ℕ) (β := List Bool)))
  have h0 : IsUniformLightfaceSigma0 0 (fun q : (ℕ × (ℕ × ℕ)) × ℕ ↦
      wordCylinder ((decode (α := List Bool) q.2).getD [])) :=
    ⟨fun q ↦ ((decode (α := List Bool) q.2).getD []).length,
      fun r ↦ decide (r.2 = (decode (α := List Bool) r.1.2).getD []),
      cLen.comp (cGetD.comp ((cDec.comp cSnd).pair (Computable.const ([] : List Bool)))),
      (pEq.comp pSnd (pGetD.comp hdec0 (Primrec.const ([] : List Bool)))).to_comp,
      fun q X ↦ by simp [mem_wordCylinder_iff_prefixWord, eq_comm]⟩
  have hfam : IsUniformLightfaceSigma0 2 (fun p : ℕ × (ℕ × ℕ) ↦
      ⋃ ρ ∈ trimmedSigmaTwoStageList p.2.1 (p.1 + p.2.1 + 1) p.2.2, wordCylinder ρ) := by
    refine ((h0.of_le (Nat.zero_le 2)).inter (isUniformLightfaceSigma0_of_isSigma_empty
        (PaperLib.ArithmeticalHierarchy.isSigma_two_iff_isSigma_one_jump.mpr
          hmem1))).iUnion_nat_pos.of_eq fun p ↦ ?_
    ext X; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨m, hX, hdec, hm⟩ ↦ by cases hd : decode (α := List Bool) m with
        | none => simp [hd] at hdec
        | some ρ => simp only [hd, Option.getD_some] at hX hm; exact ⟨ρ, hm, hX⟩,
      fun ⟨ρ, hρ, hX⟩ ↦ ⟨encode ρ, by simpa [encodek] using hX, by simp [encodek],
        by simpa [encodek] using hρ⟩⟩
  refine (hfam.preimage (cFst.pair ((cFst.comp (cUnp.comp cSnd)).pair
      (cSnd.comp (cUnp.comp cSnd))))).iUnion_nat_pos.of_eq fun m ↦ ?_
  ext X; simp only [universalSigmaTwoTest_def, trimmedSigmaTwoOpen, Set.mem_iUnion]
  exact ⟨fun ⟨k, ρ, hρ, hX⟩ ↦ ⟨(Nat.unpair k).1, (Nat.unpair k).2, ρ, hρ, hX⟩,
    fun ⟨e, N, ρ, hρ, hX⟩ ↦ ⟨Nat.pair e N, ρ, by simpa using hρ, hX⟩⟩

/-- Every level `m` of `universalSigmaTwoTest` has fair-coin measure at most `2⁻¹ ^ m`. -/
theorem fairCoinMeasure_universalSigmaTwoTest_le (m : ℕ) :
    fairCoinMeasure (universalSigmaTwoTest m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
  (measure_iUnion_le _).trans ((CompleteLattice.summable.tsum_le_tsum
    (fun e ↦ fairCoinMeasure_trimmedSigmaTwoOpen_le e (m + e + 1))
    CompleteLattice.summable).trans_eq (tsum_two_inv_ennreal_shift m))

/-- Every uniform lightface $\Sigma^0_2$ test `G` is absorbed into `universalSigmaTwoTest` up to an
additive index shift: `∃ k, ∀ m, G (m + k) ⊆ universalSigmaTwoTest m`. -/
theorem subset_universalSigmaTwoTest_of_isUniformLightfaceSigma0_two
    {G : ℕ → Set (ℕ → Bool)} (hG : IsUniformLightfaceSigma0 2 G)
    (hmeas : ∀ m : ℕ, fairCoinMeasure (G m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) :
    ∃ k : ℕ, ∀ m : ℕ, G (m + k) ⊆ universalSigmaTwoTest m := by
  obtain ⟨H, hH, hGEq⟩ := hG; obtain ⟨W, hW, hHEq⟩ := (hH : IsUniformLightfaceSigma0 1 _)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hW
  let e := encode c; have hce := Denumerable.ofNat_encode c; refine ⟨e + 2, fun m X hX ↦ ?_⟩
  let r := m + e + 1; have hr1 : r + 1 = m + (e + 2) := by omega
  have hGr : G (r + 1) = sigmaTwoFam e (r + 1) := by
    rw [hGEq (r + 1), sigmaTwoFam]; refine Set.iUnion_congr fun k ↦ ?_
    have hk := congr_arg compl (hHEq (r + 1, k)); rw [compl_compl] at hk
    rw [hk]; congr 1; rw [sigmaTwoOpen, hce]; ext Y; simp only [Set.mem_iUnion, exists_prop]
    refine exists_congr fun σ ↦ and_congr_left fun _ ↦ ?_
    have ha := congr_fun hc (encode ((r + 1, k), σ))
    rw [ha, encodek, Part.coe_some, Part.bind_some]; dsimp only [Part.map]; rw [Part.dom_iff_mem]
    exact ⟨fun hWmem ↦ ⟨(), (Part.mem_assert_iff (p := W.1 ((r + 1, k), σ))).mpr
        ⟨hWmem, Part.mem_some ()⟩⟩,
      fun ⟨_, h⟩ ↦ ((Part.mem_assert_iff (p := W.1 ((r + 1, k), σ))).mp h).1⟩
  rw [← hr1, hGr] at hX; rcases Set.mem_iUnion.mp hX with ⟨N, hXN⟩
  have hK_inter : (⋂ s : ℕ, sigmaTwoKSet e (r + 1) N s) ⊆ sigmaTwoFam e (r + 1) := by
    intro Y hY; by_contra hnotFam
    simp only [sigmaTwoFam, Set.mem_iUnion, not_exists, sigmaTwoOpen] at hnotFam
    have hex_s : ∀ k ∈ Finset.range (N + 1), ∃ s_k : ℕ,
        Y ∈ ⋃ σ ∈ sigmaTwoRawOpenList e (r + 1) k s_k, wordCylinder σ := fun k _ ↦ by
      obtain ⟨σ, hdom, hYσ⟩ := by simpa using hnotFam k
      obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hw
      exact ⟨max t (encode σ), Set.mem_iUnion₂.mpr ⟨σ, mem_sigmaTwoRawOpenList_iff.mpr
        ⟨le_max_right _ _, Option.isSome_iff_exists.mpr
          ⟨w, Nat.Partrec.Code.evaln_mono (le_max_left _ _) ht⟩⟩, hYσ⟩⟩
    choose sOf hsOf using hex_s; let S :=
      (Finset.range (N + 1)).sup fun k ↦ if hk : k ∈ Finset.range (N + 1) then sOf k hk else 0
    have hYS := Set.mem_iInter.mp hY S
    simp only [sigmaTwoKSet, biUnion_sigmaTwoFinList, Set.mem_iUnion, Finset.mem_range,
      Set.mem_compl_iff, exists_prop] at hYS
    rcases hYS with ⟨k, hk, hnot⟩; have hk' : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr hk
    have hleS : sOf k hk' ≤ S := by
      have hsup := Finset.le_sup
        (f := fun j ↦ if hj : j ∈ Finset.range (N + 1) then sOf j hj else 0) hk'
      rwa [dite_eq_left hk'] at hsup
    rcases Set.mem_iUnion₂.mp (hsOf k hk') with ⟨τ, hτ, hYτ⟩
    obtain ⟨henc, his⟩ := mem_sigmaTwoRawOpenList_iff.mp hτ
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp his
    exact hnot ⟨τ, mem_sigmaTwoRawOpenList_iff.mpr
      ⟨henc.trans hleS, Option.isSome_iff_exists.mpr ⟨w, Nat.Partrec.Code.evaln_mono hleS hw⟩⟩, hYτ⟩
  have ht_K := tendsto_measure_iInter_atTop (s := fun s ↦ sigmaTwoKSet e (r + 1) N s)
    (fun s ↦ (MeasurableSet.biUnion (Set.to_countable _)
      fun ρ _ ↦ measurableSet_wordCylinder ρ).nullMeasurableSet)
    (fun _ _ hle ↦ sigmaTwoKSet_anti_of_le le_rfl hle) ⟨0, measure_ne_top fairCoinMeasure _⟩
  have h2inv1 : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by norm_num)
  have hbud : sigmaTwoBudgetBool (sigmaTwoFinList e (r + 1) N (sGood e (r + 1) N)) r N = true :=
    sigmaTwoBudgetBool_eq_true_iff.mpr (tsub_le_iff_right.mp ((ge_of_tendsto' ht_K fun s' ↦
      tsub_le_iff_right.mpr ((goodStepAux_eq_true_iff.mp (goodApprox_sGood e (r + 1) N
        (max (sGood e (r + 1) N) s') (le_max_left _ _))).trans (add_le_add
        (measure_mono (sigmaTwoKSet_anti_of_le le_rfl (le_max_right _ _)))
        (pow_le_pow_of_le_one bot_le h2inv1 (by omega))))).trans
      ((measure_mono hK_inter).trans (hGr ▸ hr1 ▸ hmeas (m + (e + 2))))))
  have hXK : X ∈ sigmaTwoKSet e (r + 1) N (sGood e (r + 1) N) := by
    simp only [sigmaTwoKSet, biUnion_sigmaTwoFinList, Set.mem_iUnion, Finset.mem_range,
      Set.mem_compl_iff, exists_prop]
    refine ⟨N, Nat.lt_succ_self N, fun ⟨σ, hσ, hXσ⟩ ↦ hXN ?_⟩
    obtain ⟨_, his⟩ := mem_sigmaTwoRawOpenList_iff.mp hσ
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp his; exact Set.mem_iUnion.mpr
      ⟨σ, Set.mem_iUnion.mpr ⟨Part.dom_iff_mem.mpr ⟨w, Nat.Partrec.Code.evaln_sound hw⟩, hXσ⟩⟩
  rw [universalSigmaTwoTest_def]; dsimp only [trimmedSigmaTwoOpen]
  rcases Set.mem_iUnion₂.mp hXK with ⟨ρ, hρ, hXρ⟩
  refine Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨N + 1, Set.mem_iUnion₂.mpr ⟨ρ, ?_, hXρ⟩⟩⟩
  change ρ ∈ trimmedSigmaTwoStageList e r (N + 1)
  simp only [trimmedSigmaTwoStageList, List.mem_flatMap, List.mem_range]
  exact ⟨N, Nat.lt_succ_self N, by simp only [trimmedSigmaTwoItem, hbud, ↓reduceIte]; exact hρ⟩

/-- Universal test characterization of $2$-randomness: `IsNRandom 2 X` holds iff `X` avoids
`⋂ m, universalSigmaTwoTest m`. -/
theorem isNRandom_two_iff_not_mem_universalSigmaTwoTest {X : ℕ → Bool} :
    IsNRandom 2 X ↔ X ∉ ⋂ m : ℕ, universalSigmaTwoTest m :=
  ⟨fun hX ↦ (isNRandom_def 2 X).mp hX universalSigmaTwoTest
      isUniformLightfaceSigma0_universalSigmaTwoTest fairCoinMeasure_universalSigmaTwoTest_le,
    fun hnot ↦ (isNRandom_def 2 X).mpr fun G hG hmeas hmem ↦ by
      obtain ⟨k, hk⟩ := subset_universalSigmaTwoTest_of_isUniformLightfaceSigma0_two hG hmeas
      exact hnot (Set.mem_iInter.mpr fun m ↦ hk m (Set.mem_iInter.mp hmem (m + k)))⟩

private theorem exists_isNRandom_two_witness :
    ∃ X : ℕ → Bool, IsNRandom 2 X ∧ IsLeftCEJumpSeq X ∧ IsDeltaThreeSeq X := by
  let f : ℕ → ℕ → List (List Bool) := fun e M ↦ trimmedSigmaTwoStageList e (e + 2) M
  have hf : ComputableIn {jOrcl} (fun q : ℕ × ℕ ↦ f q.1 q.2) :=
    computableIn_of_eq (computableIn_trimmedSigmaTwoStageList.comp
      ((ciFst.pair (cAdd.computableIn.comp (ciFst.pair (ComputableIn.const 2)))).pair ciSnd))
      fun _ ↦ rfl
  have hcomp : ComputableIn {jOrcl} (diagStageList f) := computableIn_diagStageList hf
  have hUeq : (⋃ s : ℕ, ⋃ σ ∈ diagStageList f s, wordCylinder σ) = universalSigmaTwoTest 1 := by
    rw [biUnion_diagStageList]; ext X
    simp only [f, universalSigmaTwoTest_def, trimmedSigmaTwoOpen, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨e, M, σ, hσ, hXσ⟩ ↦ ⟨e, M, σ, by rwa [show 1 + e + 1 = e + 2 by omega], hXσ⟩,
      fun ⟨e, M, σ, hσ, hXσ⟩ ↦ ⟨e, M, σ, by rwa [show e + 2 = 1 + e + 1 by omega], hXσ⟩⟩
  obtain ⟨X, hnotU, hleft, hdel3⟩ := exists_not_mem_iUnion_and_isLeftCEIn
    (O := jOrcl) hcomp (fun _ _ ↦ diagStageList_mono f)
    (hUeq ▸ lt_of_le_of_lt (fairCoinMeasure_universalSigmaTwoTest_le 1) (by norm_num))
    (fun Y hY k ↦ not_eventually_true_of_isMartinLofRandom
      ((isNRandom_two_iff_not_mem_universalSigmaTwoTest.mpr fun hmem ↦
        hY (hUeq ▸ Set.mem_iInter.mp hmem 1)).two_isMartinLofRandom) k)
  exact ⟨X, isNRandom_two_iff_not_mem_universalSigmaTwoTest.mpr fun hmem ↦
    hnotU (hUeq ▸ Set.mem_iInter.mp hmem 1), hleft, hdel3⟩

/-- **Existence of a left-$\emptyset'$-c.e. $2$-random sequence** (Theorem 3.4): there exists a
$2$-random sequence `X : ℕ → Bool` that is left-c.e. relative to $\emptyset'$ (`IsLeftCEJumpSeq X`).
-/
theorem exists_isNRandom_two_and_isLeftCEJumpSeq :
    ∃ X : ℕ → Bool, IsNRandom 2 X ∧ IsLeftCEJumpSeq X :=
  let ⟨X, h2, hleft, _⟩ := exists_isNRandom_two_witness; ⟨X, h2, hleft⟩

/-- **Existence of a $\Delta^0_3$ $2$-random sequence** (Theorem 3.4): there exists a $2$-random
sequence `X : ℕ → Bool` that is $\Delta^0_3$ (`IsDeltaThreeSeq X`). -/
theorem exists_isNRandom_two_and_isDeltaThreeSeq :
    ∃ X : ℕ → Bool, IsNRandom 2 X ∧ IsDeltaThreeSeq X :=
  let ⟨X, h2, _, hdel3⟩ := exists_isNRandom_two_witness; ⟨X, h2, hdel3⟩

end UniversalSigmaTwo

end Papers.arxiv_2402_08247
