module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan He, Charalambos D. Charalambous,
   Photios A. Stavrou, "A New Finite-Horizon Dynamic Programming Analysis of Nonanticipative
   Rate-Distortion Function for Markov Sources", arXiv:2411.11698 (v1),
   https://arxiv.org/abs/2411.11698. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11698.Defs
public import PaperLib.InformationTheory.RateDistortion.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Non-Degenerate `Fin 3` Zero-Delay Variable-Rate Code Witness

Non-degenerate two-stage ($n = 1$) `Fin 3` prefix-free zero-delay variable-rate coding witness
(`finThreeZeroDelayCode`, `\eqref{RDF-operational}`) with variable-length
codewords `[false]`, `[true, false]`, `[true, true]` on a dyadic Markov source, verifying
per-stage distortions (`0` and `1/8`), expected codeword lengths (`3/2` and `7/4`), and the
prefix-free Shannon entropy lower bound at every stage under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_11698.finThreeDyadicPMF`: dyadic PMF `(1/2, 1/4, 1/4)` on `Fin 3`.
- `Papers.arxiv_2411_11698.finThreeCodeword`,
  `Papers.arxiv_2411_11698.isPrefixFreeCode_finThreeCodeword`: variable-length prefix-free
  codebook on `Fin 3`.
- `Papers.arxiv_2411_11698.finThreeMarkovSource`,
  `Papers.arxiv_2411_11698.finThreeZeroDelayCode`: two-stage Markov source and zero-delay
  variable-rate code.
- `Papers.arxiv_2411_11698.finThreeZeroDelayCode_stageDistortion_zero`,
  `Papers.arxiv_2411_11698.finThreeZeroDelayCode_stageDistortion_one`,
  `Papers.arxiv_2411_11698.finThreeZeroDelayCode_entropy_le_rate`: exact stagewise distortion
  and operational rate checks (`\eqref{RDF-operational}`).

## Source correspondence

In `main.tex` (`arXiv:2411.11698v1`):
- `\label{fig:l-sc}`, `\eqref{RDF-operational}`: `finThreeCodeword`,
  `isPrefixFreeCode_finThreeCodeword`, `finThreeMarkovSource`, `finThreeZeroDelayCode`,
  `finThreeZeroDelayCode_stageDistortion_zero`, `finThreeZeroDelayCode_stageDistortion_one`,
  `finThreeZeroDelayCode_entropy_le_rate`.

## Formalization notes

None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_11698

section VariableRateCodeExample

private lemma eqRec_rfl {ι : Type*} (F : ι → Type*) {a : ι} (h : a = a) (x : F a) :
    (h ▸ x) = x := by
  have hr : h = rfl := Subsingleton.elim h rfl
  rw [hr]

/-- Dyadic probability mass function `(1/2, 1/4, 1/4)` on `Fin 3`. -/
def finThreeDyadicPMF : PMF (Fin 3) :=
  PMF.ofFintype ![2⁻¹, 4⁻¹, 4⁻¹] (by
    rw [Fin.sum_univ_three]
    have h22 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]; norm_num
    dsimp
    rw [add_assoc, ← h22, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one,
      ENNReal.inv_two_add_inv_two])

@[simp] lemma finThreeDyadicPMF_zero : finThreeDyadicPMF 0 = 2⁻¹ := rfl
@[simp] lemma finThreeDyadicPMF_one : finThreeDyadicPMF 1 = 4⁻¹ := rfl
@[simp] lemma finThreeDyadicPMF_two : finThreeDyadicPMF 2 = 4⁻¹ := rfl

private lemma toReal_finThreeDyadicPMF (i : Fin 3) :
    (finThreeDyadicPMF i).toReal = if i = 0 then 1 / 2 else 1 / 4 := by
  fin_cases i
  · simp [finThreeDyadicPMF]
  · change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
  · change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num

/-- Non-degenerate variable-length prefix-free binary codebook
`0 ↦ [false]`, `1 ↦ [true, false]`, `2 ↦ [true, true]` on `Fin 3`. -/
def finThreeCodeword : Fin 3 → List Bool :=
  ![[false], [true, false], [true, true]]

theorem isPrefixFreeCode_finThreeCodeword : IsPrefixFreeCode finThreeCodeword :=
  isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ by
    fin_cases i <;> fin_cases j <;> simp [finThreeCodeword] at ht ⊢

/-- Two-stage ($n = 1$) inhomogeneous Markov source on `Fin 3`: $X_0 \sim (1/2, 1/4, 1/4)$,
transitioning via $(1/2, 1/4, 1/4)$ from $x_0 = 0$ and staying fixed at $x_0 \in \{1, 2\}$. -/
def finThreeMarkovSource : MarkovSource 1 (fun _ ↦ Fin 3) where
  init := finThreeDyadicPMF
  step _ xPrev := if xPrev = 0 then finThreeDyadicPMF else PMF.pure xPrev

/-- Non-degenerate two-stage zero-delay variable-rate code (`\eqref{RDF-operational}`) on `Fin
3` using variable-length prefix-free codewords `finThreeCodeword`,
encoding losslessly at $t = 0$ and quantizing `2 ↦ 1` at $t = 1$ whenever $M_0 = 0$. -/
def finThreeZeroDelayCode :
    ZeroDelayVariableRateCode 1 (fun _ ↦ Fin 3) (fun _ ↦ Fin 3) where
  Msg := fun _ ↦ Fin 3
  msgFintype := fun _ ↦ inferInstance
  msgNonempty := fun _ ↦ inferInstance
  codeword := fun _ ↦ finThreeCodeword
  prefixFree := fun _ ↦ isPrefixFreeCode_finThreeCodeword
  encInit := PMF.pure
  encStep _ mx := PMF.pure (if mx.1.last = 0 ∧ mx.2.last = 2 then 1 else mx.2.last)
  decInit := PMF.pure
  decStep _ mNew := PMF.pure mNew.last

private lemma finThree_stepAt_zero (x₀ x₁ : Fin 3) :
    finThreeMarkovSource.stepAt 0 x₀ x₁ =
      if x₀ = 0 then finThreeDyadicPMF x₁ else PMF.pure x₀ x₁ := by
  rw [MarkovSource.stepAt_of_lt _ (by norm_num : 0 < 1)]
  dsimp only [finThreeMarkovSource]
  by_cases hx : x₀ = 0 <;> simp [hx]

private lemma finThree_encStepAt_zero (m₀ x₀ x₁ m₁ : Fin 3) :
    finThreeZeroDelayCode.encStepAt 0 (m₀, (x₀, x₁)) m₁ =
      PMF.pure (if m₀ = 0 ∧ x₁ = 2 then (1 : Fin 3) else x₁) m₁ := by
  let mx : PrefixTuple (n := 1) finThreeZeroDelayCode.Msg 0 ×
      PrefixTuple (n := 1) (fun _ ↦ Fin 3) 1 := (m₀, (x₀, x₁))
  let m₁' : finThreeZeroDelayCode.Msg (stageFin 1 1) := m₁
  change finThreeZeroDelayCode.encStepAt 0 mx m₁' = _
  rw [ZeroDelayVariableRateCode.encStepAt_of_lt finThreeZeroDelayCode (k := 0)
      Nat.zero_lt_one mx]
  have hg : ∀ (b : Fin 2) (hb : b = (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ)
      (p : PMF (finThreeZeroDelayCode.Msg (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ))
      (m : finThreeZeroDelayCode.Msg b) (m0 : Fin 3),
      HEq m m0 → (hb.symm ▸ p) m = p m0 := by
    rintro _ rfl _ _ _ hm
    cases eq_of_heq hm
    rfl
  rw [hg (stageFin 1 (0 + 1)) (stageFin_succ (n := 1) ⟨0, Nat.zero_lt_one⟩)
    (finThreeZeroDelayCode.encStep ⟨0, Nat.zero_lt_one⟩ mx) m₁' m₁ HEq.rfl]
  rfl

private lemma finThree_decStepAt_zero (m₀ m₁ y₁ : Fin 3) :
    finThreeZeroDelayCode.decStepAt 0 (m₀, m₁) y₁ = PMF.pure m₁ y₁ := by
  let mn : PrefixTuple (n := 1) finThreeZeroDelayCode.Msg 1 := (m₀, m₁)
  change finThreeZeroDelayCode.decStepAt 0 mn y₁ = _
  rw [ZeroDelayVariableRateCode.decStepAt_of_lt finThreeZeroDelayCode (k := 0)
      Nat.zero_lt_one mn]
  have hg : ∀ (b : Fin 2) (hb : b = (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ)
      (p : PMF ((fun _ : Fin 2 ↦ Fin 3) (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ)),
      (hb.symm ▸ p) y₁ = p y₁ := by
    rintro _ rfl _; rfl
  rw [hg (stageFin 1 (0 + 1)) (stageFin_succ (n := 1) ⟨0, Nat.zero_lt_one⟩)]
  rfl

private lemma finThree_jointPrefix_zero (x₀ m₀ y₀ : Fin 3) :
    finThreeZeroDelayCode.jointPrefixPMF finThreeMarkovSource 0 (x₀, m₀, y₀) =
      if m₀ = x₀ ∧ y₀ = x₀ then finThreeDyadicPMF x₀ else 0 := by
  rw [ZeroDelayVariableRateCode.jointPrefixPMF_zero]
  change (channelJointPMF finThreeMarkovSource.init (fun x ↦
    channelJointPMF (PMF.pure x) (PMF.pure : DiscreteChannel (Fin 3) (Fin 3))))
    (x₀, (m₀, y₀)) = _
  rw [channelJointPMF_apply, channelJointPMF_apply]
  dsimp only [finThreeMarkovSource]
  simp_rw [PMF.pure_apply]
  by_cases hm : m₀ = x₀
  · by_cases hy : y₀ = x₀ <;> simp [hm, hy]
  · simp [hm]

private lemma finThree_jointPrefix_one (x₀ x₁ m₀ m₁ y₀ y₁ : Fin 3) :
    finThreeZeroDelayCode.jointPrefixPMF finThreeMarkovSource 1
        ((x₀, x₁), (m₀, m₁), (y₀, y₁)) =
      if m₀ = x₀ ∧ y₀ = x₀ ∧ m₁ = (if x₀ = 0 ∧ x₁ = 2 then 1 else x₁) ∧ y₁ = m₁ then
        finThreeDyadicPMF x₀ * (if x₀ = 0 then finThreeDyadicPMF x₁ else PMF.pure x₀ x₁)
      else 0 := by
  have hsucc := ZeroDelayVariableRateCode.jointPrefixPMF_succ_apply finThreeZeroDelayCode
    finThreeMarkovSource 0 (x₀ : PrefixTuple (n := 1) (fun _ ↦ Fin 3) 0) x₁
    (m₀ : PrefixTuple (n := 1) finThreeZeroDelayCode.Msg 0) m₁
    (y₀ : PrefixTuple (n := 1) (fun _ ↦ Fin 3) 0) y₁
  change finThreeZeroDelayCode.jointPrefixPMF finThreeMarkovSource (0 + 1)
    (PrefixTuple.cons (x₀ : PrefixTuple (n := 1) (fun _ ↦ Fin 3) 0) x₁,
     PrefixTuple.cons (m₀ : PrefixTuple (n := 1) finThreeZeroDelayCode.Msg 0) m₁,
     PrefixTuple.cons (y₀ : PrefixTuple (n := 1) (fun _ ↦ Fin 3) 0) y₁) = _
  rw [hsucc]
  change finThreeZeroDelayCode.jointPrefixPMF finThreeMarkovSource 0 (x₀, m₀, y₀) *
    (finThreeMarkovSource.stepAt 0 x₀ x₁ *
      (finThreeZeroDelayCode.encStepAt 0 (m₀, (x₀, x₁)) m₁ *
        finThreeZeroDelayCode.decStepAt 0 (m₀, m₁) y₁)) = _
  rw [finThree_jointPrefix_zero, finThree_stepAt_zero, finThree_encStepAt_zero,
    finThree_decStepAt_zero]
  simp only [PMF.pure_apply]
  by_cases hm0 : m₀ = x₀
  · by_cases hy0 : y₀ = x₀
    · by_cases hm1 : m₁ = (if x₀ = 0 ∧ x₁ = 2 then 1 else x₁)
      · by_cases hy1 : y₁ = m₁ <;> simp [hm0, hy0, hm1, hy1]
      · simp [hm0, hy0, hm1]
    · simp [hm0, hy0]
  · simp [hm0]

private def finThreeTupleEquiv0 :
    (PrefixTuple (n := 1) (fun _ ↦ Fin 3) (0 : Fin 2).1 ×
      PrefixTuple (n := 1) finThreeZeroDelayCode.Msg (0 : Fin 2).1 ×
      PrefixTuple (n := 1) (fun _ ↦ Fin 3) (0 : Fin 2).1) ≃ Fin 3 × Fin 3 × Fin 3 :=
  Equiv.refl _

private def finThreeTupleEquiv1 :
    (PrefixTuple (n := 1) (fun _ ↦ Fin 3) (1 : Fin 2).1 ×
      PrefixTuple (n := 1) finThreeZeroDelayCode.Msg (1 : Fin 2).1 ×
      PrefixTuple (n := 1) (fun _ ↦ Fin 3) (1 : Fin 2).1) ≃
      (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) :=
  Equiv.refl _

private lemma finThree_jointPrefix_zero_pt
    (b : PrefixTuple (n := 1) (fun _ ↦ Fin 3) (0 : Fin 2).1 ×
         PrefixTuple (n := 1) finThreeZeroDelayCode.Msg (0 : Fin 2).1 ×
         PrefixTuple (n := 1) (fun _ ↦ Fin 3) (0 : Fin 2).1) :
    finThreeZeroDelayCode.jointPrefixPMF finThreeMarkovSource (0 : Fin 2).1 b =
      let p := finThreeTupleEquiv0 b
      if p.2.1 = p.1 ∧ p.2.2 = p.1 then finThreeDyadicPMF p.1 else 0 :=
  finThree_jointPrefix_zero b.1 b.2.1 b.2.2

private lemma finThree_jointPrefix_one_pt
    (b : PrefixTuple (n := 1) (fun _ ↦ Fin 3) (1 : Fin 2).1 ×
         PrefixTuple (n := 1) finThreeZeroDelayCode.Msg (1 : Fin 2).1 ×
         PrefixTuple (n := 1) (fun _ ↦ Fin 3) (1 : Fin 2).1) :
    finThreeZeroDelayCode.jointPrefixPMF finThreeMarkovSource (1 : Fin 2).1 b =
      let p := finThreeTupleEquiv1 b
      if p.2.1.1 = p.1.1 ∧ p.2.2.1 = p.1.1 ∧
          p.2.1.2 = (if p.1.1 = 0 ∧ p.1.2 = 2 then 1 else p.1.2) ∧
          p.2.2.2 = p.2.1.2 then
        finThreeDyadicPMF p.1.1 *
          (if p.1.1 = 0 then finThreeDyadicPMF p.1.2 else PMF.pure p.1.1 p.1.2)
      else 0 :=
  finThree_jointPrefix_one b.1.1 b.1.2 b.2.1.1 b.2.1.2 b.2.2.1 b.2.2.2

theorem finThreeZeroDelayCode_stageDistortion_zero :
    finThreeZeroDelayCode.stageDistortion finThreeMarkovSource
      (fun _ ↦ hammingDistortion (Fin 3)) 0 = 0 := by
  let _ := finThreeZeroDelayCode.msgFintype
  rw [ZeroDelayVariableRateCode.stageDistortion_def, Fintype.sum_prod_type]
  have hp0 (x y : Fin 3) :
      finThreeZeroDelayCode.stagePairPMF finThreeMarkovSource 0 (x, y) =
        if x = y then finThreeDyadicPMF x else 0 := by
    rw [ZeroDelayVariableRateCode.stagePairPMF_def, PMF.map_apply, tsum_fintype,
      Fintype.sum_equiv finThreeTupleEquiv0 _ (fun p ↦
        if (x, y) = (p.1, p.2.2) then
          if p.2.1 = p.1 ∧ p.2.2 = p.1 then finThreeDyadicPMF p.1 else 0
        else 0)
        (fun b ↦ by
          rw [finThree_jointPrefix_zero_pt b,
            eqRec_rfl (fun _ : Fin 2 ↦ Fin 3) (stageFin_val_of_lt 0),
            eqRec_rfl (fun _ : Fin 2 ↦ Fin 3) (stageFin_val_of_lt 0)]
          exact ite_congr (propext Iff.rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))]
    simp_rw [Fintype.sum_prod_type]
    fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_three]
  simp_rw [hp0, hammingDistortion_def]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hxy : x = y <;> simp [hxy]

theorem finThreeZeroDelayCode_stageDistortion_one :
    finThreeZeroDelayCode.stageDistortion finThreeMarkovSource
      (fun _ ↦ hammingDistortion (Fin 3)) 1 = 1 / 8 := by
  let _ := finThreeZeroDelayCode.msgFintype
  rw [ZeroDelayVariableRateCode.stageDistortion_def, Fintype.sum_prod_type]
  have hp1_pair (x₁ y₁ : Fin 3) :
      finThreeZeroDelayCode.stagePairPMF finThreeMarkovSource 1 (x₁, y₁) =
        ∑ x₀ : Fin 3, ∑ m₀ : Fin 3, ∑ m₁ : Fin 3, ∑ y₀ : Fin 3,
          if m₀ = x₀ ∧ y₀ = x₀ ∧ m₁ = (if x₀ = 0 ∧ x₁ = 2 then 1 else x₁) ∧ y₁ = m₁ then
            finThreeDyadicPMF x₀ * (if x₀ = 0 then finThreeDyadicPMF x₁ else PMF.pure x₀ x₁)
          else 0 := by
    rw [ZeroDelayVariableRateCode.stagePairPMF_def, PMF.map_apply, tsum_fintype,
      Fintype.sum_equiv finThreeTupleEquiv1 _ (fun p ↦
        if (x₁, y₁) = (p.1.2, p.2.2.2) then
          if p.2.1.1 = p.1.1 ∧ p.2.2.1 = p.1.1 ∧
              p.2.1.2 = (if p.1.1 = 0 ∧ p.1.2 = 2 then 1 else p.1.2) ∧ p.2.2.2 = p.2.1.2 then
            finThreeDyadicPMF p.1.1 *
              (if p.1.1 = 0 then finThreeDyadicPMF p.1.2 else PMF.pure p.1.1 p.1.2)
          else 0
        else 0)
        (fun b ↦ by
          rw [finThree_jointPrefix_one_pt b,
            eqRec_rfl (fun _ : Fin 2 ↦ Fin 3) (stageFin_val_of_lt 1),
            eqRec_rfl (fun _ : Fin 2 ↦ Fin 3) (stageFin_val_of_lt 1)]
          exact ite_congr (propext Iff.rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [Finset.sum_eq_single x₁]
    · refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦
        Finset.sum_congr rfl fun y₀ _ ↦ ?_
      rw [Finset.sum_eq_single y₁]
      · simp
      · intro y' _ hy'; simp [hy'.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro x' _ hx'
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx'.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hp1_val (x₁ y₁ : Fin 3) (hxy : x₁ ≠ y₁) :
      (finThreeZeroDelayCode.stagePairPMF finThreeMarkovSource 1 (x₁, y₁)).toReal =
        if x₁ = 2 ∧ y₁ = 1 then 1 / 8 else 0 := by
    rw [hp1_pair]
    fin_cases x₁ <;> fin_cases y₁ <;> simp at hxy ⊢
    all_goals simp [Fin.sum_univ_three, ENNReal.toReal_mul]
    norm_num
  simp only [Fin.sum_univ_three, hammingDistortion_def]
  simp only [Fin.isValue, ↓reduceIte, mul_zero, add_zero, zero_add]
  rw [hp1_val 0 1 (by decide), hp1_val 0 2 (by decide), hp1_val 1 0 (by decide),
    hp1_val 1 2 (by decide), hp1_val 2 0 (by decide), hp1_val 2 1 (by decide)]
  norm_num

theorem finThreeZeroDelayCode_entropy_le_rate :
    (finThreeZeroDelayCode.stageExpectedRateAt finThreeMarkovSource 0 = 3 / 2) ∧
    (finThreeZeroDelayCode.stageExpectedRateAt finThreeMarkovSource 1 = 7 / 4) ∧
    (∀ t : Fin 2,
      let _ := finThreeZeroDelayCode.msgFintype t
      pmfEntropyBase 2 (finThreeZeroDelayCode.stageMsgPMF finThreeMarkovSource t) ≤
        finThreeZeroDelayCode.stageExpectedRateAt finThreeMarkovSource t) := by
  let _ := finThreeZeroDelayCode.msgFintype
  have hm0 (m : Fin 3) :
      finThreeZeroDelayCode.stageMsgPMF finThreeMarkovSource 0 m = finThreeDyadicPMF m := by
    let m' : finThreeZeroDelayCode.Msg 0 := m
    change (finThreeZeroDelayCode.stageMsgPMF finThreeMarkovSource 0) m' = _
    rw [ZeroDelayVariableRateCode.stageMsgPMF_def, PMF.map_apply, tsum_fintype,
      Fintype.sum_equiv finThreeTupleEquiv0 _ (fun p ↦
        if m = p.2.1 then
          if p.2.1 = p.1 ∧ p.2.2 = p.1 then finThreeDyadicPMF p.1 else 0
        else 0)
        (fun b ↦ by
          rw [finThree_jointPrefix_zero_pt b]
          refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
          rw [eqRec_rfl finThreeZeroDelayCode.Msg (stageFin_val_of_lt 0)]
          rfl)]
    simp_rw [Fintype.sum_prod_type]
    fin_cases m <;> simp [Fin.sum_univ_three]
  have hm1 (m₁ : Fin 3) :
      finThreeZeroDelayCode.stageMsgPMF finThreeMarkovSource 1 m₁ =
        ∑ x₀ : Fin 3, ∑ x₁ : Fin 3,
          if m₁ = (if x₀ = 0 ∧ x₁ = 2 then 1 else x₁) then
            finThreeDyadicPMF x₀ * (if x₀ = 0 then finThreeDyadicPMF x₁ else PMF.pure x₀ x₁)
          else 0 := by
    let m₁' : finThreeZeroDelayCode.Msg 1 := m₁
    change (finThreeZeroDelayCode.stageMsgPMF finThreeMarkovSource 1) m₁' = _
    rw [ZeroDelayVariableRateCode.stageMsgPMF_def, PMF.map_apply, tsum_fintype,
      Fintype.sum_equiv finThreeTupleEquiv1 _ (fun p ↦
        if m₁ = p.2.1.2 then
          if p.2.1.1 = p.1.1 ∧ p.2.2.1 = p.1.1 ∧
              p.2.1.2 = (if p.1.1 = 0 ∧ p.1.2 = 2 then 1 else p.1.2) ∧ p.2.2.2 = p.2.1.2 then
            finThreeDyadicPMF p.1.1 *
              (if p.1.1 = 0 then finThreeDyadicPMF p.1.2 else PMF.pure p.1.1 p.1.2)
          else 0
        else 0)
        (fun b ↦ by
          rw [finThree_jointPrefix_one_pt b]
          refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
          rw [eqRec_rfl finThreeZeroDelayCode.Msg (stageFin_val_of_lt 1)]
          rfl)]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_eq_single x₀]
    · rw [Finset.sum_eq_single m₁]
      · rw [Finset.sum_eq_single x₀]
        · rw [Finset.sum_eq_single m₁]
          · simp
          · intro y₁ _ hy1; simp [hy1]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro y₀ _ hy0
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [hy0]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · intro m' _ hm'
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hm'.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro m0' _ hm0'
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hm0']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hr0 : finThreeZeroDelayCode.stageExpectedRateAt finThreeMarkovSource 0 = 3 / 2 := by
    rw [ZeroDelayVariableRateCode.stageExpectedRateAt_def,
      ZeroDelayVariableRateCode.stageExpectedRate_def, expectedCodeLength_def]
    change (∑ m : Fin 3,
      (finThreeZeroDelayCode.stageMsgPMF finThreeMarkovSource 0 m).toReal *
        ((finThreeCodeword m).length : ℝ)) = 3 / 2
    simp_rw [Fin.sum_univ_three, hm0, toReal_finThreeDyadicPMF]
    norm_num [finThreeCodeword]
  have hr1 : finThreeZeroDelayCode.stageExpectedRateAt finThreeMarkovSource 1 = 7 / 4 := by
    rw [ZeroDelayVariableRateCode.stageExpectedRateAt_def,
      ZeroDelayVariableRateCode.stageExpectedRate_def, expectedCodeLength_def]
    have hhalf : (2⁻¹ * 4⁻¹ + 2⁻¹ * 4⁻¹ + 4⁻¹ : ℝ≥0∞) = 2⁻¹ := by
      have h22 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
        rw [← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]; norm_num
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul, ← h22, ← add_mul,
        ENNReal.inv_two_add_inv_two, one_mul]
    have hto (m₁ : Fin 3) :
        (finThreeZeroDelayCode.stageMsgPMF finThreeMarkovSource 1 m₁).toReal =
          if m₁ = 0 then 1 / 4 else if m₁ = 1 then 1 / 2 else 1 / 4 := by
      rw [hm1]
      fin_cases m₁
      · have hv : (∑ x₀ : Fin 3, ∑ x₁ : Fin 3,
            if (0 : Fin 3) = (if x₀ = 0 ∧ x₁ = 2 then 1 else x₁) then
              finThreeDyadicPMF x₀ * (if x₀ = 0 then finThreeDyadicPMF x₁ else PMF.pure x₀ x₁)
            else 0) = 2⁻¹ * 2⁻¹ := by
          simp [Fin.sum_univ_three, PMF.pure_apply]
        change (∑ x₀ : Fin 3, ∑ x₁ : Fin 3,
            if (0 : Fin 3) = (if x₀ = 0 ∧ x₁ = 2 then 1 else x₁) then
              finThreeDyadicPMF x₀ * (if x₀ = 0 then finThreeDyadicPMF x₁ else PMF.pure x₀ x₁)
            else 0).toReal = _
        rw [hv, ENNReal.toReal_mul]; norm_num
      · have hv : (∑ x₀ : Fin 3, ∑ x₁ : Fin 3,
            if (1 : Fin 3) = (if x₀ = 0 ∧ x₁ = 2 then 1 else x₁) then
              finThreeDyadicPMF x₀ * (if x₀ = 0 then finThreeDyadicPMF x₁ else PMF.pure x₀ x₁)
            else 0) = 2⁻¹ * 4⁻¹ + 2⁻¹ * 4⁻¹ + 4⁻¹ := by
          simp [Fin.sum_univ_three, PMF.pure_apply, add_assoc]
        change (∑ x₀ : Fin 3, ∑ x₁ : Fin 3,
            if (1 : Fin 3) = (if x₀ = 0 ∧ x₁ = 2 then 1 else x₁) then
              finThreeDyadicPMF x₀ * (if x₀ = 0 then finThreeDyadicPMF x₁ else PMF.pure x₀ x₁)
            else 0).toReal = _
        rw [hv, hhalf]; norm_num
      · have hv : (∑ x₀ : Fin 3, ∑ x₁ : Fin 3,
            if (2 : Fin 3) = (if x₀ = 0 ∧ x₁ = 2 then 1 else x₁) then
              finThreeDyadicPMF x₀ * (if x₀ = 0 then finThreeDyadicPMF x₁ else PMF.pure x₀ x₁)
            else 0) = 4⁻¹ := by
          simp [Fin.sum_univ_three, PMF.pure_apply]
        change (∑ x₀ : Fin 3, ∑ x₁ : Fin 3,
            if (2 : Fin 3) = (if x₀ = 0 ∧ x₁ = 2 then 1 else x₁) then
              finThreeDyadicPMF x₀ * (if x₀ = 0 then finThreeDyadicPMF x₁ else PMF.pure x₀ x₁)
            else 0).toReal = _
        rw [hv]; norm_num
    change (∑ m : Fin 3,
      (finThreeZeroDelayCode.stageMsgPMF finThreeMarkovSource 1 m).toReal *
        ((finThreeCodeword m).length : ℝ)) = 7 / 4
    rw [Fin.sum_univ_three, hto 0, hto 1, hto 2]
    norm_num [finThreeCodeword]
  exact ⟨hr0, hr1, fun t ↦ finThreeZeroDelayCode.entropy_le_stageExpectedRateAt
    finThreeMarkovSource t⟩

end VariableRateCodeExample

end Papers.arxiv_2411_11698

end
