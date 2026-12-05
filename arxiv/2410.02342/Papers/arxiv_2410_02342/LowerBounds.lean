module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Tolga M. Duman, "Capacity
   Bounds for the Poisson-Repeat Channel", arXiv:2410.02342 (v1),
   https://arxiv.org/abs/2410.02342. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02342.PoissonEntropy

import Mathlib.Data.List.OfFn

/-!
# Capacity Lower Bounds and Blahut–Arimoto Precision-Adjusted Bounds for the Poisson-Repeat Channel

Formalizes Section V and Section VI of Mohammad Kazemi and Tolga M. Duman, *Capacity Bounds for
the Poisson-Repeat Channel* (`arXiv:2410.02342v1`):

- **Section V: Multi-block concatenation, subadditivity, and capacity lower bounds
  (Eqs. `\eqref{LB2}`, `\eqref{LB3}`, `\eqref{LB4}`)**:
  - **Two-block and $Q$-block PRC concatenation, subadditivity, and side-information lower bounds**:
    `prcRepeatWord_fin_append`, `prcBlockChannel_fin_append`, `prcAuxBlockCapacity_add_le`,
    `prcAuxBlockCapacity_mul_le`, `prcAuxCapacity_mul_le`,
    `prcAuxBlockCapacity_add_ge_sub_poissonEntropy`,
    `prcAuxBlockCapacity_mul_ge_sub_poissonEntropy`, `prcAuxCapacity_mul_ge_sub_poissonEntropy`.
  - **Eqs. `\eqref{LB2}`, `\eqref{LB3}`, and `\eqref{LB4}` (lines 491–519)**:
    `prcRepeatedInputPMF`, `prcMultiBlockOutputPMF`,
    `prcMultiBlockOutputEntropy_ge_mul_condEntropy`,
    `prcMultiBlockMutualInfo_ge_add_outputEntropy_sub_condEntropy`,
    `prcAuxBlockCapacity_mul_ge_add_outputEntropy_sub_condEntropy`,
    `prcAuxCapacity_mul_ge_add_outputEntropy_sub_condEntropy`,
    `prcAuxCapacity_mul_ge_add_outputEntropy_sub_condEntropy_at_input`,
    `prcCapacity_ge_prcAuxCapacity_sub_poissonEntropy`, `prcCapacity_ge_patternConditioned`,
    `prcCapacity_ge_combinedTruncated`, `prcCapacity_ge_perBitTruncated`,
    `prcCapacity_ge_lengthTruncated`.
- **Section VI: Blahut–Arimoto precision-adjusted capacity bounds (Eq. `\eqref{UB_LB}`,
  lines 540–553)**: `prcCapacity_le_baa_patternConditioned`,
  `prcCapacity_le_baa_combinedTruncated`, `prcCapacity_le_baa_perBitTruncated`,
  `prcCapacity_le_baa_lengthTruncated`, `prcCapacity_ge_baa_combinedTruncated`,
  `prcCapacity_ge_baa_lengthTruncated`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Nat Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2410_02342

/-- Independent product of two discrete channels `W₁` and `W₂`. -/
def channelProd {X₁ X₂ Y₁ Y₂ : Type*} (W₁ : DiscreteChannel X₁ Y₁)
    (W₂ : DiscreteChannel X₂ Y₂) : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂) :=
  fun x ↦ (W₁ x.1).prod (W₂ x.2)

/-- Pointwise evaluation of `channelProd`. -/
@[simp]
theorem channelProd_apply {X₁ X₂ Y₁ Y₂ : Type*} (W₁ : DiscreteChannel X₁ Y₁)
    (W₂ : DiscreteChannel X₂ Y₂) (x : X₁ × X₂) :
    channelProd W₁ W₂ x = (W₁ x.1).prod (W₂ x.2) := rfl

/-! ### Section V: Multi-block concatenation, subadditivity, and capacity lower bounds
(Eqs. `\eqref{LB2}`, `\eqref{LB3}`, `\eqref{LB4}`) -/

section MultiBlockConcatenation

private lemma summable_toReal_pmf' {α : Type*} (μ : PMF α) :
    Summable fun a : α ↦ (μ a).toReal :=
  ENNReal.summable_toReal (f := fun a : α ↦ μ a) (by simp [μ.tsum_coe])

private lemma hasSum_one_toReal_pmf' {α : Type*} (μ : PMF α) :
    HasSum (fun a : α ↦ (μ a).toReal) 1 := by
  have hsum := summable_toReal_pmf' μ
  have htot : (∑' a : α, (μ a).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a ↦ μ.apply_ne_top a), μ.tsum_coe, ENNReal.toReal_one]
  exact htot ▸ hsum.hasSum

private lemma toReal_pmf_le_one' {α : Type*} (μ : PMF α) (a : α) :
    (μ a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one a)

private lemma pmf_prod_eq_bind_map {X₁ X₂ : Type*} (p₁ : PMF X₁) (p₂ : PMF X₂) :
    p₁.prod p₂ = p₁.bind fun x₁ ↦ p₂.map fun x₂ ↦ (x₁, x₂) := by
  classical
  ext ⟨x₁, x₂⟩
  rw [PMF.prod_apply, PMF.bind_apply, tsum_eq_single x₁]
  · rw [PMF.map_apply, tsum_eq_single x₂]
    · simp
    · intro x₂' hx₂'
      have hne : x₂ ≠ x₂' := hx₂'.symm
      simp [hne]
  · intro x₁' hx₁'
    have h0 : p₂.map (fun x₂' ↦ (x₁', x₂')) (x₁, x₂) = 0 := by
      rw [PMF.map_apply]
      have hne : ∀ x₂' : X₂, (x₁, x₂) ≠ (x₁', x₂') := fun _ h ↦ hx₁' (Prod.mk.inj h).1.symm
      simp [hne]
    rw [h0, mul_zero]

private lemma hasSum_negMulLog_prod_inner {Y₁ Y₂ : Type*}
    (μ₁ : PMF Y₁) (μ₂ : PMF Y₂)
    (h₂ : Summable fun y₂ : Y₂ ↦ Real.negMulLog (μ₂ y₂).toReal) (y₁ : Y₁) :
    HasSum (fun y₂ : Y₂ ↦ Real.negMulLog (μ₁.prod μ₂ (y₁, y₂)).toReal)
      (Real.negMulLog (μ₁ y₁).toReal +
        (μ₁ y₁).toReal * ∑' y₂ : Y₂, Real.negMulLog (μ₂ y₂).toReal) := by
  have hpoint : (fun y₂ : Y₂ ↦ Real.negMulLog (μ₁.prod μ₂ (y₁, y₂)).toReal) =
      fun y₂ : Y₂ ↦ (μ₂ y₂).toReal * Real.negMulLog (μ₁ y₁).toReal +
        (μ₁ y₁).toReal * Real.negMulLog (μ₂ y₂).toReal := by
    funext y₂
    rw [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
  rw [hpoint]
  have h1 : HasSum (fun y₂ : Y₂ ↦ (μ₂ y₂).toReal * Real.negMulLog (μ₁ y₁).toReal)
      (Real.negMulLog (μ₁ y₁).toReal) := by
    simpa using (hasSum_one_toReal_pmf' μ₂).mul_right (Real.negMulLog (μ₁ y₁).toReal)
  exact h1.add (h₂.hasSum.mul_left (μ₁ y₁).toReal)

/-- If `μ₁ : PMF Y₁` and `μ₂ : PMF Y₂` have summable Shannon entropy series, then their product
`μ₁.prod μ₂ : PMF (Y₁ × Y₂)` also has summable Shannon entropy series. -/
theorem summable_negMulLog_prod {Y₁ Y₂ : Type*} (μ₁ : PMF Y₁) (μ₂ : PMF Y₂)
    (h₁ : Summable fun y₁ : Y₁ ↦ Real.negMulLog (μ₁ y₁).toReal)
    (h₂ : Summable fun y₂ : Y₂ ↦ Real.negMulLog (μ₂ y₂).toReal) :
    Summable fun z : Y₁ × Y₂ ↦ Real.negMulLog (μ₁.prod μ₂ z).toReal := by
  rw [summable_prod_of_nonneg (fun z ↦
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_pmf_le_one' (μ₁.prod μ₂) z))]
  refine ⟨fun y₁ ↦ (hasSum_negMulLog_prod_inner μ₁ μ₂ h₂ y₁).summable, ?_⟩
  simp_rw [fun y₁ ↦ (hasSum_negMulLog_prod_inner μ₁ μ₂ h₂ y₁).tsum_eq]
  exact h₁.add ((summable_toReal_pmf' μ₁).mul_right _)

/-- Additivity of countable base-$2$ Shannon entropy on product distributions:
$$H_2(\mu_1 \times \mu_2) = H_2(\mu_1) + H_2(\mu_2).$$ -/
theorem countablePMFEntropyBase2_prod {Y₁ Y₂ : Type*} (μ₁ : PMF Y₁) (μ₂ : PMF Y₂)
    (h₁ : Summable fun y₁ : Y₁ ↦ Real.negMulLog (μ₁ y₁).toReal)
    (h₂ : Summable fun y₂ : Y₂ ↦ Real.negMulLog (μ₂ y₂).toReal) :
    countablePMFEntropyBase2 (μ₁.prod μ₂) =
      countablePMFEntropyBase2 μ₁ + countablePMFEntropyBase2 μ₂ := by
  have hprod := summable_negMulLog_prod μ₁ μ₂ h₁ h₂
  rw [countablePMFEntropyBase2_def,
    hprod.tsum_prod' (fun y₁ ↦ (hasSum_negMulLog_prod_inner μ₁ μ₂ h₂ y₁).summable)]
  simp_rw [fun y₁ ↦ (hasSum_negMulLog_prod_inner μ₁ μ₂ h₂ y₁).tsum_eq]
  have houter := h₁.hasSum.add
    ((hasSum_one_toReal_pmf' μ₁).mul_right (∑' y₂ : Y₂, Real.negMulLog (μ₂ y₂).toReal))
  rw [one_mul] at houter
  rw [houter.tsum_eq, add_div, ← countablePMFEntropyBase2_def, ← countablePMFEntropyBase2_def]

/-- First marginal of `channelProd W₁ W₂ x`. -/
theorem map_fst_channelProd {X₁ X₂ Y₁ Y₂ : Type*}
    (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) (x : X₁ × X₂) :
    (channelProd W₁ W₂ x).map Prod.fst = W₁ x.1 := by
  classical
  ext y₁
  rw [PMF.map_apply, tsum_prod']
  have hinner : ∀ y₁' : Y₁,
      (∑' y₂ : Y₂, if y₁ = y₁' then channelProd W₁ W₂ x (y₁', y₂) else 0) =
        if y₁ = y₁' then W₁ x.1 y₁' else 0 := fun y₁' ↦ by
    split_ifs with h
    · simp_rw [channelProd_apply, PMF.prod_apply, ENNReal.tsum_mul_left, (W₂ x.2).tsum_coe,
        mul_one]
    · exact tsum_zero
  simp_rw [hinner]
  rw [tsum_eq_single y₁]
  · simp
  · intro y₁' hy₁'; have hne : y₁ ≠ y₁' := hy₁'.symm; simp [hne]

/-- For a product input distribution `p₁.prod p₂` and product channel `channelProd W₁ W₂`, the
channel output distribution is `(channelOutputPMF p₁ W₁).prod (channelOutputPMF p₂ W₂)`. -/
theorem channelOutputPMF_prod_channelProd {X₁ X₂ Y₁ Y₂ : Type*} [Finite X₁] [Finite X₂]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂)
    (y₁ : Y₁) (y₂ : Y₂) :
    (channelOutputPMF (p₁.prod p₂) (channelProd W₁ W₂) (y₁, y₂)).toReal =
      (channelOutputPMF p₁ W₁ y₁).toReal * (channelOutputPMF p₂ W₂ y₂).toReal := by
  cases nonempty_fintype X₁; cases nonempty_fintype X₂
  rw [toReal_channelOutputPMF_apply (p₁.prod p₂) (channelProd W₁ W₂),
    toReal_channelOutputPMF_apply p₁ W₁, toReal_channelOutputPMF_apply p₂ W₂,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [PMF.prod_apply, channelProd_apply, PMF.prod_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
  ring

/-- PMF equality `channelOutputPMF (p₁.prod p₂) (channelProd W₁ W₂) =
(channelOutputPMF p₁ W₁).prod (channelOutputPMF p₂ W₂)`. -/
theorem channelOutputPMF_prod_channelProd_eq {X₁ X₂ Y₁ Y₂ : Type*} [Finite X₁] [Finite X₂]
    (p₁ : PMF X₁) (p₂ : PMF X₂) (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    channelOutputPMF (p₁.prod p₂) (channelProd W₁ W₂) =
      (channelOutputPMF p₁ W₁).prod (channelOutputPMF p₂ W₂) := by
  ext ⟨y₁, y₂⟩
  rw [← ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top _)
    ((PMF.prod _ _).apply_ne_top _),
    channelOutputPMF_prod_channelProd, PMF.prod_apply, ENNReal.toReal_mul]

/-- **Additivity of mutual information on product channels with product input distributions**:
$$I(p_1 \times p_2, W_1 \times W_2) = I(p_1, W_1) + I(p_2, W_2).$$ -/
theorem countableChannelMutualInfo_prod_channelProd {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] (p₁ : PMF X₁) (p₂ : PMF X₂)
    (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    countableChannelMutualInfo (p₁.prod p₂) (channelProd W₁ W₂) =
      countableChannelMutualInfo p₁ W₁ + countableChannelMutualInfo p₂ W₂ := by
  set Q₁ := channelOutputPMF p₁ W₁
  set Q₂ := channelOutputPMF p₂ W₂
  have hpoint : ∀ (y₁ : Y₁) (y₂ : Y₂),
      outputInfoTerm (p₁.prod p₂) (channelProd W₁ W₂) (y₁, y₂) =
        (Q₂ y₂).toReal * outputInfoTerm p₁ W₁ y₁ +
          (Q₁ y₁).toReal * outputInfoTerm p₂ W₂ y₂ := fun y₁ y₂ ↦ by
    have hQ1 : (∑ x₁ : X₁, (p₁ x₁).toReal * (W₁ x₁ y₁).toReal) = (Q₁ y₁).toReal :=
      (toReal_channelOutputPMF_apply p₁ W₁ y₁).symm
    have hQ2 : (∑ x₂ : X₂, (p₂ x₂).toReal * (W₂ x₂ y₂).toReal) = (Q₂ y₂).toReal :=
      (toReal_channelOutputPMF_apply p₂ W₂ y₂).symm
    have hterm1 : (Q₂ y₂).toReal * outputInfoTerm p₁ W₁ y₁ =
        ∑ x₁ : X₁, ∑ x₂ : X₂,
          (p₂ x₂).toReal * (W₂ x₂ y₂).toReal *
            ((p₁ x₁).toReal * (W₁ x₁ y₁).toReal *
              Real.logb 2 ((W₁ x₁ y₁).toReal / (Q₁ y₁).toReal)) := by
      rw [outputInfoTerm_eq_sum_logb, ← hQ2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x₁ _ ↦ by rw [Finset.sum_mul]
    have hterm2 : (Q₁ y₁).toReal * outputInfoTerm p₂ W₂ y₂ =
        ∑ x₁ : X₁, ∑ x₂ : X₂,
          (p₁ x₁).toReal * (W₁ x₁ y₁).toReal *
            ((p₂ x₂).toReal * (W₂ x₂ y₂).toReal *
              Real.logb 2 ((W₂ x₂ y₂).toReal / (Q₂ y₂).toReal)) := by
      rw [outputInfoTerm_eq_sum_logb, ← hQ1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x₁ _ ↦ by rw [Finset.mul_sum]
    rw [hterm1, hterm2, ← Finset.sum_add_distrib,
      outputInfoTerm_eq_sum_logb (p₁.prod p₂) (channelProd W₁ W₂), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [PMF.prod_apply, channelProd_apply, PMF.prod_apply, ENNReal.toReal_mul, ENNReal.toReal_mul,
      channelOutputPMF_prod_channelProd]
    change (p₁ x₁).toReal * (p₂ x₂).toReal * ((W₁ x₁ y₁).toReal * (W₂ x₂ y₂).toReal) *
        Real.logb 2 (((W₁ x₁ y₁).toReal * (W₂ x₂ y₂).toReal) /
          ((Q₁ y₁).toReal * (Q₂ y₂).toReal)) = _
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p₁ x₁)) with hp1 | hp1
    · simp [← hp1]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p₂ x₂)) with hp2 | hp2
    · simp [← hp2]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₁ x₁ y₁)) with hw1 | hw1
    · simp [← hw1]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₂ x₂ y₂)) with hw2 | hw2
    · simp [← hw2]
    have hQ1_pos : 0 < (Q₁ y₁).toReal := by
      rw [← hQ1]
      exact lt_of_lt_of_le (mul_pos hp1 hw1)
        (Finset.single_le_sum (f := fun x₁' : X₁ ↦ (p₁ x₁').toReal * (W₁ x₁' y₁).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x₁))
    have hQ2_pos : 0 < (Q₂ y₂).toReal := by
      rw [← hQ2]
      exact lt_of_lt_of_le (mul_pos hp2 hw2)
        (Finset.single_le_sum (f := fun x₂' : X₂ ↦ (p₂ x₂').toReal * (W₂ x₂' y₂).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x₂))
    rw [mul_div_mul_comm, Real.logb_mul (div_pos hw1 hQ1_pos).ne' (div_pos hw2 hQ2_pos).ne']
    ring
  have hinner : ∀ y₁ : Y₁,
      HasSum (fun y₂ : Y₂ ↦ outputInfoTerm (p₁.prod p₂) (channelProd W₁ W₂) (y₁, y₂))
        (outputInfoTerm p₁ W₁ y₁ + (Q₁ y₁).toReal * countableChannelMutualInfo p₂ W₂) :=
    fun y₁ ↦ by
      simp_rw [hpoint y₁]
      have h1 : HasSum (fun y₂ : Y₂ ↦ (Q₂ y₂).toReal * outputInfoTerm p₁ W₁ y₁)
          (outputInfoTerm p₁ W₁ y₁) := by
        simpa using (hasSum_one_toReal_pmf' Q₂).mul_right (outputInfoTerm p₁ W₁ y₁)
      have h2 : HasSum (fun y₂ : Y₂ ↦ (Q₁ y₁).toReal * outputInfoTerm p₂ W₂ y₂)
          ((Q₁ y₁).toReal * countableChannelMutualInfo p₂ W₂) :=
        (summable_outputInfoTerm p₂ W₂).hasSum.mul_left (Q₁ y₁).toReal
      exact h1.add h2
  rw [countableChannelMutualInfo_def,
    (summable_outputInfoTerm (p₁.prod p₂) (channelProd W₁ W₂)).tsum_prod'
      (fun y₁ ↦ (hinner y₁).summable)]
  simp_rw [fun y₁ ↦ (hinner y₁).tsum_eq]
  have houter := (summable_outputInfoTerm p₁ W₁).hasSum.add
    ((hasSum_one_toReal_pmf' Q₁).mul_right (countableChannelMutualInfo p₂ W₂))
  rw [one_mul] at houter; exact houter.tsum_eq

/-- **Subadditivity of mutual information on product channels for arbitrary joint input
distributions**: for any joint input distribution `p : PMF (X₁ × X₂)` and channels
`W₁ : DiscreteChannel X₁ Y₁` and `W₂ : DiscreteChannel X₂ Y₂`, if every input distribution `q₂` on
`X₂` satisfies `countableChannelMutualInfo q₂ W₂ ≤ C₂`, then
$$I(p, W_1 \times W_2) \le I(p.\mathrm{map}\,\mathrm{Prod.fst}, W_1) + C_2.$$ -/
theorem countableChannelMutualInfo_channelProd_le {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] (p : PMF (X₁ × X₂))
    (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂)
    {C₂ : ℝ} (hC₂ : ∀ q₂ : PMF X₂, countableChannelMutualInfo q₂ W₂ ≤ C₂) :
    countableChannelMutualInfo p (channelProd W₁ W₂) ≤
      countableChannelMutualInfo (p.map Prod.fst) W₁ + C₂ := by
  classical
  set p₁ := p.map Prod.fst
  set Q₁ := channelOutputPMF p₁ W₁
  set Q := channelOutputPMF p (channelProd W₁ W₂)
  have hp1_apply : ∀ x₁ : X₁, (p₁ x₁).toReal = ∑ x₂ : X₂, (p (x₁, x₂)).toReal := fun x₁ ↦ by
    dsimp [p₁]
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
      Finset.sum_eq_single x₁ (fun x₁' _ hx₁' ↦ Finset.sum_eq_zero fun x₂ _ ↦ by
        have hne : x₁ ≠ x₁' := hx₁'.symm; simp [hne])
        (fun h ↦ False.elim (h (Finset.mem_univ x₁))),
      ENNReal.toReal_sum fun x₂ _ ↦ by
        split_ifs <;> [exact p.apply_ne_top _; exact ENNReal.zero_ne_top]]
    exact Finset.sum_congr rfl fun x₂ _ ↦ by simp
  have hQ1_eq : ∀ y₁ : Y₁,
      (Q₁ y₁).toReal = ∑ x₁ : X₁, ∑ x₂ : X₂, (p (x₁, x₂)).toReal * (W₁ x₁ y₁).toReal :=
    fun y₁ ↦ by
      dsimp [Q₁]; rw [toReal_channelOutputPMF_apply]
      exact Finset.sum_congr rfl fun x₁ _ ↦ by rw [hp1_apply x₁, Finset.sum_mul]
  have hQ1_ennreal : ∀ y₁ : Y₁,
      Q₁ y₁ = ∑ x₂ : X₂, ∑ x₁ : X₁, p (x₁, x₂) * W₁ x₁ y₁ := fun y₁ ↦ by
    dsimp [Q₁]
    rw [channelOutputPMF_def, PMF.bind_apply, tsum_fintype, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    dsimp [p₁]
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
      Finset.sum_eq_single x₁ (fun x₁' _ hx₁' ↦ Finset.sum_eq_zero fun x₂ _ ↦ by
        have hne : x₁ ≠ x₁' := hx₁'.symm; simp [hne])
        (fun h ↦ False.elim (h (Finset.mem_univ x₁))),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun x₂ _ ↦ by simp
  have hinner_le : ∀ y₁ : Y₁,
      (∑' y₂ : Y₂, outputInfoTerm p (channelProd W₁ W₂) (y₁, y₂)) ≤
        outputInfoTerm p₁ W₁ y₁ + (Q₁ y₁).toReal * C₂ := fun y₁ ↦ by
    by_cases hQ1_0 : (Q₁ y₁).toReal = 0
    · have hout0 : ∀ y₂ : Y₂, outputInfoTerm p (channelProd W₁ W₂) (y₁, y₂) = 0 := fun y₂ ↦ by
        rw [outputInfoTerm_eq_sum_logb, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦ ?_
        have hle : (p (x₁, x₂)).toReal * (W₁ x₁ y₁).toReal ≤ (Q₁ y₁).toReal := by
          rw [hQ1_eq y₁]
          exact le_trans
            (Finset.single_le_sum (f := fun x₂' : X₂ ↦ (p (x₁, x₂')).toReal * (W₁ x₁ y₁).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ x₂))
            (Finset.single_le_sum
              (f := fun x₁' : X₁ ↦ ∑ x₂' : X₂, (p (x₁', x₂')).toReal * (W₁ x₁' y₁).toReal)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ x₁))
        have hpxw1 : (p (x₁, x₂)).toReal * (W₁ x₁ y₁).toReal = 0 :=
          le_antisymm (hle.trans_eq hQ1_0) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        rw [channelProd_apply, PMF.prod_apply, ENNReal.toReal_mul, ← mul_assoc, hpxw1, zero_mul,
          zero_mul]
      simp_rw [hout0, tsum_zero, hQ1_0, zero_mul, add_zero]
      exact outputInfoTerm_nonneg p₁ W₁ y₁
    have hQ1_pos : 0 < (Q₁ y₁).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQ1_0)
    have hQ1_ne_zero : Q₁ y₁ ≠ 0 := fun h ↦ hQ1_0 (by simp [h])
    have hQ1_ne_top : Q₁ y₁ ≠ ⊤ := Q₁.apply_ne_top y₁
    let p₂_cond : PMF X₂ := PMF.ofFintype
      (fun x₂ : X₂ ↦ (∑ x₁ : X₁, p (x₁, x₂) * W₁ x₁ y₁) / Q₁ y₁)
      (by rw [← ENNReal.sum_div, ← hQ1_ennreal y₁, ENNReal.div_self hQ1_ne_zero hQ1_ne_top])
    have hp2_cond_toReal : ∀ x₂ : X₂,
        (p₂_cond x₂).toReal =
          (∑ x₁ : X₁, (p (x₁, x₂)).toReal * (W₁ x₁ y₁).toReal) / (Q₁ y₁).toReal := fun x₂ ↦ by
      change ((∑ x₁ : X₁, p (x₁, x₂) * W₁ x₁ y₁) / Q₁ y₁).toReal = _
      rw [ENNReal.toReal_div,
        ENNReal.toReal_sum fun x₁ _ ↦
          ENNReal.mul_ne_top (p.apply_ne_top _) ((W₁ x₁).apply_ne_top _)]
      simp [ENNReal.toReal_mul]
    have hQ2_cond : ∀ y₂ : Y₂,
        (Q (y₁, y₂)).toReal =
          (Q₁ y₁).toReal * (channelOutputPMF p₂_cond W₂ y₂).toReal := fun y₂ ↦ by
      dsimp [Q]
      rw [toReal_channelOutputPMF_apply p (channelProd W₁ W₂),
        toReal_channelOutputPMF_apply p₂_cond W₂, Fintype.sum_prod_type,
        Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [hp2_cond_toReal x₂, ← mul_assoc, mul_div_cancel₀ _ hQ1_pos.ne', Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [channelProd_apply, PMF.prod_apply, ENNReal.toReal_mul]
      ring
    have hpoint : ∀ y₂ : Y₂,
        outputInfoTerm p (channelProd W₁ W₂) (y₁, y₂) =
          (∑ x₁ : X₁, ∑ x₂ : X₂,
            (p (x₁, x₂)).toReal * (W₁ x₁ y₁).toReal * (W₂ x₂ y₂).toReal *
              Real.logb 2 ((W₁ x₁ y₁).toReal / (Q₁ y₁).toReal)) +
            (Q₁ y₁).toReal * outputInfoTerm p₂_cond W₂ y₂ := fun y₂ ↦ by
      rw [outputInfoTerm_eq_sum_logb p (channelProd W₁ W₂),
        outputInfoTerm_eq_sum_logb p₂_cond W₂, Fintype.sum_prod_type]
      have h2 : (Q₁ y₁).toReal *
          (∑ x₂ : X₂, (p₂_cond x₂).toReal * (W₂ x₂ y₂).toReal *
            Real.logb 2 ((W₂ x₂ y₂).toReal / (channelOutputPMF p₂_cond W₂ y₂).toReal)) =
          ∑ x₁ : X₁, ∑ x₂ : X₂,
            (p (x₁, x₂)).toReal * (W₁ x₁ y₁).toReal * (W₂ x₂ y₂).toReal *
              Real.logb 2 ((W₂ x₂ y₂).toReal / (channelOutputPMF p₂_cond W₂ y₂).toReal) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [hp2_cond_toReal x₂, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hQ1_pos.ne',
          Finset.sum_mul, Finset.sum_mul]
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [channelProd_apply, PMF.prod_apply, ENNReal.toReal_mul]
      change (p (x₁, x₂)).toReal * ((W₁ x₁ y₁).toReal * (W₂ x₂ y₂).toReal) *
          Real.logb 2 (((W₁ x₁ y₁).toReal * (W₂ x₂ y₂).toReal) / (Q (y₁, y₂)).toReal) = _
      rw [hQ2_cond y₂]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p (x₁, x₂))) with hp0 | hp_pos
      · simp [← hp0]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₁ x₁ y₁)) with hw1 | hw1_pos
      · simp [← hw1]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W₂ x₂ y₂)) with hw2 | hw2_pos
      · simp [← hw2]
      have hQ_pos : 0 < (Q (y₁, y₂)).toReal := by
        dsimp [Q]; rw [toReal_channelOutputPMF_apply]
        have hterm_pos :
            0 < (p (x₁, x₂)).toReal * (channelProd W₁ W₂ (x₁, x₂) (y₁, y₂)).toReal := by
          rw [channelProd_apply, PMF.prod_apply, ENNReal.toReal_mul]; positivity
        exact lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (f := fun x' : X₁ × X₂ ↦
            (p x').toReal * (channelProd W₁ W₂ x' (y₁, y₂)).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ (x₁, x₂)))
      have hQ2c_pos : 0 < (channelOutputPMF p₂_cond W₂ y₂).toReal :=
        pos_of_mul_pos_right (hQ2_cond y₂ ▸ hQ_pos) hQ1_pos.le
      rw [mul_div_mul_comm,
        Real.logb_mul (div_pos hw1_pos hQ1_pos).ne' (div_pos hw2_pos hQ2c_pos).ne']
      ring
    have hsum1 : HasSum (fun y₂ : Y₂ ↦
        ∑ x₁ : X₁, ∑ x₂ : X₂,
          (p (x₁, x₂)).toReal * (W₁ x₁ y₁).toReal * (W₂ x₂ y₂).toReal *
            Real.logb 2 ((W₁ x₁ y₁).toReal / (Q₁ y₁).toReal))
        (outputInfoTerm p₁ W₁ y₁) := by
      rw [outputInfoTerm_eq_sum_logb]
      refine hasSum_sum fun x₁ _ ↦ ?_
      rw [hp1_apply x₁, Finset.sum_mul, Finset.sum_mul]
      refine hasSum_sum fun x₂ _ ↦ ?_
      have h1 := ((hasSum_one_toReal_pmf' (W₂ x₂)).mul_left
        ((p (x₁, x₂)).toReal * (W₁ x₁ y₁).toReal)).mul_right
        (Real.logb 2 ((W₁ x₁ y₁).toReal / (Q₁ y₁).toReal))
      simpa only [mul_one] using h1
    have hsum2 : HasSum (fun y₂ : Y₂ ↦ (Q₁ y₁).toReal * outputInfoTerm p₂_cond W₂ y₂)
        ((Q₁ y₁).toReal * countableChannelMutualInfo p₂_cond W₂) :=
      (summable_outputInfoTerm p₂_cond W₂).hasSum.mul_left (Q₁ y₁).toReal
    have htot := hsum1.add hsum2
    simp_rw [← hpoint] at htot; rw [htot.tsum_eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC₂ p₂_cond) hQ1_pos.le)
  rw [countableChannelMutualInfo_def,
    (summable_outputInfoTerm p (channelProd W₁ W₂)).tsum_prod'
      (fun y₁ ↦ (summable_outputInfoTerm p (channelProd W₁ W₂)).comp_injective
        (Prod.mk_right_injective y₁))]
  have hrhs_hasSum : HasSum (fun y₁ : Y₁ ↦ outputInfoTerm p₁ W₁ y₁ + (Q₁ y₁).toReal * C₂)
      (countableChannelMutualInfo p₁ W₁ + C₂) := by
    have h1 := (summable_outputInfoTerm p₁ W₁).hasSum.add
      ((hasSum_one_toReal_pmf' Q₁).mul_right C₂)
    rwa [one_mul] at h1
  exact (((summable_prod_of_nonneg (fun z ↦ outputInfoTerm_nonneg p (channelProd W₁ W₂) z)).mp
    (summable_outputInfoTerm p (channelProd W₁ W₂))).2.tsum_le_tsum
    hinner_le hrhs_hasSum.summable).trans_eq hrhs_hasSum.tsum_eq

/-- Block concatenation identity for `prcRepeatWord`: on block length `m + n`,
`prcRepeatWord (m + n) (Fin.append x₁ x₂) (Fin.append r₁ r₂)` is the list concatenation
`prcRepeatWord m x₁ r₁ ++ prcRepeatWord n x₂ r₂`. -/
theorem prcRepeatWord_fin_append (m n : ℕ) (x₁ : Fin m → Bool) (x₂ : Fin n → Bool)
    (r₁ : Fin m → ℕ) (r₂ : Fin n → ℕ) :
    prcRepeatWord (m + n) (Fin.append x₁ x₂) (Fin.append r₁ r₂) =
      prcRepeatWord m x₁ r₁ ++ prcRepeatWord n x₂ r₂ := by
  have hofFn : ∀ (k : ℕ) (x : Fin k → Bool) (r : Fin k → ℕ),
      prcRepeatWord k x r =
        (List.ofFn fun i : Fin k ↦ List.replicate (r i) (x i)).flatten := fun k x r ↦ by
    rw [prcRepeatWord_def, List.flatMap_def, ← List.ofFn_eq_map]
  rw [hofFn, hofFn, hofFn, ← List.flatten_append, ← List.ofFn_fin_append]
  congr 2; funext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

/-- Block factorization of `prcPatternPMF`:
`prcPatternPMF lam (m + n) (Fin.append r₁ r₂) = prcPatternPMF lam m r₁ * prcPatternPMF lam n r₂`.
-/
theorem prcPatternPMF_fin_append (lam : ℝ≥0) (m n : ℕ) (r₁ : Fin m → ℕ) (r₂ : Fin n → ℕ) :
    prcPatternPMF lam (m + n) (Fin.append r₁ r₂) =
      prcPatternPMF lam m r₁ * prcPatternPMF lam n r₂ := by
  rw [prcPatternPMF_apply, prcPatternPMF_apply, prcPatternPMF_apply, Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Pushing `(prcPatternPMF lam m).prod (prcPatternPMF lam n)` forward along `Fin.append`
recovers `prcPatternPMF lam (m + n)`. -/
theorem map_fin_append_prod_prcPatternPMF (lam : ℝ≥0) (m n : ℕ) :
    ((prcPatternPMF lam m).prod (prcPatternPMF lam n)).map
        (fun r : (Fin m → ℕ) × (Fin n → ℕ) ↦ Fin.append r.1 r.2) =
      prcPatternPMF lam (m + n) := by
  classical
  ext r
  let r₁ : Fin m → ℕ := fun i ↦ r (Fin.castAdd n i)
  let r₂ : Fin n → ℕ := fun j ↦ r (Fin.natAdd m j)
  have hr : Fin.append r₁ r₂ = r := Fin.append_castAdd_natAdd
  rw [PMF.map_apply, tsum_eq_single (r₁, r₂)]
  · simp only [hr, ↓reduceIte, PMF.prod_apply, ← prcPatternPMF_fin_append]
  · rintro ⟨r₁', r₂'⟩ hne
    have hne_app : r ≠ Fin.append r₁' r₂' := by
      intro hEq; apply hne
      have h1 : r₁' = r₁ := by
        funext i; simpa [r₁, Fin.append_left] using congrFun hEq.symm (Fin.castAdd n i)
      have h2 : r₂' = r₂ := by
        funext j; simpa [r₂, Fin.append_right] using congrFun hEq.symm (Fin.natAdd m j)
      exact Prod.ext h1 h2
    simp [hne_app]

/-- **Two-block factorization of `prcBlockChannel` (Section V)**: on block length `m + n`,
`prcBlockChannel lam (m + n) (Fin.append x₁ x₂)` is the pushforward of the independent product
channel `channelProd (prcBlockChannel lam m) (prcBlockChannel lam n) (x₁, x₂)` under list
concatenation `fun (y₁, y₂) ↦ y₁ ++ y₂`. -/
theorem prcBlockChannel_fin_append (lam : ℝ≥0) (m n : ℕ)
    (x₁ : Fin m → Bool) (x₂ : Fin n → Bool) :
    prcBlockChannel lam (m + n) (Fin.append x₁ x₂) =
      (channelProd (prcBlockChannel lam m) (prcBlockChannel lam n) (x₁, x₂)).map
        (fun y : List Bool × List Bool ↦ y.1 ++ y.2) := by
  rw [prcBlockChannel_apply, ← map_fin_append_prod_prcPatternPMF lam m n,
    PMF.map_comp, channelProd_apply, pmf_prod_eq_bind_map, pmf_prod_eq_bind_map, PMF.map_bind]
  simp only [prcBlockChannel_apply, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    prcRepeatWord_fin_append]

private lemma countableChannelMutualInfo_comp_equiv {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] (e : X₁ ≃ X₂) (p : PMF X₁) (W : DiscreteChannel X₂ Y) :
    countableChannelMutualInfo (p.map e) W =
      countableChannelMutualInfo p (fun x₁ ↦ W (e x₁)) := by
  classical
  have hmap_apply : ∀ x₁ : X₁, (p.map e (e x₁)).toReal = (p x₁).toReal := fun x₁ ↦ by
    rw [PMF.map_apply, tsum_eq_single x₁]
    · simp
    · intro x₁' hx₁'
      have hne : e x₁ ≠ e x₁' := e.injective.ne hx₁'.symm
      simp [hne]
  have hout : channelOutputPMF (p.map e) W = channelOutputPMF p (fun x₁ ↦ W (e x₁)) := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.bind_map]; rfl
  rw [countableChannelMutualInfo_def, countableChannelMutualInfo_def]
  refine tsum_congr fun y ↦ ?_
  rw [outputInfoTerm_eq_sum_logb, outputInfoTerm_eq_sum_logb, hout, ← e.sum_comp]
  exact Finset.sum_congr rfl fun x₁ _ ↦ by rw [hmap_apply x₁]

/-- **Subadditivity of `prcAuxBlockCapacity` (`(m + n) C_V(m + n) ≤ m C_V(m) + n C_V(n)`)**:
for any block lengths `m, n : ℕ`,
`prcAuxBlockCapacity lam (m + n) ≤ prcAuxBlockCapacity lam m + prcAuxBlockCapacity lam n`. -/
theorem prcAuxBlockCapacity_add_le (lam : ℝ≥0) (m n : ℕ) :
    prcAuxBlockCapacity lam (m + n) ≤
      prcAuxBlockCapacity lam m + prcAuxBlockCapacity lam n := by
  rw [prcAuxBlockCapacity_def]
  refine csSup_le ⟨countableChannelMutualInfo (PMF.uniformFintype (Fin (m + n) → Bool))
    (prcBlockChannel lam (m + n)), ⟨PMF.uniformFintype (Fin (m + n) → Bool), rfl⟩⟩ ?_
  rintro _ ⟨p, rfl⟩; dsimp only
  let e := Fin.appendEquiv (α := Bool) m n
  let q : PMF ((Fin m → Bool) × (Fin n → Bool)) := p.map e.symm
  have hp : p = q.map e := by dsimp [q]; rw [PMF.map_comp, Equiv.self_comp_symm, PMF.map_id]
  rw [hp, countableChannelMutualInfo_comp_equiv e q (prcBlockChannel lam (m + n))]
  have hW : (fun x : (Fin m → Bool) × (Fin n → Bool) ↦ prcBlockChannel lam (m + n) (e x)) =
      fun x ↦ (channelProd (prcBlockChannel lam m) (prcBlockChannel lam n) x).map
        (fun y : List Bool × List Bool ↦ y.1 ++ y.2) :=
    funext fun ⟨x₁, x₂⟩ ↦ prcBlockChannel_fin_append lam m n x₁ x₂
  rw [hW]
  refine (countableChannelMutualInfo_map_le q
    (channelProd (prcBlockChannel lam m) (prcBlockChannel lam n))
    (fun y : List Bool × List Bool ↦ y.1 ++ y.2)).trans ?_
  refine (countableChannelMutualInfo_channelProd_le q
    (prcBlockChannel lam m) (prcBlockChannel lam n)
    (countableChannelMutualInfo_le_prcAuxBlockCapacity lam n)).trans ?_
  exact add_le_add (countableChannelMutualInfo_le_prcAuxBlockCapacity lam m (q.map Prod.fst))
    le_rfl

/-- Multi-block subadditivity of `prcAuxBlockCapacity`: for any $Q, N \in \mathbb{N}$,
`prcAuxBlockCapacity lam (Q * N) ≤ Q * prcAuxBlockCapacity lam N`. -/
theorem prcAuxBlockCapacity_mul_le (lam : ℝ≥0) (Q N : ℕ) :
    prcAuxBlockCapacity lam (Q * N) ≤ (Q : ℝ) * prcAuxBlockCapacity lam N := by
  induction Q with
  | zero =>
    have h0 : prcAuxBlockCapacity lam 0 = 0 := by
      refine le_antisymm ?_ (prcAuxBlockCapacity_nonneg lam 0)
      rw [prcAuxBlockCapacity_def]
      refine csSup_le ⟨countableChannelMutualInfo (PMF.uniformFintype (Fin 0 → Bool))
        (prcBlockChannel lam 0), ⟨PMF.uniformFintype (Fin 0 → Bool), rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩; simpa using prcBlockMutualInfo_le 0 p (prcBlockChannel lam 0)
    simp [h0]
  | succ Q ih =>
    rw [Nat.succ_mul, Nat.add_comm (Q * N) N, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((Q : ℝ) * prcAuxBlockCapacity lam N)]
    exact (prcAuxBlockCapacity_add_le lam N (Q * N)).trans (add_le_add le_rfl ih)

/-- Multi-block monotone upper bound on `prcAuxCapacity`: for any $Q > 0$ and $N > 0$,
$$C_V(Q \cdot N) \le C_V(N).$$ -/
theorem prcAuxCapacity_mul_le (lam : ℝ≥0) {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N) :
    prcAuxCapacity lam (Q * N) ≤ prcAuxCapacity lam N := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [prcAuxCapacity_def, prcAuxCapacity_def, Nat.cast_mul]
  calc prcAuxBlockCapacity lam (Q * N) / ((Q : ℝ) * (N : ℝ))
      ≤ ((Q : ℝ) * prcAuxBlockCapacity lam N) / ((Q : ℝ) * (N : ℝ)) :=
        div_le_div_of_nonneg_right (prcAuxBlockCapacity_mul_le lam Q N)
          (mul_pos hQ_pos hN_pos).le
    _ = prcAuxBlockCapacity lam N / (N : ℝ) := mul_div_mul_left _ _ hQ_pos.ne'

private lemma appendWithLen_injective :
    Function.Injective (fun y : List Bool × List Bool ↦ (y.1 ++ y.2, y.1.length)) := by
  intro ⟨y₁, y₂⟩ ⟨y₁', y₂'⟩ h
  have h1 : (y₁ ++ y₂).take y₁.length = (y₁' ++ y₂').take y₁'.length := by
    simpa using congrArg (fun z : List Bool × ℕ ↦ z.1.take z.2) h
  have h2 : (y₁ ++ y₂).drop y₁.length = (y₁' ++ y₂').drop y₁'.length := by
    simpa using congrArg (fun z : List Bool × ℕ ↦ z.1.drop z.2) h
  simp only [List.take_left, List.drop_left] at h1 h2
  exact Prod.ext h1 h2

private lemma twoBlock_joint_output_eq (lam : ℝ≥0) (m n : ℕ)
    (p₁ : PMF (Fin m → Bool)) (p₂ : PMF (Fin n → Bool)) :
    let W_prod := channelProd (prcBlockChannel lam m) (prcBlockChannel lam n)
    let appendWithLen : List Bool × List Bool → List Bool × ℕ :=
      fun y ↦ (y.1 ++ y.2, y.1.length)
    channelOutputPMF (p₁.prod p₂) (fun x ↦ (W_prod x).map appendWithLen) =
      ((channelOutputPMF p₁ (prcBlockChannel lam m)).prod
        (channelOutputPMF p₂ (prcBlockChannel lam n))).map appendWithLen := by
  intro W_prod appendWithLen
  rw [channelOutputPMF_def, ← PMF.map_bind, ← channelOutputPMF_def,
    channelOutputPMF_prod_channelProd_eq]

private lemma twoBlock_fst_output_eq (lam : ℝ≥0) (m n : ℕ)
    (p₁ : PMF (Fin m → Bool)) (p₂ : PMF (Fin n → Bool)) :
    let W_prod := channelProd (prcBlockChannel lam m) (prcBlockChannel lam n)
    let appendWithLen : List Bool × List Bool → List Bool × ℕ :=
      fun y ↦ (y.1 ++ y.2, y.1.length)
    (channelOutputPMF (p₁.prod p₂) (fun x ↦ (W_prod x).map appendWithLen)).map Prod.fst =
      channelOutputPMF ((p₁.prod p₂).map (Fin.appendEquiv (α := Bool) m n))
        (prcBlockChannel lam (m + n)) := by
  intro W_prod appendWithLen
  rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind, PMF.bind_map]
  refine congrArg ((p₁.prod p₂).bind ·) (funext fun ⟨x₁, x₂⟩ ↦ ?_)
  rw [PMF.map_comp,
    show (Prod.fst ∘ appendWithLen) = fun y : List Bool × List Bool ↦ y.1 ++ y.2 from rfl,
    ← prcBlockChannel_fin_append]
  rfl

private lemma twoBlock_snd_output_eq (lam : ℝ≥0) (m n : ℕ)
    (p₁ : PMF (Fin m → Bool)) (p₂ : PMF (Fin n → Bool)) :
    let W_prod := channelProd (prcBlockChannel lam m) (prcBlockChannel lam n)
    let appendWithLen : List Bool × List Bool → List Bool × ℕ :=
      fun y ↦ (y.1 ++ y.2, y.1.length)
    (channelOutputPMF (p₁.prod p₂) (fun x ↦ (W_prod x).map appendWithLen)).map Prod.snd =
      poissonPMF ((m : ℝ≥0) * lam) := by
  intro W_prod appendWithLen
  rw [channelOutputPMF_def, PMF.map_bind]
  have h1 : ∀ x : (Fin m → Bool) × (Fin n → Bool),
      ((W_prod x).map appendWithLen).map Prod.snd = poissonPMF ((m : ℝ≥0) * lam) := fun x ↦ by
    rw [PMF.map_comp,
      show (Prod.snd ∘ appendWithLen) = List.length ∘ Prod.fst from rfl,
      ← PMF.map_comp, map_fst_channelProd, map_length_prcBlockChannel]
  simp_rw [h1, PMF.bind_const]

/-- **Section V two-block side-information lower bound on `prcAuxBlockCapacity`**:
for any block lengths `m, n : ℕ`,
$$m C_V(m) + n C_V(n) - H(Z_{m\lambda}) \le (m + n) C_V(m + n).$$ -/
theorem prcAuxBlockCapacity_add_ge_sub_poissonEntropy (lam : ℝ≥0) (m n : ℕ) :
    prcAuxBlockCapacity lam m + prcAuxBlockCapacity lam n -
        poissonEntropyBase2 ((m : ℝ≥0) * lam) ≤
      prcAuxBlockCapacity lam (m + n) := by
  let appendWithLen : List Bool × List Bool → List Bool × ℕ := fun y ↦ (y.1 ++ y.2, y.1.length)
  let splitAtLen : List Bool × ℕ → List Bool × List Bool := fun z ↦ (z.1.take z.2, z.1.drop z.2)
  have hleft_inv : splitAtLen ∘ appendWithLen = id := by
    funext ⟨y₁, y₂⟩; dsimp [appendWithLen, splitAtLen]; ext <;> simp
  have hpoint_ge : ∀ (p₁ : PMF (Fin m → Bool)) (p₂ : PMF (Fin n → Bool)),
      countableChannelMutualInfo p₁ (prcBlockChannel lam m) +
          countableChannelMutualInfo p₂ (prcBlockChannel lam n) -
        poissonEntropyBase2 ((m : ℝ≥0) * lam) ≤
      prcAuxBlockCapacity lam (m + n) := fun p₁ p₂ ↦ by
    let p_prod := p₁.prod p₂
    let W_prod := channelProd (prcBlockChannel lam m) (prcBlockChannel lam n)
    let W_joint : DiscreteChannel ((Fin m → Bool) × (Fin n → Bool)) (List Bool × ℕ) :=
      fun x ↦ (W_prod x).map appendWithLen
    have hiso : countableChannelMutualInfo p_prod W_joint =
        countableChannelMutualInfo p_prod W_prod := by
      refine le_antisymm (countableChannelMutualInfo_map_le p_prod W_prod appendWithLen) ?_
      have h1 := countableChannelMutualInfo_map_le p_prod W_joint splitAtLen
      have h2 : (fun x ↦ (W_joint x).map splitAtLen) = W_prod := by
        funext x; dsimp [W_joint]; rw [PMF.map_comp, hleft_inv, PMF.map_id]
      rwa [h2] at h1
    have hV_marg : (channelOutputPMF p_prod W_joint).map Prod.snd =
        poissonPMF ((m : ℝ≥0) * lam) := twoBlock_snd_output_eq lam m n p₁ p₂
    have hV_ent : Summable fun v : ℕ ↦
        Real.negMulLog (((channelOutputPMF p_prod W_joint).map Prod.snd) v).toReal := by
      rw [hV_marg]; exact summable_negMulLog_poissonPMF ((m : ℝ≥0) * lam)
    have hfst_ge := countableChannelMutualInfo_fst_ge_sub_entropy_snd p_prod W_joint hV_ent
    rw [hiso, countableChannelMutualInfo_prod_channelProd, hV_marg,
      ← poissonEntropyBase2_def] at hfst_ge
    let e := Fin.appendEquiv (α := Bool) m n
    have hW_fst : (fun x : (Fin m → Bool) × (Fin n → Bool) ↦ (W_joint x).map Prod.fst) =
        fun x ↦ prcBlockChannel lam (m + n) (e x) := by
      funext ⟨x₁, x₂⟩; dsimp [W_joint, appendWithLen, e, Fin.appendEquiv]
      rw [PMF.map_comp, prcBlockChannel_fin_append]; rfl
    rw [hW_fst, ← countableChannelMutualInfo_comp_equiv e p_prod (prcBlockChannel lam (m + n))]
      at hfst_ge
    exact hfst_ge.trans (countableChannelMutualInfo_le_prcAuxBlockCapacity lam (m + n)
      (p_prod.map e))
  have h1 : ∀ p₁ : PMF (Fin m → Bool),
      countableChannelMutualInfo p₁ (prcBlockChannel lam m) + prcAuxBlockCapacity lam n ≤
        prcAuxBlockCapacity lam (m + n) + poissonEntropyBase2 ((m : ℝ≥0) * lam) := fun p₁ ↦ by
    rw [← le_sub_iff_add_le', prcAuxBlockCapacity_def (lam := lam) (L := n)]
    refine csSup_le ⟨countableChannelMutualInfo (PMF.uniformFintype (Fin n → Bool))
      (prcBlockChannel lam n), ⟨PMF.uniformFintype (Fin n → Bool), rfl⟩⟩ ?_
    rintro _ ⟨p₂, rfl⟩; dsimp only; linarith [hpoint_ge p₁ p₂]
  have h2 : prcAuxBlockCapacity lam m ≤
      prcAuxBlockCapacity lam (m + n) + poissonEntropyBase2 ((m : ℝ≥0) * lam) -
        prcAuxBlockCapacity lam n := by
    rw [prcAuxBlockCapacity_def (lam := lam) (L := m)]
    refine csSup_le ⟨countableChannelMutualInfo (PMF.uniformFintype (Fin m → Bool))
      (prcBlockChannel lam m), ⟨PMF.uniformFintype (Fin m → Bool), rfl⟩⟩ ?_
    rintro _ ⟨p₁, rfl⟩; dsimp only; linarith [h1 p₁]
  linarith

/-- **Section V multi-block side-information lower bound on `prcAuxBlockCapacity`**:
for any $Q, L \in \mathbb{N}$,
$$Q \cdot L \cdot C_V(L) - Q \cdot H(Z_{L\lambda}) \le Q \cdot L \cdot C_V(Q \cdot L).$$ -/
theorem prcAuxBlockCapacity_mul_ge_sub_poissonEntropy (lam : ℝ≥0) (Q L : ℕ) :
    (Q : ℝ) * prcAuxBlockCapacity lam L -
        (Q : ℝ) * poissonEntropyBase2 ((L : ℝ≥0) * lam) ≤
      prcAuxBlockCapacity lam (Q * L) := by
  induction Q with
  | zero => simp [prcAuxBlockCapacity_nonneg]
  | succ Q ih =>
    rw [Nat.succ_mul, Nat.add_comm (Q * L) L, Nat.cast_add, Nat.cast_one]
    linarith [prcAuxBlockCapacity_add_ge_sub_poissonEntropy lam L (Q * L)]

/-- **Section V multi-block rate lower bound on $C_V(Q \cdot L)$**:
for any $Q > 0$ and $L > 0$,
$$C_V(L) - \frac{1}{L} H(Z_{L\lambda}) \le C_V(Q \cdot L).$$ -/
theorem prcAuxCapacity_mul_ge_sub_poissonEntropy (lam : ℝ≥0) {Q L : ℕ}
    (hQ : 0 < Q) (hL : 0 < L) :
    prcAuxCapacity lam L - poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ) ≤
      prcAuxCapacity lam (Q * L) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [prcAuxCapacity_def, prcAuxCapacity_def, ← sub_div, Nat.cast_mul]
  calc (prcAuxBlockCapacity lam L - poissonEntropyBase2 ((L : ℝ≥0) * lam)) / (L : ℝ)
      = ((Q : ℝ) * prcAuxBlockCapacity lam L -
          (Q : ℝ) * poissonEntropyBase2 ((L : ℝ≥0) * lam)) / ((Q : ℝ) * (L : ℝ)) := by
        rw [← mul_sub, mul_div_mul_left _ _ hQ_pos.ne']
    _ ≤ prcAuxBlockCapacity lam (Q * L) / ((Q : ℝ) * (L : ℝ)) :=
        div_le_div_of_nonneg_right (prcAuxBlockCapacity_mul_ge_sub_poissonEntropy lam Q L)
          (mul_pos hQ_pos hL_pos).le

/-- The $Q$-block repeated input distribution $P_1^*(X)$ on `Fin (L * Q) → Bool` obtained by
repeating a single-block input distribution `p : PMF (Fin L → Bool)` independently across $Q$
blocks of length $L$ (Section V, Eq. `\eqref{LB2}`, line 499). -/
def prcRepeatedInputPMF (L : ℕ) (p : PMF (Fin L → Bool)) :
    (Q : ℕ) → PMF (Fin (L * Q) → Bool)
  | 0 => PMF.uniformFintype (Fin (L * 0) → Bool)
  | Q + 1 =>
    ((prcRepeatedInputPMF L p Q).prod p).map (Fin.appendEquiv (α := Bool) (L * Q) L)

/-- The $Q$-block PRC output distribution on `List Bool` induced by `prcRepeatedInputPMF L p Q`
under `prcBlockChannel lam (L * Q)` (Section V, Eq. `\eqref{LB2}`, lines 495–499). -/
def prcMultiBlockOutputPMF (lam : ℝ≥0) (L : ℕ) (p : PMF (Fin L → Bool)) (Q : ℕ) :
    PMF (List Bool) :=
  channelOutputPMF (prcRepeatedInputPMF L p Q) (prcBlockChannel lam (L * Q))

/-- For every block count $Q \in \mathbb{N}$, the $Q$-block output distribution
`prcMultiBlockOutputPMF lam L p Q` has summable Shannon entropy series. -/
theorem summable_negMulLog_prcMultiBlockOutputPMF (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) (Q : ℕ) :
    Summable fun y : List Bool ↦
      Real.negMulLog (prcMultiBlockOutputPMF lam L p Q y).toReal :=
  summable_negMulLog_prcOutputPMF lam (L * Q) (prcRepeatedInputPMF L p Q)

private lemma appendWithSndLen_injective :
    Function.Injective (fun y : List Bool × List Bool ↦ (y.1 ++ y.2, y.2.length)) := by
  intro ⟨y₁, y₂⟩ ⟨y₁', y₂'⟩ h
  have h1 : (y₁ ++ y₂).take ((y₁ ++ y₂).length - y₂.length) =
      (y₁' ++ y₂').take ((y₁' ++ y₂').length - y₂'.length) := by
    simpa using congrArg (fun z : List Bool × ℕ ↦ z.1.take (z.1.length - z.2)) h
  have h2 : (y₁ ++ y₂).drop ((y₁ ++ y₂).length - y₂.length) =
      (y₁' ++ y₂').drop ((y₁' ++ y₂').length - y₂'.length) := by
    simpa using congrArg (fun z : List Bool × ℕ ↦ z.1.drop (z.1.length - z.2)) h
  simp only [List.length_append, Nat.add_sub_cancel, List.take_left, List.drop_left] at h1 h2
  exact Prod.ext h1 h2

/-- **Section V, line 501 ($H(Y^{N'}) - H(Y^{N'} \mid V^Q) = I(Y^{N'}; V^Q) \ge 0$)**:
for every block count $Q \in \mathbb{N}$ and single-block input distribution
`p : PMF (Fin L → Bool)`, the $Q$-block output Shannon entropy is at least $Q$ times the
single-block conditional output entropy $H(Y_i \mid V_i)$:
$$Q \cdot \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v) \le H(Y^{N'}).$$ -/
theorem prcMultiBlockOutputEntropy_ge_mul_condEntropy (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) (Q : ℕ) :
    (Q : ℝ) * prcSingleBlockCondEntropyGivenLength lam L p ≤
      countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q) := by
  induction Q with
  | zero =>
    simp [countablePMFEntropyBase2_nonneg]
  | succ Q ih =>
    let p_Q := prcRepeatedInputPMF L p Q
    let appendWithSndLen : List Bool × List Bool → List Bool × ℕ :=
      fun y ↦ (y.1 ++ y.2, y.2.length)
    let Q_prod := (prcMultiBlockOutputPMF lam L p Q).prod
      (channelOutputPMF p (prcBlockChannel lam L))
    let Q_joint := Q_prod.map appendWithSndLen
    have hQ_prod_ent : Summable fun z : List Bool × List Bool ↦
        Real.negMulLog (Q_prod z).toReal :=
      summable_negMulLog_prod _ _
        (summable_negMulLog_prcMultiBlockOutputPMF lam L p Q)
        (summable_negMulLog_prcOutputPMF lam L p)
    have hQ_joint_ent : Summable fun z : List Bool × ℕ ↦ Real.negMulLog (Q_joint z).toReal :=
      summable_negMulLog_map_of_injective _ appendWithSndLen_injective hQ_prod_ent
    have hfst : Q_joint.map Prod.fst = prcMultiBlockOutputPMF lam L p (Q + 1) := by
      dsimp [Q_joint, Q_prod, prcMultiBlockOutputPMF]
      rw [PMF.map_comp,
        show (Prod.fst ∘ appendWithSndLen) =
          (Prod.fst ∘ fun y : List Bool × List Bool ↦ (y.1 ++ y.2, y.1.length)) from rfl,
        ← PMF.map_comp, ← twoBlock_joint_output_eq lam (L * Q) L p_Q p]
      exact twoBlock_fst_output_eq lam (L * Q) L p_Q p
    have hsnd : Q_joint.map Prod.snd = poissonPMF ((L : ℝ≥0) * lam) := by
      have hsnd_prod : Q_prod.map Prod.snd = channelOutputPMF p (prcBlockChannel lam L) := by
        dsimp [Q_prod]
        rw [pmf_prod_eq_bind_map, PMF.map_bind]
        have h1 : (fun y₁ : List Bool ↦
            ((channelOutputPMF p (prcBlockChannel lam L)).map fun y₂ ↦ (y₁, y₂)).map Prod.snd) =
            fun _ ↦ channelOutputPMF p (prcBlockChannel lam L) := by
          funext y₁; rw [PMF.map_comp]; exact PMF.map_id _
        rw [h1, PMF.bind_const]
      dsimp [Q_joint]
      rw [PMF.map_comp,
        show (Prod.snd ∘ appendWithSndLen) = List.length ∘ Prod.snd from rfl,
        ← PMF.map_comp, hsnd_prod, channelOutputPMF_def, PMF.map_bind]
      have hlen : (fun a : Fin L → Bool ↦ (prcBlockChannel lam L a).map List.length) =
          fun _ ↦ poissonPMF ((L : ℝ≥0) * lam) := by
        funext a; exact map_length_prcBlockChannel lam L a
      rw [hlen, PMF.bind_const]
    have hV_ent : Summable fun v : ℕ ↦ Real.negMulLog ((Q_joint.map Prod.snd) v).toReal := by
      rw [hsnd]; exact summable_negMulLog_poissonPMF _
    have hsub := countablePMFEntropyBase2_le_add_map_fst_map_snd Q_joint hQ_joint_ent hV_ent
    rw [hfst, hsnd, ← poissonEntropyBase2_def,
      countablePMFEntropyBase2_map_of_injective _ appendWithSndLen_injective,
      countablePMFEntropyBase2_prod _ _
        (summable_negMulLog_prcMultiBlockOutputPMF lam L p Q)
        (summable_negMulLog_prcOutputPMF lam L p),
      prcSingleBlockCondEntropyGivenLength_eq_sub lam L p] at hsub
    push_cast
    linarith

/-- **Section V, Eq. `\eqref{LB2}` (multi-block mutual information lower bound with output entropy
and conditional entropy series, lines 491–499)**: for every block count $Q \in \mathbb{N}$ and
single-block input distribution `p : PMF (Fin L → Bool)` repeated across $Q$ blocks,
$$Q \cdot I(X^L; Y^{L'}) + H(Y^{N'}) -
  Q \cdot \left(H(V_i) + \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v)\right) \le
  I(X^{L Q}; Y^{(L Q)'}).$$ -/
theorem prcMultiBlockMutualInfo_ge_add_outputEntropy_sub_condEntropy (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) (Q : ℕ) :
    (Q : ℝ) * countableChannelMutualInfo p (prcBlockChannel lam L) +
        countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q) -
        (Q : ℝ) * (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p) ≤
      countableChannelMutualInfo (prcRepeatedInputPMF L p Q) (prcBlockChannel lam (L * Q)) := by
  induction Q with
  | zero =>
    have h0_out : prcMultiBlockOutputPMF lam L p 0 = PMF.pure [] := by
      dsimp [prcMultiBlockOutputPMF]
      rw [channelOutputPMF_def]
      have h1 : prcBlockChannel lam 0 = fun _ ↦ PMF.pure [] := by
        funext x
        rw [prcBlockChannel_apply]
        ext y
        rw [PMF.map_apply, PMF.pure_apply]
        have hrep : ∀ r : Fin 0 → ℕ, prcRepeatWord 0 x r = [] := fun r ↦ by
          rw [← List.length_eq_zero_iff, length_prcRepeatWord]
          simp
        simp_rw [hrep]
        split_ifs <;> simp
      rw [h1, PMF.bind_const]
    have h0_ent : countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p 0) = 0 := by
      rw [h0_out, countablePMFEntropyBase2_def]
      have h1 : ∀ y : List Bool, Real.negMulLog ((PMF.pure ([] : List Bool)) y).toReal = 0 :=
        fun y ↦ by
          rw [PMF.pure_apply]
          split_ifs <;> simp
      simp_rw [h1, tsum_zero, zero_div]
    simp [h0_ent, countableChannelMutualInfo_nonneg]
  | succ Q ih =>
    let p_Q := prcRepeatedInputPMF L p Q
    let W_prod := channelProd (prcBlockChannel lam (L * Q)) (prcBlockChannel lam L)
    let appendWithLen : List Bool × List Bool → List Bool × ℕ :=
      fun y ↦ (y.1 ++ y.2, y.1.length)
    let splitAtLen : List Bool × ℕ → List Bool × List Bool :=
      fun z ↦ (z.1.take z.2, z.1.drop z.2)
    have hleft_inv : splitAtLen ∘ appendWithLen = id := by
      funext ⟨y₁, y₂⟩; dsimp [appendWithLen, splitAtLen]; ext <;> simp
    let W_joint : DiscreteChannel ((Fin (L * Q) → Bool) × (Fin L → Bool)) (List Bool × ℕ) :=
      fun x ↦ (W_prod x).map appendWithLen
    have hiso : countableChannelMutualInfo (p_Q.prod p) W_joint =
        countableChannelMutualInfo (p_Q.prod p) W_prod := by
      refine le_antisymm (countableChannelMutualInfo_map_le (p_Q.prod p) W_prod appendWithLen) ?_
      have h1 := countableChannelMutualInfo_map_le (p_Q.prod p) W_joint splitAtLen
      have h2 : (fun x ↦ (W_joint x).map splitAtLen) = W_prod := by
        funext x; dsimp [W_joint]; rw [PMF.map_comp, hleft_inv, PMF.map_id]
      rwa [h2] at h1
    have hQ_joint_eq : channelOutputPMF (p_Q.prod p) W_joint =
        ((prcMultiBlockOutputPMF lam L p Q).prod
          (channelOutputPMF p (prcBlockChannel lam L))).map appendWithLen :=
      twoBlock_joint_output_eq lam (L * Q) L p_Q p
    have hQ_prod_ent : Summable fun z : List Bool × List Bool ↦
        Real.negMulLog ((prcMultiBlockOutputPMF lam L p Q).prod
          (channelOutputPMF p (prcBlockChannel lam L)) z).toReal :=
      summable_negMulLog_prod _ _
        (summable_negMulLog_prcMultiBlockOutputPMF lam L p Q)
        (summable_negMulLog_prcOutputPMF lam L p)
    have hQ_joint_ent : Summable fun z : List Bool × ℕ ↦
        Real.negMulLog (channelOutputPMF (p_Q.prod p) W_joint z).toReal := by
      rw [hQ_joint_eq]
      exact summable_negMulLog_map_of_injective _ appendWithLen_injective hQ_prod_ent
    have hstep :=
      countableChannelMutualInfo_fst_ge_add_entropy_fst_sub_entropy_joint (p_Q.prod p) W_joint
        hQ_joint_ent
    have hfst : (channelOutputPMF (p_Q.prod p) W_joint).map Prod.fst =
        prcMultiBlockOutputPMF lam L p (Q + 1) :=
      twoBlock_fst_output_eq lam (L * Q) L p_Q p
    let e := Fin.appendEquiv (α := Bool) (L * Q) L
    have hW_fst : (fun x : (Fin (L * Q) → Bool) × (Fin L → Bool) ↦ (W_joint x).map Prod.fst) =
        fun x ↦ prcBlockChannel lam (L * Q + L) (e x) := by
      funext ⟨x₁, x₂⟩; dsimp [W_joint, appendWithLen, e, Fin.appendEquiv]
      rw [PMF.map_comp, prcBlockChannel_fin_append]; rfl
    rw [hiso, countableChannelMutualInfo_prod_channelProd, hfst, hQ_joint_eq,
      countablePMFEntropyBase2_map_of_injective _ appendWithLen_injective,
      countablePMFEntropyBase2_prod _ _
        (summable_negMulLog_prcMultiBlockOutputPMF lam L p Q)
        (summable_negMulLog_prcOutputPMF lam L p),
      prcSingleBlockCondEntropyGivenLength_eq_sub lam L p, hW_fst,
      ← countableChannelMutualInfo_comp_equiv e (p_Q.prod p)
        (prcBlockChannel lam (L * Q + L))] at hstep
    change _ ≤ countableChannelMutualInfo (prcRepeatedInputPMF L p (Q + 1))
      (prcBlockChannel lam (L * (Q + 1))) at hstep
    push_cast
    linarith

/-- **Section V, Eq. `\eqref{LB2}` (multi-block auxiliary capacity lower bound, lines 491–499)**:
for any block count $Q \in \mathbb{N}$ and single-block input distribution `p : PMF (Fin L → Bool)`,
$$Q \cdot I(X^L; Y^{L'}) + H(Y^{N'}) -
  Q \cdot \left(H(V_i) + \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v)\right) \le
  (L Q) C_V(L Q).$$ -/
theorem prcAuxBlockCapacity_mul_ge_add_outputEntropy_sub_condEntropy (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) (Q : ℕ) :
    (Q : ℝ) * countableChannelMutualInfo p (prcBlockChannel lam L) +
        countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q) -
        (Q : ℝ) * (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p) ≤
      prcAuxBlockCapacity lam (L * Q) :=
  (prcMultiBlockMutualInfo_ge_add_outputEntropy_sub_condEntropy lam L p Q).trans
    (countableChannelMutualInfo_le_prcAuxBlockCapacity lam (L * Q) (prcRepeatedInputPMF L p Q))

/-- **Section V, Eq. `\eqref{LB2}` (per-bit rate form for $N = L Q$ bits, lines 491–499)**:
for any positive block count `0 < Q`, positive block length `0 < L`, and single-block input
distribution `p : PMF (Fin L → Bool)`,
$$\frac{1}{L} I(p, \mathrm{PRC}_L) + \frac{1}{L Q} H(Y^{(L Q)'}) -
  \frac{1}{L} \left(H(V_i) + \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v)\right) \le
  C_V(L Q).$$ -/
theorem prcAuxCapacity_mul_ge_add_outputEntropy_sub_condEntropy (lam : ℝ≥0) {L Q : ℕ}
    (hL : 0 < L) (hQ : 0 < Q) (p : PMF (Fin L → Bool)) :
    countableChannelMutualInfo p (prcBlockChannel lam L) / (L : ℝ) +
        countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q) / ((L * Q : ℕ) : ℝ) -
        (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p) / (L : ℝ) ≤
      prcAuxCapacity lam (L * Q) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hLQ_pos : (0 : ℝ) < (L : ℝ) * (Q : ℝ) := mul_pos hL_pos hQ_pos
  have h1 := div_le_div_of_nonneg_right
    (prcAuxBlockCapacity_mul_ge_add_outputEntropy_sub_condEntropy lam L p Q) hLQ_pos.le
  rw [prcAuxCapacity_def, Nat.cast_mul]
  have hEq : ((Q : ℝ) * countableChannelMutualInfo p (prcBlockChannel lam L) +
      countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q) -
      (Q : ℝ) * (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
        prcSingleBlockCondEntropyGivenLength lam L p)) / ((L : ℝ) * (Q : ℝ)) =
      countableChannelMutualInfo p (prcBlockChannel lam L) / (L : ℝ) +
        countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q) / ((L : ℝ) * (Q : ℝ)) -
        (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p) / (L : ℝ) := by
    field_simp [hL_pos.ne', hQ_pos.ne']
  linarith

/-- **Section V, Eq. `\eqref{LB2}` at a capacity-achieving single-block input distribution
$P_1^*(X)$ (lines 491–499)**: for any positive block count `0 < Q`, positive block length `0 < L`,
and single-block input distribution `p' : PMF (Fin L → Bool)` achieving `prcAuxBlockCapacity lam L`,
$$C_V(L) + \frac{1}{L Q} H(Y^{(L Q)'}) -
  \frac{1}{L} \left(H(V_i) + \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v)\right) \le
  C_V(L Q).$$ -/
theorem prcAuxCapacity_mul_ge_add_outputEntropy_sub_condEntropy_at_input (lam : ℝ≥0) {L Q : ℕ}
    (hL : 0 < L) (hQ : 0 < Q) (p' : PMF (Fin L → Bool))
    (hp' : prcAuxBlockCapacity lam L ≤ countableChannelMutualInfo p' (prcBlockChannel lam L)) :
    prcAuxCapacity lam L +
        countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p' Q) / ((L * Q : ℕ) : ℝ) -
        (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p') / (L : ℝ) ≤
      prcAuxCapacity lam (L * Q) := by
  have h1 := prcAuxCapacity_mul_ge_add_outputEntropy_sub_condEntropy lam hL hQ p'
  have h2 : prcAuxCapacity lam L ≤
      countableChannelMutualInfo p' (prcBlockChannel lam L) / (L : ℝ) := by
    rw [prcAuxCapacity_def]
    exact div_le_div_of_nonneg_right hp' (Nat.cast_pos.mpr hL).le
  linarith

/-- **Section V, Eq. `\eqref{LB3}` (`C_\lambda \ge C_V - \frac{1}{L} H(V_i)`, line 506)**:
for every positive block length `0 < L`,
$$C_\lambda \ge C_V - \frac{1}{L} H(V_i).$$ -/
theorem prcCapacity_ge_prcAuxCapacity_sub_poissonEntropy (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) :
    prcAuxCapacity lam L - poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ) ≤
      prcCapacity lam := by
  rw [prcCapacity_def]
  refine le_ciInf fun N : ℕ+ ↦ ?_
  calc prcAuxCapacity lam L - poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ)
      ≤ prcAuxCapacity lam (N.val * L) := prcAuxCapacity_mul_ge_sub_poissonEntropy lam N.pos hL
    _ = prcAuxCapacity lam (L * N.val) := by rw [Nat.mul_comm]
    _ ≤ prcAuxCapacity lam N.val := prcAuxCapacity_mul_le lam hL N.pos

/-- **Section V, Eq. `\eqref{LB4}` (general pattern-event conditioned lower bound)**:
$$C_\lambda \ge \frac{1}{L} P(Z^L \in E)\, f(Ch_\lambda(L, E)) -
  \frac{1}{L} H_b(P(Z^L \in E)) - \frac{1}{L} H(Z_{L\lambda}).$$ -/
theorem prcCapacity_ge_patternConditioned (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) :
    (prcEventProb lam L E *
        infoCapacity (prcPatternConditionedChannel lam L R_m E hq hlen)) / (L : ℝ) -
      binEntropyBase2 (prcEventProb lam L E) / (L : ℝ) -
      poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ) ≤
      prcCapacity lam := by
  linarith [prcAuxCapacity_ge_patternConditioned lam hL R_m E hq hlen,
    prcCapacity_ge_prcAuxCapacity_sub_poissonEntropy lam hL]

/-- **Section V, Eq. `\eqref{LB4}` (combined per-bit and output-length conditioned lower bound,
lines 511–518)**:
$$C_\lambda \ge \frac{1}{L} P(r \le r_m, R \le R_m)\, f(Ch_\lambda(L, r \le r_m, R \le R_m)) -
  \frac{1}{L} H_b(P(r \le r_m, R \le R_m)) - \frac{1}{L} H(Z_{L\lambda}).$$ -/
theorem prcCapacity_ge_combinedTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m R_m : ℕ) :
    (prcCombinedProb lam L r_m R_m *
        infoCapacity (prcCombinedTruncatedChannel lam L r_m R_m)) / (L : ℝ) -
      binEntropyBase2 (prcCombinedProb lam L r_m R_m) / (L : ℝ) -
      poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ) ≤
      prcCapacity lam := by
  linarith [prcAuxCapacity_ge_combinedTruncated lam hL r_m R_m,
    prcCapacity_ge_prcAuxCapacity_sub_poissonEntropy lam hL]

/-- **Section V, Eq. `\eqref{LB4}` specialized to per-bit repetition conditioning (`\eqref{new3}` +
`\eqref{LB3}`)**:
$$C_\lambda \ge \frac{1}{L} F(r_m; \lambda)^L\, f(Ch_\lambda(L, r \le r_m)) -
  \frac{1}{L} H_b(F(r_m; \lambda)^L) - \frac{1}{L} H(Z_{L\lambda}).$$ -/
theorem prcCapacity_ge_perBitTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m : ℕ) :
    ((poissonCDF r_m lam) ^ L *
        infoCapacity (prcPerBitTruncatedChannel lam L r_m)) / (L : ℝ) -
      binEntropyBase2 ((poissonCDF r_m lam) ^ L) / (L : ℝ) -
      poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ) ≤
      prcCapacity lam := by
  linarith [prcAuxCapacity_ge_perBitTruncated lam hL r_m,
    prcCapacity_ge_prcAuxCapacity_sub_poissonEntropy lam hL]

/-- **Section V, Eq. `\eqref{LB3}` combined with Section III.A Eq. `\eqref{cap_ineq1}` (line 245,
output-length partitioning lower bound without $H(S)$ penalty)**:
$$C_\lambda \ge \frac{1}{L} F(R_m; L\lambda)\, f(Ch_\lambda(L, R \le R_m)) -
  \frac{1}{L} H(Z_{L\lambda}).$$ -/
theorem prcCapacity_ge_lengthTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ) :
    (poissonCDF R_m ((L : ℝ≥0) * lam) *
        infoCapacity (prcLengthTruncatedChannel lam L R_m)) / (L : ℝ) -
      poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ) ≤
      prcCapacity lam := by
  linarith [prcAuxCapacity_ge_lengthTruncated lam hL R_m,
    prcCapacity_ge_prcAuxCapacity_sub_poissonEntropy lam hL]

end MultiBlockConcatenation

/-! ### Section VI: Blahut–Arimoto precision-adjusted capacity bounds (Eq. `\eqref{UB_LB}`) -/

section BlahutArimotoBounds

/-- **Section VI, Eq. `\eqref{UB_LB}` (first line, precision-adjusted upper bound for general
pattern event $E$)**: if $f(Ch_\lambda(L, E)) - f_{\mathrm{BAA}} \le \epsilon_{\mathrm{BAA}}$, then
$$C_\lambda \le \frac{1}{L} P(Z^L \in E)\bigl(f_{\mathrm{BAA}} + \epsilon_{\mathrm{BAA}}\bigr) +
  1 - P(Z^L \in E).$$ -/
theorem prcCapacity_le_baa_patternConditioned (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) {f_baa eps_baa : ℝ}
    (hbaa_upper : infoCapacity (prcPatternConditionedChannel lam L R_m E hq hlen) - f_baa ≤
      eps_baa) :
    prcCapacity lam ≤
      (prcEventProb lam L E * (f_baa + eps_baa)) / (L : ℝ) + 1 - prcEventProb lam L E := by
  refine (prcCapacity_le_prcAuxCapacity lam hL).trans
    ((prcAuxCapacity_le_patternConditioned lam hL R_m E hq hlen).trans ?_)
  have h1 : prcEventProb lam L E *
      infoCapacity (prcPatternConditionedChannel lam L R_m E hq hlen) ≤
      prcEventProb lam L E * (f_baa + eps_baa) :=
    mul_le_mul_of_nonneg_left (by linarith) hq.le
  have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_pos.mpr hL).le
  linarith

/-- **Section VI, Eq. `\eqref{UB_LB}` (first line, precision-adjusted upper bound for
$\mathcal{B}_1 = \{r \le r_m, R \le R_m\}$, lines 543–546)**:
$$C_\lambda \le \frac{1}{L} P(r \le r_m, R \le R_m)
  \bigl(f_{\mathrm{BAA}} + \epsilon_{\mathrm{BAA}}\bigr) + 1 - P(r \le r_m, R \le R_m).$$ -/
theorem prcCapacity_le_baa_combinedTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m R_m : ℕ)
    {f_baa eps_baa : ℝ}
    (hbaa_upper : infoCapacity (prcCombinedTruncatedChannel lam L r_m R_m) - f_baa ≤ eps_baa) :
    prcCapacity lam ≤
      (prcCombinedProb lam L r_m R_m * (f_baa + eps_baa)) / (L : ℝ) +
        1 - prcCombinedProb lam L r_m R_m :=
  prcCapacity_le_baa_patternConditioned lam hL R_m (prcCombinedFinset L r_m R_m)
    (prcCombinedProb_pos lam L r_m R_m)
    (fun _ hr ↦ (mem_prcCombinedFinset_iff L r_m R_m _).mp hr |>.2) hbaa_upper

/-- **Section VI, Eq. `\eqref{UB_LB}` (precision-adjusted upper bound for per-bit conditioning
$Ch_\lambda(L, r \le r_m)$)**:
$$C_\lambda \le \frac{1}{L} F(r_m; \lambda)^L
  \bigl(f_{\mathrm{BAA}} + \epsilon_{\mathrm{BAA}}\bigr) + 1 - F(r_m; \lambda)^L.$$ -/
theorem prcCapacity_le_baa_perBitTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m : ℕ)
    {f_baa eps_baa : ℝ}
    (hbaa_upper : infoCapacity (prcPerBitTruncatedChannel lam L r_m) - f_baa ≤ eps_baa) :
    prcCapacity lam ≤
      ((poissonCDF r_m lam) ^ L * (f_baa + eps_baa)) / (L : ℝ) +
        1 - (poissonCDF r_m lam) ^ L := by
  rw [← prcPatternPMF_sum_perBitFinset lam L r_m]
  exact prcCapacity_le_baa_patternConditioned lam hL (L * r_m) (prcPerBitFinset L r_m)
    (prcEventProb_perBitFinset_pos lam L r_m)
    (fun _ hr ↦ sum_le_of_mem_prcPerBitFinset hr) hbaa_upper

/-- **Section VI, Eq. `\eqref{UB_LB}` (precision-adjusted upper bound for output-length
truncation $Ch_\lambda(L, R \le R_m)$)**:
$$C_\lambda \le \frac{1}{L} F(R_m; L\lambda)
  \bigl(f_{\mathrm{BAA}} + \epsilon_{\mathrm{BAA}}\bigr) + 1 - F(R_m; L\lambda).$$ -/
theorem prcCapacity_le_baa_lengthTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ)
    {f_baa eps_baa : ℝ}
    (hbaa_upper : infoCapacity (prcLengthTruncatedChannel lam L R_m) - f_baa ≤ eps_baa) :
    prcCapacity lam ≤
      (poissonCDF R_m ((L : ℝ≥0) * lam) * (f_baa + eps_baa)) / (L : ℝ) +
        1 - poissonCDF R_m ((L : ℝ≥0) * lam) := by
  refine (prcCapacity_le_lengthTruncated lam hL R_m).trans ?_
  have h1 : poissonCDF R_m ((L : ℝ≥0) * lam) *
      infoCapacity (prcLengthTruncatedChannel lam L R_m) ≤
      poissonCDF R_m ((L : ℝ≥0) * lam) * (f_baa + eps_baa) :=
    mul_le_mul_of_nonneg_left (by linarith) (poissonCDF_pos R_m ((L : ℝ≥0) * lam)).le
  have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_pos.mpr hL).le
  linarith

/-- **Section VI, Eq. `\eqref{UB_LB}` / `\eqref{LB4}` (precision-adjusted lower bound for
$\mathcal{B}_1 = \{r \le r_m, R \le R_m\}$)**:
$$C_\lambda \ge \frac{1}{L} P(r \le r_m, R \le R_m)\, f_{\mathrm{BAA}} -
  \frac{1}{L} H_b(P(r \le r_m, R \le R_m)) - \frac{1}{L} H(Z_{L\lambda}).$$ -/
theorem prcCapacity_ge_baa_combinedTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m R_m : ℕ)
    {f_baa : ℝ}
    (hbaa_lower : 0 ≤ infoCapacity (prcCombinedTruncatedChannel lam L r_m R_m) - f_baa) :
    (prcCombinedProb lam L r_m R_m * f_baa) / (L : ℝ) -
      binEntropyBase2 (prcCombinedProb lam L r_m R_m) / (L : ℝ) -
      poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ) ≤
      prcCapacity lam := by
  refine le_trans ?_ (prcCapacity_ge_combinedTruncated lam hL r_m R_m)
  have h1 : prcCombinedProb lam L r_m R_m * f_baa ≤
      prcCombinedProb lam L r_m R_m *
        infoCapacity (prcCombinedTruncatedChannel lam L r_m R_m) :=
    mul_le_mul_of_nonneg_left (by linarith) (prcCombinedProb_pos lam L r_m R_m).le
  have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_pos.mpr hL).le
  linarith

/-- **Section VI, Eq. `\eqref{UB_LB}` (second line, precision-adjusted lower bound for
output-length partitioning $\mathcal{B}_1 = \{R \le R_m\}$, lines 547–550)**:
$$C_\lambda \ge \frac{1}{L} F(R_m; L\lambda)\, f_{\mathrm{BAA}} -
  \frac{1}{L} H(Z_{L\lambda}).$$ -/
theorem prcCapacity_ge_baa_lengthTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ)
    {f_baa : ℝ}
    (hbaa_lower : 0 ≤ infoCapacity (prcLengthTruncatedChannel lam L R_m) - f_baa) :
    (poissonCDF R_m ((L : ℝ≥0) * lam) * f_baa) / (L : ℝ) -
      poissonEntropyBase2 ((L : ℝ≥0) * lam) / (L : ℝ) ≤
      prcCapacity lam := by
  refine le_trans ?_ (prcCapacity_ge_lengthTruncated lam hL R_m)
  have h1 : poissonCDF R_m ((L : ℝ≥0) * lam) * f_baa ≤
      poissonCDF R_m ((L : ℝ≥0) * lam) *
        infoCapacity (prcLengthTruncatedChannel lam L R_m) :=
    mul_le_mul_of_nonneg_left (by linarith) (poissonCDF_pos R_m ((L : ℝ≥0) * lam)).le
  have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_pos.mpr hL).le
  linarith

end BlahutArimotoBounds

end Papers.arxiv_2410_02342
