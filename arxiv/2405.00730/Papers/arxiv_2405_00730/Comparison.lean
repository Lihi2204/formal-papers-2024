module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00730.Defs

import Mathlib.Data.EReal.Operations
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Comparison Principle and Signed-Measure Perturbation Bounds

This module formalizes the comparison principle for $m(V)$ and its immediate consequences from
Section 4 (`\label{sec:cp-pt}`) of *Two-step minimization approach to an $L^\infty$-constrained
variational problem with a generalized potential* (`arXiv:2405.00730`), proved unconditionally
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.00730».comparison_principle`: Theorem `\ref{cpmV}` (`\eqref{cpsbc}`),
  two-sided `EReal` comparison bounds for $m(V_1) - m(V_2)$.
* `Papers.«arxiv-2405.00730».mVal_le_of_sub_nonneg` and `Papers.«arxiv-2405.00730».mVal_le_of_le`:
  Corollary `\ref{newcor}`, monotonicity $m(V_2) \le m(V_1)$ when $(V_1 - V_2)(u, u) \ge 0$.
* `Papers.«arxiv-2405.00730».mVal_add_signedMeasure_bounds`: Theorem `\ref{cor4.2}`
  (`\eqref{mu+-}`), Jordan-decomposition total-variation bounds on $m(V + \mu) - m(V)$.

## Source correspondence

* Section 4 (`\label{sec:cp-pt}`, Theorem `\ref{cpmV}`, `\eqref{cpsbc}`, Corollary `\ref{newcor}`,
  Theorem `\ref{cor4.2}`, `\eqref{mu+-}`) of `main.tex`
  (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

private lemma rayleigh_sub_rayleigh (V₁ V₂ : PotentialSpace) (u : H1R) :
    rayleigh u V₁ - rayleigh u V₂ = (V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 := by
  rw [rayleigh_def, rayleigh_def, energy_def, energy_def, PotentialSpace.sub_apply]
  ring

private lemma sInf_diff_le_mVal_sub (V₁ V₂ : PotentialSpace) (h₂ : mVal V₂ ≠ ⊥) :
    sInf ((fun u : H1R ↦ (((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
      {u : H1R | u ≠ 0}) ≤ mVal V₁ - mVal V₂ := by
  let S : Set EReal :=
    (fun u : H1R ↦ (((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
      {u : H1R | u ≠ 0}
  set m₂ : ℝ := (mVal V₂).toReal
  have hm₂_coe : (m₂ : EReal) = mVal V₂ := EReal.coe_toReal (mVal_ne_top V₂) h₂
  have hu₀ : realLineExp 0 1 zero_lt_one ≠ 0 := realLineExp_ne_zero 0 1 zero_lt_one
  have hS_ne_top : sInf S ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨realLineExp 0 1 zero_lt_one, hu₀, rfl⟩)
  have hreal_bound : ∀ r : ℝ, (r : EReal) ≤ sInf S → ((r + m₂ : ℝ) : EReal) ≤ mVal V₁ := by
    intro r hr
    rw [le_mVal_iff]
    intro u hu
    have hle_u : (r : EReal) ≤ (((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal) :=
      hr.trans (sInf_le ⟨u, hu, rfl⟩)
    rw [EReal.coe_le_coe_iff, ← rayleigh_sub_rayleigh] at hle_u
    have hm₂_le : m₂ ≤ rayleigh u V₂ := by
      rw [← EReal.coe_le_coe_iff, hm₂_coe]
      exact mVal_le_rayleigh V₂ hu
    rw [EReal.coe_le_coe_iff]
    linarith
  by_cases hs_bot : sInf S = ⊥
  · rw [hs_bot]; exact bot_le
  · set s : ℝ := (sInf S).toReal
    have hs_coe : (s : EReal) = sInf S := EReal.coe_toReal hS_ne_top hs_bot
    have hm₁_ge : ((s + m₂ : ℝ) : EReal) ≤ mVal V₁ := hreal_bound s hs_coe.le
    have h₁ : mVal V₁ ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hm₁_ge
      exact not_le_of_gt (EReal.bot_lt_coe _) hm₁_ge
    set m₁ : ℝ := (mVal V₁).toReal
    have hm₁_coe : (m₁ : EReal) = mVal V₁ := EReal.coe_toReal (mVal_ne_top V₁) h₁
    rw [← hm₁_coe, EReal.coe_le_coe_iff] at hm₁_ge
    rw [← hs_coe, ← hm₁_coe, ← hm₂_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

private lemma sSup_diff_eq_neg_sInf_swap (V₁ V₂ : PotentialSpace) :
    sSup ((fun u : H1R ↦ (((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
        {u : H1R | u ≠ 0}) =
      -sInf ((fun u : H1R ↦ (((V₂ - V₁).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
        {u : H1R | u ≠ 0}) := by
  let S : Set EReal :=
    (fun u : H1R ↦ (((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
      {u : H1R | u ≠ 0}
  let S' : Set EReal :=
    (fun u : H1R ↦ (((V₂ - V₁).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
      {u : H1R | u ≠ 0}
  have hneg_elem : ∀ u : H1R,
      (((V₂ - V₁).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal) =
        -(((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal) := fun u ↦ by
    rw [← EReal.coe_neg]
    congr 1
    simp only [PotentialSpace.sub_apply]
    ring
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    have hmem : -(((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal) ∈ S' :=
      ⟨u, hu, hneg_elem u⟩
    have hle : sInf S' ≤ -(((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal) :=
      sInf_le hmem
    rw [← EReal.neg_le_neg_iff, neg_neg] at hle
    exact hle
  · rw [← EReal.neg_le_neg_iff, neg_neg]
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [hneg_elem u, EReal.neg_le_neg_iff]
    exact le_sSup ⟨u, hu, rfl⟩

/-- **Comparison principle for $m(V)$** (Theorem `\ref{cpmV}`, `\eqref{cpsbc}`):
for $V_1, V_2 \in X$ with $m(V_1) \neq -\infty$ or $m(V_2) \neq -\infty$,
$$\inf_{u \in H^1(\mathbb{R}), u \neq 0} \frac{(V_1 - V_2)(u, u)}{\|u\|_\infty^2}
  \le m(V_1) - m(V_2) \le
  \sup_{u \in H^1(\mathbb{R}), u \neq 0} \frac{(V_1 - V_2)(u, u)}{\|u\|_\infty^2}.$$ -/
theorem comparison_principle (V₁ V₂ : PotentialSpace) (hm : mVal V₁ ≠ ⊥ ∨ mVal V₂ ≠ ⊥) :
    let S : Set EReal :=
      (fun u : H1R ↦ (((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
        {u : H1R | u ≠ 0}
    sInf S ≤ mVal V₁ - mVal V₂ ∧ mVal V₁ - mVal V₂ ≤ sSup S := by
  dsimp only
  let S : Set EReal :=
    (fun u : H1R ↦ (((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
      {u : H1R | u ≠ 0}
  refine ⟨?_, ?_⟩
  · by_cases h₂ : mVal V₂ = ⊥
    · have h₁ : mVal V₁ ≠ ⊥ := hm.resolve_right (not_not.mpr h₂)
      rw [h₂, EReal.sub_bot h₁]
      exact le_top
    · exact sInf_diff_le_mVal_sub V₁ V₂ h₂
  · by_cases h₁ : mVal V₁ = ⊥
    · rw [h₁, EReal.bot_sub]
      exact bot_le
    · rw [sSup_diff_eq_neg_sInf_swap]
      have hswap := sInf_diff_le_mVal_sub V₂ V₁ h₁
      rw [← EReal.neg_le_neg_iff] at hswap
      have hsub_le : mVal V₁ - mVal V₂ ≤ -(mVal V₂ - mVal V₁) := by
        by_cases h₂ : mVal V₂ = ⊥
        · rw [h₂, EReal.sub_bot h₁, EReal.bot_sub, EReal.neg_bot]
        · have hm₁ : ((mVal V₁).toReal : EReal) = mVal V₁ :=
            EReal.coe_toReal (mVal_ne_top V₁) h₁
          have hm₂ : ((mVal V₂).toReal : EReal) = mVal V₂ :=
            EReal.coe_toReal (mVal_ne_top V₂) h₂
          rw [← hm₁, ← hm₂, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg, neg_sub]
      exact hsub_le.trans hswap

/-- **Monotonicity of $m(V)$** (Corollary `\ref{newcor}`): under $m(V_1) \neq -\infty$ or
$m(V_2) \neq -\infty$, if $(V_1 - V_2)(u, u) \ge 0$ for all $u \in H^1(\mathbb{R})$, then
$m(V_2) \le m(V_1)$. -/
theorem mVal_le_of_sub_nonneg {V₁ V₂ : PotentialSpace} (hm : mVal V₁ ≠ ⊥ ∨ mVal V₂ ≠ ⊥)
    (hle : ∀ u : H1R, 0 ≤ (V₁ - V₂).val u u) : mVal V₂ ≤ mVal V₁ := by
  have hcomp := (comparison_principle V₁ V₂ hm).1
  have hsInf_nonneg : (0 : EReal) ≤
      sInf ((fun u : H1R ↦ (((V₁ - V₂).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
        {u : H1R | u ≠ 0}) := by
    refine le_sInf ?_
    rintro _ ⟨u, _, rfl⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact div_nonneg (hle u) (sq_nonneg _)
  have hdiff_nonneg : (0 : EReal) ≤ mVal V₁ - mVal V₂ := hsInf_nonneg.trans hcomp
  by_cases h₂ : mVal V₂ = ⊥
  · rw [h₂]; exact bot_le
  · have h₁ : mVal V₁ ≠ ⊥ := by
      intro hbot
      rw [hbot, EReal.bot_sub] at hdiff_nonneg
      exact not_le_of_gt (EReal.bot_lt_coe 0) hdiff_nonneg
    have hm₁ : ((mVal V₁).toReal : EReal) = mVal V₁ := EReal.coe_toReal (mVal_ne_top V₁) h₁
    have hm₂ : ((mVal V₂).toReal : EReal) = mVal V₂ := EReal.coe_toReal (mVal_ne_top V₂) h₂
    rw [← hm₁, ← hm₂, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hdiff_nonneg
    rw [← hm₁, ← hm₂, EReal.coe_le_coe_iff]
    linarith

/-- Unconditional monotonicity of $m(V)$: if $V_2(u, u) \le V_1(u, u)$ for all
$u \in H^1(\mathbb{R})$, then $m(V_2) \le m(V_1)$. -/
theorem mVal_le_of_le {V₁ V₂ : PotentialSpace} (hle : ∀ u : H1R, V₂.val u u ≤ V₁.val u u) :
    mVal V₂ ≤ mVal V₁ := by
  by_cases h₂ : mVal V₂ = ⊥
  · rw [h₂]; exact bot_le
  · exact mVal_le_of_sub_nonneg (Or.inr h₂) fun u ↦ by
      rw [PotentialSpace.sub_apply]
      exact sub_nonneg.mpr (hle u)

private lemma signedMeasure_jordan_bounds (μ : SignedMeasureBV) (u : H1R) :
    -(realLineSupNorm u) ^ 2 * μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ ≤
        (ofSignedMeasure μ).val u u ∧
      (ofSignedMeasure μ).val u u ≤
        (realLineSupNorm u) ^ 2 *
          μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ realLineEval u x * realLineEval u x)
      μ.toSignedMeasure.variation :=
    ((continuous_realLineEval u).mul (continuous_realLineEval u)).aestronglyMeasurable
  have hint : μ.toSignedMeasure.Integrable (fun x ↦ realLineEval u x * realLineEval u x) := by
    refine Integrable.of_bound hmeas ((realLineSupNorm u) ^ 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (abs_realLineEval_le_realLineSupNorm u x)
      (abs_realLineEval_le_realLineSupNorm u x) (abs_nonneg _) (realLineSupNorm_nonneg u)
  have hsplit := VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
    μ.toSignedMeasure hint
  have hvar := SignedMeasure.totalVariation_eq_variation μ.toSignedMeasure
  have hfin_var : IsFiniteMeasure μ.toSignedMeasure.variation := inferInstance
  have hfin_tot : IsFiniteMeasure (SignedMeasure.totalVariation μ.toSignedMeasure) := by
    rwa [hvar]
  have hfin_p : IsFiniteMeasure μ.toSignedMeasure.toJordanDecomposition.posPart :=
    isFiniteMeasure_of_le (SignedMeasure.totalVariation μ.toSignedMeasure)
      (Measure.le_add_right le_rfl)
  have hfin_n : IsFiniteMeasure μ.toSignedMeasure.toJordanDecomposition.negPart :=
    isFiniteMeasure_of_le (SignedMeasure.totalVariation μ.toSignedMeasure)
      (Measure.le_add_left le_rfl)
  have hp_int : Integrable (fun x ↦ realLineEval u x * realLineEval u x)
      μ.toSignedMeasure.toJordanDecomposition.posPart :=
    hint.mono_measure (by rw [← hvar]; exact Measure.le_add_right le_rfl)
  have hn_int : Integrable (fun x ↦ realLineEval u x * realLineEval u x)
      μ.toSignedMeasure.toJordanDecomposition.negPart :=
    hint.mono_measure (by rw [← hvar]; exact Measure.le_add_left le_rfl)
  have hpt_nonneg : ∀ x, 0 ≤ realLineEval u x * realLineEval u x := fun x ↦ mul_self_nonneg _
  have hpt_le : ∀ x, realLineEval u x * realLineEval u x ≤ (realLineSupNorm u) ^ 2 := fun x ↦ by
    rw [← sq, ← sq_abs (realLineEval u x), sq, sq]
    exact mul_self_le_mul_self (abs_nonneg _) (abs_realLineEval_le_realLineSupNorm u x)
  have hp_nonneg : 0 ≤ ∫ x, realLineEval u x * realLineEval u x
      ∂μ.toSignedMeasure.toJordanDecomposition.posPart :=
    integral_nonneg hpt_nonneg
  have hn_nonneg : 0 ≤ ∫ x, realLineEval u x * realLineEval u x
      ∂μ.toSignedMeasure.toJordanDecomposition.negPart :=
    integral_nonneg hpt_nonneg
  have hp_le : ∫ x, realLineEval u x * realLineEval u x
      ∂μ.toSignedMeasure.toJordanDecomposition.posPart ≤
      (realLineSupNorm u) ^ 2 *
        μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ := by
    refine (integral_mono hp_int (integrable_const _) hpt_le).trans_eq ?_
    simp [measureReal_def, mul_comm]
  have hn_le : ∫ x, realLineEval u x * realLineEval u x
      ∂μ.toSignedMeasure.toJordanDecomposition.negPart ≤
      (realLineSupNorm u) ^ 2 *
        μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ := by
    refine (integral_mono hn_int (integrable_const _) hpt_le).trans_eq ?_
    simp [measureReal_def, mul_comm]
  rw [ofSignedMeasure_apply, hsplit]
  exact ⟨by linarith, by linarith⟩

/-- **Signed-measure perturbation bounds for $m(V)$** (Theorem `\ref{cor4.2}`, `\eqref{mu+-}`):
for $V \in X$ with $m(V) \neq -\infty$ and $\mu \in \mathcal{M}_1(\mathbb{R})$,
$$-|\mu_-|_{TV} \le m(V + \mu) - m(V) \le |\mu_+|_{TV}$$
and consequently $|m(V + \mu) - m(V)| \le \max(|\mu_-|_{TV}, |\mu_+|_{TV}) \le |\mu|_{TV}$. -/
theorem mVal_add_signedMeasure_bounds (V : PotentialSpace) (hm : mVal V ≠ ⊥)
    (μ : SignedMeasureBV) :
    let μPosTV := μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ
    let μNegTV := μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ
    ((-μNegTV : ℝ) : EReal) ≤ mVal (V + ofSignedMeasure μ) - mVal V ∧
    mVal (V + ofSignedMeasure μ) - mVal V ≤ ((μPosTV : ℝ) : EReal) ∧
    mVal (V + ofSignedMeasure μ) ≠ ⊥ ∧
    |(mVal (V + ofSignedMeasure μ) - mVal V).toReal| ≤ max μNegTV μPosTV ∧
    max μNegTV μPosTV ≤ ‖μ‖ := by
  dsimp only
  let μPosTV : ℝ := μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ
  let μNegTV : ℝ := μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ
  let Vμ : PotentialSpace := V + ofSignedMeasure μ
  have hcomp := comparison_principle Vμ V (Or.inr hm)
  have hsub_eq : Vμ - V = ofSignedMeasure μ := add_sub_cancel_left V _
  rw [hsub_eq] at hcomp
  have hsInf_ge : ((-μNegTV : ℝ) : EReal) ≤
      sInf ((fun u : H1R ↦
        (((ofSignedMeasure μ).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
          {u : H1R | u ≠ 0}) := by
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hsup2 : 0 < (realLineSupNorm u) ^ 2 := sq_pos_of_pos ((realLineSupNorm_pos_iff u).mpr hu)
    rw [le_div_iff₀ hsup2]
    have hlo := (signedMeasure_jordan_bounds μ u).1
    linarith
  have hsSup_le :
      sSup ((fun u : H1R ↦
        (((ofSignedMeasure μ).val u u / (realLineSupNorm u) ^ 2 : ℝ) : EReal)) ''
          {u : H1R | u ≠ 0}) ≤ ((μPosTV : ℝ) : EReal) := by
    refine sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hsup2 : 0 < (realLineSupNorm u) ^ 2 := sq_pos_of_pos ((realLineSupNorm_pos_iff u).mpr hu)
    rw [div_le_iff₀ hsup2]
    have hhi := (signedMeasure_jordan_bounds μ u).2
    linarith
  have hlo_ereal : ((-μNegTV : ℝ) : EReal) ≤ mVal Vμ - mVal V :=
    hsInf_ge.trans hcomp.1
  have hhi_ereal : mVal Vμ - mVal V ≤ ((μPosTV : ℝ) : EReal) :=
    hcomp.2.trans hsSup_le
  have hm_add_ne_bot : mVal Vμ ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.bot_sub] at hlo_ereal
    exact not_le_of_gt (EReal.bot_lt_coe _) hlo_ereal
  have hmV_coe : ((mVal V).toReal : EReal) = mVal V := EReal.coe_toReal (mVal_ne_top V) hm
  have hmAdd_coe : ((mVal Vμ).toReal : EReal) = mVal Vμ :=
    EReal.coe_toReal (mVal_ne_top _) hm_add_ne_bot
  have hdiff_coe : (((mVal Vμ).toReal - (mVal V).toReal : ℝ) : EReal) = mVal Vμ - mVal V := by
    rw [EReal.coe_sub, hmAdd_coe, hmV_coe]
  have hlo_real : -μNegTV ≤ (mVal Vμ - mVal V).toReal := by
    rw [← hdiff_coe, EReal.toReal_coe]
    rw [← hdiff_coe, EReal.coe_le_coe_iff] at hlo_ereal
    exact hlo_ereal
  have hhi_real : (mVal Vμ - mVal V).toReal ≤ μPosTV := by
    rw [← hdiff_coe, EReal.toReal_coe]
    rw [← hdiff_coe, EReal.coe_le_coe_iff] at hhi_ereal
    exact hhi_ereal
  have habs_le : |(mVal Vμ - mVal V).toReal| ≤ max μNegTV μPosTV := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [le_max_left μNegTV μPosTV]
    · exact hhi_real.trans (le_max_right μNegTV μPosTV)
  have hmax_le : max μNegTV μPosTV ≤ ‖μ‖ := by
    have hsum_le := (posPart_add_negPart_eq_norm μ).le
    have hp_nn : 0 ≤ μPosTV := measureReal_nonneg
    have hn_nn : 0 ≤ μNegTV := measureReal_nonneg
    exact max_le (by linarith) (by linarith)
  exact ⟨hlo_ereal, hhi_ereal, hm_add_ne_bot, habs_le, hmax_le⟩

end Papers.arxiv_2405_00730
