/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, Gajath Gunatillake,
   "Hereditary completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their
   closed span in $L^2 (a, b)$ and Spectral Synthesis", arXiv:2401.01132,
   https://arxiv.org/abs/2401.01132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01132.HereditaryCompleteness

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Construction and Convergence of the Synthesis Operator on $\mathcal{H}_\Lambda(a, b)$

This module formalizes Subsection 4.1 of Elias Zikkos and Gajath Gunatillake, *"Hereditary
completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their closed span
in $L^2 (a, b)$ and Spectral Synthesis"* (`arXiv:2401.01132`):
1. Coefficient-weight estimates (`dualCoeff_mul_seq_norm_le`), decay `u n → 0`
   (`tendsto_zero_of_norm_le_exp`), and Example 4.1 (`exampleShiftSeq`, $u_n = e^{-\delta
   \lambda_n}$).
2. Construction of the rank-one summands (`synthesisOpTerm`), finite-rank partial sums
   (`synthesisOpPartial`), and the bounded linear operator $T$ (`synthesisOp`) on
   $\mathcal{H}_\Lambda(a, b)$.
3. Operator-norm exponential decay (`norm_synthesisOpTerm_le`), operator-norm convergence
   (`tendsto_synthesisOpPartial`), $L^2(a, b)$ convergence (`hasSum_synthesisOp_apply`), the
   boundedness estimate deduced from the series (`synthesisOp_norm_bound`), and analytic
   half-plane representation on $\{\mathrm{Re}\,z < b + \delta\}$ (`synthesisOpFun`,
   `synthesisOpFun_analytic_and_uniform`, `synthesisOp_ae_eq_synthesisOpFun`).

## Main declarations

* `Papers.arxiv_2401_01132.dualCoeff_mul_seq_norm_le`,
  `Papers.arxiv_2401_01132.tendsto_zero_of_norm_le_exp`,
  `Papers.arxiv_2401_01132.exampleShiftSeq`
* `Papers.arxiv_2401_01132.synthesisOpTerm`, `Papers.arxiv_2401_01132.synthesisOpPartial`,
  `Papers.arxiv_2401_01132.synthesisOp`, `Papers.arxiv_2401_01132.norm_synthesisOpTerm_le`,
  `Papers.arxiv_2401_01132.summable_synthesisOpTerm`,
  `Papers.arxiv_2401_01132.hasSum_synthesisOpTerm`,
  `Papers.arxiv_2401_01132.tendsto_synthesisOpPartial`,
  `Papers.arxiv_2401_01132.hasSum_synthesisOp_apply`,
  `Papers.arxiv_2401_01132.synthesisOp_norm_bound`
* `Papers.arxiv_2401_01132.synthesisOpFun`,
  `Papers.arxiv_2401_01132.synthesisOpFun_analytic_and_uniform`,
  `Papers.arxiv_2401_01132.synthesisOp_ae_eq_synthesisOpFun`

## Source correspondence (`main.tex`, `arXiv:2401.01132`)

* Section 4.1, `\label{un}`: `tendsto_zero_of_norm_le_exp`
* Section 4.1, Example 4.1: `exampleShiftSeq`,
  `exampleShiftSeq_injective`, `exampleShiftSeq_ne_zero`, `exampleShiftSeq_norm_le`
* Section 4.1, and Remark:
  `dualCoeff_mul_seq_norm_le`, `synthesisOpTerm`, `synthesisOpPartial`, `synthesisOp`,
  `norm_synthesisOpTerm_le`, `summable_synthesisOpTerm`, `hasSum_synthesisOpTerm`,
  `tendsto_synthesisOpPartial`, `hasSum_synthesisOp_apply`, `synthesisOp_norm_bound`,
  `synthesisOpFun`, `synthesisOpFun_analytic_and_uniform`, `synthesisOp_ae_eq_synthesisOpFun`

## Formalization Notes

None for the operator construction in Subsection 4.1.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2401_01132

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Coefficient Decay, Shift Weight Example, and Operator Construction -/

section OperatorConstruction

/-- Combined coefficient-weight bound (relation `\label{upperbound}`): if `‖u n‖ ≤ exp (-δ * Λ n)`
and `0 < ε`, then `∃ m > 0` independent of `n` and `f ∈ expClosedSpan a b Λ` such that
`‖paperInner f (expDualVec n) * u n‖ ≤ ‖f‖ * m * exp ((-b - δ + ε) * Λ n)`. -/
theorem dualCoeff_mul_seq_norm_le {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∀ (f : expClosedSpan a b Λ) (n : ℕ),
      ‖paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n‖ ≤
        ‖f‖ * m * Real.exp ((-b - δ + ε) * Λ n) := by
  obtain ⟨m, hm, hbd⟩ := expDualVec_norm_le hab hΛ hε
  refine ⟨m, hm, fun f n ↦ ?_⟩
  have hinner : ‖paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))
      (expDualVec a b Λ n)‖ ≤ m * Real.exp ((-b + ε) * Λ n) * ‖f‖ := by
    rw [paperInner_apply]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _))
  rw [norm_mul]
  calc ‖paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n)‖ * ‖u n‖
      ≤ (m * Real.exp ((-b + ε) * Λ n) * ‖f‖) * Real.exp (-δ * Λ n) :=
        mul_le_mul hinner (hu_bd n) (norm_nonneg _) (by positivity)
    _ = ‖f‖ * m * (Real.exp ((-b + ε) * Λ n) * Real.exp (-δ * Λ n)) := by ring
    _ = ‖f‖ * m * Real.exp ((-b - δ + ε) * Λ n) := by
        rw [← Real.exp_add]
        congr 2; ring

/-- Any weight sequence `u : ℕ → ℂ` dominated by `exp (-δ * Λ n)` with `δ > 0` tends to `0`. -/
theorem tendsto_zero_of_norm_le_exp {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) {δ : ℝ} (hδ : 0 < δ)
    {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) :
    Tendsto u atTop (𝓝 0) := by
  have hneg : Tendsto (fun n : ℕ ↦ -δ * Λ n) atTop atBot := by
    have hmul : Tendsto (fun n : ℕ ↦ δ * Λ n) atTop atTop :=
      hΛ.tendsto_atTop.const_mul_atTop hδ
    simpa [neg_mul] using tendsto_neg_atBot_iff.mpr hmul
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-δ * Λ n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hnorm : Tendsto (fun n : ℕ ↦ ‖u n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
      (fun _ ↦ norm_nonneg _) hu_bd
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Canonical exponential weight sequence `n ↦ exp (-δ * Λ n)` (Example 4.1). -/
def exampleShiftSeq (Λ : ℕ → ℝ) (δ : ℝ) (n : ℕ) : ℂ :=
  ((Real.exp (-δ * Λ n) : ℝ) : ℂ)

/-- Definitional unfolding of `exampleShiftSeq`. -/
theorem exampleShiftSeq_def (Λ : ℕ → ℝ) (δ : ℝ) (n : ℕ) :
    exampleShiftSeq Λ δ n = ((Real.exp (-δ * Λ n) : ℝ) : ℂ) := rfl

/-- Evaluation lemma for `exampleShiftSeq`. -/
@[simp, grind =]
theorem exampleShiftSeq_apply (Λ : ℕ → ℝ) (δ : ℝ) (n : ℕ) :
    exampleShiftSeq Λ δ n = ((Real.exp (-δ * Λ n) : ℝ) : ℂ) := rfl

/-- Pairwise distinctness of `exampleShiftSeq Λ δ` for `lkCondition Λ` and `δ ≠ 0`. -/
theorem exampleShiftSeq_injective {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (exampleShiftSeq Λ δ) := by
  intro m n hmn
  have heq : Real.exp (-δ * Λ m) = Real.exp (-δ * Λ n) := Complex.ofReal_injective hmn
  have hmul : -δ * Λ m = -δ * Λ n := Real.exp_injective heq
  exact hΛ.strictMono.injective (mul_left_cancel₀ (neg_ne_zero.mpr hδ) hmul)

/-- Non-vanishing of `exampleShiftSeq Λ δ n` for every `n : ℕ`. -/
theorem exampleShiftSeq_ne_zero (Λ : ℕ → ℝ) (δ : ℝ) (n : ℕ) :
    exampleShiftSeq Λ δ n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

/-- Exponential norm equality/bound `‖exampleShiftSeq Λ δ n‖ ≤ exp (-δ * Λ n)`. -/
theorem exampleShiftSeq_norm_le (Λ : ℕ → ℝ) (δ : ℝ) (n : ℕ) :
    ‖exampleShiftSeq Λ δ n‖ ≤ Real.exp (-δ * Λ n) := by
  rw [exampleShiftSeq_apply, Complex.norm_of_nonneg (Real.exp_pos _).le]

/-- Rank-one summand operator `f ↦ (u n * ⟪r_n, f⟫) • e_n` on `expClosedSpan a b Λ`. -/
def synthesisOpTerm (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ) (n : ℕ) :
    expClosedSpan a b Λ →L[ℂ] expClosedSpan a b Λ :=
  (u n • innerSL ℂ (expClosedSpanDualVec a b Λ n)).smulRight (expClosedSpanVec a b Λ n)

/-- Definitional unfolding of `synthesisOpTerm`. -/
theorem synthesisOpTerm_def (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ) (n : ℕ) :
    synthesisOpTerm a b Λ u n =
      (u n • innerSL ℂ (expClosedSpanDualVec a b Λ n)).smulRight (expClosedSpanVec a b Λ n) :=
  rfl

/-- Application formula for `synthesisOpTerm`. -/
@[simp, grind =]
theorem synthesisOpTerm_apply (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ) (n : ℕ)
    (f : expClosedSpan a b Λ) :
    synthesisOpTerm a b Λ u n f =
      (paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n) •
        expClosedSpanVec a b Λ n := by
  simp only [synthesisOpTerm_def, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1
  rw [paperInner_apply, mul_comm]
  rfl

/-- Finite-rank partial sum `∑ n ∈ Finset.range m, synthesisOpTerm a b Λ u n`. -/
def synthesisOpPartial (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ) (m : ℕ) :
    expClosedSpan a b Λ →L[ℂ] expClosedSpan a b Λ :=
  ∑ n ∈ Finset.range m, synthesisOpTerm a b Λ u n

/-- Definitional unfolding of `synthesisOpPartial`. -/
theorem synthesisOpPartial_def (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ) (m : ℕ) :
    synthesisOpPartial a b Λ u m = ∑ n ∈ Finset.range m, synthesisOpTerm a b Λ u n := rfl

/-- The compact non-normal synthesis operator `T = ∑' n, (u n • innerSL r_n).smulRight e_n` on
`expClosedSpan a b Λ`. -/
def synthesisOp (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ) :
    expClosedSpan a b Λ →L[ℂ] expClosedSpan a b Λ :=
  ∑' n : ℕ, synthesisOpTerm a b Λ u n

/-- Definitional unfolding of `synthesisOp`. -/
theorem synthesisOp_def (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ) :
    synthesisOp a b Λ u = ∑' n : ℕ, synthesisOpTerm a b Λ u n := rfl

/-- Operator-norm exponential decay of the rank-one summands `synthesisOpTerm a b Λ u n`. -/
theorem norm_synthesisOpTerm_le {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) :
    ∃ M > 0, ∀ n : ℕ, ‖synthesisOpTerm a b Λ u n‖ ≤ M * Real.exp (-(δ / 2) * Λ n) := by
  obtain ⟨m, hm, hdual⟩ := expDualVec_norm_le hab hΛ (half_pos hδ)
  have hsqrt_pos : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  refine ⟨m * Real.sqrt (b - a), mul_pos hm hsqrt_pos, fun n ↦ ?_⟩
  rw [synthesisOpTerm_def, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
    innerSL_apply_norm]
  have he_bd : ‖expClosedSpanVec a b Λ n‖ ≤ Real.sqrt (b - a) * Real.exp (Λ n * b) := by
    change ‖expVec a b Λ n‖ ≤ _
    exact expVec_norm_le hab.le (hΛ.pos n).le
  have hdu : ‖expClosedSpanDualVec a b Λ n‖ ≤ m * Real.exp ((-b + δ / 2) * Λ n) := by
    change ‖expDualVec a b Λ n‖ ≤ _
    exact hdual n
  calc ‖u n‖ * ‖expClosedSpanDualVec a b Λ n‖ * ‖expClosedSpanVec a b Λ n‖
      ≤ Real.exp (-δ * Λ n) * (m * Real.exp ((-b + δ / 2) * Λ n)) *
          (Real.sqrt (b - a) * Real.exp (Λ n * b)) := by
        refine mul_le_mul (mul_le_mul (hu_bd n) hdu (norm_nonneg _) (Real.exp_pos _).le)
          he_bd (norm_nonneg _) (by positivity)
    _ = (m * Real.sqrt (b - a)) *
          (Real.exp (-δ * Λ n) * Real.exp ((-b + δ / 2) * Λ n) * Real.exp (Λ n * b)) := by ring
    _ = (m * Real.sqrt (b - a)) * Real.exp (-(δ / 2) * Λ n) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2; ring

/-- Operator-norm summability of `synthesisOpTerm a b Λ u`. -/
theorem summable_synthesisOpTerm {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) :
    Summable (synthesisOpTerm a b Λ u) := by
  obtain ⟨M, _, hbd⟩ := norm_synthesisOpTerm_le hab hΛ hδ hu_bd
  have hsum : Summable (fun n : ℕ ↦ M * Real.exp (-(δ / 2) * Λ n)) :=
    (hΛ.summable_exp_neg_mul (half_pos hδ)).mul_left M
  exact Summable.of_norm_bounded hsum hbd

/-- `HasSum` convergence in operator norm for `synthesisOp`. -/
theorem hasSum_synthesisOpTerm {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) :
    HasSum (synthesisOpTerm a b Λ u) (synthesisOp a b Λ u) :=
  (summable_synthesisOpTerm hab hΛ hδ hu_bd).hasSum

/-- Uniform operator-norm convergence `synthesisOpPartial → synthesisOp`. -/
theorem tendsto_synthesisOpPartial {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) :
    Tendsto (synthesisOpPartial a b Λ u) atTop (𝓝 (synthesisOp a b Λ u)) :=
  (hasSum_synthesisOpTerm hab hΛ hδ hu_bd).tendsto_sum_nat

/-- `L²(a, b)` norm convergence of the series `(4.3)` inside `expClosedSpan a b Λ`. -/
theorem hasSum_synthesisOp_apply {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n))
    (f : expClosedSpan a b Λ) :
    HasSum
      (fun n : ℕ ↦
        (paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n) •
          expClosedSpanVec a b Λ n)
      (synthesisOp a b Λ u f) := by
  have h := (ContinuousLinearMap.apply ℂ (expClosedSpan a b Λ) f).hasSum
    (hasSum_synthesisOpTerm hab hΛ hδ hu_bd)
  simpa only [ContinuousLinearMap.apply_apply, synthesisOpTerm_apply] using h

/-- Bounded-operator norm estimate (Section 4.1 Remark): deduced directly from the termwise
norm bounds (`norm_synthesisOpTerm_le`) and the `L²(a, b)` series convergence
(`hasSum_synthesisOp_apply`), `∃ N > 0, ∀ f, ‖T f‖ ≤ N * ‖f‖`. -/
theorem synthesisOp_norm_bound {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) :
    ∃ N : ℝ, 0 < N ∧ ∀ f : expClosedSpan a b Λ, ‖synthesisOp a b Λ u f‖ ≤ N * ‖f‖ := by
  obtain ⟨M, hM, hterm⟩ := norm_synthesisOpTerm_le hab hΛ hδ hu_bd
  have hsum : Summable (fun n : ℕ ↦ M * Real.exp (-(δ / 2) * Λ n)) :=
    (hΛ.summable_exp_neg_mul (half_pos hδ)).mul_left M
  let N : ℝ := ∑' n : ℕ, M * Real.exp (-(δ / 2) * Λ n)
  have hN_pos : 0 < N :=
    lt_of_lt_of_le (mul_pos hM (Real.exp_pos _))
      (hsum.le_tsum 0 fun _ _ ↦ by positivity)
  refine ⟨N, hN_pos, fun f ↦ ?_⟩
  have hhas := hasSum_synthesisOp_apply hab hΛ hδ hu_bd f
  have hnorm_le : ∀ n : ℕ,
      ‖(paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n) •
          expClosedSpanVec a b Λ n‖ ≤
        (M * Real.exp (-(δ / 2) * Λ n)) * ‖f‖ := fun n ↦ by
    rw [← synthesisOpTerm_apply]
    exact (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (hterm n) (norm_nonneg f))
  have hsum_f : Summable (fun n : ℕ ↦
      ‖(paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n) •
          expClosedSpanVec a b Λ n‖) :=
    (hsum.mul_right ‖f‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
  rw [← hhas.tsum_eq]
  calc ‖∑' n : ℕ, (paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))
          (expDualVec a b Λ n) * u n) • expClosedSpanVec a b Λ n‖
      ≤ ∑' n : ℕ, ‖(paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))
          (expDualVec a b Λ n) * u n) • expClosedSpanVec a b Λ n‖ :=
        norm_tsum_le_tsum_norm hsum_f
    _ ≤ ∑' n : ℕ, (M * Real.exp (-(δ / 2) * Λ n)) * ‖f‖ :=
        hsum_f.tsum_le_tsum hnorm_le (hsum.mul_right ‖f‖)
    _ = N * ‖f‖ := tsum_mul_right

/-- Analytic Dirichlet series `T(f(z)) = ∑' n, ⟨f, r_n⟩ * u n * exp (Λ n * z)` on `{Re z < b + δ}`
(equation `\label{operator}`). -/
def synthesisOpFun (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ) (f : expClosedSpan a b Λ) (z : ℂ) : ℂ :=
  ∑' n : ℕ,
    paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n *
      Complex.exp ((Λ n : ℂ) * z)

/-- Definitional unfolding of `synthesisOpFun`. -/
theorem synthesisOpFun_def (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ)
    (f : expClosedSpan a b Λ) (z : ℂ) :
    synthesisOpFun a b Λ u f z =
      ∑' n : ℕ,
        paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n *
          Complex.exp ((Λ n : ℂ) * z) := rfl

/-- Analyticity of `synthesisOpFun a b Λ u f` on `{z : ℂ | z.re < b + δ}` and uniform convergence
of partial sums on every compact subset of `{z : ℂ | z.re < b + δ}` (including `[a, b]`). -/
theorem synthesisOpFun_analytic_and_uniform {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) {δ : ℝ} {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n))
    (f : expClosedSpan a b Λ) :
    AnalyticOnNhd ℂ (synthesisOpFun a b Λ u f) {z : ℂ | z.re < b + δ} ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.re < b + δ} →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦
            ∑ n ∈ Finset.range N,
              paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) *
                u n * Complex.exp ((Λ n : ℂ) * z))
          (synthesisOpFun a b Λ u f) atTop K := by
  let F : ℕ → ℂ → ℂ := fun N z ↦
    ∑ n ∈ Finset.range N,
      paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n *
        Complex.exp ((Λ n : ℂ) * z)
  have hunif : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.re < b + δ} →
      TendstoUniformlyOn F (synthesisOpFun a b Λ u f) atTop K := fun K hK hKb ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hAb : z₀.re < b + δ := hKb hz₀K
      have hε : 0 < (b + δ - z₀.re) / 2 := by linarith
      obtain ⟨m, _, hbd⟩ := dualCoeff_mul_seq_norm_le hab hΛ hu_bd hε
      have hu_sum : Summable (fun n : ℕ ↦ (‖f‖ * m) * Real.exp (-((b + δ - z₀.re) / 2) * Λ n)) :=
        (hΛ.summable_exp_neg_mul hε).mul_left (‖f‖ * m)
      refine tendstoUniformlyOn_tsum_nat hu_sum fun n z hzK ↦ ?_
      have hexp : ‖Complex.exp ((Λ n : ℂ) * z)‖ ≤ Real.exp (Λ n * z₀.re) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre : ((Λ n : ℂ) * z).re = Λ n * z.re := by simp [Complex.mul_re]
        rw [hre]
        exact mul_le_mul_of_nonneg_left (hz₀max hzK) (hΛ.pos n).le
      rw [norm_mul]
      calc ‖paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n‖ *
            ‖Complex.exp ((Λ n : ℂ) * z)‖
          ≤ (‖f‖ * m * Real.exp ((-b - δ + (b + δ - z₀.re) / 2) * Λ n)) *
              Real.exp (Λ n * z₀.re) :=
            mul_le_mul (hbd f n) hexp (norm_nonneg _) (by positivity)
        _ = (‖f‖ * m) * (Real.exp ((-b - δ + (b + δ - z₀.re) / 2) * Λ n) *
              Real.exp (Λ n * z₀.re)) := by ring
        _ = (‖f‖ * m) * Real.exp (-((b + δ - z₀.re) / 2) * Λ n) := by
            rw [← Real.exp_add]
            congr 2; ring
  have hopen : IsOpen {z : ℂ | z.re < b + δ} := isOpen_lt Complex.continuous_re continuous_const
  have hloc : TendstoLocallyUniformlyOn F (synthesisOpFun a b Λ u f) atTop
      {z : ℂ | z.re < b + δ} :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mpr fun K hKb hK ↦ hunif K hK hKb
  have hFdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) {z : ℂ | z.re < b + δ} :=
    Eventually.of_forall fun N ↦ (by
      dsimp only [F]
      fun_prop : Differentiable ℂ (F N)).differentiableOn
  have hdiff : DifferentiableOn ℂ (synthesisOpFun a b Λ u f) {z : ℂ | z.re < b + δ} :=
    hloc.differentiableOn hFdiff hopen
  exact ⟨hdiff.analyticOnNhd hopen, hunif⟩

private lemma coeFn_finset_sum_expVec_range (a b : ℝ) (Λ : ℕ → ℝ) (N : ℕ) (c : ℕ → ℂ) :
    ((∑ n ∈ Finset.range N, c n • expVec a b Λ n :
        Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun t : ℝ ↦ ∑ n ∈ Finset.range N, c n * Complex.exp ((Λ n : ℂ) * (t : ℂ)) := by
  induction N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ioo a b))] with t ht
      rw [ht]; rfl
  | @succ N ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range N, c n • expVec a b Λ n)
          (c N • expVec a b Λ N),
        Lp.coeFn_smul (c N) (expVec a b Λ N),
        coeFn_expIntervalLp_ae a b (Λ N), ih] with t hadd hsmul hexp hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, expVec_apply, hexp,
        expIntervalFun_eq_cexp, hih, Finset.sum_range_succ]

/-- `synthesisOp a b Λ u f` agrees almost everywhere on `(a, b)` with the analytic half-plane
function `t ↦ synthesisOpFun a b Λ u f (t : ℂ)`. -/
theorem synthesisOp_ae_eq_synthesisOpFun {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ}
    (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) (f : expClosedSpan a b Λ) :
    ((synthesisOp a b Λ u f : expClosedSpan a b Λ) : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))
      =ᵐ[volume.restrict (Set.Ioo a b)] fun t : ℝ ↦ synthesisOpFun a b Λ u f (t : ℂ) := by
  have han := synthesisOpFun_analytic_and_uniform hab hΛ hu_bd f
  let K : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc a b
  have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hK_sub : K ⊆ {z : ℂ | z.re < b + δ} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    linarith [ht.2]
  have hcont_g : ContinuousOn (fun t : ℝ ↦ synthesisOpFun a b Λ u f (t : ℂ)) (Set.Icc a b) :=
    han.1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
      hK_sub ⟨t, ht, rfl⟩
  have hg_mem : MemLp (fun t : ℝ ↦ synthesisOpFun a b Λ u f (t : ℂ)) 2
      (volume.restrict (Set.Ioo a b)) := by
    have hae : AEStronglyMeasurable (fun t : ℝ ↦ synthesisOpFun a b Λ u f (t : ℂ))
        (volume.restrict (Set.Ioo a b)) :=
      (hcont_g.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    rw [memLp_two_iff_integrable_sq_norm hae]
    exact ((hcont_g.norm.pow 2).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  let gLp : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) :=
    hg_mem.toLp (fun t : ℝ ↦ synthesisOpFun a b Λ u f (t : ℂ))
  let c : ℕ → ℂ := fun n ↦
    paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n
  let SN : ℕ → Lp ℂ 2 (volume.restrict (Set.Ioo a b)) := fun N ↦
    ∑ n ∈ Finset.range N, c n • expVec a b Λ n
  have hSN_op : Tendsto SN atTop
      (𝓝 ((synthesisOp a b Λ u f : expClosedSpan a b Λ) :
        Lp ℂ 2 (volume.restrict (Set.Ioo a b)))) := by
    have hsum := ((expClosedSpan a b Λ).subtypeL).hasSum
      (hasSum_synthesisOp_apply hab hΛ hδ hu_bd f)
    simpa [SN, c, coe_expClosedSpanVec] using hsum.tendsto_sum_nat
  have hSN_g : Tendsto SN atTop (𝓝 gLp) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := Real.sqrt (ε ^ 2 / (2 * (b - a)))
    have hη : 0 < η :=
      Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hε) (by linarith [sub_pos.mpr hab]))
    obtain ⟨N₀, hN₀⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp (han.2 K hK_comp hK_sub) η hη).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    have hsq_lt : ‖SN N - gLp‖ ^ 2 < ε ^ 2 := by
      have hsq_eq : ‖SN N - gLp‖ ^ 2 =
          ∫ t : ℝ in Set.Ioo a b, ‖SN N t - synthesisOpFun a b Λ u f (t : ℂ)‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
        have hae : (fun t : ℝ ↦ ⟪(SN N - gLp) t, (SN N - gLp) t⟫_ℂ) =ᵐ[
            volume.restrict (Set.Ioo a b)]
            fun t : ℝ ↦ ((‖SN N t - synthesisOpFun a b Λ u f (t : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [Lp.coeFn_sub (SN N) gLp, hg_mem.coeFn_toLp] with t hsub hg_t
          rw [hsub, Pi.sub_apply, hg_t, inner_self_eq_norm_sq_to_K]
          simp
        rw [integral_congr_ae hae, RCLike.re_to_complex, integral_complex_ofReal, Complex.ofReal_re]
      have hae_le : (fun t : ℝ ↦ ‖SN N t - synthesisOpFun a b Λ u f (t : ℂ)‖ ^ 2) ≤ᵐ[
          volume.restrict (Set.Ioo a b)] fun _ : ℝ ↦ ε ^ 2 / (2 * (b - a)) := by
        have hmem_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), t ∈ Set.Ioo a b :=
          ae_restrict_mem measurableSet_Ioo
        filter_upwards [coeFn_finset_sum_expVec_range a b Λ N c, hmem_ae] with t ht ht_mem
        rw [ht]
        have hmemK : (t : ℂ) ∈ K := ⟨t, Set.Ioo_subset_Icc_self ht_mem, rfl⟩
        have hd := hN₀ N hN (t : ℂ) hmemK
        rw [Complex.dist_eq, norm_sub_rev] at hd
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hd.le 2
        rwa [Real.sq_sqrt (div_pos (sq_pos_of_pos hε) (by linarith [sub_pos.mpr hab])).le] at hsq
      have hfg_int : IntegrableOn (fun t : ℝ ↦ ‖SN N t - synthesisOpFun a b Λ u f (t : ℂ)‖ ^ 2)
          (Set.Ioo a b) volume := by
        have hm : MemLp (fun t : ℝ ↦ SN N t - synthesisOpFun a b Λ u f (t : ℂ)) 2
            (volume.restrict (Set.Ioo a b)) :=
          (Lp.memLp (SN N)).sub hg_mem
        exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ ε ^ 2 / (2 * (b - a))) (Set.Ioo a b) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hmono := integral_mono_ae hfg_int hconst_int hae_le
      have hconst_eval : ∫ _t : ℝ in Set.Ioo a b, ε ^ 2 / (2 * (b - a)) =
          (b - a) * (ε ^ 2 / (2 * (b - a))) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul]
      rw [hsq_eq]
      calc ∫ t : ℝ in Set.Ioo a b, ‖SN N t - synthesisOpFun a b Λ u f (t : ℂ)‖ ^ 2
          ≤ (b - a) * (ε ^ 2 / (2 * (b - a))) := hmono.trans_eq hconst_eval
        _ = ε ^ 2 / 2 := by field_simp [(sub_pos.mpr hab).ne']
        _ < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (SN N - gLp)), ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have heq : ((synthesisOp a b Λ u f : expClosedSpan a b Λ) :
      Lp ℂ 2 (volume.restrict (Set.Ioo a b))) = gLp :=
    tendsto_nhds_unique hSN_op hSN_g
  rw [heq]
  exact hg_mem.coeFn_toLp

end OperatorConstruction

end Papers.arxiv_2401_01132
