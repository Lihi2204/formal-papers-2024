/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Reifenstein, Timothee Leleu, Yoshihisa
   Yamamoto, "Dynamic Anisotropic Smoothing for Noisy Derivative-Free Optimization",
   arXiv:2405.01731 (v1), https://arxiv.org/abs/2405.01731. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01731.GaussianFixedPoints
public import Papers.arxiv_2405_01731.GradientVarianceOptimality
public import Papers.arxiv_2405_01731.SmoothingDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Algorithm Controls, Combinatorial Solvers, and Joint Non-Vacuity (`arXiv:2405.01731`)

Formalizes the batch-size and adaptive step-size controls (Algorithm 1 / Appendix B), the CIM-CAC
and SAT-CAC combinatorial solver dynamics and `softSuccessRate` properties (Appendix C), the
fixed-point Hessian commutation bridge (`sec: variancedx`), and a joint `Fin 2` heterogeneous
curvature witness connecting fixed points, eigenvalue ratios, gradient-variance optimality, and
skewed-quadratic smoothing bias (`arXiv:2405.01731v1`), proved under standard Lean axioms.
-/

namespace Papers.arxiv_2405_01731

open MeasureTheory NonsmoothOptimization ProbabilityTheory Optimization Set
open scoped Matrix Gradient InnerProductSpace

public section

section AlgorithmControlsProps

private lemma trace_mul_transpose_eq_windowNorm_sq {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    (L * Lᵀ).trace = windowNorm L ^ 2 := by
  have hnn : 0 ≤ (L * Lᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (L i j)
  rw [windowNorm_apply, Real.sq_sqrt hnn]

/-- Positivity of the DAS batch-size schedule `B(L) = B₀ / tr(L Lᵀ)^{κ / 2}` for `B₀ > 0`
and nonzero `L`. -/
theorem batchSchedule_pos {ι : Type*} [Fintype ι] {B₀ : ℝ} (hB : 0 < B₀) (κExp : ℝ)
    {L : Matrix ι ι ℝ} (hL : L ≠ 0) : 0 < batchSchedule B₀ κExp L := by
  have htr : 0 < (L * Lᵀ).trace := by
    rw [trace_mul_transpose_eq_windowNorm_sq]; exact sq_pos_of_pos ((windowNorm_pos_iff L).mpr hL)
  rw [batchSchedule_apply]; exact div_pos hB (Real.rpow_pos_of_pos htr _)

/-- Power-law scaling homogeneity of `batchSchedule` under scalar rescaling `L ↦ c • L`. -/
theorem batchSchedule_smul {ι : Type*} [Fintype ι] (B₀ κExp : ℝ) {c : ℝ} (hc : c ≠ 0)
    {L : Matrix ι ι ℝ} (hL : L ≠ 0) :
    batchSchedule B₀ κExp (c • L) = |c| ^ (-κExp) * batchSchedule B₀ κExp L := by
  have hw : 0 < windowNorm L := (windowNorm_pos_iff L).mpr hL
  have hca : 0 < |c| := abs_pos.mpr hc
  rw [batchSchedule_apply, batchSchedule_apply, trace_mul_transpose_eq_windowNorm_sq,
    trace_mul_transpose_eq_windowNorm_sq, windowNorm_smul, mul_pow,
    Real.mul_rpow (sq_nonneg |c|) (sq_nonneg (windowNorm L)), ← Real.rpow_natCast |c| 2,
    ← Real.rpow_mul hca.le, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_neg hca.le,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Positivity of both adaptive step sizes (`adaptiveStepSqrt` and `adaptiveStepLin`). -/
theorem adaptiveStep_pos {ι : Type*} [Fintype ι] {dt : ℝ} (hdt : 0 < dt)
    {Lhat L : Matrix ι ι ℝ} (hLhat : Lhat ≠ 0) (hL : L ≠ 0) :
    0 < adaptiveStepSqrt dt Lhat L ∧ 0 < adaptiveStepLin dt Lhat L := by
  have h1 : 0 < windowNorm Lhat := (windowNorm_pos_iff Lhat).mpr hLhat
  have h2 : 0 < windowNorm L := (windowNorm_pos_iff L).mpr hL
  rw [adaptiveStepSqrt_apply, adaptiveStepLin_apply]
  exact ⟨mul_pos hdt (Real.sqrt_pos.mpr (div_pos h1 h2)), mul_pos hdt (div_pos h1 h2)⟩

/-- Scale-ratio invariance of both adaptive step sizes under simultaneous rescaling by `c ≠ 0`. -/
theorem adaptiveStep_smul {ι : Type*} [Fintype ι] (dt : ℝ) {c : ℝ} (hc : c ≠ 0)
    (Lhat L : Matrix ι ι ℝ) :
    adaptiveStepSqrt dt (c • Lhat) (c • L) = adaptiveStepSqrt dt Lhat L ∧
      adaptiveStepLin dt (c • Lhat) (c • L) = adaptiveStepLin dt Lhat L := by
  simp only [adaptiveStepSqrt_apply, adaptiveStepLin_apply, windowNorm_smul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), and_self]

/-- Normalization at `Lhat = L`: both adaptive step sizes equal `dt` when `L ≠ 0`. -/
theorem adaptiveStep_eq_self {ι : Type*} [Fintype ι] (dt : ℝ) {L : Matrix ι ι ℝ} (hL : L ≠ 0) :
    adaptiveStepSqrt dt L L = dt ∧ adaptiveStepLin dt L L = dt := by
  have hw : windowNorm L ≠ 0 := ((windowNorm_pos_iff L).mpr hL).ne'
  rw [adaptiveStepSqrt_apply, adaptiveStepLin_apply, div_self hw, Real.sqrt_one, mul_one]
  exact ⟨rfl, rfl⟩

/-- Comparison between the pseudocode (`adaptiveStepSqrt`) and prose (`adaptiveStepLin`)
step sizes when the window contracts (`0 < windowNorm Lhat < windowNorm L`). -/
theorem adaptiveStepLin_lt_adaptiveStepSqrt_lt_dt {ι : Type*} [Fintype ι] {dt : ℝ} (hdt : 0 < dt)
    {Lhat L : Matrix ι ι ℝ} (hLhat : Lhat ≠ 0) (hlt : windowNorm Lhat < windowNorm L) :
    adaptiveStepLin dt Lhat L < adaptiveStepSqrt dt Lhat L ∧
      adaptiveStepSqrt dt Lhat L < dt := by
  have h1 : 0 < windowNorm Lhat := (windowNorm_pos_iff Lhat).mpr hLhat
  have h2 : 0 < windowNorm L := h1.trans hlt
  set r := windowNorm Lhat / windowNorm L
  have hr_pos : 0 < r := div_pos h1 h2
  have hr_lt1 : r < 1 := (div_lt_one h2).mpr hlt
  have hr_lt_sqrt : r < Real.sqrt r := (Real.lt_sqrt hr_pos.le).mpr (by nlinarith)
  have hsqrt_lt1 : Real.sqrt r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hr_lt1)
  rw [adaptiveStepLin_apply, adaptiveStepSqrt_apply]
  exact ⟨mul_lt_mul_of_pos_left hr_lt_sqrt hdt,
    (mul_lt_mul_of_pos_left hsqrt_lt1 hdt).trans_eq (mul_one dt)⟩

/-- Converse comparison when the window expands (`0 < windowNorm L < windowNorm Lhat`). -/
theorem dt_lt_adaptiveStepSqrt_lt_adaptiveStepLin {ι : Type*} [Fintype ι] {dt : ℝ} (hdt : 0 < dt)
    {Lhat L : Matrix ι ι ℝ} (hL : L ≠ 0) (hlt : windowNorm L < windowNorm Lhat) :
    dt < adaptiveStepSqrt dt Lhat L ∧ adaptiveStepSqrt dt Lhat L < adaptiveStepLin dt Lhat L := by
  have h2 : 0 < windowNorm L := (windowNorm_pos_iff L).mpr hL
  set r := windowNorm Lhat / windowNorm L
  have h1_lt_r : 1 < r := (one_lt_div h2).mpr hlt
  have h1_lt_sqrt : 1 < Real.sqrt r := (Real.lt_sqrt zero_le_one).mpr (by simpa using h1_lt_r)
  have hsqrt_lt_r : Real.sqrt r < r :=
    (Real.sqrt_lt' (zero_lt_one.trans h1_lt_r)).mpr (by nlinarith)
  rw [adaptiveStepLin_apply, adaptiveStepSqrt_apply]
  exact ⟨(mul_lt_mul_of_pos_left h1_lt_sqrt hdt).trans_eq' (mul_one dt),
    mul_lt_mul_of_pos_left hsqrt_lt_r hdt⟩

end AlgorithmControlsProps

section CombinatorialSolversProps

/-- Odd `ℤ/2ℤ` spin-flip equivariance of CIM-CAC amplitude drift (`eq: CAC1`). -/
theorem cimCacDriftX_neg {N : Type*} [Fintype N] (J : Matrix N N ℝ) (p : ℝ) (x e : N → ℝ)
    (i : N) : cimCacDriftX J p (-x) e i = -cimCacDriftX J p x e i := by
  simp only [cimCacDriftX_apply, Pi.neg_apply, neg_sq, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Even `ℤ/2ℤ` spin-flip invariance of CIM-CAC auxiliary error drift (`eq: CAC2`). -/
theorem cimCacDriftE_neg {N : Type*} (β : ℝ) (x e : N → ℝ) (i : N) :
    cimCacDriftE β (-x) e i = cimCacDriftE β x e i := by
  simp [cimCacDriftE_apply]

/-- Equilibrium of the auxiliary error variable `e_i` on binary spins `x_i ∈ {-1, 1}`
(`eq: CAC2`). -/
theorem cimCacDriftE_eq_zero_of_binary {N : Type*} (β : ℝ) {x : N → ℝ} (e : N → ℝ) {i : N}
    (hx : x i = 1 ∨ x i = -1) : cimCacDriftE β x e i = 0 := by
  rw [cimCacDriftE_apply]; rcases hx with h | h <;> simp [h]

/-- At `p = 2`, binary spins `x_i ∈ {-1, 1}` cancel the cubic self-interaction in
`cimCacDriftX`. -/
theorem cimCacDriftX_of_binary_two {N : Type*} [Fintype N] (J : Matrix N N ℝ) {x : N → ℝ}
    (e : N → ℝ) {i : N} (hx : x i = 1 ∨ x i = -1) :
    cimCacDriftX J 2 x e i = -e i * ∑ j : N, J i j * x j := by
  rw [cimCacDriftX_apply]; rcases hx with h | h <;> rw [h] <;> ring

/-- SAT-CAC clause gradient `K_{ij}` vanishes whenever variable `i` does not appear in
clause `j`. -/
theorem satClauseGrad_eq_zero_of_entry_zero {N M : Type*} [Fintype N] [DecidableEq N]
    {C : Matrix N M ℝ} {i : N} {j : M} (hC : C i j = 0) (x : N → ℝ) :
    satClauseGrad C x i j = 0 := by
  simp [satClauseGrad_apply, hC]

/-- Exact partial derivative of `satClauseProduct C x j` with respect to `x i` equals
`satClauseGrad C x i j` (`supplimentary_material.tex:497`). -/
theorem hasDerivAt_satClauseProduct {N M : Type*} [Fintype N] [DecidableEq N]
    (C : Matrix N M ℝ) (x : N → ℝ) (i : N) (j : M) :
    HasDerivAt (fun t : ℝ ↦ satClauseProduct C (Function.update x i t) j)
      (satClauseGrad C x i j) (x i) := by
  let rest : ℝ := ∏ k ∈ Finset.univ.erase i, if C k j = 0 then 1 else (1 - C k j * x k) / 2
  have hprod : (fun t : ℝ ↦ satClauseProduct C (Function.update x i t) j) = fun t ↦
      (if C i j = 0 then 1 else (1 - C i j * t) / 2) * rest := funext fun t ↦ by
    rw [satClauseProduct_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]; congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hgrad : satClauseGrad C x i j = (-C i j / 2) * rest := by
    rw [satClauseGrad_apply]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [or_true, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [hprod, hgrad]
  by_cases hC : C i j = 0
  · simp only [hC, ↓reduceIte, neg_zero, zero_div, zero_mul]; exact hasDerivAt_const _ _
  · simp only [hC, ↓reduceIte]
    have hl : HasDerivAt (fun t : ℝ ↦ (1 - C i j * t) / 2) (-C i j / 2) (x i) := by
      simpa using (((hasDerivAt_const (x i) (1 : ℝ)).sub
        ((hasDerivAt_id (x i)).const_mul (C i j))).div_const 2)
    exact hl.mul_const rest

/-- On soft spins `|x k| ≤ 1` and literal-incidence matrices `C k j ∈ {-1, 0, 1}`, every clause
satisfaction product lies in `[0, 1]`. -/
theorem satClauseProduct_nonneg_le_one {N M : Type*} [Fintype N] {C : Matrix N M ℝ}
    {x : N → ℝ} {j : M} (hC : ∀ k, C k j = 1 ∨ C k j = -1 ∨ C k j = 0) (hx : ∀ k, |x k| ≤ 1) :
    0 ≤ satClauseProduct C x j ∧ satClauseProduct C x j ≤ 1 := by
  have hterm : ∀ k, 0 ≤ (if C k j = 0 then 1 else (1 - C k j * x k) / 2) ∧
      (if C k j = 0 then 1 else (1 - C k j * x k) / 2) ≤ 1 := fun k ↦ by
    have hk := abs_le.mp (hx k)
    rcases hC k with h | h | h <;> simp [h] <;> constructor <;> linarith
  rw [satClauseProduct_apply]
  refine ⟨Finset.prod_nonneg fun k _ ↦ (hterm k).1, ?_⟩
  classical
  induction (Finset.univ : Finset N) using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact (mul_le_mul (hterm a).2 ih (Finset.prod_nonneg fun k _ ↦ (hterm k).1)
      zero_le_one).trans_eq (one_mul 1)

/-- On binary spins `x k ∈ {-1, 1}`, `satClauseProduct C x j = 0` iff at least one literal in
clause `j` is satisfied (`C i j * x i = 1`), and equals `1` iff all literals are false. -/
theorem satClauseProduct_eq_zero_iff {N M : Type*} [Fintype N] {C : Matrix N M ℝ}
    {x : N → ℝ} {j : M} (hC : ∀ k, C k j = 1 ∨ C k j = -1 ∨ C k j = 0)
    (hx : ∀ k, x k = 1 ∨ x k = -1) :
    (satClauseProduct C x j = 0 ↔ ∃ i, C i j ≠ 0 ∧ C i j * x i = 1) ∧
      (satClauseProduct C x j = 1 ↔ ∀ i, C i j ≠ 0 → C i j * x i = -1) := by
  have hbit : ∀ k, (if C k j = 0 then 1 else (1 - C k j * x k) / 2) =
      if C k j = 0 then 1 else if C k j * x k = 1 then 0 else 1 := fun k ↦ by
    rcases hC k with hc | hc | hc <;> rcases hx k with hx1 | hx1 <;> simp [hc, hx1] <;> norm_num
  have hiff : ∀ k, (if C k j = 0 then 1 else (1 - C k j * x k) / 2) = 0 ↔
      C k j ≠ 0 ∧ C k j * x k = 1 := fun k ↦ by
    rw [hbit k]; rcases hC k with hc | hc | hc <;> rcases hx k with hx1 | hx1 <;>
      simp [hc, hx1]
  have h1_iff : ∀ k, (if C k j = 0 then 1 else (1 - C k j * x k) / 2) = 1 ↔
      (C k j ≠ 0 → C k j * x k = -1) := fun k ↦ by
    rw [hbit k]; rcases hC k with hc | hc | hc <;> rcases hx k with hx1 | hx1 <;>
      simp [hc, hx1] <;> norm_num
  rw [satClauseProduct_apply, Finset.prod_eq_zero_iff]
  refine ⟨⟨fun ⟨i, _, hi⟩ ↦ ⟨i, (hiff i).mp hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, (hiff i).mpr hi⟩⟩,
    ⟨fun hp i hi ↦ ?_, fun hall ↦ Finset.prod_eq_one fun i _ ↦ (h1_iff i).mpr (hall i)⟩⟩
  by_contra hne
  have hsat : C i j * x i = 1 := by
    rcases hC i with hc | hc | hc <;> rcases hx i with hx1 | hx1 <;> simp_all
  have h0 : satClauseProduct C x j = 0 := by
    rw [satClauseProduct_apply, Finset.prod_eq_zero_iff]
    exact ⟨i, Finset.mem_univ i, (hiff i).mpr ⟨hi, hsat⟩⟩
  rw [satClauseProduct_apply] at h0; linarith

/-- Equilibrium of the SAT-CAC auxiliary error variable on binary spins `x i ∈ {-1, 1}`. -/
theorem satCacDriftE_eq_zero_of_binary {N : Type*} (β : ℝ) {x : N → ℝ} (e : N → ℝ) {i : N}
    (hx : x i = 1 ∨ x i = -1) : satCacDriftE β x e i = 0 := by
  simpa [satCacDriftE_def] using cimCacDriftE_eq_zero_of_binary β e hx

/-- Literal-negation / spin-flip symmetry of SAT-CAC amplitude drift: flipping both `C` and `x`
negates `satCacDriftX`. -/
theorem satCacDriftX_neg_matrix {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N]
    (C : Matrix N M ℝ) (p : ℝ) (x e : N → ℝ) (i : N) :
    satCacDriftX (-C) p (-x) e i = -satCacDriftX C p x e i := by
  have hg : ∀ j, satClauseGrad (-C) (-x) i j = -satClauseGrad C x i j := fun j ↦ by
    simp only [satClauseGrad_apply, Matrix.neg_apply, Pi.neg_apply, neg_neg, neg_mul_neg,
      neg_eq_zero]; ring
  simp only [satCacDriftX_apply, Pi.neg_apply, neg_sq, hg, Finset.sum_neg_distrib]; ring

/-- Positivity of `softSuccessRate` (`eq: soft_ps`) on a probability space when integrable. -/
theorem softSuccessRate_pos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (βE eThresh : ℝ) {energy : Ω → ℝ}
    (hint : Integrable (fun ω ↦ Real.exp (-βE * (energy ω - eThresh))) μ) :
    0 < softSuccessRate μ βE eThresh energy := by
  rw [softSuccessRate_apply, MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hint]
  rw [show Function.support (fun ω ↦ Real.exp (-βE * (energy ω - eThresh))) = Set.univ from by
    ext ω; simp [(Real.exp_pos _).ne'], measure_univ]
  exact zero_lt_one

/-- Energy antitonicity of `softSuccessRate` at nonnegative inverse temperature `0 ≤ βE`. -/
theorem softSuccessRate_antitone {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {βE : ℝ} (hβ : 0 ≤ βE) (eThresh : ℝ) {e₁ e₂ : Ω → ℝ} (hle : ∀ ω, e₁ ω ≤ e₂ ω)
    (h1 : Integrable (fun ω ↦ Real.exp (-βE * (e₁ ω - eThresh))) μ)
    (h2 : Integrable (fun ω ↦ Real.exp (-βE * (e₂ ω - eThresh))) μ) :
    softSuccessRate μ βE eThresh e₂ ≤ softSuccessRate μ βE eThresh e₁ := by
  rw [softSuccessRate_apply, softSuccessRate_apply]
  exact integral_mono h2 h1 fun ω ↦ Real.exp_le_exp.mpr (by nlinarith [hle ω])

/-- Threshold-probability upper bound: for `0 ≤ βE`, `softSuccessRate` dominates the measure of
the sub-threshold event `{ω | energy ω ≤ eThresh}` (`supplimentary_material.tex:540`). -/
theorem measure_le_thresh_le_softSuccessRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {βE : ℝ} (hβ : 0 ≤ βE) (eThresh : ℝ) {energy : Ω → ℝ}
    (hm : Measurable energy)
    (hint : Integrable (fun ω ↦ Real.exp (-βE * (energy ω - eThresh))) μ) :
    (μ {ω | energy ω ≤ eThresh}).toReal ≤ softSuccessRate μ βE eThresh energy := by
  let S : Set Ω := {ω | energy ω ≤ eThresh}
  have hS : MeasurableSet S := hm measurableSet_Iic
  rw [softSuccessRate_apply, show (μ S).toReal = ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]; rfl]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hS) hint fun ω ↦ ?_
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω]
    exact Real.one_le_exp (by nlinarith [show energy ω ≤ eThresh from hω])
  · rw [Set.indicator_of_notMem hω]; exact (Real.exp_pos _).le

/-- Exponential Jensen lower bound for `softSuccessRate` on a probability space. -/
theorem softSuccessRate_jensen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (βE eThresh : ℝ) {energy : Ω → ℝ}
    (hInt : Integrable energy μ)
    (hExp : Integrable (fun ω ↦ Real.exp (-βE * (energy ω - eThresh))) μ) :
    Real.exp (-βE * ((∫ ω, energy ω ∂μ) - eThresh)) ≤ softSuccessRate μ βE eThresh energy := by
  have haff : Integrable (fun ω ↦ -βE * (energy ω - eThresh)) μ :=
    (hInt.sub (integrable_const eThresh)).const_mul (-βE)
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) haff hExp
  have hint_eq : ∫ ω, (-βE * (energy ω - eThresh)) ∂μ = -βE * ((∫ ω, energy ω ∂μ) - eThresh) :=
    by rw [integral_const_mul, integral_sub hInt (integrable_const eThresh), integral_const,
      MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
  simpa only [softSuccessRate_apply, hint_eq] using hj

end CombinatorialSolversProps

section BridgeAndJointWitness

/-- Commutation bridge (`sec: variancedx`): any invertible matrix `L` satisfying the fixed-point
Hessian equation `-(lam • (L * Lᵀ)⁻¹) = H` automatically commutes with `H`, so
`exactTaylorGradError_commute_symm` applies. -/
theorem commute_sigma_of_hessian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) {L H : Matrix ι ι ℝ} (hL : L.det ≠ 0) (hH : -(lam • (L * Lᵀ)⁻¹) = H) :
    Commute (L * Lᵀ) H := by
  have hSdet : IsUnit (L * Lᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]; exact (mul_ne_zero hL hL).isUnit
  have hc : Commute (L * Lᵀ) (L * Lᵀ)⁻¹ := by
    rw [Commute, SemiconjBy, Matrix.mul_nonsing_inv _ hSdet, Matrix.nonsing_inv_mul _ hSdet]
  rw [← hH]; exact (hc.smul_right lam).neg_right

/-- Joint intended-domain non-vacuity check in `Fin 2` combining heterogeneous curvature
(`M = diag(1, 2)`, `A = Mᵀ M = diag(1, 4)`), exact DAS fixed point at
`L_aligned = diag(0.2, 0.1)`, eigenvalue-ratio matching (`4 : 1`), Hessian-window commutation,
strict curvature-weighted step-variance optimality over `π/2`-rotated `L_rot`, and
skewed-quadratic smoothing bias (`skewedQuadFitness`). -/
theorem joint_domain_nonvacuity_fin2 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * M
    let xBar : EuclideanSpace ℝ (Fin 2) := 0
    let L_aligned : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0.2, 0.1]
    let L_rot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0.1], ![-0.2, 0]]
    let lam : ℝ := (2 * Real.pi)⁻¹ * (25 / 676)
    M.det ≠ 0 ∧ L_aligned.det ≠ 0 ∧
      IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ (Fin 2)))
        (gaussianObjective M xBar) (1 / 2) 1 lam L_aligned xBar ∧
      (∀ (hSinv : ((L_aligned * L_alignedᵀ)⁻¹).IsHermitian) (hA : A.IsHermitian),
        hSinv.maxEigenvalue / hSinv.minEigenvalue = hA.maxEigenvalue / hA.minEigenvalue) ∧
      Commute (L_aligned * L_alignedᵀ) A ∧
      (∫ v : EuclideanSpace ℝ (Fin 2), ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) L_aligned v,
        Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) L_aligned v)⟫_ℝ *
        (gaussianObjective M xBar (Matrix.toEuclideanCLM (𝕜 := ℝ) L_aligned v + xBar)) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) <
       ∫ v : EuclideanSpace ℝ (Fin 2), ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) L_rot v,
        Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) L_rot v)⟫_ℝ *
        (gaussianObjective M xBar (Matrix.toEuclideanCLM (𝕜 := ℝ) L_rot v + xBar)) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        skewedQuadFitness (D := 2) 0.9 x ≤ skewedQuadFitness (D := 2) 0.9 0) ∧
      isotropicSmoothGradX (skewedQuadFitness (D := 2) 0.9) 1 0 0 < 0 := by
  intro M A xBar L_aligned L_rot lam
  have hM : M.det ≠ 0 := by simp [M]
  have hL : L_aligned.det ≠ 0 := by simp [L_aligned]; norm_num
  have hmeas : Measurable (gaussianObjective M xBar) := by
    rw [gaussianObjective_def]
    exact (continuous_stdGaussianDensity _).measurable.comp
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable.comp
        (measurable_id.sub measurable_const))
  have hgrowth : HasSubquadraticExpGrowth (gaussianObjective M xBar) :=
    HasSubquadraticExpGrowth.of_bounded (M := (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2))
      fun y ↦ by
        rw [gaussianObjective_apply, abs_of_nonneg (stdGaussianDensity_nonneg _ _),
          stdGaussianDensity_apply, finrank_euclideanSpace]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  have hfp : IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ (Fin 2)))
      (gaussianObjective M xBar) (1 / 2) 1 lam L_aligned xBar := by
    refine (isDASFixedPoint_iff_hessian_eq hmeas hgrowth (by norm_num) (by norm_num)
      lam hL xBar).mpr ⟨?_, (gaussianObjective_anisotropicSmoothGradX_eq_zero_iff hM L_aligned
        xBar xBar).mpr rfl⟩
    rw [hessianMatrix_anisotropicSmooth_gaussianObjective_center]
    have hML1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (M * L_aligned)ᵀ * (M * L_aligned) =
        Matrix.diagonal ![26 / 25, 26 / 25] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, L_aligned] <;> norm_num
    have hML2 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (M * L_aligned) * (M * L_aligned)ᵀ =
        Matrix.diagonal ![26 / 25, 26 / 25] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, L_aligned] <;> norm_num
    have hML2_inv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (M * L_aligned) * (M * L_aligned)ᵀ)⁻¹ = Matrix.diagonal ![25 / 26, 25 / 26] := by
      rw [hML2]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hLL_inv : (L_aligned * L_alignedᵀ)⁻¹ = Matrix.diagonal ![25, 100] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L_aligned, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hpi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      simp [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (M * L_aligned)ᵀ * (M * L_aligned)).det ^
        (-(1 : ℝ) / 2) = 25 / 26 := by
      rw [hML1, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hLL_inv, hML2_inv, hpi, hdet]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam, M] <;> ring
  refine ⟨hM, hL, hfp, fun hSinv hA ↦ ?_, ?_, witness_curvatureWeighted_aligned_lt_rotated,
    fun x ↦ (skewedQuadFitness_le_zero (D := 2) (by decide) (by norm_num) x).1,
    (isotropicSmoothGradX_skewedQuadFitness_zero_ne_zero (D := 2) (by decide)
      (by norm_num : (0 : ℝ) < 0.9) zero_lt_one).1 0⟩
  · exact (dasFixedPoint_gaussianObjective_eigenvalue_ratios (by norm_num) (by norm_num) hL hM
      hfp).2
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [L_aligned, A, M, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

end BridgeAndJointWitness

end

end Papers.arxiv_2405_01731
