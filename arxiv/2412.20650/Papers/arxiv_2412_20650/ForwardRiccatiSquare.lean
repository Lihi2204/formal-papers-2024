module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.ForwardRiccatiSubinterval

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Subinterval Riccati Completion of Squares on `(t₁, T]`

Pointwise algebraic Riccati square completion, fluctuation-mean decomposition of
`forwardCostOfTriple`, subinterval time-measure splitting, and Carathéodory Itô
square-completion identities on `(t₁, T]` for both the fluctuation equation
`\eqref{eq: Pi riccati1}` and the aggregate mean equation `\eqref{eq: Pi riccati2}` of Wencan Wang
and Huanjun Zhang, *Indefinite linear quadratic control of mean-field backward stochastic
differential equation* (`arXiv:2412.20650v1`, Section 3.1, `Corollary 3.2`).

## Main declarations

- **Algebraic square completion & cost splitting**:
  `Papers.arxiv_2412_20650.riccati_pointwise_square_completion`,
  `Papers.arxiv_2412_20650.forwardCostOfTriple_eq_fluct_add_mean`.
- **Subinterval measure splitting & a.e. transfer**:
  `Papers.arxiv_2412_20650.integral_timeMeasure_eq_add_Ioc`,
  `Papers.arxiv_2412_20650.integral_prod_timeMeasure_eq_add_Ioc`,
  `Papers.arxiv_2412_20650.ae_mem_Ioc_of_ae_restrict_Icc`.
- **Subinterval Itô square-completion identities (`\eqref{eq: Pi riccati1}`,
  `\eqref{eq: Pi riccati2}`)**:
  `Papers.arxiv_2412_20650.fluct_square_completion_Ioc`,
  `Papers.arxiv_2412_20650.mean_square_completion_Ioc`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Section 3.1
  (`Corollary 3.2`, `lines 509–535`).
- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Pointwise Riccati Square Completion and Cost Splitting -/

section PointwiseSquareAndCostSplitting

/-- Pointwise algebraic Riccati completion-of-squares identity parameterized by separate symmetric
coupling matrices `P` (drift/Itô multiplier) and `Pdiff` (`P` for the fluctuation Riccati equation
and `PiMat` for the mean Riccati equation). -/
theorem riccati_pointwise_square_completion {n m : ℕ}
    {A P Pdiff Q R₁₁ : Matrix (Fin n) (Fin n) ℝ} {B R₁₂ S₂ : Matrix (Fin n) (Fin m) ℝ}
    {C S₁ P' : Matrix (Fin n) (Fin n) ℝ} {R₂₂ : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsSymm) (hR11 : R₁₁.IsSymm) (hPdiff : Pdiff.IsSymm) (hR22 : R₂₂.IsSymm)
    (hR_unit : IsUnit (symmBlockMat (R₁₁ + Pdiff) R₁₂ R₂₂))
    (hRicc : P' + P * A + Aᵀ * P + Q -
      (colStackMat (Cᵀ * P + S₁ᵀ) (Bᵀ * P + S₂ᵀ))ᵀ *
        (symmBlockMat (R₁₁ + Pdiff) R₁₂ R₂₂)⁻¹ *
        colStackMat (Cᵀ * P + S₁ᵀ) (Bᵀ * P + S₂ᵀ) = 0)
    (x v : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪matVecMul P' x, x⟫_ℝ +
        2 * ⟪matVecMul P (matVecMul A x + matVecMul B u + matVecMul C v), x⟫_ℝ +
        ⟪matVecMul Pdiff v, v⟫_ℝ + runningQuadForm Q S₁ S₂ R₁₁ R₁₂ R₂₂ x v u =
      ⟪matVecMul (symmBlockMat (R₁₁ + Pdiff) R₁₂ R₂₂)
          (stackVec v u + matVecMul ((symmBlockMat (R₁₁ + Pdiff) R₁₂ R₂₂)⁻¹ *
            colStackMat (Cᵀ * P + S₁ᵀ) (Bᵀ * P + S₂ᵀ)) x),
        stackVec v u + matVecMul ((symmBlockMat (R₁₁ + Pdiff) R₁₂ R₂₂)⁻¹ *
          colStackMat (Cᵀ * P + S₁ᵀ) (Bᵀ * P + S₂ᵀ)) x⟫_ℝ := by
  let R := symmBlockMat (R₁₁ + Pdiff) R₁₂ R₂₂
  let L := colStackMat (Cᵀ * P + S₁ᵀ) (Bᵀ * P + S₂ᵀ)
  have hR_symm : R.IsSymm := symmBlockMat_isSymm_iff.mpr ⟨hR11.add hPdiff, hR22⟩
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hRicc_eq : P' + P * A + Aᵀ * P + Q = Lᵀ * R⁻¹ * L := sub_eq_zero.mp hRicc
  have hRiL : matVecMul R (matVecMul (R⁻¹ * L) x) = matVecMul L x := by
    rw [matVecMul_matVecMul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hdetR, Matrix.one_mul]
  have hRx : ⟪matVecMul R (matVecMul (R⁻¹ * L) x), matVecMul (R⁻¹ * L) x⟫_ℝ =
      ⟪matVecMul (Lᵀ * R⁻¹ * L) x, x⟫_ℝ := by
    rw [hRiL, inner_matVecMul_left, matVecMul_matVecMul, ← Matrix.mul_assoc, real_inner_comm]
  have hRLz : ⟪matVecMul R (matVecMul (R⁻¹ * L) x), stackVec v u⟫_ℝ =
      ⟪matVecMul L x, stackVec v u⟫_ℝ := by rw [hRiL]
  have hRLz' : ⟪matVecMul R (stackVec v u), matVecMul (R⁻¹ * L) x⟫_ℝ =
      ⟪matVecMul L x, stackVec v u⟫_ℝ := by
    rw [inner_matVecMul_symm hR_symm, real_inner_comm, hRLz]
  have hR_exp : ⟪matVecMul R (stackVec v u + matVecMul (R⁻¹ * L) x),
        stackVec v u + matVecMul (R⁻¹ * L) x⟫_ℝ =
      ⟪matVecMul R (stackVec v u), stackVec v u⟫_ℝ +
        2 * ⟪matVecMul L x, stackVec v u⟫_ℝ +
        ⟪matVecMul (Lᵀ * R⁻¹ * L) x, x⟫_ℝ := by
    rw [matVecMul_add, inner_add_left, inner_add_right, inner_add_right, hRLz', hRLz, hRx]; ring
  have hP_symm_A : ⟪matVecMul (Aᵀ * P) x, x⟫_ℝ = ⟪matVecMul P (matVecMul A x), x⟫_ℝ := by
    rw [← matVecMul_matVecMul, inner_matVecMul_left, Matrix.transpose_transpose,
      inner_matVecMul_symm hP, real_inner_comm]
  have hP_B : ⟪matVecMul (Bᵀ * P) x, u⟫_ℝ = ⟪matVecMul P (matVecMul B u), x⟫_ℝ := by
    rw [← matVecMul_matVecMul, inner_matVecMul_left, Matrix.transpose_transpose,
      inner_matVecMul_symm hP, real_inner_comm]
  have hP_C : ⟪matVecMul (Cᵀ * P) x, v⟫_ℝ = ⟪matVecMul P (matVecMul C v), x⟫_ℝ := by
    rw [← matVecMul_matVecMul, inner_matVecMul_left, Matrix.transpose_transpose,
      inner_matVecMul_symm hP, real_inner_comm]
  have hP_A : ⟪matVecMul (P * A) x, x⟫_ℝ = ⟪matVecMul P (matVecMul A x), x⟫_ℝ := by
    rw [matVecMul_matVecMul]
  have hS1 : ⟪matVecMul S₁ᵀ x, v⟫_ℝ = ⟪matVecMul S₁ v, x⟫_ℝ := by
    rw [inner_matVecMul_left, Matrix.transpose_transpose, real_inner_comm]
  have hS2 : ⟪matVecMul S₂ᵀ x, u⟫_ℝ = ⟪matVecMul S₂ u, x⟫_ℝ := by
    rw [inner_matVecMul_left, Matrix.transpose_transpose, real_inner_comm]
  rw [hR_exp, ← hRicc_eq, inner_symmBlockMat_stackVec, inner_colStackMat_stackVec]
  simp only [add_matVecMul, inner_add_left, runningQuadForm_def, matVecMul_add,
    hP_A, hP_symm_A, hP_B, hP_C, hS1, hS2]
  ring

private lemma innerRightCLM_bd {k : ℕ} (y x : EuclideanSpace ℝ (Fin k)) :
    ‖⟪x, y⟫_ℝ‖ ≤ ‖y‖ * ‖x‖ := by
  rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm x y

/-- Orthogonal fluctuation-mean decomposition of `2 * forwardCostOfTriple`. -/
theorem forwardCostOfTriple_eq_fluct_add_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w) (lam : ℝ)
    {X v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX0 : MemAtTimeL2 ℱ P 0 (X 0)) (hXT : MemAtTimeL2 ℱ P T (X T))
    (hX : MemProgressiveL2 ℱ P T X) (hv : MemProgressiveL2 ℱ P T v)
    (hu : MemProgressiveL2 ℱ P T u) :
    2 * forwardCostOfTriple P T w lam X v u =
      (lam * ∫ ω, ‖X T ω - expectedProcess P X T‖ ^ 2 ∂P +
        ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
          (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
          (X p.1 p.2 - expectedProcess P X p.1) (v p.1 p.2 - expectedProcess P v p.1)
          (u p.1 p.2 - expectedProcess P u p.1) ∂((timeMeasure T).prod P)) +
      (lam * ‖expectedProcess P X T‖ ^ 2 +
        ∫ t, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ)) (w.S2Tilde (t : ℝ))
          (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
          (expectedProcess P X t) (expectedProcess P v t) (expectedProcess P u t)
          ∂(timeMeasure T)) := by
  have hquad := quadraticCostOfTriple_eq_fluct_add_mean (ℱ := ℱ) (isBoundedSymmWeights_zeroG hw)
    (nh := (0 : NonhomogTerms Ω n m)) hX0 hX hv hu
  simp only [NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
    NonhomogTerms.zero_rho2, Pi.zero_apply, inner_zero_left, add_zero, integral_zero, mul_zero,
    zero_matVecMul, zero_add, MeanFieldWeights.GTilde_def, MeanFieldWeights.QTilde_def,
    MeanFieldWeights.S1Tilde_def, MeanFieldWeights.S2Tilde_def, MeanFieldWeights.R11Tilde_def,
    MeanFieldWeights.R12Tilde_def, MeanFieldWeights.R22Tilde_def] at hquad
  simp only [← MeanFieldWeights.QTilde_def, ← MeanFieldWeights.S1Tilde_def,
    ← MeanFieldWeights.S2Tilde_def, ← MeanFieldWeights.R11Tilde_def,
    ← MeanFieldWeights.R12Tilde_def, ← MeanFieldWeights.R22Tilde_def] at hquad
  set μT := expectedProcess P X T
  have iXT := hXT.2.integrable one_le_two
  have h1 : Integrable (fun ω ↦ ‖X T ω - μT‖ ^ 2) P :=
    (hXT.2.sub (memLp_const μT)).norm.integrable_sq
  let clM : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ 2 * ⟪x, μT⟫_ℝ
        map_add' := fun a b ↦ by rw [inner_add_left, mul_add]
        map_smul' := fun r a ↦ by simp [inner_smul_left, mul_left_comm] }
      (2 * ‖μT‖) fun x ↦ by
        change ‖2 * ⟪x, μT⟫_ℝ‖ ≤ 2 * ‖μT‖ * ‖x‖
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm x μT).trans_eq (mul_comm _ _))
          (by norm_num)
  have h2 : Integrable (fun ω ↦ 2 * ⟪X T ω - μT, μT⟫_ℝ) P :=
    clM.integrable_comp (iXT.sub (integrable_const μT))
  have h12 : Integrable (fun ω ↦ ‖X T ω - μT‖ ^ 2 + 2 * ⟪X T ω - μT, μT⟫_ℝ) P := h1.add h2
  have h0_lin : ∫ ω, 2 * ⟪X T ω - μT, μT⟫_ℝ ∂P = 0 := by
    have hmean0 : ∫ ω, (X T - fun _ : Ω ↦ μT) ω ∂P = 0 := by
      rw [show (fun ω ↦ (X T - fun _ : Ω ↦ μT) ω) = fun ω ↦ X T ω - μT from rfl,
        integral_sub iXT (integrable_const μT), integral_const, probReal_univ, one_smul]
      dsimp only [μT]; rw [expectedProcess_apply, sub_self]
    exact (clM.integral_comp_comm (iXT.sub (integrable_const μT))).trans
      (by rw [hmean0, map_zero])
  have hsplit_T : ∫ ω, ⟪X T ω, X T ω⟫_ℝ ∂P =
      ∫ ω, ‖X T ω - μT‖ ^ 2 ∂P + ‖μT‖ ^ 2 := by
    have heq : (fun ω ↦ ⟪X T ω, X T ω⟫_ℝ) =
        fun ω ↦ (‖X T ω - μT‖ ^ 2 + 2 * ⟪X T ω - μT, μT⟫_ℝ) + ‖μT‖ ^ 2 := by
      funext ω
      have hx : X T ω = (X T ω - μT) + μT := by abel
      conv_lhs => rw [hx, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (X T ω - μT) μT]
      ring
    rw [heq, integral_add h12 (integrable_const _), integral_add h1 h2, h0_lin,
      add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [forwardCostOfTriple_eq_terminal_add_quadraticCost, hquad, hsplit_T]
  ring

end PointwiseSquareAndCostSplitting

/-! ### 2. Subinterval Time-Measure Splitting and A.E. Transfer -/

section SubintervalMeasureSplitting

private lemma timeMeasure_restrict_Ioi {t₁ T : ℝ≥0} :
    (timeMeasure T).restrict (Ioi t₁) = (timeMeasure T).restrict (Ioc t₁ T) := by
  rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioc]
  congr 1; ext t
  simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨⟨h1, h3⟩, lt_of_le_of_lt zero_le h1, h3⟩,
    fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

private lemma prod_timeMeasure_restrict_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {t₁ T : ℝ≥0} (ht₁T : t₁ ≤ T) :
    ((timeMeasure T).prod P).restrict (Iic t₁ ×ˢ (univ : Set Ω)) = (timeMeasure t₁).prod P := by
  rw [← Measure.prod_restrict, timeMeasure_restrict_Iic_of_le ht₁T, Measure.restrict_univ]

private lemma prod_timeMeasure_restrict_Ioi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {t₁ T : ℝ≥0} :
    ((timeMeasure T).prod P).restrict ((Iic t₁ ×ˢ (univ : Set Ω))ᶜ) =
      ((timeMeasure T).prod P).restrict (Ioc t₁ T ×ˢ (univ : Set Ω)) := by
  have hcompl : (Iic t₁ ×ˢ (univ : Set Ω))ᶜ = Ioi t₁ ×ˢ (univ : Set Ω) := by
    ext ⟨t, ω⟩; simp
  rw [hcompl, ← Measure.prod_restrict, ← Measure.prod_restrict, timeMeasure_restrict_Ioi]

/-- Splits an integral over `timeMeasure T` into `timeMeasure t₁` plus `Ioc t₁ T` when
`t₁ ≤ T`. -/
theorem integral_timeMeasure_eq_add_Ioc {t₁ T : ℝ≥0} (ht₁T : t₁ ≤ T)
    {f : ℝ≥0 → ℝ} (hf : Integrable f (timeMeasure T)) :
    ∫ t, f t ∂(timeMeasure T) =
      ∫ t, f t ∂(timeMeasure t₁) + ∫ t in Ioc t₁ T, f t ∂(timeMeasure T) := by
  have h := integral_add_compl (measurableSet_Iic (a := t₁)) hf
  rw [timeMeasure_restrict_Iic_of_le ht₁T, show (Iic t₁)ᶜ = Ioi t₁ by ext t; simp,
    timeMeasure_restrict_Ioi] at h
  exact h.symm

/-- Splits an integral over `(timeMeasure T).prod P` into `(timeMeasure t₁).prod P` plus
`Ioc t₁ T ×ˢ univ` when `t₁ ≤ T`. -/
theorem integral_prod_timeMeasure_eq_add_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {t₁ T : ℝ≥0} (ht₁T : t₁ ≤ T)
    {F : ℝ≥0 × Ω → ℝ} (hF : Integrable F ((timeMeasure T).prod P)) :
    ∫ p, F p ∂((timeMeasure T).prod P) =
      ∫ p, F p ∂((timeMeasure t₁).prod P) +
        ∫ p in Ioc t₁ T ×ˢ univ, F p ∂((timeMeasure T).prod P) := by
  have h := integral_add_compl ((measurableSet_Iic (a := t₁)).prod MeasurableSet.univ) hF
  rw [prod_timeMeasure_restrict_Iic ht₁T, prod_timeMeasure_restrict_Ioi] at h
  exact h.symm

/-- Transfers a Lebesgue-a.e. property on `Icc (t₁ : ℝ) T` to `(timeMeasure T)`-a.e. on
`Ioc t₁ T`. -/
theorem ae_mem_Ioc_of_ae_restrict_Icc {t₁ T : ℝ≥0} {Q : ℝ → Prop}
    (hQ : ∀ᵐ s ∂volume.restrict (Icc (t₁ : ℝ) T), Q s) :
    ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), t ∈ Ioc t₁ T → Q (t : ℝ) := by
  have hmap : ∀ᵐ s : ℝ ∂Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T),
      s ∈ Ioc (t₁ : ℝ) T → Q s := by
    rw [map_coe_timeMeasure T, ae_restrict_iff' measurableSet_Ioc]
    rw [ae_restrict_iff' measurableSet_Icc] at hQ
    filter_upwards [hQ] with s hs _ hIoc
    exact hs ⟨hIoc.1.le, hIoc.2⟩
  exact (ae_of_ae_map NNReal.continuous_coe.aemeasurable hmap).mono fun t ht hmem ↦
    ht ⟨NNReal.coe_lt_coe.mpr hmem.1, NNReal.coe_le_coe.mpr hmem.2⟩

end SubintervalMeasureSplitting

/-! ### 3. Subinterval Carathéodory Itô Square-Completion Identities -/

section SubintervalSquareCompletion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma isUniformlyPosDefOn_gated {k : ℕ} {t₁ : ℝ} {T : ℝ≥0}
    {S : ℝ → Matrix (Fin k) (Fin k) ℝ} (hS : IsUniformlyPosDefOnIcc t₁ T S) :
    IsUniformlyPosDefOn T (fun t ↦ if t ≤ t₁ then (1 : Matrix (Fin k) (Fin k) ℝ) else S t) := by
  obtain ⟨hSymm, α, hα, hquad⟩ := hS
  refine ⟨?_, min 1 α, lt_min zero_lt_one hα, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' measurableSet_Icc] at hSymm
    filter_upwards [hSymm] with t htS htT
    split_ifs with h
    · exact Matrix.isSymm_one
    · exact htS ⟨le_of_not_ge h, htT.2⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' measurableSet_Icc] at hquad
    filter_upwards [hquad] with t htq htT x
    split_ifs with h
    · simp only [one_matVecMul, real_inner_self_eq_norm_sq]
      exact (mul_le_mul_of_nonneg_right (min_le_left 1 α) (sq_nonneg ‖x‖)).trans_eq (one_mul _)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (htq ⟨le_of_not_ge h, htT.2⟩ x)

private lemma ae_hasDerivAt_const_left_glue {k : ℕ} {t₁ : ℝ} {T : ℝ≥0}
    {P_mat P_rhs : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc t₁ T), HasDerivAt P_mat (P_rhs t) t) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt (fun s ↦ if s ≤ t₁ then P_mat t₁ else P_mat s)
        (if t ≤ t₁ then 0 else P_rhs t) t := by
  have hne : ∀ᵐ t : ℝ, t ≠ t₁ := by simp [ae_iff, measure_singleton]
  have h_left : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      t < t₁ → HasDerivAt (fun s ↦ if s ≤ t₁ then P_mat t₁ else P_mat s) 0 t :=
    .of_forall fun t hlt ↦ (hasDerivAt_const t (P_mat t₁)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs ↦ by simp [hs.le])
  have h_right : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      t₁ < t → HasDerivAt (fun s ↦ if s ≤ t₁ then P_mat t₁ else P_mat s) (P_rhs t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' measurableSet_Icc] at hderiv
    filter_upwards [hderiv] with t hd htT hgt
    exact (hd ⟨hgt.le, htT.2⟩).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ by simp [not_le.mpr hs])
  filter_upwards [ae_restrict_of_ae hne, h_left, h_right] with t hne1 hl hr
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · simp [hlt.le, hl hlt]
  · simp [not_le.mpr hgt, hr hgt]

private lemma ae_isSymm_prod_time {t₁ : ℝ≥0} {T : ℝ≥0}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ t ∈ Icc (t₁ : ℝ) T, (M t).IsSymm) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Ioc t₁ T → (M (p.1 : ℝ)).IsSymm := by
  have htime : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), t ∈ Ioc t₁ T → (M (t : ℝ)).IsSymm :=
    (ae_timeMeasure_mem_Ioc T).mono fun t _ ht ↦
      hM (t : ℝ) ⟨NNReal.coe_le_coe.mpr ht.1.le, NNReal.coe_le_coe.mpr ht.2⟩
  exact (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae htime

private lemma expectedProcess_forwardSDEDrift_ae [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : MemProgressiveL2 ℱ P T X)
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    ∀ᵐ t : ℝ≥0 ∂(timeMeasure T),
      expectedProcess P (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X) t =
        matVecMul (c.ATilde (t : ℝ)) (expectedProcess P X t) +
          matVecMul (c.BTilde (t : ℝ)) (expectedProcess P u t) +
          matVecMul (c.CTilde (t : ℝ)) (expectedProcess P v t) := by
  filter_upwards [ae_memLp_two_of_memProgressiveL2 hX, ae_memLp_two_of_memProgressiveL2 hu,
    ae_memLp_two_of_memProgressiveL2 hv] with t hXt hut hvt
  have iX := hXt.integrable one_le_two
  have iu := hut.integrable one_le_two
  have iv := hvt.integrable one_le_two
  have mM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)}
      (hf : Integrable f P) : Integrable (fun ω ↦ matVecMul M (f ω)) P := by
    simpa only [matVecCLM_apply] using (matVecCLM M).integrable_comp hf
  have eM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)}
      (hf : Integrable f P) : ∫ ω, matVecMul M (f ω) ∂P = matVecMul M (∫ ω, f ω ∂P) := by
    simpa only [matVecCLM_apply] using (matVecCLM M).integral_comp_comm hf
  have a1 := mM (c.A (t : ℝ)) iX
  have a2 : Integrable (fun _ : Ω ↦ matVecMul (c.AHat (t : ℝ)) (∫ ω', X t ω' ∂P)) P :=
    integrable_const _
  have a3 := mM (c.B (t : ℝ)) iu
  have a4 : Integrable (fun _ : Ω ↦ matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P)) P :=
    integrable_const _
  have a5 := mM (c.C (t : ℝ)) iv
  have a6 : Integrable (fun _ : Ω ↦ matVecMul (c.CHat (t : ℝ)) (∫ ω', v t ω' ∂P)) P :=
    integrable_const _
  have i12 : Integrable (fun ω ↦ matVecMul (c.A (t : ℝ)) (X t ω) +
      matVecMul (c.AHat (t : ℝ)) (∫ ω', X t ω' ∂P)) P := a1.add a2
  have i34 : Integrable (fun ω ↦ matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P)) P := a3.add a4
  have i345 : Integrable (fun ω ↦ matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P) + matVecMul (c.C (t : ℝ)) (v t ω)) P :=
    i34.add a5
  have i3456 : Integrable (fun ω ↦ matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P) + matVecMul (c.C (t : ℝ)) (v t ω) +
      matVecMul (c.CHat (t : ℝ)) (∫ ω', v t ω' ∂P)) P := i345.add a6
  simp only [expectedProcess_apply, meanFieldSDEDrift_apply, forwardStateInhomog_apply]
  rw [integral_add i12 i3456, integral_add a1 a2, integral_add i345 a6, integral_add i34 a5,
    integral_add a3 a4, eM _ iX, eM _ iu, eM _ iv, integral_const, integral_const, integral_const,
    probReal_univ, one_smul, one_smul, one_smul]
  simp only [MeanFieldCoeffs.ATilde_apply, MeanFieldCoeffs.BTilde_apply,
    MeanFieldCoeffs.CTilde_apply, add_matVecMul]
  abel

private lemma integral_inner_matVecMul_fluct_at [IsProbabilityMeasure P]
    (S : Matrix (Fin n) (Fin n) ℝ) {v : Ω → EuclideanSpace ℝ (Fin n)} (hv : MemLp v 2 P)
    (mv : EuclideanSpace ℝ (Fin n)) (hmv : mv = ∫ ω, v ω ∂P) :
    ∫ ω, ⟪matVecMul S (v ω), v ω⟫_ℝ ∂P =
      ∫ ω, ⟪matVecMul S (v ω - mv), v ω - mv⟫_ℝ ∂P + ⟪matVecMul S mv, mv⟫_ℝ := by
  have hv_int := hv.integrable one_le_two
  have hvf_t : MemLp (fun ω ↦ v ω - mv) 2 P := hv.sub (memLp_const mv)
  have hvf_int : Integrable (fun ω ↦ v ω - mv) P := hv_int.sub (integrable_const mv)
  have ih1 : Integrable (fun ω ↦ ⟪matVecMul S (v ω - mv), v ω - mv⟫_ℝ) P := by
    have h1 : MemLp (fun ω ↦ matVecMul S (v ω - mv)) 2 P := hvf_t.of_le_mul (c := ‖S‖)
      (by simpa only [matVecCLM_apply] using
        (matVecCLM S).continuous.comp_aestronglyMeasurable hvf_t.aestronglyMeasurable)
      (.of_forall fun ω ↦ norm_matVecMul_le S _)
    exact h1.integrable_inner (𝕜 := ℝ) hvf_t
  let cl2 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ ⟪matVecMul S y, mv⟫_ℝ
        map_add' := fun a b ↦ by rw [matVecMul_add, inner_add_left]
        map_smul' := fun r a ↦ by simp [matVecMul_smul, inner_smul_left] }
      (‖S‖ * ‖mv‖) fun y ↦ (innerRightCLM_bd mv (matVecMul S y)).trans
        ((mul_le_mul_of_nonneg_left (norm_matVecMul_le S y) (norm_nonneg mv)).trans_eq
          (by rw [← mul_assoc, mul_comm ‖mv‖ ‖S‖]))
  let cl3 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ ⟪matVecMul S mv, y⟫_ℝ
        map_add' := fun a b ↦ inner_add_right _ _ _
        map_smul' := fun r a ↦ by simp [inner_smul_right] }
      ‖matVecMul S mv‖ fun y ↦ (innerRightCLM_bd y (matVecMul S mv)).trans_eq (mul_comm _ _)
  have ih2 : Integrable (fun ω ↦ ⟪matVecMul S (v ω - mv), mv⟫_ℝ) P := cl2.integrable_comp hvf_int
  have ih3 : Integrable (fun ω ↦ ⟪matVecMul S mv, v ω - mv⟫_ℝ) P := cl3.integrable_comp hvf_int
  have ih12 : Integrable (fun ω ↦ ⟪matVecMul S (v ω - mv), v ω - mv⟫_ℝ +
      ⟪matVecMul S (v ω - mv), mv⟫_ℝ) P := ih1.add ih2
  have ih123 : Integrable (fun ω ↦ ⟪matVecMul S (v ω - mv), v ω - mv⟫_ℝ +
      ⟪matVecMul S (v ω - mv), mv⟫_ℝ + ⟪matVecMul S mv, v ω - mv⟫_ℝ) P := ih12.add ih3
  have h0_vf : ∫ ω, (v ω - mv) ∂P = 0 := by
    rw [integral_sub hv_int (integrable_const mv), integral_const, probReal_univ, one_smul,
      hmv, sub_self]
  have h0_2 : ∫ ω, ⟪matVecMul S (v ω - mv), mv⟫_ℝ ∂P = 0 :=
    (cl2.integral_comp_comm hvf_int).trans (by rw [h0_vf, map_zero])
  have h0_3 : ∫ ω, ⟪matVecMul S mv, v ω - mv⟫_ℝ ∂P = 0 :=
    (cl3.integral_comp_comm hvf_int).trans (by rw [h0_vf, map_zero])
  have hexp : (fun ω ↦ ⟪matVecMul S (v ω), v ω⟫_ℝ) =
      fun ω ↦ ((⟪matVecMul S (v ω - mv), v ω - mv⟫_ℝ +
        ⟪matVecMul S (v ω - mv), mv⟫_ℝ) + ⟪matVecMul S mv, v ω - mv⟫_ℝ) +
        ⟪matVecMul S mv, mv⟫_ℝ := by
    funext ω
    have hv_eq : v ω = (v ω - mv) + mv := by abel
    conv_lhs => rw [hv_eq, matVecMul_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  rw [hexp, integral_add ih123 (integrable_const _), integral_add ih12 ih3, integral_add ih1 ih2,
    h0_2, h0_3, integral_const, probReal_univ, one_smul, add_zero, add_zero]

/-- **Fluctuation Riccati square completion on `(t₁, T]`** for `\eqref{eq: Pi riccati1}`:
if `P_mat` solves `IsForwardRiccati1SolOn t₁ T c w lam P_mat` and `(u, v, X)` solves the forward
state SDE `\eqref{eq. Fstate}`, then on `(t₁, T]` the fluctuation cost plus boundary term equals the
quadratic form of `forwardRiccatiBlockR1` plus the mean-diffusion energy `M_v` on the RHS. -/
theorem fluct_square_completion_Ioc {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc_w : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T t₁ : ℝ≥0} (ht₁T : t₁ ≤ T)
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) {lam : ℝ}
    {P_mat : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsForwardRiccati1SolOn t₁ T c w lam P_mat)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v)
    (hsol : IsForwardStateSol hW T c ξ u v X) :
    let Xf := fun t ω ↦ X t ω - expectedProcess P X t
    let vf := fun t ω ↦ v t ω - expectedProcess P v t
    let uf := fun t ω ↦ u t ω - expectedProcess P u t
    lam * ∫ ω, ‖Xf T ω‖ ^ 2 ∂P -
        ∫ ω, ⟪matVecMul (P_mat t₁) (Xf t₁ ω), Xf t₁ ω⟫_ℝ ∂P +
        ∫ p in Ioc t₁ T ×ˢ univ, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ))
          (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
          (Xf p.1 p.2) (vf p.1 p.2) (uf p.1 p.2) ∂((timeMeasure T).prod P) =
      ∫ p in Ioc t₁ T ×ˢ univ,
        ⟪matVecMul (forwardRiccatiBlockR1 w (p.1 : ℝ) (P_mat (p.1 : ℝ)))
            (stackVec (vf p.1 p.2) (uf p.1 p.2) +
              matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (P_mat (p.1 : ℝ)))⁻¹ *
                forwardRiccatiColL1 c w (p.1 : ℝ) (P_mat (p.1 : ℝ))) (Xf p.1 p.2)),
          stackVec (vf p.1 p.2) (uf p.1 p.2) +
            matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (P_mat (p.1 : ℝ)))⁻¹ *
              forwardRiccatiColL1 c w (p.1 : ℝ) (P_mat (p.1 : ℝ))) (Xf p.1 p.2)⟫_ℝ
          ∂((timeMeasure T).prod P) +
        ∫ t in Ioc t₁ T,
          ⟪matVecMul (P_mat (t : ℝ)) (expectedProcess P v t), expectedProcess P v t⟫_ℝ
            ∂(timeMeasure T) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Xf vf uf
  obtain ⟨hAc, _, hMemP, hR, _, hUp, _⟩ :=
    hP.extLeft t₁.coe_nonneg (NNReal.coe_le_coe.mpr ht₁T)
  let P_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if t ≤ (t₁ : ℝ) then P_mat t₁ else P_mat t
  have hMemP' : MemDetLinfty T P_ext := hMemP
  let R1_g : ℝ → Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
    fun t ↦ if t ≤ (t₁ : ℝ) then 1 else forwardRiccatiBlockR1 w t (P_ext t)
  let P_ext' : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ if t ≤ (t₁ : ℝ) then 0 else
      -(P_ext t * c.A t + (c.A t)ᵀ * P_ext t + w.Q t -
        (forwardRiccatiColL1 c w t (P_ext t))ᵀ * (R1_g t)⁻¹ *
          forwardRiccatiColL1 c w t (P_ext t))
  have hR1g_mem : MemDetLinfty T R1_g :=
    memDetLinfty_ite_le t₁ (memDetLinfty_const T 1)
      (memDetLinfty_forwardRiccatiBlockR1 hw hMemP')
  have hR1g_up : IsUniformlyPosDefOn T R1_g := isUniformlyPosDefOn_gated hUp
  have hR1g_inv : MemDetLinfty T (fun t ↦ (R1_g t)⁻¹) := hR1g_up.memDetLinfty_inv hR1g_mem
  have hL1_mem : MemDetLinfty T (fun t ↦ forwardRiccatiColL1 c w t (P_ext t)) :=
    memDetLinfty_forwardRiccatiColL1 hc hw hMemP'
  have hP'_mem : MemDetLinfty T P_ext' := by
    refine memDetLinfty_ite_le t₁ (memDetLinfty_zero T) ?_
    exact ((((hMemP'.mul hc.1).add (hc.1.transpose.mul hMemP')).add hw.memDetLinfty_Q).sub
      ((hL1_mem.transpose.mul hR1g_inv).mul hL1_mem)).neg
  have hP_deriv' : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt P_ext (P_ext' t) t := by
    have h1 := ae_hasDerivAt_const_left_glue hP.2.2.2.2
    filter_upwards [h1] with t ht
    by_cases hle : t ≤ (t₁ : ℝ)
    · simpa [P_ext, P_ext', hle] using ht
    · simpa [P_ext, P_ext', R1_g, hle, forwardRiccati1RHS_def] using ht
  have hEX_ito := isVecItoProcessOn_expectedProcess hc_w hsol.2
  have hXf_ito := hsol.2.sub hc_w hEX_ito
  have hIto := hXf_ito.integral_inner_matVecMul_sub_eq hc_w hXf_ito hAc hP'_mem hP_deriv'
    ht₁T le_rfl
  have hdiff_id : (meanFieldSDEDiff P (0 : ℝ → Matrix (Fin n) (Fin n) ℝ) 0 v X - 0) = v := by
    funext t ω; simp [meanFieldSDEDiff_apply]
  rw [hdiff_id] at hIto
  dsimp only [Pi.sub_apply] at hIto
  change ∫ ω, ⟪matVecMul (P_ext T) (Xf T ω), Xf T ω⟫_ℝ ∂P -
      ∫ ω, ⟪matVecMul (P_ext t₁) (Xf t₁ ω), Xf t₁ ω⟫_ℝ ∂P =
    ∫ p in Ioc t₁ T ×ˢ univ,
      (⟪matVecMul (P_ext' (p.1 : ℝ)) (Xf p.1 p.2), Xf p.1 p.2⟫_ℝ +
        ⟪matVecMul (P_ext (p.1 : ℝ)) (meanFieldSDEDrift P c.A c.AHat
          (forwardStateInhomog P c u v) X p.1 p.2 -
          expectedProcess P (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X) p.1), Xf p.1 p.2⟫_ℝ +
        ⟪matVecMul (P_ext (p.1 : ℝ)) (Xf p.1 p.2),
          meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X p.1 p.2 -
          expectedProcess P (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X) p.1⟫_ℝ +
        ⟪matVecMul (P_ext (p.1 : ℝ)) (v p.1 p.2), v p.1 p.2⟫_ℝ)
      ∂((timeMeasure T).prod P) at hIto
  have hP_T : P_ext T = lam • 1 :=
    (hR T ⟨NNReal.coe_le_coe.mpr ht₁T, le_rfl⟩).trans hP.2.2.1
  have hP_t₁ : P_ext t₁ = P_mat t₁ := by simp [P_ext]
  have hLHS_T : ∫ ω, ⟪matVecMul (P_ext T) (Xf T ω), Xf T ω⟫_ℝ ∂P =
      lam * ∫ ω, ‖Xf T ω‖ ^ 2 ∂P := by
    simp only [hP_T, smul_matVecMul, one_matVecMul, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, integral_const_mul]
  have hLHS_t₁ : ∫ ω, ⟪matVecMul (P_ext t₁) (Xf t₁ ω), Xf t₁ ω⟫_ℝ ∂P =
      ∫ ω, ⟪matVecMul (P_mat t₁) (Xf t₁ ω), Xf t₁ ω⟫_ℝ ∂P := by simp [hP_t₁]
  have hX_prog := hsol.1.memProgressiveL2
  have hXf_prog : MemProgressiveL2 ℱ P T Xf := hX_prog.sub hX_prog.expectedProcess
  have hvf_prog : MemProgressiveL2 ℱ P T vf := hv.sub hv.expectedProcess
  have huf_prog : MemProgressiveL2 ℱ P T uf := hu.sub hu.expectedProcess
  have hPv_int_t : Integrable (fun t : ℝ≥0 ↦ ⟪matVecMul (P_ext (t : ℝ)) (expectedProcess P v t),
      expectedProcess P v t⟫_ℝ) (timeMeasure T) := by
    have hp := (hv.expectedProcess.matVecMul hMemP').2.integrable_inner (𝕜 := ℝ)
      hv.expectedProcess.2
    simpa only [Function.uncurry, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      hp.integral_prod_left
  have hPv_split : ∫ p in Ioc t₁ T ×ˢ univ,
        ⟪matVecMul (P_ext (p.1 : ℝ)) (v p.1 p.2), v p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ p in Ioc t₁ T ×ˢ univ,
        ⟪matVecMul (P_ext (p.1 : ℝ)) (vf p.1 p.2), vf p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) +
      ∫ t in Ioc t₁ T,
        ⟪matVecMul (P_mat (t : ℝ)) (expectedProcess P v t), expectedProcess P v t⟫_ℝ
          ∂(timeMeasure T) := by
    have hv_p1 : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (P_ext (p.1 : ℝ)) (v p.1 p.2), v p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
      (hv.matVecMul hMemP').2.integrable_inner (𝕜 := ℝ) hv.2
    have hvf_p1 : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (P_ext (p.1 : ℝ)) (vf p.1 p.2), vf p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
      (hvf_prog.matVecMul hMemP').2.integrable_inner (𝕜 := ℝ) hvf_prog.2
    have hsplit_all (s : ℝ≥0) (hs : s ≤ T) :
        ∫ p, ⟪matVecMul (P_ext (p.1 : ℝ)) (v p.1 p.2), v p.1 p.2⟫_ℝ ∂((timeMeasure s).prod P) =
          ∫ p, ⟪matVecMul (P_ext (p.1 : ℝ)) (vf p.1 p.2), vf p.1 p.2⟫_ℝ ∂((timeMeasure s).prod P) +
            ∫ t, ⟪matVecMul (P_ext (t : ℝ)) (expectedProcess P v t),
              expectedProcess P v t⟫_ℝ ∂(timeMeasure s) := by
      have hm_s := prod_timeMeasure_mono P hs
      have hm_ts : timeMeasure s ≤ timeMeasure T := by
        rw [← timeMeasure_restrict_Iic_of_le hs]; exact Measure.restrict_le_self
      have h1 := hv_p1.mono_measure hm_s
      have h2 := hvf_p1.mono_measure hm_s
      have h3 := hPv_int_t.mono_measure hm_ts
      rw [integral_prod _ h1, integral_prod _ h2, ← integral_add h2.integral_prod_left h3]
      refine integral_congr_ae (((ae_memLp_two_of_memProgressiveL2 hv).filter_mono
        (ae_mono hm_ts)).mono fun t hvt ↦ ?_)
      exact integral_inner_matVecMul_fluct_at (P_ext (t : ℝ)) hvt (expectedProcess P v t)
        (expectedProcess_apply P v t)
    have hT_eq := hsplit_all T le_rfl
    have ht₁_eq := hsplit_all t₁ ht₁T
    rw [integral_prod_timeMeasure_eq_add_Ioc ht₁T hv_p1,
      integral_prod_timeMeasure_eq_add_Ioc ht₁T hvf_p1,
      integral_timeMeasure_eq_add_Ioc ht₁T hPv_int_t] at hT_eq
    have hIoc_congr : ∫ t in Ioc t₁ T,
          ⟪matVecMul (P_ext (t : ℝ)) (expectedProcess P v t), expectedProcess P v t⟫_ℝ
            ∂(timeMeasure T) =
        ∫ t in Ioc t₁ T,
          ⟪matVecMul (P_mat (t : ℝ)) (expectedProcess P v t), expectedProcess P v t⟫_ℝ
            ∂(timeMeasure T) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hgt : ¬ (t : ℝ) ≤ (t₁ : ℝ) := not_le.mpr (NNReal.coe_lt_coe.mpr ht.1)
      simp [P_ext, hgt]
    rw [← hIoc_congr]; linarith
  have hQ_int : Integrable (fun p : ℝ≥0 × Ω ↦ runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ))
      (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
      (Xf p.1 p.2) (vf p.1 p.2) (uf p.1 p.2)) ((timeMeasure T).prod P) := by
    have iQ := (hXf_prog.matVecMul hw.memDetLinfty_Q).2.integrable_inner (𝕜 := ℝ) hXf_prog.2
    have iS1 := ((hvf_prog.matVecMul hw.memDetLinfty_S1).2.integrable_inner (𝕜 := ℝ)
      hXf_prog.2).const_mul 2
    have iS2 := ((huf_prog.matVecMul hw.memDetLinfty_S2).2.integrable_inner (𝕜 := ℝ)
      hXf_prog.2).const_mul 2
    have iR11 := (hvf_prog.matVecMul hw.memDetLinfty_R11).2.integrable_inner (𝕜 := ℝ) hvf_prog.2
    have iR12 := ((huf_prog.matVecMul hw.memDetLinfty_R12).2.integrable_inner (𝕜 := ℝ)
      hvf_prog.2).const_mul 2
    have iR22 := (huf_prog.matVecMul hw.memDetLinfty_R22).2.integrable_inner (𝕜 := ℝ) huf_prog.2
    exact ((((iQ.add iS1).add iS2).add iR11).add iR12).add iR22 |>.congr
      (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
  have hIto_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪matVecMul (P_ext' (p.1 : ℝ)) (Xf p.1 p.2), Xf p.1 p.2⟫_ℝ +
        ⟪matVecMul (P_ext (p.1 : ℝ)) (meanFieldSDEDrift P c.A c.AHat
          (forwardStateInhomog P c u v) X p.1 p.2 -
          expectedProcess P (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X) p.1), Xf p.1 p.2⟫_ℝ +
        ⟪matVecMul (P_ext (p.1 : ℝ)) (Xf p.1 p.2),
          meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X p.1 p.2 -
          expectedProcess P (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X) p.1⟫_ℝ) ((timeMeasure T).prod P) := by
    have hbd := hsol.2.memProgressiveL2_drift
    have hbf := hbd.sub hbd.expectedProcess
    exact (((hXf_prog.matVecMul hP'_mem).2.integrable_inner (𝕜 := ℝ) hXf_prog.2).add
      ((hbf.matVecMul hMemP').2.integrable_inner (𝕜 := ℝ) hXf_prog.2)).add
      ((hXf_prog.matVecMul hMemP').2.integrable_inner (𝕜 := ℝ) hbf.2)
  have hdrift_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X p.1 p.2 -
        expectedProcess P (meanFieldSDEDrift P c.A c.AHat
          (forwardStateInhomog P c u v) X) p.1 =
      matVecMul (c.A (p.1 : ℝ)) (Xf p.1 p.2) + matVecMul (c.B (p.1 : ℝ)) (uf p.1 p.2) +
        matVecMul (c.C (p.1 : ℝ)) (vf p.1 p.2) := by
    refine ((Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
      (expectedProcess_forwardSDEDrift_ae (c := c) hX_prog hu hv)).mono fun p hEb ↦ ?_
    simp only [meanFieldSDEDrift_apply, forwardStateInhomog_apply, hEb, Xf, vf, uf, matVecMul_sub,
      MeanFieldCoeffs.ATilde_apply, MeanFieldCoeffs.BTilde_apply, MeanFieldCoeffs.CTilde_apply,
      add_matVecMul]
    abel
  have hIto_split : ∫ p in Ioc t₁ T ×ˢ univ,
        (⟪matVecMul (P_ext' (p.1 : ℝ)) (Xf p.1 p.2), Xf p.1 p.2⟫_ℝ +
          ⟪matVecMul (P_ext (p.1 : ℝ)) (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X p.1 p.2 -
            expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1), Xf p.1 p.2⟫_ℝ +
          ⟪matVecMul (P_ext (p.1 : ℝ)) (Xf p.1 p.2),
            meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X p.1 p.2 -
            expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1⟫_ℝ +
          ⟪matVecMul (P_ext (p.1 : ℝ)) (v p.1 p.2), v p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) =
      ∫ p in Ioc t₁ T ×ˢ univ,
        (⟪matVecMul (P_ext' (p.1 : ℝ)) (Xf p.1 p.2), Xf p.1 p.2⟫_ℝ +
          ⟪matVecMul (P_ext (p.1 : ℝ)) (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X p.1 p.2 -
            expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1), Xf p.1 p.2⟫_ℝ +
          ⟪matVecMul (P_ext (p.1 : ℝ)) (Xf p.1 p.2),
            meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X p.1 p.2 -
            expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1⟫_ℝ) ∂((timeMeasure T).prod P) +
      ∫ p in Ioc t₁ T ×ˢ univ,
        ⟪matVecMul (P_ext (p.1 : ℝ)) (v p.1 p.2), v p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) := by
    have hv_p0 : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (P_ext (p.1 : ℝ)) (v p.1 p.2), v p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
      (hv.matVecMul hMemP').2.integrable_inner (𝕜 := ℝ) hv.2
    exact integral_add hIto_int.integrableOn hv_p0.integrableOn
  have hcongr_sum : ∫ p in Ioc t₁ T ×ˢ univ,
        (⟪matVecMul (P_ext' (p.1 : ℝ)) (Xf p.1 p.2), Xf p.1 p.2⟫_ℝ +
          ⟪matVecMul (P_ext (p.1 : ℝ)) (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X p.1 p.2 -
            expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1), Xf p.1 p.2⟫_ℝ +
          ⟪matVecMul (P_ext (p.1 : ℝ)) (Xf p.1 p.2),
            meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X p.1 p.2 -
            expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1⟫_ℝ) ∂((timeMeasure T).prod P) +
      ∫ p in Ioc t₁ T ×ˢ univ,
        ⟪matVecMul (P_ext (p.1 : ℝ)) (vf p.1 p.2), vf p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) +
      ∫ p in Ioc t₁ T ×ˢ univ, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ))
        (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
        (Xf p.1 p.2) (vf p.1 p.2) (uf p.1 p.2) ∂((timeMeasure T).prod P) =
      ∫ p in Ioc t₁ T ×ˢ univ,
        ⟪matVecMul (forwardRiccatiBlockR1 w (p.1 : ℝ) (P_mat (p.1 : ℝ)))
            (stackVec (vf p.1 p.2) (uf p.1 p.2) +
              matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (P_mat (p.1 : ℝ)))⁻¹ *
                forwardRiccatiColL1 c w (p.1 : ℝ) (P_mat (p.1 : ℝ))) (Xf p.1 p.2)),
          stackVec (vf p.1 p.2) (uf p.1 p.2) +
            matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (P_mat (p.1 : ℝ)))⁻¹ *
              forwardRiccatiColL1 c w (p.1 : ℝ) (P_mat (p.1 : ℝ))) (Xf p.1 p.2)⟫_ℝ
          ∂((timeMeasure T).prod P) := by
    have hvf_p1 : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (P_ext (p.1 : ℝ)) (vf p.1 p.2), vf p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
      (hvf_prog.matVecMul hMemP').2.integrable_inner (𝕜 := ℝ) hvf_prog.2
    have hIto_vf_int : Integrable (fun p : ℝ≥0 × Ω ↦
        (⟪matVecMul (P_ext' (p.1 : ℝ)) (Xf p.1 p.2), Xf p.1 p.2⟫_ℝ +
          ⟪matVecMul (P_ext (p.1 : ℝ)) (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X p.1 p.2 -
            expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1), Xf p.1 p.2⟫_ℝ +
          ⟪matVecMul (P_ext (p.1 : ℝ)) (Xf p.1 p.2),
            meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X p.1 p.2 -
            expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1⟫_ℝ) +
        ⟪matVecMul (P_ext (p.1 : ℝ)) (vf p.1 p.2), vf p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := hIto_int.add hvf_p1
    rw [← integral_add hIto_int.integrableOn hvf_p1.integrableOn,
      ← integral_add hIto_vf_int.integrableOn hQ_int.integrableOn]
    have hLHS_congr :
        ∫ p in Ioc t₁ T ×ˢ univ,
          (⟪matVecMul (P_ext' (p.1 : ℝ)) (Xf p.1 p.2), Xf p.1 p.2⟫_ℝ +
            ⟪matVecMul (P_ext (p.1 : ℝ)) (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X p.1 p.2 -
              expectedProcess P (meanFieldSDEDrift P c.A c.AHat
                (forwardStateInhomog P c u v) X) p.1), Xf p.1 p.2⟫_ℝ +
            ⟪matVecMul (P_ext (p.1 : ℝ)) (Xf p.1 p.2),
              meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X p.1 p.2 -
              expectedProcess P (meanFieldSDEDrift P c.A c.AHat
                (forwardStateInhomog P c u v) X) p.1⟫_ℝ +
            ⟪matVecMul (P_ext (p.1 : ℝ)) (vf p.1 p.2), vf p.1 p.2⟫_ℝ +
            runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
              (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Xf p.1 p.2) (vf p.1 p.2) (uf p.1 p.2))
            ∂((timeMeasure T).prod P) =
        ∫ p in Ioc t₁ T ×ˢ univ,
          ⟪matVecMul (R1_g (p.1 : ℝ)) (stackVec (vf p.1 p.2) (uf p.1 p.2) +
            matVecMul ((R1_g (p.1 : ℝ))⁻¹ * forwardRiccatiColL1 c w (p.1 : ℝ) (P_ext (p.1 : ℝ)))
              (Xf p.1 p.2)),
            stackVec (vf p.1 p.2) (uf p.1 p.2) +
            matVecMul ((R1_g (p.1 : ℝ))⁻¹ * forwardRiccatiColL1 c w (p.1 : ℝ) (P_ext (p.1 : ℝ)))
              (Xf p.1 p.2)⟫_ℝ ∂((timeMeasure T).prod P) := by
      have ht_R11 := (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
        (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R11)
      have ht_R22 := (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
        (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R22)
      have ht_Ru := (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
        (ae_timeMeasure_of_ae_Icc hR1g_up.ae_isUnit_and_inv_norm_le.1)
      have ht_P := ae_isSymm_prod_time (P := P) hP.2.1
      have hae_mem : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P).restrict (Ioc t₁ T ×ˢ univ),
          p.1 ∈ Ioc t₁ T := by
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
        exact hp.1
      have hae_rest {Q : ℝ≥0 × Ω → Prop}
          (hQ : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), Q p) :
          ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P).restrict (Ioc t₁ T ×ˢ univ), Q p :=
        hQ.filter_mono (ae_mono Measure.restrict_le_self)
      refine integral_congr_ae ?_
      filter_upwards [hae_mem, hae_rest hdrift_ae, hae_rest ht_R11, hae_rest ht_R22,
        hae_rest ht_Ru, hae_rest ht_P] with p hp hd hb11 hb22 hbu hbP
      have hgt : ¬ (p.1 : ℝ) ≤ (t₁ : ℝ) := not_le.mpr (NNReal.coe_lt_coe.mpr hp.1)
      have hPt_symm : (P_ext (p.1 : ℝ)).IsSymm := by simp [P_ext, hgt, hbP hp]
      have hR1_eq : R1_g (p.1 : ℝ) = symmBlockMat (w.R11 (p.1 : ℝ) + P_ext (p.1 : ℝ))
          (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) := by
        simp [R1_g, hgt, forwardRiccatiBlockR1_eq]
      have hL1_eq : forwardRiccatiColL1 c w (p.1 : ℝ) (P_ext (p.1 : ℝ)) =
          colStackMat ((c.C (p.1 : ℝ))ᵀ * P_ext (p.1 : ℝ) + (w.S1 (p.1 : ℝ))ᵀ)
            ((c.B (p.1 : ℝ))ᵀ * P_ext (p.1 : ℝ) + (w.S2 (p.1 : ℝ))ᵀ) :=
        forwardRiccatiColL1_eq c w (p.1 : ℝ) (P_ext (p.1 : ℝ))
      have hRicc0 : P_ext' (p.1 : ℝ) + P_ext (p.1 : ℝ) * c.A (p.1 : ℝ) +
            (c.A (p.1 : ℝ))ᵀ * P_ext (p.1 : ℝ) + w.Q (p.1 : ℝ) -
            (colStackMat ((c.C (p.1 : ℝ))ᵀ * P_ext (p.1 : ℝ) + (w.S1 (p.1 : ℝ))ᵀ)
              ((c.B (p.1 : ℝ))ᵀ * P_ext (p.1 : ℝ) + (w.S2 (p.1 : ℝ))ᵀ))ᵀ *
              (symmBlockMat (w.R11 (p.1 : ℝ) + P_ext (p.1 : ℝ)) (w.R12 (p.1 : ℝ))
                (w.R22 (p.1 : ℝ)))⁻¹ *
              colStackMat ((c.C (p.1 : ℝ))ᵀ * P_ext (p.1 : ℝ) + (w.S1 (p.1 : ℝ))ᵀ)
                ((c.B (p.1 : ℝ))ᵀ * P_ext (p.1 : ℝ) + (w.S2 (p.1 : ℝ))ᵀ) = 0 := by
        simp only [P_ext', R1_g, hgt, ↓reduceIte, ← hL1_eq, ← forwardRiccatiBlockR1_eq]; abel
      have hsq := riccati_pointwise_square_completion hPt_symm hb11 hPt_symm hb22
        (hR1_eq ▸ hbu) hRicc0 (Xf p.1 p.2) (vf p.1 p.2) (uf p.1 p.2)
      rw [← hR1_eq, ← hL1_eq] at hsq
      have hd_swap : ⟪matVecMul (P_ext (p.1 : ℝ)) (Xf p.1 p.2),
            meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u v) X p.1 p.2 -
            expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1⟫_ℝ =
          ⟪matVecMul (P_ext (p.1 : ℝ)) (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X p.1 p.2 -
            expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1), Xf p.1 p.2⟫_ℝ := by
        rw [inner_matVecMul_symm hPt_symm, real_inner_comm]
      rw [hd_swap, hd]
      simpa only [two_mul, add_assoc] using hsq
    rw [hLHS_congr]
    refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp ↦ ?_
    have hgt : ¬ (p.1 : ℝ) ≤ (t₁ : ℝ) := not_le.mpr (NNReal.coe_lt_coe.mpr hp.1.1)
    simp [P_ext, R1_g, hgt]
  rw [hLHS_T, hLHS_t₁, hIto_split, hPv_split] at hIto
  linarith

/-- **Mean Riccati square completion on `(t₁, T]`** for `\eqref{eq: Pi riccati2}`:
if `PT_mat` solves `IsForwardRiccati2SolOn t₁ T c w lam PiMat PT_mat`, where `PiMat` is bounded and
symmetric on `[t₁, T]`, then on `(t₁, T]` the mean quadratic cost plus `M_v` and boundary term
equals the quadratic form of `forwardRiccatiBlockR2`. -/
theorem mean_square_completion_Ioc {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc_w : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T t₁ : ℝ≥0} (ht₁T : t₁ ≤ T)
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) {lam : ℝ}
    {PiMat PT_mat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPi_mem : MemDetLinfty T PiMat) (hPi_symm : ∀ t ∈ Icc (t₁ : ℝ) T, (PiMat t).IsSymm)
    (hPT : IsForwardRiccati2SolOn t₁ T c w lam PiMat PT_mat)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {v X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v)
    (hsol : IsForwardStateSol hW T c ξ u v X) :
    let Xm := expectedProcess P X
    let vm := expectedProcess P v
    let um := expectedProcess P u
    lam * ‖Xm T‖ ^ 2 - ⟪matVecMul (PT_mat t₁) (Xm t₁), Xm t₁⟫_ℝ +
        ∫ t in Ioc t₁ T, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
          (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
          (Xm t) (vm t) (um t) ∂(timeMeasure T) +
        ∫ t in Ioc t₁ T, ⟪matVecMul (PiMat (t : ℝ)) (vm t), vm t⟫_ℝ ∂(timeMeasure T) =
      ∫ t in Ioc t₁ T,
        ⟪matVecMul (forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))
            (stackVec (vm t) (um t) +
              matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
                forwardRiccatiColL2 c w (t : ℝ) (PT_mat (t : ℝ))) (Xm t)),
          stackVec (vm t) (um t) +
            matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
              forwardRiccatiColL2 c w (t : ℝ) (PT_mat (t : ℝ))) (Xm t)⟫_ℝ
          ∂(timeMeasure T) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Xm vm um
  obtain ⟨hAc, _, hMemPT, hR, _, _⟩ :=
    hPT.extLeft t₁.coe_nonneg (NNReal.coe_le_coe.mpr ht₁T)
  let PT_ext : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ if t ≤ (t₁ : ℝ) then PT_mat t₁ else PT_mat t
  have hMemPT' : MemDetLinfty T PT_ext := hMemPT
  let R2_g : ℝ → Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
    fun t ↦ if t ≤ (t₁ : ℝ) then 1 else forwardRiccatiBlockR2 w t (PiMat t)
  let PT_ext' : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ if t ≤ (t₁ : ℝ) then 0 else
      -(PT_ext t * c.ATilde t + (c.ATilde t)ᵀ * PT_ext t + w.QTilde t -
        (forwardRiccatiColL2 c w t (PT_ext t))ᵀ * (R2_g t)⁻¹ *
          forwardRiccatiColL2 c w t (PT_ext t))
  have hR2g_mem : MemDetLinfty T R2_g :=
    memDetLinfty_ite_le t₁ (memDetLinfty_const T 1)
      (memDetLinfty_forwardRiccatiBlockR2 hw hPi_mem)
  have hR2g_up : IsUniformlyPosDefOn T R2_g := isUniformlyPosDefOn_gated hPT.2.2.2.1
  have hR2g_inv : MemDetLinfty T (fun t ↦ (R2_g t)⁻¹) := hR2g_up.memDetLinfty_inv hR2g_mem
  have hL2_mem : MemDetLinfty T (fun t ↦ forwardRiccatiColL2 c w t (PT_ext t)) :=
    memDetLinfty_forwardRiccatiColL2 hc hw hMemPT'
  have hPT'_mem : MemDetLinfty T PT_ext' := by
    refine memDetLinfty_ite_le t₁ (memDetLinfty_zero T) ?_
    exact ((((hMemPT'.mul hc.memDetLinfty_ATilde).add
      (hc.memDetLinfty_ATilde.transpose.mul hMemPT')).add hw.memDetLinfty_QTilde).sub
        ((hL2_mem.transpose.mul hR2g_inv).mul hL2_mem)).neg
  have hPT_deriv' : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt PT_ext (PT_ext' t) t := by
    have h1 := ae_hasDerivAt_const_left_glue hPT.2.2.2.2
    filter_upwards [h1] with t ht
    by_cases hle : t ≤ (t₁ : ℝ)
    · simpa [PT_ext, PT_ext', hle] using ht
    · simpa [PT_ext, PT_ext', R2_g, hle, forwardRiccati2RHS_def] using ht
  have hEX_ito := isVecItoProcessOn_expectedProcess hc_w hsol.2
  have hIto := hEX_ito.integral_inner_matVecMul_sub_eq hc_w hEX_ito hAc hPT'_mem hPT_deriv'
    ht₁T le_rfl
  change ∫ _ : Ω, ⟪matVecMul (PT_ext T) (Xm T), Xm T⟫_ℝ ∂P -
      ∫ _ : Ω, ⟪matVecMul (PT_ext t₁) (Xm t₁), Xm t₁⟫_ℝ ∂P =
    ∫ p in Ioc t₁ T ×ˢ univ,
      (⟪matVecMul (PT_ext' (p.1 : ℝ)) (Xm p.1), Xm p.1⟫_ℝ +
        ⟪matVecMul (PT_ext (p.1 : ℝ)) (expectedProcess P (meanFieldSDEDrift P c.A c.AHat
          (forwardStateInhomog P c u v) X) p.1), Xm p.1⟫_ℝ +
        ⟪matVecMul (PT_ext (p.1 : ℝ)) (Xm p.1),
          expectedProcess P (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X) p.1⟫_ℝ +
        ⟪matVecMul (PT_ext (p.1 : ℝ)) (0 : EuclideanSpace ℝ (Fin n)), 0⟫_ℝ)
      ∂((timeMeasure T).prod P) at hIto
  have hPT_T : PT_ext T = lam • 1 :=
    (hR T ⟨NNReal.coe_le_coe.mpr ht₁T, le_rfl⟩).trans hPT.2.2.1
  have hPT_t₁ : PT_ext t₁ = PT_mat t₁ := by simp [PT_ext]
  have hLHS_T : ∫ _ : Ω, ⟪matVecMul (PT_ext T) (Xm T), Xm T⟫_ℝ ∂P = lam * ‖Xm T‖ ^ 2 := by
    simp only [hPT_T, smul_matVecMul, one_matVecMul, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hLHS_t₁ : ∫ _ : Ω, ⟪matVecMul (PT_ext t₁) (Xm t₁), Xm t₁⟫_ℝ ∂P =
      ⟪matVecMul (PT_mat t₁) (Xm t₁), Xm t₁⟫_ℝ := by
    simp [hPT_t₁, integral_const, probReal_univ]
  have hX_prog := hsol.1.memProgressiveL2
  have hEb_ae := expectedProcess_forwardSDEDrift_ae (c := c) hX_prog hu hv
  have hIto_t : lam * ‖Xm T‖ ^ 2 - ⟪matVecMul (PT_mat t₁) (Xm t₁), Xm t₁⟫_ℝ =
      ∫ t in Ioc t₁ T, (⟪matVecMul (PT_ext' (t : ℝ)) (Xm t), Xm t⟫_ℝ +
        2 * ⟪matVecMul (PT_ext (t : ℝ)) (expectedProcess P (meanFieldSDEDrift P c.A c.AHat
          (forwardStateInhomog P c u v) X) t), Xm t⟫_ℝ) ∂(timeMeasure T) := by
    rw [hLHS_T, hLHS_t₁] at hIto
    have hprod_t : ∫ p in Ioc t₁ T ×ˢ univ,
          (⟪matVecMul (PT_ext' (p.1 : ℝ)) (Xm p.1), Xm p.1⟫_ℝ +
            ⟪matVecMul (PT_ext (p.1 : ℝ)) (expectedProcess P (meanFieldSDEDrift P c.A c.AHat
              (forwardStateInhomog P c u v) X) p.1), Xm p.1⟫_ℝ +
            ⟪matVecMul (PT_ext (p.1 : ℝ)) (Xm p.1),
              expectedProcess P (meanFieldSDEDrift P c.A c.AHat
                (forwardStateInhomog P c u v) X) p.1⟫_ℝ +
            ⟪matVecMul (PT_ext (p.1 : ℝ)) (0 : EuclideanSpace ℝ (Fin n)), 0⟫_ℝ)
          ∂((timeMeasure T).prod P) =
        ∫ t in Ioc t₁ T, (⟪matVecMul (PT_ext' (t : ℝ)) (Xm t), Xm t⟫_ℝ +
          2 * ⟪matVecMul (PT_ext (t : ℝ)) (expectedProcess P (meanFieldSDEDrift P c.A c.AHat
            (forwardStateInhomog P c u v) X) t), Xm t⟫_ℝ) ∂(timeMeasure T) := by
      have hpr : ((timeMeasure T).prod P).restrict (Ioc t₁ T ×ˢ univ) =
          ((timeMeasure T).restrict (Ioc t₁ T)).prod P := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hpr, integral_prod]
      · simp only [matVecMul_zero, inner_zero_left, add_zero, integral_const, probReal_univ,
          smul_eq_mul, one_mul]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [ae_timeMeasure_mem_Ioc T] with t _ ht
        have hgt : ¬ (t : ℝ) ≤ (t₁ : ℝ) := not_le.mpr (NNReal.coe_lt_coe.mpr ht.1)
        have hPT_symm : (PT_ext (t : ℝ)).IsSymm := by
          simp only [PT_ext, hgt, ↓reduceIte]
          exact hPT.2.1 (t : ℝ) ⟨NNReal.coe_le_coe.mpr ht.1.le, NNReal.coe_le_coe.mpr ht.2⟩
        rw [inner_matVecMul_symm hPT_symm, real_inner_comm (matVecMul (PT_ext (t : ℝ)) (Xm t))]
        ring
      · have hbd := hsol.2.memProgressiveL2_drift.expectedProcess
        have hF : Integrable (fun p : ℝ≥0 × Ω ↦
            ⟪matVecMul (PT_ext' (p.1 : ℝ)) (Xm p.1), Xm p.1⟫_ℝ +
              ⟪matVecMul (PT_ext (p.1 : ℝ)) (expectedProcess P (meanFieldSDEDrift P c.A c.AHat
                (forwardStateInhomog P c u v) X) p.1), Xm p.1⟫_ℝ +
              ⟪matVecMul (PT_ext (p.1 : ℝ)) (Xm p.1),
                expectedProcess P (meanFieldSDEDrift P c.A c.AHat
                  (forwardStateInhomog P c u v) X) p.1⟫_ℝ +
              ⟪matVecMul (PT_ext (p.1 : ℝ)) (0 : EuclideanSpace ℝ (Fin n)), 0⟫_ℝ)
            ((timeMeasure T).prod P) := by
          have i1 := (hX_prog.expectedProcess.matVecMul hPT'_mem).2.integrable_inner (𝕜 := ℝ)
            hX_prog.expectedProcess.2
          have i2 := (hbd.matVecMul hMemPT').2.integrable_inner (𝕜 := ℝ)
            hX_prog.expectedProcess.2
          have i3 := (hX_prog.expectedProcess.matVecMul hMemPT').2.integrable_inner (𝕜 := ℝ) hbd.2
          exact ((i1.add i2).add i3).congr (.of_forall fun p ↦ by
            simp only [Pi.add_apply, Function.uncurry, matVecMul_zero, inner_zero_left, add_zero]
            rfl)
        exact hpr ▸ hF.integrableOn
    exact hIto.trans hprod_t
  have hQ_int_t : Integrable (fun t : ℝ≥0 ↦ runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
      (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
      (Xm t) (vm t) (um t)) (timeMeasure T) := by
    have iQ := (hX_prog.expectedProcess.matVecMul hw.memDetLinfty_QTilde).2.integrable_inner
      (𝕜 := ℝ) hX_prog.expectedProcess.2
    have iS1 := ((hv.expectedProcess.matVecMul hw.memDetLinfty_S1Tilde).2.integrable_inner
      (𝕜 := ℝ) hX_prog.expectedProcess.2).const_mul 2
    have iS2 := ((hu.expectedProcess.matVecMul hw.memDetLinfty_S2Tilde).2.integrable_inner
      (𝕜 := ℝ) hX_prog.expectedProcess.2).const_mul 2
    have iR11 := (hv.expectedProcess.matVecMul hw.memDetLinfty_R11Tilde).2.integrable_inner
      (𝕜 := ℝ) hv.expectedProcess.2
    have iR12 := ((hu.expectedProcess.matVecMul hw.memDetLinfty_R12Tilde).2.integrable_inner
      (𝕜 := ℝ) hv.expectedProcess.2).const_mul 2
    have iR22 := (hu.expectedProcess.matVecMul hw.memDetLinfty_R22Tilde).2.integrable_inner
      (𝕜 := ℝ) hu.expectedProcess.2
    have hp := ((((iQ.add iS1).add iS2).add iR11).add iR12).add iR22 |>.congr
      (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
    simpa only [Function.uncurry, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      hp.integral_prod_left
  have hPi_v_int_t : Integrable (fun t : ℝ≥0 ↦ ⟪matVecMul (PiMat (t : ℝ)) (vm t), vm t⟫_ℝ)
      (timeMeasure T) := by
    have hp := (hv.expectedProcess.matVecMul hPi_mem).2.integrable_inner (𝕜 := ℝ)
      hv.expectedProcess.2
    simpa only [Function.uncurry, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      hp.integral_prod_left
  have hIto_int_t : Integrable (fun t : ℝ≥0 ↦ ⟪matVecMul (PT_ext' (t : ℝ)) (Xm t), Xm t⟫_ℝ +
      2 * ⟪matVecMul (PT_ext (t : ℝ)) (expectedProcess P (meanFieldSDEDrift P c.A c.AHat
        (forwardStateInhomog P c u v) X) t), Xm t⟫_ℝ) (timeMeasure T) := by
    have hbd := hsol.2.memProgressiveL2_drift.expectedProcess
    have i1 := (hX_prog.expectedProcess.matVecMul hPT'_mem).2.integrable_inner (𝕜 := ℝ)
      hX_prog.expectedProcess.2
    have i2 := ((hbd.matVecMul hMemPT').2.integrable_inner (𝕜 := ℝ)
      hX_prog.expectedProcess.2).const_mul 2
    have i12 : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪matVecMul (PT_ext' (p.1 : ℝ)) (Xm p.1), Xm p.1⟫_ℝ +
        2 * ⟪matVecMul (PT_ext (p.1 : ℝ)) (expectedProcess P (meanFieldSDEDrift P c.A c.AHat
          (forwardStateInhomog P c u v) X) p.1), Xm p.1⟫_ℝ) ((timeMeasure T).prod P) :=
      i1.add i2
    simpa only [Function.uncurry, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      i12.integral_prod_left
  have hIto_Q_int_t : Integrable (fun t : ℝ≥0 ↦ (⟪matVecMul (PT_ext' (t : ℝ)) (Xm t), Xm t⟫_ℝ +
      2 * ⟪matVecMul (PT_ext (t : ℝ)) (expectedProcess P (meanFieldSDEDrift P c.A c.AHat
        (forwardStateInhomog P c u v) X) t), Xm t⟫_ℝ) +
      runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ)) (w.S2Tilde (t : ℝ))
        (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ)) (Xm t) (vm t) (um t))
      (timeMeasure T) := hIto_int_t.add hQ_int_t
  rw [hIto_t, ← integral_add hIto_int_t.integrableOn hQ_int_t.integrableOn,
    ← integral_add hIto_Q_int_t.integrableOn hPi_v_int_t.integrableOn]
  have hae_R11T := ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R11Tilde
  have hae_R22T := ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R22Tilde
  have hae_R2u := ae_timeMeasure_of_ae_Icc hR2g_up.ae_isUnit_and_inv_norm_le.1
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ae_timeMeasure_mem_Ioc T, hEb_ae, hae_R11T, hae_R22T, hae_R2u]
    with t _ hb h11 h22 huR ht
  have hgt : ¬ (t : ℝ) ≤ (t₁ : ℝ) := not_le.mpr (NNReal.coe_lt_coe.mpr ht.1)
  have hPT_symm : (PT_ext (t : ℝ)).IsSymm := by
    simp only [PT_ext, hgt, ↓reduceIte]
    exact hPT.2.1 (t : ℝ) ⟨NNReal.coe_le_coe.mpr ht.1.le, NNReal.coe_le_coe.mpr ht.2⟩
  have hPi_symm' : (PiMat (t : ℝ)).IsSymm :=
    hPi_symm (t : ℝ) ⟨NNReal.coe_le_coe.mpr ht.1.le, NNReal.coe_le_coe.mpr ht.2⟩
  have hR2_g_eq : R2_g (t : ℝ) = symmBlockMat (w.R11Tilde (t : ℝ) + PiMat (t : ℝ))
      (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ)) := by
    simp [R2_g, hgt, forwardRiccatiBlockR2_eq]
  have hR2_eq : forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)) =
      symmBlockMat (w.R11Tilde (t : ℝ) + PiMat (t : ℝ)) (w.R12Tilde (t : ℝ))
        (w.R22Tilde (t : ℝ)) :=
    forwardRiccatiBlockR2_eq w (t : ℝ) (PiMat (t : ℝ))
  have hL2_eq : forwardRiccatiColL2 c w (t : ℝ) (PT_ext (t : ℝ)) =
      colStackMat ((c.CTilde (t : ℝ))ᵀ * PT_ext (t : ℝ) + (w.S1Tilde (t : ℝ))ᵀ)
        ((c.BTilde (t : ℝ))ᵀ * PT_ext (t : ℝ) + (w.S2Tilde (t : ℝ))ᵀ) :=
    forwardRiccatiColL2_eq c w (t : ℝ) (PT_ext (t : ℝ))
  have hRicc0 : PT_ext' (t : ℝ) + PT_ext (t : ℝ) * c.ATilde (t : ℝ) +
        (c.ATilde (t : ℝ))ᵀ * PT_ext (t : ℝ) + w.QTilde (t : ℝ) -
        (colStackMat ((c.CTilde (t : ℝ))ᵀ * PT_ext (t : ℝ) + (w.S1Tilde (t : ℝ))ᵀ)
          ((c.BTilde (t : ℝ))ᵀ * PT_ext (t : ℝ) + (w.S2Tilde (t : ℝ))ᵀ))ᵀ *
          (symmBlockMat (w.R11Tilde (t : ℝ) + PiMat (t : ℝ)) (w.R12Tilde (t : ℝ))
            (w.R22Tilde (t : ℝ)))⁻¹ *
          colStackMat ((c.CTilde (t : ℝ))ᵀ * PT_ext (t : ℝ) + (w.S1Tilde (t : ℝ))ᵀ)
            ((c.BTilde (t : ℝ))ᵀ * PT_ext (t : ℝ) + (w.S2Tilde (t : ℝ))ᵀ) = 0 := by
    simp only [PT_ext', R2_g, hgt, ↓reduceIte, ← hL2_eq, ← forwardRiccatiBlockR2_eq]; abel
  have hsq := riccati_pointwise_square_completion hPT_symm h11 hPi_symm' h22
    (hR2_g_eq ▸ huR) hRicc0 (Xm t) (vm t) (um t)
  rw [← hR2_eq, ← hL2_eq] at hsq
  have hPT_val : PT_ext (t : ℝ) = PT_mat (t : ℝ) := by simp [PT_ext, hgt]
  dsimp only [Xm, vm, um] at hsq ⊢
  rw [hb, hPT_val]
  rw [hPT_val] at hsq
  linarith [hsq]

end SubintervalSquareCompletion

end Papers.arxiv_2412_20650

end
