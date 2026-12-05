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

public import Papers.arxiv_2412_20650.ForwardRiccatiBounds

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Instances.Matrix

/-!
# A Priori Norm Bound for the Mean Riccati Equation

Establishes `apriori_forwardRiccati2_of_isAssumptionA3` (`hapriori2`): a uniform operator-norm
bound for subinterval solutions of `\eqref{eq: Pi riccati2}` under Assumptions `A1`–`A3`,
completing the hypotheses of `exists_isForwardRiccatiSol_of_apriori` for Corollary 3.2
(`\label{coro: 2}`, `lines 509–535`) of Wencan Wang and Huanjun Zhang, *Indefinite linear
quadratic control of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- `Papers.arxiv_2412_20650.apriori_forwardRiccati2_of_isAssumptionA3`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Section 3.1,
  `Corollary 3.2` (`lines 509–535`).
- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section ForwardRiccatiApriori2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma exists_fundamentalMatrix_inv_bound {n : ℕ} (T : ℝ≥0)
    (F : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    ∃ C_inv ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ‖(fundamentalMatrix T F 0 t)⁻¹‖ ≤ C_inv := by
  let Φ := fundamentalMatrix T F 0
  have hcont : @Continuous (Icc (0 : ℝ) T) (Matrix (Fin n) (Fin n) ℝ) _ instTopologicalSpaceMatrix
      ((Icc (0 : ℝ) T).domRestrict Φ) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_fundamentalMatrix T F 0)
  have hinv_cont : ContinuousOn (fun t ↦ (Φ t)⁻¹) (Icc (0 : ℝ) T) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.matrix_inv hcont.continuousAt
        (((Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_fundamentalMatrix ⟨le_rfl, T.coe_nonneg⟩ t.2)).ne_zero))
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hinv_cont).isBounded.exists_norm_le
  exact ⟨max C 0, le_max_right _ _, fun t ht ↦
    (hC _ (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩

private lemma isForwardStateSol_zero (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} :
    IsForwardStateSol hSW.isFilteredPreBrownian T c 0 0 0 0 := by
  have := hSW.isProbabilityMeasure
  let hW := hSW.isFilteredPreBrownian
  have hz_ito := isVecItoProcessOn_zero (d := n) hW hSW.ae_continuous T
  have hz_prog : MemProgressiveL2 ℱ P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :=
    memProgressiveL2_zero ℱ P T
  have hdrift0 : meanFieldSDEDrift P c.A c.AHat
      (forwardStateInhomog P c (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) 0) 0 = 0 := by
    funext t ω; simp [meanFieldSDEDrift_apply, forwardStateInhomog_apply, expectedProcess_apply]
  have hdiff0 : meanFieldSDEDiff P (0 : ℝ → Matrix (Fin n) (Fin n) ℝ) 0 0 0 = 0 := by
    funext t ω; simp [meanFieldSDEDiff_apply]
  refine ⟨hz_ito.memContinuousL2 hSW.ae_continuous,
    hz_ito.congr (memAtTimeL2_zero ℱ P 0) .rfl ?_ ?_ ?_ ?_ hz_ito.isProgMeasurableOn
      hz_ito.ae_continuousOn fun _ _ ↦ .rfl⟩
  · rw [hdrift0]; exact hz_prog
  · rw [hdrift0]
  · rw [hdiff0]; exact hz_prog
  · rw [hdiff0]

private lemma ae_forwardStateX_eq_fundamentalMatrix_of_det (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c)
    (ξ₀ : EuclideanSpace ℝ (Fin n)) :
    let X₀ := forwardStateX hSW T c (fun _ ↦ ξ₀) 0 0
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X₀ t ω = matVecMul (fundamentalMatrix T c.ATilde 0 t) ξ₀ := by
  have := hSW.isProbabilityMeasure
  let hW := hSW.isFilteredPreBrownian
  let X₀ := forwardStateX hSW T c (fun _ ↦ ξ₀) 0 0
  have hX₀_sol := isForwardStateSol_forwardStateX hSW hc (memAtTimeL2_const ℱ P 0 ξ₀)
    (memProgressiveL2_zero ℱ P T) (memProgressiveL2_zero ℱ P T)
  let Xf : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ X₀ t ω - expectedProcess P X₀ t
  have hXp := hX₀_sol.1.memProgressiveL2
  have hXfp : MemProgressiveL2 ℱ P T Xf := hXp.sub hXp.expectedProcess
  have hEXf : ∀ t ≤ T, expectedProcess P Xf t = 0 := fun t ht ↦ by
    have hi := (hX₀_sol.1.memAtTimeL2 ht).2.integrable one_le_two
    rw [expectedProcess_apply]
    change ∫ ω, (X₀ t ω - expectedProcess P X₀ t) ∂P = 0
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      expectedProcess_apply, sub_self]
  have hEX_ito := isVecItoProcessOn_expectedProcess hSW.ae_continuous hX₀_sol.2
  have hXf_ito := hX₀_sol.2.sub hSW.ae_continuous hEX_ito
  have hXf0_ae : ((fun _ : Ω ↦ ξ₀) - fun _ : Ω ↦ ∫ _ : Ω, ξ₀ ∂P) =ᵐ[P] 0 :=
    .of_forall fun _ ↦ by simp [integral_const, probReal_univ]
  have hdrift : MemProgressiveL2 ℱ P T
      (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c 0 0) Xf) := by
    have heq : meanFieldSDEDrift P c.A c.AHat
        (forwardStateInhomog P c (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) 0) Xf =
        fun (t : ℝ≥0) ω ↦ matVecMul (c.A (t : ℝ)) (Xf t ω) +
          matVecMul (c.AHat (t : ℝ)) (expectedProcess P Xf t) := by
      funext t ω; simp [meanFieldSDEDrift_apply, forwardStateInhomog_apply, expectedProcess_apply]
    rw [heq]
    exact (hXfp.matVecMul hc.1).add (hXfp.expectedProcess.matVecMul hc.2.1)
  have hdiff :
      MemProgressiveL2 ℱ P T (meanFieldSDEDiff P (0 : ℝ → Matrix (Fin n) (Fin n) ℝ) 0 0 Xf) := by
    have heq : meanFieldSDEDiff P (0 : ℝ → Matrix (Fin n) (Fin n) ℝ) 0 0 Xf = 0 := by
      funext t ω; simp [meanFieldSDEDiff_apply]
    rw [heq]; exact memProgressiveL2_zero ℱ P T
  have hXf_sol : IsForwardStateSol hW T c 0 0 0 Xf := by
    have hmem_c := hXf_ito.memContinuousL2 hSW.ae_continuous
    refine ⟨hmem_c, hXf_ito.congr (memAtTimeL2_zero ℱ P 0) hXf0_ae hdrift ?_ hdiff ?_
      hmem_c.1 hmem_c.2.1 fun _ _ ↦ .rfl⟩
    · have hEb := (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
        (expectedProcess_forwardSDEDrift_ae (c := c) hXp (memProgressiveL2_zero ℱ P T)
          (memProgressiveL2_zero ℱ P T))
      filter_upwards [ae_prod_le_of_timeMeasure P T, hEb] with p ht hEb_p
      rcases p with ⟨t, ω⟩; dsimp only [Function.uncurry] at ht hEb_p ⊢
      dsimp only [Pi.sub_apply]
      rw [hEb_p, meanFieldSDEDrift_apply, meanFieldSDEDrift_apply, forwardStateInhomog_apply,
        hEXf t ht]
      simp only [expectedProcess_apply, integral_zero, Pi.zero_apply, matVecMul_zero, add_zero,
        MeanFieldCoeffs.ATilde_apply, add_matVecMul, matVecMul_sub, Xf]
      abel
    · refine .of_forall fun p ↦ ?_
      simp only [Function.uncurry, Pi.sub_apply]
      simp [meanFieldSDEDiff_apply]
  have hXf_zero := hXf_sol.ae_eq_on_Icc hSW.ae_continuous hc (isForwardStateSol_zero hSW)
  have hEX_eq := expectedProcess_eq_fundamentalMatrix_of_zero_left hSW.ae_continuous le_rfl hc
    (by simp : ∫ _ : Ω, ξ₀ ∂P = ξ₀) (memProgressiveL2_zero ℱ P T)
    (fun _ _ ↦ ⟨by simp [expectedProcess_apply], by simp [expectedProcess_apply]⟩) hX₀_sol
  filter_upwards [hXf_zero] with ω hω t ht
  have h0 : X₀ t ω - expectedProcess P X₀ t = 0 := hω t ht
  dsimp only [X₀] at h0
  rw [sub_eq_zero.mp h0, hEX_eq t ht.2]

private lemma integral_matVecMul_fluct_eq_zero' [IsProbabilityMeasure P] {k l : ℕ}
    (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)} (hf : MemLp f 2 P) :
    ∫ ω, matVecMul M (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
  have hi := hf.integrable one_le_two
  have his : Integrable (fun ω ↦ f ω - ∫ ω', f ω' ∂P) P := hi.sub (integrable_const _)
  have h0 : ∫ ω, (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  simpa only [matVecCLM_apply, h0, map_zero] using (matVecCLM M).integral_comp_comm his

/-- **A priori uniform operator-norm bound** (`hapriori2`) for any subinterval solution
`IsForwardRiccati2SolOn t₁ T` of `\eqref{eq: Pi riccati2}` under Assumptions `A1`–`A3`, completing
the hypotheses of `exists_isForwardRiccatiSol_of_apriori` (`Corollary 3.2`, `lines 509–535`). -/
theorem apriori_forwardRiccati2_of_isAssumptionA3 (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (ha3 : IsAssumptionA3 hSW T c w) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ MTilde₀ ≥ 0,
      ∀ PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ, IsForwardRiccati1Sol T c w lam PiMat →
        ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ PTilde : ℝ → Matrix (Fin n) (Fin n) ℝ,
          IsForwardRiccati2SolOn t₁ T c w lam PiMat PTilde → ‖PTilde t₁‖ ≤ MTilde₀ := by
  have := hSW.isProbabilityMeasure
  let hW := hSW.isFilteredPreBrownian
  obtain ⟨ρ₁, hρ₁, lam₀, hlam₀, hconv_gen⟩ :=
    exists_forward_uniformConvex_general_init_of_isAssumptionA3 hSW hc hw ha3
  obtain ⟨C_inv, hCinv, hΦinv_bd⟩ := exists_fundamentalMatrix_inv_bound T c.ATilde
  let Φ := fundamentalMatrix T c.ATilde 0
  obtain ⟨C_Φ0, hCΦ0⟩ :=
    (isCompact_Icc.image_of_continuousOn
      (continuousOn_fundamentalMatrix T c.ATilde 0)).isBounded.exists_norm_le
  let C_Φ : ℝ := max C_Φ0 0
  have hCΦ : 0 ≤ C_Φ := le_max_right _ _
  have hΦ_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖Φ t‖ ≤ C_Φ := fun t ht ↦
    (hCΦ0 _ (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  obtain ⟨cQT, hcQT, hQTe⟩ := hw.memDetLinfty_QTilde.exists_ae_norm_le
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam₀.trans_le hlam
  obtain ⟨C_ξ, hCξ, hgen_bd⟩ := hconv_gen lam hlam
  let K_hi : ℝ := (lam + (T : ℝ) * cQT) * (C_Φ * C_inv) ^ 2
  let K_lo : ℝ := 2 * C_ξ * C_inv ^ 2 + (T : ℝ) * cQT * (C_Φ * C_inv) ^ 2
  let MTilde₀ : ℝ := (n : ℝ) * max K_hi K_lo
  refine ⟨MTilde₀, by positivity, fun PiMat hPi t₁ ht₁ PTilde hPT ↦ ?_⟩
  let t₁NN : ℝ≥0 := t₁.toNNReal
  have ht₁_eq : (t₁NN : ℝ) = t₁ := Real.coe_toNNReal t₁ ht₁.1
  have ht₁NN_le : t₁NN ≤ T := NNReal.coe_le_coe.mp (ht₁_eq ▸ ht₁.2)
  have hPT' : IsForwardRiccati2SolOn (t₁NN : ℝ) T c w lam PiMat PTilde := by rwa [ht₁_eq]
  have hPi_symm_sub : ∀ t ∈ Icc (t₁NN : ℝ) T, (PiMat t).IsSymm := fun t ht ↦
    hPi.2.1 t ⟨t₁NN.coe_nonneg.trans ht.1, ht.2⟩
  have hPi_sub_on : IsForwardRiccati1SolOn 0 T c w lam PiMat :=
    (isForwardRiccati1SolOn_zero_iff T c w lam PiMat).mpr hPi
  have hPi_sub_t₁ : IsForwardRiccati1SolOn (t₁NN : ℝ) T c w lam PiMat :=
    hPi_sub_on.mono_left t₁NN.coe_nonneg (NNReal.coe_le_coe.mpr ht₁NN_le)
  have hPT_symm : (PTilde t₁).IsSymm := hPT.2.1 t₁ ⟨le_rfl, ht₁.2⟩
  refine norm_le_of_isSymm_inner_le hPT_symm (by positivity) fun vdir ↦ ?_
  let ξ₀ : EuclideanSpace ℝ (Fin n) := matVecMul (Φ t₁)⁻¹ vdir
  let ξ : Ω → EuclideanSpace ℝ (Fin n) := fun _ ↦ ξ₀
  have hξ : MemAtTimeL2 ℱ P 0 ξ := memAtTimeL2_const ℱ P 0 ξ₀
  have hξ₀_norm : ‖ξ₀‖ ≤ C_inv * ‖vdir‖ :=
    (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right (hΦinv_bd t₁ ht₁) (norm_nonneg _))
  have hΦξ : matVecMul (Φ t₁) ξ₀ = vdir := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_fundamentalMatrix (F := c.ATilde) ⟨le_rfl, T.coe_nonneg⟩ ht₁)
    rw [matVecMul_matVecMul, Matrix.mul_nonsing_inv _ hdet, one_matVecMul]
  have hΦξ_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖matVecMul (Φ t) ξ₀‖ ≤ C_Φ * C_inv * ‖vdir‖ := fun t ht ↦
    (norm_matVecMul_le _ _).trans ((mul_le_mul (hΦ_bd t ht) hξ₀_norm (norm_nonneg _) hCΦ).trans_eq
      (by ring))
  have hhi : ⟪matVecMul (PTilde t₁) vdir, vdir⟫_ℝ ≤ K_hi * ‖vdir‖ ^ 2 := by
    let X₀ := forwardStateX hSW T c ξ 0 0
    have hu₀ : MemProgressiveL2 ℱ P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :=
      memProgressiveL2_zero ℱ P T
    have hv₀ : MemProgressiveL2 ℱ P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :=
      memProgressiveL2_zero ℱ P T
    have hX₀_sol := isForwardStateSol_forwardStateX hSW hc hξ hu₀ hv₀
    have hEX₀ : ∀ t ≤ T, expectedProcess P X₀ t = matVecMul (Φ t) ξ₀ :=
      expectedProcess_eq_fundamentalMatrix_of_zero_left hSW.ae_continuous le_rfl hc
        (by simp [ξ]) hu₀ (fun _ _ ↦ ⟨by simp [expectedProcess_apply],
          by simp [expectedProcess_apply]⟩) hX₀_sol
    have hmsq := mean_square_completion_Ioc hSW.ae_continuous ht₁NN_le hc hw hPi.memDetLinfty
      hPi_symm_sub hPT' hu₀ hv₀ hX₀_sol
    dsimp only at hmsq
    have hRHS_nn : 0 ≤ ∫ t in Ioc t₁NN T,
        ⟪matVecMul (forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))
            (stackVec (expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) t)
                (expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) t) +
              matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
                forwardRiccatiColL2 c w (t : ℝ) (PTilde (t : ℝ))) (expectedProcess P X₀ t)),
          stackVec (expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) t)
              (expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) t) +
            matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
              forwardRiccatiColL2 c w (t : ℝ) (PTilde (t : ℝ))) (expectedProcess P X₀ t)⟫_ℝ
          ∂(timeMeasure T) := by
      obtain ⟨_, α₂, hα₂, hq₂⟩ := hPT'.2.2.2.1
      refine setIntegral_nonneg_ae measurableSet_Ioc ?_
      filter_upwards [ae_mem_Ioc_of_ae_restrict_Icc hq₂] with t hqt htIoc
      exact (mul_nonneg hα₂.le (sq_nonneg _)).trans (hqt htIoc _)
    have hPi0 : ∫ t in Ioc t₁NN T,
        ⟪matVecMul (PiMat (t : ℝ)) (expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) t),
          expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) t⟫_ℝ ∂(timeMeasure T) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ by simp [expectedProcess_apply]
    have hX_t₁ : expectedProcess P X₀ t₁NN = vdir := by
      rw [hEX₀ t₁NN ht₁NN_le, ht₁_eq, hΦξ]
    rw [ht₁_eq, hX_t₁, hPi0, add_zero] at hmsq
    have hT_le : lam * ‖expectedProcess P X₀ T‖ ^ 2 ≤ lam * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 := by
      rw [hEX₀ T le_rfl]
      have hn : ‖matVecMul (Φ T) ξ₀‖ ≤ C_Φ * C_inv * ‖vdir‖ :=
        hΦξ_bd (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hn 2
      rw [mul_pow] at hsq_le
      exact (mul_le_mul_of_nonneg_left hsq_le hlam_pos.le).trans_eq (by ring)
    have hQ_le : ∫ t in Ioc t₁NN T, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
          (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
          (expectedProcess P X₀ t)
          (expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) t)
          (expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) t) ∂(timeMeasure T) ≤
        (T : ℝ) * cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 := by
      have hQ_int : Integrable (fun t : ℝ≥0 ↦ runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
          (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
          (expectedProcess P X₀ t) 0 0) (timeMeasure T) := by
        have hp := (hX₀_sol.1.memProgressiveL2.expectedProcess.matVecMul
          hw.memDetLinfty_QTilde).2.integrable_inner (𝕜 := ℝ)
            hX₀_sol.1.memProgressiveL2.expectedProcess.2
        have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ runningQuadForm (w.QTilde (p.1 : ℝ))
            (w.S1Tilde (p.1 : ℝ)) (w.S2Tilde (p.1 : ℝ)) (w.R11Tilde (p.1 : ℝ))
            (w.R12Tilde (p.1 : ℝ)) (w.R22Tilde (p.1 : ℝ)) (expectedProcess P X₀ p.1) 0 0)
            ((timeMeasure T).prod P) :=
          hp.congr (.of_forall fun p ↦ by
            dsimp only [Function.uncurry, X₀]
            simp [runningQuadForm_def, MeanFieldWeights.QTilde_apply])
        simpa only [Function.uncurry, integral_const, probReal_univ, smul_eq_mul, one_mul] using
          h1.integral_prod_left
      have h0_eq : (fun t : ℝ≥0 ↦ runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
            (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
            (expectedProcess P X₀ t)
            (expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) t)
            (expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) t)) =
          fun t : ℝ≥0 ↦ runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
            (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
            (expectedProcess P X₀ t) 0 0 := by
        funext t; simp [expectedProcess_apply]
      rw [h0_eq]
      have hIoc_le : ∫ t in Ioc t₁NN T, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
            (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
            (expectedProcess P X₀ t) 0 0 ∂(timeMeasure T) ≤
          ∫ _ in Ioc t₁NN T, cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 ∂(timeMeasure T) := by
        refine setIntegral_mono_ae_restrict hQ_int.integrableOn integrableOn_const ?_
        have hmem : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T).restrict (Ioc t₁NN T), t ∈ Ioc t₁NN T :=
          ae_restrict_mem measurableSet_Ioc
        have haeQ : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T).restrict (Ioc t₁NN T),
            ‖w.QTilde (t : ℝ)‖ ≤ cQT :=
          (ae_timeMeasure_of_ae_Icc hQTe).filter_mono (ae_mono Measure.restrict_le_self)
        filter_upwards [hmem, haeQ] with t ht hQt
        simp only [runningQuadForm_def, matVecMul_zero, inner_zero_left, inner_zero_right, mul_zero,
          add_zero]
        rw [hEX₀ t ht.2]
        have hn := hΦξ_bd (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩
        have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hn 2
        rw [mul_pow] at hsq_le
        refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right ((norm_matVecMul_le _ _).trans
            (mul_le_mul_of_nonneg_right hQt (norm_nonneg _))) (norm_nonneg _)).trans ?_))
        rw [mul_assoc, ← sq]
        exact (mul_le_mul_of_nonneg_left hsq_le hcQT).trans_eq (by ring)
      have hconst_le : ∫ _ in Ioc t₁NN T, cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 ∂(timeMeasure T) ≤
          (T : ℝ) * cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 := by
        have hm_le : (timeMeasure T) (Ioc t₁NN T) ≤ (timeMeasure T) (Ioc 0 T) :=
          measure_mono (Ioc_subset_Ioc_left bot_le)
        have hmT : (timeMeasure T) (Ioc 0 T) = ENNReal.ofReal (T : ℝ) := by
          have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Ioc 0 T := by
            ext t; simp [NNReal.coe_le_coe]
          rw [← hpre, ← Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Ioc,
            map_coe_timeMeasure T, Measure.restrict_apply measurableSet_Ioc, inter_self,
            Real.volume_Ioc, sub_zero]
        have hm_real : (timeMeasure T).real (Ioc t₁NN T) ≤ (T : ℝ) := by
          rw [Measure.real_def]
          exact (ENNReal.toReal_mono (hmT ▸ ENNReal.ofReal_lt_top).ne hm_le).trans_eq
            (by rw [hmT, ENNReal.toReal_ofReal T.coe_nonneg])
        rw [integral_const, Measure.real_def, Measure.restrict_apply .univ, univ_inter, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (by simpa only [Measure.real_def] using hm_real)
          (by positivity)).trans_eq (by ring)
      exact hIoc_le.trans hconst_le
    dsimp only [K_hi]
    linarith
  have hlo : -K_lo * ‖vdir‖ ^ 2 ≤ ⟪matVecMul (PTilde t₁) vdir, vdir⟫_ℝ := by
    obtain ⟨hKv, hKu⟩ := memDetLinfty_riccati1Gain le_rfl T.coe_nonneg hc hw hPi_sub_on
    obtain ⟨hK₂v, hK₂u⟩ :=
      memDetLinfty_riccati2Gain t₁NN.coe_nonneg (NNReal.coe_le_coe.mpr ht₁NN_le) hc hw
        hPi.memDetLinfty hPT'
    let K₁u := riccati1GainU 0 c w PiMat; let K₁v := riccati1GainV 0 c w PiMat
    let K₂u := riccati2GainU (t₁NN : ℝ) c w PiMat PTilde
    let K₂v := riccati2GainV (t₁NN : ℝ) c w PiMat PTilde
    obtain ⟨u_cl, v_cl, X_cl, hu_cl, hv_cl, hXcl_sol, hcl_left, hcl_right⟩ :=
      exists_closedLoop_forwardStateSolOn hSW ht₁NN_le hc hξ (memProgressiveL2_zero ℱ P T)
        (memProgressiveL2_zero ℱ P T) hKu hK₂u hKv hK₂v
    have hXcl_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X_cl t ω = forwardStateX hSW T c ξ u_cl v_cl t ω :=
      hXcl_sol.ae_eq_on_Icc hSW.ae_continuous hc
        (isForwardStateSol_forwardStateX hSW hc hξ hu_cl hv_cl)
    have hEu_cl : ∀ t ≤ T, expectedProcess P u_cl t =
        if t ≤ t₁NN then 0 else matVecMul (K₂u t) (expectedProcess P X_cl t) := fun t ht ↦ by
      by_cases htt₁ : t ≤ t₁NN
      · simp only [htt₁, ↓reduceIte, expectedProcess_apply]
        rw [integral_congr_ae (.of_forall fun ω ↦ (hcl_left t htt₁ ω).1)]; simp
      · have hgt : t₁NN < t := not_le.mp htt₁
        have hXt := (hXcl_sol.1.memAtTimeL2 ht).2
        have his : Integrable (fun ω ↦ X_cl t ω - ∫ ω', X_cl t ω' ∂P) P :=
          (hXt.integrable one_le_two).sub (integrable_const _)
        have i1 : Integrable (fun ω ↦ matVecMul (K₁u t) (X_cl t ω - ∫ ω', X_cl t ω' ∂P)) P := by
          simpa only [matVecCLM_apply] using (matVecCLM (K₁u t)).integrable_comp his
        simp only [htt₁, ↓reduceIte, expectedProcess_apply]
        rw [integral_congr_ae (.of_forall fun ω ↦ (hcl_right t hgt ω).1)]
        simp only [expectedProcess_apply]
        rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul,
          integral_matVecMul_fluct_eq_zero' (K₁u t) hXt, zero_add]
    have hEv_cl : ∀ t ≤ T, expectedProcess P v_cl t =
        if t ≤ t₁NN then 0 else matVecMul (K₂v t) (expectedProcess P X_cl t) := fun t ht ↦ by
      by_cases htt₁ : t ≤ t₁NN
      · simp only [htt₁, ↓reduceIte, expectedProcess_apply]
        rw [integral_congr_ae (.of_forall fun ω ↦ (hcl_left t htt₁ ω).2)]; simp
      · have hgt : t₁NN < t := not_le.mp htt₁
        have hXt := (hXcl_sol.1.memAtTimeL2 ht).2
        have his : Integrable (fun ω ↦ X_cl t ω - ∫ ω', X_cl t ω' ∂P) P :=
          (hXt.integrable one_le_two).sub (integrable_const _)
        have i1 : Integrable (fun ω ↦ matVecMul (K₁v t) (X_cl t ω - ∫ ω', X_cl t ω' ∂P)) P := by
          simpa only [matVecCLM_apply] using (matVecCLM (K₁v t)).integrable_comp his
        simp only [htt₁, ↓reduceIte, expectedProcess_apply]
        rw [integral_congr_ae (.of_forall fun ω ↦ (hcl_right t hgt ω).2)]
        simp only [expectedProcess_apply]
        rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul,
          integral_matVecMul_fluct_eq_zero' (K₁v t) hXt, zero_add]
    have hEX_left : ∀ t ≤ t₁NN, expectedProcess P X_cl t = matVecMul (Φ t) ξ₀ :=
      expectedProcess_eq_fundamentalMatrix_of_zero_left hSW.ae_continuous ht₁NN_le hc
        (by simp [ξ]) hu_cl (fun t ht ↦
          ⟨by rw [hEu_cl t (ht.trans ht₁NN_le)]; simp [ht],
           by rw [hEv_cl t (ht.trans ht₁NN_le)]; simp [ht]⟩)
        hXcl_sol
    have hEX_t₁ : expectedProcess P X_cl t₁NN = vdir := by
      rw [hEX_left t₁NN le_rfl, ht₁_eq, hΦξ]
    have hX₀_sol := isForwardStateSol_forwardStateX hSW hc hξ
      (memProgressiveL2_zero ℱ P T) (memProgressiveL2_zero ℱ P T)
    have hXcl_left_eq := hXcl_sol.ae_eq_on_Icc_of_eq_left hSW.ae_continuous ht₁NN_le hc
      hu_cl hv_cl hX₀_sol hcl_left
    have hX_det_left : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 t₁NN, X_cl t ω = matVecMul (Φ t) ξ₀ := by
      filter_upwards [hXcl_left_eq, ae_forwardStateX_eq_fundamentalMatrix_of_det hSW hc ξ₀]
        with ω h1 h2 t ht
      exact (h1 t ht).trans (h2 t ⟨ht.1, ht.2.trans ht₁NN_le⟩)
    have hsplit := forwardCostOfTriple_eq_fluct_add_mean hw lam
      (hXcl_sol.1.memAtTimeL2 bot_le) (hXcl_sol.1.memAtTimeL2 le_rfl)
      hXcl_sol.1.memProgressiveL2 hv_cl hu_cl
    rw [forwardCostOfTriple_congr_on_Icc hXcl_eq .rfl .rfl, ← forwardCostFunctional_def] at hsplit
    have hfl_int : Integrable (fun p : ℝ≥0 × Ω ↦
        runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
          (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
          (X_cl p.1 p.2 - expectedProcess P X_cl p.1)
          (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
          (u_cl p.1 p.2 - expectedProcess P u_cl p.1)) ((timeMeasure T).prod P) := by
      have hXf := hXcl_sol.1.memProgressiveL2.sub hXcl_sol.1.memProgressiveL2.expectedProcess
      have hvf := hv_cl.sub hv_cl.expectedProcess
      have huf := hu_cl.sub hu_cl.expectedProcess
      have iQ := (hXf.matVecMul hw.memDetLinfty_Q).2.integrable_inner (𝕜 := ℝ) hXf.2
      have iS1 := ((hvf.matVecMul hw.memDetLinfty_S1).2.integrable_inner (𝕜 := ℝ) hXf.2).const_mul 2
      have iS2 := ((huf.matVecMul hw.memDetLinfty_S2).2.integrable_inner (𝕜 := ℝ) hXf.2).const_mul 2
      have iR11 := (hvf.matVecMul hw.memDetLinfty_R11).2.integrable_inner (𝕜 := ℝ) hvf.2
      have iR12 :=
        ((huf.matVecMul hw.memDetLinfty_R12).2.integrable_inner (𝕜 := ℝ) hvf.2).const_mul 2
      have iR22 := (huf.matVecMul hw.memDetLinfty_R22).2.integrable_inner (𝕜 := ℝ) huf.2
      exact ((((iQ.add iS1).add iS2).add iR11).add iR12).add iR22 |>.congr
        (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
    have hfl_split := integral_prod_timeMeasure_eq_add_Ioc ht₁NN_le hfl_int
    have hfl_left0 : ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
          (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
          (X_cl p.1 p.2 - expectedProcess P X_cl p.1)
          (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
          (u_cl p.1 p.2 - expectedProcess P u_cl p.1) ∂((timeMeasure t₁NN).prod P) = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hω1 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t₁NN).prod P),
          ∀ t ∈ Icc 0 t₁NN, X_cl t p.2 = matVecMul (Φ t) ξ₀ :=
        Measure.quasiMeasurePreserving_snd.ae hX_det_left
      filter_upwards [ae_prod_le_of_timeMeasure P t₁NN, hω1] with p hp hω
      have hpT : p.1 ≤ T := hp.trans ht₁NN_le
      rw [hω p.1 ⟨bot_le, hp⟩, hEX_left p.1 hp, (hcl_left p.1 hp p.2).1,
        (hcl_left p.1 hp p.2).2, hEu_cl p.1 hpT, hEv_cl p.1 hpT]
      simp [hp, runningQuadForm_def]
    have hsq1 := fluct_square_completion_Ioc hSW.ae_continuous ht₁NN_le hc hw hPi_sub_t₁ hu_cl
      hv_cl hXcl_sol
    dsimp only at hsq1
    have hfl_t₁0 : ∫ ω, ⟪matVecMul (PiMat (t₁NN : ℝ)) (X_cl t₁NN ω - expectedProcess P X_cl t₁NN),
        X_cl t₁NN ω - expectedProcess P X_cl t₁NN⟫_ℝ ∂P = 0 := by
      refine integral_eq_zero_of_ae (hX_det_left.mono fun ω hω ↦ ?_)
      dsimp only
      rw [hω t₁NN ⟨bot_le, le_rfl⟩, hEX_left t₁NN le_rfl, sub_self, matVecMul_zero,
        inner_zero_left, Pi.zero_apply]
    have hfl_rhs0 : ∫ p in Ioc t₁NN T ×ˢ univ,
        ⟪matVecMul (forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
            (stackVec (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
                (u_cl p.1 p.2 - expectedProcess P u_cl p.1) +
              matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))⁻¹ *
                forwardRiccatiColL1 c w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
                (X_cl p.1 p.2 - expectedProcess P X_cl p.1)),
          stackVec (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
              (u_cl p.1 p.2 - expectedProcess P u_cl p.1) +
            matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))⁻¹ *
              forwardRiccatiColL1 c w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
              (X_cl p.1 p.2 - expectedProcess P X_cl p.1)⟫_ℝ ∂((timeMeasure T).prod P) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      have hgt : t₁NN < p.1 := hp.1.1
      have hnot : ¬ p.1 ≤ t₁NN := not_le.mpr hgt
      have h0lt : (0 : ℝ) < (p.1 : ℝ) := (t₁NN.coe_nonneg).trans_lt (NNReal.coe_lt_coe.mpr hgt)
      have hv_sub : v_cl p.1 p.2 - expectedProcess P v_cl p.1 =
          matVecMul (K₁v (p.1 : ℝ)) (X_cl p.1 p.2 - expectedProcess P X_cl p.1) := by
        rw [(hcl_right p.1 hgt p.2).2, hEv_cl p.1 hp.1.2]
        dsimp only [K₁v, K₂v]
        simp only [hnot, ↓reduceIte, matVecMul_sub, expectedProcess_apply]
        abel
      have hu_sub : u_cl p.1 p.2 - expectedProcess P u_cl p.1 =
          matVecMul (K₁u (p.1 : ℝ)) (X_cl p.1 p.2 - expectedProcess P X_cl p.1) := by
        rw [(hcl_right p.1 hgt p.2).1, hEu_cl p.1 hp.1.2]
        dsimp only [K₁u, K₂u]
        simp only [hnot, ↓reduceIte, matVecMul_sub, expectedProcess_apply]
        abel
      rw [hv_sub, hu_sub]
      dsimp only [K₁v, K₁u]
      rw [stackVec_riccati1Gain_add_eq_zero h0lt c w PiMat
        (X_cl p.1 p.2 - expectedProcess P X_cl p.1), matVecMul_zero, inner_zero_left]
    have hm_int : Integrable (fun t : ℝ≥0 ↦ runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
        (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
        (expectedProcess P X_cl t) (expectedProcess P v_cl t) (expectedProcess P u_cl t))
        (timeMeasure T) := by
      have hXp := hXcl_sol.1.memProgressiveL2
      have iQ := (hXp.expectedProcess.matVecMul hw.memDetLinfty_QTilde).2.integrable_inner
        (𝕜 := ℝ) hXp.expectedProcess.2
      have iS1 := ((hv_cl.expectedProcess.matVecMul hw.memDetLinfty_S1Tilde).2.integrable_inner
        (𝕜 := ℝ) hXp.expectedProcess.2).const_mul 2
      have iS2 := ((hu_cl.expectedProcess.matVecMul hw.memDetLinfty_S2Tilde).2.integrable_inner
        (𝕜 := ℝ) hXp.expectedProcess.2).const_mul 2
      have iR11 := (hv_cl.expectedProcess.matVecMul hw.memDetLinfty_R11Tilde).2.integrable_inner
        (𝕜 := ℝ) hv_cl.expectedProcess.2
      have iR12 := ((hu_cl.expectedProcess.matVecMul hw.memDetLinfty_R12Tilde).2.integrable_inner
        (𝕜 := ℝ) hv_cl.expectedProcess.2).const_mul 2
      have iR22 := (hu_cl.expectedProcess.matVecMul hw.memDetLinfty_R22Tilde).2.integrable_inner
        (𝕜 := ℝ) hu_cl.expectedProcess.2
      have hp := ((((iQ.add iS1).add iS2).add iR11).add iR12).add iR22 |>.congr
        (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
      simpa only [Function.uncurry, integral_const, probReal_univ, smul_eq_mul, one_mul] using
        hp.integral_prod_left
    have hm_split := integral_timeMeasure_eq_add_Ioc ht₁NN_le hm_int
    have hmsq := mean_square_completion_Ioc hSW.ae_continuous ht₁NN_le hc hw hPi.memDetLinfty
      hPi_symm_sub hPT' hu_cl hv_cl hXcl_sol
    dsimp only at hmsq
    have hm_rhs0 : ∫ t in Ioc t₁NN T,
        ⟪matVecMul (forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))
            (stackVec (expectedProcess P v_cl t) (expectedProcess P u_cl t) +
              matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
                forwardRiccatiColL2 c w (t : ℝ) (PTilde (t : ℝ))) (expectedProcess P X_cl t)),
          stackVec (expectedProcess P v_cl t) (expectedProcess P u_cl t) +
            matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
              forwardRiccatiColL2 c w (t : ℝ) (PTilde (t : ℝ))) (expectedProcess P X_cl t)⟫_ℝ
          ∂(timeMeasure T) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hnot : ¬ t ≤ t₁NN := not_le.mpr ht.1
      have ht_coe : (t₁NN : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr ht.1
      rw [hEv_cl t ht.2, hEu_cl t ht.2]
      simp only [hnot, ↓reduceIte]
      dsimp only [K₂v, K₂u]
      rw [stackVec_riccati2Gain_add_eq_zero ht_coe c w PiMat PTilde (expectedProcess P X_cl t),
        matVecMul_zero, inner_zero_left]
    have hm_left_le : ∫ t, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
          (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
          (expectedProcess P X_cl t) (expectedProcess P v_cl t) (expectedProcess P u_cl t)
          ∂(timeMeasure t₁NN) ≤
        (T : ℝ) * cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 := by
      have hm_le : timeMeasure t₁NN ≤ timeMeasure T := by
        rw [← timeMeasure_restrict_Iic_of_le ht₁NN_le]; exact Measure.restrict_le_self
      have h_int_t1 := hm_int.mono_measure hm_le
      have hm_bd : ∫ t, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
            (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
            (expectedProcess P X_cl t) (expectedProcess P v_cl t) (expectedProcess P u_cl t)
            ∂(timeMeasure t₁NN) ≤
          ∫ _ : ℝ≥0, cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 ∂(timeMeasure t₁NN) := by
        have hconst_int : Integrable (fun _ : ℝ≥0 ↦ cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2)
            (timeMeasure t₁NN) := integrable_const _
        refine integral_mono_ae h_int_t1 hconst_int ?_
        have haeQ := (ae_timeMeasure_of_ae_Icc hQTe).filter_mono (ae_mono hm_le)
        filter_upwards [ae_timeMeasure_mem_Ioc t₁NN, haeQ] with t ht hQt
        have htT : t ≤ T := ht.2.trans ht₁NN_le
        rw [hEu_cl t htT, hEv_cl t htT, hEX_left t ht.2, runningQuadForm_def]
        simp only [ht.2, ↓reduceIte, matVecMul_zero, inner_zero_left, inner_zero_right, mul_zero,
          add_zero]
        have hn := hΦξ_bd (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr htT⟩
        have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hn 2
        rw [mul_pow] at hsq_le
        refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right ((norm_matVecMul_le _ _).trans
            (mul_le_mul_of_nonneg_right hQt (norm_nonneg _))) (norm_nonneg _)).trans ?_))
        rw [mul_assoc, ← sq]
        exact (mul_le_mul_of_nonneg_left hsq_le hcQT).trans_eq (by ring)
      have hconst_t1 : ∫ _ : ℝ≥0, cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 ∂(timeMeasure t₁NN) ≤
          (T : ℝ) * cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 := by
        have hc_int : Integrable (fun _ : ℝ≥0 ↦ cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2)
            (timeMeasure t₁NN) := integrable_const _
        have hsp := integral_timeMeasure_eq_add_Ioc (bot_le : (0 : ℝ≥0) ≤ t₁NN) hc_int
        rw [show (⊥ : ℝ≥0) = 0 from rfl, timeMeasure_zero, integral_zero_measure, zero_add,
          setIntegral_timeMeasure_Ioc_coe le_rfl aestronglyMeasurable_const,
          setIntegral_const, Measure.real_def, Real.volume_Ioc, NNReal.coe_zero, sub_zero,
          ENNReal.toReal_ofReal t₁NN.coe_nonneg, smul_eq_mul] at hsp
        rw [hsp, ht₁_eq]
        exact (mul_le_mul_of_nonneg_right ht₁.2
          (show 0 ≤ cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 by positivity)).trans_eq (by ring)
      exact hm_bd.trans hconst_t1
    rw [hfl_t₁0, sub_zero, hfl_rhs0, zero_add] at hsq1
    rw [ht₁_eq, hEX_t₁, hm_rhs0] at hmsq
    have hgen := hgen_bd ξ hξ u_cl v_cl hu_cl hv_cl
    have hen_nn : 0 ≤ ρ₁ * (expectedTimeEnergy P T u_cl + expectedTimeEnergy P T v_cl) :=
      mul_nonneg hρ₁.le (add_nonneg (expectedTimeEnergy_nonneg P T u_cl)
        (expectedTimeEnergy_nonneg P T v_cl))
    have hξ_int : ∫ ω, ‖ξ ω‖ ^ 2 ∂P ≤ C_inv ^ 2 * ‖vdir‖ ^ 2 := by
      dsimp only [ξ]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hξ₀_norm 2
      rwa [mul_pow] at hsq
    have hlow_2 : -2 * C_ξ * C_inv ^ 2 * ‖vdir‖ ^ 2 ≤
        2 * forwardCostFunctional hSW T c w lam ξ u_cl v_cl := by
      have h1 : -C_ξ * (C_inv ^ 2 * ‖vdir‖ ^ 2) ≤ -C_ξ * ∫ ω, ‖ξ ω‖ ^ 2 ∂P := by
        nlinarith
      linarith
    have hKlo_eq : -K_lo * ‖vdir‖ ^ 2 =
        -2 * C_ξ * C_inv ^ 2 * ‖vdir‖ ^ 2 - (T : ℝ) * cQT * (C_Φ * C_inv) ^ 2 * ‖vdir‖ ^ 2 := by
      dsimp only [K_lo]; ring
    rw [hKlo_eq]; linarith
  rw [abs_le]
  have hKlo : -(max K_hi K_lo * ‖vdir‖ ^ 2) ≤ -K_lo * ‖vdir‖ ^ 2 := by
    nlinarith [le_max_right K_hi K_lo, sq_nonneg ‖vdir‖]
  exact ⟨hKlo.trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (le_max_left K_hi K_lo) (sq_nonneg _))⟩

end ForwardRiccatiApriori2

end Papers.arxiv_2412_20650

end
