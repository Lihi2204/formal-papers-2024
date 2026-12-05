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

public import Papers.arxiv_2412_20650.ForwardRiccatiApriori1

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Aggregate Block Coercivity and A Priori Bounds for Mean Riccati Equations

Establishes the uniform positive definiteness of `forwardRiccatiBlockR2` along solutions of
`\eqref{eq: Pi riccati1}` (`hR2_of_sol1`) and the a priori uniform operator-norm bound
`apriori_forwardRiccati2_of_isAssumptionA3` (`hapriori2`) for subinterval solutions of
`\eqref{eq: Pi riccati2}` under Assumptions `A1`–`A3`, completing the hypotheses of
`exists_isForwardRiccatiSol_of_apriori` for Corollary 3.2 (`\label{coro: 2}`, `lines 509–535`) of
Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of mean-field backward
stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- `Papers.arxiv_2412_20650.riccati2GainV`, `Papers.arxiv_2412_20650.riccati2GainU`,
  `Papers.arxiv_2412_20650.memDetLinfty_riccati2Gain`,
  `Papers.arxiv_2412_20650.stackVec_riccati2Gain_add_eq_zero`.
- `Papers.arxiv_2412_20650.isUniformlyPosDefOn_forwardRiccatiBlockR2_of_isForwardRiccati1Sol`.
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

section ForwardRiccatiBounds2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Optimal mean feedback gain for the `v`-component on `(t₁, T]` from subinterval solutions
`(PiMat, PTilde)` of `\eqref{eq: Pi riccati1}`–`\eqref{eq: Pi riccati2}`. -/
def riccati2GainV (t₁ : ℝ) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (PiMat PTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if t ≤ t₁ then 0 else
    -((blockInl n m)ᵀ * ((forwardRiccatiBlockR2 w t (PiMat t))⁻¹ *
      forwardRiccatiColL2 c w t (PTilde t)))

/-- Optimal mean feedback gain for the `u`-component on `(t₁, T]` from subinterval solutions
`(PiMat, PTilde)` of `\eqref{eq: Pi riccati1}`–`\eqref{eq: Pi riccati2}`. -/
def riccati2GainU (t₁ : ℝ) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (PiMat PTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  if t ≤ t₁ then 0 else
    -((blockInr n m)ᵀ * ((forwardRiccatiBlockR2 w t (PiMat t))⁻¹ *
      forwardRiccatiColL2 c w t (PTilde t)))

/-- `riccati2GainV` and `riccati2GainU` belong to `MemDetLinfty T` when `PiMat` is bounded and
`PTilde` solves `IsForwardRiccati2SolOn t₁ T`. -/
theorem memDetLinfty_riccati2Gain {t₁ : ℝ} {T : ℝ≥0} (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ ≤ T)
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam : ℝ}
    {PiMat PTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hPi : MemDetLinfty T PiMat)
    (hPT : IsForwardRiccati2SolOn t₁ T c w lam PiMat PTilde) :
    MemDetLinfty T (riccati2GainV t₁ c w PiMat PTilde) ∧
      MemDetLinfty T (riccati2GainU t₁ c w PiMat PTilde) := by
  let PT_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if t ≤ t₁ then PTilde t₁ else PTilde t
  obtain ⟨_, _, hMemPT, _, _, _⟩ := hPT.extLeft ht₁0 ht₁T
  let R2_g : ℝ → Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
    fun t ↦ if t ≤ t₁ then (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) else
      forwardRiccatiBlockR2 w t (PiMat t)
  have hR2g_mem : MemDetLinfty T R2_g :=
    memDetLinfty_ite_le t₁ (memDetLinfty_const T (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ))
      (memDetLinfty_forwardRiccatiBlockR2 hw hPi)
  have hR2g_up : IsUniformlyPosDefOn T R2_g := by
    obtain ⟨hS, α, hα, hq⟩ := hPT.2.2.2.1
    refine ⟨?_, min 1 α, lt_min zero_lt_one hα, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      rw [ae_restrict_iff' measurableSet_Icc] at hS
      filter_upwards [hS] with t htS htT
      dsimp only [R2_g]; split_ifs with h
      · exact Matrix.isSymm_one
      · exact htS ⟨le_of_not_ge h, htT.2⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      rw [ae_restrict_iff' measurableSet_Icc] at hq
      filter_upwards [hq] with t htq htT x
      dsimp only [R2_g]; split_ifs with h
      · simp only [one_matVecMul, real_inner_self_eq_norm_sq]
        exact (mul_le_mul_of_nonneg_right (min_le_left 1 α) (sq_nonneg ‖x‖)).trans_eq (one_mul _)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
          (htq ⟨le_of_not_ge h, htT.2⟩ x)
  have hR2g_inv : MemDetLinfty T (fun t ↦ (R2_g t)⁻¹) := hR2g_up.memDetLinfty_inv hR2g_mem
  have hL2_mem : MemDetLinfty T (fun t ↦ forwardRiccatiColL2 c w t (PT_ext t)) :=
    memDetLinfty_forwardRiccatiColL2 hc hw hMemPT
  have hfull : MemDetLinfty T (fun t ↦ (R2_g t)⁻¹ * forwardRiccatiColL2 c w t (PT_ext t)) :=
    hR2g_inv.mul hL2_mem
  have hV_eq : riccati2GainV t₁ c w PiMat PTilde = fun t ↦ if t ≤ t₁ then 0 else
      -((blockInl n m)ᵀ * ((R2_g t)⁻¹ * forwardRiccatiColL2 c w t (PT_ext t))) := by
    funext t; dsimp only [riccati2GainV, R2_g, PT_ext]; split_ifs <;> simp
  have hU_eq : riccati2GainU t₁ c w PiMat PTilde = fun t ↦ if t ≤ t₁ then 0 else
      -((blockInr n m)ᵀ * ((R2_g t)⁻¹ * forwardRiccatiColL2 c w t (PT_ext t))) := by
    funext t; dsimp only [riccati2GainU, R2_g, PT_ext]; split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · rw [hV_eq]
    exact memDetLinfty_ite_le t₁ (memDetLinfty_zero T)
      (((memDetLinfty_const T (blockInl n m)ᵀ).mul hfull).neg)
  · rw [hU_eq]
    exact memDetLinfty_ite_le t₁ (memDetLinfty_zero T)
      (((memDetLinfty_const T (blockInr n m)ᵀ).mul hfull).neg)

/-- Pointwise cancellation of the `forwardRiccatiBlockR2` square-completion integrand
on `(t₁, T]`. -/
theorem stackVec_riccati2Gain_add_eq_zero {t₁ t : ℝ} (ht : t₁ < t)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (PiMat PTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stackVec (matVecMul (riccati2GainV t₁ c w PiMat PTilde t) x)
        (matVecMul (riccati2GainU t₁ c w PiMat PTilde t) x) +
      matVecMul ((forwardRiccatiBlockR2 w t (PiMat t))⁻¹ *
        forwardRiccatiColL2 c w t (PTilde t)) x = 0 := by
  have hnot : ¬ t ≤ t₁ := not_le.mpr ht
  simp only [riccati2GainV, riccati2GainU, hnot, ↓reduceIte, neg_matVecMul,
    ← matVecMul_matVecMul (blockInl n m)ᵀ, ← matVecMul_matVecMul (blockInr n m)ᵀ,
    ← fstOfStack_def, ← sndOfStack_def]
  set z := matVecMul ((forwardRiccatiBlockR2 w t (PiMat t))⁻¹ *
    forwardRiccatiColL2 c w t (PTilde t)) x
  have hneg : stackVec (-(fstOfStack z)) (-(sndOfStack z)) =
      -stackVec (fstOfStack z) (sndOfStack z) := by
    simp only [stackVec_def, matVecMul_neg]; abel
  rw [hneg, stackVec_fst_snd, neg_add_cancel]

private lemma integral_matVecMul_fluct_eq_zero [IsProbabilityMeasure P] {k l : ℕ}
    (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)} (hf : MemLp f 2 P) :
    ∫ ω, matVecMul M (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
  have hi := hf.integrable one_le_two
  have his : Integrable (fun ω ↦ f ω - ∫ ω', f ω' ∂P) P := hi.sub (integrable_const _)
  have h0 : ∫ ω, (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  simpa only [matVecCLM_apply, h0, map_zero] using (matVecCLM M).integral_comp_comm his

private lemma expectedProcess_fluct_feedback {d : ℕ} [IsProbabilityMeasure P]
    {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : MemLp f 2 P) (K : Matrix (Fin d) (Fin n) ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (matVecMul K (f ω - ∫ ω', f ω' ∂P) + c₀) ∂P = c₀ := by
  have his : Integrable (fun ω ↦ f ω - ∫ ω', f ω' ∂P) P :=
    (hf.integrable one_le_two).sub (integrable_const _)
  have i1 : Integrable (fun ω ↦ matVecMul K (f ω - ∫ ω', f ω' ∂P)) P := by
    simpa only [matVecCLM_apply] using (matVecCLM K).integrable_comp his
  rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_matVecMul_fluct_eq_zero K hf, zero_add]

private lemma memProgressiveL2_detVal {d : ℕ} [IsFiniteMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    {T a b : ℝ≥0} (dir : EuclideanSpace ℝ (Fin d)) :
    MemProgressiveL2 ℱ P T (fun t (_ : Ω) ↦ detSpikeVal a b dir t) :=
  memProgressiveL2_detSpikeIoc ℱ (P := P) (T := T) (a := a) (b := b) dir

private lemma detSpike_cross_bound {n m d' : ℕ} {aNN bNN : ℝ≥0} (habNN : aNN < bNN)
    {Smat : Matrix (Fin n) (Fin d') ℝ} {cS C_m : ℝ} (hcS : 0 ≤ cS) (hCm : 0 ≤ C_m)
    (htS : ‖Smat‖ ≤ cS) {x : EuclideanSpace ℝ (Fin (n + m))}
    {dir : EuclideanSpace ℝ (Fin d')} (hdir : ‖dir‖ ≤ ‖x‖)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ ≤ C_m * Real.sqrt ((bNN : ℝ) - aNN) * (‖sndOfStack x‖ + ‖fstOfStack x‖))
    (t : ℝ≥0) :
    2 * ⟪matVecMul Smat (detSpikeVal aNN bNN dir t), y⟫_ℝ ≤
      if t ∈ Ioc aNN bNN then 4 * cS * C_m * ‖x‖ ^ 2 else 0 := by
  by_cases hmem_ab : t ∈ Ioc aNN bNN
  · simp only [hmem_ab, ↓reduceIte, detSpikeVal_def, mem_Ioc.mp hmem_ab, and_self]
    have hrt : 0 < Real.sqrt ((bNN : ℝ) - aNN) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr habNN))
    set wdir := (Real.sqrt ((bNN : ℝ) - aNN))⁻¹ • dir
    have hnorm_det : ‖wdir‖ = (Real.sqrt ((bNN : ℝ) - aNN))⁻¹ * ‖dir‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrt.le)]
    have huv : ‖dir‖ * (‖sndOfStack x‖ + ‖fstOfStack x‖) ≤ 2 * ‖x‖ ^ 2 := by
      have hux : ‖sndOfStack x‖ ≤ ‖x‖ := norm_sndOfStack_le x
      have hvx : ‖fstOfStack x‖ ≤ ‖x‖ := norm_fstOfStack_le x
      nlinarith [norm_nonneg dir, norm_nonneg x]
    have hcan : ((Real.sqrt ((bNN : ℝ) - aNN))⁻¹ * ‖dir‖) *
          (C_m * Real.sqrt ((bNN : ℝ) - aNN) * (‖sndOfStack x‖ + ‖fstOfStack x‖)) =
        C_m * (‖dir‖ * (‖sndOfStack x‖ + ‖fstOfStack x‖)) := by
      field_simp [hrt.ne']
    have hprod : ‖wdir‖ * ‖y‖ ≤ 2 * C_m * ‖x‖ ^ 2 := by
      rw [hnorm_det]
      have hmul : (Real.sqrt ((bNN : ℝ) - aNN))⁻¹ * ‖dir‖ * ‖y‖ ≤
          ((Real.sqrt ((bNN : ℝ) - aNN))⁻¹ * ‖dir‖) *
            (C_m * Real.sqrt ((bNN : ℝ) - aNN) * (‖sndOfStack x‖ + ‖fstOfStack x‖)) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      calc (Real.sqrt ((bNN : ℝ) - aNN))⁻¹ * ‖dir‖ * ‖y‖
          ≤ C_m * (‖dir‖ * (‖sndOfStack x‖ + ‖fstOfStack x‖)) := hmul.trans_eq hcan
        _ ≤ C_m * (2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left huv hCm
        _ = 2 * C_m * ‖x‖ ^ 2 := by ring
    have hS_norm : ‖matVecMul Smat wdir‖ * ‖y‖ ≤ cS * (‖wdir‖ * ‖y‖) := by
      have h1 : ‖matVecMul Smat wdir‖ ≤ cS * ‖wdir‖ :=
        (norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right htS (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
    calc 2 * ⟪matVecMul Smat wdir, y⟫_ℝ
        ≤ 2 * (‖matVecMul Smat wdir‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
            (by norm_num)
      _ ≤ 2 * (cS * (‖wdir‖ * ‖y‖)) := mul_le_mul_of_nonneg_left hS_norm (by norm_num)
      _ ≤ 2 * (cS * (2 * C_m * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hcS) (by norm_num)
      _ = 4 * cS * C_m * ‖x‖ ^ 2 := by ring
  · simp [detSpikeVal_def, show ¬ (aNN < t ∧ t ≤ bNN) from hmem_ab]

private lemma detSpike_rem_integral_le {n m : ℕ} {T aNN bNN : ℝ≥0} (habNN : aNN < bNN)
    (hbTNN : bNN ≤ T) {w : MeanFieldWeights n m} {cQT cS1T cS2T C_m : ℝ}
    (hcQT : 0 ≤ cQT) (hcS1T : 0 ≤ cS1T) (hcS2T : 0 ≤ cS2T) (hCm : 0 ≤ C_m)
    (hQTe : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖w.QTilde t‖ ≤ cQT)
    (hS1Te : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖w.S1Tilde t‖ ≤ cS1T)
    (hS2Te : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖w.S2Tilde t‖ ≤ cS2T)
    (x : EuclideanSpace ℝ (Fin (n + m))) (EX : ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (hEX_bd : ∀ t ≤ T, ‖EX t‖ ≤ C_m * Real.sqrt ((bNN : ℝ) - aNN) *
      (‖sndOfStack x‖ + ‖fstOfStack x‖))
    (hX_split_int : Integrable (fun t : ℝ≥0 ↦
      ⟪matVecMul (w.QTilde (t : ℝ)) (EX t), EX t⟫_ℝ +
        2 * ⟪matVecMul (w.S1Tilde (t : ℝ)) (detSpikeVal aNN bNN (fstOfStack x) t), EX t⟫_ℝ +
        2 * ⟪matVecMul (w.S2Tilde (t : ℝ)) (detSpikeVal aNN bNN (sndOfStack x) t), EX t⟫_ℝ)
      (timeMeasure T)) :
    ∫ t in Ioc (0 : ℝ≥0) T,
        (⟪matVecMul (w.QTilde (t : ℝ)) (EX t), EX t⟫_ℝ +
          2 * ⟪matVecMul (w.S1Tilde (t : ℝ)) (detSpikeVal aNN bNN (fstOfStack x) t), EX t⟫_ℝ +
          2 * ⟪matVecMul (w.S2Tilde (t : ℝ)) (detSpikeVal aNN bNN (sndOfStack x) t), EX t⟫_ℝ)
        ∂(timeMeasure T) ≤
      (2 * (T : ℝ) * cQT * C_m ^ 2 + 4 * (cS1T + cS2T) * C_m) *
        ((bNN : ℝ) - aNN) * ‖x‖ ^ 2 := by
  let vdir := fstOfStack x
  let udir := sndOfStack x
  have huv_sum_sq : (‖udir‖ + ‖vdir‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    have hx_norm : ‖vdir‖ ^ 2 + ‖udir‖ ^ 2 = ‖x‖ ^ 2 := by
      have h := norm_sq_stackVec vdir udir
      rw [stackVec_fst_snd] at h; exact h.symm
    nlinarith [sq_nonneg (‖udir‖ - ‖vdir‖)]
  let g_rem : ℝ≥0 → ℝ := fun t ↦
    cQT * (C_m ^ 2 * ((bNN : ℝ) - aNN) * (2 * ‖x‖ ^ 2)) +
      if t ∈ Ioc aNN bNN then 4 * (cS1T + cS2T) * C_m * ‖x‖ ^ 2 else 0
  have h_ind_eq_fn : (fun t : ℝ≥0 ↦ if t ∈ Ioc aNN bNN then
      4 * (cS1T + cS2T) * C_m * ‖x‖ ^ 2 else 0) =
      (Ioc aNN bNN).indicator (fun _ ↦ 4 * (cS1T + cS2T) * C_m * ‖x‖ ^ 2) := by
    funext t; simp [Set.indicator_apply]
  have h1_int : IntegrableOn
      (fun _ : ℝ≥0 ↦ cQT * (C_m ^ 2 * ((bNN : ℝ) - aNN) * (2 * ‖x‖ ^ 2)))
      (Ioc (0 : ℝ≥0) T) (timeMeasure T) := integrableOn_const
  have h2_int_full : Integrable (fun t : ℝ≥0 ↦ if t ∈ Ioc aNN bNN then
      4 * (cS1T + cS2T) * C_m * ‖x‖ ^ 2 else 0) (timeMeasure T) := by
    rw [h_ind_eq_fn, integrable_indicator_iff measurableSet_Ioc]; exact integrableOn_const
  have hgr_int : IntegrableOn g_rem (Ioc (0 : ℝ≥0) T) (timeMeasure T) :=
    h1_int.add h2_int_full.integrableOn
  have hae_rem : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T).restrict (Ioc (0 : ℝ≥0) T),
      (⟪matVecMul (w.QTilde (t : ℝ)) (EX t), EX t⟫_ℝ +
        2 * ⟪matVecMul (w.S1Tilde (t : ℝ)) (detSpikeVal aNN bNN vdir t), EX t⟫_ℝ +
        2 * ⟪matVecMul (w.S2Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t), EX t⟫_ℝ) ≤
      g_rem t := by
    have hmem : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T).restrict (Ioc (0 : ℝ≥0) T), t ∈ Ioc 0 T :=
      ae_restrict_mem measurableSet_Ioc
    have haeQ : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T).restrict (Ioc (0 : ℝ≥0) T),
        ‖w.QTilde (t : ℝ)‖ ≤ cQT := ae_restrict_of_ae (ae_timeMeasure_of_ae_Icc hQTe)
    have haeS1 : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T).restrict (Ioc (0 : ℝ≥0) T),
        ‖w.S1Tilde (t : ℝ)‖ ≤ cS1T := ae_restrict_of_ae (ae_timeMeasure_of_ae_Icc hS1Te)
    have haeS2 : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T).restrict (Ioc (0 : ℝ≥0) T),
        ‖w.S2Tilde (t : ℝ)‖ ≤ cS2T := ae_restrict_of_ae (ae_timeMeasure_of_ae_Icc hS2Te)
    filter_upwards [hmem, haeQ, haeS1, haeS2] with t ht htQ htS1 htS2
    have hEXt := hEX_bd t ht.2
    have hEX_sq : ‖EX t‖ ^ 2 ≤ C_m ^ 2 * ((bNN : ℝ) - aNN) * (2 * ‖x‖ ^ 2) := by
      calc ‖EX t‖ ^ 2
          ≤ (C_m * Real.sqrt ((bNN : ℝ) - aNN) * (‖udir‖ + ‖vdir‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hEXt 2
        _ ≤ C_m ^ 2 * ((bNN : ℝ) - aNN) * (2 * ‖x‖ ^ 2) := by
            rw [mul_pow, mul_pow,
              Real.sq_sqrt (sub_nonneg.mpr (NNReal.coe_le_coe.mpr habNN.le))]
            exact mul_le_mul_of_nonneg_left huv_sum_sq
              (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr habNN.le)))
    have hQt : ⟪matVecMul (w.QTilde (t : ℝ)) (EX t), EX t⟫_ℝ ≤
        cQT * (C_m ^ 2 * ((bNN : ℝ) - aNN) * (2 * ‖x‖ ^ 2)) :=
      calc ⟪matVecMul (w.QTilde (t : ℝ)) (EX t), EX t⟫_ℝ
          ≤ ‖matVecMul (w.QTilde (t : ℝ)) (EX t)‖ * ‖EX t‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ (cQT * ‖EX t‖) * ‖EX t‖ :=
            mul_le_mul_of_nonneg_right
              ((norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right htQ (norm_nonneg _)))
              (norm_nonneg _)
        _ = cQT * ‖EX t‖ ^ 2 := by ring
        _ ≤ cQT * (C_m ^ 2 * ((bNN : ℝ) - aNN) * (2 * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hEX_sq hcQT
    have hS1t := detSpike_cross_bound habNN hcS1T hCm htS1 (norm_fstOfStack_le x) hEXt t
    have hS2t := detSpike_cross_bound habNN hcS2T hCm htS2 (norm_sndOfStack_le x) hEXt t
    dsimp only [g_rem]
    by_cases ht_ab : t ∈ Ioc aNN bNN
    · simp only [ht_ab, ↓reduceIte] at hS1t hS2t ⊢
      linarith
    · simp only [ht_ab, ↓reduceIte] at hS1t hS2t ⊢
      linarith
  refine (setIntegral_mono_ae_restrict hX_split_int.integrableOn hgr_int hae_rem).trans ?_
  have hsum_g : ∫ t in Ioc (0 : ℝ≥0) T, g_rem t ∂(timeMeasure T) =
      ∫ _ in Ioc (0 : ℝ≥0) T,
        cQT * (C_m ^ 2 * ((bNN : ℝ) - aNN) * (2 * ‖x‖ ^ 2)) ∂(timeMeasure T) +
      ∫ t in Ioc (0 : ℝ≥0) T, (if t ∈ Ioc aNN bNN then
        4 * (cS1T + cS2T) * C_m * ‖x‖ ^ 2 else 0) ∂(timeMeasure T) :=
    integral_add h1_int h2_int_full.integrableOn
  have h_const : ∫ _ in Ioc (0 : ℝ≥0) T,
      cQT * (C_m ^ 2 * ((bNN : ℝ) - aNN) * (2 * ‖x‖ ^ 2)) ∂(timeMeasure T) =
      (T : ℝ) * (cQT * (C_m ^ 2 * ((bNN : ℝ) - aNN) * (2 * ‖x‖ ^ 2))) := by
    have hmT : (timeMeasure T) (Ioc 0 T) = ENNReal.ofReal (T : ℝ) := by
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Ioc 0 T := by
        ext t; simp [NNReal.coe_le_coe]
      rw [← hpre, ← Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Ioc,
        map_coe_timeMeasure T, Measure.restrict_apply measurableSet_Ioc, inter_self,
        Real.volume_Ioc, sub_zero]
    rw [integral_const, Measure.real_def, Measure.restrict_apply .univ, univ_inter, hmT,
      ENNReal.toReal_ofReal T.coe_nonneg, smul_eq_mul]
  have h_ind_eq : ∫ t in Ioc (0 : ℝ≥0) T, (if t ∈ Ioc aNN bNN then
        4 * (cS1T + cS2T) * C_m * ‖x‖ ^ 2 else 0) ∂(timeMeasure T) =
      ((bNN : ℝ) - aNN) * (4 * (cS1T + cS2T) * C_m * ‖x‖ ^ 2) := by
    have hsplit_a := integral_timeMeasure_eq_add_Ioc (bot_le : (0 : ℝ≥0) ≤ T) h2_int_full
    rw [show (⊥ : ℝ≥0) = 0 from rfl, timeMeasure_zero, integral_zero_measure, zero_add] at hsplit_a
    rw [← hsplit_a, ← integral_indicator_Ioc_timeMeasure habNN hbTNN
      (((bNN : ℝ) - aNN) * (4 * (cS1T + cS2T) * C_m * ‖x‖ ^ 2))]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hba_ne : (bNN : ℝ) - aNN ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr habNN).ne'
    by_cases ht : t ∈ Ioc aNN bNN
    · simp [ht, ← mul_assoc, inv_mul_cancel_left₀ hba_ne]
    · simp [ht]
  rw [hsum_g, h_const, h_ind_eq]
  exact le_of_eq (by ring)

private lemma integral_detSpike_blockR2_eq {n m : ℕ} {T aNN bNN : ℝ≥0} (habNN : aNN < bNN)
    (hbTNN : bNN ≤ T) {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w)
    {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ} (hPi_mem : MemDetLinfty T PiMat)
    (x : EuclideanSpace ℝ (Fin (n + m)))
    (hBlk_int : Integrable (fun t : ℝ≥0 ↦
      ⟪matVecMul (w.R11Tilde (t : ℝ) + PiMat (t : ℝ))
          (detSpikeVal aNN bNN (fstOfStack x) t), detSpikeVal aNN bNN (fstOfStack x) t⟫_ℝ +
        2 * ⟪matVecMul (w.R12Tilde (t : ℝ)) (detSpikeVal aNN bNN (sndOfStack x) t),
          detSpikeVal aNN bNN (fstOfStack x) t⟫_ℝ +
        ⟪matVecMul (w.R22Tilde (t : ℝ)) (detSpikeVal aNN bNN (sndOfStack x) t),
          detSpikeVal aNN bNN (sndOfStack x) t⟫_ℝ) (timeMeasure T)) :
    ∫ t in Ioc (0 : ℝ≥0) T, (⟪matVecMul (w.R11Tilde (t : ℝ) + PiMat (t : ℝ))
          (detSpikeVal aNN bNN (fstOfStack x) t), detSpikeVal aNN bNN (fstOfStack x) t⟫_ℝ +
        2 * ⟪matVecMul (w.R12Tilde (t : ℝ)) (detSpikeVal aNN bNN (sndOfStack x) t),
          detSpikeVal aNN bNN (fstOfStack x) t⟫_ℝ +
        ⟪matVecMul (w.R22Tilde (t : ℝ)) (detSpikeVal aNN bNN (sndOfStack x) t),
          detSpikeVal aNN bNN (sndOfStack x) t⟫_ℝ) ∂(timeMeasure T) =
      ((bNN : ℝ) - aNN)⁻¹ * ∫ s in Ioc (aNN : ℝ) (bNN : ℝ),
        ⟪matVecMul (forwardRiccatiBlockR2 w s (PiMat s)) x, x⟫_ℝ := by
  let vdir := fstOfStack x
  let udir := sndOfStack x
  let fBlk : ℝ≥0 → ℝ := fun t ↦
    ⟪matVecMul (w.R11Tilde (t : ℝ) + PiMat (t : ℝ)) (detSpikeVal aNN bNN vdir t),
        detSpikeVal aNN bNN vdir t⟫_ℝ +
      2 * ⟪matVecMul (w.R12Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t),
        detSpikeVal aNN bNN vdir t⟫_ℝ +
      ⟪matVecMul (w.R22Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t),
        detSpikeVal aNN bNN udir t⟫_ℝ
  have hsplit_all := integral_timeMeasure_eq_add_Ioc (bot_le : (0 : ℝ≥0) ≤ T) hBlk_int
  rw [show (⊥ : ℝ≥0) = 0 from rfl, timeMeasure_zero, integral_zero_measure, zero_add] at hsplit_all
  rw [← hsplit_all]
  have h_a_b := integral_timeMeasure_eq_add_Ioc hbTNN hBlk_int
  have h_0_a := integral_timeMeasure_eq_add_Ioc habNN.le
    (hBlk_int.mono_measure (by
      rw [← timeMeasure_restrict_Iic_of_le hbTNN]; exact Measure.restrict_le_self))
  have h0_left : ∫ t, fBlk t ∂(timeMeasure aNN) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_timeMeasure_mem_Ioc aNN] with t ht
    simp [fBlk, detSpikeVal_def, show ¬ aNN < t from not_lt.mpr ht.2]
  have h0_right : ∫ t in Ioc bNN T, fBlk t ∂(timeMeasure T) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    simp [fBlk, detSpikeVal_def, show ¬ t ≤ bNN from not_le.mpr ht.1]
  have hpr_eq : (timeMeasure bNN).restrict (Ioc aNN bNN) =
      (timeMeasure T).restrict (Ioc aNN bNN) := by
    rw [← timeMeasure_restrict_Iic_of_le hbTNN, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Iic_self]
  have hb_eq_ab : ∫ t, fBlk t ∂(timeMeasure bNN) =
      ∫ t in Ioc aNN bNN, fBlk t ∂(timeMeasure T) := by
    rw [h_0_a, h0_left, zero_add, hpr_eq]
  have hIoc_tm : ∫ t, fBlk t ∂(timeMeasure T) =
      ∫ t in Ioc aNN bNN, fBlk t ∂(timeMeasure T) := by
    linarith
  rw [show (∫ t, (⟪matVecMul (w.R11Tilde (t : ℝ) + PiMat (t : ℝ)) (detSpikeVal aNN bNN vdir t),
        detSpikeVal aNN bNN vdir t⟫_ℝ +
      2 * ⟪matVecMul (w.R12Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t),
        detSpikeVal aNN bNN vdir t⟫_ℝ +
      ⟪matVecMul (w.R22Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t),
        detSpikeVal aNN bNN udir t⟫_ℝ) ∂(timeMeasure T)) = ∫ t, fBlk t ∂(timeMeasure T) from rfl,
    hIoc_tm]
  have hpt_eq : ∫ t in Ioc aNN bNN, fBlk t ∂(timeMeasure T) =
      ∫ t in Ioc aNN bNN, ((bNN : ℝ) - aNN)⁻¹ *
        ⟪matVecMul (forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ))) x, x⟫_ℝ
        ∂(timeMeasure T) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [fBlk]
    have hrt : (Real.sqrt ((bNN : ℝ) - aNN))⁻¹ * (Real.sqrt ((bNN : ℝ) - aNN))⁻¹ =
        ((bNN : ℝ) - aNN)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (sub_nonneg.mpr (NNReal.coe_le_coe.mpr habNN.le))]
    have hx_eq : x = stackVec vdir udir := (stackVec_fst_snd x).symm
    conv_rhs => rw [hx_eq, forwardRiccatiBlockR2_eq, inner_symmBlockMat_stackVec]
    simp only [detSpikeVal_def, ht.1, ht.2, and_self, ↓reduceIte, matVecMul_smul, inner_smul_left,
      inner_smul_right, conj_trivial]
    linear_combination (⟪matVecMul (w.R11Tilde ↑t + PiMat ↑t) vdir, vdir⟫_ℝ +
      2 * ⟪matVecMul (w.R12Tilde ↑t) udir, vdir⟫_ℝ +
      ⟪matVecMul (w.R22Tilde ↑t) udir, udir⟫_ℝ) * hrt
  have hR2_mem : MemDetLinfty T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) :=
    memDetLinfty_forwardRiccatiBlockR2 hw hPi_mem
  have haesm : AEStronglyMeasurable (fun s ↦
      ⟪matVecMul (forwardRiccatiBlockR2 w s (PiMat s)) x, x⟫_ℝ)
      (volume.restrict (Icc (0 : ℝ) T)) :=
    ((continuous_matVecMul.comp (continuous_id.prodMk continuous_const)).inner
      continuous_const).comp_aestronglyMeasurable hR2_mem.2.aestronglyMeasurable
  rw [hpt_eq, integral_const_mul, setIntegral_timeMeasure_Ioc_coe hbTNN haesm]

private lemma forwardCost_detSpike_closedLoop (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (lam : ℝ)
    {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ} (hPi : IsForwardRiccati1Sol T c w lam PiMat)
    {aNN bNN : ℝ≥0} (habNN : aNN < bNN) (hbTNN : bNN ≤ T)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    ∃ u_cl v_cl X_cl,
      MemProgressiveL2 ℱ P T u_cl ∧
      MemProgressiveL2 ℱ P T v_cl ∧
      IsForwardStateSol hSW.isFilteredPreBrownian T c 0 u_cl v_cl X_cl ∧
      (∀ t ≤ T, expectedProcess P u_cl t = detSpikeVal aNN bNN (sndOfStack x) t) ∧
      (∀ t ≤ T, expectedProcess P v_cl t = detSpikeVal aNN bNN (fstOfStack x) t) ∧
      Integrable (fun t : ℝ≥0 ↦
        ⟪matVecMul (w.QTilde (t : ℝ)) (expectedProcess P X_cl t), expectedProcess P X_cl t⟫_ℝ +
          2 * ⟪matVecMul (w.S1Tilde (t : ℝ)) (detSpikeVal aNN bNN (fstOfStack x) t),
            expectedProcess P X_cl t⟫_ℝ +
          2 * ⟪matVecMul (w.S2Tilde (t : ℝ)) (detSpikeVal aNN bNN (sndOfStack x) t),
            expectedProcess P X_cl t⟫_ℝ) (timeMeasure T) ∧
      2 * forwardCostFunctional hSW T c w lam 0 u_cl v_cl =
        lam * ‖expectedProcess P X_cl T‖ ^ 2 +
          ∫ t in Ioc (0 : ℝ≥0) T,
            (⟪matVecMul (w.QTilde (t : ℝ)) (expectedProcess P X_cl t),
                expectedProcess P X_cl t⟫_ℝ +
              2 * ⟪matVecMul (w.S1Tilde (t : ℝ)) (detSpikeVal aNN bNN (fstOfStack x) t),
                expectedProcess P X_cl t⟫_ℝ +
              2 * ⟪matVecMul (w.S2Tilde (t : ℝ)) (detSpikeVal aNN bNN (sndOfStack x) t),
                expectedProcess P X_cl t⟫_ℝ) ∂(timeMeasure T) +
          ((bNN : ℝ) - aNN)⁻¹ * ∫ s in Ioc (aNN : ℝ) (bNN : ℝ),
            ⟪matVecMul (forwardRiccatiBlockR2 w s (PiMat s)) x, x⟫_ℝ := by
  have := hSW.isProbabilityMeasure
  let hW := hSW.isFilteredPreBrownian
  have hPi_sub : IsForwardRiccati1SolOn 0 T c w lam PiMat :=
    (isForwardRiccati1SolOn_zero_iff T c w lam PiMat).mpr hPi
  obtain ⟨hKv, hKu⟩ := memDetLinfty_riccati1Gain le_rfl T.coe_nonneg hc hw hPi_sub
  let K₁u := riccati1GainU 0 c w PiMat; let K₁v := riccati1GainV 0 c w PiMat
  let vdir := fstOfStack x; let udir := sndOfStack x
  let du : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun t _ ↦ detSpikeVal aNN bNN udir t
  let dv : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t _ ↦ detSpikeVal aNN bNN vdir t
  have hdu_p : MemProgressiveL2 ℱ P T du := memProgressiveL2_detVal ℱ udir
  have hdv_p : MemProgressiveL2 ℱ P T dv := memProgressiveL2_detVal ℱ vdir
  let A_cl : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ c.A t + c.B t * K₁u t + c.C t * K₁v t
  let AHat_cl : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ c.AHat t - c.B t * K₁u t - c.C t * K₁v t
  let b_cl : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := forwardStateInhomog P c du dv
  have hAcl : MemDetLinfty T A_cl := (hc.1.add (hc.2.2.1.mul hKu)).add (hc.2.2.2.2.1.mul hKv)
  have hAHatcl : MemDetLinfty T AHat_cl :=
    (hc.2.1.sub (hc.2.2.1.mul hKu)).sub (hc.2.2.2.2.1.mul hKv)
  have hbcl : MemProgressiveL2 ℱ P T b_cl := memProgressiveL2_forwardStateInhomog hc hdu_p hdv_p
  obtain ⟨X_cl, hX_sol⟩ := exists_isMeanFieldLinearSDESol hW hSW.ae_continuous hAcl hAHatcl hKv
    hKv.neg (memAtTimeL2_zero ℱ P 0) hbcl hdv_p
  let Xf : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦ X_cl t ω - expectedProcess P X_cl t
  let u_cl : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun t ω ↦
    matVecMul (K₁u t) (Xf t ω) + detSpikeVal aNN bNN udir t
  let v_cl : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
    matVecMul (K₁v t) (Xf t ω) + detSpikeVal aNN bNN vdir t
  have hXp : MemProgressiveL2 ℱ P T X_cl := hX_sol.1.memProgressiveL2
  have hXfp : MemProgressiveL2 ℱ P T Xf := hXp.sub hXp.expectedProcess
  have hu_cl : MemProgressiveL2 ℱ P T u_cl := (hXfp.matVecMul hKu).add hdu_p
  have hv_cl : MemProgressiveL2 ℱ P T v_cl := (hXfp.matVecMul hKv).add hdv_p
  have hEu_cl : ∀ t ≤ T, expectedProcess P u_cl t = detSpikeVal aNN bNN udir t := fun t ht ↦ by
    dsimp only [u_cl, Xf]; rw [expectedProcess_apply, expectedProcess_apply]
    exact expectedProcess_fluct_feedback (hX_sol.1.memAtTimeL2 ht).2 (K₁u t) _
  have hEv_cl : ∀ t ≤ T, expectedProcess P v_cl t = detSpikeVal aNN bNN vdir t := fun t ht ↦ by
    dsimp only [v_cl, Xf]; rw [expectedProcess_apply, expectedProcess_apply]
    exact expectedProcess_fluct_feedback (hX_sol.1.memAtTimeL2 ht).2 (K₁v t) _
  have hdrift : MemProgressiveL2 ℱ P T
      (meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u_cl v_cl) X_cl) := by
    have heq : meanFieldSDEDrift P c.A c.AHat (forwardStateInhomog P c u_cl v_cl) X_cl =
        fun (t : ℝ≥0) ω ↦ matVecMul (c.A (t : ℝ)) (X_cl t ω) +
          matVecMul (c.AHat (t : ℝ)) (expectedProcess P X_cl t) +
          forwardStateInhomog P c u_cl v_cl t ω := by
      funext t ω; exact meanFieldSDEDrift_apply P c.A c.AHat _ X_cl t ω
    rw [heq]
    exact ((hXp.matVecMul hc.1).add (hXp.expectedProcess.matVecMul hc.2.1)).add
      (memProgressiveL2_forwardStateInhomog hc hu_cl hv_cl)
  have hdiff : MemProgressiveL2 ℱ P T (meanFieldSDEDiff P 0 0 v_cl X_cl) := by
    have heq : meanFieldSDEDiff P (0 : ℝ → Matrix (Fin n) (Fin n) ℝ) 0 v_cl X_cl = v_cl := by
      funext t ω; simp [meanFieldSDEDiff_apply]
    rwa [heq]
  have hXcl_fsol : IsForwardStateSol hW T c 0 u_cl v_cl X_cl := by
    refine ⟨hX_sol.1, hX_sol.2.congr (memAtTimeL2_zero ℱ P 0) .rfl hdrift ?_ hdiff ?_
      hX_sol.1.1 hX_sol.1.2.1 fun _ _ ↦ .rfl⟩
    · filter_upwards [ae_prod_le_of_timeMeasure P T] with p ht
      rcases p with ⟨t, ω⟩; dsimp only [Function.uncurry] at ht ⊢
      have hEdu := expectedProcess_detSpikeIoc (P := P) aNN bNN udir t
      have hEdv := expectedProcess_detSpikeIoc (P := P) aNN bNN vdir t
      rw [meanFieldSDEDrift_apply, meanFieldSDEDrift_apply, forwardStateInhomog_apply,
        hEu_cl t ht, hEv_cl t ht]
      dsimp only [b_cl, A_cl, AHat_cl, Xf]; rw [forwardStateInhomog_apply]
      rw [expectedProcess_apply] at hEdu hEdv
      change ∫ ω', du t ω' ∂P = detSpikeVal aNN bNN udir t at hEdu
      change ∫ ω', dv t ω' ∂P = detSpikeVal aNN bNN vdir t at hEdv
      simp only [expectedProcess_apply, hEdu, hEdv, du, dv, u_cl, v_cl, Xf, matVecMul_add,
        matVecMul_sub, add_matVecMul, sub_matVecMul, matVecMul_matVecMul]
      abel_nf
    · filter_upwards [ae_prod_le_of_timeMeasure P T] with p _
      rcases p with ⟨t, ω⟩; dsimp only [Function.uncurry]
      simp only [meanFieldSDEDiff_apply, v_cl, Xf, Pi.zero_apply, zero_matVecMul, add_zero,
        matVecMul_sub, Pi.neg_apply]
      rw [neg_matVecMul]; dsimp only [K₁v, dv]; abel_nf
  have hXcl_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X_cl t ω = forwardStateX hSW T c 0 u_cl v_cl t ω :=
    hXcl_fsol.ae_eq_on_Icc hSW.ae_continuous hc
      (isForwardStateSol_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu_cl hv_cl)
  have hsplit := forwardCostOfTriple_eq_fluct_add_mean hw lam
    (hX_sol.1.memAtTimeL2 bot_le) (hX_sol.1.memAtTimeL2 le_rfl) hXp hv_cl hu_cl
  rw [forwardCostOfTriple_congr_on_Icc hXcl_eq .rfl .rfl, ← forwardCostFunctional_def] at hsplit
  have hsq := fluct_square_completion_Ioc hSW.ae_continuous bot_le hc hw hPi_sub hu_cl hv_cl
    hXcl_fsol
  dsimp only at hsq; rw [show (⊥ : ℝ≥0) = 0 from rfl] at hsq
  have hFluct_init0 : ∫ ω, ⟪matVecMul (PiMat ((0 : ℝ≥0) : ℝ))
      (X_cl 0 ω - expectedProcess P X_cl 0), X_cl 0 ω - expectedProcess P X_cl 0⟫_ℝ ∂P = 0 := by
    have hX0 : X_cl 0 =ᵐ[P] 0 := hXcl_fsol.2.zero_ae_eq hSW.ae_continuous
    have hE0 : expectedProcess P X_cl 0 = 0 := by
      rw [expectedProcess_apply, integral_congr_ae hX0]; simp
    rw [hE0]; exact integral_eq_zero_of_ae (hX0.mono fun ω hω ↦ by simp [hω])
  have hFluct_rhs0 : ∫ p in Ioc (0 : ℝ≥0) T ×ˢ univ,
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
    have hpT : p.1 ≤ T := hp.1.2
    have h0lt : ((0 : ℝ≥0) : ℝ) < (p.1 : ℝ) := NNReal.coe_lt_coe.mpr hp.1.1
    rw [hEv_cl p.1 hpT, hEu_cl p.1 hpT]
    have hv_sub : v_cl p.1 p.2 - detSpikeVal aNN bNN vdir p.1 =
        matVecMul (K₁v (p.1 : ℝ)) (Xf p.1 p.2) := by simp [v_cl]
    have hu_sub : u_cl p.1 p.2 - detSpikeVal aNN bNN udir p.1 =
        matVecMul (K₁u (p.1 : ℝ)) (Xf p.1 p.2) := by simp [u_cl]
    rw [hv_sub, hu_sub]; dsimp only [K₁v, K₁u, Xf]
    rw [show ((0 : ℝ≥0) : ℝ) = (0 : ℝ) from rfl] at h0lt
    rw [stackVec_riccati1Gain_add_eq_zero h0lt c w PiMat
      (X_cl p.1 p.2 - expectedProcess P X_cl p.1), matVecMul_zero, inner_zero_left]
  rw [hFluct_init0, sub_zero, hFluct_rhs0, zero_add] at hsq
  have hfl_int : Integrable (fun p : ℝ≥0 × Ω ↦
      runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
        (X_cl p.1 p.2 - expectedProcess P X_cl p.1)
        (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
        (u_cl p.1 p.2 - expectedProcess P u_cl p.1)) ((timeMeasure T).prod P) := by
    have hvf := hv_cl.sub hv_cl.expectedProcess; have huf := hu_cl.sub hu_cl.expectedProcess
    have iQ := (hXfp.matVecMul hw.memDetLinfty_Q).2.integrable_inner (𝕜 := ℝ) hXfp.2
    have iS1 := ((hvf.matVecMul hw.memDetLinfty_S1).2.integrable_inner (𝕜 := ℝ) hXfp.2).const_mul 2
    have iS2 := ((huf.matVecMul hw.memDetLinfty_S2).2.integrable_inner (𝕜 := ℝ) hXfp.2).const_mul 2
    have iR11 := (hvf.matVecMul hw.memDetLinfty_R11).2.integrable_inner (𝕜 := ℝ) hvf.2
    have iR12 := ((huf.matVecMul hw.memDetLinfty_R12).2.integrable_inner (𝕜 := ℝ) hvf.2).const_mul 2
    have iR22 := (huf.matVecMul hw.memDetLinfty_R22).2.integrable_inner (𝕜 := ℝ) huf.2
    exact ((((iQ.add iS1).add iS2).add iR11).add iR12).add iR22 |>.congr
      (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
  have hfl_Ioc := integral_prod_timeMeasure_eq_add_Ioc (bot_le : (0 : ℝ≥0) ≤ T) hfl_int
  rw [show (⊥ : ℝ≥0) = 0 from rfl, timeMeasure_zero, Measure.zero_prod, integral_zero_measure,
    zero_add] at hfl_Ioc
  have hQ_int : Integrable (fun t : ℝ≥0 ↦ runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
      (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
      (expectedProcess P X_cl t) (expectedProcess P v_cl t) (expectedProcess P u_cl t))
      (timeMeasure T) := by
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
  have hQ_Ioc := integral_timeMeasure_eq_add_Ioc bot_le hQ_int
  rw [show (⊥ : ℝ≥0) = 0 from rfl, timeMeasure_zero, integral_zero_measure, zero_add] at hQ_Ioc
  have hPi_v_int : Integrable (fun t : ℝ≥0 ↦ ⟪matVecMul (PiMat (t : ℝ)) (expectedProcess P v_cl t),
      expectedProcess P v_cl t⟫_ℝ) (timeMeasure T) := by
    have hp := (hv_cl.expectedProcess.matVecMul hPi.memDetLinfty).2.integrable_inner (𝕜 := ℝ)
      hv_cl.expectedProcess.2
    simpa only [Function.uncurry, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      hp.integral_prod_left
  have hX_split_int : Integrable (fun t : ℝ≥0 ↦
      ⟪matVecMul (w.QTilde (t : ℝ)) (expectedProcess P X_cl t), expectedProcess P X_cl t⟫_ℝ +
        2 * ⟪matVecMul (w.S1Tilde (t : ℝ)) (detSpikeVal aNN bNN vdir t),
          expectedProcess P X_cl t⟫_ℝ +
        2 * ⟪matVecMul (w.S2Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t),
          expectedProcess P X_cl t⟫_ℝ) (timeMeasure T) := by
    have iQ := (hXp.expectedProcess.matVecMul hw.memDetLinfty_QTilde).2.integrable_inner
      (𝕜 := ℝ) hXp.expectedProcess.2
    have iS1 := ((hdv_p.expectedProcess.matVecMul hw.memDetLinfty_S1Tilde).2.integrable_inner
      (𝕜 := ℝ) hXp.expectedProcess.2).const_mul 2
    have iS2 := ((hdu_p.expectedProcess.matVecMul hw.memDetLinfty_S2Tilde).2.integrable_inner
      (𝕜 := ℝ) hXp.expectedProcess.2).const_mul 2
    have h1 : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (w.QTilde (p.1 : ℝ)) (expectedProcess P X_cl p.1),
            expectedProcess P X_cl p.1⟫_ℝ +
          2 * ⟪matVecMul (w.S1Tilde (p.1 : ℝ)) (detSpikeVal aNN bNN vdir p.1),
            expectedProcess P X_cl p.1⟫_ℝ +
          2 * ⟪matVecMul (w.S2Tilde (p.1 : ℝ)) (detSpikeVal aNN bNN udir p.1),
            expectedProcess P X_cl p.1⟫_ℝ) ((timeMeasure T).prod P) :=
      ((iQ.add iS1).add iS2).congr (.of_forall fun p ↦ by
        simp only [Pi.add_apply, Function.uncurry, MeanFieldWeights.QTilde_apply,
          MeanFieldWeights.S1Tilde_apply, MeanFieldWeights.S2Tilde_apply, expectedProcess_apply, du,
          dv, integral_const, probReal_univ, one_smul])
    simpa only [Function.uncurry, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      h1.integral_prod_left
  have hBlk_int : Integrable (fun t : ℝ≥0 ↦
      ⟪matVecMul (w.R11Tilde (t : ℝ) + PiMat (t : ℝ)) (detSpikeVal aNN bNN vdir t),
          detSpikeVal aNN bNN vdir t⟫_ℝ +
        2 * ⟪matVecMul (w.R12Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t),
          detSpikeVal aNN bNN vdir t⟫_ℝ +
        ⟪matVecMul (w.R22Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t),
          detSpikeVal aNN bNN udir t⟫_ℝ) (timeMeasure T) := by
    have iR11 := (hdv_p.expectedProcess.matVecMul
      (hw.memDetLinfty_R11Tilde.add hPi.memDetLinfty)).2.integrable_inner (𝕜 := ℝ)
      hdv_p.expectedProcess.2
    have iR12 := ((hdu_p.expectedProcess.matVecMul hw.memDetLinfty_R12Tilde).2.integrable_inner
      (𝕜 := ℝ) hdv_p.expectedProcess.2).const_mul 2
    have iR22 := (hdu_p.expectedProcess.matVecMul hw.memDetLinfty_R22Tilde).2.integrable_inner
      (𝕜 := ℝ) hdu_p.expectedProcess.2
    have h1 : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (w.R11Tilde (p.1 : ℝ) + PiMat (p.1 : ℝ)) (detSpikeVal aNN bNN vdir p.1),
            detSpikeVal aNN bNN vdir p.1⟫_ℝ +
          2 * ⟪matVecMul (w.R12Tilde (p.1 : ℝ)) (detSpikeVal aNN bNN udir p.1),
            detSpikeVal aNN bNN vdir p.1⟫_ℝ +
          ⟪matVecMul (w.R22Tilde (p.1 : ℝ)) (detSpikeVal aNN bNN udir p.1),
            detSpikeVal aNN bNN udir p.1⟫_ℝ) ((timeMeasure T).prod P) :=
      ((iR11.add iR12).add iR22).congr (.of_forall fun p ↦ by
        simp only [Pi.add_apply, Function.uncurry, MeanFieldWeights.R11Tilde_apply,
          MeanFieldWeights.R12Tilde_apply, MeanFieldWeights.R22Tilde_apply, expectedProcess_apply,
          du, dv, integral_const, probReal_univ, one_smul])
    simpa only [Function.uncurry, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      h1.integral_prod_left
  have hsum_Ioc : ∫ t in Ioc (0 : ℝ≥0) T,
        ⟪matVecMul (PiMat (t : ℝ)) (expectedProcess P v_cl t), expectedProcess P v_cl t⟫_ℝ
          ∂(timeMeasure T) +
      ∫ t in Ioc (0 : ℝ≥0) T, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
        (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
        (expectedProcess P X_cl t) (expectedProcess P v_cl t) (expectedProcess P u_cl t)
        ∂(timeMeasure T) =
      ∫ t in Ioc (0 : ℝ≥0) T, (⟪matVecMul (w.QTilde (t : ℝ)) (expectedProcess P X_cl t),
          expectedProcess P X_cl t⟫_ℝ +
        2 * ⟪matVecMul (w.S1Tilde (t : ℝ)) (detSpikeVal aNN bNN vdir t),
          expectedProcess P X_cl t⟫_ℝ +
        2 * ⟪matVecMul (w.S2Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t),
          expectedProcess P X_cl t⟫_ℝ) ∂(timeMeasure T) +
      ∫ t in Ioc (0 : ℝ≥0) T, (⟪matVecMul (w.R11Tilde (t : ℝ) + PiMat (t : ℝ))
          (detSpikeVal aNN bNN vdir t), detSpikeVal aNN bNN vdir t⟫_ℝ +
        2 * ⟪matVecMul (w.R12Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t),
          detSpikeVal aNN bNN vdir t⟫_ℝ +
        ⟪matVecMul (w.R22Tilde (t : ℝ)) (detSpikeVal aNN bNN udir t),
          detSpikeVal aNN bNN udir t⟫_ℝ) ∂(timeMeasure T) := by
    rw [← integral_add hPi_v_int.integrableOn hQ_int.integrableOn,
      ← integral_add hX_split_int.integrableOn hBlk_int.integrableOn]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_timeMeasure_mem_Ioc T] with t _ ht
    rw [hEv_cl t ht.2, hEu_cl t ht.2, runningQuadForm_def, add_matVecMul, inner_add_left]; ring
  have hBlk_eq := integral_detSpike_blockR2_eq habNN hbTNN hw hPi.memDetLinfty x hBlk_int
  refine ⟨u_cl, v_cl, X_cl, hu_cl, hv_cl, hXcl_fsol, hEu_cl, hEv_cl, hX_split_int, ?_⟩
  linarith

private lemma norm_sq_le_expectedTimeEnergy_detSpike {d : ℕ} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) {T aNN bNN : ℝ≥0} (habNN : aNN < bNN) (hbTNN : bNN ≤ T)
    {dir : EuclideanSpace ℝ (Fin d)} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : MemProgressiveL2 ℱ P T f)
    (hEf : ∀ t ≤ T, expectedProcess P f t = detSpikeVal aNN bNN dir t) :
    ‖dir‖ ^ 2 ≤ expectedTimeEnergy P T f := by
  have h1 := expectedTimeEnergy_expectedProcess_le hf
  have hdp := memProgressiveL2_detVal ℱ (P := P) (T := T) (a := aNN) (b := bNN) dir
  have h2 : ∫ t, ‖expectedProcess P f t‖ ^ 2 ∂(timeMeasure T) =
      expectedTimeEnergy P T (detSpikeIoc (Ω := Ω) aNN bNN dir) := by
    have heq : detSpikeIoc (Ω := Ω) aNN bNN dir = fun t _ ↦ detSpikeVal aNN bNN dir t := rfl
    rw [expectedTimeEnergy_def, heq, integral_prod _ (integrable_norm_sq_prod hdp)]
    refine integral_congr_ae ((ae_timeMeasure_mem_Ioc T).mono fun t ht ↦ ?_)
    dsimp only; rw [hEf t ht.2]; simp [integral_const, probReal_univ]
  rw [h2, expectedTimeEnergy_detSpikeIoc habNN hbTNN dir] at h1
  exact h1

/-- **Uniform positive definiteness of `forwardRiccatiBlockR2`** (`hR2_of_sol1`) along any global
solution `PiMat` of `\eqref{eq: Pi riccati1}` under uniform convexity of `forwardCostFunctional`,
using deterministic spike variations coupled with fluctuation optimal feedback. -/
theorem isUniformlyPosDefOn_forwardRiccatiBlockR2_of_isForwardRiccati1Sol
    (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    {lam ρ : ℝ} (hρ : 0 < ρ)
    (hconv : ∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
      ρ * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) ≤
        forwardCostFunctional hSW T c w lam 0 u v)
    {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPi : IsForwardRiccati1Sol T c w lam PiMat) :
    IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) := by
  have := hSW.isProbabilityMeasure
  by_cases hT0 : T = 0
  · subst hT0
    have h0 : volume.restrict (Icc (0 : ℝ) (0 : ℝ≥0)) = 0 := by
      rw [NNReal.coe_zero, Icc_self, Measure.restrict_eq_zero, measure_singleton]
    exact ⟨by rw [h0]; simp, 1, zero_lt_one, by rw [h0]; simp⟩
  have hSymm : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      (forwardRiccatiBlockR2 w t (PiMat t)).IsSymm := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hw.ae_isSymm_R11Tilde,
      hw.ae_isSymm_R22Tilde] with t ht h11 h22
    rw [forwardRiccatiBlockR2_eq]
    exact symmBlockMat_isSymm_iff.mpr ⟨h11.add (hPi.2.1 t ht), h22⟩
  have hR2_mem : MemDetLinfty T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) :=
    memDetLinfty_forwardRiccatiBlockR2 hw hPi.memDetLinfty
  obtain ⟨C_m, hCm, hmean_bd⟩ := det_spike_mean_growth hSW hc
  obtain ⟨cQT, hcQT, hQTe⟩ := hw.memDetLinfty_QTilde.exists_ae_norm_le
  obtain ⟨cS1T, hcS1T, hS1Te⟩ := hw.memDetLinfty_S1Tilde.exists_ae_norm_le
  obtain ⟨cS2T, hcS2T, hS2Te⟩ := hw.memDetLinfty_S2Tilde.exists_ae_norm_le
  let C_rem : ℝ := 2 * |lam| * C_m ^ 2 + 2 * (T : ℝ) * cQT * C_m ^ 2 +
    4 * (cS1T + cS2T) * C_m
  let δ₀ : ℝ := min 1 (ρ / (C_rem + 1))
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (div_pos hρ (by positivity))
  refine isUniformlyPosDefOnIcc_of_forall_Ioc_average_ge le_rfl le_rfl hδ₀ hρ hSymm hR2_mem
    fun a b ha0 hab hbT hba_le x ↦ ?_
  let aNN : ℝ≥0 := a.toNNReal; let bNN : ℝ≥0 := b.toNNReal
  have ha_eq : (aNN : ℝ) = a := Real.coe_toNNReal a ha0.le
  have hb_eq : (bNN : ℝ) = b := Real.coe_toNNReal b (ha0.le.trans hab.le)
  have habNN : aNN < bNN := NNReal.coe_lt_coe.mp (by rw [ha_eq, hb_eq]; exact hab)
  have hbTNN : bNN ≤ T := NNReal.coe_le_coe.mp (by rw [hb_eq]; exact hbT)
  let vdir := fstOfStack x; let udir := sndOfStack x
  have hx_norm : ‖vdir‖ ^ 2 + ‖udir‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := norm_sq_stackVec vdir udir
    rw [stackVec_fst_snd] at h; exact h.symm
  have huv_sum_sq : (‖udir‖ + ‖vdir‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖udir‖ - ‖vdir‖)]
  obtain ⟨u_cl, v_cl, X_cl, hu_cl, hv_cl, hXcl_fsol, hEu_cl, hEv_cl, hX_split_int, hcost_eq⟩ :=
    forwardCost_detSpike_closedLoop hSW hc hw lam hPi habNN hbTNN x
  have hEX_bd := hmean_bd habNN hbTNN udir vdir hu_cl hv_cl hXcl_fsol hEu_cl hEv_cl
  have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr hab
  have hba_eq : ((bNN : ℝ) - aNN) = b - a := by rw [ha_eq, hb_eq]
  have hT_bd : lam * ‖expectedProcess P X_cl T‖ ^ 2 ≤
      2 * |lam| * C_m ^ 2 * (b - a) * ‖x‖ ^ 2 := by
    have h1 := hEX_bd T le_rfl
    have h2 : ‖expectedProcess P X_cl T‖ ^ 2 ≤
        (C_m * Real.sqrt ((bNN : ℝ) - aNN) * (‖udir‖ + ‖vdir‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (C_m * Real.sqrt ((bNN : ℝ) - aNN) * (‖udir‖ + ‖vdir‖)) ^ 2 ≤
        C_m ^ 2 * (b - a) * (2 * ‖x‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr (NNReal.coe_le_coe.mpr habNN.le)), hba_eq]
      exact mul_le_mul_of_nonneg_left huv_sum_sq (by positivity)
    calc lam * ‖expectedProcess P X_cl T‖ ^ 2 ≤ |lam| * ‖expectedProcess P X_cl T‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |lam| * (C_m ^ 2 * (b - a) * (2 * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _)
      _ = 2 * |lam| * C_m ^ 2 * (b - a) * ‖x‖ ^ 2 := by ring
  have hX_rem_bd := detSpike_rem_integral_le habNN hbTNN hcQT hcS1T hcS2T hCm hQTe hS1Te hS2Te
    x (expectedProcess P X_cl) hEX_bd hX_split_int
  rw [hba_eq] at hX_rem_bd
  rw [ha_eq, hb_eq] at hcost_eq
  have hu_en_ge := norm_sq_le_expectedTimeEnergy_detSpike ℱ habNN hbTNN hu_cl hEu_cl
  have hv_en_ge := norm_sq_le_expectedTimeEnergy_detSpike ℱ habNN hbTNN hv_cl hEv_cl
  have hco := mul_le_mul_of_nonneg_left (hconv u_cl v_cl hu_cl hv_cl) (by norm_num : (0 : ℝ) ≤ 2)
  have hcost_up : 2 * forwardCostFunctional hSW T c w lam 0 u_cl v_cl ≤
      (b - a)⁻¹ * (∫ s in Ioc a b, ⟪matVecMul (forwardRiccatiBlockR2 w s (PiMat s)) x, x⟫_ℝ) +
        C_rem * (b - a) * ‖x‖ ^ 2 := by
    have hC_eq : C_rem * (b - a) * ‖x‖ ^ 2 = 2 * |lam| * C_m ^ 2 * (b - a) * ‖x‖ ^ 2 +
        (2 * (T : ℝ) * cQT * C_m ^ 2 + 4 * (cS1T + cS2T) * C_m) * (b - a) * ‖x‖ ^ 2 := by
      dsimp only [C_rem]; ring
    linarith
  have h2ρ_le : 2 * ρ * ‖x‖ ^ 2 ≤ 2 * forwardCostFunctional hSW T c w lam 0 u_cl v_cl := by
    calc 2 * ρ * ‖x‖ ^ 2 = 2 * (ρ * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2)) := by
          rw [← hx_norm]; ring
      _ ≤ 2 * (ρ * (expectedTimeEnergy P T u_cl + expectedTimeEnergy P T v_cl)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hu_en_ge hv_en_ge) hρ.le)
            (by norm_num)
      _ ≤ 2 * forwardCostFunctional hSW T c w lam 0 u_cl v_cl := hco
  have hrem_le : C_rem * (b - a) * ‖x‖ ^ 2 ≤ ρ * ‖x‖ ^ 2 := by
    have h1 : C_rem * (b - a) ≤ ρ := by
      have hbd1 : b - a ≤ ρ / (C_rem + 1) := hba_le.trans (min_le_right _ _)
      calc C_rem * (b - a) ≤ C_rem * (ρ / (C_rem + 1)) :=
            mul_le_mul_of_nonneg_left hbd1 (by dsimp only [C_rem]; positivity)
        _ ≤ (C_rem + 1) * (ρ / (C_rem + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ρ := mul_div_cancel₀ _ (by dsimp only [C_rem]; positivity)
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have havg_ge : ρ * ‖x‖ ^ 2 ≤
      (b - a)⁻¹ * ∫ s in Ioc a b, ⟪matVecMul (forwardRiccatiBlockR2 w s (PiMat s)) x, x⟫_ℝ := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left havg_ge hba.le
  rw [← mul_assoc (b - a) (b - a)⁻¹, mul_inv_cancel₀ hba.ne', one_mul] at hmul
  exact hmul.trans_eq' (by ring)

end ForwardRiccatiBounds2

end Papers.arxiv_2412_20650

end
