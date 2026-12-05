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

public import Papers.arxiv_2412_20650.ForwardRiccatiBounds1

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# A Priori Norm and Left-Neighborhood Coercivity for the Fluctuation Riccati Equation

Establishes `apriori_forwardRiccati1_of_isAssumptionA3` (`hapriori1`): uniform operator-norm and
left-neighborhood `forwardRiccatiBlockR1` coercivity bounds for all subinterval solutions of
`\eqref{eq: Pi riccati1}` under Assumption `A3`, supporting Corollary 3.2 (`\label{coro: 2}`,
`lines 509–535`) of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of
mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- `Papers.arxiv_2412_20650.apriori_forwardRiccati1_of_isAssumptionA3`.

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

section ForwardRiccatiApriori1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma ae_inner_ge_of_forall_Ioc_average_ge {k : ℕ} {T : ℝ≥0} {t₀ t₁ δ₀ α₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ T) (hδ₀ : 0 < δ₀) {S : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hS_mem : MemDetLinfty T S)
    (havg : ∀ a b : ℝ, t₀ < a → a < b → b ≤ t₁ → b - a ≤ δ₀ →
      ∀ x : EuclideanSpace ℝ (Fin k),
        α₀ * ‖x‖ ^ 2 * (b - a) ≤ ∫ s in Ioc a b, ⟪matVecMul (S s) x, x⟫_ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ x : EuclideanSpace ℝ (Fin k),
      α₀ * ‖x‖ ^ 2 ≤ ⟪matVecMul (S t) x, x⟫_ℝ := by
  let q2eu : (Fin k → ℚ) → EuclideanSpace ℝ (Fin k) := fun q ↦ WithLp.toLp 2 (fun i ↦ (q i : ℝ))
  obtain ⟨CS, _, hCS⟩ := hS_mem.exists_ae_norm_le
  have hS_aem : AEStronglyMeasurable S (volume.restrict (Icc t₀ t₁)) := by
    by_cases ht : t₀ ≤ t₁
    · exact hS_mem.2.aestronglyMeasurable.mono_set (Icc_subset_Icc ht₀ ht₁)
    · rw [Icc_eq_empty ht, Measure.restrict_empty]
      exact aestronglyMeasurable_zero_measure S
  have hCS_sub : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ‖S t‖ ≤ CS := by
    by_cases ht : t₀ ≤ t₁
    · exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht₀ ht₁) hCS
    · rw [Icc_eq_empty ht, Measure.restrict_empty]; simp
  have hq : ∀ q : Fin k → ℚ, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      α₀ * ‖q2eu q‖ ^ 2 ≤ ⟪matVecMul (S t) (q2eu q), q2eu q⟫_ℝ := fun q ↦ by
    have hf_aem : AEStronglyMeasurable (fun s ↦ ⟪matVecMul (S s) (q2eu q), q2eu q⟫_ℝ)
        (volume.restrict (Icc t₀ t₁)) :=
      ((continuous_matVecMul.comp (continuous_id.prodMk continuous_const)).inner
        continuous_const).comp_aestronglyMeasurable hS_aem
    have hf_int : IntegrableOn (fun s ↦ ⟪matVecMul (S s) (q2eu q), q2eu q⟫_ℝ) (Icc t₀ t₁) := by
      refine (integrableOn_const (C := CS * ‖q2eu q‖ ^ 2)
        (hs := measure_Icc_lt_top.ne)).mono' hf_aem ?_
      filter_upwards [hCS_sub] with s hs
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right ((norm_matVecMul_le _ _).trans
          (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))
    exact ae_ge_of_forall_Ioc_average_ge hδ₀ hf_int fun a b ha hab hbT hba ↦
      havg a b ha hab hbT hba (q2eu q)
  filter_upwards [ae_all_iff.mpr hq] with t ht_all x
  have hx_seq : ∀ m : ℕ, ∃ q : Fin k → ℚ, ∀ i : Fin k,
      |(q i : ℝ) - x.ofLp i| < 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hq_i (i : Fin k) : ∃ r : ℚ, |(r : ℝ) - x.ofLp i| < 1 / ((m : ℝ) + 1) := by
      obtain ⟨r, _, _⟩ := exists_rat_btwn (show x.ofLp i - 1 / ((m : ℝ) + 1) <
        x.ofLp i + 1 / ((m : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨fun i ↦ (hq_i i).choose, fun i ↦ (hq_i i).choose_spec⟩
  choose qs hqs using hx_seq
  have hqs_tend : Tendsto (fun m ↦ q2eu (qs m)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun m : ℕ ↦ Real.sqrt k * (1 / ((m : ℝ) + 1)))
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      calc ∑ i : Fin k, ((qs m i : ℝ) - x.ofLp i) ^ 2
          ≤ ∑ _ : Fin k, (1 / ((m : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have h1 : |(qs m i : ℝ) - x.ofLp i| ≤ 1 / ((m : ℝ) + 1) := (hqs m i).le
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (k : ℝ) * (1 / ((m : ℝ) + 1)) ^ 2 := by simp
    · simpa using (tendsto_const_nhds (x := Real.sqrt k)).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
  have h_lhs : Tendsto (fun m ↦ α₀ * ‖q2eu (qs m)‖ ^ 2) atTop (𝓝 (α₀ * ‖x‖ ^ 2)) :=
    (tendsto_const_nhds.mul ((continuous_norm.pow 2).tendsto x)).comp hqs_tend
  have h_rhs : Tendsto (fun m ↦ ⟪matVecMul (S t) (q2eu (qs m)), q2eu (qs m)⟫_ℝ) atTop
      (𝓝 ⟪matVecMul (S t) x, x⟫_ℝ) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin k) ↦ ⟪matVecMul (S t) y, y⟫_ℝ) :=
      (continuous_matVecMul.comp (continuous_const.prodMk continuous_id)).inner continuous_id
    exact (hcont.tendsto x).comp hqs_tend
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (.of_forall fun m ↦ ht_all (qs m))

private lemma average_blockR1_ge_of_spike (hSW : IsStandardWienerFiltration ℱ W P)
    {T a b t₁ : ℝ≥0} (ha : 0 < a) (hab : a < b) (hbt₁ : b ≤ t₁) (ht₁T : t₁ ≤ T)
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    {lam ρ K_X C_err cQ cS1 cS2 : ℝ} (hρ : 0 ≤ ρ) (hKX : 0 ≤ K_X) (hCerr : 0 ≤ C_err)
    (hcQ : 0 ≤ cQ) (hcS1 : 0 ≤ cS1) (hcS2 : 0 ≤ cS2)
    (hQe : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖w.Q t‖ ≤ cQ)
    (hS1e : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖w.S1 t‖ ≤ cS1)
    (hS2e : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖w.S2 t‖ ≤ cS2)
    (hconv : ∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
      ρ * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) ≤
        forwardCostFunctional hSW T c w lam 0 u v)
    (hspike : ∀ {a' b' s₁ : ℝ≥0}, 0 < a' → a' < b' → b' ≤ s₁ → s₁ ≤ T →
      ∀ (udir : EuclideanSpace ℝ (Fin m)) (vdir : EuclideanSpace ℝ (Fin n)),
        let u₀ := spikeIoc W a' b' udir
        let v₀ := spikeIoc W a' b' vdir
        let X := forwardStateX hSW T c 0 u₀ v₀
        (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 a', X t ω = 0) ∧
        (∀ t ≤ T, expectedProcess P X t = 0) ∧
        (∫ ω, (sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) ^ 2 ∂P + expectedTimeEnergy P T X +
            ∫ ω, ‖X T ω‖ ^ 2 ∂P ≤ K_X * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2)) ∧
        (∀ M : Matrix (Fin n) (Fin n) ℝ,
          |∫ ω, ⟪matVecMul M (X s₁ ω), X s₁ ω⟫_ℝ ∂P - ⟪matVecMul M vdir, vdir⟫_ℝ| ≤
            ‖M‖ * C_err * (Real.sqrt ((s₁ : ℝ) - a') + ((s₁ : ℝ) - a')) *
              (‖udir‖ ^ 2 + ‖vdir‖ ^ 2)))
    {Q_mat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsForwardRiccati1SolOn (t₁ : ℝ) T c w lam Q_mat) {M_q : ℝ} (hMq : ‖Q_mat t₁‖ ≤ M_q)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    2 * ρ * ‖x‖ ^ 2 ≤
      ((b : ℝ) - a)⁻¹ * (∫ s in Ioc (a : ℝ) (b : ℝ),
          ⟪matVecMul (forwardRiccatiBlockR1 w s (Q_mat (t₁ : ℝ))) x, x⟫_ℝ) +
        (M_q * C_err * (Real.sqrt ((t₁ : ℝ) - a) + ((t₁ : ℝ) - a)) +
          cQ * K_X * ((t₁ : ℝ) - a) +
          2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a)) * ‖x‖ ^ 2 := by
  have := hSW.isProbabilityMeasure
  let hW := hSW.isFilteredPreBrownian
  let v₀ := spikeIoc W a b (fstOfStack x)
  let u₀ := spikeIoc W a b (sndOfStack x)
  let X₀ := forwardStateX hSW T c 0 u₀ v₀
  have hu₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) (sndOfStack x)
  have hv₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) (fstOfStack x)
  have hX₀_cont := memContinuousL2_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu₀ hv₀
  obtain ⟨hX0_left, _, hEn, hCov⟩ := hspike ha hab hbt₁ ht₁T (sndOfStack x) (fstOfStack x)
  have hSup_bd : ∫ ω, (sSup ((fun t ↦ ‖X₀ t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤
      K_X * (‖sndOfStack x‖ ^ 2 + ‖fstOfStack x‖ ^ 2) := by
    have h1 := expectedTimeEnergy_nonneg P T X₀
    have h2 : 0 ≤ ∫ ω, ‖X₀ T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hcost := closedLoop_riccati1_cost_ge hSW ha hab hbt₁ ht₁T hc hw hconv hρ hQ x
  have hrun := runningQuadForm_spike_split_Ioc hW hab hbt₁ ht₁T hw hcQ hcS1 hcS2 hQe hS1e hS2e
    hX₀_cont.memProgressiveL2 hX0_left hKX x hSup_bd hX₀_cont.2.1 hX₀_cont.2.2
  have hcov_bd := hCov (Q_mat (t₁ : ℝ))
  have hx_norm : ‖sndOfStack x‖ ^ 2 + ‖fstOfStack x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := norm_sq_stackVec (fstOfStack x) (sndOfStack x)
    rw [stackVec_fst_snd] at h
    linarith
  have herr_mono : ‖Q_mat (t₁ : ℝ)‖ * C_err * (Real.sqrt ((t₁ : ℝ) - a) + ((t₁ : ℝ) - a)) *
        ‖x‖ ^ 2 ≤
      M_q * C_err * (Real.sqrt ((t₁ : ℝ) - a) + ((t₁ : ℝ) - a)) * ‖x‖ ^ 2 := by
    have hnon : 0 ≤ C_err * (Real.sqrt ((t₁ : ℝ) - a) + ((t₁ : ℝ) - a)) * ‖x‖ ^ 2 :=
      mul_nonneg (mul_nonneg hCerr (add_nonneg (Real.sqrt_nonneg _)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hab.le.trans hbt₁))))) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hMq hnon).trans_eq' (by ring) |>.trans_eq (by ring)
  have hQ_hi : ∫ ω, ⟪matVecMul (Q_mat (t₁ : ℝ)) (X₀ t₁ ω), X₀ t₁ ω⟫_ℝ ∂P ≤
      ⟪matVecMul (Q_mat (t₁ : ℝ)) (fstOfStack x), fstOfStack x⟫_ℝ +
        M_q * C_err * (Real.sqrt ((t₁ : ℝ) - a) + ((t₁ : ℝ) - a)) * ‖x‖ ^ 2 := by
    have h1 := (abs_le.mp hcov_bd).2
    rw [hx_norm] at h1; linarith
  have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  have hR_int : IntegrableOn (fun s ↦ ⟪matVecMul (symmBlockMat (w.R11 s) (w.R12 s) (w.R22 s))
      x, x⟫_ℝ) (Ioc (a : ℝ) (b : ℝ)) := by
    have hm := memDetLinfty_symmBlockMat hw.memDetLinfty_R11 hw.memDetLinfty_R12 hw.memDetLinfty_R22
    obtain ⟨CR, _, hCR⟩ := hm.exists_ae_norm_le
    have hae : AEStronglyMeasurable (fun s ↦
        ⟪matVecMul (symmBlockMat (w.R11 s) (w.R12 s) (w.R22 s)) x, x⟫_ℝ)
        (volume.restrict (Icc (0 : ℝ) T)) :=
      ((continuous_matVecMul.comp (continuous_id.prodMk continuous_const)).inner
        continuous_const).comp_aestronglyMeasurable hm.2.aestronglyMeasurable
    have hiT : IntegrableOn (fun s ↦
        ⟪matVecMul (symmBlockMat (w.R11 s) (w.R12 s) (w.R22 s)) x, x⟫_ℝ) (Icc (0 : ℝ) T) :=
      (integrableOn_const (C := CR * ‖x‖ ^ 2) (hs := measure_Icc_lt_top.ne)).mono' hae
        (hCR.mono fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
            ((norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
            (norm_nonneg _)).trans_eq (by ring)))
    exact hiT.mono_set (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc a.coe_nonneg (NNReal.coe_le_coe.mpr (hbt₁.trans ht₁T))))
  have hC_eq : ⟪matVecMul (Q_mat (t₁ : ℝ)) (fstOfStack x), fstOfStack x⟫_ℝ =
      ((b : ℝ) - a)⁻¹ * ∫ _ in Ioc (a : ℝ) (b : ℝ),
        ⟪matVecMul (Q_mat (t₁ : ℝ)) (fstOfStack x), fstOfStack x⟫_ℝ := by
    rw [integral_const, Measure.real_def, Measure.restrict_apply .univ, univ_inter,
      Real.volume_Ioc, ENNReal.toReal_ofReal hba.le, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hba.ne', one_mul]
  have hsum_int : ((b : ℝ) - a)⁻¹ * (∫ s in Ioc (a : ℝ) (b : ℝ),
        ⟪matVecMul (symmBlockMat (w.R11 s) (w.R12 s) (w.R22 s)) x, x⟫_ℝ) +
      ⟪matVecMul (Q_mat (t₁ : ℝ)) (fstOfStack x), fstOfStack x⟫_ℝ =
      ((b : ℝ) - a)⁻¹ * ∫ s in Ioc (a : ℝ) (b : ℝ),
        ⟪matVecMul (forwardRiccatiBlockR1 w s (Q_mat (t₁ : ℝ))) x, x⟫_ℝ := by
    conv_lhs => rhs; rw [hC_eq]
    rw [← mul_add, ← integral_add hR_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      (inner_forwardRiccatiBlockR1_split x).symm
  have halg : (M_q * C_err * (Real.sqrt ((t₁ : ℝ) - a) + ((t₁ : ℝ) - a)) +
        cQ * K_X * ((t₁ : ℝ) - a) +
        2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a)) * ‖x‖ ^ 2 =
      M_q * C_err * (Real.sqrt ((t₁ : ℝ) - a) + ((t₁ : ℝ) - a)) * ‖x‖ ^ 2 +
        (cQ * K_X * ((t₁ : ℝ) - a) +
          2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a)) * ‖x‖ ^ 2 := by ring
  linarith

/-- **A priori uniform norm and left-neighborhood coercivity bounds** (`hapriori1`) for any
subinterval solution `IsForwardRiccati1SolOn t₁ T` of `\eqref{eq: Pi riccati1}` under Assumptions
`A1`–`A3`, enabling backward Carathéodory continuation in `exists_isForwardRiccati1Sol_of_apriori`.
-/
theorem apriori_forwardRiccati1_of_isAssumptionA3 (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (ha3 : IsAssumptionA3 hSW T c w) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ α₀ > 0, ∃ M₀ ≥ 0, ∃ δ₀ > 0,
      ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ P_mat : ℝ → Matrix (Fin n) (Fin n) ℝ,
        IsForwardRiccati1SolOn t₁ T c w lam P_mat → ‖P_mat t₁‖ ≤ M₀ ∧
          ∀ᵐ t ∂volume.restrict (Icc (max 0 (t₁ - δ₀)) t₁),
            ∀ x : EuclideanSpace ℝ (Fin (n + m)),
              α₀ * ‖x‖ ^ 2 ≤ ⟪matVecMul (forwardRiccatiBlockR1 w t (P_mat t₁)) x, x⟫_ℝ := by
  have := hSW.isProbabilityMeasure
  let hW := hSW.isFilteredPreBrownian
  obtain ⟨ρ, hρ, lam₀, hlam₀, h_uc⟩ := exists_forward_uniformConvex_of_isAssumptionA3 hSW hc hw ha3
  obtain ⟨K_X, hKX, C_err, hCerr, hspike⟩ := stochastic_spike_decompose hSW hc
  obtain ⟨cQ, hcQ, hQe⟩ := hw.memDetLinfty_Q.exists_ae_norm_le
  obtain ⟨cS1, hcS1, hS1e⟩ := hw.memDetLinfty_S1.exists_ae_norm_le
  obtain ⟨cS2, hcS2, hS2e⟩ := hw.memDetLinfty_S2.exists_ae_norm_le
  obtain ⟨cR11, hcR11, hR11e⟩ := hw.memDetLinfty_R11.exists_ae_norm_le
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  have hconv := (h_uc lam hlam).1
  have hlam_pos : 0 < lam := hlam₀.trans_le hlam
  let K_hi : ℝ := (lam + cQ) * K_X + 1
  let K_lo : ℝ := cR11 + 2
  let M_core : ℝ := (n : ℝ) * max K_hi K_lo
  let M₀ : ℝ := max M_core ‖lam • (1 : Matrix (Fin n) (Fin n) ℝ)‖
  have hMcore_nn : 0 ≤ M_core := by positivity
  have hM₀_nn : 0 ≤ M₀ := le_trans hMcore_nn (le_max_left _ _)
  have hsmall {A B C target s_hi : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
      (htarg : 0 < target) (hs : 0 < s_hi) :
      ∃ δ > 0, δ < s_hi ∧
        A * (Real.sqrt δ + δ) + B * δ + C * Real.sqrt δ ≤ target := by
    let K_tot : ℝ := 2 * A + B + C + 1
    have hKtot : 0 < K_tot := by positivity
    let r : ℝ := min (min 1 (target / K_tot)) (Real.sqrt (s_hi / 2))
    have hr : 0 < r := lt_min (lt_min zero_lt_one (div_pos htarg hKtot))
      (Real.sqrt_pos.mpr (half_pos hs))
    refine ⟨r ^ 2, sq_pos_of_pos hr, ?_, ?_⟩
    · have hr2 : r ^ 2 ≤ s_hi / 2 := by
        simpa only [Real.sq_sqrt (half_pos hs).le] using pow_le_pow_left₀ hr.le (min_le_right _ _) 2
      linarith
    · have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have hrt : r ≤ target / K_tot := (min_le_left _ _).trans (min_le_right _ _)
      rw [Real.sqrt_sq hr.le]
      have h1 : A * (r + r ^ 2) ≤ A * (2 * r) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hA
      have h2 : B * r ^ 2 ≤ B * r := mul_le_mul_of_nonneg_left (by nlinarith) hB
      have h3 : (2 * A + B + C) * r ≤ K_tot * r :=
        mul_le_mul_of_nonneg_right (by dsimp only [K_tot]; linarith) hr.le
      have h4 : K_tot * r ≤ target :=
        (mul_le_mul_of_nonneg_left hrt hKtot.le).trans_eq (mul_div_cancel₀ _ hKtot.ne')
      linarith
  have hnorm_pos : ∀ {s₁ : ℝ≥0}, 0 < s₁ → s₁ ≤ T →
      ∀ Q_mat : ℝ → Matrix (Fin n) (Fin n) ℝ,
        IsForwardRiccati1SolOn (s₁ : ℝ) T c w lam Q_mat → ‖Q_mat (s₁ : ℝ)‖ ≤ M_core := by
    intro s₁ hs₁0 hs₁T Q_mat hQ
    obtain ⟨δa, hδa_pos, hδa_lt, hδa_bd⟩ := hsmall
      (mul_nonneg (norm_nonneg (Q_mat (s₁ : ℝ))) hCerr) (mul_nonneg hcQ hKX)
      (by positivity : 0 ≤ 2 * (cS1 + cS2) * Real.sqrt K_X) zero_lt_one (NNReal.coe_pos.mpr hs₁0)
    let a : ℝ≥0 := ((s₁ : ℝ) - δa).toNNReal
    have ha_coe : (a : ℝ) = (s₁ : ℝ) - δa := Real.coe_toNNReal _ (by linarith)
    have ha0 : 0 < a := NNReal.coe_pos.mp (by linarith)
    have has₁ : a < s₁ := NNReal.coe_lt_coe.mp (by linarith)
    have hdiff_eq : (s₁ : ℝ) - (a : ℝ) = δa := by linarith
    have hinner_bd (vdir : EuclideanSpace ℝ (Fin n)) :
        |⟪matVecMul (Q_mat (s₁ : ℝ)) vdir, vdir⟫_ℝ| ≤ max K_hi K_lo * ‖vdir‖ ^ 2 := by
      have hhi : ⟪matVecMul (Q_mat (s₁ : ℝ)) vdir, vdir⟫_ℝ ≤ K_hi * ‖vdir‖ ^ 2 := by
        let u₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := 0
        let v₀ := spikeIoc W a s₁ vdir
        let X₀ := forwardStateX hSW T c 0 u₀ v₀
        have hu₀ : MemProgressiveL2 ℱ P T u₀ := memProgressiveL2_zero ℱ P T
        have hv₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := s₁) vdir
        have hX₀_sol := isForwardStateSol_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu₀ hv₀
        have hu₀_sp : u₀ = spikeIoc W a s₁ (0 : EuclideanSpace ℝ (Fin m)) := by
          funext t ω; simp [u₀, spikeIoc_def]
        have hsp := hspike ha0 has₁ le_rfl hs₁T (0 : EuclideanSpace ℝ (Fin m)) vdir
        rw [← hu₀_sp] at hsp
        obtain ⟨_, hEX0, hEn, hCov⟩ := hsp
        have hsq := fluct_square_completion_Ioc hSW.ae_continuous hs₁T hc hw hQ hu₀ hv₀ hX₀_sol
        dsimp only at hsq
        have h0_en : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 + ‖vdir‖ ^ 2 = ‖vdir‖ ^ 2 := by simp
        rw [h0_en] at hEn hCov
        have hRHS_nn : 0 ≤
            ∫ p in Ioc s₁ T ×ˢ univ,
              ⟪matVecMul (forwardRiccatiBlockR1 w (p.1 : ℝ) (Q_mat (p.1 : ℝ)))
                  (stackVec (v₀ p.1 p.2 - expectedProcess P v₀ p.1)
                      (u₀ p.1 p.2 - expectedProcess P u₀ p.1) +
                    matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (Q_mat (p.1 : ℝ)))⁻¹ *
                      forwardRiccatiColL1 c w (p.1 : ℝ) (Q_mat (p.1 : ℝ)))
                      (X₀ p.1 p.2 - expectedProcess P X₀ p.1)),
                stackVec (v₀ p.1 p.2 - expectedProcess P v₀ p.1)
                    (u₀ p.1 p.2 - expectedProcess P u₀ p.1) +
                  matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (Q_mat (p.1 : ℝ)))⁻¹ *
                    forwardRiccatiColL1 c w (p.1 : ℝ) (Q_mat (p.1 : ℝ)))
                    (X₀ p.1 p.2 - expectedProcess P X₀ p.1)⟫_ℝ ∂((timeMeasure T).prod P) := by
          obtain ⟨_, α₁, hα₁, hq₁⟩ := hQ.2.2.2.1
          have hmem : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P).restrict (Ioc s₁ T ×ˢ univ),
              p.1 ∈ Ioc s₁ T :=
            (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun _ h ↦ h.1
          have hae_q : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P).restrict (Ioc s₁ T ×ˢ univ),
              p.1 ∈ Ioc s₁ T → ∀ y, α₁ * ‖y‖ ^ 2 ≤
                ⟪matVecMul (forwardRiccatiBlockR1 w (p.1 : ℝ) (Q_mat (p.1 : ℝ))) y, y⟫_ℝ :=
            ((Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
              (ae_mem_Ioc_of_ae_restrict_Icc hq₁)).filter_mono (ae_mono Measure.restrict_le_self)
          refine integral_nonneg_of_ae ?_
          filter_upwards [hmem, hae_q] with p hp hqp
          exact (mul_nonneg hα₁.le (sq_nonneg _)).trans (hqp hp _)
        have hRHS2_eq0 : ∫ t in Ioc s₁ T,
            ⟪matVecMul (Q_mat (t : ℝ)) (expectedProcess P v₀ t), expectedProcess P v₀ t⟫_ℝ
              ∂(timeMeasure T) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
          rw [expectedProcess_spikeIoc hW ha0 vdir t, matVecMul_zero, inner_zero_left]
        have hT_le : lam * ∫ ω, ‖X₀ T ω - expectedProcess P X₀ T‖ ^ 2 ∂P ≤
            lam * K_X * ‖vdir‖ ^ 2 := by
          rw [hEX0 T le_rfl]
          have h1 : ∫ ω, ‖X₀ T ω‖ ^ 2 ∂P ≤ K_X * ‖vdir‖ ^ 2 := by
            have hn1 : 0 ≤ ∫ ω, (sSup ((fun t ↦ ‖X₀ t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
              integral_nonneg fun _ ↦ sq_nonneg _
            have hn2 := expectedTimeEnergy_nonneg P T X₀
            linarith
          have h2 : ∫ ω, ‖X₀ T ω - 0‖ ^ 2 ∂P = ∫ ω, ‖X₀ T ω‖ ^ 2 ∂P := by simp
          rw [h2]; exact (mul_le_mul_of_nonneg_left h1 hlam_pos.le).trans_eq (by ring)
        have hQ_le : ∫ p in Ioc s₁ T ×ˢ univ,
            runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
              (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
              (X₀ p.1 p.2 - expectedProcess P X₀ p.1)
              (v₀ p.1 p.2 - expectedProcess P v₀ p.1)
              (u₀ p.1 p.2 - expectedProcess P u₀ p.1) ∂((timeMeasure T).prod P) ≤
            cQ * K_X * ‖vdir‖ ^ 2 := by
          have hX0_p := hX₀_sol.1.memProgressiveL2
          have hQ_int : Integrable (fun p : ℝ≥0 × Ω ↦ cQ * ‖X₀ p.1 p.2‖ ^ 2)
              ((timeMeasure T).prod P) :=
            (integrable_norm_sq_prod hX0_p).const_mul cQ
          have hL_int : Integrable (fun p : ℝ≥0 × Ω ↦
              runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
                (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
                (X₀ p.1 p.2 - expectedProcess P X₀ p.1)
                (v₀ p.1 p.2 - expectedProcess P v₀ p.1)
                (u₀ p.1 p.2 - expectedProcess P u₀ p.1)) ((timeMeasure T).prod P) := by
            have hXf := hX0_p.sub hX0_p.expectedProcess
            have hvf := hv₀.sub hv₀.expectedProcess
            have huf := hu₀.sub hu₀.expectedProcess
            have iQ := (hXf.matVecMul hw.memDetLinfty_Q).2.integrable_inner (𝕜 := ℝ) hXf.2
            have iS1 := ((hvf.matVecMul hw.memDetLinfty_S1).2.integrable_inner
              (𝕜 := ℝ) hXf.2).const_mul 2
            have iS2 := ((huf.matVecMul hw.memDetLinfty_S2).2.integrable_inner
              (𝕜 := ℝ) hXf.2).const_mul 2
            have iR11 := (hvf.matVecMul hw.memDetLinfty_R11).2.integrable_inner (𝕜 := ℝ) hvf.2
            have iR12 := ((huf.matVecMul hw.memDetLinfty_R12).2.integrable_inner
              (𝕜 := ℝ) hvf.2).const_mul 2
            have iR22 := (huf.matVecMul hw.memDetLinfty_R22).2.integrable_inner (𝕜 := ℝ) huf.2
            exact ((((iQ.add iS1).add iS2).add iR11).add iR12).add iR22 |>.congr
              (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
          have hmem : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P).restrict (Ioc s₁ T ×ˢ univ),
              p.1 ∈ Ioc s₁ T :=
            (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun _ h ↦ h.1
          have haeQ : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P).restrict (Ioc s₁ T ×ˢ univ),
              ‖w.Q (p.1 : ℝ)‖ ≤ cQ :=
            ((Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
              (ae_timeMeasure_of_ae_Icc hQe)).filter_mono (ae_mono Measure.restrict_le_self)
          have hm1 : ∫ p in Ioc s₁ T ×ˢ univ,
              runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
                (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
                (X₀ p.1 p.2 - expectedProcess P X₀ p.1)
                (v₀ p.1 p.2 - expectedProcess P v₀ p.1)
                (u₀ p.1 p.2 - expectedProcess P u₀ p.1) ∂((timeMeasure T).prod P) ≤
              ∫ p in Ioc s₁ T ×ˢ univ, cQ * ‖X₀ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
            refine setIntegral_mono_ae_restrict hL_int.integrableOn hQ_int.integrableOn ?_
            filter_upwards [hmem, haeQ] with p hp hQp
            have hpT : p.1 ≤ T := hp.2
            have hv0p : v₀ p.1 p.2 = 0 := by
              simp [v₀, spikeIoc_def, show ¬ p.1 ≤ s₁ from not_le.mpr hp.1]
            have hu0p : u₀ p.1 p.2 = 0 := rfl
            have hE0p : expectedProcess P u₀ p.1 = 0 := by simp [u₀, expectedProcess_apply]
            rw [hEX0 p.1 hpT, expectedProcess_spikeIoc hW ha0 vdir p.1, hv0p, hu0p, hE0p,
              sub_zero, sub_zero, sub_zero, runningQuadForm_def]
            simp only [matVecMul_zero, inner_zero_left, inner_zero_right, mul_zero, add_zero]
            exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
              ((mul_le_mul_of_nonneg_right ((norm_matVecMul_le _ _).trans
                (mul_le_mul_of_nonneg_right hQp (norm_nonneg _))) (norm_nonneg _)).trans_eq
                  (by ring)))
          have hm2 : ∫ p in Ioc s₁ T ×ˢ univ, cQ * ‖X₀ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
              cQ * expectedTimeEnergy P T X₀ := by
            rw [integral_const_mul, expectedTimeEnergy_apply]
            exact mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (integrable_norm_sq_prod hX0_p)
                (.of_forall fun _ ↦ sq_nonneg _)) hcQ
          have hXen : expectedTimeEnergy P T X₀ ≤ K_X * ‖vdir‖ ^ 2 := by
            have hn1 : 0 ≤ ∫ ω, (sSup ((fun t ↦ ‖X₀ t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
              integral_nonneg fun _ ↦ sq_nonneg _
            have hn2 : 0 ≤ ∫ ω, ‖X₀ T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
            linarith
          exact hm1.trans (hm2.trans ((mul_le_mul_of_nonneg_left hXen hcQ).trans_eq (by ring)))
        have hP_eq : ∫ ω, ⟪matVecMul (Q_mat (s₁ : ℝ)) (X₀ s₁ ω - expectedProcess P X₀ s₁),
              X₀ s₁ ω - expectedProcess P X₀ s₁⟫_ℝ ∂P =
            ∫ ω, ⟪matVecMul (Q_mat (s₁ : ℝ)) (X₀ s₁ ω), X₀ s₁ ω⟫_ℝ ∂P := by
          rw [hEX0 s₁ hs₁T]; simp only [sub_zero]
        have hcov1 : ⟪matVecMul (Q_mat (s₁ : ℝ)) vdir, vdir⟫_ℝ ≤
            ∫ ω, ⟪matVecMul (Q_mat (s₁ : ℝ)) (X₀ s₁ ω), X₀ s₁ ω⟫_ℝ ∂P + 1 * ‖vdir‖ ^ 2 := by
          have h1 := (abs_le.mp (hCov (Q_mat (s₁ : ℝ)))).1
          have h2 : ‖Q_mat (s₁ : ℝ)‖ * C_err * (Real.sqrt δa + δa) ≤ 1 := by
            have hn1 : 0 ≤ cQ * K_X * δa := mul_nonneg (mul_nonneg hcQ hKX) hδa_pos.le
            have hn2 : 0 ≤ 2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt δa := by positivity
            linarith
          have h3 : ‖Q_mat (s₁ : ℝ)‖ * C_err * (Real.sqrt ((s₁ : ℝ) - a) + ((s₁ : ℝ) - a)) *
              ‖vdir‖ ^ 2 ≤ 1 * ‖vdir‖ ^ 2 := by
            rw [hdiff_eq]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          linarith
        dsimp only [K_hi]; linarith
      have hlo : -K_lo * ‖vdir‖ ^ 2 ≤ ⟪matVecMul (Q_mat (s₁ : ℝ)) vdir, vdir⟫_ℝ := by
        let x := stackVec vdir (0 : EuclideanSpace ℝ (Fin m))
        have havg := average_blockR1_ge_of_spike hSW ha0 has₁ le_rfl hs₁T hc hw hρ.le hKX hCerr
          hcQ hcS1 hcS2 hQe hS1e hS2e hconv hspike hQ le_rfl x
        have hx_norm : ‖x‖ ^ 2 = ‖vdir‖ ^ 2 := by
          simp [x, norm_sq_stackVec]
        have hfst : fstOfStack x = vdir := fstOfStack_stackVec _ _
        have hsnd : sndOfStack x = 0 := sndOfStack_stackVec _ _
        have herr_le : (‖Q_mat (s₁ : ℝ)‖ * C_err * (Real.sqrt ((s₁ : ℝ) - a) + ((s₁ : ℝ) - a)) +
              cQ * K_X * ((s₁ : ℝ) - a) +
              2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt ((s₁ : ℝ) - a)) * ‖x‖ ^ 2 ≤
            1 * ‖vdir‖ ^ 2 := by
          rw [hdiff_eq, hx_norm]
          exact mul_le_mul_of_nonneg_right hδa_bd (sq_nonneg _)
        have hba : (0 : ℝ) < (s₁ : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr has₁)
        have havg_le : ((s₁ : ℝ) - a)⁻¹ * ∫ s in Ioc (a : ℝ) (s₁ : ℝ),
              ⟪matVecMul (forwardRiccatiBlockR1 w s (Q_mat (s₁ : ℝ))) x, x⟫_ℝ ≤
            cR11 * ‖vdir‖ ^ 2 + ⟪matVecMul (Q_mat (s₁ : ℝ)) vdir, vdir⟫_ℝ := by
          have hsub : Ioc (a : ℝ) (s₁ : ℝ) ⊆ Icc (0 : ℝ) T :=
            Ioc_subset_Icc_self.trans (Icc_subset_Icc a.coe_nonneg (NNReal.coe_le_coe.mpr hs₁T))
          have hmR := memDetLinfty_forwardRiccatiBlockR1 hw (memDetLinfty_const T (Q_mat (s₁ : ℝ)))
          have haeL : AEStronglyMeasurable (fun s ↦
              ⟪matVecMul (forwardRiccatiBlockR1 w s (Q_mat (s₁ : ℝ))) x, x⟫_ℝ)
              (volume.restrict (Icc (0 : ℝ) T)) :=
            ((continuous_matVecMul.comp (continuous_id.prodMk continuous_const)).inner
              continuous_const).comp_aestronglyMeasurable hmR.2.aestronglyMeasurable
          obtain ⟨CR, _, hCR⟩ := hmR.exists_ae_norm_le
          have hiT : IntegrableOn (fun s ↦
              ⟪matVecMul (forwardRiccatiBlockR1 w s (Q_mat (s₁ : ℝ))) x, x⟫_ℝ)
              (Icc (0 : ℝ) T) :=
            (integrableOn_const (C := CR * ‖x‖ ^ 2) (hs := measure_Icc_lt_top.ne)).mono' haeL
              (hCR.mono fun s hs ↦ by
                rw [Real.norm_eq_abs]
                exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
                  ((norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
                  (norm_nonneg _)).trans_eq (by ring)))
          have hiL : IntegrableOn (fun s ↦
              ⟪matVecMul (forwardRiccatiBlockR1 w s (Q_mat (s₁ : ℝ))) x, x⟫_ℝ)
              (Ioc (a : ℝ) (s₁ : ℝ)) := hiT.mono_set hsub
          have hae_bd : ∀ᵐ s ∂volume.restrict (Ioc (a : ℝ) (s₁ : ℝ)),
              ⟪matVecMul (forwardRiccatiBlockR1 w s (Q_mat (s₁ : ℝ))) x, x⟫_ℝ ≤
                cR11 * ‖vdir‖ ^ 2 + ⟪matVecMul (Q_mat (s₁ : ℝ)) vdir, vdir⟫_ℝ := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hR11e] with s hs
            rw [inner_forwardRiccatiBlockR1_split x, hfst]
            conv_lhs => lhs; rw [← stackVec_fst_snd x, hfst, hsnd]
            rw [inner_symmBlockMat_stackVec]
            simp only [matVecMul_zero, inner_zero_left, inner_zero_right, mul_zero, add_zero]
            have h1 : ⟪matVecMul (w.R11 s) vdir, vdir⟫_ℝ ≤ cR11 * ‖vdir‖ ^ 2 := by
              exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
                ((mul_le_mul_of_nonneg_right ((norm_matVecMul_le _ _).trans
                  (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) (norm_nonneg _)).trans_eq
                    (by ring)))
            linarith
          have hm_le := setIntegral_mono_ae_restrict hiL
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hae_bd
          rw [integral_const, Measure.real_def, Measure.restrict_apply .univ, univ_inter,
            Real.volume_Ioc, ENNReal.toReal_ofReal hba.le, smul_eq_mul] at hm_le
          have hmul := mul_le_mul_of_nonneg_left hm_le (inv_nonneg.mpr hba.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at hmul
        have hnn : 0 ≤ 2 * ρ * ‖vdir‖ ^ 2 := by positivity
        have hv2 : 0 ≤ ‖vdir‖ ^ 2 := sq_nonneg _
        rw [hx_norm] at havg herr_le
        have h1v : 1 * ‖vdir‖ ^ 2 = ‖vdir‖ ^ 2 := one_mul _
        have hKlo_eq : -K_lo * ‖vdir‖ ^ 2 = -(cR11 * ‖vdir‖ ^ 2) - 2 * ‖vdir‖ ^ 2 := by
          dsimp only [K_lo]; ring
        rw [hKlo_eq]; linarith
      rw [abs_le]
      have hKlo : -(max K_hi K_lo * ‖vdir‖ ^ 2) ≤ -K_lo * ‖vdir‖ ^ 2 := by
        nlinarith [le_max_right K_hi K_lo, sq_nonneg ‖vdir‖]
      exact ⟨hKlo.trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_left K_hi K_lo) (sq_nonneg _))⟩
    exact norm_le_of_isSymm_inner_le (hQ.2.1 (s₁ : ℝ) ⟨le_rfl, NNReal.coe_le_coe.mpr hs₁T⟩)
      (by positivity) hinner_bd
  obtain ⟨δ₀, hδ₀_pos, _, hδ₀_bd⟩ := hsmall (mul_nonneg hM₀_nn hCerr) (mul_nonneg hcQ hKX)
    (by positivity : 0 ≤ 2 * (cS1 + cS2) * Real.sqrt K_X) hρ zero_lt_one
  refine ⟨ρ, hρ, M₀, hM₀_nn, δ₀, hδ₀_pos, fun t₁ ht₁ P_mat hP ↦ ?_⟩
  have hnorm_t₁ : ‖P_mat t₁‖ ≤ M₀ := by
    rcases ht₁.1.eq_or_lt with rfl | ht₁_pos
    · by_cases hT0 : T = 0
      · have hPt : P_mat 0 = lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          simpa [hT0] using hP.2.2.1
        rw [hPt]; exact le_max_right _ _
      · have hTpos : (0 : ℝ) < T := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
        let s_seq : ℕ → ℝ := fun k ↦ min (T : ℝ) (1 / ((k : ℝ) + 1))
        have hs_bd (k : ℕ) : ‖P_mat (s_seq k)‖ ≤ M₀ := by
          have hs_pos : 0 < s_seq k := lt_min hTpos (by positivity)
          have hs_le : s_seq k ≤ T := min_le_left _ _
          let sNN : ℝ≥0 := (s_seq k).toNNReal
          have hs_eq : (sNN : ℝ) = s_seq k := Real.coe_toNNReal _ hs_pos.le
          have hP_sub : IsForwardRiccati1SolOn (sNN : ℝ) T c w lam P_mat := by
            rw [hs_eq]; exact hP.mono_left hs_pos.le hs_le
          have h1 := hnorm_pos (NNReal.coe_pos.mp (hs_eq ▸ hs_pos))
            (NNReal.coe_le_coe.mp (hs_eq ▸ hs_le)) P_mat hP_sub
          rw [hs_eq] at h1
          exact h1.trans (le_max_left _ _)
        have hs_tend : Tendsto s_seq atTop (𝓝 (0 : ℝ)) := by
          have ht1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [s_seq, min_eq_right hTpos.le] using (tendsto_const_nhds (x := (T : ℝ))).min ht1
        have hcont : ContinuousWithinAt (fun s ↦ ‖P_mat s‖) (Icc (0 : ℝ) T) 0 :=
          ((uIcc_of_le T.coe_nonneg ▸ hP.1.continuousOn).norm) 0 ⟨le_rfl, T.coe_nonneg⟩
        have htend_norm : Tendsto (fun k ↦ ‖P_mat (s_seq k)‖) atTop (𝓝 ‖P_mat 0‖) :=
          hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
            (.of_forall fun k ↦ ⟨le_min hTpos.le (by positivity), min_le_left _ _⟩))
        exact le_of_tendsto htend_norm (.of_forall hs_bd)
    · let t₁NN : ℝ≥0 := t₁.toNNReal
      have ht₁_eq : (t₁NN : ℝ) = t₁ := Real.coe_toNNReal _ ht₁_pos.le
      have hP' : IsForwardRiccati1SolOn (t₁NN : ℝ) T c w lam P_mat := by rwa [ht₁_eq]
      have h1 := hnorm_pos (NNReal.coe_pos.mp (ht₁_eq ▸ ht₁_pos))
        (NNReal.coe_le_coe.mp (ht₁_eq ▸ ht₁.2)) P_mat hP'
      rw [ht₁_eq] at h1
      exact h1.trans (le_max_left _ _)
  refine ⟨hnorm_t₁, ?_⟩
  rcases ht₁.1.eq_or_lt with rfl | ht₁_pos
  · have hmax : max (0 : ℝ) (0 - δ₀) = 0 := max_eq_left (by linarith)
    have h0 : volume.restrict (Icc (max (0 : ℝ) (0 - δ₀)) 0) = 0 := by
      rw [hmax, Icc_self, Measure.restrict_eq_zero, measure_singleton]
    rw [h0]; simp
  · let t₁NN : ℝ≥0 := t₁.toNNReal
    have ht₁_eq : (t₁NN : ℝ) = t₁ := Real.coe_toNNReal _ ht₁_pos.le
    have ht₁T : t₁NN ≤ T := NNReal.coe_le_coe.mp (ht₁_eq ▸ ht₁.2)
    have hP' : IsForwardRiccati1SolOn (t₁NN : ℝ) T c w lam P_mat := by rwa [ht₁_eq]
    have hP_norm' : ‖P_mat (t₁NN : ℝ)‖ ≤ M₀ := by rwa [ht₁_eq]
    refine ae_inner_ge_of_forall_Ioc_average_ge (le_max_left 0 (t₁ - δ₀)) ht₁.2 hδ₀_pos
      (memDetLinfty_forwardRiccatiBlockR1 hw (memDetLinfty_const T (P_mat t₁)))
      fun a b ha hab hbt₁ _ x ↦ ?_
    have ha_pos : 0 < a := (le_max_left 0 (t₁ - δ₀)).trans_lt ha
    have ha_gt : t₁ - δ₀ < a := (le_max_right 0 (t₁ - δ₀)).trans_lt ha
    let aNN : ℝ≥0 := a.toNNReal; let bNN : ℝ≥0 := b.toNNReal
    have ha_eq : (aNN : ℝ) = a := Real.coe_toNNReal _ ha_pos.le
    have hb_eq : (bNN : ℝ) = b := Real.coe_toNNReal _ (ha_pos.trans hab).le
    have haNN_pos : 0 < aNN := NNReal.coe_pos.mp (ha_eq ▸ ha_pos)
    have habNN : aNN < bNN := NNReal.coe_lt_coe.mp (by rw [ha_eq, hb_eq]; exact hab)
    have hbt₁NN : bNN ≤ t₁NN := NNReal.coe_le_coe.mp (by rw [hb_eq, ht₁_eq]; exact hbt₁)
    have havg := average_blockR1_ge_of_spike hSW haNN_pos habNN hbt₁NN ht₁T hc hw hρ.le hKX hCerr
      hcQ hcS1 hcS2 hQe hS1e hS2e hconv hspike hP' hP_norm' x
    rw [ht₁_eq, ha_eq, hb_eq] at havg
    have hta_le : t₁ - a ≤ δ₀ := by linarith
    have hta_nn : 0 ≤ t₁ - a := by linarith
    have hsqrt_le : Real.sqrt (t₁ - a) ≤ Real.sqrt δ₀ := Real.sqrt_le_sqrt hta_le
    have herr_le : M₀ * C_err * (Real.sqrt (t₁ - a) + (t₁ - a)) +
        cQ * K_X * (t₁ - a) + 2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt (t₁ - a) ≤ ρ := by
      have h1 : M₀ * C_err * (Real.sqrt (t₁ - a) + (t₁ - a)) ≤
          M₀ * C_err * (Real.sqrt δ₀ + δ₀) :=
        mul_le_mul_of_nonneg_left (add_le_add hsqrt_le hta_le) (mul_nonneg hM₀_nn hCerr)
      have h2 : cQ * K_X * (t₁ - a) ≤ cQ * K_X * δ₀ :=
        mul_le_mul_of_nonneg_left hta_le (mul_nonneg hcQ hKX)
      have h3 : 2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt (t₁ - a) ≤
          2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt δ₀ :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      linarith
    have herr_x : (M₀ * C_err * (Real.sqrt (t₁ - a) + (t₁ - a)) +
          cQ * K_X * (t₁ - a) + 2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt (t₁ - a)) *
          ‖x‖ ^ 2 ≤ ρ * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right herr_le (sq_nonneg _)
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have havg' : ρ * ‖x‖ ^ 2 ≤
        (b - a)⁻¹ * ∫ s in Ioc a b, ⟪matVecMul (forwardRiccatiBlockR1 w s (P_mat t₁)) x, x⟫_ℝ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left havg' hba_pos.le
    rw [← mul_assoc (b - a) (b - a)⁻¹, mul_inv_cancel₀ hba_pos.ne', one_mul] at hmul
    exact hmul.trans_eq' (by ring)

end ForwardRiccatiApriori1

end Papers.arxiv_2412_20650

end
