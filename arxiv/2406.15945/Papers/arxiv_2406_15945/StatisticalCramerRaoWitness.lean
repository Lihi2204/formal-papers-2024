module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v1), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.InformationTheory.FisherInformation.Score.ProperComplexGaussian
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import Papers.arxiv_2406_15945.StatisticalCramerRao

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Statistical Cramér–Rao Attainment Witness on `vecSignalMeanVec`

This module constructs an explicit joint non-vacuity and exact Cramér–Rao attainment witness on
`vecSignalMeanVec 4 2 2 8` with half-space isotropic antenna pattern
$F(\theta, l) = \sqrt{2}\,\mathbf{1}_{\cos(\theta - \phi_l) \ge 0}$ at
$\boldsymbol{\zeta} = (\pi / 2, 1, 0)$ and noise variance $\sigma^2 = 1$, establishing both
$3$-parameter multivariate attainment (`cramerRaoBoundGeneral`) and $1$-parameter known-nuisance
attainment in canonical `TauCeti.Probability` and
`PaperLib.InformationTheory.FisherInformation` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section III.A: `\label{eq_FIM}`,
  jointly inhabited on the $L = 4$ multi-sector IS observation law `signalMeasure`.
-/

public section

namespace Papers.arxiv_2406_15945

open Filter MeasureTheory
open scoped ComplexOrder ENNReal InnerProductSpace Matrix ComplexConjugate Topology

/-! ### Joint Non-Vacuity and Exact Attainment Witness on `vecSignalMeanVec` -/

private lemma integral_re_star_mul_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a m m₀ : ι → ℂ) (C : Matrix ι ι ℂ) :
    ∫ z, (∑ i : ι, (star (a i) * (z i - m₀ i)).re)
        ∂TauCeti.Probability.properComplexGaussianMeasure m C =
      ∑ i : ι, (star (a i) * (m i - m₀ i)).re := by
  set P := TauCeti.Probability.properComplexGaussianMeasure m C
  have hid : Integrable (id : (ι → ℂ) → (ι → ℂ)) P := by
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ ↦
      ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m C j 2
        (by simp)).integrable one_le_two).norm) aestronglyMeasurable_id (ae_of_all _ fun z ↦ ?_)
    rw [id_eq, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact fun j ↦ Finset.single_le_sum (fun k _ ↦ norm_nonneg (z k)) (Finset.mem_univ j)
  have hproj : ∀ i : ι, ∫ z, z i ∂P = m i := fun i ↦ by
    have hev := (ContinuousLinearMap.proj (R := ℝ) i : (ι → ℂ) →L[ℝ] ℂ).integral_comp_comm hid
    change ∫ z, z i ∂P = (ContinuousLinearMap.proj (R := ℝ) i : (ι → ℂ) →L[ℝ] ℂ) (∫ z, z ∂P)
      at hev
    rw [hev, TauCeti.Probability.integral_id_properComplexGaussianMeasure]; rfl
  have hterm : ∀ i : ι, Integrable (fun z : ι → ℂ ↦ (star (a i) * (z i - m₀ i)).re) P :=
    fun i ↦ (Complex.reCLM.comp_memLp'
      (((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m C i 2 (by simp)).sub
        (memLp_const (m₀ i))).const_mul (star (a i)))).integrable one_le_two
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_c : Integrable (fun z : ι → ℂ ↦ star (a i) * (z i - m₀ i)) P :=
    (((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m C i 2 (by simp)).sub
      (memLp_const (m₀ i))).const_mul (star (a i))).integrable one_le_two
  have hint_z : Integrable (fun z : ι → ℂ ↦ z i) P :=
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m C i 2 (by simp)).integrable
      one_le_two
  change ∫ z, Complex.reCLM (star (a i) * (z i - m₀ i)) ∂P = _
  rw [Complex.reCLM.integral_comp_comm hint_c, Complex.reCLM_apply, integral_const_mul,
    integral_sub hint_z (integrable_const (m₀ i)), integral_const, probReal_univ, one_smul,
    hproj i]

private lemma sector4_pi_div_two_trig :
    (0 < Real.cos (Real.pi / 2 - sectorAngle 4 1) ∧
      Real.cos (Real.pi / 2 - sectorAngle 4 2) < 0 ∧
      Real.cos (Real.pi / 2 - sectorAngle 4 3) < 0 ∧
      0 < Real.cos (Real.pi / 2 - sectorAngle 4 4)) ∧
    Real.sin (Real.pi / 2 - sectorAngle 4 1) = -(Real.sqrt 2 / 2) ∧
    Real.sin (Real.pi / 2 - sectorAngle 4 4) = Real.sqrt 2 / 2 ∧
    Real.cos (Real.pi / 2 - sectorAngle 4 1) = Real.sqrt 2 / 2 ∧
    Real.cos (Real.pi / 2 - sectorAngle 4 4) = Real.sqrt 2 / 2 ∧
    sectorInradiusFactor 4 = 1 / 2 := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : Real.pi / 2 - sectorAngle 4 1 = -(Real.pi / 4) := by
    rw [sectorAngle_def]; push_cast; ring
  have h2 : Real.pi / 2 - sectorAngle 4 2 = Real.pi / 4 - Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have h3 : Real.pi / 2 - sectorAngle 4 3 = -(Real.pi / 4) - Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have h4 : Real.pi / 2 - sectorAngle 4 4 = Real.pi / 4 - 2 * Real.pi := by
    rw [sectorAngle_def]; push_cast; ring
  have hinr : sectorInradiusFactor 4 = 1 / 2 := by
    rw [sectorInradiusFactor_eq_one_div_two_tan (by decide)]; push_cast
    rw [Real.tan_pi_div_four]; norm_num
  refine ⟨⟨by rw [h1, Real.cos_neg]; exact hc, by rw [h2, Real.cos_sub_pi]; linarith,
    by rw [h3, Real.cos_sub_pi, Real.cos_neg]; linarith,
    by rw [h4, Real.cos_sub_two_pi]; exact hc⟩,
    by rw [h1, Real.sin_neg, Real.sin_pi_div_four],
    by rw [h4, Real.sin_sub_two_pi, Real.sin_pi_div_four],
    by rw [h1, Real.cos_neg, Real.cos_pi_div_four],
    by rw [h4, Real.cos_sub_two_pi, Real.cos_pi_div_four], hinr⟩

/-- Joint non-vacuity and exact Cramér–Rao attainment witness on `vecSignalMeanVec 4 2 2 8` with
half-space isotropic pattern $F(\theta, l) = \sqrt{2}\,\mathbf{1}_{\cos(\theta - \phi_l) \ge 0}$
at $\boldsymbol{\zeta} = (\pi / 2, 1, 0)$ and $\sigma^2 = 1$, exhibiting both $3$-parameter and
$1$-parameter exact Cramér–Rao attainment. -/
theorem exists_signalModel_cramerRao_attained_vecSignalMeanVec :
    let F : ℝ → ℕ → ℝ :=
      fun t l ↦ if 0 ≤ Real.cos (t - sectorAngle 4 l) then Real.sqrt 2 else 0
    let μ_fn : ℝ → SignalObsIdx 4 2 8 → ℂ :=
      vecSignalMeanVec 4 2 2 8 F F (fun _ q m ↦ periodicDftSignal 1 4 2 q m)
    let ζ : Fin 3 → ℝ := ![Real.pi / 2, 1, 0]
    ∃ (dμ : SignalObsIdx 4 2 8 → ℂ)
      (S : (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 (signalMeasure 1 μ_fn ζ))
      (T_3d : (SignalObsIdx 4 2 8 → ℂ) → Fin 3 → ℝ)
      (T_1d : (SignalObsIdx 4 2 8 → ℂ) → ℝ),
      (∀ p, HasDerivAt (fun t ↦ μ_fn t p) (dμ p) (Real.pi / 2)) ∧
      InformationTheory.HasLinearScoreOpAt (signalMeasure 1 μ_fn) ζ S ∧
      (InformationTheory.fisherMatrix S).PosDef ∧
      InformationTheory.fisherMatrix S = fimMatrix 1 1 (μ_fn (Real.pi / 2)) dμ ∧
      0 < cramerRaoBoundGeneral 1 1 (μ_fn (Real.pi / 2)) dμ ∧
      (∀ a : Fin 3, Measurable (fun z ↦ T_3d z a)) ∧
      (∀ a k : Fin 3, ∀ᶠ t in 𝓝 (0 : ℝ),
        MemLp (fun z ↦ T_3d z a) 2
          (signalMeasure 1 μ_fn (ζ + t • (Pi.single k (1 : ℝ) : Fin 3 → ℝ)))) ∧
      (∀ a k : Fin 3, ContinuousAt
        (fun t : ℝ ↦ ∫ z, T_3d z a ^ 2
          ∂signalMeasure 1 μ_fn (ζ + t • (Pi.single k (1 : ℝ) : Fin 3 → ℝ))) 0) ∧
      (∀ a : Fin 3, ∫ z, T_3d z a ∂signalMeasure 1 μ_fn ζ = ζ a) ∧
      (∀ a k : Fin 3, HasDerivAt
        (fun t : ℝ ↦ ∫ z, T_3d z a
          ∂signalMeasure 1 μ_fn (ζ + t • (Pi.single k (1 : ℝ) : Fin 3 → ℝ)))
        (if a = k then 1 else 0) 0) ∧
      ProbabilityTheory.variance (fun z ↦ T_3d z 0) (signalMeasure 1 μ_fn ζ) =
        cramerRaoBoundGeneral 1 1 (μ_fn (Real.pi / 2)) dμ ∧
      T_1d = InformationTheory.properComplexGaussianLocalEstimator
        (μ_fn (Real.pi / 2)) dμ (Real.pi / 2) ∧
      Measurable T_1d ∧
      (∀ t : ℝ, MemLp T_1d 2 (signalMeasure 1 μ_fn ![t, 1, 0])) ∧
      ContinuousAt (fun t ↦ ∫ z, T_1d z ^ 2 ∂signalMeasure 1 μ_fn ![t, 1, 0]) (Real.pi / 2) ∧
      ∫ z, T_1d z ∂signalMeasure 1 μ_fn ![Real.pi / 2, 1, 0] = Real.pi / 2 ∧
      HasDerivAt (fun t ↦ ∫ z, T_1d z ∂signalMeasure 1 μ_fn ![t, 1, 0]) 1 (Real.pi / 2) ∧
      ProbabilityTheory.variance T_1d (signalMeasure 1 μ_fn ![Real.pi / 2, 1, 0]) =
        ((2 / 1) * ∑ p, ‖dμ p‖ ^ 2)⁻¹ := by
  intro F μ_fn ζ
  set X : ℕ → ℕ → Fin 2 → ℂ := fun _ q m ↦ periodicDftSignal 1 4 2 q m
  set dμ : SignalObsIdx 4 2 8 → ℂ := fun p ↦ deriv (fun t ↦ μ_fn t p) (Real.pi / 2)
  let e : Fin 3 → Fin 3 → ℝ := fun k ↦ Pi.single k (1 : ℝ)
  let m_of : (Fin 3 → ℝ) → SignalObsIdx 4 2 8 → ℂ := fun ζ' p ↦
    signalParamMean μ_fn (ζ' 0) (ζ' 1) (ζ' 2) p
  obtain ⟨⟨hc1, hc2, hc3, hc4⟩, hsin1, hsin4, hcos1, hcos4, hinr⟩ := sector4_pi_div_two_trig
  have hdF : ∀ l ∈ Finset.Icc 1 4, HasDerivAt (fun t ↦ F t l) 0 (Real.pi / 2) := by
    intro l hl
    have hc : ∀ l : ℕ, Continuous (fun t : ℝ ↦ Real.cos (t - sectorAngle 4 l)) :=
      fun l ↦ Real.continuous_cos.comp (continuous_id.sub continuous_const)
    have hnh : (fun t ↦ F t l) =ᶠ[𝓝 (Real.pi / 2)] fun _ ↦ F (Real.pi / 2) l := by
      have hl' : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by simp only [Finset.mem_Icc] at hl; omega
      rcases hl' with rfl | rfl | rfl | rfl
      · filter_upwards [continuousAt_const.eventually_lt (hc 1).continuousAt hc1] with t ht
        simp [F, ht.le, hc1.le]
      · filter_upwards [(hc 2).continuousAt.eventually_lt continuousAt_const hc2] with t ht
        simp [F, not_le.mpr ht, not_le.mpr hc2]
      · filter_upwards [(hc 3).continuousAt.eventually_lt continuousAt_const hc3] with t ht
        simp [F, not_le.mpr ht, not_le.mpr hc3]
      · filter_upwards [continuousAt_const.eventually_lt (hc 4).continuousAt hc4] with t ht
        simp [F, ht.le, hc4.le]
    exact (hasDerivAt_const (Real.pi / 2) (F (Real.pi / 2) l)).congr_of_eventuallyEq hnh
  have hμ_deriv : ∀ p : SignalObsIdx 4 2 8, HasDerivAt (fun t ↦ μ_fn t p) (dμ p) (Real.pi / 2) :=
    fun p ↦ by
      have htx := hasDerivAt_txCodebookVec 4 2 8 F (fun _ _ ↦ 0) X (Real.pi / 2) hdF p.1
      have hrx := hasDerivAt_patternWeightedRxSector 4 2 (p.2.1.1 + 1) F (fun _ _ ↦ 0)
        (Real.pi / 2) (hdF _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) p.2.2
      have hfun : (fun t ↦ μ_fn t p) = (fun t ↦ txCodebookVec 4 2 8 F X t p.1) *
          (fun t ↦ patternWeightedRxSector 4 2 (p.2.1.1 + 1) F t p.2.2) :=
        funext fun t ↦ by dsimp [μ_fn]; rw [vecSignalMeanVec_eq_mul, rxPatternVec_def]
      have hder := htx.mul hrx; rw [← hfun] at hder; simpa [dμ, hder.deriv] using hder
  have hF_vals : F (Real.pi / 2) 1 = Real.sqrt 2 ∧ F (Real.pi / 2) 2 = 0 ∧
      F (Real.pi / 2) 3 = 0 ∧ F (Real.pi / 2) 4 = Real.sqrt 2 :=
    ⟨by simp [F, hc1.le], by simp [F, not_le.mpr hc2], by simp [F, not_le.mpr hc3],
      by simp [F, hc4.le]⟩
  set tx : Fin 8 → ℂ := fun q ↦ txCodebookVec 4 2 8 F X (Real.pi / 2) q
  set dtx : Fin 8 → ℂ := fun q ↦ deriv (fun t ↦ txCodebookVec 4 2 8 F X t q) (Real.pi / 2)
  set rx : Fin 4 × Fin 2 → ℂ := fun r ↦ rxPatternVec 4 2 F (Real.pi / 2) r
  set drx : Fin 4 × Fin 2 → ℂ := fun r ↦ deriv (fun t ↦ rxPatternVec 4 2 F t r) (Real.pi / 2)
  have h_tx_pos : 0 < ∑ q : Fin 8, ‖tx q‖ ^ 2 := by
    have hpow : (∑ q : Fin 8, ‖tx q‖ ^ 2) = probingPowerExact 1 4 2 F (Real.pi / 2) := by
      have hq : ∀ q : Fin 8, tx q = ∑ l ∈ Finset.Icc 1 4, ∑ m : Fin 2,
          star (patternWeightedTxSector 4 2 l F (Real.pi / 2) m) *
            periodicDftSignal 1 4 2 q m := fun q ↦ by
        simp only [tx, txCodebookVec_def, X]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp_rw [hq]
      exact periodicDftSignal_probingPower_eq 1 zero_le_one 4 2 (by decide) (by decide) F _
    rw [hpow, probingPowerExact_def, one_mul]
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ 0, ?_⟩
    rw [show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, patternWeightedTxSector_def,
      hF_vals.1, hF_vals.2.1, hF_vals.2.2.1, hF_vals.2.2.2, Complex.ofReal_zero, zero_mul,
      zero_add]
    rw [← mul_add, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_))
    have h_ang : star (txSteeringSector 4 2 1 (Real.pi / 2) 0) *
        txSteeringSector 4 2 4 (Real.pi / 2) 0 =
        Complex.exp (((Real.pi * (Real.sqrt 2 / 2)) : ℝ) * Complex.I) := by
      change (starRingEnd ℂ) _ * _ = _
      rw [txSteeringSector_eq_exp_local, txSteeringSector_eq_exp_local,
        ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_neg, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal,
        localElemY_def, Fin.val_zero, Nat.cast_ofNat, hsin1, hsin4, hcos1, hcos4, hinr]
      push_cast; ring
    have hmul : star (txSteeringSector 4 2 1 (Real.pi / 2) 0) *
        txSteeringSector 4 2 4 (Real.pi / 2) 0 = -1 := by
      rw [eq_neg_of_add_eq_zero_right h0, mul_neg]
      have h1 : star (txSteeringSector 4 2 1 (Real.pi / 2) 0) *
          txSteeringSector 4 2 1 (Real.pi / 2) 0 = 1 := by
        apply Complex.ext
        · simp only [Fin.isValue, RCLike.star_def, Complex.mul_re, Complex.conj_re,
            Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.one_re]
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_txSteeringSector]
          norm_num
        · simp [Complex.mul_im]; ring
      rw [h1]
    have hs2_lt : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hsin_pos : 0 < Real.sin (Real.pi * (Real.sqrt 2 / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have him := congrArg Complex.im (h_ang.symm.trans hmul)
    rw [Complex.exp_ofReal_mul_I_im, Complex.neg_im, Complex.one_im] at him
    linarith
  have h_rx_pos : 0 < ∑ r : Fin 4 × Fin 2, ‖rx r‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨0, Finset.mem_univ 0, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨0, Finset.mem_univ 0, by simp [rx, rxPatternVec_def, hF_vals.1]⟩⟩
  have h_drx_pos : 0 < ∑ r : Fin 4 × Fin 2, ‖drx r‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨0, Finset.mem_univ 0, ?_⟩
    have h1 : ∀ m : Fin 2, drx (0, m) =
        (F (Real.pi / 2) 1 : ℂ) * deriv (fun t ↦ rxSteeringSector 4 2 1 t m) (Real.pi / 2) :=
      fun m ↦ by
        simp only [drx, rxPatternVec_def, Fin.val_zero, zero_add]
        rw [deriv_patternWeightedRxSector 4 2 1 F (fun _ _ ↦ 0) (Real.pi / 2)
          (hdF 1 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)) m]; simp
    simp_rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum,
      hF_vals.1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sum_norm_deriv_rxSteeringSector_sq,
      hinr, hsin1]
    have h_in : 0 < (((2 : ℕ) : ℝ) ^ 3 - (2 : ℕ)) / 12 *
        Real.cos (Real.pi / 2 - sectorAngle 4 1) ^ 2 +
        ((2 : ℕ) : ℝ) ^ 3 * (1 / 2) ^ 2 * (-(Real.sqrt 2 / 2)) ^ 2 := by positivity
    exact mul_pos (by norm_num) (mul_pos (sq_pos_of_pos Real.pi_pos) h_in)
  have h_crx_zero : ∑ r : Fin 4 × Fin 2, star (drx r) * rx r = 0 := by
    rw [Fintype.sum_prod_type]
    have hsec : ∀ i : Fin 4, (∑ m : Fin 2, star (drx (i, m)) * rx (i, m)) =
        ((F (Real.pi / 2) (i.1 + 1)) ^ 2 : ℂ) * (Complex.I * (Real.pi : ℂ) *
          ((((2 : ℕ) : ℝ) ^ 2 * sectorInradiusFactor 4 *
            Real.sin (Real.pi / 2 - sectorAngle 4 (i.1 + 1)) : ℝ) : ℂ)) := fun i ↦ by
      have hterm : ∀ m : Fin 2, star (drx (i, m)) * rx (i, m) =
          ((F (Real.pi / 2) (i.1 + 1)) ^ 2 : ℂ) *
            (star (deriv (fun t ↦ rxSteeringSector 4 2 (i.1 + 1) t m) (Real.pi / 2)) *
              rxSteeringSector 4 2 (i.1 + 1) (Real.pi / 2) m) := fun m ↦ by
        simp only [drx, rx, rxPatternVec_def]
        rw [deriv_patternWeightedRxSector 4 2 (i.1 + 1) F (fun _ _ ↦ 0) (Real.pi / 2)
          (hdF _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) m, patternWeightedRxSector_def]
        simp only [Complex.ofReal_zero, zero_mul, zero_add, star_mul, Complex.star_def,
          Complex.conj_ofReal]; ring
      simp_rw [hterm, ← Finset.mul_sum, sum_star_deriv_rxSteeringSector_mul_self]
    simp_rw [hsec, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd, hF_vals.1,
      hF_vals.2.1, hF_vals.2.2.1]
    rw [show ((3 : Fin 4) : ℕ) + 1 = 4 from rfl, hF_vals.2.2.2, hsin1, hsin4]; push_cast; ring
  have hμ_norm : ∑ p : SignalObsIdx 4 2 8, ‖μ_fn (Real.pi / 2) p‖ ^ 2 ≠ 0 := by
    have h_mu : ∀ p, μ_fn (Real.pi / 2) p = tx p.1 * rx p.2 :=
      fun p ↦ vecSignalMeanVec_eq_mul 4 2 2 8 F F X (Real.pi / 2) p
    simp_rw [h_mu, sum_kronecker_norm_sq]; exact (mul_pos h_tx_pos h_rx_pos).ne'
  have h_info_pos : 0 < (∑ p : SignalObsIdx 4 2 8, ‖dμ p‖ ^ 2) -
      ‖∑ p : SignalObsIdx 4 2 8, star (dμ p) * μ_fn (Real.pi / 2) p‖ ^ 2 /
        (∑ p : SignalObsIdx 4 2 8, ‖μ_fn (Real.pi / 2) p‖ ^ 2) := by
    have h_mu : μ_fn (Real.pi / 2) = fun p ↦ tx p.1 * rx p.2 :=
      funext fun p ↦ vecSignalMeanVec_eq_mul 4 2 2 8 F F X (Real.pi / 2) p
    have h_dmu : dμ = fun p ↦ dtx p.1 * rx p.2 + tx p.1 * drx p.2 :=
      funext fun p ↦ deriv_vecSignalMeanVec 4 2 2 8 F (fun _ _ ↦ 0) F (fun _ _ ↦ 0) X
        (Real.pi / 2) hdF hdF p
    rw [h_mu, h_dmu, kronecker_fisher_info_decomp tx dtx rx drx h_tx_pos.ne' h_rx_pos.ne',
      h_crx_zero, mul_zero, norm_zero, zero_pow two_ne_zero, add_zero, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg h_rx_pos.le, mul_pow]
    have hcs : ‖∑ q : Fin 8, star (dtx q) * tx q‖ ^ 2 ≤
        (∑ q : Fin 8, ‖dtx q‖ ^ 2) * (∑ q : Fin 8, ‖tx q‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun q _ ↦ by rw [norm_mul, norm_star])) 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hdiv : ‖∑ q : Fin 8, star (dtx q) * tx q‖ ^ 2 * (∑ r : Fin 4 × Fin 2, ‖rx r‖ ^ 2) ^ 2 /
          ((∑ q : Fin 8, ‖tx q‖ ^ 2) * (∑ r : Fin 4 × Fin 2, ‖rx r‖ ^ 2)) ≤
        (∑ q : Fin 8, ‖dtx q‖ ^ 2) * (∑ r : Fin 4 × Fin 2, ‖rx r‖ ^ 2) := by
      refine div_le_of_le_mul₀ (mul_nonneg h_tx_pos.le h_rx_pos.le)
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h_rx_pos.le) ?_
      have hmul := mul_le_mul_of_nonneg_right hcs (sq_nonneg (∑ r : Fin 4 × Fin 2, ‖rx r‖ ^ 2))
      nlinarith [h_rx_pos.le]
    linarith [mul_pos h_tx_pos h_drx_pos]
  have h_info := h_info_pos.ne'
  set S := signalScoreOp 1 zero_lt_one μ_fn dμ ζ
  have hlin := hasLinearScoreOpAt_signalMeasure 1 zero_lt_one μ_fn dμ ζ hμ_deriv
  have hζ_val : ζ 0 = Real.pi / 2 ∧ (ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ) = 1 := by simp [ζ]
  have hmat : InformationTheory.fisherMatrix S = fimMatrix 1 1 (μ_fn (Real.pi / 2)) dμ := by
    rw [fisherMatrix_signalScoreOp_eq_fimMatrix, hζ_val.1, hζ_val.2]
  have hpos : (InformationTheory.fisherMatrix S).PosDef := by
    rw [hmat]
    exact posDef_fimMatrix 1 zero_lt_one 1 (μ_fn (Real.pi / 2)) dμ one_ne_zero hμ_norm h_info
  have hcrb_pos : 0 < cramerRaoBoundGeneral 1 1 (μ_fn (Real.pi / 2)) dμ := by
    rw [cramerRaoBoundGeneral_def]; exact mul_pos (by norm_num) (inv_pos.mpr h_info_pos)
  set F_inv := fimMatrixInv 1 1 (μ_fn (Real.pi / 2)) dμ
  let w_vec : Fin 3 → Fin 3 → ℝ := fun a k ↦ F_inv a k
  let a_vec : Fin 3 → SignalObsIdx 4 2 8 → ℂ := fun a p ↦
    2 * signalDirectionalDeriv μ_fn dμ ζ (w_vec a) p
  let m₀ : SignalObsIdx 4 2 8 → ℂ := m_of ζ
  let T_3d : (SignalObsIdx 4 2 8 → ℂ) → Fin 3 → ℝ := fun z a ↦
    ζ a + signalScoreFun 1 μ_fn dμ ζ (w_vec a) z
  let T_1d : (SignalObsIdx 4 2 8 → ℂ) → ℝ :=
    InformationTheory.properComplexGaussianLocalEstimator (μ_fn (Real.pi / 2)) dμ (Real.pi / 2)
  let N_a : Fin 3 → ℝ := fun a ↦ ∑ p, ‖a_vec a p‖ ^ 2
  let f_a : Fin 3 → (SignalObsIdx 4 2 8 → ℂ) → ℝ := fun a ↦
    InformationTheory.properComplexGaussianLocalEstimator m₀ (a_vec a) 0
  have hT3_eq : ∀ a z, T_3d z a = ζ a + ∑ p, (star (a_vec a p) * (z p - m₀ p)).re := fun a z ↦ by
    have hterm : ∀ p, (star (a_vec a p) * (z p - m₀ p)).re = (2 : ℝ) *
        (star (signalDirectionalDeriv μ_fn dμ ζ (w_vec a) p) * (z p - m₀ p)).re := fun p ↦ by
      dsimp [a_vec]
      rw [map_mul, Complex.conj_ofNat, mul_assoc, ← Complex.ofReal_ofNat, Complex.re_ofReal_mul]
    simp only [T_3d, signalScoreFun_apply, div_one]
    rw [Finset.mul_sum]; congr 2; ext p; exact (hterm p).symm
  have hT3_est : ∀ a z, T_3d z a = ζ a + N_a a * f_a a z := fun a z ↦ by
    rw [hT3_eq]
    by_cases hN : N_a a = 0
    · have hp0 : ∀ p, a_vec a p = 0 := fun p ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hN p (Finset.mem_univ p)))
      simp [hN, hp0]
    · simp [f_a, N_a, hN]
  have hT3_meas : ∀ a : Fin 3, Measurable (fun z ↦ T_3d z a) := fun a ↦ by
    rw [show (fun z ↦ T_3d z a) = fun z ↦ ζ a + N_a a * f_a a z from funext (hT3_est a)]
    exact measurable_const.add ((InformationTheory.measurable_properComplexGaussianLocalEstimator
      m₀ (a_vec a) 0).const_mul (N_a a))
  have hT3_lp : ∀ a ζ', MemLp (fun z ↦ T_3d z a) 2 (signalMeasure 1 μ_fn ζ') := fun a ζ' ↦ by
    rw [show (fun z ↦ T_3d z a) = fun z ↦ ζ a + N_a a * f_a a z from funext (hT3_est a),
      signalMeasure_def]
    exact (memLp_const (ζ a)).add
      ((InformationTheory.memLp_properComplexGaussianLocalEstimator m₀ (a_vec a) 0 _ _).const_mul
        (N_a a))
  have hT3_int : ∀ a ζ', ∫ z, T_3d z a ∂signalMeasure 1 μ_fn ζ' =
      ζ a + ∑ p, (star (a_vec a p) * (m_of ζ' p - m₀ p)).re := fun a ζ' ↦ by
    have hlhs_int : Integrable (fun z ↦ ∑ p, (star (a_vec a p) * (z p - m₀ p)).re)
        (signalMeasure 1 μ_fn ζ') := by
      rw [signalMeasure_def]
      exact integrable_finsetSum Finset.univ fun p _ ↦ (Complex.reCLM.comp_memLp'
        (((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ p 2 (by simp)).sub
          (memLp_const (m₀ p))).const_mul (star (a_vec a p)))).integrable one_le_two
    simp_rw [hT3_eq]; rw [signalMeasure_def] at hlhs_int ⊢
    rw [integral_add (integrable_const _) hlhs_int, integral_const,
      probReal_univ, one_smul, integral_re_star_mul_sub]
  have hT3_self : ∀ a : Fin 3, ∫ z, T_3d z a ∂signalMeasure 1 μ_fn ζ = ζ a := fun a ↦ by
    rw [hT3_int]; simp [m₀]
  have hF_inv_mul : ∀ a k : Fin 3,
      (2 : ℝ) * ∑ p, (star (signalDirectionalDeriv μ_fn dμ ζ (w_vec a) p) *
          signalDirectionalDeriv μ_fn dμ ζ (e k) p).re =
        if a = k then 1 else 0 := fun a k ↦ by
    rw [show (2 : ℝ) = 2 / 1 by norm_num,
      ← inner_signalScoreOp_eq 1 zero_lt_one μ_fn dμ ζ (w_vec a) (e k),
      ← InformationTheory.fisherBilin_apply,
      ← InformationTheory.dotProduct_mulVec_fisherMatrix, hmat]
    have hmul : (w_vec a) ⬝ᵥ (fimMatrix 1 1 (μ_fn (Real.pi / 2)) dμ *ᵥ e k) =
        (F_inv * fimMatrix 1 1 (μ_fn (Real.pi / 2)) dμ) a k := by
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, w_vec, e, Pi.single_apply]
    have hsym : F_invᵀ = F_inv := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hinv_l : F_inv * fimMatrix 1 1 (μ_fn (Real.pi / 2)) dμ = 1 := by
      rw [← hsym, ← fimMatrix_isSymm 1 1 (μ_fn (Real.pi / 2)) dμ, ← Matrix.transpose_mul,
        fimMatrix_mul_fimMatrixInv 1 1 (μ_fn (Real.pi / 2)) dμ one_ne_zero one_ne_zero
          hμ_norm h_info, Matrix.transpose_one]
    rw [hmul, hinv_l, Matrix.one_apply]
  have hT3_deriv : ∀ a k : Fin 3, HasDerivAt
      (fun t : ℝ ↦ ∫ z, T_3d z a ∂signalMeasure 1 μ_fn (ζ + t • e k))
      (if a = k then 1 else 0) 0 := fun a k ↦ by
    simp_rw [hT3_int]
    have hterm : ∀ p, HasDerivAt
        (fun t : ℝ ↦ (star (a_vec a p) * (m_of (ζ + t • e k) p - m₀ p)).re)
        (star (a_vec a p) * signalDirectionalDeriv μ_fn dμ ζ (e k) p).re 0 := fun p ↦
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        (((hasDerivAt_signalParamMean_line μ_fn dμ ζ (e k) p (hζ_val.1 ▸ hμ_deriv p)).sub_const
          (m₀ p)).const_mul (star (a_vec a p)))
    have hsum := (HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦ hterm p).const_add (ζ a)
    have hsum_val : (∑ p, (star (a_vec a p) * signalDirectionalDeriv μ_fn dμ ζ (e k) p).re) =
        if a = k then 1 else 0 := by
      rw [← hF_inv_mul a k, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [a_vec]
      rw [map_mul, Complex.conj_ofNat, mul_assoc, ← Complex.ofReal_ofNat, Complex.re_ofReal_mul]
    rw [← hsum_val]; exact hsum
  have hT3_cont : ∀ a k : Fin 3, ContinuousAt
      (fun t : ℝ ↦ ∫ z, T_3d z a ^ 2 ∂signalMeasure 1 μ_fn (ζ + t • e k)) 0 := fun a k ↦ by
    have hsq : ∀ t : ℝ, ∫ z, T_3d z a ^ 2 ∂signalMeasure 1 μ_fn (ζ + t • e k) =
        (ζ a) ^ 2 + 2 * ζ a * N_a a * (∫ z, f_a a z ∂signalMeasure 1 μ_fn (ζ + t • e k)) +
        N_a a ^ 2 * ∫ z, f_a a z ^ 2 ∂signalMeasure 1 μ_fn (ζ + t • e k) := fun t ↦ by
      set Pt := signalMeasure 1 μ_fn (ζ + t • e k)
      have hf_lp : MemLp (f_a a) 2 Pt := by
        rw [show Pt = TauCeti.Probability.properComplexGaussianMeasure (m_of (ζ + t • e k))
          ((1 : ℂ) • 1) by simp [Pt, signalMeasure_def, m_of]]
        exact InformationTheory.memLp_properComplexGaussianLocalEstimator m₀ (a_vec a) 0 _ _
      have hexp : (fun z ↦ T_3d z a ^ 2) =
          (fun z ↦ (ζ a ^ 2 + 2 * ζ a * N_a a * f_a a z) + N_a a ^ 2 * f_a a z ^ 2) :=
        funext fun z ↦ by rw [hT3_est]; ring
      have hint1 : Integrable (fun z ↦ ζ a ^ 2 + 2 * ζ a * N_a a * f_a a z) Pt :=
        (integrable_const _).add ((hf_lp.integrable one_le_two).const_mul _)
      have hint2 : Integrable (fun z ↦ N_a a ^ 2 * f_a a z ^ 2) Pt :=
        hf_lp.integrable_sq.const_mul _
      have hint3 : Integrable (fun z ↦ 2 * ζ a * N_a a * f_a a z) Pt :=
        (hf_lp.integrable one_le_two).const_mul _
      rw [hexp, integral_add hint1 hint2, integral_add (integrable_const _) hint3,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    have hcont_f1 :
        ContinuousAt (fun t : ℝ ↦ ∫ z, f_a a z ∂signalMeasure 1 μ_fn (ζ + t • e k)) 0 := by
      have heq : (fun t : ℝ ↦ ∫ z, f_a a z ∂signalMeasure 1 μ_fn (ζ + t • e k)) = fun t ↦
          if N_a a = 0 then 0 else (N_a a)⁻¹ *
            ((∫ z, T_3d z a ∂signalMeasure 1 μ_fn (ζ + t • e k)) - ζ a) := by
        ext t; by_cases hN : N_a a = 0
        · simp [f_a, N_a, hN]
        · have hfn : (fun z ↦ f_a a z) = fun z ↦ (N_a a)⁻¹ * (T_3d z a - ζ a) := by
            ext z; rw [hT3_est]; field_simp [hN]; ring
          rw [hfn, integral_const_mul, integral_sub ((hT3_lp a _).integrable one_le_two)
            (integrable_const _), integral_const, probReal_univ, one_smul]
          simp [hN]
      rw [heq]; by_cases hN : N_a a = 0
      · simp [hN, continuousAt_const]
      · simp only [hN, ↓reduceIte]
        exact continuousAt_const.mul ((hT3_deriv a k).continuousAt.sub continuousAt_const)
    have hcont_f2 : ContinuousAt
        (fun t : ℝ ↦ ∫ z, f_a a z ^ 2 ∂signalMeasure 1 μ_fn (ζ + t • e k)) 0 := by
      have hfam : ∀ t : ℝ, signalMeasure 1 μ_fn (ζ + t • e k) =
          TauCeti.Probability.properComplexGaussianMeasure (m_of (ζ + t • e k))
            (((1 : ℝ) ^ 2 : ℂ) • 1) := fun t ↦ by simp [signalMeasure_def, m_of]
      have hf_eq : f_a a = InformationTheory.properComplexGaussianLocalEstimator
          (m_of (ζ + (0 : ℝ) • e k)) (a_vec a) 0 := by simp [f_a, m₀]
      simp_rw [hfam, hf_eq]
      exact InformationTheory.continuousAt_integral_sq_properComplexGaussianLocalEstimator
        (fun p ↦ (hasDerivAt_signalParamMean_line μ_fn dμ ζ (e k) p
          (hζ_val.1 ▸ hμ_deriv p)).continuousAt) 1
    simp_rw [hsq]
    exact (continuousAt_const.add (continuousAt_const.mul hcont_f1)).add
      (continuousAt_const.mul hcont_f2)
  have hT3_var : ProbabilityTheory.variance (fun z ↦ T_3d z 0) (signalMeasure 1 μ_fn ζ) =
      cramerRaoBoundGeneral 1 1 (μ_fn (Real.pi / 2)) dμ := by
    have ha0_ne : ∃ p, a_vec 0 p ≠ 0 := by
      by_contra hnone; push Not at hnone
      have h0 : ∀ p, signalDirectionalDeriv μ_fn dμ ζ (w_vec 0) p = 0 := fun p ↦ by
        have hp : 2 * signalDirectionalDeriv μ_fn dμ ζ (w_vec 0) p = 0 := hnone p
        exact (mul_eq_zero.mp hp).resolve_left two_ne_zero
      have h1 := hF_inv_mul 0 0
      simp_rw [h0] at h1; simp at h1
    have hN0_ne : N_a 0 ≠ 0 := by
      obtain ⟨p₀, hp₀⟩ := ha0_ne
      exact (Finset.sum_pos' (fun p _ ↦ sq_nonneg ‖a_vec 0 p‖)
        ⟨p₀, Finset.mem_univ p₀, sq_pos_of_pos (norm_pos_iff.mpr hp₀)⟩).ne'
    have hvar_eq : ProbabilityTheory.variance (fun z ↦ T_3d z 0) (signalMeasure 1 μ_fn ζ) =
        N_a 0 ^ 2 * ProbabilityTheory.variance (f_a 0) (signalMeasure 1 μ_fn ζ) := by
      rw [show (fun z ↦ T_3d z 0) = fun z ↦ ζ 0 + N_a 0 * f_a 0 z from funext (hT3_est 0)]
      have hmeas : AEStronglyMeasurable (fun z ↦ N_a 0 * f_a 0 z) (signalMeasure 1 μ_fn ζ) :=
        ((InformationTheory.measurable_properComplexGaussianLocalEstimator _ _ _).const_mul
          _).aestronglyMeasurable
      rw [ProbabilityTheory.variance_const_add hmeas (ζ 0), ProbabilityTheory.variance_const_mul]
    rw [hvar_eq, show signalMeasure 1 μ_fn ζ =
        TauCeti.Probability.properComplexGaussianMeasure m₀ (((1 : ℝ) ^ 2 : ℂ) • 1) by
          simp [signalMeasure_def, m₀, m_of],
      InformationTheory.variance_properComplexGaussianLocalEstimator ha0_ne one_ne_zero]
    have h_norm : (1 / 2 : ℝ) * N_a 0 =
        (2 / 1 : ℝ) * ∑ p, ‖signalDirectionalDeriv μ_fn dμ ζ (w_vec 0) p‖ ^ 2 := by
      simp_rw [N_a, a_vec, norm_mul, Complex.norm_ofNat, mul_pow, ← Finset.mul_sum]; ring
    have h_simplify : N_a 0 ^ 2 * ((2 / 1 ^ 2) * N_a 0)⁻¹ = (1 / 2 : ℝ) * N_a 0 := by
      field_simp [hN0_ne]
    rw [h_simplify, h_norm, ← norm_signalScoreOp_sq 1 zero_lt_one μ_fn dμ ζ (w_vec 0),
      ← InformationTheory.dotProduct_mulVec_fisherMatrix_self, hmat]
    have hcol0 : fimMatrix 1 1 (μ_fn (Real.pi / 2)) dμ *ᵥ w_vec 0 = Pi.single 0 1 := by
      ext i
      have hi := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i 0)
        (fimMatrix_mul_fimMatrixInv 1 1 (μ_fn (Real.pi / 2)) dμ one_ne_zero one_ne_zero
          hμ_norm h_info)
      have hsym_Finv : F_invᵀ = F_inv := by ext a b; fin_cases a <;> fin_cases b <;> rfl
      have hcol_eq : ∀ j : Fin 3, w_vec 0 j = F_inv j 0 := fun j ↦
        congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 j) hsym_Finv.symm
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        hcol_eq] using hi
    rw [hcol0]; simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact fimMatrixInv_zero_zero 1 1 (μ_fn (Real.pi / 2)) dμ
  have h1d_ne : ∃ p : SignalObsIdx 4 2 8, dμ p ≠ 0 := by
    have hdμ_pos : 0 < ∑ p : SignalObsIdx 4 2 8, ‖dμ p‖ ^ 2 := by
      have hden_nn : 0 ≤ ∑ p : SignalObsIdx 4 2 8, ‖μ_fn (Real.pi / 2) p‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [div_nonneg (sq_nonneg ‖∑ p, star (dμ p) * μ_fn (Real.pi / 2) p‖) hden_nn]
    by_contra hnone; push Not at hnone; simp [hnone] at hdμ_pos
  have hfam_1d : ∀ t : ℝ, signalMeasure 1 μ_fn ![t, 1, 0] =
      TauCeti.Probability.properComplexGaussianMeasure (μ_fn t)
        (((1 : ℝ) ^ 2 : ℂ) • (1 : Matrix (SignalObsIdx 4 2 8) (SignalObsIdx 4 2 8) ℂ)) :=
    fun t ↦ by
      rw [signalMeasure_def]; congr 1
      · ext p; simp [signalParamMean_def]
      · simp
  simp_rw [hfam_1d]
  exact ⟨dμ, S, T_3d, T_1d, hμ_deriv, hlin, hpos, hmat, hcrb_pos, hT3_meas,
    fun a k ↦ Eventually.of_forall fun t ↦ hT3_lp a (ζ + t • e k), hT3_cont, hT3_self,
    hT3_deriv, hT3_var, rfl,
    InformationTheory.measurable_properComplexGaussianLocalEstimator _ _ _,
    fun t ↦ InformationTheory.memLp_properComplexGaussianLocalEstimator _ _ _ _ _,
    InformationTheory.continuousAt_integral_sq_properComplexGaussianLocalEstimator
      (fun p ↦ (hμ_deriv p).continuousAt) 1,
    InformationTheory.integral_properComplexGaussianLocalEstimator_self _ _ _ 1,
    InformationTheory.hasDerivAt_integral_properComplexGaussianLocalEstimator hμ_deriv h1d_ne 1,
    by simpa using
      InformationTheory.variance_properComplexGaussianLocalEstimator h1d_ne one_ne_zero⟩

end Papers.arxiv_2406_15945
