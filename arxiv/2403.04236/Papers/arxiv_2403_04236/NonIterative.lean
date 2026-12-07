module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Hui Lan, Vasilis Syrgkanis,
   Mengdi Wang, Masatoshi Uehara, "Regularized DeepIV with Model Selection", arXiv:2403.04236
   (v1), https://arxiv.org/abs/2403.04236v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_04236.DensityEstimation
public import Papers.arxiv_2403_04236.DensityEstimationChi2
public import Papers.arxiv_2403_04236.StageTwoBounds

/-!
# Finite-Sample Convergence Rates for Non-Iterative Regularized DeepIV

Non-asymptotic high-probability $L^2(P_X)$ convergence rates for two-stage non-iterative
Regularized DeepIV (RDIV) under conditional MLE and conditional $\chi^2$-MLE, covering
well-specified and misspecified classes as well as regularization-parameter tuning
(`Sections/method.tex`, Sections 5–7: Theorem 7, Remark 11, Theorem 12;
`Sections/appdx.tex`, Appendices B.1, C, D: Theorems 16–17, Remark 18):
- Well-specified RDIV with conditional MLE: `rdiv_mle_wellSpecified_rate`,
  `rdiv_mle_wellSpecified_tuned_rate`.
- Misspecified RDIV with conditional MLE:
  `rdiv_mle_misspecified_rate`.
- Well-specified RDIV with conditional $\chi^2$-MLE:
  `rdiv_chi2MLE_wellSpecified_rate`, `rdiv_chi2MLE_wellSpecified_tuned_rate`.
- Misspecified RDIV with conditional $\chi^2$-MLE and tuned rates (Appendix B.1, Theorem 17,
  Remark 18): `rdiv_chi2MLE_misspecified_rate`, `rdiv_chi2MLE_misspecified_rate_of_le`,
  `rdiv_chi2MLE_misspecified_tuned_rate`.

See `Papers/arxiv_2403_04236/README.md` and `Papers/arxiv_2403_04236/Errata.lean` for the
unconstrained realizability condition `hStar ∈ ℋ` representing `iteratedTikhonovSeq T α h₀ 1`,
the lower bound `C₀ ≤ gDagger` in misspecified MLE, and $L^2$-density misspecification in
$\chi^2$-MLE.
-/

public section
noncomputable section

open ContinuousLinearMap MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_04236

/-! ### Private Helpers -/

section PrivateHelpers

private lemma add_rpow_le_of_le_one {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : (a + b) ^ γ ≤ a ^ γ + b ^ γ := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · simp
  · rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
      simp [Real.zero_rpow hγ_pos.ne']
    · have hpart : ∀ u : ℝ, 0 ≤ u → u ≤ a + b → u * (a + b) ^ γ ≤ u ^ γ * (a + b) :=
        fun u hu hub ↦ by
          rcases eq_or_lt_of_le hu with rfl | hup
          · rw [zero_mul, Real.zero_rpow hγ_pos.ne', zero_mul]
          · have hrat : u / (a + b) ≤ (u / (a + b)) ^ γ := by
              conv_lhs => rw [← Real.rpow_one (u / (a + b))]
              exact Real.rpow_le_rpow_of_exponent_ge (div_pos hup hpos)
                ((div_le_one hpos).mpr hub) hγ1
            rwa [Real.div_rpow hup.le hpos.le,
              div_le_div_iff₀ hpos (Real.rpow_pos_of_pos hpos γ)] at hrat
      have hsum : (a + b) * (a + b) ^ γ ≤ (a ^ γ + b ^ γ) * (a + b) := by
        linarith [hpart a ha (le_add_of_nonneg_right hb), hpart b hb (le_add_of_nonneg_left ha)]
      exact le_of_mul_le_mul_right
        (by linarith : (a + b) ^ γ * (a + b) ≤ (a ^ γ + b ^ γ) * (a + b)) hpos

private lemma rpow_gamma_mul_le_weighted {z B γ α : ℝ} (hz : 0 ≤ z) (hB : 0 ≤ B)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα : 0 < α) :
    z * (B / α) ^ (γ / 2) ≤ α * (z / α) ^ (2 / (2 - γ)) + B := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · simp only [zero_div, Real.rpow_zero, mul_one]
    rw [show (2 : ℝ) / (2 - 0) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ hα.ne']; linarith
  · have h2γ : 0 < 2 - γ := by linarith
    by_cases hz_le : z ≤ B ^ ((2 - γ) / 2) * α ^ (γ / 2)
    · have h1 := mul_le_mul_of_nonneg_right hz_le (Real.rpow_nonneg (div_nonneg hB hα.le) (γ / 2))
      have h2 : B ^ ((2 - γ) / 2) * α ^ (γ / 2) * (B / α) ^ (γ / 2) = B := by
        rcases eq_or_lt_of_le hB with rfl | hBp
        · rw [zero_div, Real.zero_rpow (div_ne_zero hγ_pos.ne' two_ne_zero), mul_zero]
        · rw [Real.div_rpow hBp.le hα.le, mul_assoc (B ^ ((2 - γ) / 2)),
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hα _).ne',
            ← Real.rpow_add hBp, show (2 - γ) / 2 + γ / 2 = 1 by ring, Real.rpow_one]
      have hnn : 0 ≤ α * (z / α) ^ (2 / (2 - γ)) := by positivity
      linarith
    · push Not at hz_le; have hz_pos : 0 < z := lt_of_le_of_lt (by positivity) hz_le
      have hB_lt : B ^ (γ / 2) ≤ (z * α ^ (-γ / 2)) ^ (γ / (2 - γ)) := by
        have hstep1 : B ^ ((2 - γ) / 2) ≤ z * α ^ (-γ / 2) := by
          have := mul_le_mul_of_nonneg_right hz_le.le (Real.rpow_nonneg hα.le (-γ / 2))
          rwa [mul_assoc, ← Real.rpow_add hα, show γ / 2 + -γ / 2 = 0 by ring,
            Real.rpow_zero, mul_one] at this
        exact (Real.rpow_le_rpow (Real.rpow_nonneg hB _) hstep1 (by positivity)).trans_eq'
          (by rw [← Real.rpow_mul hB]; congr 1; field_simp [h2γ.ne'])
      have hprod : z * (B / α) ^ (γ / 2) ≤ α * (z / α) ^ (2 / (2 - γ)) := by
        rw [Real.div_rpow hB hα.le, div_eq_mul_inv, ← Real.rpow_neg hα.le, ← mul_assoc,
          show -(γ / 2) = -γ / 2 by ring]
        calc z * B ^ (γ / 2) * α ^ (-γ / 2)
            ≤ z * (z * α ^ (-γ / 2)) ^ (γ / (2 - γ)) * α ^ (-γ / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_lt hz) (by positivity)
          _ = (z * z ^ (γ / (2 - γ))) * (α ^ (-γ / 2 * (γ / (2 - γ))) * α ^ (-γ / 2)) := by
              rw [Real.mul_rpow hz (Real.rpow_nonneg hα.le _), ← Real.rpow_mul hα.le]; ring
          _ = z ^ (2 / (2 - γ)) * α ^ (-γ / (2 - γ)) := by
              rw [← Real.rpow_one_add' hz_pos.le (by positivity : 1 + γ / (2 - γ) ≠ 0),
                ← Real.rpow_add hα,
                show 1 + γ / (2 - γ) = 2 / (2 - γ) by field_simp [h2γ.ne']; ring,
                show -γ / 2 * (γ / (2 - γ)) + -γ / 2 = -γ / (2 - γ) by field_simp [h2γ.ne']; ring]
          _ = α * (z / α) ^ (2 / (2 - γ)) := by
              rw [Real.div_rpow hz hα.le, mul_div_left_comm]
              congr 1; rw [eq_div_iff (Real.rpow_pos_of_pos hα _).ne', ← Real.rpow_add hα]
              conv_rhs => rw [← Real.rpow_one α]
              congr 1; field_simp [h2γ.ne']; ring
      linarith

private lemma toLpX_zero_eq {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
    {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) {C_H : ℝ} (hb0 : ∀ x : 𝒳, |(0 : 𝒳 → ℝ) x| ≤ C_H) :
    toLpX μX PZ hg₀ measurable_zero hb0 = 0 := by
  rw [← norm_le_zero_iff, ← sq_le_sq₀ (norm_nonneg _) le_rfl, norm_sq_toLpX]; simp

private lemma norm_toLpX_sub_eq_l2Norm {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
    {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) {f₁ f₂ : 𝒳 → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {C : ℝ}
    (hb₁ : ∀ x, |f₁ x| ≤ C) (hb₂ : ∀ x, |f₂ x| ≤ C) :
    ‖toLpX μX PZ hg₀ hf₁ hb₁ - toLpX μX PZ hg₀ hf₂ hb₂‖ =
      l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ f₁ x - f₂ x) := by
  let φ : 𝒳 × 𝒵 → 𝒳 × ℝ × 𝒵 := fun p ↦ (p.1, (0 : ℝ), p.2)
  have hφ : Measurable φ := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  let PXYZ : Measure (𝒳 × ℝ × 𝒵) := (jointXZMeasure μX PZ g₀).map φ
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hPXYZ_prob : IsProbabilityMeasure PXYZ :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr hPXZ_prob
  have hjoint : PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) = jointXZMeasure μX PZ g₀ := by
    ext s hs
    have hπ : Measurable (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    rw [Measure.map_apply hπ hs, Measure.map_apply hφ (hπ hs)]; rfl
  have hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ (0 : ℝ) := (ae_map_iff hφ.aemeasurable
    (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd))
      measurable_const)).mpr (ae_of_all _ fun p ↦ by simp [φ])
  have hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
  have hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ hPZ_map le_rfl hY_bdd := by
    refine ⟨0, ?_⟩; rw [map_zero]; symm
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, inner_condExpY]
    exact integral_eq_zero_of_ae (hY_bdd.mono fun ω hω ↦ by simp [abs_nonpos_iff.mp hω])
  have h1 := popTikhonovRisk_sub_eq_tikhonovResidualObj_sub μX PZ hg₀ PXYZ hjoint le_rfl hY_bdd
    hex 1 hf₂ hf₁ hf₂ hb₂ hb₁ hb₂
  have h2 := popTikhonovRisk_sub_eq_tikhonovResidualObj_sub μX PZ hg₀ PXYZ hjoint le_rfl hY_bdd
    hex 2 hf₂ hf₁ hf₂ hb₂ hb₁ hb₂
  have h_rhs :
      (popTikhonovRisk μX PXYZ 2 g₀ f₂ f₁ - popTikhonovRisk μX PXYZ 2 g₀ f₂ f₂) -
        (popTikhonovRisk μX PXYZ 1 g₀ f₂ f₁ - popTikhonovRisk μX PXYZ 1 g₀ f₂ f₂) =
      ‖toLpX μX PZ hg₀ hf₁ hb₁ - toLpX μX PZ hg₀ hf₂ hb₂‖ ^ 2 := by
    rw [h1, h2]; simp only [ContinuousLinearMap.tikhonovResidualObj_apply, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; ring
  have h_eq21 : popTikhonovRisk μX PXYZ 2 g₀ f₂ f₂ = popTikhonovRisk μX PXYZ 1 g₀ f₂ f₂ := by
    simp only [popTikhonovRisk_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
  have hint : ∀ α : ℝ, Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦
      (ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2 + α * (f₁ ω.1 - f₂ ω.1) ^ 2) PXYZ := fun α ↦ by
    refine Integrable.of_bound ((((measurable_fst.comp measurable_snd).sub
      ((measurable_condExpFn μX hg₀ hf₁).comp (measurable_snd.comp measurable_snd))).pow_const
        2).add ((((hf₁.comp measurable_fst).sub (hf₂.comp measurable_fst)).pow_const 2).const_mul
          α)).aestronglyMeasurable (C ^ 2 + |α| * (C + C) ^ 2) ?_
    filter_upwards [hY_bdd] with ω hω
    have hsq1 : (ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2 ≤ C ^ 2 := by
      rw [abs_nonpos_iff.mp hω, zero_sub, neg_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_condExpFn_le μX hg₀ hf₁ hb₁ ω.2.2) 2
    have hsq2 : (f₁ ω.1 - f₂ ω.1) ^ 2 ≤ (C + C) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        (by linarith [abs_sub (f₁ ω.1) (f₂ ω.1), hb₁ ω.1, hb₂ ω.1]) 2
    rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg (f₁ ω.1 - f₂ ω.1))]
      exact add_le_add hsq1 (mul_le_mul_of_nonneg_left hsq2 (abs_nonneg _)))
  have h_lhs :
      (popTikhonovRisk μX PXYZ 2 g₀ f₂ f₁ - popTikhonovRisk μX PXYZ 2 g₀ f₂ f₂) -
        (popTikhonovRisk μX PXYZ 1 g₀ f₂ f₁ - popTikhonovRisk μX PXYZ 1 g₀ f₂ f₂) =
      ∫ x, (f₁ x - f₂ x) ^ 2 ∂(marginalXMeasure μX PZ g₀) := by
    rw [h_eq21, show ∀ a b c : ℝ, (a - b) - (c - b) = a - c from fun _ _ _ ↦ by ring,
      popTikhonovRisk_def, popTikhonovRisk_def, ← integral_sub (hint 2) (hint 1)]
    have hsub_fn : (fun ω : 𝒳 × ℝ × 𝒵 ↦
        ((ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2 + 2 * (f₁ ω.1 - f₂ ω.1) ^ 2) -
        ((ω.2.1 - condExpFn μX g₀ f₁ ω.2.2) ^ 2 + 1 * (f₁ ω.1 - f₂ ω.1) ^ 2)) =
        fun ω ↦ (f₁ ω.1 - f₂ ω.1) ^ 2 := by ext ω; ring
    have hPX_map : PXYZ.map Prod.fst = marginalXMeasure μX PZ g₀ := by
      ext s hs; rw [Measure.map_apply measurable_fst hs, Measure.map_apply hφ (measurable_fst hs),
        marginalXMeasure_def, Measure.map_apply measurable_fst hs]; rfl
    rw [hsub_fn, ← hPX_map]
    exact (integral_map measurable_fst.aemeasurable
      ((hf₁.sub hf₂).pow_const 2).aestronglyMeasurable).symm
  rw [← sq_eq_sq₀ (norm_nonneg _) (l2Norm_nonneg _ _), l2Norm_sq, ← h_rhs, h_lhs]

private lemma l2Norm_sub_le_norm_add_norm {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
    {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) {h₁ h₂ : 𝒳 → ℝ}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) {C : ℝ}
    (hb₁ : ∀ x, |h₁ x| ≤ C) (hb₂ : ∀ x, |h₂ x| ≤ C)
    (hAlpha : Lp ℝ 2 (marginalXMeasure μX PZ g₀)) :
    l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ h₁ x - h₂ x) ≤
      ‖toLpX μX PZ hg₀ hh₁ hb₁ - hAlpha‖ + ‖toLpX μX PZ hg₀ hh₂ hb₂ - hAlpha‖ := by
  rw [← norm_toLpX_sub_eq_l2Norm μX PZ hg₀ hh₁ hh₂ hb₁ hb₂,
    show toLpX μX PZ hg₀ hh₁ hb₁ - toLpX μX PZ hg₀ hh₂ hb₂ =
      (toLpX μX PZ hg₀ hh₁ hb₁ - hAlpha) - (toLpX μX PZ hg₀ hh₂ hb₂ - hAlpha) by abel]
  exact norm_sub_le _ _
private lemma l1_le_l2Norm_prob {𝒵 : Type*} [MeasurableSpace 𝒵] (PZ : Measure 𝒵)
    [IsProbabilityMeasure PZ] {f : 𝒵 → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ z, |f z| ≤ C) :
    ∫ z, |f z| ∂PZ ≤ l2Norm PZ f := by
  have hmem : MemLp f 2 PZ := MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all PZ fun z ↦ (Real.norm_eq_abs _).trans_le (hb z))
  simpa only [one_mul, l2Norm_def, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Real.sqrt_one] using integral_abs_mul_le_l2Norm_mul (memLp_const (1 : ℝ)) hmem
private lemma log_bound_mono {B C δ : ℝ} (hBC : B ≤ C) (hB : 0 ≤ B) (hδ : 0 < δ) :
    2 * Real.log (2 + B / δ) ≤ 2 * Real.log (2 + C / δ) :=
  mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_right hBC hδ.le) 2)) (by norm_num)
private lemma exp_tail_forty_mono {n : ℕ} {δ B C : ℝ} (hBC : B ≤ C) (hB : 0 ≤ B) :
    Real.exp (-((n : ℝ) * δ ^ 2 / (40 * (1 + B)))) ≤
      Real.exp (-((n : ℝ) * δ ^ 2 / (40 * (1 + C)))) :=
  Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
private lemma exp_tail_mono_forty {n : ℕ} {δ B C : ℝ} (hBC : B ≤ C) (hB : 0 ≤ B) :
    Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B)) ≤
      Real.exp (-((n : ℝ) * δ ^ 2 / (40 * (1 + C)))) := by
  rw [show -(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B) = -((n : ℝ) * δ ^ 2 / (40 * (1 + B))) by
    field_simp [(by linarith : (0 : ℝ) < 1 + B).ne']]; exact exp_tail_forty_mono hBC hB

private lemma exp_tail_chi2_le_forty {n : ℕ} {δ C_G M : ℝ} (hCG : 0 ≤ C_G) (hCGM : C_G ≤ M) :
    Real.exp (-(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ ^ 2) ≤
      Real.exp (-((n : ℝ) * δ ^ 2 / (40 * (1 + M)))) := by
  rw [show -(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ ^ 2 =
    -((n : ℝ) * δ ^ 2 / (2 * (1 + 18 * C_G))) by
      field_simp [(by linarith : (0 : ℝ) < 1 + 18 * C_G).ne']]
  exact Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
private lemma pos_of_isCondDensity_le_local {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {μX : Measure 𝒳} (PZ : Measure 𝒵) [IsProbabilityMeasure PZ]
    {g : 𝒳 → 𝒵 → ℝ} {C : ℝ} (hg : IsCondDensity μX g) (hC : ∀ x z, g x z ≤ C) : 0 < C := by
  have ⟨z₀⟩ : Nonempty 𝒵 := by_contra fun h ↦ zero_ne_one (α := ℝ≥0∞)
    (by simpa [univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)] using measure_univ (μ := PZ))
  by_contra hle; push Not at hle; have hi := hg.integral_eq_one z₀
  rw [show (fun x ↦ g x z₀) = 0 from funext fun x ↦
    le_antisymm ((hC x z₀).trans hle) (hg.nonneg x z₀)] at hi; simp at hi
private lemma tuned_exp_identity {δ b c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    let α := δ ^ (2 / (2 + c * b))
    0 < 2 + c * b → (δ ^ 2 / α ^ 2) ^ (1 / c) + α ^ b = 2 * δ ^ (2 * b / (2 + c * b)) := by
  intro α hden
  have hα_sq : α ^ 2 = δ ^ (4 / (2 + c * b)) := by
    rw [← Real.rpow_natCast α 2, ← Real.rpow_mul hδ.le]; congr 1; push_cast; ring
  have hdiv : δ ^ 2 / α ^ 2 = δ ^ (2 * c * b / (2 + c * b)) := by
    rw [hα_sq, ← Real.rpow_natCast δ 2, ← Real.rpow_sub hδ]
    congr 1; push_cast; field_simp [hden.ne']; ring
  rw [hdiv, ← Real.rpow_mul hδ.le, ← Real.rpow_mul hδ.le,
    show 2 * c * b / (2 + c * b) * (1 / c) = 2 * b / (2 + c * b) by field_simp [hc.ne', hden.ne'],
    show 2 / (2 + c * b) * b = 2 * b / (2 + c * b) by ring]; ring
private lemma alpha_pow_min_le_bias {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    α ^ min β 2 ≤ α ^ (min (β + 1) 2 - 1) := by
  refine Real.rpow_le_rpow_of_exponent_ge hα hα1 ?_
  rcases le_total β 2 with h | h
  · rw [min_eq_left h]
    rcases le_total (β + 1) 2 with h2 | h2 <;> [rw [min_eq_left h2]; rw [min_eq_right h2]]
      <;> linarith
  · rw [min_eq_right h, min_eq_right (by linarith : 2 ≤ β + 1)]; norm_num
private lemma min_add_one_sub_one_eq {β : ℝ} : min (β + 1) 2 - 1 = min β 1 := by
  rcases le_total β 1 with h | h
  · rw [min_eq_left (by linarith : β + 1 ≤ 2), min_eq_left h]; ring
  · rw [min_eq_right (by linarith : 2 ≤ β + 1), min_eq_right h]; norm_num
private def stageTwoRhs {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ gHat : 𝒳 → 𝒵 → ℝ)
    (C_Y C_H α δ_n : ℝ) (hHat hRef : 𝒳 → ℝ) : ℝ :=
  64 * (C_Y + C_H) * (δ_n * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) + δ_n ^ 2) +
  64 * C_H * α * (δ_n * l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hHat x - hRef x) + δ_n ^ 2) +
  (2 * C_Y + 4 * C_H) * ∫ z, |condExpFn μX gHat (fun x ↦ hHat x - hRef x) z -
    condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z| ∂PZ +
  2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) *
    l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z)
private lemma joint_rdiv_prob_of_stageOne {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
    {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_G C_H C_Y α δ_n p₁ : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hα : 0 < α)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) {n : ℕ} (hn : 0 < n)
    {ℋ : Set (𝒳 → ℝ)} (hsep_H : HasCountablePointwiseDense ℋ)
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (hℋ_bdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H)
    {hRef : 𝒳 → ℝ} (hhRef_mem : hRef ∈ ℋ)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} (h𝒢_dens : ∀ g ∈ 𝒢, IsCondDensity μX g)
    (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
    (hnδ : 2 * Real.log (2 + C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
    {E₁ : Set (Fin n → 𝒳 × 𝒵)} (hE₁_m : MeasurableSet E₁)
    (hE₁_c : (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ᶜ ≤ p₁)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_mem : ∀ ω₁, gHat ω₁ ∈ 𝒢) {GoalPred : (hHat : 𝒳 → ℝ) → hHat ∈ ℋ → Prop}
    (hstep : ∀ ω₁ ∈ E₁, ∀ hHat (hh : hHat ∈ ℋ),
      popTikhonovRisk μX PXYZ α g₀ 0 hHat - popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤
        stageTwoRhs μX PZ g₀ (gHat ω₁) C_Y C_H α δ_n hHat hRef → GoalPred hHat hh) :
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let G : Set ((Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵)) :=
      { ω | ∀ hHat (hm : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat),
        GoalPred hHat hm.1 }
    1 - (p₁ + 4 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))) ≤ P_joint.real G ∧
      P_joint.real Gᶜ ≤ p₁ + 4 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H)))) := by
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  obtain ⟨E₂, hE₂_m, hE₂_c, hE₂_sub⟩ := stageTwo_joint_good_subset (Θ := Fin n → 𝒳 × 𝒵)
    μX PZ hg₀ gHat hgHat_meas (fun ω₁ ↦ h𝒢_dens _ (hgHat_mem ω₁)) PXYZ hjoint hCY hCH hα.le
    hY_bdd hn hsep_H hℋ_meas hℋ_bdd hhRef_mem hcrit_X (fun ω₁ ↦ hcrit_Z _ (hgHat_mem ω₁)) hnδ
  have hbnd := measureReal_prod_subset_bounds (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀)
    (Measure.pi fun _ : Fin n ↦ PXYZ) hE₁_m hE₁_c (by positivity) hE₂_m
    (fun ω₁ _ ↦ (hE₂_c ω₁).trans (mul_le_mul_of_nonneg_left
      (exp_tail_forty_mono (le_max_right C_G C_H) hCH.le) (by norm_num)))
    (G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hm : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat), GoalPred hHat hm.1 })
    fun ⟨ω₁, ω₂⟩ ⟨hω₁, hω₂⟩ hHat hmin ↦ hstep ω₁ hω₁ hHat hmin.1 (hE₂_sub ω₁ ω₂ hω₂ hHat hmin)
  exact hbnd

private lemma mle_misspec_alg_bound {α β δ_n ε_G ε_H M_quad C_miss W err : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hεG : 0 ≤ ε_G)
    (hM : 0 ≤ M_quad) (hCm : 0 ≤ C_miss) (hW : 0 ≤ W)
    (herr : err ≤ M_quad * ((δ_n ^ 2 + C_miss * (δ_n ^ 2 + ε_G)) / α ^ 2 +
      (4 * ε_H ^ 2 + 4 * W * α ^ min (β + 1) 2) / α) + 2 * W * α ^ min β 2) :
    err ≤ (M_quad * (5 + C_miss) + (4 * M_quad + 2) * W + 1) *
      (δ_n ^ 2 / α ^ 2 + α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α + ε_G / α ^ 2) := by
  have hbias_div : α ^ min (β + 1) 2 / α = α ^ (min (β + 1) 2 - 1) := by
    rw [Real.rpow_sub hα, Real.rpow_one]
  have hbias_le : 2 * W * α ^ min β 2 ≤ 2 * W * α ^ (min (β + 1) 2 - 1) :=
    mul_le_mul_of_nonneg_left (alpha_pow_min_le_bias hα hα1) (by positivity)
  rw [show M_quad * ((δ_n ^ 2 + C_miss * (δ_n ^ 2 + ε_G)) / α ^ 2 +
      (4 * ε_H ^ 2 + 4 * W * α ^ min (β + 1) 2) / α) + 2 * W * α ^ min β 2 =
    (M_quad * (1 + C_miss)) * (δ_n ^ 2 / α ^ 2) +
      (4 * M_quad * W * (α ^ min (β + 1) 2 / α) + 2 * W * α ^ min β 2) +
      (4 * M_quad) * (ε_H ^ 2 / α) + (M_quad * C_miss) * (ε_G / α ^ 2) by ring, hbias_div] at herr
  set C := M_quad * (5 + C_miss) + (4 * M_quad + 2) * W + 1
  have h1 := mul_le_mul_of_nonneg_right (by dsimp only [C]; nlinarith :
    M_quad * (1 + C_miss) ≤ C) (by positivity : 0 ≤ δ_n ^ 2 / α ^ 2)
  have h2 := mul_le_mul_of_nonneg_right (by dsimp only [C]; nlinarith :
    (4 * M_quad + 2) * W ≤ C) (Real.rpow_nonneg hα.le (min (β + 1) 2 - 1))
  have h3 := mul_le_mul_of_nonneg_right (by dsimp only [C]; nlinarith :
    4 * M_quad ≤ C) (by positivity : 0 ≤ ε_H ^ 2 / α)
  have h4 := mul_le_mul_of_nonneg_right (by dsimp only [C]; nlinarith :
    M_quad * C_miss ≤ C) (by positivity : 0 ≤ ε_G / α ^ 2)
  linarith [show C * (δ_n ^ 2 / α ^ 2 + α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α + ε_G / α ^ 2) =
    C * (δ_n ^ 2 / α ^ 2) + C * α ^ (min (β + 1) 2 - 1) +
    C * (ε_H ^ 2 / α) + C * (ε_G / α ^ 2) by ring]

private lemma chi2_wellSpec_alg_bound {α β γ δ_n C_chi2 B_lin K_val K_ub W err : ℝ}
    (hα : 0 < α) (hδ : 0 < δ_n) (hδα : δ_n ≤ α) (hγ1 : γ ≤ 1)
    (hCc : 0 ≤ C_chi2) (hBl : 0 ≤ B_lin) (hKv : 0 ≤ K_val) (hK : K_val ≤ K_ub) (hW : 0 ≤ W)
    (herr : err ≤ 18 * (B_lin * ((δ_n ^ 2 + (Real.sqrt C_chi2 * δ_n) ^ 2) / α ^ 2) +
      (2 + 2 * K_val ^ 2) * ((δ_n ^ 2 + (Real.sqrt C_chi2 * δ_n) ^ 2) / α ^ 2) ^ (1 / (2 - γ)) +
      3 * (0 / α)) + 2 * W * α ^ min β 2) :
    err ≤ (18 * ((B_lin + 2 + 2 * K_ub ^ 2) * (1 + C_chi2)) + 2 * W) *
      ((δ_n ^ 2 / α ^ 2) ^ (1 / (2 - γ)) + α ^ min β 2) := by
  have h2γ : 0 < 2 - γ := by linarith
  have hexp_le1 : 1 / (2 - γ) ≤ 1 := (div_le_one h2γ).mpr (by linarith)
  have hrat_pow : δ_n ^ 2 / α ^ 2 ≤ (δ_n ^ 2 / α ^ 2) ^ (1 / (2 - γ)) := by
    conv_lhs => rw [← Real.rpow_one (δ_n ^ 2 / α ^ 2)]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one (sq_pos_of_pos hα)).mpr (pow_le_pow_left₀ hδ.le hδα 2)) hexp_le1
  have hnum_pow : ((1 + C_chi2) * (δ_n ^ 2 / α ^ 2)) ^ (1 / (2 - γ)) ≤
      (1 + C_chi2) * (δ_n ^ 2 / α ^ 2) ^ (1 / (2 - γ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + C_chi2) hexp_le1).trans_eq
        (Real.rpow_one _)) (Real.rpow_nonneg (by positivity) _)
  rw [show (δ_n ^ 2 + (Real.sqrt C_chi2 * δ_n) ^ 2) / α ^ 2 = (1 + C_chi2) * (δ_n ^ 2 / α ^ 2) by
    rw [mul_pow, Real.sq_sqrt hCc]; ring, zero_div, mul_zero, add_zero] at herr
  have hK2 : K_val ^ 2 ≤ K_ub ^ 2 := pow_le_pow_left₀ hKv hK 2
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hrat_pow (by positivity : 0 ≤ 1 + C_chi2)) hBl
  have h2 := mul_le_mul (by linarith : 2 + 2 * K_val ^ 2 ≤ 2 + 2 * K_ub ^ 2) hnum_pow
    (Real.rpow_nonneg (by positivity) _) (by positivity)
  have h18 : 18 * (B_lin * ((1 + C_chi2) * (δ_n ^ 2 / α ^ 2)) +
      (2 + 2 * K_val ^ 2) * ((1 + C_chi2) * (δ_n ^ 2 / α ^ 2)) ^ (1 / (2 - γ))) ≤
      18 * ((B_lin + 2 + 2 * K_ub ^ 2) * (1 + C_chi2)) *
        (δ_n ^ 2 / α ^ 2) ^ (1 / (2 - γ)) :=
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)).trans_eq (by ring)
  exact herr.trans ((add_le_add h18 le_rfl).trans ((add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg zero_le_two hW))
      (Real.rpow_nonneg (by positivity) _))
    (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ 18 * ((B_lin + 2 + 2 * K_ub ^ 2) * (1 + C_chi2))))
      (Real.rpow_nonneg hα.le _))).trans_eq (by ring)))

private lemma chi2_misspec_alg_bound {α β γ δ_n ε_G ε_H C_chi2 B_lin B₄ C_H W err : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hεG : 0 ≤ ε_G) (hγ1 : γ ≤ 1)
    (hCc : 0 ≤ C_chi2) (hBl : 0 ≤ B_lin) (hW : 0 ≤ W)
    (herr : err ≤ 18 * (B_lin *
        ((δ_n ^ 2 + (Real.sqrt C_chi2 * Real.sqrt (δ_n ^ 2 + ε_G)) ^ 2) / α ^ 2) +
      (2 + 2 * (B₄ + 2 * C_H * (Real.sqrt C_chi2 * Real.sqrt (δ_n ^ 2 + ε_G))) ^ 2) *
        ((δ_n ^ 2 + (Real.sqrt C_chi2 * Real.sqrt (δ_n ^ 2 + ε_G)) ^ 2) / α ^ 2) ^
          (1 / (2 - γ)) +
      3 * ((4 * ε_H ^ 2 + 4 * W * α ^ min (β + 1) 2) / α)) + 2 * W * α ^ min β 2) :
    let K_sq := 2 * B₄ ^ 2 + 8 * C_H ^ 2 * C_chi2 * (δ_n ^ 2 + ε_G)
    let M₁ := 18 * (B_lin * (1 + C_chi2))
    let M₂ := 18 * ((2 + 2 * K_sq) * (1 + C_chi2))
    err ≤ (M₁ + M₂ + 216 + (216 + 2) * W + 1) *
      (((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) + (δ_n ^ 2 + ε_G) / α ^ 2 +
        α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) := by
  intro K_sq M₁ M₂
  have hde_nn : 0 ≤ δ_n ^ 2 + ε_G := by positivity
  have h2γ : 0 < 2 - γ := by linarith
  have hexp_le1 : 1 / (2 - γ) ≤ 1 := (div_le_one h2γ).mpr (by linarith)
  have hnum_le :
      (δ_n ^ 2 + (Real.sqrt C_chi2 * Real.sqrt (δ_n ^ 2 + ε_G)) ^ 2) / α ^ 2 ≤
      (1 + C_chi2) * ((δ_n ^ 2 + ε_G) / α ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hCc, Real.sq_sqrt hde_nn, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg α)
  have hnum_pow : ((1 + C_chi2) * ((δ_n ^ 2 + ε_G) / α ^ 2)) ^ (1 / (2 - γ)) ≤
      (1 + C_chi2) * ((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + C_chi2) hexp_le1).trans_eq
        (Real.rpow_one _)) (Real.rpow_nonneg (by positivity) _)
  have hK_le : (B₄ + 2 * C_H * (Real.sqrt C_chi2 * Real.sqrt (δ_n ^ 2 + ε_G))) ^ 2 ≤ K_sq := by
    dsimp only [K_sq]
    have hsq : (2 * C_H * (Real.sqrt C_chi2 * Real.sqrt (δ_n ^ 2 + ε_G))) ^ 2 =
        4 * C_H ^ 2 * C_chi2 * (δ_n ^ 2 + ε_G) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCc, Real.sq_sqrt hde_nn]; norm_num; ring
    nlinarith [sq_nonneg (B₄ - 2 * C_H * (Real.sqrt C_chi2 * Real.sqrt (δ_n ^ 2 + ε_G)))]
  have hbias_div : α ^ min (β + 1) 2 / α = α ^ (min (β + 1) 2 - 1) := by
    rw [Real.rpow_sub hα, Real.rpow_one]
  have h1 : B_lin * ((δ_n ^ 2 + (Real.sqrt C_chi2 * Real.sqrt (δ_n ^ 2 + ε_G)) ^ 2) / α ^ 2) ≤
      B_lin * ((1 + C_chi2) * ((δ_n ^ 2 + ε_G) / α ^ 2)) :=
    mul_le_mul_of_nonneg_left hnum_le hBl
  have h2 : (2 + 2 * (B₄ + 2 * C_H * (Real.sqrt C_chi2 * Real.sqrt (δ_n ^ 2 + ε_G))) ^ 2) *
      ((δ_n ^ 2 + (Real.sqrt C_chi2 * Real.sqrt (δ_n ^ 2 + ε_G)) ^ 2) / α ^ 2) ^ (1 / (2 - γ)) ≤
      (2 + 2 * K_sq) * ((1 + C_chi2) * ((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ))) :=
    mul_le_mul (by linarith)
      ((Real.rpow_le_rpow (by positivity) hnum_le (by positivity)).trans hnum_pow)
      (Real.rpow_nonneg (by positivity) _) (by positivity)
  have hsplit : 18 * (B_lin * ((1 + C_chi2) * ((δ_n ^ 2 + ε_G) / α ^ 2)) +
      (2 + 2 * K_sq) * ((1 + C_chi2) * ((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ))) +
      3 * ((4 * ε_H ^ 2 + 4 * W * α ^ min (β + 1) 2) / α)) + 2 * W * α ^ min β 2 =
    M₂ * (((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ))) + M₁ * ((δ_n ^ 2 + ε_G) / α ^ 2) +
      216 * (ε_H ^ 2 / α) + (216 * W * (α ^ min (β + 1) 2 / α) + 2 * W * α ^ min β 2) := by
    dsimp only [M₁, M₂]; ring
  have h4 : 216 * W * α ^ (min (β + 1) 2 - 1) + 2 * W * α ^ min β 2 ≤
      ((216 + 2) * W) * α ^ (min (β + 1) 2 - 1) := by
    linarith [mul_le_mul_of_nonneg_left (alpha_pow_min_le_bias (β := β) hα hα1)
      (by positivity : 0 ≤ 2 * W)]
  let C := M₁ + M₂ + 216 + (216 + 2) * W + 1
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hW_nn : 0 ≤ (216 + 2) * W := by positivity
  have c1 := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith : M₂ ≤ C)
    (Real.rpow_nonneg (by positivity : 0 ≤ (δ_n ^ 2 + ε_G) / α ^ 2) (1 / (2 - γ)))
  have c2 := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith : M₁ ≤ C)
    (by positivity : 0 ≤ (δ_n ^ 2 + ε_G) / α ^ 2)
  have c3 := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith : (216 + 2) * W ≤ C)
    (Real.rpow_nonneg hα.le (min (β + 1) 2 - 1))
  have c4 := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith : 216 ≤ C)
    (by positivity : 0 ≤ ε_H ^ 2 / α)
  have hstep := herr.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) le_rfl) (by norm_num : (0 : ℝ) ≤ 18))
    le_rfl)
  rw [hsplit, hbias_div] at hstep
  linarith [show C * (((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) + (δ_n ^ 2 + ε_G) / α ^ 2 +
    α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) =
    C * (((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ))) + C * ((δ_n ^ 2 + ε_G) / α ^ 2) +
    C * α ^ (min (β + 1) 2 - 1) + C * (ε_H ^ 2 / α) by ring]
private lemma chi2_misspec_le_alg_bound {α γ u_de C_chi2 M₁ B₄ B₄_ub C_H W_term R err : ℝ}
    (hα : 0 < α) (hu_nn : 0 ≤ u_de) (hu1 : u_de ≤ 1) (h_le : u_de ≤ α ^ 2)
    (hγ1 : γ ≤ 1) (hCc : 0 ≤ C_chi2) (hM₁ : 0 ≤ M₁)
    (hB₄_nn : 0 ≤ B₄) (hB₄_le : B₄ ≤ B₄_ub) (hW : 0 ≤ W_term) (hR : 0 ≤ R)
    (herr : err ≤ (M₁ + 18 * ((2 + 2 * (2 * B₄ ^ 2 + 8 * C_H ^ 2 * C_chi2 * u_de)) *
        (1 + C_chi2)) + W_term) *
      ((u_de / α ^ 2) ^ (1 / (2 - γ)) + u_de / α ^ 2 + R)) :
    let K_ub := 2 * B₄_ub ^ 2 + 8 * C_H ^ 2 * C_chi2
    let M₂ := 18 * ((2 + 2 * K_ub) * (1 + C_chi2))
    err ≤ (2 * (M₁ + M₂ + W_term)) * ((u_de / α ^ 2) ^ (1 / (2 - γ)) + R) := by
  intro K_ub M₂; have h2γ : 0 < 2 - γ := by linarith
  have hrat_pow : u_de / α ^ 2 ≤ (u_de / α ^ 2) ^ (1 / (2 - γ)) := by
    rcases eq_or_lt_of_le hu_nn with rfl | hup
    · simp only [zero_div, Real.rpow_nonneg le_rfl]
    · conv_lhs => rw [← Real.rpow_one (u_de / α ^ 2)]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
        ((div_le_one (sq_pos_of_pos hα)).mpr h_le) ((div_le_one h2γ).mpr (by linarith))
  have hK_le : 2 * B₄ ^ 2 + 8 * C_H ^ 2 * C_chi2 * u_de ≤ K_ub := by
    dsimp only [K_ub]; linarith [pow_le_pow_left₀ hB₄_nn hB₄_le 2,
      mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ 8 * C_H ^ 2 * C_chi2)]
  have hC_le : M₁ + 18 * ((2 + 2 * (2 * B₄ ^ 2 + 8 * C_H ^ 2 * C_chi2 * u_de)) *
      (1 + C_chi2)) + W_term ≤ M₁ + M₂ + W_term := by dsimp only [M₂]; nlinarith
  have hfac_le : (u_de / α ^ 2) ^ (1 / (2 - γ)) + u_de / α ^ 2 + R ≤
      2 * ((u_de / α ^ 2) ^ (1 / (2 - γ)) + R) := by linarith
  exact herr.trans ((mul_le_mul hC_le hfac_le (by positivity) (by positivity)).trans_eq (by ring))
private lemma am_gm_y_bound {α y B A u : ℝ} (hα : 0 < α) (hy_sq : α * y ^ 2 ≤ B) :
    A * u * y ≤ A ^ 2 * u ^ 2 / (2 * α) + B / 2 := by
  have h1 := div_le_div_of_nonneg_right (by linarith [sq_nonneg (A * u - α * y)] :
    2 * α * (A * u * y) ≤ A ^ 2 * u ^ 2 + α ^ 2 * y ^ 2) (by positivity : (0 : ℝ) ≤ 2 * α)
  rw [show 2 * α * (A * u * y) / (2 * α) = A * u * y by field_simp [hα.ne'],
    show (A ^ 2 * u ^ 2 + α ^ 2 * y ^ 2) / (2 * α) =
      A ^ 2 * u ^ 2 / (2 * α) + (α * y ^ 2) / 2 by field_simp [hα.ne']] at h1; linarith
private lemma solve_mle_two_var_sq {α x y A₁ A₂ A₃ δ r B : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hA₂ : 0 ≤ A₂) (hB : 0 ≤ B) (hy_sq : α * y ^ 2 ≤ B)
    (hcomb : α * x ^ 2 ≤ A₁ * δ * (x + y) + A₂ * δ ^ 2 + A₃ * r * (x + y) + B) :
    x ^ 2 ≤ (3 * A₁ ^ 2 + 2 * A₂ + 3 * A₃ ^ 2 + 4) * ((δ ^ 2 + r ^ 2) / α ^ 2 + B / α) := by
  have hx_am : ∀ A u : ℝ, A * u * x ≤ (α / 4) * x ^ 2 + A ^ 2 * u ^ 2 / α := fun A u ↦ by
    have h1 := div_le_div_of_nonneg_right (by linarith [sq_nonneg (α * x - 2 * A * u)] :
      4 * α * (A * u * x) ≤ α ^ 2 * x ^ 2 + 4 * A ^ 2 * u ^ 2) (by positivity : (0 : ℝ) ≤ 4 * α)
    rw [show 4 * α * (A * u * x) / (4 * α) = A * u * x by field_simp [hα.ne'],
      show (α ^ 2 * x ^ 2 + 4 * A ^ 2 * u ^ 2) / (4 * α) =
        (α / 4) * x ^ 2 + A ^ 2 * u ^ 2 / α by field_simp [hα.ne']] at h1; exact h1
  have h1x := hx_am A₁ δ; have h3x := hx_am A₃ r
  have h1y := am_gm_y_bound (A := A₁) (u := δ) hα hy_sq
  have h3y := am_gm_y_bound (A := A₃) (u := r) hα hy_sq
  have hhalf : (α / 2) * x ^ 2 ≤
      (3 / 2) * (A₁ ^ 2 * δ ^ 2 / α) + A₂ * δ ^ 2 + (3 / 2) * (A₃ ^ 2 * r ^ 2 / α) + 2 * B := by
    linarith [show A₁ ^ 2 * δ ^ 2 / α + A₁ ^ 2 * δ ^ 2 / (2 * α) = (3 / 2) * (A₁ ^ 2 * δ ^ 2 / α)
      by ring, show A₃ ^ 2 * r ^ 2 / α + A₃ ^ 2 * r ^ 2 / (2 * α) = (3 / 2) * (A₃ ^ 2 * r ^ 2 / α)
      by ring]
  have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 / α)
  rw [show (2 / α) * ((α / 2) * x ^ 2) = x ^ 2 by field_simp [hα.ne'],
    show (2 / α) * ((3 / 2) * (A₁ ^ 2 * δ ^ 2 / α) + A₂ * δ ^ 2 +
        (3 / 2) * (A₃ ^ 2 * r ^ 2 / α) + 2 * B) =
      (3 * A₁ ^ 2 + 2 * α * A₂) * (δ ^ 2 / α ^ 2) +
        3 * A₃ ^ 2 * (r ^ 2 / α ^ 2) + 4 * (B / α) by field_simp [hα.ne']; ring] at hmul
  refine hmul.trans ?_; rw [add_div]
  have hαA₂ : 2 * α * A₂ ≤ 2 * A₂ := by nlinarith
  have hd1 : 0 ≤ δ ^ 2 / α ^ 2 := by positivity
  have hd2 : 0 ≤ r ^ 2 / α ^ 2 := by positivity
  have hd3 : 0 ≤ B / α := by positivity
  nlinarith [sq_nonneg A₁, sq_nonneg A₃]
private lemma solve_chi2_two_var_sq {α γ x y A₁ A₃ A₄ A₅ δ r B : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA₁ : 0 ≤ A₁) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hA₅ : 0 ≤ A₅)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hy_sq : α * y ^ 2 ≤ B)
    (hcomb : α * x ^ 2 ≤ A₁ * δ * (x + y) + A₁ * δ ^ 2 + A₃ * r * (x + y) +
      (A₄ + A₅ * r) * r * (x ^ γ + y ^ γ) + B) :
    x ^ 2 ≤ 9 * ((5 / 2 * A₁ ^ 2 + A₁ + 5 / 2 * A₃ ^ 2) * ((δ ^ 2 + r ^ 2) / α ^ 2) +
      (2 + 2 * (A₄ + A₅ * r) ^ 2) * ((δ ^ 2 + r ^ 2) / α ^ 2) ^ (1 / (2 - γ)) +
      3 * (B / α)) := by
  set K := A₄ + A₅ * r; have hK_nn : 0 ≤ K := by positivity
  have hy_le : y ≤ (B / α) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← sq_le_sq₀ hy (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      le_div_iff₀ hα, mul_comm]; exact hy_sq
  have hy_gamma : y ^ γ ≤ (B / α) ^ (γ / 2) := (Real.rpow_le_rpow hy hy_le hγ0).trans_eq
    (by rw [← Real.rpow_mul (by positivity)]; congr 1; ring)
  have hy_gam_term : K * r * y ^ γ ≤ α * (K * r / α) ^ (2 / (2 - γ)) + B :=
    (mul_le_mul_of_nonneg_left hy_gamma (by positivity)).trans
      (rpow_gamma_mul_le_weighted (by positivity) hB hγ0 hγ1 hα)
  let B_tot := A₁ ^ 2 * δ ^ 2 / (2 * α) + A₃ ^ 2 * r ^ 2 / (2 * α) +
    α * (K * r / α) ^ (2 / (2 - γ)) + 3 * B
  have hB_tot_nn : 0 ≤ B_tot := by dsimp only [B_tot]; positivity
  have hquad : α * x ^ 2 ≤ A₁ * δ * x + A₁ * δ ^ 2 + A₃ * r * x +
      A₄ * r * x ^ γ + A₅ * r ^ 2 * x ^ γ + B_tot := by
    have hexp : K * r * (x ^ γ + y ^ γ) = A₄ * r * x ^ γ + A₅ * r ^ 2 * x ^ γ + K * r * y ^ γ := by
      dsimp only [K]; ring
    dsimp only [B_tot]
    linarith [am_gm_y_bound (A := A₁) (u := δ) hα hy_sq, am_gm_y_bound (A := A₃) (u := r) hα hy_sq]
  have hsol := solve_chi2_stageTwo_sq_bound hα hα1 hγ0 hγ1 hx hA₁ hA₁ hA₃ hA₄ hA₅ hδ hr
    hB_tot_nn hquad
  have hK_pow : (K * r / α) ^ (2 / (2 - γ)) ≤
      (1 + K ^ 2) * ((δ ^ 2 + r ^ 2) / α ^ 2) ^ (1 / (2 - γ)) := by
    have h2γ : 0 < 2 - γ := by linarith
    have hp2 : 2 / (2 - γ) ≤ 2 := (div_le_iff₀ h2γ).mpr (by linarith)
    rw [show K * r / α = K * (r / α) by ring, Real.mul_rpow hK_nn (by positivity)]
    have hK_le : K ^ (2 / (2 - γ)) ≤ 1 + K ^ 2 := by
      rcases le_total K 1 with h1 | h1
      · exact (Real.rpow_le_one hK_nn h1 (by positivity)).trans (by linarith [sq_nonneg K])
      · exact (Real.rpow_le_rpow_of_exponent_le h1 hp2).trans (by rw [Real.rpow_two]; linarith)
    have hr_pow : (r / α) ^ (2 / (2 - γ)) ≤ ((δ ^ 2 + r ^ 2) / α ^ 2) ^ (1 / (2 - γ)) := by
      rw [show (r / α) ^ (2 / (2 - γ)) = (r ^ 2 / α ^ 2) ^ (1 / (2 - γ)) by
        rw [← div_pow, ← Real.rpow_natCast (r / α) 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith [sq_nonneg δ]) (sq_nonneg α)) (by positivity)
    exact mul_le_mul hK_le hr_pow (Real.rpow_nonneg (by positivity) _) (by positivity)
  have hB_div : B_tot / α ≤ (A₁ ^ 2 / 2 + A₃ ^ 2 / 2) * ((δ ^ 2 + r ^ 2) / α ^ 2) +
      (1 + K ^ 2) * ((δ ^ 2 + r ^ 2) / α ^ 2) ^ (1 / (2 - γ)) + 3 * (B / α) := by
    dsimp only [B_tot]
    rw [show (A₁ ^ 2 * δ ^ 2 / (2 * α) + A₃ ^ 2 * r ^ 2 / (2 * α) +
        α * (K * r / α) ^ (2 / (2 - γ)) + 3 * B) / α = (A₁ ^ 2 / 2) * (δ ^ 2 / α ^ 2) +
      (A₃ ^ 2 / 2) * (r ^ 2 / α ^ 2) + (K * r / α) ^ (2 / (2 - γ)) + 3 * (B / α) by
        field_simp [hα.ne']]
    have hnn : 0 ≤ (A₁ ^ 2 / 2) * (r ^ 2 / α ^ 2) + (A₃ ^ 2 / 2) * (δ ^ 2 / α ^ 2) := by positivity
    linarith [show (A₁ ^ 2 / 2 + A₃ ^ 2 / 2) * ((δ ^ 2 + r ^ 2) / α ^ 2) -
      ((A₁ ^ 2 / 2) * (δ ^ 2 / α ^ 2) + (A₃ ^ 2 / 2) * (r ^ 2 / α ^ 2)) =
      (A₁ ^ 2 / 2) * (r ^ 2 / α ^ 2) + (A₃ ^ 2 / 2) * (δ ^ 2 / α ^ 2) by ring]
  linarith

private lemma stageTwo_alpha_quad_and_diff {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
    {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_H C_Y α B_ref rhs : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd) (hα : 0 < α)
    {hHat hRef : 𝒳 → ℝ} (hhHat : Measurable hHat) (hhRef : Measurable hRef)
    (hbHat : ∀ x, |hHat x| ≤ C_H) (hbRef : ∀ x, |hRef x| ≤ C_H)
    (href_risk :
      let T := condExpOp μX PZ g₀ hg₀
      let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
      let hAlpha := iteratedTikhonovSeq T α h₀ 1
      ‖T (toLpX μX PZ hg₀ hhRef hbRef - hAlpha)‖ ^ 2 +
        α * ‖toLpX μX PZ hg₀ hhRef hbRef - hAlpha‖ ^ 2 ≤ B_ref)
    (hstage2 : popTikhonovRisk μX PXYZ α g₀ 0 hHat - popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤ rhs) :
    let T := condExpOp μX PZ g₀ hg₀
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    let hAlpha := iteratedTikhonovSeq T α h₀ 1
    α * ‖toLpX μX PZ hg₀ hhHat hbHat - hAlpha‖ ^ 2 ≤ rhs + B_ref ∧
    α * ‖toLpX μX PZ hg₀ hhRef hbRef - hAlpha‖ ^ 2 ≤ B_ref ∧
    l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hHat x - hRef x) ≤
      ‖toLpX μX PZ hg₀ hhHat hbHat - hAlpha‖ + ‖toLpX μX PZ hg₀ hhRef hbRef - hAlpha‖ := by
  intro T h₀ hAlpha
  have hb0 : ∀ x : 𝒳, |(0 : 𝒳 → ℝ) x| ≤ C_H := fun _ ↦ by simpa using hCH.le
  have hAlpha_eq : iteratedTikhonovOp T α h₀ (toLpX μX PZ hg₀ measurable_zero hb0) = hAlpha := by
    rw [toLpX_zero_eq μX PZ hg₀ hb0]; rfl
  have hsc_id := popTikhonovRisk_sub_add_unconstrained_eq μX PZ hg₀ PXYZ hjoint hCY hY_bdd hex hα
    measurable_zero hhHat hhRef hb0 hbHat hbRef
  change ‖T (toLpX μX PZ hg₀ hhHat hbHat - _)‖ ^ 2 + α * ‖toLpX μX PZ hg₀ hhHat hbHat - _‖ ^ 2 =
    (popTikhonovRisk μX PXYZ α g₀ 0 hHat - popTikhonovRisk μX PXYZ α g₀ 0 hRef) +
      (‖T (toLpX μX PZ hg₀ hhRef hbRef - _)‖ ^ 2 + α * ‖toLpX μX PZ hg₀ hhRef hbRef - _‖ ^ 2)
    at hsc_id
  rw [hAlpha_eq] at hsc_id
  change ‖T (toLpX μX PZ hg₀ hhRef hbRef - hAlpha)‖ ^ 2 +
    α * ‖toLpX μX PZ hg₀ hhRef hbRef - hAlpha‖ ^ 2 ≤ B_ref at href_risk
  exact ⟨by linarith [sq_nonneg ‖T (toLpX μX PZ hg₀ hhHat hbHat - hAlpha)‖],
    by linarith [sq_nonneg ‖T (toLpX μX PZ hg₀ hhRef hbRef - hAlpha)‖],
    l2Norm_sub_le_norm_add_norm μX PZ hg₀ hhHat hhRef hbHat hbRef hAlpha⟩

private lemma mle_stageTwo_det_bound {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
    {g₀ gHat : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C₀ C_G C_H C_Y α β δ_n r_G B_ref : ℝ} (hC₀ : 0 < C₀) (hCG : 0 ≤ C_G)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hgHat_ub : ∀ x z, gHat x z ≤ C_G)
    (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β
      (leastNormNPIV μX PZ g₀ hg₀ PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) w₀)
    {hHat hRef : 𝒳 → ℝ} (hhHat : Measurable hHat) (hhRef : Measurable hRef)
    (hbHat : ∀ x, |hHat x| ≤ C_H) (hbRef : ∀ x, |hRef x| ≤ C_H) (hδ : 0 ≤ δ_n) (hB : 0 ≤ B_ref)
    (hhell : Real.sqrt (condSqHellinger μX PZ g₀ gHat) ≤ r_G)
    (href_risk :
      let T := condExpOp μX PZ g₀ hg₀
      let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
      let hAlpha := iteratedTikhonovSeq T α h₀ 1
      ‖T (toLpX μX PZ hg₀ hhRef hbRef - hAlpha)‖ ^ 2 +
        α * ‖toLpX μX PZ hg₀ hhRef hbRef - hAlpha‖ ^ 2 ≤ B_ref)
    (hstage2 : popTikhonovRisk μX PXYZ α g₀ 0 hHat - popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤
      stageTwoRhs μX PZ g₀ gHat C_Y C_H α δ_n hHat hRef) :
    let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let K_G := Real.sqrt (C_G / C₀); let A₁ := 64 * (C_Y + C_H) * K_G + 64 * C_H
    let A₂ := 64 * (C_Y + 2 * C_H); let A₃ := (2 * C_Y + 4 * C_H) * (K_G + 1) + 4 * C_H * K_G
    ‖toLpX μX PZ hg₀ hhHat hbHat - h₀‖ ^ 2 ≤
      2 * (3 * A₁ ^ 2 + 2 * A₂ + 3 * A₃ ^ 2 + 4) * ((δ_n ^ 2 + r_G ^ 2) / α ^ 2 + B_ref / α) +
        2 * ‖w₀‖ ^ 2 * α ^ min β 2 := by
  intro hPZ_map h₀ K_G A₁ A₂ A₃
  obtain ⟨hx_quad, hy_sq, hd_l2⟩ := stageTwo_alpha_quad_and_diff μX PZ hg₀ PXYZ hjoint
    hCY hCH hY_bdd hex hα hhHat hhRef hbHat hbRef href_risk hstage2
  set x := ‖toLpX μX PZ hg₀ hhHat hbHat - iteratedTikhonovSeq (condExpOp μX PZ g₀ hg₀) α h₀ 1‖
  set y := ‖toLpX μX PZ hg₀ hhRef hbRef - iteratedTikhonovSeq (condExpOp μX PZ g₀ hg₀) α h₀ 1‖
  have hd_m : Measurable (fun x ↦ hHat x - hRef x) := hhHat.sub hhRef
  have hd_b : ∀ x, |hHat x - hRef x| ≤ 2 * C_H := fun x ↦ by
    linarith [abs_sub (hHat x) (hRef x), hbHat x, hbRef x]
  have hPZ_sub : l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) ≤ K_G * (x + y) :=
    (l2Norm_condExpFn_sub_le_sqrt_div μX PZ hg₀ hgHat hC₀ hCG hg₀_lb hgHat_ub hd_m hd_b).trans
      (mul_le_mul_of_nonneg_left hd_l2 (Real.sqrt_nonneg _))
  have hl1_op : ∫ z, |condExpFn μX gHat (fun x ↦ hHat x - hRef x) z -
        condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z| ∂PZ ≤ (K_G + 1) * (x + y) * r_G :=
    (mle_operator_l1_error_of_hellinger μX PZ hg₀ hgHat hC₀ hg₀_lb hgHat_ub hd_m
      (memLp_two_marginalXMeasure_of_bdd μX PZ hg₀ hd_m hd_b)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hd_l2 (by positivity)) hhell
        (Real.sqrt_nonneg _) (by positivity))
  have hl2_ref : l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) ≤
      2 * C_H * r_G := by
    have h1 := l2Norm_condExpFn_diff_le_two_mul_sqrt_hellinger μX PZ hg₀ hgHat hhRef hCH.le hbRef
    rw [← condSqHellinger_def μX PZ g₀ gHat] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hhell (by positivity))
  have hcomb : α * x ^ 2 ≤ A₁ * δ_n * (x + y) + A₂ * δ_n ^ 2 + A₃ * r_G * (x + y) + B_ref := by
    have ht1 := mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hPZ_sub hδ) (δ_n ^ 2))
      (by positivity : (0 : ℝ) ≤ 64 * (C_Y + C_H))
    have ht2 : 64 * C_H * α *
        (δ_n * l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hHat x - hRef x) + δ_n ^ 2) ≤
        64 * C_H * (δ_n * (x + y) + δ_n ^ 2) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hα1 (by positivity))
        (add_le_add_left (mul_le_mul_of_nonneg_left hd_l2 hδ) (δ_n ^ 2))
        (add_nonneg (mul_nonneg hδ (l2Norm_nonneg _ _)) (sq_nonneg _))
        (by positivity)).trans_eq (by ring)
    have ht3 := mul_le_mul_of_nonneg_left hl1_op (by positivity : (0 : ℝ) ≤ 2 * C_Y + 4 * C_H)
    have ht4 : 2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) *
        l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) ≤
        2 * (K_G * (x + y)) * (2 * C_H * r_G) := by
      have hp1 := mul_le_mul hPZ_sub hl2_ref (l2Norm_nonneg _ _) (by positivity); linarith
    dsimp only [stageTwoRhs] at hx_quad; dsimp only [A₁, A₂, A₃]; linarith
  have hx_sq_le := solve_mle_two_var_sq hα hα1 (by positivity) hB hy_sq hcomb
  have hdecomp := direct_unconstrained_bias_decomp μX PZ hg₀ hα hβ
    (hHat := toLpX μX PZ hg₀ hhHat hbHat) hsrc
  change ‖toLpX μX PZ hg₀ hhHat hbHat - h₀‖ ^ 2 ≤ 2 * x ^ 2 + 2 * ‖w₀‖ ^ 2 * α ^ min β 2 at hdecomp
  linarith

private lemma chi2_stageTwo_det_bound {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
    {g₀ gHat : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    {C_G C_H C_Y α β γ δ_n r_G B_ref : ℝ}
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (hgHat_ub : ∀ x z, gHat x z ≤ C_G)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β
      (leastNormNPIV μX PZ g₀ hg₀ PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) w₀)
    {ℋ : Set (𝒳 → ℝ)} (hsmooth : IsGammaSmooth μX PZ g₀ ℋ γ)
    {hHat hRef : 𝒳 → ℝ} (hhHat_mem : hHat ∈ ℋ) (hhRef_mem : hRef ∈ ℋ)
    (hhHat : Measurable hHat) (hhRef : Measurable hRef)
    (hbHat : ∀ x, |hHat x| ≤ C_H) (hbRef : ∀ x, |hRef x| ≤ C_H)
    (hδ : 0 ≤ δ_n) (hr : 0 ≤ r_G) (hB : 0 ≤ B_ref)
    (hl1_dens : Real.sqrt (condL1DensitySq μX PZ g₀ gHat) ≤ r_G)
    (href_risk :
      let T := condExpOp μX PZ g₀ hg₀
      let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
      let hAlpha := iteratedTikhonovSeq T α h₀ 1
      ‖T (toLpX μX PZ hg₀ hhRef hbRef - hAlpha)‖ ^ 2 +
        α * ‖toLpX μX PZ hg₀ hhRef hbRef - hAlpha‖ ^ 2 ≤ B_ref)
    (hstage2 : popTikhonovRisk μX PXYZ α g₀ 0 hHat - popTikhonovRisk μX PXYZ α g₀ 0 hRef ≤
      stageTwoRhs μX PZ g₀ gHat C_Y C_H α δ_n hHat hRef) :
    let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let A₁ := 64 * (C_Y + 2 * C_H); let A₃ := 2 * C_H
    let A₄ := 2 * C_Y + 4 * C_H + 64 * (C_Y + C_H) * δ_n; let A₅ := 2 * C_H
    ‖toLpX μX PZ hg₀ hhHat hbHat - h₀‖ ^ 2 ≤
      18 * ((5 / 2 * A₁ ^ 2 + A₁ + 5 / 2 * A₃ ^ 2) * ((δ_n ^ 2 + r_G ^ 2) / α ^ 2) +
        (2 + 2 * (A₄ + A₅ * r_G) ^ 2) * ((δ_n ^ 2 + r_G ^ 2) / α ^ 2) ^ (1 / (2 - γ)) +
        3 * (B_ref / α)) + 2 * ‖w₀‖ ^ 2 * α ^ min β 2 := by
  intro hPZ_map h₀ A₁ A₃ A₄ A₅
  obtain ⟨hx_quad, hy_sq, hd_l2⟩ := stageTwo_alpha_quad_and_diff μX PZ hg₀ PXYZ hjoint
    hCY hCH hY_bdd hex hα hhHat hhRef hbHat hbRef href_risk hstage2
  set x := ‖toLpX μX PZ hg₀ hhHat hbHat - iteratedTikhonovSeq (condExpOp μX PZ g₀ hg₀) α h₀ 1‖
  set y := ‖toLpX μX PZ hg₀ hhRef hbRef - iteratedTikhonovSeq (condExpOp μX PZ g₀ hg₀) α h₀ 1‖
  have hd_m : Measurable (fun x ↦ hHat x - hRef x) := hhHat.sub hhRef
  have hd_b : ∀ x, |hHat x - hRef x| ≤ 2 * C_H := fun x ↦ by
    linarith [abs_sub (hHat x) (hRef x), hbHat x, hbRef x]
  have hd_sup : ∀ w : 𝒳, |hHat w - hRef w| ≤ x ^ γ + y ^ γ := fun w ↦
    (hsmooth hHat hhHat_mem hRef hhRef_mem w).trans
      ((Real.rpow_le_rpow (l2Norm_nonneg _ _) hd_l2 hγ0).trans
        (add_rpow_le_of_le_one (norm_nonneg _) (norm_nonneg _) hγ0 hγ1))
  have hr_sq : condL1DensitySq μX PZ g₀ gHat ≤ r_G ^ 2 := by
    simpa only [Real.sq_sqrt (condL1DensitySq_nonneg μX PZ g₀ gHat)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hl1_dens 2
  have hl2_op_diff : l2Norm PZ (fun z ↦ condExpFn μX gHat (fun x ↦ hHat x - hRef x) z -
        condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z) ≤ r_G * (x ^ γ + y ^ γ) := by
    rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (by positivity), l2Norm_sq]
    exact (chi2MLE_operator_l2_error_of_l2 μX PZ hg₀ hgHat hg₀_ub hgHat_ub hd_m hd_sup).1.trans
      ((mul_le_mul_of_nonneg_left hr_sq (sq_nonneg _)).trans_eq (by ring))
  have hl1_op_diff : ∫ z, |condExpFn μX gHat (fun x ↦ hHat x - hRef x) z -
        condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z| ∂PZ ≤ r_G * (x ^ γ + y ^ γ) :=
    (l1_le_l2Norm_prob PZ (C := 4 * C_H)
      (Measurable.sub (measurable_condExpFn μX hgHat hd_m) (measurable_condExpFn μX hg₀ hd_m))
      fun z ↦ by
        dsimp only [Pi.sub_apply]
        linarith [abs_sub (condExpFn μX gHat (fun x ↦ hHat x - hRef x) z)
          (condExpFn μX g₀ (fun x ↦ hHat x - hRef x) z),
          abs_condExpFn_le μX hgHat hd_m hd_b z, abs_condExpFn_le μX hg₀ hd_m hd_b z]).trans
      hl2_op_diff
  have hl2_ref : l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) ≤
      C_H * r_G := by
    rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (by positivity), l2Norm_sq]
    exact (chi2MLE_operator_l2_error_of_l2 μX PZ hg₀ hgHat hg₀_ub hgHat_ub hhRef hbRef).1.trans
      ((mul_le_mul_of_nonneg_left hr_sq (sq_nonneg _)).trans_eq (by ring))
  have hPZ_sub : l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) ≤
      (x + y) + r_G * (x ^ γ + y ^ γ) :=
    (l2Norm_condExpFn_sub_le_tri μX PZ hg₀ hgHat hd_m hd_b).trans (add_le_add hd_l2 hl2_op_diff)
  have hcomb : α * x ^ 2 ≤ A₁ * δ_n * (x + y) + A₁ * δ_n ^ 2 + A₃ * r_G * (x + y) +
      (A₄ + A₅ * r_G) * r_G * (x ^ γ + y ^ γ) + B_ref := by
    have ht1 := mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hPZ_sub hδ) (δ_n ^ 2))
      (by positivity : (0 : ℝ) ≤ 64 * (C_Y + C_H))
    have ht2 : 64 * C_H * α *
        (δ_n * l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ hHat x - hRef x) + δ_n ^ 2) ≤
        64 * C_H * (δ_n * (x + y) + δ_n ^ 2) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hα1 (by positivity))
        (add_le_add_left (mul_le_mul_of_nonneg_left hd_l2 hδ) (δ_n ^ 2))
        (add_nonneg (mul_nonneg hδ (l2Norm_nonneg _ _)) (sq_nonneg _))
        (by positivity)).trans_eq (by ring)
    have ht3 := mul_le_mul_of_nonneg_left hl1_op_diff (by positivity : (0 : ℝ) ≤ 2 * C_Y + 4 * C_H)
    have ht4 : 2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat x - hRef x)) *
        l2Norm PZ (fun z ↦ condExpFn μX gHat hRef z - condExpFn μX g₀ hRef z) ≤
        2 * ((x + y) + r_G * (x ^ γ + y ^ γ)) * (C_H * r_G) := by
      linarith [mul_le_mul hPZ_sub hl2_ref (l2Norm_nonneg _ _) (by positivity)]
    dsimp only [stageTwoRhs] at hx_quad; dsimp only [A₁, A₃, A₄, A₅]; linarith
  have hx_sq_le := solve_chi2_two_var_sq hα hα1 hγ0 hγ1 (norm_nonneg _) (norm_nonneg _)
    (by positivity) (by positivity) (by positivity) (by positivity) hδ hr hB hy_sq hcomb
  have hdecomp : ‖toLpX μX PZ hg₀ hhHat hbHat - h₀‖ ^ 2 ≤ 2 * x ^ 2 + 2 * ‖w₀‖ ^ 2 * α ^ min β 2 :=
    direct_unconstrained_bias_decomp μX PZ hg₀ hα hβ (hHat := toLpX μX PZ hg₀ hhHat hbHat) hsrc
  linarith [show 2 * (9 * ((5 / 2 * A₁ ^ 2 + A₁ + 5 / 2 * A₃ ^ 2) * ((δ_n ^ 2 + r_G ^ 2) / α ^ 2) +
      (2 + 2 * (A₄ + A₅ * r_G) ^ 2) * ((δ_n ^ 2 + r_G ^ 2) / α ^ 2) ^ (1 / (2 - γ)) +
      3 * (B_ref / α))) = 18 * ((5 / 2 * A₁ ^ 2 + A₁ + 5 / 2 * A₃ ^ 2) *
      ((δ_n ^ 2 + r_G ^ 2) / α ^ 2) + (2 + 2 * (A₄ + A₅ * r_G) ^ 2) *
      ((δ_n ^ 2 + r_G ^ 2) / α ^ 2) ^ (1 / (2 - γ)) + 3 * (B_ref / α)) by ring]

end PrivateHelpers

/-! ### 1. Well-Specified Non-Iterative RDIV with Conditional MLE -/

section WellSpecifiedMLE

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- High-probability finite-sample $L^2(P_X)$ convergence rate for non-iterative Regularized
DeepIV with conditional MLE under realizability of the unconstrained Tikhonov target and a
uniform positive density lower bound. -/
theorem rdiv_mle_wellSpecified_rate (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C₀ C_G C_H C_Y α β δ_n : ℝ} {n : ℕ} (hn : 0 < n) {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {ℋ : Set (𝒳 → ℝ)}
    (hg₀_mem : g₀ ∈ 𝒢) (hC₀ : 0 < C₀) (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z)
    (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G) (hCY : 0 ≤ C_Y)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd)
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) β
      (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) w₀)
    (hCH : 0 < C_H) (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (hℋ_bdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H)
    {hStar : 𝒳 → ℝ} (hhStar_mem : hStar ∈ ℋ)
    (hhStar_eq : toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hℋ_meas hStar hhStar_mem)
        (hℋ_bdd hStar hhStar_mem) =
      iteratedTikhonovSeq (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) α
        (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) 1)
    (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hsep_H : HasCountablePointwiseDense ℋ)
    (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_n)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
    (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
    (hnδ : 2 * Real.log (2 + max C_G C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_mle : ∀ ω₁, IsConditionalMLE ω₁ 𝒢 (gHat ω₁)) :
    (let hg₀ := (h𝒢 g₀ hg₀_mem).1
    let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let K_G := Real.sqrt (C_G / C₀); let C_mle := (1024 * C_G / C₀) ^ 2 + 1024 / C₀
    let A₁ := 64 * (C_Y + C_H) * K_G + 64 * C_H; let A₂ := 64 * (C_Y + 2 * C_H)
    let A₃ := (2 * C_Y + 4 * C_H) * (K_G + 1) + 4 * C_H * K_G
    let C := 2 * (3 * A₁ ^ 2 + 2 * A₂ + 3 * A₃ ^ 2 + 4) * (1 + C_mle) + 2 * ‖w₀‖ ^ 2
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat, ∀ hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat,
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          C * (δ_n ^ 2 / α ^ 2 + α ^ min β 2) }
    0 < C ∧ 1 - 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H)))) ≤ P_joint.real G ∧
      P_joint.real Gᶜ ≤ 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))) := by
  intro hg₀ hPZ_map h₀ P_joint K_G C_mle A₁ A₂ A₃ C G
  have hCG : 0 < C_G := pos_of_isCondDensity_le_local PZ hg₀ (h𝒢 g₀ hg₀_mem).2
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀; have hδ : 0 < δ_n := hcrit_G.1
  let E := Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))
  obtain ⟨E₁, hE₁_m, hE₁_c, hE₁_sub⟩ := mle_wellSpecified_good_subset μX PZ hn hg₀_mem hC₀ hg₀_lb
    h𝒢 hsep_G hcrit_G ((log_bound_mono (le_max_left C_G C_H) hCG.le hδ).trans hnδ)
  have hE₁_c' : (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ᶜ ≤ 2 * E :=
    hE₁_c.trans (mul_le_mul_of_nonneg_left (exp_tail_mono_forty (le_max_left C_G C_H) hCG.le)
      (by norm_num))
  have ⟨hge, hle⟩ := joint_rdiv_prob_of_stageOne (C_G := C_G) μX PZ hg₀ PXYZ hjoint hCY hCH hα
    hY_bdd hn hsep_H hℋ_meas hℋ_bdd hhStar_mem hcrit_X (fun g hg ↦ (h𝒢 g hg).1) hcrit_Z
    ((log_bound_mono (le_max_right C_G C_H) hCH.le hδ).trans hnδ) hE₁_m hE₁_c' gHat hgHat_meas
    (fun ω₁ ↦ (hgHat_mle ω₁).1)
    (GoalPred := fun hHat hh ↦ ‖toLpX μX PZ hg₀ (hℋ_meas hHat hh) (hℋ_bdd hHat hh) - h₀‖ ^ 2 ≤
      C * (δ_n ^ 2 / α ^ 2 + α ^ min β 2))
    fun ω₁ hω₁ hHat hhHat hstage2 ↦ by
      have hCm_nn : 0 ≤ C_mle := by dsimp only [C_mle]; positivity
      have hhell : Real.sqrt (condSqHellinger μX PZ g₀ (gHat ω₁)) ≤ Real.sqrt C_mle * δ_n :=
        (Real.sqrt_le_sqrt (hE₁_sub hω₁ (gHat ω₁) (hgHat_mle ω₁))).trans_eq
          (by rw [Real.sqrt_mul hCm_nn, Real.sqrt_sq hδ.le])
      have hdet := mle_stageTwo_det_bound μX PZ hg₀ (h𝒢 _ (hgHat_mle ω₁).1).1 PXYZ hjoint hC₀
        hCG.le hg₀_lb (h𝒢 _ (hgHat_mle ω₁).1).2 hCY hCH hY_bdd hex hα hα1 hβ hsrc
        (hℋ_meas hHat hhHat) (hℋ_meas hStar hhStar_mem) (hℋ_bdd hHat hhHat)
        (hℋ_bdd hStar hhStar_mem) hδ.le le_rfl hhell (by rw [hhStar_eq]; simp) hstage2
      dsimp only at hdet
      rw [zero_div, add_zero, mul_pow, Real.sq_sqrt hCm_nn,
        show δ_n ^ 2 + C_mle * δ_n ^ 2 = (1 + C_mle) * δ_n ^ 2 by ring, mul_div_assoc, ← mul_assoc]
        at hdet
      have hMq : 0 ≤ 2 * (3 * A₁ ^ 2 + 2 * A₂ + 3 * A₃ ^ 2 + 4) * (1 + C_mle) := by
        dsimp only [A₁, A₂, A₃, K_G]; positivity
      exact hdet.trans ((add_le_add (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg zero_le_two (sq_nonneg ‖w₀‖))) (by positivity))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hMq) (Real.rpow_nonneg hα.le (min β 2))))
        |>.trans_eq (by dsimp only [C, A₁, A₂, A₃, K_G]; ring))
  exact ⟨by dsimp only [C]; positivity, by linarith, by linarith⟩

/-- Tuned corollary of `rdiv_mle_wellSpecified_rate` balancing variance `δ_n ^ 2 / α ^ 2` and
regularization bias `α ^ min β 2` via `α = δ_n ^ (2 / (2 + min β 2))` for `0 < δ_n ≤ 1`. -/
theorem rdiv_mle_wellSpecified_tuned_rate (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C₀ C_G C_H C_Y β δ_n : ℝ} {n : ℕ} (hn : 0 < n) {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {ℋ : Set (𝒳 → ℝ)}
    (hg₀_mem : g₀ ∈ 𝒢) (hC₀ : 0 < C₀) (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z)
    (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G) (hCY : 0 ≤ C_Y)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd)
    (hβ : 0 ≤ β) (hδ1 : δ_n ≤ 1) {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) β
      (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) w₀)
    (hCH : 0 < C_H) (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (hℋ_bdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H)
    (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hsep_H : HasCountablePointwiseDense ℋ)
    (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_n)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
    (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
    (hnδ : 2 * Real.log (2 + max C_G C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
    (hrealize : ∀ α : ℝ, 0 < α → α ≤ 1 →
      ∃ hStar ∈ ℋ, ∃ (hhS : Measurable hStar) (hbS : ∀ x, |hStar x| ≤ C_H),
        toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 hhS hbS =
          iteratedTikhonovSeq (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) α
            (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
              (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) 1)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_mle : ∀ ω₁, IsConditionalMLE ω₁ 𝒢 (gHat ω₁)) :
    (let hg₀ := (h𝒢 g₀ hg₀_mem).1
    let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let K_G := Real.sqrt (C_G / C₀); let C_mle := (1024 * C_G / C₀) ^ 2 + 1024 / C₀
    let A₁ := 64 * (C_Y + C_H) * K_G + 64 * C_H; let A₂ := 64 * (C_Y + 2 * C_H)
    let A₃ := (2 * C_Y + 4 * C_H) * (K_G + 1) + 4 * C_H * K_G
    let C := 2 * (3 * A₁ ^ 2 + 2 * A₂ + 3 * A₃ ^ 2 + 4) * (1 + C_mle) + 2 * ‖w₀‖ ^ 2
    let α := δ_n ^ (2 / (2 + min β 2))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat, ∀ hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat,
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          2 * C * δ_n ^ (2 * min β 2 / (2 + min β 2)) }
    0 < C ∧ 1 - 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H)))) ≤ P_joint.real G ∧
      P_joint.real Gᶜ ≤ 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))) := by
  intro hg₀ hPZ_map h₀ P_joint K_G C_mle A₁ A₂ A₃ C α G
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have : IsProbabilityMeasure P_joint := by dsimp only [P_joint]; infer_instance
  have hδ : 0 < δ_n := hcrit_G.1; have hb_nn := le_min hβ (by norm_num : (0 : ℝ) ≤ 2)
  have hden : 0 < 2 + 1 * min β 2 := by linarith
  have hα : 0 < α := Real.rpow_pos_of_pos hδ _
  have hα1 : α ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  obtain ⟨hStar, hhStar_mem, _, _, hhStar_eq⟩ := hrealize α hα hα1
  obtain ⟨hC_pos, hge, hle⟩ := rdiv_mle_wellSpecified_rate μX PZ PXYZ hjoint hn hg₀_mem hC₀ hg₀_lb
    h𝒢 hCY hY_bdd hex hα hα1 hβ hsrc hCH hℋ_meas hℋ_bdd hhStar_mem hhStar_eq hsep_G hsep_H
    hcrit_G hcrit_X hcrit_Z hnδ gHat hgHat_meas hgHat_mle
  have hsub : { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat),
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          C * (δ_n ^ 2 / α ^ 2 + α ^ min β 2) } ⊆ G := fun ω hω hHat hmin ↦ by
    have h1 := hω hHat hmin
    have hid := tuned_exp_identity hδ one_pos (b := min β 2) hden
    rw [div_one, Real.rpow_one, one_mul] at hid; rw [hid] at h1; exact h1.trans_eq (by ring)
  exact ⟨hC_pos, hge.trans (measureReal_mono hsub (measure_ne_top P_joint _)),
    (measureReal_mono (compl_subset_compl.mpr hsub) (measure_ne_top P_joint _)).trans hle⟩
end WellSpecifiedMLE

/-! ### 2. Misspecified Non-Iterative RDIV with Conditional MLE -/

section MisspecifiedMLE

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- High-probability finite-sample $L^2(P_X)$ convergence rate for non-iterative Regularized
DeepIV with conditional MLE under misspecified density and regression hypothesis classes
`gDagger ∈ 𝒢` (`condKLDiv μX PZ g₀ gDagger ≤ ENNReal.ofReal ε_G`, `C₀ ≤ gDagger`) and
`hDagger ∈ ℋ` (`‖hDagger - h₀‖ ≤ ε_H`). -/
theorem rdiv_mle_misspecified_rate (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C₀ C_G C_H C_Y α β δ_n ε_G ε_H : ℝ} {n : ℕ} (hn : 0 < n)
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {ℋ : Set (𝒳 → ℝ)} (hg₀ : IsCondDensity μX g₀) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hgD_lb : ∀ x z, C₀ ≤ gDagger x z)
    (hεG : 0 ≤ ε_G) (hkl : condKLDiv μX PZ g₀ gDagger ≤ ENNReal.ofReal ε_G)
    (hCY : 0 ≤ C_Y) (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint)
      hCY hY_bdd)
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β (leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) w₀)
    (hCH : 0 < C_H) (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (hℋ_bdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H)
    {hDagger : 𝒳 → ℝ} (hhD_mem : hDagger ∈ ℋ)
    (happrox : ‖toLpX μX PZ hg₀ (hℋ_meas hDagger hhD_mem) (hℋ_bdd hDagger hhD_mem) -
      leastNormNPIV μX PZ g₀ hg₀ PXYZ (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint)
        hCY hY_bdd hex‖ ≤ ε_H)
    (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hsep_H : HasCountablePointwiseDense ℋ)
    (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_n)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
    (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
    (hnδ : 2 * Real.log (2 + max C_G C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_mle : ∀ ω₁, IsConditionalMLE ω₁ 𝒢 (gHat ω₁)) :
    (let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let K_G := Real.sqrt (C_G / C₀)
    let C_miss := (1024 * C_G / C₀) ^ 2 + (1088 * C_G + 1024) / C₀ + 16
    let A₁ := 64 * (C_Y + C_H) * K_G + 64 * C_H; let A₂ := 64 * (C_Y + 2 * C_H)
    let A₃ := (2 * C_Y + 4 * C_H) * (K_G + 1) + 4 * C_H * K_G
    let M_quad := 2 * (3 * A₁ ^ 2 + 2 * A₂ + 3 * A₃ ^ 2 + 4)
    let C := M_quad * (5 + C_miss) + (4 * M_quad + 2) * ‖w₀‖ ^ 2 + 1
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat, ∀ hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat,
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          C * (δ_n ^ 2 / α ^ 2 + α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α + ε_G / α ^ 2) }
    0 < C ∧ 1 - 7 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H)))) ≤ P_joint.real G ∧
      P_joint.real Gᶜ ≤ 7 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))) := by
  intro hPZ_map h₀ P_joint K_G C_miss A₁ A₂ A₃ M_quad C G
  have hCG : 0 < C_G := pos_of_isCondDensity_le_local PZ hg₀ hg₀_ub
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀; have hδ : 0 < δ_n := hcrit_G.1
  let E := Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))
  obtain ⟨E₁, hE₁_m, hE₁_c, hE₁_sub⟩ := mle_misspecified_good_subset μX PZ hn hg₀ hC₀ hg₀_lb hg₀_ub
    h𝒢 hgD_mem hgD_lb hεG hkl hsep_G hcrit_G
    ((log_bound_mono (le_max_left C_G C_H) hCG.le hδ).trans hnδ)
  have hE₁_c' : (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ᶜ ≤ 3 * E :=
    hE₁_c.trans (mul_le_mul_of_nonneg_left (exp_tail_mono_forty (le_max_left C_G C_H) hCG.le)
      (by norm_num))
  have href_risk := popTikhonovRisk_approx_sub_unconstrained_le μX PZ hg₀ hα hα1 hβ hsrc happrox
  have ⟨hge, hle⟩ := joint_rdiv_prob_of_stageOne (C_G := C_G) μX PZ hg₀ PXYZ hjoint hCY hCH hα
    hY_bdd hn hsep_H hℋ_meas hℋ_bdd hhD_mem hcrit_X (fun g hg ↦ (h𝒢 g hg).1) hcrit_Z
    ((log_bound_mono (le_max_right C_G C_H) hCH.le hδ).trans hnδ) hE₁_m hE₁_c' gHat hgHat_meas
    (fun ω₁ ↦ (hgHat_mle ω₁).1)
    (GoalPred := fun hHat hh ↦ ‖toLpX μX PZ hg₀ (hℋ_meas hHat hh) (hℋ_bdd hHat hh) - h₀‖ ^ 2 ≤
      C * (δ_n ^ 2 / α ^ 2 + α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α + ε_G / α ^ 2))
    fun ω₁ hω₁ hHat hhHat hstage2 ↦ by
      have hCm_nn : 0 ≤ C_miss := by dsimp only [C_miss]; positivity
      have hdet := mle_stageTwo_det_bound μX PZ hg₀ (h𝒢 _ (hgHat_mle ω₁).1).1 PXYZ hjoint hC₀
        hCG.le hg₀_lb (h𝒢 _ (hgHat_mle ω₁).1).2 hCY hCH hY_bdd hex hα hα1 hβ hsrc
        (hℋ_meas hHat hhHat) (hℋ_meas hDagger hhD_mem) (hℋ_bdd hHat hhHat)
        (hℋ_bdd hDagger hhD_mem) hδ.le (by positivity)
        ((Real.sqrt_le_sqrt (hE₁_sub hω₁ (gHat ω₁) (hgHat_mle ω₁))).trans_eq
          (Real.sqrt_mul hCm_nn _))
        href_risk hstage2
      rw [mul_pow, Real.sq_sqrt hCm_nn, Real.sq_sqrt (by positivity)] at hdet
      exact mle_misspec_alg_bound hα hα1 hεG (by dsimp only [M_quad]; positivity) hCm_nn
        (sq_nonneg ‖w₀‖) hdet
  exact ⟨by dsimp only [C]; positivity, by linarith, by linarith⟩
end MisspecifiedMLE

/-! ### 3. Well-Specified Non-Iterative RDIV with Conditional $\chi^2$-MLE -/

section WellSpecifiedChi2MLE

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- High-probability finite-sample $L^2(P_X)$ convergence rate for non-iterative Regularized
DeepIV with conditional $\chi^2$-MLE under $\gamma$-smoothness of $\mathcal{H}$ and realizability
of the unconstrained Tikhonov target, requiring no uniform density lower bound on $g_0$. -/
theorem rdiv_chi2MLE_wellSpecified_rate (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_G C_H C_Y α β γ δ_n : ℝ} {n : ℕ} (hn : 0 < n) {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {ℋ : Set (𝒳 → ℝ)}
    (hg₀_mem : g₀ ∈ 𝒢) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G) (hCY : 0 ≤ C_Y)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd)
    (hα : 0 < α) (hα1 : α ≤ 1) (hδα : δ_n ≤ α) (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) β
      (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) w₀)
    (hCH : 0 < C_H) (hsmooth : IsGammaSmooth μX PZ g₀ ℋ γ) (hℋ_meas : ∀ h ∈ ℋ, Measurable h)
    (hℋ_bdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H) {hStar : 𝒳 → ℝ} (hhStar_mem : hStar ∈ ℋ)
    (hhStar_eq : toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hℋ_meas hStar hhStar_mem)
        (hℋ_bdd hStar hhStar_mem) =
      iteratedTikhonovSeq (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) α
        (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) 1)
    (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hsep_H : HasCountablePointwiseDense ℋ)
    (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_n)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_n)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
    (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
    (hnδ : 2 * Real.log (2 + C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_chi2 : ∀ ω₁, IsChi2MLE μX ω₁ 𝒢 (gHat ω₁)) :
    (let hg₀ := (h𝒢 g₀ hg₀_mem).1
    let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let C_chi2 := μX.real univ * (54 + 5184 * C_G); let A₁ := 64 * (C_Y + 2 * C_H)
    let A₃ := 2 * C_H; let K_ub := 2 * C_Y + 4 * C_H + 64 * (C_Y + C_H) + 2 * C_H * Real.sqrt C_chi2
    let C := 18 * ((5 / 2 * A₁ ^ 2 + A₁ + 5 / 2 * A₃ ^ 2 + 2 + 2 * K_ub ^ 2) * (1 + C_chi2)) +
      2 * ‖w₀‖ ^ 2
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat, ∀ hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat,
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          C * ((δ_n ^ 2 / α ^ 2) ^ (1 / (2 - γ)) + α ^ min β 2) }
    0 < C ∧ 1 - 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H)))) ≤ P_joint.real G ∧
      P_joint.real Gᶜ ≤ 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))) := by
  intro hg₀ hPZ_map h₀ P_joint C_chi2 A₁ A₃ K_ub C G
  have hCG : 0 < C_G := pos_of_isCondDensity_le_local PZ hg₀ (h𝒢 g₀ hg₀_mem).2
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀; have hδ : 0 < δ_n := hcrit_G.1
  have hδ1 := hδα.trans hα1; have hCc_nn : 0 ≤ C_chi2 := mul_nonneg measureReal_nonneg (by linarith)
  let E := Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))
  obtain ⟨E₁, hE₁_m, hE₁_c, hE₁_sub⟩ := chi2MLE_l1_sq_good_subset (ε_G := 0) μX PZ hn hg₀
    (h𝒢 g₀ hg₀_mem).2 h𝒢 hg₀_mem (by simp [condL2DensitySq_def]) hsep_G hcrit_G hcrit_sq
  have hE₁_c' : (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ᶜ ≤ 2 * E :=
    hE₁_c.trans (mul_le_mul_of_nonneg_left (exp_tail_chi2_le_forty hCG.le (le_max_left C_G C_H))
      (by norm_num))
  have ⟨hge, hle⟩ := joint_rdiv_prob_of_stageOne (C_G := C_G) μX PZ hg₀ PXYZ hjoint hCY hCH hα
    hY_bdd hn hsep_H hℋ_meas hℋ_bdd hhStar_mem hcrit_X (fun g hg ↦ (h𝒢 g hg).1) hcrit_Z hnδ
    hE₁_m hE₁_c' gHat hgHat_meas (fun ω₁ ↦ (hgHat_chi2 ω₁).1)
    (GoalPred := fun hHat hh ↦ ‖toLpX μX PZ hg₀ (hℋ_meas hHat hh) (hℋ_bdd hHat hh) - h₀‖ ^ 2 ≤
      C * ((δ_n ^ 2 / α ^ 2) ^ (1 / (2 - γ)) + α ^ min β 2))
    fun ω₁ hω₁ hHat hhHat hstage2 ↦ by
      have hl1 : Real.sqrt (condL1DensitySq μX PZ g₀ (gHat ω₁)) ≤ Real.sqrt C_chi2 * δ_n :=
        (Real.sqrt_le_sqrt (hE₁_sub hω₁ (gHat ω₁) (hgHat_chi2 ω₁))).trans_eq
          (by rw [add_zero, Real.sqrt_mul hCc_nn, Real.sqrt_sq hδ.le])
      have hdet := chi2_stageTwo_det_bound μX PZ hg₀ (h𝒢 _ (hgHat_chi2 ω₁).1).1 (h𝒢 g₀ hg₀_mem).2
        (h𝒢 _ (hgHat_chi2 ω₁).1).2 PXYZ hjoint hCY hCH hY_bdd hex hα hα1 hβ hγ0 hγ1 hsrc hsmooth
        hhHat hhStar_mem (hℋ_meas hHat hhHat) (hℋ_meas hStar hhStar_mem)
        (hℋ_bdd hHat hhHat) (hℋ_bdd hStar hhStar_mem) hδ.le (by positivity) le_rfl hl1
        (by rw [hhStar_eq]; simp) hstage2
      have hK_le : 2 * C_Y + 4 * C_H + 64 * (C_Y + C_H) * δ_n +
          2 * C_H * (Real.sqrt C_chi2 * δ_n) ≤ K_ub := by
        dsimp only [K_ub]
        linarith [mul_le_mul_of_nonneg_left hδ1 (by positivity : 0 ≤ 64 * (C_Y + C_H)),
          mul_le_mul_of_nonneg_left hδ1 (by positivity : 0 ≤ 2 * C_H * Real.sqrt C_chi2)]
      exact chi2_wellSpec_alg_bound hα hδ hδα hγ1 hCc_nn (by dsimp only [A₁, A₃]; positivity)
        (by positivity) hK_le (sq_nonneg ‖w₀‖) hdet
  exact ⟨by dsimp only [C]; positivity, by linarith, by linarith⟩

/-- Tuned corollary of `rdiv_chi2MLE_wellSpecified_rate` balancing
`(δ_n ^ 2 / α ^ 2) ^ (1 / (2 - γ))` and regularization bias `α ^ min β 2` via
`α = δ_n ^ (2 / (2 + (2 - γ) * min β 2))` for `0 < δ_n ≤ 1`. -/
theorem rdiv_chi2MLE_wellSpecified_tuned_rate (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ}
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_G C_H C_Y β γ δ_n : ℝ} {n : ℕ} (hn : 0 < n) {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {ℋ : Set (𝒳 → ℝ)}
    (hg₀_mem : g₀ ∈ 𝒢) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G) (hCY : 0 ≤ C_Y)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd)
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ1 : δ_n ≤ 1)
    {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) β
      (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) w₀)
    (hCH : 0 < C_H) (hsmooth : IsGammaSmooth μX PZ g₀ ℋ γ) (hℋ_meas : ∀ h ∈ ℋ, Measurable h)
    (hℋ_bdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H)
    (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hsep_H : HasCountablePointwiseDense ℋ)
    (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_n)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_n)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
    (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
    (hnδ : 2 * Real.log (2 + C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
    (hrealize : ∀ α : ℝ, 0 < α → α ≤ 1 →
      ∃ hStar ∈ ℋ, ∃ (hhS : Measurable hStar) (hbS : ∀ x, |hStar x| ≤ C_H),
        toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 hhS hbS =
          iteratedTikhonovSeq (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) α
            (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
              (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) 1)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_chi2 : ∀ ω₁, IsChi2MLE μX ω₁ 𝒢 (gHat ω₁)) :
    (let hg₀ := (h𝒢 g₀ hg₀_mem).1
    let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let C_chi2 := μX.real univ * (54 + 5184 * C_G); let A₁ := 64 * (C_Y + 2 * C_H)
    let A₃ := 2 * C_H; let K_ub := 2 * C_Y + 4 * C_H + 64 * (C_Y + C_H) + 2 * C_H * Real.sqrt C_chi2
    let C := 18 * ((5 / 2 * A₁ ^ 2 + A₁ + 5 / 2 * A₃ ^ 2 + 2 + 2 * K_ub ^ 2) * (1 + C_chi2)) +
      2 * ‖w₀‖ ^ 2
    let α := δ_n ^ (2 / (2 + (2 - γ) * min β 2))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat, ∀ hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat,
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          2 * C * δ_n ^ (2 * min β 2 / (2 + (2 - γ) * min β 2)) }
    0 < C ∧ 1 - 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H)))) ≤ P_joint.real G ∧
      P_joint.real Gᶜ ≤ 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))) := by
  intro hg₀ hPZ_map h₀ P_joint C_chi2 A₁ A₃ K_ub C α G
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have : IsProbabilityMeasure P_joint := by dsimp only [P_joint]; infer_instance
  have hδ : 0 < δ_n := hcrit_G.1; have h2γ : 0 < 2 - γ := by linarith
  have hb_nn := le_min hβ (by norm_num : (0 : ℝ) ≤ 2)
  have hden : 0 < 2 + (2 - γ) * min β 2 := by nlinarith
  have hα : 0 < α := Real.rpow_pos_of_pos hδ _
  have hα1 : α ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hδα : δ_n ≤ α := by
    conv_lhs => rw [← Real.rpow_one δ_n]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ((div_le_one hden).mpr (by nlinarith))
  obtain ⟨hStar, hhStar_mem, _, _, hhStar_eq⟩ := hrealize α hα hα1
  obtain ⟨hC_pos, hge, hle⟩ := rdiv_chi2MLE_wellSpecified_rate μX PZ PXYZ hjoint hn hg₀_mem h𝒢
    hCY hY_bdd hex hα hα1 hδα hβ hγ0 hγ1 hsrc hCH hsmooth hℋ_meas hℋ_bdd hhStar_mem hhStar_eq
    hsep_G hsep_H hcrit_G hcrit_sq hcrit_X hcrit_Z hnδ gHat hgHat_meas hgHat_chi2
  have hsub : { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat),
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          C * ((δ_n ^ 2 / α ^ 2) ^ (1 / (2 - γ)) + α ^ min β 2) } ⊆ G :=
    fun ω hω hHat hmin ↦
      (hω hHat hmin).trans_eq (by rw [tuned_exp_identity hδ h2γ (b := min β 2) hden]; ring)
  exact ⟨hC_pos, hge.trans (measureReal_mono hsub (measure_ne_top P_joint _)),
    (measureReal_mono (compl_subset_compl.mpr hsub) (measure_ne_top P_joint _)).trans hle⟩
end WellSpecifiedChi2MLE

/-! ### 4. Misspecified Non-Iterative RDIV with Conditional $\chi^2$-MLE -/

section MisspecifiedChi2MLE

variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- High-probability finite-sample $L^2(P_X)$ convergence rate for non-iterative Regularized
DeepIV with conditional $\chi^2$-MLE under $\gamma$-smoothness of $\mathcal{H}$ and misspecified
density/regression classes (`condL2DensitySq μX PZ g₀ gDagger ≤ ε_G`, `‖hDagger - h₀‖ ≤ ε_H`),
requiring no uniform positive density lower bound on $g_0$. -/
theorem rdiv_chi2MLE_misspecified_rate (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_G C_H C_Y α β γ δ_n ε_G ε_H : ℝ} {n : ℕ} (hn : 0 < n)
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {ℋ : Set (𝒳 → ℝ)} (hg₀ : IsCondDensity μX g₀)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G) (hCY : 0 ≤ C_Y)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint)
      hCY hY_bdd)
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β (leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) w₀)
    (hCH : 0 < C_H) (hsmooth : IsGammaSmooth μX PZ g₀ ℋ γ) (hℋ_meas : ∀ h ∈ ℋ, Measurable h)
    (hℋ_bdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H) {hDagger : 𝒳 → ℝ} (hhD_mem : hDagger ∈ ℋ)
    (happrox : ‖toLpX μX PZ hg₀ (hℋ_meas hDagger hhD_mem) (hℋ_bdd hDagger hhD_mem) -
      leastNormNPIV μX PZ g₀ hg₀ PXYZ (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint)
        hCY hY_bdd hex‖ ≤ ε_H)
    (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hsep_H : HasCountablePointwiseDense ℋ)
    (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_n)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_n)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
    (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
    (hnδ : 2 * Real.log (2 + C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_chi2 : ∀ ω₁, IsChi2MLE μX ω₁ 𝒢 (gHat ω₁)) :
    (let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let C_chi2 := μX.real univ * (54 + 5184 * C_G); let A₁ := 64 * (C_Y + 2 * C_H)
    let A₃ := 2 * C_H; let B₄ := 2 * C_Y + 4 * C_H + 64 * (C_Y + C_H) * δ_n
    let K_sq := 2 * B₄ ^ 2 + 8 * C_H ^ 2 * C_chi2 * (δ_n ^ 2 + ε_G)
    let M₁ := 18 * ((5 / 2 * A₁ ^ 2 + A₁ + 5 / 2 * A₃ ^ 2) * (1 + C_chi2))
    let M₂ := 18 * ((2 + 2 * K_sq) * (1 + C_chi2))
    let C := M₁ + M₂ + 216 + (216 + 2) * ‖w₀‖ ^ 2 + 1
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat, ∀ hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat,
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          C * (((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) + (δ_n ^ 2 + ε_G) / α ^ 2 +
            α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) }
    0 < C ∧ 1 - 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H)))) ≤ P_joint.real G ∧
      P_joint.real Gᶜ ≤ 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))) := by
  intro hPZ_map h₀ P_joint C_chi2 A₁ A₃ B₄ K_sq M₁ M₂ C G
  have hCG : 0 < C_G := pos_of_isCondDensity_le_local PZ hg₀ hg₀_ub
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀; have hδ : 0 < δ_n := hcrit_G.1
  have hεG : 0 ≤ ε_G := (condL2DensitySq_nonneg μX PZ g₀ gDagger).trans hmiss
  have hCc_nn : 0 ≤ C_chi2 := mul_nonneg measureReal_nonneg (by linarith)
  let E := Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))
  obtain ⟨E₁, hE₁_m, hE₁_c, hE₁_sub⟩ := chi2MLE_l1_sq_good_subset μX PZ hn hg₀ hg₀_ub h𝒢
    hgD_mem hmiss hsep_G hcrit_G hcrit_sq
  have hE₁_c' : (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ᶜ ≤ 2 * E :=
    hE₁_c.trans (mul_le_mul_of_nonneg_left (exp_tail_chi2_le_forty hCG.le (le_max_left C_G C_H))
      (by norm_num))
  have href_risk := popTikhonovRisk_approx_sub_unconstrained_le μX PZ hg₀ hα hα1 hβ hsrc happrox
  have ⟨hge, hle⟩ := joint_rdiv_prob_of_stageOne (C_G := C_G) μX PZ hg₀ PXYZ hjoint hCY hCH hα
    hY_bdd hn hsep_H hℋ_meas hℋ_bdd hhD_mem hcrit_X (fun g hg ↦ (h𝒢 g hg).1) hcrit_Z hnδ
    hE₁_m hE₁_c' gHat hgHat_meas (fun ω₁ ↦ (hgHat_chi2 ω₁).1)
    (GoalPred := fun hHat hh ↦ ‖toLpX μX PZ hg₀ (hℋ_meas hHat hh) (hℋ_bdd hHat hh) - h₀‖ ^ 2 ≤
      C * (((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) + (δ_n ^ 2 + ε_G) / α ^ 2 +
        α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α))
    fun ω₁ hω₁ hHat hhHat hstage2 ↦ chi2_misspec_alg_bound hα hα1 hεG hγ1 hCc_nn
      (by dsimp only [A₁, A₃]; positivity) (sq_nonneg ‖w₀‖)
      (chi2_stageTwo_det_bound μX PZ hg₀ (h𝒢 _ (hgHat_chi2 ω₁).1).1 hg₀_ub
        (h𝒢 _ (hgHat_chi2 ω₁).1).2 PXYZ hjoint hCY hCH hY_bdd hex hα hα1 hβ hγ0 hγ1 hsrc hsmooth
        hhHat hhD_mem (hℋ_meas hHat hhHat) (hℋ_meas hDagger hhD_mem) (hℋ_bdd hHat hhHat)
        (hℋ_bdd hDagger hhD_mem) hδ.le (by positivity) (by positivity)
        ((Real.sqrt_le_sqrt (hE₁_sub hω₁ (gHat ω₁) (hgHat_chi2 ω₁))).trans_eq
          (Real.sqrt_mul hCc_nn _))
        href_risk hstage2)
  exact ⟨by dsimp only [C, M₁, M₂, K_sq]; positivity, by linarith, by linarith⟩

/-- Small-error corollary of `rdiv_chi2MLE_misspecified_rate` in the regime
`δ_n ^ 2 + ε_G ≤ α ^ 2`, absorbing `(δ_n ^ 2 + ε_G) / α ^ 2` into
`((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ))` with a constant independent of `δ_n, α, ε_G, ε_H`. -/
theorem rdiv_chi2MLE_misspecified_rate_of_le (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_G C_H C_Y α β γ δ_n ε_G ε_H : ℝ} {n : ℕ} (hn : 0 < n)
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {ℋ : Set (𝒳 → ℝ)} (hg₀ : IsCondDensity μX g₀)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G) (hCY : 0 ≤ C_Y)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint)
      hCY hY_bdd)
    (hα : 0 < α) (hα1 : α ≤ 1) (h_le : δ_n ^ 2 + ε_G ≤ α ^ 2)
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β (leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) w₀)
    (hCH : 0 < C_H) (hsmooth : IsGammaSmooth μX PZ g₀ ℋ γ) (hℋ_meas : ∀ h ∈ ℋ, Measurable h)
    (hℋ_bdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H) {hDagger : 𝒳 → ℝ} (hhD_mem : hDagger ∈ ℋ)
    (happrox : ‖toLpX μX PZ hg₀ (hℋ_meas hDagger hhD_mem) (hℋ_bdd hDagger hhD_mem) -
      leastNormNPIV μX PZ g₀ hg₀ PXYZ (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint)
        hCY hY_bdd hex‖ ≤ ε_H)
    (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hsep_H : HasCountablePointwiseDense ℋ)
    (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_n)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_n)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
    (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
    (hnδ : 2 * Real.log (2 + C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_chi2 : ∀ ω₁, IsChi2MLE μX ω₁ 𝒢 (gHat ω₁)) :
    (let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let C_chi2 := μX.real univ * (54 + 5184 * C_G); let A₁ := 64 * (C_Y + 2 * C_H)
    let A₃ := 2 * C_H; let B₄_ub := 2 * C_Y + 4 * C_H + 64 * (C_Y + C_H)
    let K_ub := 2 * B₄_ub ^ 2 + 8 * C_H ^ 2 * C_chi2
    let M₁ := 18 * ((5 / 2 * A₁ ^ 2 + A₁ + 5 / 2 * A₃ ^ 2) * (1 + C_chi2))
    let M₂ := 18 * ((2 + 2 * K_ub) * (1 + C_chi2))
    let C := 2 * (M₁ + M₂ + 216 + (216 + 2) * ‖w₀‖ ^ 2 + 1)
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat, ∀ hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat,
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          C * (((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) +
            α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) }
    0 < C ∧ 1 - 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H)))) ≤ P_joint.real G ∧
      P_joint.real Gᶜ ≤ 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))) := by
  intro hPZ_map h₀ P_joint C_chi2 A₁ A₃ B₄_ub K_ub M₁ M₂ C G
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have : IsProbabilityMeasure P_joint := by dsimp only [P_joint]; infer_instance
  have hδ : 0 < δ_n := hcrit_G.1; have hεG := (condL2DensitySq_nonneg μX PZ g₀ gDagger).trans hmiss
  have hδ1 : δ_n ≤ 1 := by nlinarith
  have hCc_nn : 0 ≤ C_chi2 :=
    mul_nonneg measureReal_nonneg (by linarith [pos_of_isCondDensity_le_local PZ hg₀ hg₀_ub])
  have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁, A₁, A₃]; positivity
  have hC_pos : 0 < C := by dsimp only [C, M₁, M₂, K_ub, B₄_ub]; positivity
  obtain ⟨_, hge, hle⟩ := rdiv_chi2MLE_misspecified_rate μX PZ PXYZ hjoint hn hg₀ hg₀_ub h𝒢
    hgD_mem hmiss hCY hY_bdd hex hα hα1 hβ hγ0 hγ1 hsrc hCH hsmooth hℋ_meas hℋ_bdd
    hhD_mem happrox hsep_G hsep_H hcrit_G hcrit_sq hcrit_X hcrit_Z hnδ gHat hgHat_meas hgHat_chi2
  let B₄ := 2 * C_Y + 4 * C_H + 64 * (C_Y + C_H) * δ_n
  let K_sq := 2 * B₄ ^ 2 + 8 * C_H ^ 2 * C_chi2 * (δ_n ^ 2 + ε_G)
  let M₂' := 18 * ((2 + 2 * K_sq) * (1 + C_chi2))
  have hsub : { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat),
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          (M₁ + M₂' + 216 + (216 + 2) * ‖w₀‖ ^ 2 + 1) *
            (((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) + (δ_n ^ 2 + ε_G) / α ^ 2 +
              α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) } ⊆ G := fun ω hω hHat hmin ↦
    (chi2_misspec_le_alg_bound (C_chi2 := C_chi2) (M₁ := M₁) (C_H := C_H) (B₄ := B₄)
      (B₄_ub := B₄_ub) (W_term := 216 + (216 + 2) * ‖w₀‖ ^ 2 + 1)
      (R := α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α)
      hα (by positivity) (h_le.trans (pow_le_one₀ hα.le hα1)) h_le hγ1 hCc_nn hM₁_nn
      (by positivity) (by dsimp only [B₄, B₄_ub]; nlinarith) (by positivity)
      (add_nonneg (Real.rpow_nonneg hα.le _) (by positivity))
      ((hω hHat hmin).trans_eq (by dsimp only [M₂', K_sq]; ring))).trans_eq
      (by dsimp only [C, M₂, K_ub]; ring)
  exact ⟨hC_pos, hge.trans (measureReal_mono hsub (measure_ne_top P_joint _)),
    (measureReal_mono (compl_subset_compl.mpr hsub) (measure_ne_top P_joint _)).trans hle⟩

/-- Tuned corollary of `rdiv_chi2MLE_misspecified_rate_of_le` for `u := δ_n ^ 2 + max ε_G (ε_H ^ 2)`
with `u < 1`, selecting `α = u ^ (1 / (2 + (2 - γ) * min β 1))` to achieve the rate
`O(u ^ (min β 1 / (2 + (2 - γ) * min β 1)))`. -/
theorem rdiv_chi2MLE_misspecified_tuned_rate (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_G C_H C_Y β γ δ_n ε_G ε_H : ℝ} {n : ℕ} (hn : 0 < n)
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {ℋ : Set (𝒳 → ℝ)} (hg₀ : IsCondDensity μX g₀)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hmiss : condL2DensitySq μX PZ g₀ gDagger ≤ ε_G) (hCY : 0 ≤ C_Y)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint)
      hCY hY_bdd)
    (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hu1 : δ_n ^ 2 + max ε_G (ε_H ^ 2) < 1)
    {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β (leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) w₀)
    (hCH : 0 < C_H) (hsmooth : IsGammaSmooth μX PZ g₀ ℋ γ) (hℋ_meas : ∀ h ∈ ℋ, Measurable h)
    (hℋ_bdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H) {hDagger : 𝒳 → ℝ} (hhD_mem : hDagger ∈ ℋ)
    (happrox : ‖toLpX μX PZ hg₀ (hℋ_meas hDagger hhD_mem) (hℋ_bdd hDagger hhD_mem) -
      leastNormNPIV μX PZ g₀ hg₀ PXYZ (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint)
        hCY hY_bdd hex‖ ≤ ε_H)
    (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hsep_H : HasCountablePointwiseDense ℋ)
    (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_n)
    (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_n)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
    (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
    (hnδ : 2 * Real.log (2 + C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_chi2 : ∀ ω₁, IsChi2MLE μX ω₁ 𝒢 (gHat ω₁)) :
    (let hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hCY hY_bdd hex
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let C_chi2 := μX.real univ * (54 + 5184 * C_G); let A₁ := 64 * (C_Y + 2 * C_H)
    let A₃ := 2 * C_H; let B₄_ub := 2 * C_Y + 4 * C_H + 64 * (C_Y + C_H)
    let K_ub := 2 * B₄_ub ^ 2 + 8 * C_H ^ 2 * C_chi2
    let M₁ := 18 * ((5 / 2 * A₁ ^ 2 + A₁ + 5 / 2 * A₃ ^ 2) * (1 + C_chi2))
    let M₂ := 18 * ((2 + 2 * K_ub) * (1 + C_chi2))
    let C := 2 * (M₁ + M₂ + 216 + (216 + 2) * ‖w₀‖ ^ 2 + 1)
    let u := δ_n ^ 2 + max ε_G (ε_H ^ 2)
    let α := u ^ (1 / (2 + (2 - γ) * min β 1))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat, ∀ hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat,
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          3 * C * u ^ (min β 1 / (2 + (2 - γ) * min β 1)) }
    0 < C ∧ 1 - 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H)))) ≤ P_joint.real G ∧
      P_joint.real Gᶜ ≤ 6 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G C_H))))) := by
  intro hPZ_map h₀ P_joint C_chi2 A₁ A₃ B₄_ub K_ub M₁ M₂ C u α G
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have : IsProbabilityMeasure P_joint := by dsimp only [P_joint]; infer_instance
  have hεG : 0 ≤ ε_G := (condL2DensitySq_nonneg μX PZ g₀ gDagger).trans hmiss
  have hu_pos : 0 < u :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hcrit_G.1) (hεG.trans (le_max_left _ _))
  have hu_le1 : u ≤ 1 := hu1.le; have h2γ : 0 < 2 - γ := by linarith
  have hb_nn := le_min hβ zero_le_one; have hden : 0 < 2 + (2 - γ) * min β 1 := by nlinarith
  have hα : 0 < α := Real.rpow_pos_of_pos hu_pos _
  have hα1 : α ≤ 1 := Real.rpow_le_one hu_pos.le hu_le1 (by positivity)
  have hα_sq : α ^ 2 = u ^ (2 / (2 + (2 - γ) * min β 1)) := by
    rw [← Real.rpow_natCast α 2, ← Real.rpow_mul hu_pos.le]; congr 1; push_cast; ring
  have hu_le_α2 : u ≤ α ^ 2 := by
    rw [hα_sq]; conv_lhs => rw [← Real.rpow_one u]
    exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 ((div_le_one hden).mpr (by nlinarith))
  have hde_le_u : δ_n ^ 2 + ε_G ≤ u := add_le_add le_rfl (le_max_left _ _)
  obtain ⟨hC_pos, hge, hle⟩ := rdiv_chi2MLE_misspecified_rate_of_le μX PZ PXYZ hjoint hn hg₀ hg₀_ub
    h𝒢 hgD_mem hmiss hCY hY_bdd hex hα hα1 (hde_le_u.trans hu_le_α2) hβ hγ0 hγ1 hsrc hCH
    hsmooth hℋ_meas hℋ_bdd hhD_mem happrox hsep_G hsep_H hcrit_G hcrit_sq hcrit_X hcrit_Z hnδ
    gHat hgHat_meas hgHat_chi2
  have hsub : { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hmin : IsEmpTikhonovMinimizer μX ω.2 α (gHat ω.1) ℋ 0 hHat),
        ‖toLpX μX PZ hg₀ (hℋ_meas hHat hmin.1) (hℋ_bdd hHat hmin.1) - h₀‖ ^ 2 ≤
          C * (((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) +
            α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α) } ⊆ G := fun ω hω hHat hmin ↦ by
    have hdiv_u : u / α ^ 2 = u ^ ((2 - γ) * min β 1 / (2 + (2 - γ) * min β 1)) := by
      rw [hα_sq]; conv_lhs => enter [1]; rw [← Real.rpow_one u]
      rw [← Real.rpow_sub hu_pos]; congr 1; field_simp [hden.ne']; ring
    have ht1 : ((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) ≤
        u ^ (min β 1 / (2 + (2 - γ) * min β 1)) :=
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hde_le_u (sq_nonneg α))
        (by positivity)).trans_eq (by
          rw [hdiv_u, ← Real.rpow_mul hu_pos.le]; congr 1; field_simp [h2γ.ne', hden.ne'])
    have ht2 : α ^ (min (β + 1) 2 - 1) = u ^ (min β 1 / (2 + (2 - γ) * min β 1)) := by
      rw [min_add_one_sub_one_eq, ← Real.rpow_mul hu_pos.le]; congr 1; ring
    have ht3 : ε_H ^ 2 / α ≤ u ^ (min β 1 / (2 + (2 - γ) * min β 1)) := by
      have hdiv1 : u / α = u ^ ((1 + (2 - γ) * min β 1) / (2 + (2 - γ) * min β 1)) := by
        dsimp only [α]; conv_lhs => enter [1]; rw [← Real.rpow_one u]
        rw [← Real.rpow_sub hu_pos]; congr 1; field_simp [hden.ne']; ring
      exact (div_le_div_of_nonneg_right ((le_max_right _ _).trans
        (le_add_of_nonneg_left (sq_nonneg _))) hα.le).trans (hdiv1.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1
          (div_le_div_of_nonneg_right (by nlinarith) hden.le)))
    exact (hω hHat hmin).trans ((mul_le_mul_of_nonneg_left (by linarith :
      ((δ_n ^ 2 + ε_G) / α ^ 2) ^ (1 / (2 - γ)) + α ^ (min (β + 1) 2 - 1) + ε_H ^ 2 / α ≤
        3 * u ^ (min β 1 / (2 + (2 - γ) * min β 1))) hC_pos.le).trans_eq (by ring))
  exact ⟨hC_pos, hge.trans (measureReal_mono hsub (measure_ne_top P_joint _)),
    (measureReal_mono (compl_subset_compl.mpr hsub) (measure_ne_top P_joint _)).trans hle⟩
end MisspecifiedChi2MLE

end Papers.arxiv_2403_04236
