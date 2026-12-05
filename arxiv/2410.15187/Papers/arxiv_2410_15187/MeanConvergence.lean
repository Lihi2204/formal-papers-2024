module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.Defs

/-!
# Proposition 1: Expectation Convergence and `O(T⁻¹)` Bias (`arXiv:2410.15187v1`)

Formalizes Proposition 1 (`\label{prop1}`, `\eqref{eq:mean-convergence}`) of `arXiv:2410.15187v1`
under standard Lean axioms:
* Quantitative expectation bias decomposition splitting periodogram non-resonant bias, resonant
  sub-manifold cutoff, and `setIntegral_Ioc_mul_sub_sum_le` discretization error
  (`norm_integral_polyspectralMeanEst_sub_le`),
* `E[polyspectralMeanEst T X g] → polyspectralMean X P g` as `T → ∞`
  (`prop1_expectation_tendsto`, `prop1_expectation_tendsto_real`),
* `O(T⁻¹)` bias bound under `HasDiscretizationRate g` (`prop1_expectation_bias_O_inv_T`,
  `prop1_expectation_bias_real_O_inv_T`).
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section MeanConvergence

private lemma integrableOn_polyspectralDensity_mul {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω}
    (hh : HasCumulantFirstMoment k X P) {g : (Fin k → ℝ) → ℂ}
    (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    IntegrableOn (fun θ ↦ polyspectralDensity X P θ * g θ)
      (torusIocBox k) (torusMeasure k) := by
  have hsum := summable_abs_autocumulant_of_hasCumulantFirstMoment hh
  exact (integrableOn_mul_of_continuous_of_isBoundedOnTorus
    (continuous_polyspectralDensity hsum) hb hc).mono_set (torusIocBox_subset_torusBox k)

private lemma integral_polyspectralMeanEst_eq {k T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℤ → Ω → ℝ}
    (hX : IsMomentStationaryUpTo (k + 1) X P) (g : (Fin k → ℝ) → ℂ) :
    ∫ ω, polyspectralMeanEst T X g ω ∂P = ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
      ∑ θ ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
        (∫ ω, higherPeriodogram T k X θ ω ∂P) * g θ * (nonResonantIndicator θ : ℂ) := by
  have hint_p θ : Integrable (higherPeriodogram T k X θ) P := memLp_one_iff_integrable.mp <| by
    simpa using memLp_higherPeriodogram (r := 1) le_rfl (fun t ↦ by simpa using hX.memLp t) T θ
  simp_rw [polyspectralMeanEst_def]
  rw [integral_const_mul, integral_finsetSum _ fun θ _ ↦ ((hint_p θ).mul_const _).mul_const _]
  congr 1
  exact sum_congr rfl fun θ _ ↦ by simp_rw [integral_mul_const]

/-- Quantitative expectation bias bound for `polyspectralMeanEst T X g` (`Proposition 1`):
combines non-resonant periodogram bias (`O(T⁻¹)`), resonant sub-manifold truncation (`O(T⁻¹)`),
and Lipschitz-weight torus Riemann discretization error. -/
theorem norm_integral_polyspectralMeanEst_sub_le {k T : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hX : IsMomentStationaryUpTo (k + 1) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ k + 1 → HasAssumptionA m X P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    let B := sSup ((fun θ ↦ ‖g θ‖) '' torusBox k)
    ‖(∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g‖ ≤
      cumulantZeroNorm k X P *
          (∫ θ in torusIocBox k, ‖g θ - torusStepApprox T g θ‖ ∂(torusMeasure k)) +
        ((2 * Real.pi) ^ k *
          (periodogramBiasBound k X P * B + ((2 ^ k - 1 : ℕ) : ℝ) * cumulantZeroNorm k X P * B +
            (k : ℝ) * (3 * cumulantZeroNorm k X P * B +
              cumulantFirstMomentNorm k X P * (2 * Real.pi) * B))) * (T : ℝ)⁻¹ := by
  classical
  obtain ⟨B₀, _, hB₀⟩ := hb.exists_nonneg
  let B := sSup ((fun θ ↦ ‖g θ‖) '' torusBox k)
  have hB_nn : 0 ≤ B := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  have hB_bd : ∀ θ : Fin k → ℝ, θ ∈ torusBox k → ‖g θ‖ ≤ B := fun θ hθ ↦
    le_csSup ⟨B₀, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hB₀ x hx⟩ ⟨θ, hθ, rfl⟩
  have hB_bd' : ∀ θ : Fin k → ℝ, (∀ j : Fin k, θ j ∈ Set.Icc (-Real.pi) Real.pi) → ‖g θ‖ ≤ B :=
    fun θ hθ ↦ hB_bd θ fun j _ ↦ hθ j
  have hh1 : ∀ m : ℕ, 1 ≤ m → m ≤ k → HasCumulantFirstMoment m X P := fun m hm hmk ↦
    (hasAssumptionA_succ_iff m X P).mp (hh (m + 1) (by omega) (by omega))
  have hh_k : HasCumulantFirstMoment k X P := hh1 k hk le_rfl
  let G := Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T
  let α : ℂ := ((2 * Real.pi / (T : ℝ)) ^ k : ℂ)
  have hα : ‖α‖ = (2 * Real.pi) ^ k / (T : ℝ) ^ k := by
    rw [show α = (((2 * Real.pi / (T : ℝ)) ^ k : ℝ) : ℂ) from by dsimp only [α]; norm_cast,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow]
  let T1 : ℂ := α * ∑ θ ∈ G,
    ((∫ ω, higherPeriodogram T k X θ ω ∂P) - polyspectralDensity X P θ) *
      g θ * (nonResonantIndicator θ : ℂ)
  let T2 : ℂ := α * ∑ θ ∈ G,
    polyspectralDensity X P θ * g θ * ((nonResonantIndicator θ : ℂ) - 1)
  let T3 : ℂ := α * (∑ θ ∈ G, polyspectralDensity X P θ * g θ) - polyspectralMean X P g
  have hsplit : (∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g =
      T1 + T2 + T3 := by
    rw [integral_polyspectralMeanEst_eq hX g]
    dsimp only [T1, T2, T3, α, G]
    have hsum :
        (∑ θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T,
          ((∫ ω, higherPeriodogram T k X θ ω ∂P) - polyspectralDensity X P θ) *
            g θ * (nonResonantIndicator θ : ℂ)) +
        (∑ θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T,
          polyspectralDensity X P θ * g θ * ((nonResonantIndicator θ : ℂ) - 1)) +
        (∑ θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T,
          polyspectralDensity X P θ * g θ) =
        ∑ θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T,
          (∫ ω, higherPeriodogram T k X θ ω ∂P) * g θ * (nonResonantIndicator θ : ℂ) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun θ _ ↦ by ring
    calc
      ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
          (∑ θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T,
            (∫ ω, higherPeriodogram T k X θ ω ∂P) * g θ * (nonResonantIndicator θ : ℂ)) -
          polyspectralMean X P g
          = ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
              ((∑ θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T,
                ((∫ ω, higherPeriodogram T k X θ ω ∂P) - polyspectralDensity X P θ) *
                  g θ * (nonResonantIndicator θ : ℂ)) +
               (∑ θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T,
                polyspectralDensity X P θ * g θ * ((nonResonantIndicator θ : ℂ) - 1)) +
               (∑ θ ∈ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T,
                polyspectralDensity X P θ * g θ)) - polyspectralMean X P g := by
            rw [hsum]
      _ = _ := by ring
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hG_box : ∀ θ ∈ G, θ ∈ torusBox k := fun θ hθ j _ ↦
    Set.Ioc_subset_Icc_self ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθ j)).1
  have hT1_le : ‖T1‖ ≤ (2 * Real.pi) ^ k * periodogramBiasBound k X P * B * (T : ℝ)⁻¹ := by
    have hterm : ∀ θ ∈ G,
        ‖((∫ ω, higherPeriodogram T k X θ ω ∂P) - polyspectralDensity X P θ) *
          g θ * (nonResonantIndicator θ : ℂ)‖ ≤ periodogramBiasBound k X P * B * (T : ℝ)⁻¹ := by
      intro θ hθ
      by_cases hnr : isNonResonantFreq θ
      · rw [nonResonantIndicator_of_pos hnr, ofReal_one, mul_one, norm_mul]
        refine (mul_le_mul (norm_integral_higherPeriodogram_sub_le hk hT hX hh1 hθ hnr)
          (hB_bd θ (hG_box θ hθ)) (norm_nonneg _)
          (div_nonneg (periodogramBiasBound_nonneg k X P) (Nat.cast_nonneg T))).trans_eq ?_
        ring
      · simp only [nonResonantIndicator_of_neg hnr, ofReal_zero, mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (periodogramBiasBound_nonneg k X P) hB_nn)
          (inv_nonneg.mpr (Nat.cast_nonneg T))
    have hG_card : (G.card : ℝ) = (T : ℝ) ^ k := by
      simp [G, Fintype.card_piFinset, prod_const, card_angularFourierGrid]
    rw [show T1 = α * ∑ θ ∈ G,
        ((∫ ω, higherPeriodogram T k X θ ω ∂P) - polyspectralDensity X P θ) *
          g θ * (nonResonantIndicator θ : ℂ) from rfl, norm_mul, hα]
    have hsum_le : ‖∑ θ ∈ G,
        ((∫ ω, higherPeriodogram T k X θ ω ∂P) - polyspectralDensity X P θ) *
          g θ * (nonResonantIndicator θ : ℂ)‖ ≤
        (T : ℝ) ^ k * (periodogramBiasBound k X P * B * (T : ℝ)⁻¹) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
      rw [sum_const, nsmul_eq_mul, hG_card]
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    field_simp [hT_pos.ne']
  have hT2_le : ‖T2‖ ≤
      (2 * Real.pi) ^ k * ((2 ^ k - 1 : ℕ) : ℝ) * cumulantZeroNorm k X P * B * (T : ℝ)⁻¹ := by
    let G_res := G.filter fun θ ↦ ¬ isNonResonantFreq θ
    have hsum_eq : ∑ θ ∈ G, polyspectralDensity X P θ * g θ *
          ((nonResonantIndicator θ : ℂ) - 1) =
        ∑ θ ∈ G_res, polyspectralDensity X P θ * g θ * (-1 : ℂ) := by
      rw [← sum_filter_add_sum_filter_not G (fun θ ↦ ¬ isNonResonantFreq θ)]
      have hgood : ∑ θ ∈ G.filter (fun θ ↦ ¬ ¬ isNonResonantFreq θ),
          polyspectralDensity X P θ * g θ * ((nonResonantIndicator θ : ℂ) - 1) = 0 :=
        sum_eq_zero fun θ hθ ↦ by
          have hnr : isNonResonantFreq θ := by simpa using (mem_filter.mp hθ).2
          simp [nonResonantIndicator_of_pos hnr]
      rw [hgood, add_zero]
      refine sum_congr rfl fun θ hθ ↦ ?_
      rw [nonResonantIndicator_of_neg (mem_filter.mp hθ).2, ofReal_zero, zero_sub]
    have hsum_f := summable_abs_autocumulant_of_hasCumulantFirstMoment hh_k
    have hterm : ∀ θ ∈ G_res,
        ‖polyspectralDensity X P θ * g θ * (-1 : ℂ)‖ ≤ cumulantZeroNorm k X P * B := by
      intro θ hθ
      rw [norm_mul, norm_neg, norm_one, mul_one, norm_mul]
      exact mul_le_mul (norm_polyspectralDensity_le hsum_f θ)
        (hB_bd θ (hG_box θ (filter_subset _ _ hθ))) (norm_nonneg _)
        (cumulantZeroNorm_nonneg k X P)
    have hcard_res : (G_res.card : ℝ) ≤ ((2 ^ k - 1 : ℕ) : ℝ) * (T : ℝ) ^ (k - 1) := by
      simpa only [G_res, G, Nat.cast_mul, Nat.cast_pow] using
        (Nat.cast_le (α := ℝ)).mpr (card_filter_not_isNonResonantFreq_le hT)
    rw [show T2 = α * ∑ θ ∈ G, polyspectralDensity X P θ * g θ *
        ((nonResonantIndicator θ : ℂ) - 1) from rfl, hsum_eq, norm_mul, hα]
    have hsum_le : ‖∑ θ ∈ G_res, polyspectralDensity X P θ * g θ * (-1 : ℂ)‖ ≤
        ((2 ^ k - 1 : ℕ) : ℝ) * (T : ℝ) ^ (k - 1) * (cumulantZeroNorm k X P * B) := by
      refine ((norm_sum_le _ _).trans (sum_le_sum hterm)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_res (mul_nonneg (cumulantZeroNorm_nonneg k X P) hB_nn)
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    rw [show (T : ℝ) ^ k = (T : ℝ) ^ (k - 1) * (T : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hk]]
    field_simp [hT_pos.ne']
  have hT3_le : ‖T3‖ ≤ cumulantZeroNorm k X P *
        (∫ θ in torusIocBox k, ‖g θ - torusStepApprox T g θ‖ ∂(torusMeasure k)) +
      ((k : ℝ) * (2 * Real.pi) ^ k *
        (3 * cumulantZeroNorm k X P * B + cumulantFirstMomentNorm k X P * (2 * Real.pi) * B)) *
          (T : ℝ)⁻¹ := by
    have hsum_f := summable_abs_autocumulant_of_hasCumulantFirstMoment hh_k
    have hint_fg := integrableOn_polyspectralDensity_mul hh_k hb hc
    have hint_g := integrableOn_torusIocBox_of_isBoundedOnTorus_isAEContinuousOnTorus hb hc
    have hfg_ioc : IntegrableOn (fun θ ↦ polyspectralDensity X P θ * g θ)
        (Set.pi Set.univ fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi)
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) := by
      simpa only [torusIocBox_def, torusMeasure_def] using hint_fg
    have hg_ioc : IntegrableOn g
        (Set.pi Set.univ fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi)
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) := by
      simpa only [torusIocBox_def, torusMeasure_def] using hint_g
    have hT3_eq : T3 = α * (∑ θ ∈ G, polyspectralDensity X P θ * g θ) -
        ∫ θ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (-Real.pi) Real.pi),
          polyspectralDensity X P θ * g θ ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) := by
      rw [show T3 = α * (∑ θ ∈ G, polyspectralDensity X P θ * g θ) -
            polyspectralMean X P g from rfl,
        polyspectralMean_eq_Ioc X P g, torusIocBox_def, torusMeasure_def]
    rw [hT3_eq]
    simpa only [torusIocBox_def, torusMeasure_def] using
      setIntegral_Ioc_mul_sub_sum_le hT (polyspectralDensity X P) g
        (cumulantFirstMomentNorm_nonneg k X P)
        (fun θ _ ↦ norm_polyspectralDensity_le hsum_f θ)
        (fun θ₁ θ₂ _ _ ↦ norm_polyspectralDensity_sub_le_firstMomentNorm hh_k θ₁ θ₂)
        hB_bd' hfg_ioc hg_ioc
  have htri : ‖T1 + T2 + T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le T1 T2) le_rfl)
  rw [hsplit]
  exact (htri.trans (add_le_add (add_le_add hT1_le hT2_le) hT3_le)).trans_eq (by ring)

private lemma tendsto_integral_norm_sub_torusStepApprox {k : ℕ} {g : (Fin k → ℝ) → ℂ}
    (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    Tendsto (fun T : ℕ ↦
      ∫ θ in torusIocBox k, ‖g θ - torusStepApprox T g θ‖ ∂(torusMeasure k)) atTop (𝓝 0) := by
  obtain ⟨B, hB_nn, hB⟩ := hb.exists_nonneg
  have h_ae_cont : ∀ᵐ θ ∂((torusMeasure k).restrict (torusIocBox k)), ContinuousAt g θ := by
    rw [torusIocBox_def, torusMeasure_def, Measure.restrict_congr_set Measure.pi_Ioc_ae_eq_pi_Icc]
    exact hc
  have h_ae_ioo : ∀ᵐ θ ∂((torusMeasure k).restrict (torusIocBox k)),
      θ ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioo (-Real.pi) Real.pi) := by
    rw [torusIocBox_def, torusMeasure_def,
      Measure.restrict_congr_set Measure.pi_Ioo_ae_eq_pi_Ioc.symm]
    exact ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioo)
  have hmeas_g : AEStronglyMeasurable g ((torusMeasure k).restrict (torusIocBox k)) := by
    rw [torusIocBox_def, torusMeasure_def, Measure.restrict_congr_set Measure.pi_Ioc_ae_eq_pi_Icc]
    exact aestronglyMeasurable_of_isAEContinuousOnTorus hc
  have hdom : IntegrableOn (fun _ : Fin k → ℝ ↦ 2 * B) (torusIocBox k) (torusMeasure k) :=
    integrableOn_const (torusMeasure_torusIocBox_lt_top k).ne
  have hlim_int : Tendsto (fun T : ℕ ↦
      ∫ θ in torusIocBox k, ‖g θ - torusStepApprox T g θ‖ ∂(torusMeasure k))
      atTop (𝓝 (∫ _ in torusIocBox k, (0 : ℝ) ∂(torusMeasure k))) :=
    tendsto_integral_of_dominated_convergence
      (F := fun T θ ↦ ‖g θ - torusStepApprox T g θ‖)
      (μ := (torusMeasure k).restrict (torusIocBox k)) (fun _ ↦ 2 * B)
      (fun T ↦ (hmeas_g.sub (stronglyMeasurable_torusStepApprox T g).aestronglyMeasurable).norm)
      hdom
      (fun T ↦ ae_restrict_of_forall_mem (measurableSet_torusIocBox k) fun θ hθ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans ((add_le_add (hB θ (torusIocBox_subset_torusBox k hθ))
          (torusStepApprox_norm_le T g hB_nn (fun x hx ↦ hB x fun j _ ↦ hx j) θ)).trans_eq
          (by ring)))
      ((h_ae_cont.and h_ae_ioo).mono fun θ ⟨hgc, hθ⟩ ↦ by
        have hlim := tendsto_torusStepApprox_of_continuousAt (fun j ↦ hθ j trivial) hgc
        simpa only [sub_self, norm_zero] using
          ((tendsto_const_nhds (x := g θ)).sub hlim).norm)
  rwa [integral_zero] at hlim_int

/-- **Proposition 1 (`\label{prop1}`, `\eqref{eq:mean-convergence}`)**: for `k ≥ 1`, if `X` is
`(k+1)`-th order stationary satisfying Assumption `A[r]` for `2 ≤ r ≤ k+1`, and `g` is bounded
and a.e. continuous on `[-π, π]^k`, then `E[\widehat{M_g(f_k)}] → M_g(f_k)` as `T → ∞`. -/
theorem prop1_expectation_tendsto {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsMomentStationaryUpTo (k + 1) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ k + 1 → HasAssumptionA m X P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    Tendsto (fun T : ℕ ↦ ∫ ω, polyspectralMeanEst T X g ω ∂P) atTop
      (𝓝 (polyspectralMean X P g)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  let B := sSup ((fun θ ↦ ‖g θ‖) '' torusBox k)
  let K : ℝ := (2 * Real.pi) ^ k *
    (periodogramBiasBound k X P * B + ((2 ^ k - 1 : ℕ) : ℝ) * cumulantZeroNorm k X P * B +
      (k : ℝ) * (3 * cumulantZeroNorm k X P * B +
        cumulantFirstMomentNorm k X P * (2 * Real.pi) * B))
  have hbound : ∀ᶠ T : ℕ in atTop,
      ‖(∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g‖ ≤
        cumulantZeroNorm k X P *
          (∫ θ in torusIocBox k, ‖g θ - torusStepApprox T g θ‖ ∂(torusMeasure k)) +
          K * (T : ℝ)⁻¹ :=
    (eventually_ge_atTop 1).mono fun T hT ↦
      norm_integral_polyspectralMeanEst_sub_le hk hT hX hh hb hc
  have hlim : Tendsto (fun T : ℕ ↦ cumulantZeroNorm k X P *
        (∫ θ in torusIocBox k, ‖g θ - torusStepApprox T g θ‖ ∂(torusMeasure k)) +
        K * (T : ℝ)⁻¹) atTop (𝓝 0) := by
    have h1 := (tendsto_integral_norm_sub_torusStepApprox hb hc).const_mul (cumulantZeroNorm k X P)
    have h2 : Tendsto (fun T : ℕ ↦ K * (T : ℝ)⁻¹) atTop (𝓝 (K * 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
    have hsum := h1.add h2
    simpa only [mul_zero, add_zero] using hsum
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

/-- Real-part version of **Proposition 1**:
`E[Re \widehat{M_g(f_k)}] → M_g(f_k).re` as `T → ∞`. -/
theorem prop1_expectation_tendsto_real {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsMomentStationaryUpTo (k + 1) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ k + 1 → HasAssumptionA m X P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    Tendsto (fun T : ℕ ↦ ∫ ω, (polyspectralMeanEst T X g ω).re ∂P) atTop
      (𝓝 (polyspectralMean X P g).re) := by
  have hlim := (Complex.continuous_re.continuousAt.tendsto).comp
    (prop1_expectation_tendsto hk hX hh hb hc)
  refine hlim.congr fun T ↦ ?_
  have hint := integrable_polyspectralMeanEst hX T g
  simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm

theorem prop1_expectation_im_eq_zero {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) :
    (polyspectralMean X P g).im = 0 :=
  polyspectralMean_im_eq_zero X P hg

/-- Under Hermitian symmetry `\eqref{eq:sym-g}`, `((E[Re \widehat{M_g(f_k)}] : ℝ) : ℂ) → M_g(f_k)`.
-/
theorem prop1_expectation_tendsto_real_of_hermitian {k : ℕ} (hk : 1 ≤ k) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsMomentStationaryUpTo (k + 1) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ k + 1 → HasAssumptionA m X P)
    {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g)
    (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    Tendsto (fun T : ℕ ↦ ((∫ ω, (polyspectralMeanEst T X g ω).re ∂P : ℝ) : ℂ)) atTop
      (𝓝 (polyspectralMean X P g)) := by
  have hre := (Complex.continuous_ofReal.continuousAt.tendsto).comp
    (prop1_expectation_tendsto_real hk hX hh hb hc)
  have heq : (((polyspectralMean X P g).re : ℝ) : ℂ) = polyspectralMean X P g :=
    Complex.ext rfl (polyspectralMean_im_eq_zero X P hg).symm
  exact heq ▸ hre

/-- **Proposition 1 (`O(T⁻¹)` bias rate under `\eqref{eq:g-cond}`)**: when `g` satisfies
`HasDiscretizationRate g`, `‖E[\widehat{M_g(f_k)}] - M_g(f_k)‖ ≤ C / T` for all `T ≥ 1`. -/
theorem prop1_expectation_bias_O_inv_T {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsMomentStationaryUpTo (k + 1) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ k + 1 → HasAssumptionA m X P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g)
    (hrate : HasDiscretizationRate g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      ‖(∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g‖ ≤ C / (T : ℝ) := by
  obtain ⟨Cg, hCg_nn, hCg⟩ := hrate
  let B := sSup ((fun θ ↦ ‖g θ‖) '' torusBox k)
  have hB_nn : 0 ≤ B := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  let K : ℝ := (2 * Real.pi) ^ k *
    (periodogramBiasBound k X P * B + ((2 ^ k - 1 : ℕ) : ℝ) * cumulantZeroNorm k X P * B +
      (k : ℝ) * (3 * cumulantZeroNorm k X P * B +
        cumulantFirstMomentNorm k X P * (2 * Real.pi) * B))
  have hK_nn : 0 ≤ K := by
    have h1 := periodogramBiasBound_nonneg k X P
    have h2 := cumulantZeroNorm_nonneg k X P
    have h3 := cumulantFirstMomentNorm_nonneg k X P
    have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact mul_nonneg (pow_nonneg hpi k) (add_nonneg (add_nonneg (mul_nonneg h1 hB_nn)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h2) hB_nn))
      (mul_nonneg (Nat.cast_nonneg k) (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2) hB_nn)
        (mul_nonneg (mul_nonneg h3 hpi) hB_nn))))
  refine ⟨cumulantZeroNorm k X P * Cg + K,
    add_nonneg (mul_nonneg (cumulantZeroNorm_nonneg k X P) hCg_nn) hK_nn, fun T hT ↦ ?_⟩
  have hmain := norm_integral_polyspectralMeanEst_sub_le hk hT hX hh hb hc
  have hstep := hCg T hT
  have h1 := mul_le_mul_of_nonneg_left hstep (cumulantZeroNorm_nonneg k X P)
  refine hmain.trans ((add_le_add h1 le_rfl).trans_eq ?_)
  ring

/-- Real-part `O(T⁻¹)` bias rate under `\eqref{eq:g-cond}`. -/
theorem prop1_expectation_bias_real_O_inv_T {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsMomentStationaryUpTo (k + 1) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ k + 1 → HasAssumptionA m X P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g)
    (hrate : HasDiscretizationRate g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      |(∫ ω, (polyspectralMeanEst T X g ω).re ∂P) - (polyspectralMean X P g).re| ≤ C / (T : ℝ) := by
  obtain ⟨C, hC_nn, hC⟩ := prop1_expectation_bias_O_inv_T hk hX hh hb hc hrate
  refine ⟨C, hC_nn, fun T hT ↦ ?_⟩
  have hint := integrable_polyspectralMeanEst hX T g
  have hre : (∫ ω, (polyspectralMeanEst T X g ω).re ∂P) =
      (∫ ω, polyspectralMeanEst T X g ω ∂P).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint
  rw [hre, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (hC T hT)

end MeanConvergence

end Papers.arxiv_2410_15187
