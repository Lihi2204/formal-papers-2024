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
public import Papers.arxiv_2410_15187.TruncationApprox
public import Papers.arxiv_2410_15187.AsymptoticNormality
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Innovation-Truncation CLT for Linear Processes (`arXiv:2410.15187v1`)

Combines the uniform-in-`T` `L²` truncation difference bound (`exists_var_sub_truncProc_le`) with
asymptotic covariance continuity (`tendsto_asympCov_truncProc`) and Gaussian weak continuity
(`TauCeti.Probability.continuous_multivariateGaussian`) via a double-limit metric Slutsky theorem
to establish Corollary 2 (`\label{covCorr}`) for two-sided linear processes assuming only
`MemLp (ε 0) (2 * (k + 1)) P` (in particular, `E[ε_0^6] < ∞` when `k = 2`) and
`Summable (|j| * |ψ j|)` under standard Lean axioms:
* `tendstoInDistribution_of_double_limit_measure_dist_ge`: double-limit metric Slutsky theorem;
* `tendsto_measureReal_norm_sqrt_sub_truncProc_ge`: double-limit probability approximation;
* `covCorr_twoSidedLinearProcess_re_clt`, `covCorr_twoSidedLinearProcess_complex_clt`.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

section TruncationCLT

/-- Double-limit metric Slutsky theorem on a second-countable pseudometric Borel space:
if `X N T → μ N` weakly as `T → ∞` for each `N`, `μ N → Law(Z)` weakly as `N → ∞`, and
`lim_{N→∞} limsup_{T→∞} P(dist (Y T) (X N T) ≥ δ) = 0`, then `Y T → Z` in distribution. -/
theorem tendstoInDistribution_of_double_limit_measure_dist_ge
    {E Ω Ω' : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → E} (hY : ∀ T, AEMeasurable (Y T) P)
    {X : ℕ → ℕ → Ω → E} (hX : ∀ N T, AEMeasurable (X N T) P)
    {μ : ℕ → ProbabilityMeasure E} {Z : Ω' → E} (hZ : AEMeasurable Z P')
    (hX_tendsto : ∀ N : ℕ,
      Tendsto (β := ProbabilityMeasure E) (fun T : ℕ ↦ ⟨P.map (X N T), inferInstance⟩)
        atTop (𝓝 (μ N)))
    (hμ_tendsto : Tendsto (β := ProbabilityMeasure E) μ atTop (𝓝 ⟨P'.map Z, inferInstance⟩))
    (hdist : ∀ δ η : ℝ, 0 < δ → 0 < η →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ᶠ T : ℕ in atTop, P.real {ω | δ ≤ dist (Y T ω) (X N T ω)} ≤ η) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' := by
  by_cases hE : IsEmpty E
  · exact absurd (by rw [← measure_univ (μ := P'),
      Set.eq_empty_of_forall_notMem (s := (Set.univ : Set Ω')) fun ω' _ ↦ hE.false (Z ω'),
      measure_empty] : (1 : ℝ≥0∞) = 0) one_ne_zero
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hE
    refine ⟨fun _ ↦ hY _, hZ, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
    rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
    have hF_cont : Continuous F := hF_lip.continuous
    have hM_nn : 0 ≤ M := by simpa using hF_bdd x₀ x₀
    rcases eq_zero_or_pos L with rfl | hL
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, F x = c :=
        ⟨F x₀, fun x ↦ dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x x₀)⟩
      simp_rw [ProbabilityMeasure.coe_mk, funext hc, integral_const, probReal_univ, one_smul]
      exact tendsto_const_nhds
    · have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
      have hμ_int : Tendsto (fun N ↦ ∫ x, F x ∂(μ N)) atTop (𝓝 (∫ x, F x ∂(P'.map Z))) := by
        simpa only [ProbabilityMeasure.coe_mk] using
          (tendsto_iff_forall_lipschitz_integral_tendsto.mp hμ_tendsto) F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
      rw [Metric.tendsto_nhds]; intro ε hε
      let δ : ℝ := ε / (4 * (L : ℝ))
      let η : ℝ := ε / (5 * (M + 1))
      have hδ_pos : 0 < δ := by positivity
      have hη_pos : 0 < η := by positivity
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hμ_int.eventually (Metric.ball_mem_nhds _
        (show 0 < ε / 4 by positivity)))
      obtain ⟨N₀, hN₀⟩ := hdist δ η hδ_pos hη_pos
      let N : ℕ := max N₀ N₁
      have hμ_N : |∫ x, F x ∂(μ N) - ∫ x, F x ∂(P'.map Z)| < ε / 4 := by
        simpa [Real.dist_eq] using hN₁ N (le_max_right N₀ N₁)
      have hX_int : Tendsto (fun T ↦ ∫ x, F x ∂(P.map (X N T))) atTop (𝓝 (∫ x, F x ∂(μ N))) := by
        simpa only [ProbabilityMeasure.coe_mk] using
          (tendsto_iff_forall_lipschitz_integral_tendsto.mp (hX_tendsto N))
            F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
      have hX_ev := hX_int.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))
      have h_int {W : Ω → E} (hW : AEMeasurable W P) : Integrable (fun ω ↦ F (W ω)) P :=
        Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW).aestronglyMeasurable
          (‖F x₀‖ + M) (ae_of_all _ fun ω ↦ by
            simp only [Real.norm_eq_abs]
            linarith [Real.dist_eq (F (W ω)) (F x₀) ▸ hF_bdd (W ω) x₀,
              abs_sub_abs_le_abs_sub (F (W ω)) (F x₀)])
      have h_diff_le (T : ℕ) :
          |∫ x, F x ∂(P.map (Y T)) - ∫ x, F x ∂(P.map (X N T))| ≤
            ε / 4 + M * P.real {ω | δ ≤ dist (Y T ω) (X N T ω)} := by
        have h_int_diff : Integrable (fun ω ↦ |F (Y T ω) - F (X N T ω)|) P :=
          ((h_int (hY T)).sub (h_int (hX N T))).norm
        have hS_meas : NullMeasurableSet {ω | dist (Y T ω) (X N T ω) < δ} P :=
          nullMeasurableSet_lt
            (continuous_dist.measurable.comp_aemeasurable ((hY T).prodMk (hX N T)))
            aemeasurable_const
        rw [integral_map (hY T) hF_cont.aestronglyMeasurable,
          integral_map (hX N T) hF_cont.aestronglyMeasurable,
          ← integral_sub (h_int (hY T)) (h_int (hX N T)), ← Real.norm_eq_abs]
        calc
          ‖∫ ω, F (Y T ω) - F (X N T ω) ∂P‖
              ≤ ∫ ω, |F (Y T ω) - F (X N T ω)| ∂P := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ F (Y T ω) - F (X N T ω))
          _ = (∫ ω in {ω | dist (Y T ω) (X N T ω) < δ}, |F (Y T ω) - F (X N T ω)| ∂P) +
                ∫ ω in {ω | δ ≤ dist (Y T ω) (X N T ω)}, |F (Y T ω) - F (X N T ω)| ∂P := by
            rw [show {ω | δ ≤ dist (Y T ω) (X N T ω)} = {ω | dist (Y T ω) (X N T ω) < δ}ᶜ by
              ext ω; simp [not_lt]]
            exact (integral_add_compl₀ hS_meas h_int_diff).symm
          _ ≤ (∫ _ in {ω | dist (Y T ω) (X N T ω) < δ}, (ε / 4) ∂P) +
                ∫ _ in {ω | δ ≤ dist (Y T ω) (X N T ω)}, M ∂P :=
            add_le_add
              (setIntegral_mono_on₀ h_int_diff.integrableOn integrableOn_const hS_meas
                fun ω hω ↦ (Real.dist_eq (F (Y T ω)) (F (X N T ω)) ▸
                    hF_lip.dist_le_mul (Y T ω) (X N T ω)).trans
                  ((mul_le_mul_of_nonneg_left (le_of_lt hω) hL_pos.le).trans_eq
                    (by dsimp [δ]; field_simp [hL_pos.ne'])))
              (setIntegral_mono h_int_diff.integrableOn integrableOn_const fun ω ↦ by
                simpa only [Real.dist_eq] using hF_bdd (Y T ω) (X N T ω))
          _ = (ε / 4) * P.real {ω | dist (Y T ω) (X N T ω) < δ} +
                M * P.real {ω | δ ≤ dist (Y T ω) (X N T ω)} := by
            simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
              Set.univ_inter, smul_eq_mul]; ring
          _ ≤ ε / 4 + M * P.real {ω | δ ≤ dist (Y T ω) (X N T ω)} := by
            nlinarith [measureReal_le_one (μ := P) (s := {ω | dist (Y T ω) (X N T ω) < δ})]
      have hMη_lt : M * η < ε / 4 := by
        have hM1 : M + 1 ≠ 0 := by linarith
        have h1 : M * η ≤ ε / 5 := by
          dsimp only [η]
          calc M * (ε / (5 * (M + 1))) = (M / (M + 1)) * (ε / 5) := by field_simp [hM1]
            _ ≤ 1 * (ε / 5) :=
                mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
                  (by positivity)
            _ = ε / 5 := one_mul _
        linarith
      filter_upwards [hX_ev, hN₀ N (le_max_left N₀ N₁)] with T hT_X hT_dist
      have hT_X' : |∫ x, F x ∂(P.map (X N T)) - ∫ x, F x ∂(μ N)| < ε / 4 := by
        simpa [Real.dist_eq] using hT_X
      have hM_dist : M * P.real {ω | δ ≤ dist (Y T ω) (X N T ω)} ≤ M * η :=
        mul_le_mul_of_nonneg_left hT_dist hM_nn
      have htri := (abs_sub_le (∫ x, F x ∂(P.map (Y T))) (∫ x, F x ∂(P.map (X N T)))
        (∫ x, F x ∂(P'.map Z))).trans (add_le_add (h_diff_le T)
          (abs_sub_le (∫ x, F x ∂(P.map (X N T))) (∫ x, F x ∂(μ N))
            (∫ x, F x ∂(P'.map Z))))
      simp only [ProbabilityMeasure.coe_mk, Real.dist_eq]
      linarith

/-- Double-limit probability approximation for
`√T * ((M̂_g(X) - M_g(X)) - (M̂_g(X_N) - M_g(X_N)))`. -/
theorem tendsto_measureReal_norm_sqrt_sub_truncProc_ge {k : ℕ} (hk : 1 ≤ k) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ}
    (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g)
    (hrate : HasDiscretizationRate g) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ᶠ T : ℕ in atTop,
      P.real {ω | δ ≤ ‖(√(T : ℝ) : ℂ) *
        ((polyspectralMeanEst T (twoSidedLinearProcess ψ ε) g ω -
            polyspectralMean (twoSidedLinearProcess ψ ε) P g) -
          (polyspectralMeanEst T (truncProc N ψ ε P) g ω -
            polyspectralMean (truncProc N ψ ε P) P g))‖} ≤ η := by
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  obtain ⟨C, _, hC⟩ := exists_var_sub_truncProc_le hψ1 hε hmean hεLp hb
  have hrem_lim : Tendsto (fun N : ℕ ↦
      C * (eLpNorm (truncRem N ε P 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P).toReal ^ 2 / (δ / 2) ^ 2)
      atTop (𝓝 0) := by
    have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_truncRem_zero hmean (by omega : 1 ≤ 2 * (k + 1)) hεLp)
    simpa using ((hr.pow 2).const_mul C).div_const ((δ / 2) ^ 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hrem_lim.eventually (gt_mem_nhds hη))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let X := twoSidedLinearProcess ψ ε
  let XN := truncProc N ψ ε P
  have hX_stat := isMomentStationaryUpTo_twoSidedLinearProcess
    (by omega : 1 ≤ 2 * (k + 1)) hε hεLp hψ
  have hX_hh : ∀ m : ℕ, 2 ≤ m → m ≤ k + 1 → HasAssumptionA m X P := fun m hm₁ _ ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [hasAssumptionA_succ_iff]
    exact hasCumulantFirstMoment_twoSidedLinearProcess hε
      (hεLp.mono_exponent (by exact_mod_cast (by omega : r + 1 ≤ 2 * (k + 1)))) hψ1
  have hXN_lp (t : ℤ) : MemLp (XN t) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P :=
    memLp_twoSidedLinearProcess (by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))
      (isTwoSidedIID_truncInnov hε N) (memLp_truncInnov hεLp.aestronglyMeasurable N _) hψ t
  have hXN_stat := isMomentStationaryUpTo_twoSidedLinearProcess (by omega : 1 ≤ k + 1)
    (isTwoSidedIID_truncInnov hε N) (memLp_truncInnov hεLp.aestronglyMeasurable N _) hψ
  have hXN_hh : ∀ m : ℕ, 2 ≤ m → m ≤ k + 1 → HasAssumptionA m XN P := fun m hm₁ _ ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [hasAssumptionA_succ_iff]
    exact hasCumulantFirstMoment_twoSidedLinearProcess (isTwoSidedIID_truncInnov hε N)
      (memLp_truncInnov hεLp.aestronglyMeasurable N _) hψ1
  obtain ⟨C₁, _, hC₁⟩ :=
    prop1_expectation_bias_O_inv_T hk (hX_stat.mono (by omega)) hX_hh hb hc hrate
  obtain ⟨C₂, _, hC₂⟩ := prop1_expectation_bias_O_inv_T hk hXN_stat hXN_hh hb hc hrate
  have hbias_lim : Tendsto (fun T : ℕ ↦ (C₁ + C₂) * (√(T : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (C₁ + C₂)
  filter_upwards [eventually_ge_atTop 1, hbias_lim.eventually (gt_mem_nhds (half_pos hδ))] with
    T hT hT_bias
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  let D (ω : Ω) : ℂ := polyspectralMeanEst T X g ω - polyspectralMeanEst T XN g ω
  let Z (ω : Ω) : ℂ := (√(T : ℝ) : ℂ) * (D ω - ∫ ω', D ω' ∂P)
  let b : ℂ := (√(T : ℝ) : ℂ) *
    ((∫ ω', polyspectralMeanEst T X g ω' ∂P - polyspectralMean X P g) -
      (∫ ω', polyspectralMeanEst T XN g ω' ∂P - polyspectralMean XN P g))
  have hb_lt : ‖b‖ < δ / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have htri := (norm_sub_le _ _).trans (add_le_add (hC₁ T hT) (hC₂ T hT))
    have hsq : √(T : ℝ) * √(T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    have hsq_pos : (0 : ℝ) < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hle : √(T : ℝ) * (C₁ / (T : ℝ) + C₂ / (T : ℝ)) = (C₁ + C₂) * (√(T : ℝ))⁻¹ := by
      calc √(T : ℝ) * (C₁ / (T : ℝ) + C₂ / (T : ℝ))
          = √(T : ℝ) * ((C₁ + C₂) / (√(T : ℝ) * √(T : ℝ))) := by rw [hsq]; ring
        _ = (C₁ + C₂) * (√(T : ℝ))⁻¹ := by field_simp [hsq_pos.ne']
    exact (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)).trans_lt (hle.le.trans_lt hT_bias)
  have hD_intX : Integrable (polyspectralMeanEst T X g) P :=
    integrable_polyspectralMeanEst (hX_stat.mono (by omega)) T g
  have hD_intXN : Integrable (polyspectralMeanEst T XN g) P :=
    integrable_polyspectralMeanEst hXN_stat T g
  have hsub_eq (ω : Ω) : (√(T : ℝ) : ℂ) * ((polyspectralMeanEst T X g ω - polyspectralMean X P g) -
      (polyspectralMeanEst T XN g ω - polyspectralMean XN P g)) = Z ω + b := by
    dsimp only [Z, D, b]
    rw [integral_sub hD_intX hD_intXN]; ring
  have hsub_set : {ω : Ω | δ ≤ ‖(√(T : ℝ) : ℂ) *
        ((polyspectralMeanEst T X g ω - polyspectralMean X P g) -
          (polyspectralMeanEst T XN g ω - polyspectralMean XN P g))‖} ⊆
      {ω : Ω | δ / 2 ≤ ‖Z ω‖} := fun ω hω ↦ by
    change δ ≤ _ at hω; rw [hsub_eq] at hω
    change δ / 2 ≤ ‖Z ω‖
    have htri := norm_add_le (Z ω) b
    linarith
  have hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
    have hD_lp : MemLp (fun ω ↦ D ω - ∫ ω', D ω' ∂P) 2 P :=
      ((memLp_polyspectralMeanEst (r := 2) (by omega) (fun t ↦ hX_stat.memLp t) T g).sub
        (memLp_polyspectralMeanEst (r := 2) (by omega) hXN_lp T g)).sub (memLp_const _)
    exact (hD_lp.const_mul (√(T : ℝ) : ℂ)).integrable_norm_pow (p := 2) (by norm_num)
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg ‖Z ω‖)
      hZ_int ((δ / 2) ^ 2)
  have hmr : P.real {ω | δ / 2 ≤ ‖Z ω‖} ≤ P.real {ω | (δ / 2) ^ 2 ≤ ‖Z ω‖ ^ 2} :=
    measureReal_mono (fun ω hω ↦ pow_le_pow_left₀ (half_pos hδ).le hω 2) (measure_ne_top P _)
  have hint_Z : ∫ ω, ‖Z ω‖ ^ 2 ∂P = (T : ℝ) * ∫ ω, ‖D ω - ∫ ω', D ω' ∂P‖ ^ 2 ∂P := by
    simp only [Z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hT_pos.le, integral_const_mul]
  have hle_eta : P.real {ω | δ / 2 ≤ ‖Z ω‖} ≤ η := by
    refine (le_div_iff₀' (sq_pos_of_pos (half_pos hδ))).mpr
      ((mul_le_mul_of_nonneg_left hmr (sq_nonneg _)).trans
        ((by simpa only [Z] using hmarkov :
          (δ / 2) ^ 2 * P.real {ω | (δ / 2) ^ 2 ≤ ‖Z ω‖ ^ 2} ≤
            ∫ ω, ‖Z ω‖ ^ 2 ∂P).trans ?_)) |>.trans (hN₀ N hN).le
    rw [hint_Z]; exact hC N T hT
  exact (measureReal_mono hsub_set (measure_ne_top P _)).trans hle_eta

private lemma truncProc_all_order_regularity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℤ → ℝ} (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεm : AEStronglyMeasurable (ε 0) P) (N : ℕ) :
    IsZeroMean (truncProc N ψ ε P) P ∧
      (∀ r : ℕ, 1 ≤ r → IsMomentStationaryUpTo r (truncProc N ψ ε P) P) ∧
      (∀ r : ℕ, 2 ≤ r → HasAssumptionA r (truncProc N ψ ε P) P) := by
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  have hstat : ∀ r : ℕ, 1 ≤ r → IsMomentStationaryUpTo r (truncProc N ψ ε P) P := fun r hr ↦
    isMomentStationaryUpTo_twoSidedLinearProcess hr (isTwoSidedIID_truncInnov hε N)
      (memLp_truncInnov hεm N _) hψ
  refine ⟨fun t ↦ by
      rw [truncProc_def, integral_twoSidedLinearProcess (isTwoSidedIID_truncInnov hε N)
        (memLp_truncInnov hεm N 1) hψ t, integral_truncInnov_zero hεm N, zero_mul],
    hstat, fun r hr ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [hasAssumptionA_succ_iff]
  exact hasCumulantFirstMoment_twoSidedLinearProcess (isTwoSidedIID_truncInnov hε N)
    (memLp_truncInnov hεm N _) hψ1

/-- **Truncated-innovation multivariate CLT (`covCorr` for linear processes, real part)**:
for `k ≥ 1`, a two-sided linear process `X_t = ∑_j ψ_j ε_{t-j}` driven by centered i.i.d.
innovations `ε 0 ∈ L^{2(k+1)}` and filter `∑_j |j| |ψ_j| < ∞` satisfies the multivariate Gaussian
CLT of Corollary 2 (`\label{covCorr}`) without requiring moments above order `2(k + 1)`. -/
theorem covCorr_twoSidedLinearProcess_re_clt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ψ : ℤ → ℝ} (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P)
    {Z : Ω' → EuclideanSpace ℝ ι}
    {g : ι → (Fin k → ℝ) → ℂ} (hg : ∀ i, IsHermitianWeight (g i))
    (hb : ∀ i, IsBoundedOnTorus (g i)) (hc : ∀ i, IsAEContinuousOnTorus (g i))
    (hrate : ∀ i, HasDiscretizationRate (g i))
    (hZ : HasLaw Z (multivariateGaussian 0
      (asympCovMatrix (twoSidedLinearProcess ψ ε) P g)) P') :
    TendstoInDistribution (fun (T : ℕ) ω ↦ WithLp.toLp 2 fun i : ι ↦
        √(T : ℝ) * ((polyspectralMeanEst T (twoSidedLinearProcess ψ ε) (g i) ω).re -
          (polyspectralMean (twoSidedLinearProcess ψ ε) P (g i)).re))
      atTop Z (fun _ ↦ P) P' := by
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  let X := twoSidedLinearProcess ψ ε
  have hX_stat := isMomentStationaryUpTo_twoSidedLinearProcess
    (by omega : 1 ≤ 2 * (k + 1)) hε hεLp hψ
  let Y (T : ℕ) (ω : Ω) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i : ι ↦
    √(T : ℝ) * ((polyspectralMeanEst T X (g i) ω).re - (polyspectralMean X P (g i)).re)
  let XN (N T : ℕ) (ω : Ω) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i : ι ↦
    √(T : ℝ) * ((polyspectralMeanEst T (truncProc N ψ ε P) (g i) ω).re -
      (polyspectralMean (truncProc N ψ ε P) P (g i)).re)
  have haem (Z' : ℤ → Ω → ℝ) (hZs : IsMomentStationaryUpTo (k + 1) Z' P) (T : ℕ) :
      AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : ι ↦
        √(T : ℝ) * ((polyspectralMeanEst T Z' (g i) ω).re -
          (polyspectralMean Z' P (g i)).re)) P :=
    (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).measurable.comp_aemeasurable <|
      aemeasurable_pi_iff.mpr fun i ↦
        ((Complex.reCLM.comp_memLp' (memLp_polyspectralMeanEst (r := 1) le_rfl
          (fun t ↦ by simpa using hZs.memLp t) T (g i))).sub (memLp_const _)).const_smul
          √(T : ℝ) |>.aestronglyMeasurable.aemeasurable
  have hY_aem (T : ℕ) : AEMeasurable (Y T) P :=
    haem X (hX_stat.mono (by omega)) T
  have hXN_aem (N T : ℕ) : AEMeasurable (XN N T) P :=
    haem (truncProc N ψ ε P)
      ((truncProc_all_order_regularity hψ1 hε hεLp.aestronglyMeasurable N).2.1
        (k + 1) (by omega)) T
  let SN (N : ℕ) := asympCovMatrix (truncProc N ψ ε P) P g
  let S := asympCovMatrix X P g
  have hregN (N : ℕ) := truncProc_all_order_regularity hψ1 hε hεLp.aestronglyMeasurable N
  have hSN_psd (N : ℕ) : (SN N).PosSemidef := posSemidef_asympCovMatrix hk (hregN N).1
    ((hregN N).2.1 _ (by omega)) (fun r hr₁ _ ↦ (hregN N).2.2 r hr₁) hg hb hc
  have hX_zm : IsZeroMean X P := fun t ↦ by
    dsimp only [X]
    rw [integral_twoSidedLinearProcess hε (hεLp.mono_exponent
      (by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))) hψ t, hmean, zero_mul]
  have hX_hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * (k + 1) → HasAssumptionA r X P := fun r hr₁ _ ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [hasAssumptionA_succ_iff]
    exact hasCumulantFirstMoment_twoSidedLinearProcess hε
      (hεLp.mono_exponent (by exact_mod_cast (by omega : m + 1 ≤ 2 * (k + 1)))) hψ1
  have hS_psd : S.PosSemidef := posSemidef_asympCovMatrix hk hX_zm hX_stat hX_hh hg hb hc
  let μ (N : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
    (multivariateGaussian 0 (SN N)).toProbabilityMeasure
  have hX_tendsto (N : ℕ) :
      Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι))
        (fun T : ℕ ↦ ⟨P.map (XN N T), inferInstance⟩)
        atTop (𝓝 (μ N)) := by
    have hclt := covCorr_re_clt hk (hregN N).1 (hregN N).2.1 (hregN N).2.2 hg hb hc hrate
      (HasLaw.id (μ := multivariateGaussian 0 (SN N)))
    have hμ_eq : (⟨(multivariateGaussian 0 (SN N)).map id, inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι)) = μ N :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    simpa only [hμ_eq] using hclt.tendsto
  have hSN_lim : Tendsto SN atTop (𝓝 S) := by
    have hcomp : Tendsto (fun N i j ↦ SN N i j) atTop (𝓝 (fun i j ↦ S i j)) := by
      rw [tendsto_pi_nhds]; intro i
      rw [tendsto_pi_nhds]; intro j
      have hcov := tendsto_asympCov_truncProc (k₁ := k) (k₂ := k) hψ hε hmean
        (by simpa [show k + k + 2 = 2 * (k + 1) by ring] using hεLp) (g i) (g j)
      exact Complex.continuous_re.continuousAt.tendsto.comp hcov
    exact (continuous_id.matrixOf.tendsto _).comp hcomp
  have hμ_tendsto :
      Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι))
        μ atTop (𝓝 ⟨P'.map Z, inferInstance⟩) := by
    have hcont := TauCeti.Probability.continuous_multivariateGaussian (ι := ι)
    have hpair : Tendsto (fun N : ℕ ↦
        ((0 : EuclideanSpace ℝ ι), (⟨SN N, hSN_psd N⟩ : {M : Matrix ι ι ℝ // M.PosSemidef})))
        atTop (𝓝 (0, ⟨S, hS_psd⟩)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.mpr hSN_lim)
    have hlim_eq : (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).toProbabilityMeasure =
        ⟨P'.map Z, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hZ.map_eq.symm
    simpa only [Function.comp_def, hlim_eq] using (hcont.tendsto (0, ⟨S, hS_psd⟩)).comp hpair
  refine tendstoInDistribution_of_double_limit_measure_dist_ge hY_aem hXN_aem hZ.aemeasurable
    hX_tendsto hμ_tendsto fun δ η hδ hη ↦ ?_
  let nι : ℕ := Fintype.card ι + 1
  let δ' : ℝ := δ / (nι : ℝ)
  let η' : ℝ := η / (nι : ℝ)
  have hδ' : 0 < δ' := div_pos hδ (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hη' : 0 < η' := div_pos hη (Nat.cast_pos.mpr (Nat.succ_pos _))
  choose N_i hN_i using fun i : ι ↦ tendsto_measureReal_norm_sqrt_sub_truncProc_ge hk hψ1 hε hmean
    hεLp (hb i) (hc i) (hrate i) hδ' hη'
  refine ⟨Finset.univ.sup N_i, fun N hN ↦ ?_⟩
  have hev : ∀ᶠ T : ℕ in atTop, ∀ i : ι, P.real {ω | δ' ≤ ‖(√(T : ℝ) : ℂ) *
      ((polyspectralMeanEst T X (g i) ω - polyspectralMean X P (g i)) -
        (polyspectralMeanEst T (truncProc N ψ ε P) (g i) ω -
          polyspectralMean (truncProc N ψ ε P) P (g i)))‖} ≤ η' :=
    eventually_all.mpr fun i ↦ hN_i i N ((Finset.le_sup (Finset.mem_univ i)).trans hN)
  refine hev.mono fun T hT ↦ ?_
  have hsub : {ω : Ω | δ ≤ dist (Y T ω) (XN N T ω)} ⊆
      ⋃ i : ι, {ω : Ω | δ' ≤ ‖(√(T : ℝ) : ℂ) *
        ((polyspectralMeanEst T X (g i) ω - polyspectralMean X P (g i)) -
          (polyspectralMeanEst T (truncProc N ψ ε P) (g i) ω -
            polyspectralMean (truncProc N ψ ε P) P (g i)))‖} := fun ω hω ↦ by
    change δ ≤ dist (Y T ω) (XN N T ω) at hω
    rw [dist_eq_norm] at hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hnorm : ‖Y T ω - XN N T ω‖ < δ := by
      rw [EuclideanSpace.norm_eq]
      have hsum_lt : ∑ i : ι, ‖(Y T ω - XN N T ω).ofLp i‖ ^ 2 < δ ^ 2 := by
        have h1 : ∑ i : ι, ‖(Y T ω - XN N T ω).ofLp i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * δ' ^ 2 := by
          calc ∑ i : ι, ‖(Y T ω - XN N T ω).ofLp i‖ ^ 2
              ≤ ∑ _ : ι, δ' ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                have hre_le : |(Y T ω - XN N T ω).ofLp i| < δ' := by
                  have hcoord : (Y T ω - XN N T ω).ofLp i =
                      ((√(T : ℝ) : ℂ) * ((polyspectralMeanEst T X (g i) ω -
                          polyspectralMean X P (g i)) -
                        (polyspectralMeanEst T (truncProc N ψ ε P) (g i) ω -
                          polyspectralMean (truncProc N ψ ε P) P (g i)))).re := by
                    simp [Y, XN]; ring
                  rw [hcoord]
                  exact (Complex.abs_re_le_norm _).trans_lt (hnot i)
                rw [Real.norm_eq_abs]
                exact sq_le_sq' (by linarith [abs_nonneg ((Y T ω - XN N T ω).ofLp i)]) hre_le.le
            _ = (Fintype.card ι : ℝ) * δ' ^ 2 := by simp
        refine h1.trans_lt ?_
        have hn_pos : (0 : ℝ) < (nι : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have hc_lt : (Fintype.card ι : ℝ) < (nι : ℝ) ^ 2 := by
          dsimp only [nι]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
        calc (Fintype.card ι : ℝ) * δ' ^ 2
            = ((Fintype.card ι : ℝ) / (nι : ℝ) ^ 2) * δ ^ 2 := by dsimp [δ']; ring
          _ < 1 * δ ^ 2 := mul_lt_mul_of_pos_right ((div_lt_one (sq_pos_of_pos hn_pos)).mpr hc_lt)
              (sq_pos_of_pos hδ)
          _ = δ ^ 2 := one_mul _
      exact Real.sqrt_lt' hδ |>.mpr hsum_lt
    exact not_le_of_gt hnorm hω
  refine ((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)).trans ?_
  calc ∑ i : ι, P.real {ω | δ' ≤ _}
      ≤ ∑ _i : ι, η' := Finset.sum_le_sum fun i _ ↦ hT i
    _ = ((Fintype.card ι : ℝ) / (nι : ℝ)) * η := by
        simp [η', div_eq_mul_inv]; ring
    _ ≤ 1 * η := mul_le_mul_of_nonneg_right
        ((div_le_one (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr (by dsimp [nι]; push_cast; linarith))
        hη.le
    _ = η := one_mul _

/-- **Truncated-innovation multivariate CLT (`covCorr` for linear processes, complex vector)**:
same as `covCorr_twoSidedLinearProcess_re_clt` on `ι → ℂ` for Hermitian weights `g_i`. -/
theorem covCorr_twoSidedLinearProcess_complex_clt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ψ : ℤ → ℝ} (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) ((2 * (k + 1) : ℕ) : ℝ≥0∞) P)
    {Z : Ω' → EuclideanSpace ℝ ι}
    {g : ι → (Fin k → ℝ) → ℂ} (hg : ∀ i, IsHermitianWeight (g i))
    (hb : ∀ i, IsBoundedOnTorus (g i)) (hc : ∀ i, IsAEContinuousOnTorus (g i))
    (hrate : ∀ i, HasDiscretizationRate (g i))
    (hZ : HasLaw Z (multivariateGaussian 0
      (asympCovMatrix (twoSidedLinearProcess ψ ε) P g)) P') :
    TendstoInDistribution (fun (T : ℕ) ω i ↦
        (√(T : ℝ) : ℂ) * (polyspectralMeanEst T (twoSidedLinearProcess ψ ε) (g i) ω -
          polyspectralMean (twoSidedLinearProcess ψ ε) P (g i)))
      atTop (fun ω' i ↦ (Z ω' i : ℂ)) (fun _ ↦ P) P' := by
  have hre := covCorr_twoSidedLinearProcess_re_clt hk hψ1 hε hmean hεLp hg hb hc hrate hZ
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  let X := twoSidedLinearProcess ψ ε
  have hX_stat := isMomentStationaryUpTo_twoSidedLinearProcess
    (by omega : 1 ≤ 2 * (k + 1)) hε hεLp hψ
  have hX_zm : IsZeroMean X P := fun t ↦ by
    dsimp only [X]
    rw [integral_twoSidedLinearProcess hε (hεLp.mono_exponent
      (by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1)))) hψ t, hmean, zero_mul]
  have hX_hh : ∀ m : ℕ, 2 ≤ m → m ≤ 2 * (k + 1) → HasAssumptionA m X P := fun m hm₁ _ ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [hasAssumptionA_succ_iff]
    exact hasCumulantFirstMoment_twoSidedLinearProcess hε
      (hεLp.mono_exponent (by exact_mod_cast (by omega : r + 1 ≤ 2 * (k + 1)))) hψ1
  let W (T : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i : ι ↦ √(T : ℝ) * (polyspectralMeanEst T X (g i) ω).im
  have hW_aem (T : ℕ) : AEMeasurable (W T) P :=
    (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).measurable.comp_aemeasurable <|
      aemeasurable_pi_iff.mpr fun i ↦
        (Complex.imCLM.comp_memLp' (memLp_polyspectralMeanEst (r := 1) le_rfl
          (fun t ↦ by simpa using (hX_stat.mono (by omega : k + 1 ≤ 2 * (k + 1))).memLp t)
          T (g i))).const_smul √(T : ℝ) |>.aestronglyMeasurable.aemeasurable
  have him : ∀ δ > 0, Tendsto (fun T : ℕ ↦ P.real {ω | δ ≤ dist (W T ω) 0}) atTop (𝓝 0) := by
    intro δ hδ
    let nι : ℕ := Fintype.card ι + 1
    let δ' : ℝ := δ / (nι : ℝ)
    have hδ' : 0 < δ' := div_pos hδ (Nat.cast_pos.mpr (Nat.succ_pos _))
    have hsum_lim :
        Tendsto (fun T : ℕ ↦ ∑ i : ι, P.real {ω | δ' ≤ |(W T ω).ofLp i|}) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℕ ↦
          ∑ i : ι, P.real {ω | δ' ≤ |√(T : ℝ) * (polyspectralMeanEst T X (g i) ω).im|})
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_measureReal_abs_im_sqrt_polyspectralMeanEst hX_zm hX_stat hX_hh (hg i) (hb i) hδ'
      exact h0.congr fun T ↦ Finset.sum_congr rfl fun i _ ↦ rfl
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum_lim
    have hsub : {ω : Ω | δ ≤ dist (W T ω) 0} ⊆ ⋃ i : ι, {ω : Ω | δ' ≤ |(W T ω).ofLp i|} :=
      fun ω hω ↦ by
        change δ ≤ dist (W T ω) 0 at hω
        rw [dist_zero_right] at hω
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
        have hnorm : ‖W T ω‖ < δ := by
          rw [EuclideanSpace.norm_eq]
          have hsum_lt : ∑ i : ι, ‖(W T ω).ofLp i‖ ^ 2 < δ ^ 2 := by
            have h1 : ∑ i : ι, ‖(W T ω).ofLp i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * δ' ^ 2 := by
              calc ∑ i : ι, ‖(W T ω).ofLp i‖ ^ 2
                  ≤ ∑ _ : ι, δ' ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                    rw [Real.norm_eq_abs]
                    exact sq_le_sq' (by linarith [abs_nonneg ((W T ω).ofLp i), hnot i])
                      (hnot i).le
                _ = (Fintype.card ι : ℝ) * δ' ^ 2 := by simp
            refine h1.trans_lt ?_
            have hn_pos : (0 : ℝ) < (nι : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
            have hc_lt : (Fintype.card ι : ℝ) < (nι : ℝ) ^ 2 := by
              dsimp only [nι]; push_cast
              nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
            calc (Fintype.card ι : ℝ) * δ' ^ 2
                = ((Fintype.card ι : ℝ) / (nι : ℝ) ^ 2) * δ ^ 2 := by dsimp [δ']; ring
              _ < 1 * δ ^ 2 := mul_lt_mul_of_pos_right
                  ((div_lt_one (sq_pos_of_pos hn_pos)).mpr hc_lt) (sq_pos_of_pos hδ)
              _ = δ ^ 2 := one_mul _
          exact Real.sqrt_lt' hδ |>.mpr hsum_lt
        exact not_le_of_gt hnorm hω
    exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  let F : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → (ι → ℂ) :=
    fun p i ↦ (p.1 i : ℂ) + (p.2 i : ℂ) * I
  have hF_cont : Continuous F := continuous_pi fun i ↦
    (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj i).continuous.comp continuous_snd)).mul continuous_const)
  have hjoint := hre.continuous_comp_prodMk_of_tendsto_measure_dist_ge hF_cont hW_aem him
  have heq_lhs : (fun (T : ℕ) (ω : Ω) i ↦
      ((√(T : ℝ) * ((polyspectralMeanEst T (twoSidedLinearProcess ψ ε) (g i) ω).re -
        (polyspectralMean (twoSidedLinearProcess ψ ε) P (g i)).re) : ℝ) : ℂ) +
        ((√(T : ℝ) * (polyspectralMeanEst T X (g i) ω).im : ℝ) : ℂ) * I) =
      fun (T : ℕ) ω i ↦ (√(T : ℝ) : ℂ) *
        (polyspectralMeanEst T (twoSidedLinearProcess ψ ε) (g i) ω -
          polyspectralMean (twoSidedLinearProcess ψ ε) P (g i)) := by
    ext T ω i
    apply Complex.ext
    · simp [X]
    · simp [X, polyspectralMean_im_eq_zero (twoSidedLinearProcess ψ ε) P (hg i)]
  have heq_rhs : (fun (ω' : Ω') (i : ι) ↦
      ((Z ω' i : ℝ) : ℂ) + (((0 : EuclideanSpace ℝ ι) i : ℝ) : ℂ) * I) =
      fun ω' i ↦ (Z ω' i : ℂ) := by
    ext ω' i; simp [PiLp.zero_apply]
  simpa only [F, W, heq_lhs, heq_rhs] using hjoint

end TruncationCLT

end Papers.arxiv_2410_15187
