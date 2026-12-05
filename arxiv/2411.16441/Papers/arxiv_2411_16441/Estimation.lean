module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_16441.SingleTurn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Statistical Estimation and Model Checking (Section 6)

Formalization of Section 6 (`sections/05_estimation_and_model_checking.tex`) of
`arXiv:2411.16441v3`:
- **Remark 6.1 (`prop:identifiability`, eq. `eq:identification`)**: `remark6_1_mu_from_hazard`,
  `remark6_1_lam_from_hazard`, `remark6_1_identifiability` (full half-line $[0, \infty)$), and
  `typicalPointCDF_identifiable_on_Icc` (any finite interval $[0, \tau]$ with $\tau > 0$).
- **Composite log-likelihood (`eq:composite-likelihood`)**: `compositeLogLikelihood` and
  `compositeLogLikelihood_eq_sum_log_density`.
- **Minimum contrast & Proposition 6.2 (`eq:minimum-contrast`, `prop:consistency`)**:
  `empiricalCDF`, `contrastObjective`, `populationContrast`,
  `proposition6_2_minimumContrast_consistency` (via `MeasureTheory.TendstoInMeasure`),
  `proposition6_2_minimumContrast_consistency_of_tendstoInMeasure_sSup`, specialization
  `proposition6_2_typicalPoint_consistency`, and non-vacuity witness
  `exists_typicalPoint_minimumContrast_witness`.
- **Observed-network direct estimators (`eq:direct-estimators`)**:
  `directLineIntensityEstimator`, `directPointIntensityEstimator`, `totalChordLength`,
  `directLineIntensityEstimator_unbiased` (from `integral_totalChordLength_def1PLP`),
  `integral_plcp_pointCount_eq_mu_mul_totalChordLength`, and
  `directPointIntensityEstimator_ratio_of_expectations`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Remark 6.1: Identifiability from the Typical-Point Hazard -/

private theorem typicalPointHazard_eq_formula (lam mu t : ℝ) :
    typicalPointHazard lam mu t = 2 * mu + 4 * lam * (1 - exp (-2 * mu * t)) :=
  typicalPointHazard_eq lam mu t

private theorem typicalPointDensity_eq_formula (lam mu t : ℝ) :
    typicalPointDensity lam mu t =
      typicalPointHazard lam mu t * typicalPointSurvival lam mu t :=
  typicalPointDensity_eq lam mu t

/-- The typical-point hazard function `typicalPointHazard lam mu` is continuous in `t`. -/
theorem continuous_typicalPointHazard (lam mu : ℝ) :
    Continuous (typicalPointHazard lam mu) := by
  have hfun : typicalPointHazard lam mu =
      fun t ↦ 2 * mu + 4 * lam * (1 - exp (-2 * mu * t)) :=
    funext fun t ↦ typicalPointHazard_eq_formula lam mu t
  rw [hfun]; fun_prop

/-- **Remark 6.1 (Recovery of $\mu$ from initial hazard)** (`arXiv:2411.16441v3`,
`prop:identifiability`, eq. `eq:identification`): $\mu = h_{\mathrm{P}}(0) / 2$. -/
theorem remark6_1_mu_from_hazard (lam mu : ℝ) :
    mu = typicalPointHazard lam mu 0 / 2 := by
  rw [typicalPointHazard_zero]; ring

/-- **Remark 6.1 (Recovery of $\lambda$ from hazard limits)** (`arXiv:2411.16441v3`,
`prop:identifiability`, eq. `eq:identification`): for $\mu > 0$,
$\frac{1}{4}(h_{\mathrm{P}}(t) - h_{\mathrm{P}}(0)) \to \lambda$ as $t \to \infty$. -/
theorem remark6_1_lam_from_hazard (lam : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun t ↦ (typicalPointHazard lam mu t - typicalPointHazard lam mu 0) / 4)
      atTop (𝓝 lam) := by
  have hlim : Tendsto (fun t ↦ (typicalPointHazard lam mu t - typicalPointHazard lam mu 0) / 4)
      atTop (𝓝 (((2 * mu + 4 * lam) - 2 * mu) / 4)) := by
    rw [typicalPointHazard_zero]
    exact ((tendsto_typicalPointHazard_atTop lam hmu).sub tendsto_const_nhds).div_const 4
  rwa [show ((2 * mu + 4 * lam) - 2 * mu) / 4 = lam by ring] at hlim

private theorem typicalPointHazard_eq_on_Ioo_of_cdf_eq {lam₁ mu₁ lam₂ mu₂ τ : ℝ}
    (hEq : ∀ t ∈ Ioo 0 τ, typicalPointCDF lam₁ mu₁ t = typicalPointCDF lam₂ mu₂ t) :
    ∀ t ∈ Ioo 0 τ, typicalPointHazard lam₁ mu₁ t = typicalPointHazard lam₂ mu₂ t := by
  intro t ht
  have hev : typicalPointCDF lam₁ mu₁ =ᶠ[𝓝 t] typicalPointCDF lam₂ mu₂ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hEq
  have hdens : typicalPointDensity lam₁ mu₁ t = typicalPointDensity lam₂ mu₂ t :=
    (hasDerivAt_typicalPointCDF lam₁ mu₁ t).unique
      ((hasDerivAt_typicalPointCDF lam₂ mu₂ t).congr_of_eventuallyEq hev)
  have hsurv : typicalPointSurvival lam₁ mu₁ t = typicalPointSurvival lam₂ mu₂ t := by
    have hcdf := hEq t ht
    rw [typicalPointCDF_eq_one_sub, typicalPointCDF_eq_one_sub] at hcdf; linarith
  rw [typicalPointDensity_eq_formula, typicalPointDensity_eq_formula, ← hsurv] at hdens
  exact mul_right_cancel₀ (typicalPointSurvival_pos lam₁ mu₁ t).ne' hdens

private theorem typicalPointHazard_zero_eq_of_Ioo {lam₁ mu₁ lam₂ mu₂ τ : ℝ} (hτ : 0 < τ)
    (hhaz : ∀ t ∈ Ioo 0 τ, typicalPointHazard lam₁ mu₁ t = typicalPointHazard lam₂ mu₂ t) :
    typicalPointHazard lam₁ mu₁ 0 = typicalPointHazard lam₂ mu₂ 0 :=
  tendsto_nhds_unique
    ((continuous_typicalPointHazard lam₁ mu₁).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((continuous_typicalPointHazard lam₂ mu₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      ).congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hτ) (fun t ht ↦ (hhaz t ht).symm)))

/-- **Remark 6.1 (Finite-interval parameter identifiability)** (`arXiv:2411.16441v3`,
`prop:identifiability`): for any $\tau > 0$, agreement of `typicalPointCDF` on $[0, \tau]$
with $\mu_1, \mu_2 > 0$ uniquely identifies both $\lambda$ and $\mu$. -/
theorem typicalPointCDF_identifiable_on_Icc {lam₁ mu₁ lam₂ mu₂ τ : ℝ}
    (hmu₁ : 0 < mu₁) (hmu₂ : 0 < mu₂) (hτ : 0 < τ)
    (hEq : ∀ t ∈ Icc 0 τ, typicalPointCDF lam₁ mu₁ t = typicalPointCDF lam₂ mu₂ t) :
    lam₁ = lam₂ ∧ mu₁ = mu₂ := by
  have hhaz_Ioo := typicalPointHazard_eq_on_Ioo_of_cdf_eq
    (fun t ht ↦ hEq t ⟨ht.1.le, ht.2.le⟩)
  have hmu_eq : mu₁ = mu₂ := by
    rw [remark6_1_mu_from_hazard lam₁ mu₁, remark6_1_mu_from_hazard lam₂ mu₂,
      typicalPointHazard_zero_eq_of_Ioo hτ hhaz_Ioo]
  subst hmu_eq
  have hhaz_mid := hhaz_Ioo (τ / 2) ⟨by linarith, by linarith⟩
  rw [typicalPointHazard_eq_formula, typicalPointHazard_eq_formula] at hhaz_mid
  have hexp_lt : exp (-2 * mu₁ * (τ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h4 : 4 * lam₁ * (1 - exp (-2 * mu₁ * (τ / 2))) =
      4 * lam₂ * (1 - exp (-2 * mu₁ * (τ / 2))) := by linarith
  exact ⟨by have := mul_right_cancel₀ (by linarith : 1 - exp (-2 * mu₁ * (τ / 2)) ≠ 0) h4; linarith,
    rfl⟩

/-- **Remark 6.1 (Full-line parameter identifiability)** (`arXiv:2411.16441v3`,
`prop:identifiability`, eq. `eq:identification`): on $\mu > 0$, the map
$(\lambda, \mu) \mapsto F_{\mathrm{P}}(\cdot; \lambda, \mu)$ on $[0, \infty)$ is injective,
recovered directly via `remark6_1_mu_from_hazard` and `remark6_1_lam_from_hazard`. -/
theorem remark6_1_identifiability {lam₁ mu₁ lam₂ mu₂ : ℝ}
    (hmu₁ : 0 < mu₁) (hmu₂ : 0 < mu₂)
    (hEq : ∀ t ≥ 0, typicalPointCDF lam₁ mu₁ t = typicalPointCDF lam₂ mu₂ t) :
    lam₁ = lam₂ ∧ mu₁ = mu₂ := by
  have hhaz_Ioi : ∀ t > (0 : ℝ),
      typicalPointHazard lam₁ mu₁ t = typicalPointHazard lam₂ mu₂ t := fun t ht ↦
    typicalPointHazard_eq_on_Ioo_of_cdf_eq (τ := t + 1)
      (fun s hs ↦ hEq s hs.1.le) t ⟨ht, by linarith⟩
  have hhaz0 : typicalPointHazard lam₁ mu₁ 0 = typicalPointHazard lam₂ mu₂ 0 :=
    typicalPointHazard_zero_eq_of_Ioo one_pos (fun t ht ↦ hhaz_Ioi t ht.1)
  have hmu_eq : mu₁ = mu₂ := by
    rw [remark6_1_mu_from_hazard lam₁ mu₁, remark6_1_mu_from_hazard lam₂ mu₂, hhaz0]
  have hev_top :
      (fun t ↦ (typicalPointHazard lam₁ mu₁ t - typicalPointHazard lam₁ mu₁ 0) / 4) =ᶠ[atTop]
        (fun t ↦ (typicalPointHazard lam₂ mu₂ t - typicalPointHazard lam₂ mu₂ 0) / 4) :=
    Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ by dsimp only; rw [hhaz_Ioi t (by linarith), hhaz0]⟩
  exact ⟨tendsto_nhds_unique (remark6_1_lam_from_hazard lam₁ hmu₁)
    ((remark6_1_lam_from_hazard lam₂ hmu₂).congr' hev_top.symm), hmu_eq⟩

/-! ## Composite Log-Likelihood (eq. `eq:composite-likelihood`) -/

/-- Composite log-likelihood $\ell_{\mathrm{c}}(\lambda, \mu) =
\sum_{i=1}^n w_i [\log h_{\mathrm{P}}(D_i) + \log S_{\mathrm{P}}(D_i)]$
(`arXiv:2411.16441v3`, eq. `eq:composite-likelihood`). -/
noncomputable def compositeLogLikelihood {n : ℕ} (w D : Fin n → ℝ) (lam mu : ℝ) : ℝ :=
  ∑ i : Fin n,
    w i * (Real.log (typicalPointHazard lam mu (D i)) +
      Real.log (typicalPointSurvival lam mu (D i)))

/-- Positivity of `typicalPointHazard lam mu t` for $\lambda \ge 0$, $\mu > 0$, $t \ge 0$. -/
theorem typicalPointHazard_pos {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (ht : 0 ≤ t) :
    0 < typicalPointHazard lam mu t := by
  rw [typicalPointHazard_eq_formula]
  have hexp : exp (-2 * mu * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm : 0 ≤ 4 * lam * (1 - exp (-2 * mu * t)) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- For $\lambda > 0$, $\mu > 0$, and $D_i \ge 0$, `compositeLogLikelihood` equals
$\sum_{i=1}^n w_i \log f_{\mathrm{P}}(D_i)$. -/
theorem compositeLogLikelihood_eq_sum_log_density {n : ℕ} {w D : Fin n → ℝ} {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hD : ∀ i, 0 ≤ D i) :
    compositeLogLikelihood w D lam mu =
      ∑ i : Fin n, w i * Real.log (typicalPointDensity lam mu (D i)) := by
  unfold compositeLogLikelihood
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [typicalPointDensity_eq_formula,
    Real.log_mul (typicalPointHazard_pos hlam.le hmu (hD i)).ne'
      (typicalPointSurvival_pos lam mu (D i)).ne']

/-! ## Minimum-Contrast Objective and Proposition 6.2 (`prop:consistency`) -/

/-- Empirical distribution function
$\widehat F_n(t) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}\{D_i \le t\}$
(`arXiv:2411.16441v3`, Section 6). -/
noncomputable def empiricalCDF {n : ℕ} (D : Fin n → ℝ) (t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, if D i ≤ t then (1 : ℝ) else 0

theorem empiricalCDF_nonneg {n : ℕ} (D : Fin n → ℝ) (t : ℝ) : 0 ≤ empiricalCDF D t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

theorem empiricalCDF_le_one {n : ℕ} (D : Fin n → ℝ) (t : ℝ) : empiricalCDF D t ≤ 1 := by
  unfold empiricalCDF
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : (∑ i : Fin n, if D i ≤ t then (1 : ℝ) else 0) ≤ ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

theorem empiricalCDF_mono {n : ℕ} (D : Fin n → ℝ) : Monotone (empiricalCDF D) := fun _ _ hst ↦
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hst) h2
    · exact zero_le_one
    · exact le_rfl) (by positivity)

theorem measurable_empiricalCDF {n : ℕ} (D : Fin n → ℝ) : Measurable (empiricalCDF D) := by
  have hfun : empiricalCDF D =
      fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (Ici (D i)).indicator (fun _ ↦ (1 : ℝ)) t := by
    ext t; simp only [empiricalCDF, Set.indicator, Set.mem_Ici]
  rw [hfun]
  exact measurable_const.mul
    (Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ici)

/-- Finite-sample minimum-contrast objective
$Q_n(\eta) = \int_0^\tau (\widehat F(t) - F(t; \eta))^2 w(t)\,\mathrm{d}t$
(`arXiv:2411.16441v3`, eq. `eq:minimum-contrast`). -/
noncomputable def contrastObjective (F_hat : ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
    (w : ℝ → ℝ) (τ : ℝ) (η : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, (F_hat t - F t η) ^ 2 * w t

/-- Population minimum-contrast objective
$Q(\eta) = \int_0^\tau (F(t; \eta_0) - F(t; \eta))^2 w(t)\,\mathrm{d}t$
(`arXiv:2411.16441v3`, Proposition 6.2). -/
noncomputable def populationContrast (F : ℝ → ℝ × ℝ → ℝ) (w : ℝ → ℝ)
    (τ : ℝ) (η₀ η : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, (F t η₀ - F t η) ^ 2 * w t

@[simp]
theorem populationContrast_self (F : ℝ → ℝ × ℝ → ℝ) (w : ℝ → ℝ) (τ : ℝ) (η₀ : ℝ × ℝ) :
    populationContrast F w τ η₀ η₀ = 0 := by
  simp [populationContrast]

theorem populationContrast_nonneg {F : ℝ → ℝ × ℝ → ℝ} {w : ℝ → ℝ} {τ : ℝ}
    {η₀ η : ℝ × ℝ} (hτ : 0 ≤ τ) (hw : ∀ t ∈ Icc 0 τ, 0 ≤ w t) :
    0 ≤ populationContrast F w τ η₀ η :=
  intervalIntegral.integral_nonneg hτ fun t ht ↦ mul_nonneg (sq_nonneg _) (hw t ht)

private theorem exists_uniform_bound_of_equicontinuous {K : Set (ℝ × ℝ)} {τ : ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} (hK : IsCompact K)
    (hF_bdd : ∀ η ∈ K, ∃ Mη, ∀ t ∈ Icc 0 τ, |F t η| ≤ Mη)
    (hF_unif : ∀ η ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ η' ∈ K, dist η' η < δ →
      ∀ t ∈ Icc 0 τ, |F t η' - F t η| < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ η ∈ K, ∀ t ∈ Icc 0 τ, |F t η| ≤ M := by
  choose δ hδ_pos hδ_bound using fun η hη ↦ hF_unif η hη 1 one_pos
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun η : K ↦ Metric.ball η.1 (δ η.1 η.2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun η hη ↦ Set.mem_iUnion.mpr ⟨⟨η, hη⟩, Metric.mem_ball_self (hδ_pos η hη)⟩)
  choose Mη hMη using hF_bdd
  refine ⟨1 + ∑ η ∈ s, |Mη η.1 η.2|,
    by have : 0 ≤ ∑ η ∈ s, |Mη η.1 η.2| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; linarith,
    fun η hη t ht ↦ ?_⟩
  have hmem := hs hη
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨η₀, hη₀_mem, hdist⟩ := hmem
  have hdiff := hδ_bound η₀.1 η₀.2 η hη (Metric.mem_ball.mp hdist) t ht
  have hbase := (hMη η₀.1 η₀.2 t ht).trans (le_abs_self _)
  have hle_sum : |Mη η₀.1 η₀.2| ≤ ∑ x ∈ s, |Mη x.1 x.2| :=
    Finset.single_le_sum (f := fun x : K ↦ |Mη x.1 x.2|) (fun _ _ ↦ abs_nonneg _) hη₀_mem
  have htri : |F t η| ≤ |F t η - F t η₀.1| + |F t η₀.1| := by
    simpa using abs_add_le (F t η - F t η₀.1) (F t η₀.1)
  linarith

private theorem intervalIntegrable_sq_mul {g₁ g₂ w : ℝ → ℝ} {τ C : ℝ} (hτ : 0 ≤ τ)
    (h₁ : AEStronglyMeasurable g₁ (volume.restrict (Ioc 0 τ)))
    (h₂ : AEStronglyMeasurable g₂ (volume.restrict (Ioc 0 τ)))
    (hbdd : ∀ t ∈ Icc 0 τ, |g₁ t - g₂ t| ≤ C)
    (hw_nonneg : ∀ t ∈ Icc 0 τ, 0 ≤ w t) (hw_int : IntervalIntegrable w volume 0 τ) :
    IntervalIntegrable (fun t ↦ (g₁ t - g₂ t) ^ 2 * w t) volume 0 τ := by
  rw [intervalIntegrable_iff] at hw_int ⊢
  have hsq_meas :
      AEStronglyMeasurable (fun t ↦ (g₁ t - g₂ t) ^ 2) (volume.restrict (uIoc 0 τ)) := by
    rw [Set.uIoc_of_le hτ]
    exact (h₁.sub h₂).pow 2
  refine (hw_int.const_mul (C ^ 2)).mono' (hsq_meas.mul hw_int.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  rw [Set.uIoc_of_le hτ] at ht
  have ht_Icc : t ∈ Icc 0 τ := ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hw_nonneg t ht_Icc)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbdd t ht_Icc) 2)
    (hw_nonneg t ht_Icc)

/-- Continuity of the population contrast $Q(\eta)$ on compact $K$ under uniform continuity
of $F(t; \eta)$ in $\eta$ on $[0, \tau]$. -/
theorem continuousOn_populationContrast {K : Set (ℝ × ℝ)} {τ : ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {w : ℝ → ℝ} {η₀ : ℝ × ℝ}
    (hK : IsCompact K) (hη₀ : η₀ ∈ K) (hτ : 0 ≤ τ)
    (hw_nonneg : ∀ t ∈ Icc 0 τ, 0 ≤ w t) (hw_int : IntervalIntegrable w volume 0 τ)
    (hF_meas : ∀ η ∈ K, AEStronglyMeasurable (fun t ↦ F t η) (volume.restrict (Ioc 0 τ)))
    (hF_bdd : ∀ η ∈ K, ∃ Mη, ∀ t ∈ Icc 0 τ, |F t η| ≤ Mη)
    (hF_unif : ∀ η ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ η' ∈ K, dist η' η < δ →
      ∀ t ∈ Icc 0 τ, |F t η' - F t η| < ε) :
    ContinuousOn (populationContrast F w τ η₀) K := by
  obtain ⟨M, hM_nonneg, hM⟩ := exists_uniform_bound_of_equicontinuous hK hF_bdd hF_unif
  have hW_nonneg : 0 ≤ ∫ t in (0 : ℝ)..τ, w t := intervalIntegral.integral_nonneg hτ hw_nonneg
  have hInt : ∀ η ∈ K, IntervalIntegrable (fun t ↦ (F t η₀ - F t η) ^ 2 * w t) volume 0 τ :=
    fun η hη ↦ intervalIntegrable_sq_mul hτ (hF_meas η₀ hη₀) (hF_meas η hη)
      (fun t ht ↦ by linarith [abs_sub (F t η₀) (F t η), hM η₀ hη₀ t ht, hM η hη t ht])
      hw_nonneg hw_int (C := 2 * M)
  rw [Metric.continuousOn_iff]
  intro η hη ε hε
  let denom : ℝ := (4 * M + 1) * ((∫ t in (0 : ℝ)..τ, w t) + 1)
  have hdenom_pos : 0 < denom := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := hF_unif η hη (ε / denom) (div_pos hε hdenom_pos)
  refine ⟨δ, hδ_pos, fun η' hη' hdist ↦ ?_⟩
  rw [Real.dist_eq, populationContrast, populationContrast,
    ← intervalIntegral.integral_sub (hInt η' hη') (hInt η hη)]
  have hbound : ∀ t ∈ Icc 0 τ,
      |((F t η₀ - F t η') ^ 2 * w t - (F t η₀ - F t η) ^ 2 * w t)| ≤
        ((ε / denom) * (4 * M)) * w t := fun t ht ↦ by
    rw [show (F t η₀ - F t η') ^ 2 * w t - (F t η₀ - F t η) ^ 2 * w t =
        (F t η - F t η') * (2 * F t η₀ - F t η' - F t η) * w t by ring,
      abs_mul, abs_mul, abs_of_nonneg (hw_nonneg t ht)]
    have hdiff : |F t η - F t η'| ≤ ε / denom := by
      rw [abs_sub_comm]; exact (hδ η' hη' hdist t ht).le
    have hsum : |2 * F t η₀ - F t η' - F t η| ≤ 4 * M := by
      have h2 : |2 * F t η₀| ≤ 2 * M := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [hM η₀ hη₀ t ht]
      linarith [abs_sub (2 * F t η₀ - F t η') (F t η), abs_sub (2 * F t η₀) (F t η'),
        hM η' hη' t ht, hM η hη t ht]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hdiff hsum (abs_nonneg _) (div_nonneg hε.le hdenom_pos.le)) (hw_nonneg t ht)
  have hle : |∫ t in (0 : ℝ)..τ, ((F t η₀ - F t η') ^ 2 * w t - (F t η₀ - F t η) ^ 2 * w t)| ≤
      ((ε / denom) * (4 * M)) * ∫ t in (0 : ℝ)..τ, w t :=
    (intervalIntegral.abs_integral_le_integral_abs hτ).trans
      ((intervalIntegral.integral_mono_on hτ ((hInt η' hη').sub (hInt η hη)).abs
        (hw_int.const_mul _) hbound).trans_eq (intervalIntegral.integral_const_mul _ _))
  have h1 := mul_lt_mul_of_pos_left
    (by dsimp [denom]; nlinarith : 4 * M * (∫ t in (0 : ℝ)..τ, w t) < denom)
    (div_pos hε hdenom_pos)
  have h2 : (ε / denom) * denom = ε := div_mul_cancel₀ ε hdenom_pos.ne'
  linarith

/-- Uniform perturbation bound: if `|F_hat t - F t η₀| ≤ γ` on `[0, τ]` and `|F t η| ≤ M` on
`[0, τ] × K`, then `|Q_n(η) - Q(η)| ≤ γ * (γ + 4 * M) * ∫_0^τ w(t) dt`. -/
theorem abs_contrastObjective_sub_populationContrast_le {K : Set (ℝ × ℝ)} {τ M γ : ℝ}
    {F_hat : ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ} {w : ℝ → ℝ} {η₀ η : ℝ × ℝ}
    (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hη₀ : η₀ ∈ K) (hη : η ∈ K)
    (hw_nonneg : ∀ t ∈ Icc 0 τ, 0 ≤ w t) (hw_int : IntervalIntegrable w volume 0 τ)
    (hF_hat_meas : AEStronglyMeasurable F_hat (volume.restrict (Ioc 0 τ)))
    (hF_meas : ∀ η' ∈ K, AEStronglyMeasurable (fun t ↦ F t η') (volume.restrict (Ioc 0 τ)))
    (hM : ∀ η' ∈ K, ∀ t ∈ Icc 0 τ, |F t η'| ≤ M)
    (hsup : ∀ t ∈ Icc 0 τ, |F_hat t - F t η₀| ≤ γ) :
    |contrastObjective F_hat F w τ η - populationContrast F w τ η₀ η| ≤
      γ * (γ + 4 * M) * ∫ t in (0 : ℝ)..τ, w t := by
  have hInt_emp := intervalIntegrable_sq_mul hτ hF_hat_meas (hF_meas η hη)
    (fun t ht ↦ by
      have htri : |F_hat t - F t η| ≤ |F_hat t - F t η₀| + |F t η₀ - F t η| := by
        simpa [sub_add_sub_cancel] using abs_add_le (F_hat t - F t η₀) (F t η₀ - F t η)
      linarith [hsup t ht, abs_sub (F t η₀) (F t η), hM η₀ hη₀ t ht, hM η hη t ht])
    hw_nonneg hw_int (C := γ + 2 * M)
  have hInt_pop := intervalIntegrable_sq_mul hτ (hF_meas η₀ hη₀) (hF_meas η hη)
    (fun t ht ↦ by linarith [abs_sub (F t η₀) (F t η), hM η₀ hη₀ t ht, hM η hη t ht])
    hw_nonneg hw_int (C := 2 * M)
  rw [contrastObjective, populationContrast, ← intervalIntegral.integral_sub hInt_emp hInt_pop]
  have hpt : ∀ t ∈ Icc 0 τ,
      |((F_hat t - F t η) ^ 2 * w t - (F t η₀ - F t η) ^ 2 * w t)| ≤
        (γ * (γ + 4 * M)) * w t := fun t ht ↦ by
    rw [show (F_hat t - F t η) ^ 2 * w t - (F t η₀ - F t η) ^ 2 * w t =
        (F_hat t - F t η₀) * ((F_hat t - F t η₀) + 2 * (F t η₀ - F t η)) * w t by ring,
      abs_mul, abs_mul, abs_of_nonneg (hw_nonneg t ht)]
    have hsec : |(F_hat t - F t η₀) + 2 * (F t η₀ - F t η)| ≤ γ + 4 * M := by
      have h2 : |2 * (F t η₀ - F t η)| = 2 * |F t η₀ - F t η| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [abs_add_le (F_hat t - F t η₀) (2 * (F t η₀ - F t η)),
        hsup t ht, abs_sub (F t η₀) (F t η), hM η₀ hη₀ t ht, hM η hη t ht]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hsup t ht) hsec (abs_nonneg _) hγ) (hw_nonneg t ht)
  exact (intervalIntegral.abs_integral_le_integral_abs hτ).trans
    ((intervalIntegral.integral_mono_on hτ (hInt_emp.sub hInt_pop).abs
      (hw_int.const_mul _) hpt).trans_eq (intervalIntegral.integral_const_mul _ _))

/-- **Proposition 6.2 (Consistency of the minimum-contrast estimator)** (`arXiv:2411.16441v3`,
`prop:consistency`): if $\eta_0$ is the unique minimizer of $Q$ over compact $K$,
$F(t; \eta)$ is continuous in $\eta$ uniformly on $[0, \tau]$, and
$\sup_{0 \le t \le \tau} |\widehat F_n(t) - F(t; \eta_0)| \to 0$ in probability, then any
minimizer sequence `η_hat` converges in probability (`MeasureTheory.TendstoInMeasure`) to `η₀`. -/
theorem proposition6_2_minimumContrast_consistency {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {K : Set (ℝ × ℝ)} {τ : ℝ} {η₀ : ℝ × ℝ} {F : ℝ → ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    {F_hat : ℕ → Ω → ℝ → ℝ} {η_hat : ℕ → Ω → ℝ × ℝ}
    (hK : IsCompact K) (hη₀ : η₀ ∈ K) (hτ : 0 ≤ τ)
    (hw_nonneg : ∀ t ∈ Icc 0 τ, 0 ≤ w t) (hw_int : IntervalIntegrable w volume 0 τ)
    (hF_meas : ∀ η ∈ K, AEStronglyMeasurable (fun t ↦ F t η) (volume.restrict (Ioc 0 τ)))
    (hF_bdd : ∀ η ∈ K, ∃ Mη, ∀ t ∈ Icc 0 τ, |F t η| ≤ Mη)
    (hF_unif : ∀ η ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ η' ∈ K, dist η' η < δ →
      ∀ t ∈ Icc 0 τ, |F t η' - F t η| < ε)
    (hF_hat_meas : ∀ n ω, AEStronglyMeasurable (F_hat n ω) (volume.restrict (Ioc 0 τ)))
    (hunique : ∀ η ∈ K, η ≠ η₀ →
      populationContrast F w τ η₀ η₀ < populationContrast F w τ η₀ η)
    (hsup_conv : ∀ γ > 0,
      Tendsto (fun n ↦ P {ω | ∃ t ∈ Icc 0 τ, γ < |F_hat n ω t - F t η₀|}) atTop (𝓝 0))
    (hη_mem : ∀ n ω, η_hat n ω ∈ K)
    (hη_min : ∀ n ω, ∀ η ∈ K,
      contrastObjective (F_hat n ω) F w τ (η_hat n ω) ≤
        contrastObjective (F_hat n ω) F w τ η) :
    TendstoInMeasure P η_hat atTop (fun _ ↦ η₀) := by
  rw [MeasureTheory.tendstoInMeasure_iff_dist]
  intro ε hε
  let Kε : Set (ℝ × ℝ) := K \ Metric.ball η₀ ε
  by_cases hKε_empty : Kε = ∅
  · have hzero : ∀ n, P {ω | ε ≤ dist (η_hat n ω) η₀} = 0 := fun n ↦ by
      have hempty : {ω | ε ≤ dist (η_hat n ω) η₀} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        by_contra hge; push Not at hge
        have hmem : η_hat n ω ∈ Kε := ⟨hη_mem n ω, by simp [Metric.mem_ball, not_lt.mpr hge]⟩
        rw [hKε_empty] at hmem; exact hmem
      simp [hempty]
    simp_rw [hzero]; exact tendsto_const_nhds
  · have hQ_cont := continuousOn_populationContrast hK hη₀ hτ hw_nonneg hw_int
      hF_meas hF_bdd hF_unif
    obtain ⟨ηstar, hηstar_mem, hηstar_min⟩ := (hK.diff Metric.isOpen_ball).exists_isMinOn
      (Set.nonempty_iff_ne_empty.mpr hKε_empty) (hQ_cont.mono Set.sdiff_subset)
    have hηstar_ne : ηstar ≠ η₀ := fun heq ↦ hηstar_mem.2 (heq ▸ Metric.mem_ball_self hε)
    set δ : ℝ := populationContrast F w τ η₀ ηstar
    have hδ_pos : 0 < δ := by
      simpa [populationContrast_self] using hunique ηstar hηstar_mem.1 hηstar_ne
    obtain ⟨M, hM_nonneg, hM⟩ := exists_uniform_bound_of_equicontinuous hK hF_bdd hF_unif
    have hW_nonneg : 0 ≤ ∫ t in (0 : ℝ)..τ, w t := intervalIntegral.integral_nonneg hτ hw_nonneg
    let denom : ℝ := 2 * (1 + 4 * M) * ((∫ t in (0 : ℝ)..τ, w t) + 1)
    have hdenom_pos : 0 < denom := by positivity
    let γ : ℝ := min 1 (δ / (2 * denom))
    have hγ_pos : 0 < γ := lt_min one_pos (div_pos hδ_pos (by positivity))
    have hpert_lt : γ * (γ + 4 * M) * (∫ t in (0 : ℝ)..τ, w t) < δ / 2 := by
      have h1 : γ * (γ + 4 * M) * (∫ t in (0 : ℝ)..τ, w t) ≤
          γ * (1 + 4 * M) * ((∫ t in (0 : ℝ)..τ, w t) + 1) :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [min_le_left 1 (δ / (2 * denom))]) hγ_pos.le)
          hW_nonneg).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have h2 : γ * (1 + 4 * M) * ((∫ t in (0 : ℝ)..τ, w t) + 1) = γ * (denom / 2) := by
        dsimp [denom]; ring
      have h3 : γ * (denom / 2) ≤ (δ / (2 * denom)) * (denom / 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have h4 : (δ / (2 * denom)) * (denom / 2) = δ / 4 := by field_simp [hdenom_pos.ne']; ring
      linarith
    have hsub : ∀ n, {ω | ε ≤ dist (η_hat n ω) η₀} ⊆
        {ω | ∃ t ∈ Icc 0 τ, γ < |F_hat n ω t - F t η₀|} := by
      intro n ω hω; simp only [Set.mem_ofPred_eq] at hω; by_contra hnot
      have hle_all : ∀ t ∈ Icc 0 τ, |F_hat n ω t - F t η₀| ≤ γ := fun t ht ↦
        not_lt.mp fun hgt ↦ hnot ⟨t, ht, hgt⟩
      have h1 := (abs_lt.mp ((abs_contrastObjective_sub_populationContrast_le hτ hγ_pos.le hη₀
        (hη_mem n ω) hw_nonneg hw_int (hF_hat_meas n ω) hF_meas hM hle_all).trans_lt hpert_lt)).1
      have h2 := (abs_lt.mp ((abs_contrastObjective_sub_populationContrast_le hτ hγ_pos.le hη₀ hη₀
        hw_nonneg hw_int (hF_hat_meas n ω) hF_meas hM hle_all).trans_lt hpert_lt)).2
      rw [populationContrast_self] at h2
      have hge_δ : δ ≤ populationContrast F w τ η₀ (η_hat n ω) :=
        hηstar_min ⟨hη_mem n ω, by simp [Metric.mem_ball, not_lt.mpr hω]⟩
      linarith [hη_min n ω η₀ hη₀]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsup_conv γ hγ_pos)
      (fun _ ↦ zero_le) (fun n ↦ measure_mono (hsub n))

/-- Variant of **Proposition 6.2** stated with `TendstoInMeasure` of the supremum error
`fun n ω ↦ sSup ((fun t ↦ |F_hat n ω t - F t η₀|) '' Icc 0 τ)`. -/
theorem proposition6_2_minimumContrast_consistency_of_tendstoInMeasure_sSup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : Set (ℝ × ℝ)} {τ : ℝ} {η₀ : ℝ × ℝ} {F : ℝ → ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    {F_hat : ℕ → Ω → ℝ → ℝ} {η_hat : ℕ → Ω → ℝ × ℝ}
    (hK : IsCompact K) (hη₀ : η₀ ∈ K) (hτ : 0 ≤ τ)
    (hw_nonneg : ∀ t ∈ Icc 0 τ, 0 ≤ w t) (hw_int : IntervalIntegrable w volume 0 τ)
    (hF_meas : ∀ η ∈ K, AEStronglyMeasurable (fun t ↦ F t η) (volume.restrict (Ioc 0 τ)))
    (hF_bdd : ∀ η ∈ K, ∃ Mη, ∀ t ∈ Icc 0 τ, |F t η| ≤ Mη)
    (hF_unif : ∀ η ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ η' ∈ K, dist η' η < δ →
      ∀ t ∈ Icc 0 τ, |F t η' - F t η| < ε)
    (hF_hat_meas : ∀ n ω, AEStronglyMeasurable (F_hat n ω) (volume.restrict (Ioc 0 τ)))
    (hF_hat_bdd : ∀ n ω, BddAbove ((fun t ↦ |F_hat n ω t - F t η₀|) '' Icc 0 τ))
    (hunique : ∀ η ∈ K, η ≠ η₀ →
      populationContrast F w τ η₀ η₀ < populationContrast F w τ η₀ η)
    (hsup : TendstoInMeasure P
      (fun n ω ↦ sSup ((fun t ↦ |F_hat n ω t - F t η₀|) '' Icc 0 τ)) atTop (fun _ ↦ (0 : ℝ)))
    (hη_mem : ∀ n ω, η_hat n ω ∈ K)
    (hη_min : ∀ n ω, ∀ η ∈ K,
      contrastObjective (F_hat n ω) F w τ (η_hat n ω) ≤
        contrastObjective (F_hat n ω) F w τ η) :
    TendstoInMeasure P η_hat atTop (fun _ ↦ η₀) := by
  refine proposition6_2_minimumContrast_consistency hK hη₀ hτ hw_nonneg hw_int
    hF_meas hF_bdd hF_unif hF_hat_meas hunique (fun γ hγ ↦ ?_) hη_mem hη_min
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((MeasureTheory.tendstoInMeasure_iff_dist.mp hsup) γ hγ)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω ⟨t, ht, hgt⟩ ↦ ?_)
  have hle_sup := le_csSup (hF_hat_bdd n ω) ⟨t, ht, rfl⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg ((abs_nonneg _).trans hle_sup)]
  exact hgt.le.trans hle_sup

/-! ## Instantiation of Proposition 6.2 for `typicalPointCDF` -/

/-- Joint continuity of `typicalPointCDF` on `ℝ × ((0, ∞) × (0, ∞))`. -/
theorem continuousOn_typicalPointCDF_prod :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ typicalPointCDF p.2.1 p.2.2 p.1)
      (univ ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
  refine ContinuousOn.congr ?_ (fun p hp ↦ by
    rw [typicalPointCDF_eq_one_sub, typicalPointSurvival_of_ne_zero (ne_of_gt hp.2.2)])
  have hc_t : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ p.1) (univ ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
    continuous_fst.continuousOn
  have hc_l : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) (univ ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hc_m : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) (univ ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
    (continuous_snd.comp continuous_snd).continuousOn
  refine continuousOn_const.sub (Real.continuous_exp.comp_continuousOn ?_)
  refine (((continuousOn_const.mul hc_m).mul hc_t).sub ((continuousOn_const.mul hc_l).mul hc_t)).add
    (ContinuousOn.mul
      ((continuousOn_const.mul hc_l).div hc_m (fun _ hp ↦ ne_of_gt hp.2.2))
      (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hc_m).mul hc_t))))

/-- On compact `K ⊆ (0, ∞) × (0, ∞)` and `[0, τ]`, `typicalPointCDF η.1 η.2 t` is continuous
in `η` uniformly over `t ∈ [0, τ]`. -/
theorem typicalPointCDF_uniformlyContinuousOn_compact {K : Set (ℝ × ℝ)} {τ : ℝ}
    (hK : IsCompact K) (hK_pos : K ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :
    ∀ η ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ η' ∈ K, dist η' η < δ →
      ∀ t ∈ Icc 0 τ, |typicalPointCDF η'.1 η'.2 t - typicalPointCDF η.1 η.2 t| < ε := by
  have hunif : UniformContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ typicalPointCDF p.2.1 p.2.2 p.1)
      (Icc (0 : ℝ) τ ×ˢ K) :=
    (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
      (continuousOn_typicalPointCDF_prod.mono (Set.prod_mono (Set.subset_univ _) hK_pos))
  rw [Metric.uniformContinuousOn_iff] at hunif
  intro η hη ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
  refine ⟨δ, hδ_pos, fun η' hη' hdist t ht ↦ ?_⟩
  have hprod : dist (t, η') (t, η) < δ := by
    rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  simpa [Real.dist_eq] using hδ (t, η') ⟨ht, hη'⟩ (t, η) ⟨ht, hη⟩ hprod

/-- Continuity of `typicalPointCDF lam mu` in `t`. -/
private theorem continuous_typicalPointCDF (lam mu : ℝ) :
    Continuous (typicalPointCDF lam mu) := by
  have heq : typicalPointCDF lam mu = fun t ↦ 1 - typicalPointSurvival lam mu t :=
    funext fun t ↦ typicalPointCDF_eq_one_sub lam mu t
  rw [heq]
  exact continuous_const.sub (continuous_typicalPointSurvival lam mu)

/-- With continuous positive weight `w` on `[0, τ]` ($\tau > 0$), the population contrast for
`typicalPointCDF` is strictly positive for `η ≠ η₀` in `(0, ∞) × (0, ∞)`. -/
theorem populationContrast_typicalPointCDF_pos {w : ℝ → ℝ} {τ : ℝ} {η₀ η : ℝ × ℝ}
    (hτ : 0 < τ) (hη₀ : η₀ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    (hη : η ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (hne : η ≠ η₀)
    (hw_cont : ContinuousOn w (Icc 0 τ)) (hw_pos : ∀ t ∈ Icc 0 τ, 0 < w t) :
    0 < populationContrast (fun t p ↦ typicalPointCDF p.1 p.2 t) w τ η₀ η := by
  have hnot_eq : ¬ ∀ t ∈ Icc 0 τ,
      typicalPointCDF η₀.1 η₀.2 t = typicalPointCDF η.1 η.2 t := fun hall ↦ by
    have ⟨h1, h2⟩ := typicalPointCDF_identifiable_on_Icc hη₀.2 hη.2 hτ hall
    exact hne (Prod.ext h1.symm h2.symm)
  push Not at hnot_eq
  obtain ⟨t₀, ht₀, hne_t₀⟩ := hnot_eq
  have hg_cont : ContinuousOn
      (fun t ↦ (typicalPointCDF η₀.1 η₀.2 t - typicalPointCDF η.1 η.2 t) ^ 2 * w t) (Icc 0 τ) :=
    ((((continuous_typicalPointCDF η₀.1 η₀.2).sub
      (continuous_typicalPointCDF η.1 η.2)).pow 2).continuousOn).mul hw_cont
  exact intervalIntegral.integral_pos hτ hg_cont
    (fun t ht ↦ mul_nonneg (sq_nonneg _) (hw_pos t ⟨ht.1.le, ht.2⟩).le)
    ⟨t₀, ht₀, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_t₀)) (hw_pos t₀ ht₀)⟩

/-- Specialization of **Proposition 6.2** (`prop:consistency`) to `typicalPointCDF` on compact
`K ⊆ (0, ∞) × (0, ∞)` and `[0, τ]` ($\tau > 0$) with continuous positive weight `w`. -/
theorem proposition6_2_typicalPoint_consistency {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {K : Set (ℝ × ℝ)} {τ : ℝ} {η₀ : ℝ × ℝ} {w : ℝ → ℝ}
    {F_hat : ℕ → Ω → ℝ → ℝ} {η_hat : ℕ → Ω → ℝ × ℝ}
    (hK : IsCompact K) (hK_pos : K ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    (hη₀ : η₀ ∈ K) (hτ : 0 < τ)
    (hw_cont : ContinuousOn w (Icc 0 τ)) (hw_pos : ∀ t ∈ Icc 0 τ, 0 < w t)
    (hF_hat_meas : ∀ n ω, AEStronglyMeasurable (F_hat n ω) (volume.restrict (Ioc 0 τ)))
    (hsup_conv : ∀ γ > 0,
      Tendsto (fun n ↦
        P {ω | ∃ t ∈ Icc 0 τ, γ < |F_hat n ω t - typicalPointCDF η₀.1 η₀.2 t|})
        atTop (𝓝 0))
    (hη_mem : ∀ n ω, η_hat n ω ∈ K)
    (hη_min : ∀ n ω, ∀ η ∈ K,
      contrastObjective (F_hat n ω) (fun t p ↦ typicalPointCDF p.1 p.2 t) w τ (η_hat n ω) ≤
        contrastObjective (F_hat n ω) (fun t p ↦ typicalPointCDF p.1 p.2 t) w τ η) :
    TendstoInMeasure P η_hat atTop (fun _ ↦ η₀) :=
  proposition6_2_minimumContrast_consistency (F := fun t p ↦ typicalPointCDF p.1 p.2 t)
    hK hη₀ hτ.le (fun t ht ↦ (hw_pos t ht).le) (hw_cont.intervalIntegrable_of_Icc hτ.le)
    (fun η _ ↦ (continuous_typicalPointCDF η.1 η.2).aestronglyMeasurable)
    (fun η hη ↦ ⟨1, fun t ht ↦ by
      have hmem := hK_pos hη
      rw [abs_of_nonneg (typicalPointCDF_nonneg hmem.1.le hmem.2.le ht.1)]
      exact (typicalPointCDF_lt_one η.1 η.2 t).le⟩)
    (typicalPointCDF_uniformlyContinuousOn_compact (τ := τ) hK hK_pos) hF_hat_meas
    (fun η hη hne ↦ by
      rw [populationContrast_self]
      exact populationContrast_typicalPointCDF_pos hτ (hK_pos hη₀) (hK_pos hη) hne hw_cont hw_pos)
    hsup_conv hη_mem hη_min

/-- Non-vacuity witness for `proposition6_2_typicalPoint_consistency` on a nontrivial probability
space (`Bool` with uniform measure), compact box $K = [1/2, 2]^2$, and varying curves `F_hat`. -/
theorem exists_typicalPoint_minimumContrast_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (K : Set (ℝ × ℝ)) (η₀ : ℝ × ℝ) (τ : ℝ) (w : ℝ → ℝ)
      (F_hat : ℕ → Ω → ℝ → ℝ) (η_hat : ℕ → Ω → ℝ × ℝ),
      Nontrivial Ω ∧ IsCompact K ∧ K ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧ η₀ ∈ K ∧ 0 < τ ∧
      ContinuousOn w (Icc 0 τ) ∧ (∀ t ∈ Icc 0 τ, 0 < w t) ∧ (∀ n ω, η_hat n ω ∈ K) ∧
      (∀ n ω, ∀ η ∈ K,
        contrastObjective (F_hat n ω) (fun t p ↦ typicalPointCDF p.1 p.2 t) w τ (η_hat n ω) ≤
          contrastObjective (F_hat n ω) (fun t p ↦ typicalPointCDF p.1 p.2 t) w τ η) ∧
      TendstoInMeasure P η_hat atTop (fun _ ↦ η₀) := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]⟩
  let K : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) 2 ×ˢ Icc (1 / 2 : ℝ) 2
  let η₀ : ℝ × ℝ := (1, 1)
  let η_hat : ℕ → Bool → ℝ × ℝ := fun n b ↦
    (1 + (if b then (1 : ℝ) else -1) / (2 * (n : ℝ) + 4), 1)
  let F_hat : ℕ → Bool → ℝ → ℝ := fun n b t ↦ typicalPointCDF (η_hat n b).1 (η_hat n b).2 t
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_pos : K ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun ⟨_, _⟩ ⟨⟨ha, _⟩, ⟨hb, _⟩⟩ ↦
    ⟨lt_of_lt_of_le (by norm_num) ha, lt_of_lt_of_le (by norm_num) hb⟩
  have hη₀ : η₀ ∈ K := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hη_mem : ∀ n b, η_hat n b ∈ K := fun n b ↦ by
    have hfrac : (1 : ℝ) / (2 * (n : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hfrac_pos : 0 ≤ (1 : ℝ) / (2 * (n : ℝ) + 4) := by positivity
    have hneg : (-1 : ℝ) / (2 * (n : ℝ) + 4) = -(1 / (2 * (n : ℝ) + 4)) := by ring
    refine ⟨?_, ⟨by norm_num, by norm_num⟩⟩
    cases b <;> dsimp [η_hat] <;> constructor <;> linarith
  have hmin : ∀ n b, ∀ η ∈ K,
      contrastObjective (F_hat n b) (fun t p ↦ typicalPointCDF p.1 p.2 t) (fun _ ↦ 1) 1
          (η_hat n b) ≤
        contrastObjective (F_hat n b) (fun t p ↦ typicalPointCDF p.1 p.2 t) (fun _ ↦ 1) 1 η := by
    intro n b η _
    have h0 : contrastObjective (F_hat n b) (fun t p ↦ typicalPointCDF p.1 p.2 t) (fun _ ↦ 1) 1
        (η_hat n b) = 0 := by simp [contrastObjective, F_hat]
    rw [h0]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hsup : ∀ γ > 0,
      Tendsto (fun n ↦
        P {b | ∃ t ∈ Icc (0 : ℝ) 1, γ < |F_hat n b t - typicalPointCDF η₀.1 η₀.2 t|})
        atTop (𝓝 0) := by
    intro γ hγ
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      typicalPointCDF_uniformlyContinuousOn_compact (τ := 1) hK hK_pos η₀ hη₀ γ hγ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hempty :
        {b : Bool | ∃ t ∈ Icc (0 : ℝ) 1, γ < |F_hat n b t - typicalPointCDF η₀.1 η₀.2 t|} = ∅ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, ht, hgt⟩
      have hdist : dist (η_hat n b) η₀ < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          show (η_hat n b).1 - η₀.1 = (if b then (1 : ℝ) else -1) / (2 * (n : ℝ) + 4) by
            dsimp [η_hat, η₀]; ring,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 4),
          show |(if b then (1 : ℝ) else (-1 : ℝ))| = 1 by cases b <;> norm_num]
        have hn_ge : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have h1 : 1 < δ * (2 * (n : ℝ) + 4) := by
          have := (div_lt_iff₀ hδ_pos).mp (by linarith : 1 / δ < 2 * (n : ℝ) + 4); linarith
        exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
      linarith [hδ (η_hat n b) (hη_mem n b) hdist t ht]
    change
      P {b : Bool | ∃ t ∈ Icc (0 : ℝ) 1, γ < |F_hat n b t - typicalPointCDF η₀.1 η₀.2 t|} = 0
    rw [hempty, measure_empty]
  exact ⟨Bool, inferInstance, P, hP, K, η₀, 1, fun _ ↦ 1, F_hat, η_hat, inferInstance,
    hK, hK_pos, hη₀, one_pos, continuousOn_const, fun _ _ ↦ one_pos, hη_mem, hmin,
    proposition6_2_typicalPoint_consistency hK hK_pos hη₀ one_pos continuousOn_const
      (fun _ _ ↦ one_pos)
      (fun n b ↦ (continuous_typicalPointCDF (η_hat n b).1 (η_hat n b).2).aestronglyMeasurable)
      hsup hη_mem hmin⟩

/-! ## Direct Observed-Network Estimators (eq. `eq:direct-estimators`) -/

/-- Direct line-intensity estimator $\widehat\lambda_{\mathrm{len}} = L_W / (\pi |W|)$
(`arXiv:2411.16441v3`, eq. `eq:direct-estimators`). -/
noncomputable def directLineIntensityEstimator (L_W areaW : ℝ) : ℝ :=
  L_W / (π * areaW)

/-- Direct along-line point-intensity estimator $\widehat\mu_{\mathrm{line}} = N_W / L_W$
(`arXiv:2411.16441v3`, eq. `eq:direct-estimators`). -/
noncomputable def directPointIntensityEstimator (N_W L_W : ℝ) : ℝ :=
  N_W / L_W

/-- Total observed centerline length $L_W(\Phi_L)$ inside a measurable planar window $W$. -/
noncomputable def totalChordLength (W : Set (EuclideanSpace ℝ (Fin 2)))
    (μ_L : Measure (ℝ × ℝ)) : ℝ :=
  (∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN W p.1 p.2 ∂μ_L).toReal

/-- **Unbiasedness of $\widehat\lambda_{\mathrm{len}}$** (`arXiv:2411.16441v3`, eq.
`eq:direct-estimators`, from `integral_totalChordLength_def1PLP` / `eq:line-length-density`):
for any measurable window $W$ with $0 < |W| < \infty$, $\mathbb{E}[\widehat\lambda_{\mathrm{len}}]
= \lambda$. -/
theorem directLineIntensityEstimator_unbiased {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W)
    (hW_fin : volume W ≠ ∞) (hW_pos : 0 < volume.real W) :
    ∫ ω, directLineIntensityEstimator (totalChordLength W (Φ_L ω)) (volume.real W) ∂P = lam := by
  simp only [directLineIntensityEstimator, totalChordLength]
  rw [integral_div, integral_totalChordLength_def1PLP h hW hW_fin]
  have hden : π * volume.real W ≠ 0 := mul_ne_zero pi_ne_zero hW_pos.ne'
  field_simp [hden]

/-- **Expected PLCP point count on an observed network** (`arXiv:2411.16441v3`, eq.
`eq:direct-estimators`): $\mathbb{E}[N_W] = \mu\,\mathbb{E}[L_W]$ for any measurable finite-area
window $W$. -/
theorem integral_plcp_pointCount_eq_mu_mul_totalChordLength {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam mu : ℝ}
    (hPLP : IsPlanarPoissonLineProcess P Φ_L lam)
    (hDP : IsDirectedPoisson P Φ Φ_L (plcpDirectedMeasure mu))
    (hmu : 0 ≤ mu)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W) (hW_fin : volume W ≠ ∞) :
    ∫ ω, (Φ ω W).toReal ∂P = mu * ∫ ω, totalChordLength W (Φ_L ω) ∂P := by
  have hL_lt : ∫⁻ ω, (∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN W p.1 p.2 ∂Φ_L ω) ∂P < ∞ := by
    rw [lintegral_totalChordLength_def1PLP hPLP hW]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_fin.lt_top
  have hL_ae_lt := ae_lt_top
    ((Measure.measurable_lintegral (Geometry.measurable_planarChordLengthENN hW)).comp
      hPLP.measurable) hL_lt.ne
  have hΛ_ae_lt : ∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω) W < ∞ := by
    filter_upwards [hL_ae_lt] with ω hω
    rw [plcpDirectedMeasure_apply mu (Φ_L ω) hW]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω
  rw [hDP.isCoxProcess.integral_toReal_apply hW hΛ_ae_lt]
  dsimp only [Function.comp_apply]
  have hfun : (fun ω ↦ (plcpDirectedMeasure mu (Φ_L ω) W).toReal) =
      fun ω ↦ mu * totalChordLength W (Φ_L ω) := by
    ext ω
    rw [plcpDirectedMeasure_apply mu (Φ_L ω) hW, ENNReal.toReal_mul, ENNReal.toReal_ofReal hmu,
      totalChordLength]
  rw [hfun, integral_const_mul]

/-- Ratio of expected point count to expected centerline length equals $\mu$ when $\lambda > 0$
and $0 < |W| < \infty$ (`arXiv:2411.16441v3`, eq. `eq:direct-estimators`). -/
theorem directPointIntensityEstimator_ratio_of_expectations {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam mu : ℝ}
    (hPLP : IsPlanarPoissonLineProcess P Φ_L lam)
    (hDP : IsDirectedPoisson P Φ Φ_L (plcpDirectedMeasure mu))
    (hlam : 0 < lam) (hmu : 0 ≤ mu)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W)
    (hW_fin : volume W ≠ ∞) (hW_pos : 0 < volume.real W) :
    directPointIntensityEstimator (∫ ω, (Φ ω W).toReal ∂P)
        (∫ ω, totalChordLength W (Φ_L ω) ∂P) = mu := by
  rw [directPointIntensityEstimator,
    integral_plcp_pointCount_eq_mu_mul_totalChordLength hPLP hDP hmu hW hW_fin]
  have hL_eq : ∫ ω, totalChordLength W (Φ_L ω) ∂P = π * lam * volume.real W :=
    integral_totalChordLength_def1PLP hPLP hW hW_fin
  exact mul_div_cancel_right₀ mu
    (hL_eq ▸ mul_ne_zero (mul_ne_zero pi_ne_zero hlam.ne') hW_pos.ne')

end Papers.arxiv_2411_16441
