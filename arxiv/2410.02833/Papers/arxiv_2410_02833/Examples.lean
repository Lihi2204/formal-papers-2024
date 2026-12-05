module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Asymmetry of the Relative Entropy in the Regularization of
   Empirical Risk Minimization", arXiv:2410.02833, https://arxiv.org/abs/2410.02833. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02833.ExpectedRisk
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Support

/-!
# Worked Examples and Continuous Non-Integrable Risk Witness

This module formalizes Appendix T of Daunas, Esnaola, Perlaza, and Poor (2024), together with a
continuous non-integrable risk witness on the Gamma reference measure (see
`Papers.«arxiv-2410.02833».MnistSimulation` for Section VII.C and Appendix U):

- **Example 1** (`\label{AppExamplesEx1T2}`): Gamma$(3, 2)$ reference measure
  `MeasureTheory.ex1RefMeasure` and quadratic risk `MeasureTheory.ex1Risk` ($\theta^2$) from the
  single sample $(1, 0)$, proving $\delta^\star_{Q,\mathbf{z}} = 0$, finite boundary reciprocal
  integral $2$, $\lambda^\star_{Q,\mathbf{z}} = 1/2$, closed regularization domain
  $\mathcal{A}_{Q,\mathbf{z}} = [1/2, \infty)$, boundary shift $\bar{K}_{Q,\mathbf{z}}(1/2) = 0$
  (counterexample to Corollary 4's unguarded strict-positivity claim), and boundary Type-II
  optimality.
- **Example 2** (`\label{AppExamplesEx2T2}`): Same Gamma$(3, 2)$ reference measure with shifted
  risk `MeasureTheory.ex2Risk` ($(\theta - 1)^2$) from sample $(1, 1)$, proving the exact
  integration-by-parts formula on $[a, b] \subset (-\infty, 1)$, divergence of the boundary
  reciprocal integral to $\infty$, $\lambda^\star_{Q,\mathbf{z}} = 0$, open domains
  $\mathcal{C}_{Q,\mathbf{z}} = \mathcal{A}_{Q,\mathbf{z}} = (0, \infty)$, and strict positivity
  $0 < \bar{K}_{Q,\mathbf{z}}(\lambda)$.
- **Example 3** (`\label{AppExamplesEx3T2}`): Two-level empirical risk `MeasureTheory.ex3Risk`
  taking values $0$ on a measurable set $B$ with $Q(B) \neq 0$ and $c > 0$ on $B^c$, proving
  $\lambda^\star_{Q,\mathbf{z}} = 0$, $\mathcal{A}_{Q,\mathbf{z}} = (0, \infty)$, exact closed-form
  normalization `MeasureTheory.ex3NormFun`, Radon–Nikodym density, global Type-II optimality, and
  a concrete `Bool` witness.
- **Continuous non-integrable risk witness**: On `MeasureTheory.ex1RefMeasure`, the risk
  `MeasureTheory.continuousWitnessRisk` ($\exp(3\theta)$) fails `Integrable` against $Q$ (giving
  an explicit Erratum 5 witness where
  $R_{\mathbf{z}}(Q) = 0 < R_{\mathbf{z}}(\bar{P}^{(Q)}_{z,\lambda})$), yet `type2Optimal` remains
  well-defined, integrable, optimal, and satisfies
  $R_{\mathbf{z}}(\bar{P}^{(Q)}_{z,\lambda}) = \lambda - \bar{K}_{Q,\mathbf{z}}(\lambda)$.

## Main declarations

- `Papers.arxiv_2410_02833.ex1RefMeasure`, `Papers.arxiv_2410_02833.ex1Risk`,
  `Papers.arxiv_2410_02833.deltaStar_ex1RefMeasure`,
  `Papers.arxiv_2410_02833.ex1BoundaryIntegral_eq`,
  `Papers.arxiv_2410_02833.ex1InvBoundaryLIntegral_eq`,
  `Papers.arxiv_2410_02833.ex1LambdaStar_eq`, `Papers.arxiv_2410_02833.ex1Type2BetaSet_eq`,
  `Papers.arxiv_2410_02833.ex1Type2LambdaSet_eq`, `Papers.arxiv_2410_02833.ex1NormFun_half`,
  `Papers.arxiv_2410_02833.ex1Optimal_isType2Minimizer`,
  `Papers.arxiv_2410_02833.ex1Optimal_toReal_rnDeriv_half`:
  Example 1 definitions and exact boundary results.
- `Papers.arxiv_2410_02833.ex2Risk`, `Papers.arxiv_2410_02833.deltaStar_ex2Risk`,
  `Papers.arxiv_2410_02833.ex2_integral_Icc_eq`,
  `Papers.arxiv_2410_02833.ex2InvBoundaryLIntegral_eq_top`,
  `Papers.arxiv_2410_02833.ex2LambdaStar_eq`, `Papers.arxiv_2410_02833.ex2Type2BetaSet_eq`,
  `Papers.arxiv_2410_02833.ex2Type2LambdaSet_eq`, `Papers.arxiv_2410_02833.ex2NormFun_pos`,
  `Papers.arxiv_2410_02833.ex2Optimal_isType2Minimizer`: Example 2.
- `Papers.arxiv_2410_02833.ex3Risk`, `Papers.arxiv_2410_02833.ex3NormFun`,
  `Papers.arxiv_2410_02833.deltaStar_ex3Risk`,
  `Papers.arxiv_2410_02833.ex3InvBoundaryLIntegral_eq_top`,
  `Papers.arxiv_2410_02833.ex3LambdaStar_eq`, `Papers.arxiv_2410_02833.ex3Type2BetaSet_eq`,
  `Papers.arxiv_2410_02833.ex3Type2LambdaSet_eq`, `Papers.arxiv_2410_02833.ex3NormFun_eq`,
  `Papers.arxiv_2410_02833.ex3NormFun_pos'`, `Papers.arxiv_2410_02833.ex3Optimal_toReal_rnDeriv`,
  `Papers.arxiv_2410_02833.ex3Optimal_isType2Minimizer`,
  `Papers.arxiv_2410_02833.ex3WitnessMeasure`, `Papers.arxiv_2410_02833.ex3Witness_satisfied`:
  Example 3 and concrete `Bool` witness.
- `Papers.arxiv_2410_02833.continuousWitnessRisk`,
  `Papers.arxiv_2410_02833.continuousWitness_not_integrable`,
  `Papers.arxiv_2410_02833.continuousWitness_deltaStar_eq`,
  `Papers.arxiv_2410_02833.continuousWitness_normFun_eq_zero`,
  `Papers.arxiv_2410_02833.continuousWitness_integrable_type2Optimal`,
  `Papers.arxiv_2410_02833.continuousWitness_expectedEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.continuousWitness_expectedEmpiricalRisk_self_lt_type2Optimal`,
  `Papers.arxiv_2410_02833.continuousWitness_isType2Minimizer`: continuous non-integrable risk
  witness.

## Source correspondence

- Appendix T, Example 1 (`\label{AppExamplesEx1T2}`): `Papers.arxiv_2410_02833.ex1RefMeasure`,
  `Papers.arxiv_2410_02833.ex1Risk`, `Papers.arxiv_2410_02833.deltaStar_ex1RefMeasure`,
  `Papers.arxiv_2410_02833.ex1LambdaStar_eq`, `Papers.arxiv_2410_02833.ex1Type2LambdaSet_eq`,
  `Papers.arxiv_2410_02833.ex1NormFun_half`.
- Appendix T, Example 2 (`\label{AppExamplesEx2T2}`): `Papers.arxiv_2410_02833.ex2Risk`,
  `Papers.arxiv_2410_02833.ex2_integral_Icc_eq`,
  `Papers.arxiv_2410_02833.ex2InvBoundaryLIntegral_eq_top`,
  `Papers.arxiv_2410_02833.ex2Type2LambdaSet_eq`.
- Appendix T, Example 3 (`\label{AppExamplesEx3T2}`): `Papers.arxiv_2410_02833.ex3Risk`,
  `Papers.arxiv_2410_02833.ex3NormFun`, `Papers.arxiv_2410_02833.ex3NormFun_eq`,
  `Papers.arxiv_2410_02833.ex3WitnessMeasure`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_02833

section Example1

/-- The Gamma$(3, 2)$ reference probability measure on `ℝ` from Appendix T, Examples 1 and 2,
having density $4\theta^2 \exp(-2\theta)$ on $[0, \infty)$ with respect to Lebesgue measure. -/
noncomputable def ex1RefMeasure : Measure ℝ :=
  ProbabilityTheory.gammaMeasure 3 2

/-- Defining formula for `MeasureTheory.ex1RefMeasure`. -/
theorem ex1RefMeasure_def : ex1RefMeasure = ProbabilityTheory.gammaMeasure 3 2 :=
  rfl

/-- `MeasureTheory.ex1RefMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEx1RefMeasure : IsProbabilityMeasure ex1RefMeasure := by
  rw [ex1RefMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

/-- Topological support of `MeasureTheory.ex1RefMeasure` is `[0, ∞)`. -/
@[simp]
theorem ex1RefMeasure_support : ex1RefMeasure.support = Set.Ici 0 := by
  rw [ex1RefMeasure_def]
  exact TauCeti.Probability.support_gammaMeasure (by norm_num) (by norm_num)

/-- Closed-form Radon-Nikodym derivative of `MeasureTheory.ex1RefMeasure` with respect to
Lebesgue measure on `ℝ`. -/
theorem ex1RefMeasure_rnDeriv :
    ex1RefMeasure.rnDeriv volume =ᵐ[volume]
      fun θ ↦ ENNReal.ofReal (if 0 ≤ θ then 4 * θ ^ 2 * Real.exp (-2 * θ) else 0) := by
  rw [ex1RefMeasure_def]
  filter_upwards [TauCeti.Probability.rnDeriv_gammaMeasure 3 2] with θ hθ
  rw [hθ, ProbabilityTheory.gammaPDF_eq]
  rcases le_or_gt 0 θ with h0 | hneg
  · rw [ite_eq_left h0, ite_eq_left h0]
    congr 1
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hpow : θ ^ ((3 : ℝ) - 1) = θ ^ 2 := by
      rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hG3, hpow]
    ring_nf
  · rw [ite_eq_right (not_le.mpr hneg), ite_eq_right (not_le.mpr hneg)]

/-- Empirical risk function in Appendix T, Example 1: induced by linear model `f θ x = x * θ`,
squared loss `ℓ y₁ y₂ = (y₁ - y₂)^2`, and single sample `z = ((1, 0))`. -/
noncomputable def ex1Risk (θ : ℝ) : ℝ :=
  empiricalRiskFn (fun θ x : ℝ ↦ x * θ) (fun y₁ y₂ : ℝ ↦ (y₁ - y₂) ^ 2)
    (fun _ : Fin 1 ↦ (1, 0)) θ

/-- Defining formula for `MeasureTheory.ex1Risk`. -/
theorem ex1Risk_def (θ : ℝ) :
    ex1Risk θ =
      empiricalRiskFn (fun θ x : ℝ ↦ x * θ) (fun y₁ y₂ : ℝ ↦ (y₁ - y₂) ^ 2)
        (fun _ : Fin 1 ↦ (1, 0)) θ :=
  rfl

/-- Closed-form evaluation `ex1Risk θ = θ ^ 2`. -/
@[simp]
theorem ex1Risk_eq (θ : ℝ) : ex1Risk θ = θ ^ 2 := by
  rw [ex1Risk_def, empiricalRiskFn_def]
  simp

/-- Nonnegativity of `MeasureTheory.ex1Risk`. -/
theorem ex1Risk_nonneg (θ : ℝ) : 0 ≤ ex1Risk θ := by
  rw [ex1Risk_eq]
  exact sq_nonneg θ

/-- Measurability of `MeasureTheory.ex1Risk`. -/
theorem measurable_ex1Risk : Measurable ex1Risk := by
  rw [funext ex1Risk_eq]
  exact measurable_id.pow_const 2

/-- Minimum essential empirical risk of `ex1Risk` under `ex1RefMeasure` is `0`. -/
theorem deltaStar_ex1RefMeasure : deltaStar ex1RefMeasure ex1Risk = 0 := by
  refine (deltaStar_eq_iff (ae_of_all _ ex1Risk_nonneg)).mpr
    ⟨le_rfl, ae_of_all _ ex1Risk_nonneg, fun ε hε ↦ ?_⟩
  have hsub : Set.Ioo (-Real.sqrt ε) (Real.sqrt ε) ⊆ sublevelRiskSet ex1Risk (0 + ε) := by
    intro θ hθ
    rw [mem_sublevelRiskSet_iff, zero_add, ex1Risk_eq]
    have habs : |θ| < Real.sqrt ε := abs_lt.mpr ⟨hθ.1, hθ.2⟩
    have hsq : θ ^ 2 < (Real.sqrt ε) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
    rw [Real.sq_sqrt hε.le] at hsq
    exact hsq.le
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (-Real.sqrt ε) (Real.sqrt ε) :=
    ⟨neg_lt_zero.mpr (Real.sqrt_pos.mpr hε), Real.sqrt_pos.mpr hε⟩
  have hsup0 : (0 : ℝ) ∈ ex1RefMeasure.support := by
    rw [ex1RefMeasure_support]
    exact Set.mem_Ici.mpr le_rfl
  have hpos : 0 < ex1RefMeasure (Set.Ioo (-Real.sqrt ε) (Real.sqrt ε)) :=
    (Measure.mem_support_iff_forall (0 : ℝ)).mp hsup0 _ (isOpen_Ioo.mem_nhds hmem0)
  exact fun h0 ↦ hpos.ne' (measure_mono_null hsub h0)

/-- The real boundary reciprocal integral
`∫ θ, (ex1Risk θ - deltaStar ex1RefMeasure ex1Risk)⁻¹ ∂ex1RefMeasure` equals `2` in Example 1. -/
theorem ex1BoundaryIntegral_eq :
    ∫ θ, (ex1Risk θ - deltaStar ex1RefMeasure ex1Risk)⁻¹ ∂ex1RefMeasure = 2 := by
  simp_rw [ex1Risk_eq, deltaStar_ex1RefMeasure, sub_zero, ex1RefMeasure_def]
  have h := TauCeti.Probability.integral_inv_pow_gammaMeasure (a := (3 : ℝ)) (r := (2 : ℝ))
    (by norm_num) 2 (by norm_num)
  have hG1 : Real.Gamma ((3 : ℝ) - ((2 : ℕ) : ℝ)) = 1 := by
    norm_num [Real.Gamma_one]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [h, hG1, hG3]
  norm_num

/-- Extended boundary reciprocal integral `invBoundaryLIntegral ex1RefMeasure ex1Risk = 2`. -/
theorem ex1InvBoundaryLIntegral_eq :
    invBoundaryLIntegral ex1RefMeasure ex1Risk = 2 := by
  have hint : Integrable (fun θ ↦ (ex1Risk θ - deltaStar ex1RefMeasure ex1Risk)⁻¹)
      ex1RefMeasure := by
    simp_rw [ex1Risk_eq, deltaStar_ex1RefMeasure, sub_zero, ex1RefMeasure_def]
    exact (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff (a := (3 : ℝ)) (r := (2 : ℝ))
      (by norm_num) (by norm_num) 2).mpr (by norm_num)
  have hpos : ∀ᵐ θ ∂ex1RefMeasure, 0 < ex1Risk θ - deltaStar ex1RefMeasure ex1Risk := by
    rw [deltaStar_ex1RefMeasure, ex1RefMeasure_def]
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
    rw [ex1Risk_eq, sub_zero]
    exact sq_pos_of_pos hθ
  have hcongr :
      (fun θ ↦ (ENNReal.ofReal (ex1Risk θ - deltaStar ex1RefMeasure ex1Risk))⁻¹) =ᵐ[ex1RefMeasure]
        fun θ ↦ ENNReal.ofReal (ex1Risk θ - deltaStar ex1RefMeasure ex1Risk)⁻¹ := by
    filter_upwards [hpos] with θ hθ
    exact (ENNReal.ofReal_inv_of_pos hθ).symm
  rw [invBoundaryLIntegral_def, lintegral_congr_ae hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint (hpos.mono fun _ h ↦ inv_nonneg.mpr h.le),
    ex1BoundaryIntegral_eq]
  norm_num

/-- Finiteness of `invBoundaryLIntegral ex1RefMeasure ex1Risk`. -/
theorem ex1InvBoundaryLIntegral_lt_top :
    invBoundaryLIntegral ex1RefMeasure ex1Risk < ⊤ := by
  rw [ex1InvBoundaryLIntegral_eq]
  exact ENNReal.coe_lt_top

/-- Threshold regularization parameter `lambdaStar ex1RefMeasure ex1Risk = 1 / 2`. -/
theorem ex1LambdaStar_eq : lambdaStar ex1RefMeasure ex1Risk = 1 / 2 := by
  rw [lambdaStar_eq_normFunInv_of_lt_top measurable_ex1Risk.aemeasurable
    (ae_of_all _ ex1Risk_nonneg) ex1InvBoundaryLIntegral_lt_top,
    deltaStar_ex1RefMeasure, neg_zero, normFunInv_def]
  have hzero : (fun θ ↦ (0 + ex1Risk θ)⁻¹) =
      fun θ ↦ (ex1Risk θ - deltaStar ex1RefMeasure ex1Risk)⁻¹ := by
    ext θ
    rw [zero_add, deltaStar_ex1RefMeasure, sub_zero]
  rw [hzero, ex1BoundaryIntegral_eq]
  norm_num

/-- Exact shift domain `type2BetaSet ex1RefMeasure ex1Risk = Set.Ici 0`. -/
theorem ex1Type2BetaSet_eq : type2BetaSet ex1RefMeasure ex1Risk = Set.Ici 0 := by
  rw [type2BetaSet_eq_Ici_of_lt_top measurable_ex1Risk.aemeasurable
    (ae_of_all _ ex1Risk_nonneg) ex1InvBoundaryLIntegral_lt_top,
    deltaStar_ex1RefMeasure, neg_zero]

/-- Exact regularization domain `type2LambdaSet ex1RefMeasure ex1Risk = Set.Ici (1 / 2)`. -/
theorem ex1Type2LambdaSet_eq : type2LambdaSet ex1RefMeasure ex1Risk = Set.Ici (1 / 2) := by
  rw [type2LambdaSet_eq_Ici_of_lt_top measurable_ex1Risk.aemeasurable
    (ae_of_all _ ex1Risk_nonneg) ex1InvBoundaryLIntegral_lt_top,
    ex1LambdaStar_eq]

/-- At the boundary `lam = 1 / 2`, `normFun ex1RefMeasure ex1Risk (1 / 2) = 0` (explicit
counterexample to unguarded strict positivity at the boundary when the reciprocal risk is
integrable). -/
theorem ex1NormFun_half : normFun ex1RefMeasure ex1Risk (1 / 2) = 0 := by
  rw [← ex1LambdaStar_eq,
    normFun_lambdaStar_of_lt_top measurable_ex1Risk.aemeasurable (ae_of_all _ ex1Risk_nonneg)
      ex1InvBoundaryLIntegral_lt_top,
    deltaStar_ex1RefMeasure, neg_zero]

/-- For every `lam ≥ 1 / 2`, `type2Optimal ex1RefMeasure ex1Risk lam` is the unique global
Type-II ERM-RER minimizer over `triangleDownSet ex1RefMeasure`. -/
theorem ex1Optimal_isType2Minimizer {lam : ℝ} (hlam : 1 / 2 ≤ lam) :
    IsType2Minimizer ex1RefMeasure ex1Risk lam (type2Optimal ex1RefMeasure ex1Risk lam) := by
  have hmem : lam ∈ type2LambdaSet ex1RefMeasure ex1Risk := by
    rw [ex1Type2LambdaSet_eq]
    exact Set.mem_Ici.mpr hlam
  have hnn : ∀ θ, 0 ≤ normFun ex1RefMeasure ex1Risk lam + ex1Risk θ := fun θ ↦
    add_nonneg (normFun_nonneg_of_deltaStar_eq_zero deltaStar_ex1RefMeasure hmem)
      (ex1Risk_nonneg θ)
  exact isType2Minimizer_type2Optimal measurable_ex1Risk ex1Risk_nonneg hmem hnn

/-- Closed-form Radon-Nikodym derivative of the boundary optimal measure
`type2Optimal ex1RefMeasure ex1Risk (1 / 2)` with respect to `ex1RefMeasure`. -/
theorem ex1Optimal_toReal_rnDeriv_half :
    (fun θ ↦ ((type2Optimal ex1RefMeasure ex1Risk (1 / 2)).rnDeriv ex1RefMeasure θ).toReal) =ᵐ[
      ex1RefMeasure] fun θ ↦ (1 / 2 : ℝ) / θ ^ 2 := by
  have hmem : (1 / 2 : ℝ) ∈ type2LambdaSet ex1RefMeasure ex1Risk := by
    rw [ex1Type2LambdaSet_eq]
    exact Set.mem_Ici.mpr le_rfl
  filter_upwards [toReal_rnDeriv_type2Optimal hmem] with θ hθ
  rw [hθ, ex1NormFun_half, zero_add, ex1Risk_eq]

end Example1

section Example2

/-- Empirical risk function in Appendix T, Example 2: induced by linear model `f θ x = x * θ`,
squared loss `ℓ y₁ y₂ = (y₁ - y₂)^2`, and single sample `z = ((1, 1))`. -/
noncomputable def ex2Risk (θ : ℝ) : ℝ :=
  empiricalRiskFn (fun θ x : ℝ ↦ x * θ) (fun y₁ y₂ : ℝ ↦ (y₁ - y₂) ^ 2)
    (fun _ : Fin 1 ↦ (1, 1)) θ

/-- Defining formula for `MeasureTheory.ex2Risk`. -/
theorem ex2Risk_def (θ : ℝ) :
    ex2Risk θ =
      empiricalRiskFn (fun θ x : ℝ ↦ x * θ) (fun y₁ y₂ : ℝ ↦ (y₁ - y₂) ^ 2)
        (fun _ : Fin 1 ↦ (1, 1)) θ :=
  rfl

/-- Closed-form evaluation `ex2Risk θ = (θ - 1) ^ 2`. -/
@[simp]
theorem ex2Risk_eq (θ : ℝ) : ex2Risk θ = (θ - 1) ^ 2 := by
  rw [ex2Risk_def, empiricalRiskFn_def]
  simp

/-- Nonnegativity of `MeasureTheory.ex2Risk`. -/
theorem ex2Risk_nonneg (θ : ℝ) : 0 ≤ ex2Risk θ := by
  rw [ex2Risk_eq]
  exact sq_nonneg _

/-- Measurability of `MeasureTheory.ex2Risk`. -/
theorem measurable_ex2Risk : Measurable ex2Risk := by
  rw [funext ex2Risk_eq]
  exact (measurable_id.sub_const 1).pow_const 2

/-- Minimum essential empirical risk of `ex2Risk` under `ex1RefMeasure` is `0`. -/
theorem deltaStar_ex2Risk : deltaStar ex1RefMeasure ex2Risk = 0 := by
  refine (deltaStar_eq_iff (ae_of_all _ ex2Risk_nonneg)).mpr
    ⟨le_rfl, ae_of_all _ ex2Risk_nonneg, fun ε hε ↦ ?_⟩
  have hsub : Set.Ioo (1 - Real.sqrt ε) (1 + Real.sqrt ε) ⊆ sublevelRiskSet ex2Risk (0 + ε) := by
    intro θ hθ
    rw [mem_sublevelRiskSet_iff, zero_add, ex2Risk_eq]
    have habs : |θ - 1| < Real.sqrt ε := abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hsq : (θ - 1) ^ 2 < (Real.sqrt ε) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
    rw [Real.sq_sqrt hε.le] at hsq
    exact hsq.le
  have hmem1 : (1 : ℝ) ∈ Set.Ioo (1 - Real.sqrt ε) (1 + Real.sqrt ε) :=
    ⟨by linarith [Real.sqrt_pos.mpr hε], by linarith [Real.sqrt_pos.mpr hε]⟩
  have hsup1 : (1 : ℝ) ∈ ex1RefMeasure.support := by
    rw [ex1RefMeasure_support]
    exact Set.mem_Ici.mpr zero_le_one
  have hpos : 0 < ex1RefMeasure (Set.Ioo (1 - Real.sqrt ε) (1 + Real.sqrt ε)) :=
    (Measure.mem_support_iff_forall (1 : ℝ)).mp hsup1 _ (isOpen_Ioo.mem_nhds hmem1)
  exact fun h0 ↦ hpos.ne' (measure_mono_null hsub h0)

private lemma ex2_hasDerivAt {θ : ℝ} (hθ : θ ≠ 1) :
    HasDerivAt (fun t ↦ 2 * (t + 1) * Real.exp (-2 * t) / (1 - t))
      (4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (t + 1)) 2 θ := by
    simpa using ((hasDerivAt_id θ).add_const 1).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * θ)) θ := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (-2 : ℝ) * t) (-2) θ := by
      simpa using (hasDerivAt_id θ).const_mul (-2 : ℝ)
    simpa [mul_comm] using hmul.exp
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (t + 1) * Real.exp (-2 * t))
      (2 * Real.exp (-2 * θ) + 2 * (θ + 1) * (-2 * Real.exp (-2 * θ))) θ := h1.mul h2
  have hden : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) θ := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id θ).neg.const_add (1 : ℝ))
  have hne : (1 : ℝ) - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  have hq := hnum.div hden hne
  convert hq using 1
  field_simp [hne, sub_ne_zero.mpr hθ]
  ring

/-- Exact integration-by-parts formula on any closed subinterval `[a, b] ⊆ (-∞, 1)` for
Example 2's boundary integrand `(4 * θ^2 * exp (-2θ)) / (θ - 1)^2` (`\label{EqEx2dIntByParts}`). -/
theorem ex2_integral_Icc_eq {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    ∫ θ in a..b, 4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2 =
      2 * (b + 1) * Real.exp (-2 * b) / (1 - b) - 2 * (a + 1) * Real.exp (-2 * a) / (1 - a) := by
  have hderiv : ∀ θ ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ 2 * (t + 1) * Real.exp (-2 * t) / (1 - t))
        (4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hab] at hθ
    exact ex2_hasDerivAt (lt_of_le_of_lt hθ.2 hb).ne
  have hcont : ContinuousOn (fun θ ↦ 4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2)
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ ?_
    exact pow_ne_zero 2 (sub_ne_zero.mpr (lt_of_le_of_lt hθ.2 hb).ne)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Divergence of `invBoundaryLIntegral ex1RefMeasure ex2Risk` to `⊤` in Example 2. -/
theorem ex2InvBoundaryLIntegral_eq_top :
    invBoundaryLIntegral ex1RefMeasure ex2Risk = ⊤ := by
  by_contra hne
  let M : ℝ := (invBoundaryLIntegral ex1RefMeasure ex2Risk).toReal + 1
  have hM : invBoundaryLIntegral ex1RefMeasure ex2Risk < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have htend : Tendsto (fun c : ℝ ↦ 2 * (c + 1) * Real.exp (-2 * c) / (1 - c) - 2)
      (𝓝[<] 1) atTop := by
    have hnum : Tendsto (fun c : ℝ ↦ 2 * (c + 1) * Real.exp (-2 * c))
        (𝓝[<] 1) (𝓝 (4 * Real.exp (-2))) := by
      have hcont : Continuous (fun c : ℝ ↦ 2 * (c + 1) * Real.exp (-2 * c)) := by fun_prop
      convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
      norm_num
    have hden : Tendsto (fun c : ℝ ↦ (1 : ℝ) - c) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun c : ℝ ↦ (1 : ℝ) - c) := by fun_prop
        simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with c hc
        exact sub_pos.mpr hc
    have hpos : 0 < 4 * Real.exp (-2) := by positivity
    have hmul := hnum.pos_mul_atTop hpos (tendsto_inv_nhdsGT_zero.comp hden)
    have hdiv : Tendsto (fun c : ℝ ↦ 2 * (c + 1) * Real.exp (-2 * c) / (1 - c))
        (𝓝[<] 1) atTop := hmul.congr fun c ↦ by simp [div_eq_mul_inv]
    exact hdiv.atTop_add tendsto_const_nhds
  have hev : ∀ᶠ c in 𝓝[<] 1,
      M ≤ 2 * (c + 1) * Real.exp (-2 * c) / (1 - c) - 2 ∧ c ∈ Set.Ioo 0 1 :=
    (htend.eventually (Ici_mem_atTop M)).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))
  obtain ⟨c, hval_ge, hc_Ioc⟩ := hev.exists
  have hc0 : 0 < c := hc_Ioc.1
  have hc1 : c < 1 := hc_Ioc.2
  have hint_c : IntegrableOn (fun θ ↦ 4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2)
      (Set.Ioc 0 c) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hc0.le]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ ?_
    exact pow_ne_zero 2 (sub_ne_zero.mpr (lt_of_le_of_lt hθ.2 hc1).ne)
  have hnn_c : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 c)]
      fun θ ↦ 4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2 :=
    ae_of_all _ fun θ ↦ by positivity
  have hset_eq :
      ∫⁻ θ in Set.Ioc 0 c, ENNReal.ofReal (4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2) =
        ENNReal.ofReal (2 * (c + 1) * Real.exp (-2 * c) / (1 - c) - 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_c hnn_c,
      ← intervalIntegral.integral_of_le hc0.le, ex2_integral_Icc_eq hc0.le hc1]
    norm_num
  have hle_lint : ENNReal.ofReal (2 * (c + 1) * Real.exp (-2 * c) / (1 - c) - 2) ≤
      invBoundaryLIntegral ex1RefMeasure ex2Risk := by
    rw [← hset_eq, invBoundaryLIntegral_def, deltaStar_ex2Risk, ex1RefMeasure_def,
      TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    have hmeas_inv : AEMeasurable (fun θ ↦ (ENNReal.ofReal (ex2Risk θ - 0))⁻¹) volume :=
      (measurable_ex2Risk.sub_const 0).ennreal_ofReal.inv.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (ProbabilityTheory.measurable_gammaPDFReal 3 2).ennreal_ofReal.aemeasurable hmeas_inv]
    calc
      ∫⁻ θ in Set.Ioc 0 c, ENNReal.ofReal (4 * θ ^ 2 * Real.exp (-2 * θ) / (θ - 1) ^ 2)
          = ∫⁻ θ in Set.Ioc 0 c,
              ENNReal.ofReal (ProbabilityTheory.gammaPDFReal 3 2 θ) *
                (ENNReal.ofReal (ex2Risk θ - 0))⁻¹ := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
            have hθ0 : 0 ≤ θ := hθ.1.le
            have hθ1 : 0 < (θ - 1) ^ 2 :=
              sq_pos_of_ne_zero (sub_ne_zero.mpr (hθ.2.trans_lt hc1).ne)
            have hG3 : Real.Gamma 3 = 2 := by
              rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
              norm_num
            have hpow : θ ^ ((3 : ℝ) - 1) = θ ^ 2 := by
              rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hpdf : ProbabilityTheory.gammaPDFReal 3 2 θ = 4 * θ ^ 2 * Real.exp (-2 * θ) := by
              rw [TauCeti.Probability.gammaPDFReal_of_nonneg hθ0, hG3, hpow]
              ring_nf
            rw [ex2Risk_eq, sub_zero, hpdf, ← ENNReal.ofReal_inv_of_pos hθ1,
              ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
      _ ≤ ∫⁻ θ, ENNReal.ofReal (ProbabilityTheory.gammaPDFReal 3 2 θ) *
            (ENNReal.ofReal (ex2Risk θ - 0))⁻¹ :=
          setLIntegral_le_lintegral _ _
  have hM_le : ENNReal.ofReal M ≤ invBoundaryLIntegral ex1RefMeasure ex2Risk :=
    (ENNReal.ofReal_le_ofReal hval_ge).trans hle_lint
  exact absurd (hM.trans_le hM_le) (lt_irrefl _)

/-- Threshold regularization parameter `lambdaStar ex1RefMeasure ex2Risk = 0`. -/
theorem ex2LambdaStar_eq : lambdaStar ex1RefMeasure ex2Risk = 0 :=
  lambdaStar_eq_zero_of_eq_top measurable_ex2Risk.aemeasurable (ae_of_all _ ex2Risk_nonneg)
    ex2InvBoundaryLIntegral_eq_top

/-- Exact shift domain `type2BetaSet ex1RefMeasure ex2Risk = Set.Ioi 0`. -/
theorem ex2Type2BetaSet_eq : type2BetaSet ex1RefMeasure ex2Risk = Set.Ioi 0 := by
  rw [type2BetaSet_eq_Ioi_of_eq_top measurable_ex2Risk.aemeasurable (ae_of_all _ ex2Risk_nonneg)
    ex2InvBoundaryLIntegral_eq_top, deltaStar_ex2Risk, neg_zero]

/-- Exact regularization domain `type2LambdaSet ex1RefMeasure ex2Risk = Set.Ioi 0`. -/
theorem ex2Type2LambdaSet_eq : type2LambdaSet ex1RefMeasure ex2Risk = Set.Ioi 0 :=
  type2LambdaSet_eq_Ioi_of_eq_top measurable_ex2Risk.aemeasurable (ae_of_all _ ex2Risk_nonneg)
    ex2InvBoundaryLIntegral_eq_top

/-- Strict positivity `0 < normFun ex1RefMeasure ex2Risk lam` for every `lam > 0`. -/
theorem ex2NormFun_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < normFun ex1RefMeasure ex2Risk lam := by
  refine normFun_pos_of_deltaStar_eq_zero measurable_ex2Risk.aemeasurable
    (ae_of_all _ ex2Risk_nonneg) deltaStar_ex2Risk ?_
  rwa [ex2LambdaStar_eq]

/-- For every `lam > 0`, `type2Optimal ex1RefMeasure ex2Risk lam` is the unique global Type-II
ERM-RER minimizer over `triangleDownSet ex1RefMeasure`. -/
theorem ex2Optimal_isType2Minimizer {lam : ℝ} (hlam : 0 < lam) :
    IsType2Minimizer ex1RefMeasure ex2Risk lam (type2Optimal ex1RefMeasure ex2Risk lam) := by
  have hmem : lam ∈ type2LambdaSet ex1RefMeasure ex2Risk := by
    rw [ex2Type2LambdaSet_eq]
    exact Set.mem_Ioi.mpr hlam
  have hnn : ∀ θ, 0 ≤ normFun ex1RefMeasure ex2Risk lam + ex2Risk θ := fun θ ↦
    add_nonneg (ex2NormFun_pos hlam).le (ex2Risk_nonneg θ)
  exact isType2Minimizer_type2Optimal measurable_ex2Risk ex2Risk_nonneg hmem hnn

end Example2

section Example3

/-- Two-level empirical risk function in Appendix T, Example 3 (`\label{EqLZeroOne}`):
takes value `0` on `B` and `c` on `Bᶜ`. -/
noncomputable def ex3Risk {M : Type*} (B : Set M) (c : ℝ) (θ : M) : ℝ := by
  classical exact if θ ∈ B then 0 else c

/-- Defining formula for `MeasureTheory.ex3Risk`. -/
theorem ex3Risk_def {M : Type*} (B : Set M) (c : ℝ) (θ : M) :
    ex3Risk B c θ = by classical exact if θ ∈ B then 0 else c :=
  rfl

/-- Evaluation of `ex3Risk` on `B`. -/
@[simp]
theorem ex3Risk_of_mem {M : Type*} {B : Set M} (c : ℝ) {θ : M} (hθ : θ ∈ B) :
    ex3Risk B c θ = 0 := by
  classical
  rw [ex3Risk_def, ite_eq_left hθ]

/-- Evaluation of `ex3Risk` on `Bᶜ`. -/
@[simp]
theorem ex3Risk_of_notMem {M : Type*} {B : Set M} (c : ℝ) {θ : M} (hθ : θ ∉ B) :
    ex3Risk B c θ = c := by
  classical
  rw [ex3Risk_def, ite_eq_right hθ]

/-- Nonnegativity of `MeasureTheory.ex3Risk` when `0 ≤ c`. -/
theorem ex3Risk_nonneg {M : Type*} (B : Set M) {c : ℝ} (hc : 0 ≤ c) (θ : M) :
    0 ≤ ex3Risk B c θ := by
  by_cases hθ : θ ∈ B
  · rw [ex3Risk_of_mem c hθ]
  · rw [ex3Risk_of_notMem c hθ]; exact hc

/-- Measurability of `MeasureTheory.ex3Risk` when `B` is measurable. -/
theorem measurable_ex3Risk {M : Type*} [MeasurableSpace M] {B : Set M} (hB : MeasurableSet B)
    (c : ℝ) : Measurable (ex3Risk B c) := by
  classical
  rw [funext (ex3Risk_def B c)]
  exact measurable_const.ite hB measurable_const

/-- `ex3Risk` arises as `empiricalRiskFn` for a single labeled sample. -/
theorem ex3Risk_eq_empiricalRiskFn {M : Type*} (B : Set M) {c : ℝ} (hc : 0 ≤ c) :
    ex3Risk B c = empiricalRiskFn (fun θ (_ : Unit) ↦ ex3Risk B c θ) (fun y₁ y₂ ↦ |y₁ - y₂|)
      (fun _ : Fin 1 ↦ ((), 0)) := by
  ext θ
  simp [empiricalRiskFn_def, abs_of_nonneg (ex3Risk_nonneg B hc θ)]

/-- Closed-form Type-II normalization function
`-(c - lam) / 2 + sqrt (((c - lam) / 2)^2 + lam * c * eps)` in Appendix T, Example 3. -/
noncomputable def ex3NormFun (c eps lam : ℝ) : ℝ :=
  -(c - lam) / 2 + Real.sqrt (((c - lam) / 2) ^ 2 + lam * c * eps)

/-- Defining formula for `MeasureTheory.ex3NormFun`. -/
theorem ex3NormFun_def (c eps lam : ℝ) :
    ex3NormFun c eps lam = -(c - lam) / 2 + Real.sqrt (((c - lam) / 2) ^ 2 + lam * c * eps) :=
  rfl

/-- Strict positivity of `MeasureTheory.ex3NormFun` when `c > 0`, `eps > 0`, and `lam > 0`. -/
theorem ex3NormFun_pos {c eps lam : ℝ} (hc : 0 < c) (heps : 0 < eps) (hlam : 0 < lam) :
    0 < ex3NormFun c eps lam := by
  rw [ex3NormFun_def]
  have hlt : ((c - lam) / 2) ^ 2 < ((c - lam) / 2) ^ 2 + lam * c * eps := by
    linarith [mul_pos (mul_pos hlam hc) heps]
  have hsq : |(c - lam) / 2| < Real.sqrt (((c - lam) / 2) ^ 2 + lam * c * eps) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hle : (c - lam) / 2 ≤ |(c - lam) / 2| := le_abs_self _
  linarith

/-- Quadratic normalization identity solved by `ex3NormFun`. -/
theorem ex3NormFun_quadratic {c eps lam : ℝ} (hc : 0 < c) (heps : 0 < eps) (hlam : 0 < lam) :
    ex3NormFun c eps lam ^ 2 + (c - lam) * ex3NormFun c eps lam - lam * c * eps = 0 := by
  have hnonneg : 0 ≤ ((c - lam) / 2) ^ 2 + lam * c * eps := by
    nlinarith [sq_nonneg ((c - lam) / 2), mul_pos (mul_pos hlam hc) heps]
  have hadd : ex3NormFun c eps lam + (c - lam) / 2 =
      Real.sqrt (((c - lam) / 2) ^ 2 + lam * c * eps) := by
    rw [ex3NormFun_def]
    ring
  have hsq := congrArg (· ^ 2) hadd
  rw [Real.sq_sqrt hnonneg] at hsq
  linarith

section GeneralExample3

variable {M : Type*} [MeasurableSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
  {B : Set M} (hB : MeasurableSet B) (hQB : Q B ≠ 0) {c : ℝ} (hc : 0 < c)

include hQB hc

/-- Minimum essential empirical risk of `ex3Risk B c` is `0` whenever `Q B ≠ 0`. -/
theorem deltaStar_ex3Risk : deltaStar Q (ex3Risk B c) = 0 := by
  refine (deltaStar_eq_iff (ae_of_all _ (ex3Risk_nonneg B hc.le))).mpr
    ⟨le_rfl, ae_of_all _ (ex3Risk_nonneg B hc.le), fun ε hε ↦ ?_⟩
  have hsub : B ⊆ sublevelRiskSet (ex3Risk B c) (0 + ε) := fun θ hθ ↦ by
    rw [mem_sublevelRiskSet_iff, zero_add, ex3Risk_of_mem c hθ]
    exact hε.le
  exact fun h0 ↦ hQB (measure_mono_null hsub h0)

include hB

/-- Divergence of `invBoundaryLIntegral Q (ex3Risk B c)` to `⊤` whenever `Q B ≠ 0`. -/
theorem ex3InvBoundaryLIntegral_eq_top :
    invBoundaryLIntegral Q (ex3Risk B c) = ⊤ := by
  by_contra hne
  have h0 := ((invBoundaryLIntegral_lt_top_iff_measure_zero (measurable_ex3Risk hB c).aemeasurable
    (ae_of_all _ (ex3Risk_nonneg B hc.le))).mp (lt_top_iff_ne_top.mpr hne)).1
  have hmin : minRiskLevelSet Q (ex3Risk B c) = B := by
    ext θ
    rw [mem_minRiskLevelSet_iff, deltaStar_ex3Risk hQB hc]
    by_cases hθ : θ ∈ B
    · simp [hθ]
    · simp [hθ, hc.ne']
  rw [hmin] at h0
  exact hQB h0

/-- Threshold regularization parameter `lambdaStar Q (ex3Risk B c) = 0`. -/
theorem ex3LambdaStar_eq : lambdaStar Q (ex3Risk B c) = 0 :=
  lambdaStar_eq_zero_of_eq_top (measurable_ex3Risk hB c).aemeasurable
    (ae_of_all _ (ex3Risk_nonneg B hc.le)) (ex3InvBoundaryLIntegral_eq_top hB hQB hc)

/-- Exact shift domain `type2BetaSet Q (ex3Risk B c) = Set.Ioi 0`. -/
theorem ex3Type2BetaSet_eq : type2BetaSet Q (ex3Risk B c) = Set.Ioi 0 := by
  rw [type2BetaSet_eq_Ioi_of_eq_top (measurable_ex3Risk hB c).aemeasurable
    (ae_of_all _ (ex3Risk_nonneg B hc.le)) (ex3InvBoundaryLIntegral_eq_top hB hQB hc),
    deltaStar_ex3Risk hQB hc, neg_zero]

/-- Exact regularization domain `type2LambdaSet Q (ex3Risk B c) = Set.Ioi 0`. -/
theorem ex3Type2LambdaSet_eq : type2LambdaSet Q (ex3Risk B c) = Set.Ioi 0 :=
  type2LambdaSet_eq_Ioi_of_eq_top (measurable_ex3Risk hB c).aemeasurable
    (ae_of_all _ (ex3Risk_nonneg B hc.le)) (ex3InvBoundaryLIntegral_eq_top hB hQB hc)

/-- `(lam, ex3NormFun c (Q B).toReal lam)` satisfies `IsType2Param` for every `lam > 0`. -/
theorem ex3_isType2Param {lam : ℝ} (hlam : 0 < lam) :
    IsType2Param Q (ex3Risk B c) lam (ex3NormFun c (Q B).toReal lam) := by
  set eps : ℝ := (Q B).toReal
  set beta : ℝ := ex3NormFun c eps lam
  have heps_pos : 0 < eps := ENNReal.toReal_pos hQB (measure_ne_top Q B)
  have hbeta_pos : 0 < beta := ex3NormFun_pos hc heps_pos hlam
  have hpos_all : ∀ θ, 0 < beta + ex3Risk B c θ := fun θ ↦
    add_pos_of_pos_of_nonneg hbeta_pos (ex3Risk_nonneg B hc.le θ)
  have hsplit : (fun θ ↦ lam / (beta + ex3Risk B c θ)) =
      fun θ ↦ B.indicator (fun _ ↦ lam / beta) θ +
        Bᶜ.indicator (fun _ ↦ lam / (beta + c)) θ := by
    ext θ
    by_cases hθ : θ ∈ B
    · simp [hθ]
    · simp [hθ]
  have hint1 : Integrable (B.indicator fun _ ↦ lam / beta) Q :=
    (integrableOn_const (hs := measure_ne_top Q B)).integrable_indicator hB
  have hint2 : Integrable (Bᶜ.indicator fun _ ↦ lam / (beta + c)) Q :=
    (integrableOn_const (hs := measure_ne_top Q Bᶜ)).integrable_indicator hB.compl
  refine isType2Param_iff.mpr
    ⟨hlam, (measurable_ex3Risk hB c).aemeasurable, ae_of_all _ hpos_all, ?_, ?_⟩
  · rw [hsplit]
    exact hint1.add hint2
  · rw [hsplit, integral_add hint1 hint2, integral_indicator_const _ hB,
      integral_indicator_const _ hB.compl, smul_eq_mul, smul_eq_mul]
    have hcompl : Q.real Bᶜ = 1 - eps := by
      rw [measureReal_compl hB, probReal_univ]
      rfl
    have heps_eq : Q.real B = eps := rfl
    rw [heps_eq, hcompl]
    have hbc_pos : 0 < beta + c := add_pos hbeta_pos hc
    have hquad := ex3NormFun_quadratic hc heps_pos hlam
    change beta ^ 2 + (c - lam) * beta - lam * c * eps = 0 at hquad
    field_simp [hbeta_pos.ne', hbc_pos.ne']
    linarith

/-- Closed-form identification of `normFun Q (ex3Risk B c) lam` for all `lam > 0`. -/
theorem ex3NormFun_eq {lam : ℝ} (hlam : 0 < lam) :
    normFun Q (ex3Risk B c) lam = ex3NormFun c (Q B).toReal lam :=
  (ex3_isType2Param hB hQB hc hlam).eq_normFun.symm

/-- Strict positivity `0 < normFun Q (ex3Risk B c) lam` for every `lam > 0`. -/
theorem ex3NormFun_pos' {lam : ℝ} (hlam : 0 < lam) :
    0 < normFun Q (ex3Risk B c) lam := by
  rw [ex3NormFun_eq hB hQB hc hlam]
  exact ex3NormFun_pos hc (ENNReal.toReal_pos hQB (measure_ne_top Q B)) hlam

/-- Closed-form Radon-Nikodym derivative of `type2Optimal Q (ex3Risk B c) lam` with respect to `Q`
for every `lam > 0`. -/
theorem ex3Optimal_toReal_rnDeriv {lam : ℝ} (hlam : 0 < lam) :
    (fun θ ↦ ((type2Optimal Q (ex3Risk B c) lam).rnDeriv Q θ).toReal) =ᵐ[Q]
      fun θ ↦ lam / (ex3Risk B c θ + ex3NormFun c (Q B).toReal lam) := by
  have hmem : lam ∈ type2LambdaSet Q (ex3Risk B c) := by
    rw [ex3Type2LambdaSet_eq hB hQB hc]
    exact Set.mem_Ioi.mpr hlam
  filter_upwards [toReal_rnDeriv_type2Optimal hmem] with θ hθ
  rw [hθ, ex3NormFun_eq hB hQB hc hlam, add_comm]

/-- For every `lam > 0`, `type2Optimal Q (ex3Risk B c) lam` is the unique global Type-II ERM-RER
minimizer over `triangleDownSet Q`. -/
theorem ex3Optimal_isType2Minimizer {lam : ℝ} (hlam : 0 < lam) :
    IsType2Minimizer Q (ex3Risk B c) lam (type2Optimal Q (ex3Risk B c) lam) := by
  have hmem : lam ∈ type2LambdaSet Q (ex3Risk B c) := by
    rw [ex3Type2LambdaSet_eq hB hQB hc]
    exact Set.mem_Ioi.mpr hlam
  have hnn : ∀ θ, 0 ≤ normFun Q (ex3Risk B c) lam + ex3Risk B c θ := fun θ ↦
    add_nonneg (ex3NormFun_pos' hB hQB hc hlam).le (ex3Risk_nonneg B hc.le θ)
  exact isType2Minimizer_type2Optimal (measurable_ex3Risk hB c) (ex3Risk_nonneg B hc.le) hmem hnn

end GeneralExample3

/-- Concrete `Bool` probability measure witnessing Example 3 with `Q {false} = 1 / 3` and
`Q {true} = 2 / 3`. -/
noncomputable def ex3WitnessMeasure : Measure Bool :=
  ENNReal.ofReal (1 / 3) • Measure.dirac false + ENNReal.ofReal (2 / 3) • Measure.dirac true

/-- Defining formula for `MeasureTheory.ex3WitnessMeasure`. -/
theorem ex3WitnessMeasure_def :
    ex3WitnessMeasure =
      ENNReal.ofReal (1 / 3) • Measure.dirac false + ENNReal.ofReal (2 / 3) • Measure.dirac true :=
  rfl

/-- `MeasureTheory.ex3WitnessMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEx3WitnessMeasure : IsProbabilityMeasure ex3WitnessMeasure where
  measure_univ := by
    rw [ex3WitnessMeasure_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Non-vacuity witness showing the hypotheses and conclusions of Example 3 are jointly
satisfiable on `Bool`. -/
theorem ex3Witness_satisfied {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    ex3WitnessMeasure {false} ≠ 0 ∧ ex3WitnessMeasure ({false}ᶜ) ≠ 0 ∧
      lambdaStar ex3WitnessMeasure (ex3Risk {false} c) = 0 ∧
      normFun ex3WitnessMeasure (ex3Risk {false} c) lam = ex3NormFun c (1 / 3) lam ∧
      IsType2Minimizer ex3WitnessMeasure (ex3Risk {false} c) lam
        (type2Optimal ex3WitnessMeasure (ex3Risk {false} c) lam) := by
  have hB : MeasurableSet ({false} : Set Bool) := measurableSet_singleton false
  have hmeas_false : ex3WitnessMeasure {false} = ENNReal.ofReal (1 / 3) := by
    rw [ex3WitnessMeasure_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB]
    simp
  have hmeas_compl : ex3WitnessMeasure ({false}ᶜ : Set Bool) = ENNReal.ofReal (2 / 3) := by
    rw [ex3WitnessMeasure_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hB.compl, Measure.dirac_apply' _ hB.compl]
    simp
  have hQB : ex3WitnessMeasure {false} ≠ 0 := by
    rw [hmeas_false]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hQBc : ex3WitnessMeasure ({false}ᶜ : Set Bool) ≠ 0 := by
    rw [hmeas_compl]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have htoReal : (ex3WitnessMeasure {false}).toReal = 1 / 3 := by
    rw [hmeas_false, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨hQB, hQBc, ex3LambdaStar_eq hB hQB hc, ?_, ex3Optimal_isType2Minimizer hB hQB hc hlam⟩
  rw [ex3NormFun_eq hB hQB hc hlam, htoReal]

end Example3

section ContinuousWitness

/-- Continuous nonnegative empirical risk `θ ↦ exp (3 * θ)` on `ℝ`, which fails `Integrable`
with respect to `ex1RefMeasure` (`gammaMeasure 3 2`) while still yielding well-defined finite-risk
Type-II solutions. -/
noncomputable def continuousWitnessRisk (θ : ℝ) : ℝ :=
  Real.exp (3 * θ)

/-- Defining formula for `MeasureTheory.continuousWitnessRisk`. -/
theorem continuousWitnessRisk_def (θ : ℝ) : continuousWitnessRisk θ = Real.exp (3 * θ) :=
  rfl

/-- Nonnegativity of `MeasureTheory.continuousWitnessRisk`. -/
theorem continuousWitnessRisk_nonneg (θ : ℝ) : 0 ≤ continuousWitnessRisk θ :=
  (Real.exp_pos _).le

/-- Measurability of `MeasureTheory.continuousWitnessRisk`. -/
theorem measurable_continuousWitnessRisk : Measurable continuousWitnessRisk := by
  rw [funext continuousWitnessRisk_def]
  exact (measurable_id.const_mul 3).exp

/-- `continuousWitnessRisk` is NOT integrable with respect to `ex1RefMeasure`. -/
theorem continuousWitness_not_integrable :
    ¬ Integrable continuousWitnessRisk ex1RefMeasure := by
  rw [funext continuousWitnessRisk_def, ex1RefMeasure_def]
  exact TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure (by norm_num) (by norm_num)
    (by norm_num)

/-- Minimum essential empirical risk of `continuousWitnessRisk` under `ex1RefMeasure` is `1`. -/
theorem continuousWitness_deltaStar_eq :
    deltaStar ex1RefMeasure continuousWitnessRisk = 1 := by
  refine (deltaStar_eq_iff (ae_of_all _ continuousWitnessRisk_nonneg)).mpr
    ⟨zero_le_one, ?_, fun ε hε ↦ ?_⟩
  · rw [ex1RefMeasure_def]
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
    rw [continuousWitnessRisk_def]
    exact Real.one_le_exp (by linarith)
  · have hsub : Set.Ioo (-1 : ℝ) (Real.log (1 + ε) / 3) ⊆
        sublevelRiskSet continuousWitnessRisk (1 + ε) := by
      intro θ hθ
      rw [mem_sublevelRiskSet_iff, continuousWitnessRisk_def]
      have hlt : 3 * θ < Real.log (1 + ε) := by linarith [hθ.2]
      exact (Real.exp_lt_exp.mpr hlt).le.trans_eq (Real.exp_log (by linarith))
    have hmem0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) (Real.log (1 + ε) / 3) :=
      ⟨by norm_num, div_pos (Real.log_pos (by linarith)) (by norm_num)⟩
    have hsup0 : (0 : ℝ) ∈ ex1RefMeasure.support := by
      rw [ex1RefMeasure_support]
      exact Set.mem_Ici.mpr le_rfl
    have hpos : 0 < ex1RefMeasure (Set.Ioo (-1 : ℝ) (Real.log (1 + ε) / 3)) :=
      (Measure.mem_support_iff_forall (0 : ℝ)).mp hsup0 _ (isOpen_Ioo.mem_nhds hmem0)
    exact fun h0 ↦ hpos.ne' (measure_mono_null hsub h0)

/-- At `lam = 125 / 8` and `beta = 0`, `(125 / 8, 0)` is a valid Type-II parameter pair for
`continuousWitnessRisk` under `ex1RefMeasure`. -/
theorem continuousWitness_isType2Param_zero :
    IsType2Param ex1RefMeasure continuousWitnessRisk (125 / 8) 0 := by
  have hint_exp : Integrable (fun θ ↦ Real.exp (-3 * θ)) ex1RefMeasure := by
    rw [ex1RefMeasure_def]
    exact TauCeti.Probability.integrable_exp_mul_id_gammaMeasure (by norm_num) (by norm_num)
      (by norm_num : (-3 : ℝ) < 2)
  have hfun : (fun θ ↦ (125 / 8 : ℝ) / (0 + continuousWitnessRisk θ)) =
      fun θ ↦ (125 / 8 : ℝ) * Real.exp (-3 * θ) := by
    ext θ
    rw [zero_add, continuousWitnessRisk_def, div_eq_mul_inv, ← Real.exp_neg]
    ring_nf
  refine isType2Param_iff.mpr ⟨by norm_num, measurable_continuousWitnessRisk.aemeasurable,
    ae_of_all _ fun θ ↦ ?_, ?_, ?_⟩
  · rw [zero_add, continuousWitnessRisk_def]
    exact Real.exp_pos _
  · rw [hfun]
    exact hint_exp.const_mul _
  · rw [hfun, integral_const_mul, ex1RefMeasure_def]
    have hmgf : ∫ θ, Real.exp (-3 * θ) ∂ProbabilityTheory.gammaMeasure 3 2 =
        mgf id (ProbabilityTheory.gammaMeasure 3 2) (-3) := by
      simp [mgf]
    rw [hmgf, TauCeti.Probability.mgf_id_gammaMeasure (by norm_num) (by norm_num)
      (by norm_num : (-3 : ℝ) < 2)]
    have hrpow : (1 - (-3 : ℝ) / 2) ^ (-(3 : ℝ)) = 8 / 125 := by
      have h1 : (1 - (-3 : ℝ) / 2) = 5 / 2 := by norm_num
      rw [h1, show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [hrpow]
    norm_num

/-- `125 / 8 ∈ type2LambdaSet ex1RefMeasure continuousWitnessRisk`. -/
theorem continuousWitness_mem_type2LambdaSet :
    (125 / 8 : ℝ) ∈ type2LambdaSet ex1RefMeasure continuousWitnessRisk :=
  ⟨0, continuousWitness_isType2Param_zero⟩

/-- `normFun ex1RefMeasure continuousWitnessRisk (125 / 8) = 0`. -/
theorem continuousWitness_normFun_eq_zero :
    normFun ex1RefMeasure continuousWitnessRisk (125 / 8) = 0 :=
  continuousWitness_isType2Param_zero.eq_normFun.symm

/-- Even though `continuousWitnessRisk` is NOT `ex1RefMeasure`-integrable, it IS integrable
against `type2Optimal ex1RefMeasure continuousWitnessRisk lam` for every feasible `lam`. -/
theorem continuousWitness_integrable_type2Optimal {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet ex1RefMeasure continuousWitnessRisk) :
    Integrable continuousWitnessRisk (type2Optimal ex1RefMeasure continuousWitnessRisk lam) :=
  integrable_type2Optimal hlam

/-- For every feasible `lam`, the expected empirical risk of
`type2Optimal ex1RefMeasure continuousWitnessRisk lam` equals `lam - normFun ... lam`. -/
theorem continuousWitness_expectedEmpiricalRisk_type2Optimal {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet ex1RefMeasure continuousWitnessRisk) :
    expectedEmpiricalRisk continuousWitnessRisk
        (type2Optimal ex1RefMeasure continuousWitnessRisk lam) =
      lam - normFun ex1RefMeasure continuousWitnessRisk lam :=
  expectedEmpiricalRisk_type2Optimal hlam

/-- Non-integrable risk witness: without `Integrable L Q`, real Bochner integration gives
`expectedEmpiricalRisk continuousWitnessRisk ex1RefMeasure = 0` while
`expectedEmpiricalRisk continuousWitnessRisk (type2Optimal ... (125 / 8)) = 125 / 8 > 0`. -/
theorem continuousWitness_expectedEmpiricalRisk_self_lt_type2Optimal :
    expectedEmpiricalRisk continuousWitnessRisk ex1RefMeasure = 0 ∧
      expectedEmpiricalRisk continuousWitnessRisk ex1RefMeasure <
        expectedEmpiricalRisk continuousWitnessRisk
          (type2Optimal ex1RefMeasure continuousWitnessRisk (125 / 8)) := by
  have h0 : expectedEmpiricalRisk continuousWitnessRisk ex1RefMeasure = 0 := by
    rw [expectedEmpiricalRisk_def]
    exact integral_undef continuousWitness_not_integrable
  have hopt : expectedEmpiricalRisk continuousWitnessRisk
      (type2Optimal ex1RefMeasure continuousWitnessRisk (125 / 8)) = 125 / 8 := by
    rw [continuousWitness_expectedEmpiricalRisk_type2Optimal continuousWitness_mem_type2LambdaSet,
      continuousWitness_normFun_eq_zero, sub_zero]
  refine ⟨h0, ?_⟩
  rw [h0, hopt]
  norm_num

/-- At `lam = 125 / 8`, `type2Optimal ex1RefMeasure continuousWitnessRisk (125 / 8)` is the
unique global Type-II ERM-RER minimizer over `triangleDownSet ex1RefMeasure`, with finite forward
KL divergence. -/
theorem continuousWitness_isType2Minimizer :
    IsType2Minimizer ex1RefMeasure continuousWitnessRisk (125 / 8)
        (type2Optimal ex1RefMeasure continuousWitnessRisk (125 / 8)) ∧
      InformationTheory.klDiv ex1RefMeasure
        (type2Optimal ex1RefMeasure continuousWitnessRisk (125 / 8)) ≠ ⊤ := by
  have hnn : ∀ θ, 0 ≤ normFun ex1RefMeasure continuousWitnessRisk (125 / 8) +
      continuousWitnessRisk θ := fun θ ↦ by
    rw [continuousWitness_normFun_eq_zero, zero_add]
    exact continuousWitnessRisk_nonneg θ
  refine ⟨isType2Minimizer_type2Optimal measurable_continuousWitnessRisk
    continuousWitnessRisk_nonneg continuousWitness_mem_type2LambdaSet hnn, ?_⟩
  rw [type2Optimal_def, klDiv_Q_type2Measure_ne_top_iff
    (isType2Param_normFun continuousWitness_mem_type2LambdaSet)]
  have hlog : (fun θ ↦ Real.log (normFun ex1RefMeasure continuousWitnessRisk (125 / 8) +
      continuousWitnessRisk θ)) = fun θ ↦ 3 * θ := by
    ext θ
    rw [continuousWitness_normFun_eq_zero, zero_add, continuousWitnessRisk_def, Real.log_exp]
  rw [hlog, ex1RefMeasure_def]
  simpa using (TauCeti.Probability.integrable_pow_gammaMeasure (a := (3 : ℝ)) (r := (2 : ℝ))
    (by norm_num) (by norm_num) 1).const_mul (3 : ℝ)

end ContinuousWitness

end Papers.arxiv_2410_02833
