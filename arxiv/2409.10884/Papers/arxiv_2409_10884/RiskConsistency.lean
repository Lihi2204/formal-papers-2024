module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2409_10884.BilevelSmoothness

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.StrongLaw

/-!
# Risk Consistency of Noisy BLO-IOC and Enumeration BLO-3DIOC

This module formalizes under standard Lean axioms the statistical risk consistency of the
noise-corrupted bi-level inverse optimal control (BLO-IOC) estimator and the global optimality and
noiseless recovery guarantees of the $\delta$-net enumeration algorithm (`arXiv:2409.10884`):
1. Noise-corrupted empirical risk `empiricalBilevelRisk`, population risk `populationBilevelRisk`,
   optimal population risk `optPopulationBilevelRisk`, quadratic expansions, continuity and
   existence of empirical and population minimizers on the compact parameter set `bilevelParamSet`,
   and the exact uniform deviation bound `abs_empirical_sub_population_le`.
2. Almost sure uniform law of large numbers (`ulln_bilevelRisk_ae`,
   `ulln_bilevelRisk_uniform_ae`), uniform law of large numbers in probability
   (`ulln_bilevelRisk_tendstoInMeasure`), the empirical risk minimizer excess-risk inequality
   (`populationBilevelRisk_erm_sub_le`), and risk consistency both almost surely
   (`risk_consistency_ae`) and in probability (`risk_consistency_tendstoInMeasure`) without extra
   measurability assumptions on the empirical minimizers.
3. Finite $\delta$-nets (`IsDeltaNet`), equivalence with the minimum-distance criterion
   (`isDeltaNet_iff_inf'_le`), existence of finite $\delta$-nets on `bilevelParamSet`
   (`exists_deltaNet_bilevelParamSet`), Enumeration BLO-3DIOC solution set `enumBLOSolutionSet`,
   nonemptiness (`enumBLOSolutionSet_nonempty`), explicit Lipschitz continuity of
   `bilevelObjective`, global optimality error bound `bilevelObjective_enum_sub_opt_le`,
   asymptotic convergence to the global minimum as $\delta \to 0^+$, and exact noiseless
   scaling-set recovery $\mathcal{I}_3 \subseteq \Theta$
   (`enumBLOSolutionSet_subset_scalingInvariantSet`).

## Main declarations

* `Papers.arxiv_2409_10884.empiricalBilevelRisk`,
  `Papers.arxiv_2409_10884.populationBilevelRisk`,
  `Papers.arxiv_2409_10884.optPopulationBilevelRisk`,
  `Papers.arxiv_2409_10884.empiricalBilevelRisk_eq_expanded`,
  `Papers.arxiv_2409_10884.populationBilevelRisk_eq_expanded`,
  `Papers.arxiv_2409_10884.continuousOn_empiricalBilevelRisk`,
  `Papers.arxiv_2409_10884.continuousOn_populationBilevelRisk`,
  `Papers.arxiv_2409_10884.exists_empiricalBilevelRisk_min`,
  `Papers.arxiv_2409_10884.exists_populationBilevelRisk_min`,
  `Papers.arxiv_2409_10884.abs_empirical_sub_population_le`.
* `Papers.arxiv_2409_10884.ulln_bilevelRisk_ae`,
  `Papers.arxiv_2409_10884.ulln_bilevelRisk_uniform_ae`,
  `Papers.arxiv_2409_10884.ulln_bilevelRisk_tendstoInMeasure`,
  `Papers.arxiv_2409_10884.populationBilevelRisk_erm_sub_le`,
  `Papers.arxiv_2409_10884.risk_consistency_ae`,
  `Papers.arxiv_2409_10884.risk_consistency_tendstoInMeasure`.
* `Papers.arxiv_2409_10884.IsDeltaNet`,
  `Papers.arxiv_2409_10884.isDeltaNet_iff_inf'_le`,
  `Papers.arxiv_2409_10884.exists_deltaNet_bilevelParamSet`,
  `Papers.arxiv_2409_10884.enumBLOSolutionSet`,
  `Papers.arxiv_2409_10884.enumBLOSolutionSet_nonempty`,
  `Papers.arxiv_2409_10884.bilevelObjectiveLipschitzConst`,
  `Papers.arxiv_2409_10884.abs_bilevelObjective_sub_le`,
  `Papers.arxiv_2409_10884.bilevelObjective_enum_sub_opt_le`,
  `Papers.arxiv_2409_10884.tendsto_bilevelObjective_enum_opt`,
  `Papers.arxiv_2409_10884.enumBLOSolutionSet_subset_scalingInvariantSet`.

## Source correspondence

Corresponds to `main.tex` (lines 749–796, 831, 864, 1257–1271):
- Noise-corrupted BLO-IOC Problem (`\eqref{blo-ioc-noisy}`): `empiricalBilevelRisk`,
  `populationBilevelRisk`, `optPopulationBilevelRisk`, `empiricalBilevelRisk_eq_expanded`,
  `populationBilevelRisk_eq_expanded`, `continuousOn_empiricalBilevelRisk`,
  `continuousOn_populationBilevelRisk`, `exists_empiricalBilevelRisk_min`,
  `exists_populationBilevelRisk_min`, `abs_empirical_sub_population_le`.
- Uniform Law of Large Numbers (`\eqref{ulln-of-s}`) and Corollary 3 (`\label{risk-consis}`,
  Appendix E `\label{co-2-pf}`): `ulln_bilevelRisk_ae`, `ulln_bilevelRisk_uniform_ae`,
  `ulln_bilevelRisk_tendstoInMeasure`, `populationBilevelRisk_erm_sub_le`, `risk_consistency_ae`,
  `risk_consistency_tendstoInMeasure`.
- Section 4.2 Enumeration BLO-3DIOC (Algorithm 3 `\label{enum-alg}`, line 831, Table 1
  $\mathcal{I}_3 \subseteq \Theta$): `IsDeltaNet`, `isDeltaNet_iff_inf'_le`,
  `exists_deltaNet_bilevelParamSet`, `enumBLOSolutionSet`, `enumBLOSolutionSet_nonempty`,
  `bilevelObjectiveLipschitzConst`, `abs_bilevelObjective_sub_le`,
  `bilevelObjective_enum_sub_opt_le`, `tendsto_bilevelObjective_enum_opt`,
  `enumBLOSolutionSet_subset_scalingInvariantSet`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Topology ProbabilityTheory
open MeasureTheory

namespace Papers.arxiv_2409_10884

/-! ### 1. Noise-Corrupted Empirical Risk, Population Risk, and Uniform Deviation Bound -/

/-- Noise-corrupted empirical risk
$\mathcal{S}_{\mathcal{T}}(\theta) = \frac{1}{\mathcal{T}} \sum_{i=1}^{\mathcal{T}}
\|\tilde{u}^p(i) - u^*_\theta\|_2^2$ for the bi-level inverse optimal control problem. -/
noncomputable def empiricalBilevelRisk {Ω ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (T : ℕ) (ω : Ω)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) : ℝ :=
  (T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω - innerOptInput K_p K_f z_ini θ‖ ^ 2

/-- Unapplied definitional unfolding of `empiricalBilevelRisk`. -/
theorem empiricalBilevelRisk_def {Ω ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (T : ℕ) (ω : Ω) :
    empiricalBilevelRisk K_p K_f z_ini u_obs T ω =
      fun θ ↦ (T : ℝ)⁻¹ *
        ∑ i ∈ Finset.range T, ‖u_obs i ω - innerOptInput K_p K_f z_ini θ‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `empiricalBilevelRisk`. -/
@[simp, grind =] theorem empiricalBilevelRisk_apply {Ω ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (T : ℕ) (ω : Ω)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ =
      (T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω - innerOptInput K_p K_f z_ini θ‖ ^ 2 := by
  rfl

/-- Population risk $\mathcal{S}(\theta) = \mathbb{E}[\|\tilde{u}^p - u^*_\theta\|_2^2]$ under the
data-generating probability measure $P$. -/
noncomputable def populationBilevelRisk {Ω ι_ini : Type*} [MeasurableSpace Ω] [Fintype ι_ini]
    {N m p : ℕ} (P : Measure Ω)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) : ℝ :=
  ∫ ω, ‖u₀ ω - innerOptInput K_p K_f z_ini θ‖ ^ 2 ∂P

/-- Unapplied definitional unfolding of `populationBilevelRisk`. -/
theorem populationBilevelRisk_def {Ω ι_ini : Type*} [MeasurableSpace Ω] [Fintype ι_ini]
    {N m p : ℕ} (P : Measure Ω)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m)) :
    populationBilevelRisk P K_p K_f z_ini u₀ =
      fun θ ↦ ∫ ω, ‖u₀ ω - innerOptInput K_p K_f z_ini θ‖ ^ 2 ∂P := by
  rfl

/-- Pointwise evaluation of `populationBilevelRisk`. -/
@[simp, grind =] theorem populationBilevelRisk_apply {Ω ι_ini : Type*} [MeasurableSpace Ω]
    [Fintype ι_ini] {N m p : ℕ} (P : Measure Ω)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    populationBilevelRisk P K_p K_f z_ini u₀ θ =
      ∫ ω, ‖u₀ ω - innerOptInput K_p K_f z_ini θ‖ ^ 2 ∂P := by
  rfl

/-- Optimal population risk $\inf_{\theta \in \mathcal{D}} \mathcal{S}(\theta)$ over the bounded
positive-definite parameter set `bilevelParamSet`. -/
noncomputable def optPopulationBilevelRisk {Ω ι_ini : Type*} [MeasurableSpace Ω] [Fintype ι_ini]
    {N m p : ℕ} (P : Measure Ω)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (ε_low ε_high : ℝ) : ℝ :=
  sInf (populationBilevelRisk P K_p K_f z_ini u₀ '' bilevelParamSet p m ε_low ε_high)

/-- Definitional unfolding of `optPopulationBilevelRisk`. -/
theorem optPopulationBilevelRisk_def {Ω ι_ini : Type*} [MeasurableSpace Ω] [Fintype ι_ini]
    {N m p : ℕ} (P : Measure Ω)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (ε_low ε_high : ℝ) :
    optPopulationBilevelRisk P K_p K_f z_ini u₀ ε_low ε_high =
      sInf (populationBilevelRisk P K_p K_f z_ini u₀ '' bilevelParamSet p m ε_low ε_high) := by
  rfl

private lemma integrable_of_integrable_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {u₀ : Ω → E} (hmeas : AEStronglyMeasurable u₀ P)
    (hsq : Integrable (fun ω ↦ ‖u₀ ω‖ ^ 2) P) : Integrable u₀ P := by
  refine ((integrable_const (1 : ℝ)).add hsq).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  change ‖u₀ ω‖ ≤ 1 + ‖u₀ ω‖ ^ 2
  nlinarith [sq_nonneg (‖u₀ ω‖ - 1), norm_nonneg (u₀ ω)]

/-- Quadratic expansion of the empirical risk for $T \neq 0$:
$\mathcal{S}_T(\theta) = \frac{1}{T} \sum_{i < T} \|\tilde{u}^p(i)\|_2^2 -
2 \langle \frac{1}{T} \sum_{i < T} \tilde{u}^p(i), u^*_\theta \rangle + \|u^*_\theta\|_2^2$. -/
theorem empiricalBilevelRisk_eq_expanded {Ω ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m))
    {T : ℕ} (hT : T ≠ 0) (ω : Ω)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ =
      ((T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2) -
        2 * ⟪(T : ℝ)⁻¹ • ∑ i ∈ Finset.range T, u_obs i ω,
          innerOptInput K_p K_f z_ini θ⟫_ℝ +
        ‖innerOptInput K_p K_f z_ini θ‖ ^ 2 := by
  let u := innerOptInput K_p K_f z_ini θ
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  rw [empiricalBilevelRisk_apply]
  have hsum : ∑ i ∈ Finset.range T, ‖u_obs i ω - u‖ ^ 2 =
      (∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2) -
        2 * ⟪∑ i ∈ Finset.range T, u_obs i ω, u⟫_ℝ + (T : ℝ) * ‖u‖ ^ 2 := by
    have hpt : ∀ i ∈ Finset.range T,
        ‖u_obs i ω - u‖ ^ 2 = ‖u_obs i ω‖ ^ 2 - 2 * ⟪u_obs i ω, u⟫_ℝ + ‖u‖ ^ 2 := fun i _ ↦
      norm_sub_sq_real (u_obs i ω) u
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← sum_inner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change (T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω - u‖ ^ 2 =
    ((T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2) -
      2 * ⟪(T : ℝ)⁻¹ • ∑ i ∈ Finset.range T, u_obs i ω, u⟫_ℝ + ‖u‖ ^ 2
  rw [hsum, real_inner_smul_left]
  field_simp [hT_ne]

/-- Quadratic expansion of the population risk under finite second moment
$\mathbb{E}[\|\tilde{u}^p\|_2^2] < \infty$:
$\mathcal{S}(\theta) = \mathbb{E}[\|\tilde{u}^p\|_2^2] -
2 \langle \mathbb{E}[\tilde{u}^p], u^*_\theta \rangle + \|u^*_\theta\|_2^2$. -/
theorem populationBilevelRisk_eq_expanded {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) {u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hmeas : AEStronglyMeasurable u₀ P) (hsq : Integrable (fun ω ↦ ‖u₀ ω‖ ^ 2) P)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    populationBilevelRisk P K_p K_f z_ini u₀ θ =
      (∫ ω, ‖u₀ ω‖ ^ 2 ∂P) -
        2 * ⟪∫ ω, u₀ ω ∂P, innerOptInput K_p K_f z_ini θ⟫_ℝ +
        ‖innerOptInput K_p K_f z_ini θ‖ ^ 2 := by
  let u := innerOptInput K_p K_f z_ini θ
  have hint : Integrable u₀ P := integrable_of_integrable_norm_sq hmeas hsq
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪u₀ ω, u⟫_ℝ) P := by
    have h1 : Integrable (fun ω ↦ 2 * innerSL ℝ u (u₀ ω)) P :=
      ((innerSL ℝ u).integrable_comp hint).const_mul 2
    have h2 : (fun ω ↦ 2 * ⟪u₀ ω, u⟫_ℝ) = fun ω ↦ 2 * innerSL ℝ u (u₀ ω) := by
      ext ω; exact congrArg (2 * ·) (real_inner_comm u (u₀ ω))
    rwa [h2]
  have hinner_eq : ∫ ω, ⟪u₀ ω, u⟫_ℝ ∂P = ⟪∫ ω, u₀ ω ∂P, u⟫_ℝ := by
    have h2 : (fun ω ↦ ⟪u₀ ω, u⟫_ℝ) = fun ω ↦ innerSL ℝ u (u₀ ω) := by
      ext ω; exact real_inner_comm u (u₀ ω)
    rw [h2, ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) hint]
    exact (real_inner_comm u (∫ ω, u₀ ω ∂P)).symm
  rw [populationBilevelRisk_apply]
  change ∫ ω, ‖u₀ ω - u‖ ^ 2 ∂P = (∫ ω, ‖u₀ ω‖ ^ 2 ∂P) - 2 * ⟪∫ ω, u₀ ω ∂P, u⟫_ℝ + ‖u‖ ^ 2
  have hpt : (fun ω ↦ ‖u₀ ω - u‖ ^ 2) =
      fun ω ↦ (‖u₀ ω‖ ^ 2 - 2 * ⟪u₀ ω, u⟫_ℝ) + ‖u‖ ^ 2 := by
    ext ω; exact norm_sub_sq_real (u₀ ω) u
  have hsub_int : Integrable (fun ω ↦ ‖u₀ ω‖ ^ 2 - 2 * ⟪u₀ ω, u⟫_ℝ) P := hsq.sub hinner_int
  rw [hpt, integral_add hsub_int (integrable_const _),
    integral_sub hsq hinner_int, integral_const_mul, hinner_eq, integral_const,
    probReal_univ, one_smul]

/-- Continuity of the empirical risk $\theta \mapsto \mathcal{S}_T(\theta)$ on `bilevelParamSet`. -/
theorem continuousOn_empiricalBilevelRisk {Ω ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (T : ℕ) (ω : Ω) :
    ContinuousOn (empiricalBilevelRisk K_p K_f z_ini u_obs T ω)
      (bilevelParamSet p m ε_low ε_high) := by
  intro θ hθ
  have hcont := continuousAt_innerOptInput K_p K_f z_ini
    (bilevelParamSet_subset_posDefParamCone hε hθ)
  have hsum : ∀ s : Finset ℕ, ContinuousAt
      (fun η ↦ ∑ i ∈ s, ‖u_obs i ω - innerOptInput K_p K_f z_ini η‖ ^ 2) θ := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simpa using continuousAt_const
    · intro a s' ha ih
      have heq : (fun η ↦ ∑ i ∈ insert a s', ‖u_obs i ω - innerOptInput K_p K_f z_ini η‖ ^ 2) =
          fun η ↦ ‖u_obs a ω - innerOptInput K_p K_f z_ini η‖ ^ 2 +
            ∑ i ∈ s', ‖u_obs i ω - innerOptInput K_p K_f z_ini η‖ ^ 2 := by
        ext η; exact Finset.sum_insert ha
      rw [heq]
      exact ((continuousAt_const.sub hcont).norm.pow 2).add ih
  rw [empiricalBilevelRisk_def]
  exact (continuousAt_const.mul (hsum (Finset.range T))).continuousWithinAt

/-- Continuity of the population risk $\theta \mapsto \mathcal{S}(\theta)$ on `bilevelParamSet`. -/
theorem continuousOn_populationBilevelRisk {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) {u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hmeas : AEStronglyMeasurable u₀ P) (hsq : Integrable (fun ω ↦ ‖u₀ ω‖ ^ 2) P) :
    ContinuousOn (populationBilevelRisk P K_p K_f z_ini u₀)
      (bilevelParamSet p m ε_low ε_high) := by
  have heq : populationBilevelRisk P K_p K_f z_ini u₀ = fun θ ↦
      (∫ ω, ‖u₀ ω‖ ^ 2 ∂P) -
        2 * ⟪∫ ω, u₀ ω ∂P, innerOptInput K_p K_f z_ini θ⟫_ℝ +
        ‖innerOptInput K_p K_f z_ini θ‖ ^ 2 := by
    ext θ; exact populationBilevelRisk_eq_expanded K_p K_f z_ini hmeas hsq θ
  rw [heq]
  intro θ hθ
  have hcont := continuousAt_innerOptInput K_p K_f z_ini
    (bilevelParamSet_subset_posDefParamCone hε hθ)
  have hinner : ContinuousAt (fun η ↦ ⟪∫ ω, u₀ ω ∂P, innerOptInput K_p K_f z_ini η⟫_ℝ) θ :=
    continuousAt_const.inner hcont
  exact ((continuousAt_const.sub (continuousAt_const.mul hinner)).add
    (hcont.norm.pow 2)).continuousWithinAt

/-- Existence of a global minimizer of the empirical risk on the compact parameter set
`bilevelParamSet`. -/
theorem exists_empiricalBilevelRisk_min {Ω ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (T : ℕ) (ω : Ω) :
    ∃ θ_hat ∈ bilevelParamSet p m ε_low ε_high,
      IsMinOn (empiricalBilevelRisk K_p K_f z_ini u_obs T ω)
        (bilevelParamSet p m ε_low ε_high) θ_hat :=
  (isCompact_bilevelParamSet p m ε_low ε_high).exists_isMinOn (bilevelParamSet_nonempty hle)
    (continuousOn_empiricalBilevelRisk hε K_p K_f z_ini u_obs T ω)

/-- Existence of a global minimizer of the population risk on the compact parameter set
`bilevelParamSet`. -/
theorem exists_populationBilevelRisk_min {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) {u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hmeas : AEStronglyMeasurable u₀ P) (hsq : Integrable (fun ω ↦ ‖u₀ ω‖ ^ 2) P) :
    ∃ θ₀ ∈ bilevelParamSet p m ε_low ε_high,
      IsMinOn (populationBilevelRisk P K_p K_f z_ini u₀)
        (bilevelParamSet p m ε_low ε_high) θ₀ :=
  (isCompact_bilevelParamSet p m ε_low ε_high).exists_isMinOn (bilevelParamSet_nonempty hle)
    (continuousOn_populationBilevelRisk hε K_p K_f z_ini hmeas hsq)

/-- Any global minimizer of the population risk over `bilevelParamSet` attains
`optPopulationBilevelRisk`. -/
theorem optPopulationBilevelRisk_eq_of_isMinOn {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m))
    {ε_low ε_high : ℝ}
    {θ₀ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ₀ : θ₀ ∈ bilevelParamSet p m ε_low ε_high)
    (hmin : IsMinOn (populationBilevelRisk P K_p K_f z_ini u₀)
      (bilevelParamSet p m ε_low ε_high) θ₀) :
    optPopulationBilevelRisk P K_p K_f z_ini u₀ ε_low ε_high =
      populationBilevelRisk P K_p K_f z_ini u₀ θ₀ := by
  rw [optPopulationBilevelRisk_def]
  have hne : (populationBilevelRisk P K_p K_f z_ini u₀ ''
      bilevelParamSet p m ε_low ε_high).Nonempty := ⟨_, θ₀, hθ₀, rfl⟩
  have hlb : BddBelow (populationBilevelRisk P K_p K_f z_ini u₀ ''
      bilevelParamSet p m ε_low ε_high) :=
    ⟨populationBilevelRisk P K_p K_f z_ini u₀ θ₀, fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hmin hθ⟩
  exact le_antisymm (csInf_le hlb ⟨θ₀, hθ₀, rfl⟩)
    (le_csInf hne fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hmin hθ)

/-- Exact uniform deviation bound between empirical risk and population risk over
`bilevelParamSet` for $T \neq 0$:
$|\mathcal{S}_T(\theta) - \mathcal{S}(\theta)| \le
|\frac{1}{T} \sum_{i < T} \|\tilde{u}^p(i)\|_2^2 - \mathbb{E}[\|\tilde{u}^p\|_2^2]| +
2 M \|\frac{1}{T} \sum_{i < T} \tilde{u}^p(i) - \mathbb{E}[\tilde{u}^p]\|_2$,
where $M = \underline{\varepsilon}^{-1} \bar{\varepsilon} \|K_f\|_2 \|K_p z_{\mathrm{ini}}\|_2$. -/
theorem abs_empirical_sub_population_le {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m))
    {u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hmeas : AEStronglyMeasurable u₀ P) (hsq : Integrable (fun ω ↦ ‖u₀ ω‖ ^ 2) P)
    {T : ℕ} (hT : T ≠ 0) (ω : Ω)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) :
    |empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ -
        populationBilevelRisk P K_p K_f z_ini u₀ θ| ≤
      |(T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2 - ∫ ω', ‖u₀ ω'‖ ^ 2 ∂P| +
        2 * (ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖) *
          ‖(T : ℝ)⁻¹ • ∑ i ∈ Finset.range T, u_obs i ω - ∫ ω', u₀ ω' ∂P‖ := by
  let u := innerOptInput K_p K_f z_ini θ
  let a := (T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2 - ∫ ω', ‖u₀ ω'‖ ^ 2 ∂P
  let b := (T : ℝ)⁻¹ • ∑ i ∈ Finset.range T, u_obs i ω - ∫ ω', u₀ ω' ∂P
  rw [empiricalBilevelRisk_eq_expanded K_p K_f z_ini u_obs hT ω θ,
    populationBilevelRisk_eq_expanded K_p K_f z_ini hmeas hsq θ]
  have hdiff : ((T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2 -
        2 * ⟪(T : ℝ)⁻¹ • ∑ i ∈ Finset.range T, u_obs i ω, u⟫_ℝ + ‖u‖ ^ 2) -
      ((∫ ω', ‖u₀ ω'‖ ^ 2 ∂P) - 2 * ⟪∫ ω', u₀ ω' ∂P, u⟫_ℝ + ‖u‖ ^ 2) =
      a - 2 * ⟪b, u⟫_ℝ := by
    have hlin : ⟪b, u⟫_ℝ = ⟪(T : ℝ)⁻¹ • ∑ i ∈ Finset.range T, u_obs i ω, u⟫_ℝ -
        ⟪∫ ω', u₀ ω' ∂P, u⟫_ℝ := inner_sub_left _ _ _
    dsimp only [a]; linarith
  rw [hdiff]
  have hcs : |2 * ⟪b, u⟫_ℝ| ≤
      2 * (ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖) *
        ‖b‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    have h1 : |⟪b, u⟫_ℝ| ≤ ‖b‖ * ‖u‖ := abs_real_inner_le_norm b u
    have h2 : ‖u‖ ≤ ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖ :=
      norm_innerOptInput_le hε K_p K_f z_ini hθ
    have h3 : ‖b‖ * ‖u‖ ≤ ‖b‖ * (ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f *
        ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg b)
    linarith
  exact (abs_sub a (2 * ⟪b, u⟫_ℝ)).trans (add_le_add le_rfl hcs)

/-! ### 2. Uniform Law of Large Numbers and Corollary 3 (Risk Consistency) -/

private noncomputable def riskDevBound {Ω ι_ini : Type*} [MeasurableSpace Ω] [Fintype ι_ini]
    {N m p : ℕ} (P : Measure Ω) (ε_low ε_high : ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (T : ℕ) (ω : Ω) : ℝ :=
  |(T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2 - ∫ ω', ‖u_obs 0 ω'‖ ^ 2 ∂P| +
    2 * (ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖) *
      ‖(T : ℝ)⁻¹ • ∑ i ∈ Finset.range T, u_obs i ω - ∫ ω', u_obs 0 ω' ∂P‖

private lemma aestronglyMeasurable_riskDevBound {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι_ini] {N m p : ℕ} (ε_low ε_high : ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) {u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (u_obs i) (u_obs 0) P P) (T : ℕ) :
    AEStronglyMeasurable (riskDevBound P ε_low ε_high K_p K_f z_ini u_obs T) P := by
  have hmeas : ∀ i, AEStronglyMeasurable (u_obs i) P :=
    fun i ↦ (hident i).aemeasurable_fst.aestronglyMeasurable
  have hsum_sq : AEStronglyMeasurable
      (fun ω ↦ ∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2) P :=
    (Finset.aestronglyMeasurable_sum (Finset.range T)
      (f := fun i ω ↦ ‖u_obs i ω‖ ^ 2) fun i _ ↦ (hmeas i).norm.pow 2).congr
      (Filter.Eventually.of_forall fun ω ↦ Finset.sum_apply ω _ _)
  have hsum_vec : AEStronglyMeasurable
      (fun ω ↦ ∑ i ∈ Finset.range T, u_obs i ω) P :=
    (Finset.aestronglyMeasurable_sum (Finset.range T)
      (f := fun i ω ↦ u_obs i ω) fun i _ ↦ hmeas i).congr
      (Filter.Eventually.of_forall fun ω ↦ Finset.sum_apply ω _ _)
  have hterm1 : AEStronglyMeasurable
      (fun ω ↦ |(T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2 -
        ∫ ω', ‖u_obs 0 ω'‖ ^ 2 ∂P|) P :=
    (((hsum_sq.const_mul (T : ℝ)⁻¹).sub aestronglyMeasurable_const).norm).congr
      (Filter.Eventually.of_forall fun ω ↦ Real.norm_eq_abs _)
  have hterm2 : AEStronglyMeasurable
      (fun ω ↦ 2 * (ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f *
        ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖) *
        ‖(T : ℝ)⁻¹ • ∑ i ∈ Finset.range T, u_obs i ω - ∫ ω', u_obs 0 ω' ∂P‖) P :=
    ((hsum_vec.const_smul (T : ℝ)⁻¹).sub aestronglyMeasurable_const).norm.const_mul _
  exact hterm1.add hterm2

private lemma tendsto_riskDevBound_ae {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) {u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hu_sq : Integrable (fun ω ↦ ‖u_obs 0 ω‖ ^ 2) P)
    (hindep : Pairwise fun i j ↦ u_obs i ⟂ᵢ[P] u_obs j)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (u_obs i) (u_obs 0) P P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun T ↦ riskDevBound P ε_low ε_high K_p K_f z_ini u_obs T ω)
      Filter.atTop (𝓝 0) := by
  have hmeas0 : AEStronglyMeasurable (u_obs 0) P := (hident 0).aemeasurable_fst.aestronglyMeasurable
  have hu_int : Integrable (u_obs 0) P := integrable_of_integrable_norm_sq hmeas0 hu_sq
  have hsq_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N × Fin m) ↦ ‖x‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  have hlaw_sq : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun T : ℕ ↦ (∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2) / (T : ℝ))
      Filter.atTop (𝓝 (∫ ω', ‖u_obs 0 ω'‖ ^ 2 ∂P)) :=
    ProbabilityTheory.strong_law_ae_real (fun i ω ↦ ‖u_obs i ω‖ ^ 2) hu_sq
      (fun i j hij ↦ (hindep hij).comp hsq_meas hsq_meas)
      (fun i ↦ (hident i).comp hsq_meas)
  have hlaw_vec : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ • ∑ i ∈ Finset.range T, u_obs i ω)
      Filter.atTop (𝓝 (∫ ω', u_obs 0 ω' ∂P)) :=
    ProbabilityTheory.strong_law_ae u_obs hu_int hindep hident
  filter_upwards [hlaw_sq, hlaw_vec] with ω hω_sq hω_vec
  have hterm1 : Filter.Tendsto
      (fun T : ℕ ↦ |(T : ℝ)⁻¹ * ∑ i ∈ Finset.range T, ‖u_obs i ω‖ ^ 2 -
        ∫ ω', ‖u_obs 0 ω'‖ ^ 2 ∂P|) Filter.atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hω_sq
    refine h1.congr fun T ↦ ?_
    rw [Real.norm_eq_abs, div_eq_inv_mul]
  have hterm2 : Filter.Tendsto
      (fun T : ℕ ↦ 2 * (ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f *
        ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖) *
        ‖(T : ℝ)⁻¹ • ∑ i ∈ Finset.range T, u_obs i ω - ∫ ω', u_obs 0 ω' ∂P‖)
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hω_vec).const_mul
      (2 * (ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖))
  simpa [riskDevBound] using hterm1.add hterm2

private lemma tendstoInMeasure_of_bound_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ → Ω → ℝ} (hB_meas : ∀ T, AEStronglyMeasurable (B T) P)
    (hB_ae : ∀ᵐ ω ∂P, Filter.Tendsto (fun T ↦ B T ω) Filter.atTop (𝓝 0))
    {X : ℕ → Ω → ℝ} {c C : ℝ} (hC : 0 < C)
    (hdom : ∀ T ≥ 1, ∀ ω, ‖X T ω - c‖ ≤ C * B T ω) :
    TendstoInMeasure P X Filter.atTop (fun _ ↦ c) := by
  have hB_prob : TendstoInMeasure P B Filter.atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae hB_meas hB_ae
  rw [tendstoInMeasure_iff_norm] at hB_prob ⊢
  intro ε hε
  have hB_ε := hB_prob (ε / C) (div_pos hε hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_ε
    (Filter.Eventually.of_forall fun _ ↦ zero_le)
    (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ measure_mono fun ω hω ↦ ?_⟩)
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  have h1 : ε ≤ C * B T ω := hω.trans (hdom T hT ω)
  have h2 : ε / C ≤ B T ω := (div_le_iff₀' hC).mpr h1
  exact h2.trans (le_abs_self (B T ω))

/-- Almost sure Uniform Law of Large Numbers for the bi-level risk over the compact parameter set
`bilevelParamSet`: $\sup_{\theta \in \mathcal{D}} |\mathcal{S}_T(\theta) - \mathcal{S}(\theta)|
\to 0$ almost surely as $T \to \infty$. -/
theorem ulln_bilevelRisk_ae {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) {u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hu_sq : Integrable (fun ω ↦ ‖u_obs 0 ω‖ ^ 2) P)
    (hindep : Pairwise fun i j ↦ u_obs i ⟂ᵢ[P] u_obs j)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (u_obs i) (u_obs 0) P P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun T ↦ sSup ((fun θ ↦ |empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ -
          populationBilevelRisk P K_p K_f z_ini (u_obs 0) θ|) ''
        bilevelParamSet p m ε_low ε_high))
      Filter.atTop (𝓝 0) := by
  have hmeas0 : AEStronglyMeasurable (u_obs 0) P := (hident 0).aemeasurable_fst.aestronglyMeasurable
  obtain ⟨θ₀, hθ₀⟩ := bilevelParamSet_nonempty (p := p) (m := m) hle
  filter_upwards [tendsto_riskDevBound_ae ε_low ε_high K_p K_f z_ini hu_sq hindep hident]
    with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω
    (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
  · have hT0 : T ≠ 0 := Nat.pos_iff_ne_zero.mp hT
    have hbdd : BddAbove ((fun θ ↦ |empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ -
        populationBilevelRisk P K_p K_f z_ini (u_obs 0) θ|) ''
        bilevelParamSet p m ε_low ε_high) :=
      ⟨riskDevBound P ε_low ε_high K_p K_f z_ini u_obs T ω,
        fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ abs_empirical_sub_population_le hε K_p K_f z_ini u_obs
          hmeas0 hu_sq hT0 ω hθ⟩
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩)
  · have hT0 : T ≠ 0 := Nat.pos_iff_ne_zero.mp hT
    exact csSup_le ⟨_, θ₀, hθ₀, rfl⟩ fun _ ⟨θ, hθ, hEq⟩ ↦
      hEq ▸ abs_empirical_sub_population_le hε K_p K_f z_ini u_obs hmeas0 hu_sq hT0 ω hθ

/-- Pointwise uniform almost sure convergence of the empirical risk to the population risk over
`bilevelParamSet`: almost surely, for every $\varepsilon > 0$, eventually in $T$ we have
$|\mathcal{S}_T(\theta) - \mathcal{S}(\theta)| < \varepsilon$ simultaneously for all
$\theta \in \mathcal{D}$. -/
theorem ulln_bilevelRisk_uniform_ae {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) {u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hu_sq : Integrable (fun ω ↦ ‖u_obs 0 ω‖ ^ 2) P)
    (hindep : Pairwise fun i j ↦ u_obs i ⟂ᵢ[P] u_obs j)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (u_obs i) (u_obs 0) P P) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ T in Filter.atTop,
      ∀ θ ∈ bilevelParamSet p m ε_low ε_high,
        |empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ -
          populationBilevelRisk P K_p K_f z_ini (u_obs 0) θ| < ε := by
  have hmeas0 : AEStronglyMeasurable (u_obs 0) P := (hident 0).aemeasurable_fst.aestronglyMeasurable
  filter_upwards [tendsto_riskDevBound_ae ε_low ε_high K_p K_f z_ini hu_sq hindep hident]
    with ω hω ε hε_pos
  have hev := (tendsto_order.mp hω).2 ε hε_pos
  filter_upwards [hev, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ hT⟩] with T hBT hT θ hθ
  exact (abs_empirical_sub_population_le hε K_p K_f z_ini u_obs hmeas0 hu_sq
    (Nat.pos_iff_ne_zero.mp hT) ω hθ).trans_lt hBT

/-- Uniform Law of Large Numbers in probability (`TendstoInMeasure`) for the bi-level risk over
`bilevelParamSet`: $\sup_{\theta \in \mathcal{D}} |\mathcal{S}_T(\theta) - \mathcal{S}(\theta)|
\xrightarrow{P} 0$. -/
theorem ulln_bilevelRisk_tendstoInMeasure {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) {u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hu_sq : Integrable (fun ω ↦ ‖u_obs 0 ω‖ ^ 2) P)
    (hindep : Pairwise fun i j ↦ u_obs i ⟂ᵢ[P] u_obs j)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (u_obs i) (u_obs 0) P P) :
    TendstoInMeasure P
      (fun T ω ↦ sSup ((fun θ ↦ |empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ -
          populationBilevelRisk P K_p K_f z_ini (u_obs 0) θ|) ''
        bilevelParamSet p m ε_low ε_high))
      Filter.atTop (fun _ ↦ (0 : ℝ)) := by
  have hmeas0 : AEStronglyMeasurable (u_obs 0) P := (hident 0).aemeasurable_fst.aestronglyMeasurable
  obtain ⟨θ₀, hθ₀⟩ := bilevelParamSet_nonempty (p := p) (m := m) hle
  refine tendstoInMeasure_of_bound_ae
    (aestronglyMeasurable_riskDevBound ε_low ε_high K_p K_f z_ini hident)
    (tendsto_riskDevBound_ae ε_low ε_high K_p K_f z_ini hu_sq hindep hident)
    one_pos fun T hT ω ↦ ?_
  have hT0 : T ≠ 0 := Nat.pos_iff_ne_zero.mp hT
  have hbdd : BddAbove ((fun θ ↦ |empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ -
      populationBilevelRisk P K_p K_f z_ini (u_obs 0) θ|) ''
      bilevelParamSet p m ε_low ε_high) :=
    ⟨riskDevBound P ε_low ε_high K_p K_f z_ini u_obs T ω,
      fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ abs_empirical_sub_population_le hε K_p K_f z_ini u_obs
        hmeas0 hu_sq hT0 ω hθ⟩
  have hnn : 0 ≤ sSup ((fun θ ↦ |empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ -
      populationBilevelRisk P K_p K_f z_ini (u_obs 0) θ|) ''
      bilevelParamSet p m ε_low ε_high) :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩)
  have hle_B : sSup ((fun θ ↦ |empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ -
      populationBilevelRisk P K_p K_f z_ini (u_obs 0) θ|) ''
      bilevelParamSet p m ε_low ε_high) ≤
      riskDevBound P ε_low ε_high K_p K_f z_ini u_obs T ω :=
    csSup_le ⟨_, θ₀, hθ₀, rfl⟩ fun _ ⟨θ, hθ, hEq⟩ ↦
      hEq ▸ abs_empirical_sub_population_le hε K_p K_f z_ini u_obs hmeas0 hu_sq hT0 ω hθ
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hnn, one_mul]
  exact hle_B

/-- Empirical risk minimizer excess-risk inequality: for any empirical minimizer $\hat{\theta}$ and
population minimizer $\theta_0$ in $\mathcal{D}$,
$0 \le \mathcal{S}(\hat{\theta}) - \mathcal{S}(\theta_0) \le
|\mathcal{S}_T(\hat{\theta}) - \mathcal{S}(\hat{\theta})| +
|\mathcal{S}_T(\theta_0) - \mathcal{S}(\theta_0)|$. -/
theorem populationBilevelRisk_erm_sub_le {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι_ini] {N m p : ℕ} {ε_low ε_high : ℝ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m))
    (u₀ : Ω → EuclideanSpace ℝ (Fin N × Fin m)) (T : ℕ) (ω : Ω)
    {θ_hat θ₀ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ_hat : θ_hat ∈ bilevelParamSet p m ε_low ε_high)
    (hθ₀ : θ₀ ∈ bilevelParamSet p m ε_low ε_high)
    (hmin_hat : IsMinOn (empiricalBilevelRisk K_p K_f z_ini u_obs T ω)
      (bilevelParamSet p m ε_low ε_high) θ_hat)
    (hmin₀ : IsMinOn (populationBilevelRisk P K_p K_f z_ini u₀)
      (bilevelParamSet p m ε_low ε_high) θ₀) :
    0 ≤ populationBilevelRisk P K_p K_f z_ini u₀ θ_hat -
        populationBilevelRisk P K_p K_f z_ini u₀ θ₀ ∧
      populationBilevelRisk P K_p K_f z_ini u₀ θ_hat -
        populationBilevelRisk P K_p K_f z_ini u₀ θ₀ ≤
        |empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ_hat -
          populationBilevelRisk P K_p K_f z_ini u₀ θ_hat| +
        |empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ₀ -
          populationBilevelRisk P K_p K_f z_ini u₀ θ₀| := by
  have h1 : populationBilevelRisk P K_p K_f z_ini u₀ θ₀ ≤
      populationBilevelRisk P K_p K_f z_ini u₀ θ_hat := hmin₀ hθ_hat
  have h2 : empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ_hat ≤
      empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ₀ := hmin_hat hθ₀
  refine ⟨sub_nonneg.mpr h1, ?_⟩
  linarith [neg_le_abs (empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ_hat -
      populationBilevelRisk P K_p K_f z_ini u₀ θ_hat),
    le_abs_self (empiricalBilevelRisk K_p K_f z_ini u_obs T ω θ₀ -
      populationBilevelRisk P K_p K_f z_ini u₀ θ₀)]

/-- Almost sure risk consistency of empirical risk minimizers for noisy BLO-IOC:
for any sequence $\hat{\theta}_T \in \arg\min_{\theta \in \mathcal{D}} \mathcal{S}_T(\theta)$,
$\mathcal{S}(\hat{\theta}_T) \to \min_{\theta \in \mathcal{D}} \mathcal{S}(\theta)$ almost surely
as $T \to \infty$. -/
theorem risk_consistency_ae {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) {u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hu_sq : Integrable (fun ω ↦ ‖u_obs 0 ω‖ ^ 2) P)
    (hindep : Pairwise fun i j ↦ u_obs i ⟂ᵢ[P] u_obs j)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (u_obs i) (u_obs 0) P P)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (hmem : ∀ T ω, θ_hat T ω ∈ bilevelParamSet p m ε_low ε_high)
    (hmin : ∀ T ω, IsMinOn (empiricalBilevelRisk K_p K_f z_ini u_obs T ω)
      (bilevelParamSet p m ε_low ε_high) (θ_hat T ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun T ↦ populationBilevelRisk P K_p K_f z_ini (u_obs 0) (θ_hat T ω))
      Filter.atTop (𝓝 (optPopulationBilevelRisk P K_p K_f z_ini (u_obs 0) ε_low ε_high)) := by
  have hmeas0 : AEStronglyMeasurable (u_obs 0) P := (hident 0).aemeasurable_fst.aestronglyMeasurable
  obtain ⟨θ₀, hθ₀, hmin₀⟩ :=
    exists_populationBilevelRisk_min hε hle K_p K_f z_ini hmeas0 hu_sq
  have hopt : optPopulationBilevelRisk P K_p K_f z_ini (u_obs 0) ε_low ε_high =
      populationBilevelRisk P K_p K_f z_ini (u_obs 0) θ₀ :=
    optPopulationBilevelRisk_eq_of_isMinOn K_p K_f z_ini (u_obs 0) hθ₀ hmin₀
  rw [hopt]
  filter_upwards [tendsto_riskDevBound_ae ε_low ε_high K_p K_f z_ini hu_sq hindep hident]
    with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2ω : Filter.Tendsto
      (fun T ↦ 2 * riskDevBound P ε_low ε_high K_p K_f z_ini u_obs T ω)
      Filter.atTop (𝓝 0) := by simpa using hω.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2ω
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
  have hT0 : T ≠ 0 := Nat.pos_iff_ne_zero.mp hT
  obtain ⟨hnn, hub⟩ := populationBilevelRisk_erm_sub_le K_p K_f z_ini u_obs (u_obs 0) T ω
    (hmem T ω) hθ₀ (hmin T ω) hmin₀
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h1 := abs_empirical_sub_population_le hε K_p K_f z_ini u_obs hmeas0 hu_sq hT0 ω (hmem T ω)
  have h2 := abs_empirical_sub_population_le hε K_p K_f z_ini u_obs hmeas0 hu_sq hT0 ω hθ₀
  dsimp only [riskDevBound]
  linarith

/-- Risk consistency in probability (`TendstoInMeasure`) of empirical risk minimizers for noisy
BLO-IOC: for any sequence $\hat{\theta}_T \in \arg\min_{\theta \in \mathcal{D}}
\mathcal{S}_T(\theta)$ (with no extra measurability assumption on $\hat{\theta}_T$),
$\mathcal{S}(\hat{\theta}_T) \xrightarrow{P} \min_{\theta \in \mathcal{D}} \mathcal{S}(\theta)$
as $T \to \infty$. -/
theorem risk_consistency_tendstoInMeasure {Ω ι_ini : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) {u_obs : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin m)}
    (hu_sq : Integrable (fun ω ↦ ‖u_obs 0 ω‖ ^ 2) P)
    (hindep : Pairwise fun i j ↦ u_obs i ⟂ᵢ[P] u_obs j)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (u_obs i) (u_obs 0) P P)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (hmem : ∀ T ω, θ_hat T ω ∈ bilevelParamSet p m ε_low ε_high)
    (hmin : ∀ T ω, IsMinOn (empiricalBilevelRisk K_p K_f z_ini u_obs T ω)
      (bilevelParamSet p m ε_low ε_high) (θ_hat T ω)) :
    TendstoInMeasure P
      (fun T ω ↦ populationBilevelRisk P K_p K_f z_ini (u_obs 0) (θ_hat T ω))
      Filter.atTop (fun _ ↦ optPopulationBilevelRisk P K_p K_f z_ini (u_obs 0) ε_low ε_high) := by
  have hmeas0 : AEStronglyMeasurable (u_obs 0) P := (hident 0).aemeasurable_fst.aestronglyMeasurable
  obtain ⟨θ₀, hθ₀, hmin₀⟩ :=
    exists_populationBilevelRisk_min hε hle K_p K_f z_ini hmeas0 hu_sq
  have hopt : optPopulationBilevelRisk P K_p K_f z_ini (u_obs 0) ε_low ε_high =
      populationBilevelRisk P K_p K_f z_ini (u_obs 0) θ₀ :=
    optPopulationBilevelRisk_eq_of_isMinOn K_p K_f z_ini (u_obs 0) hθ₀ hmin₀
  rw [hopt]
  refine tendstoInMeasure_of_bound_ae
    (aestronglyMeasurable_riskDevBound ε_low ε_high K_p K_f z_ini hident)
    (tendsto_riskDevBound_ae ε_low ε_high K_p K_f z_ini hu_sq hindep hident)
    (by positivity : (0 : ℝ) < 2) fun T hT ω ↦ ?_
  have hT0 : T ≠ 0 := Nat.pos_iff_ne_zero.mp hT
  obtain ⟨hnn, hub⟩ := populationBilevelRisk_erm_sub_le K_p K_f z_ini u_obs (u_obs 0) T ω
    (hmem T ω) hθ₀ (hmin T ω) hmin₀
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h1 := abs_empirical_sub_population_le hε K_p K_f z_ini u_obs hmeas0 hu_sq hT0 ω (hmem T ω)
  have h2 := abs_empirical_sub_population_le hε K_p K_f z_ini u_obs hmeas0 hu_sq hT0 ω hθ₀
  dsimp only [riskDevBound]
  linarith

/-! ### 3. Enumeration BLO-3DIOC ($\delta$-Nets, Global Optimality Bound, and Noiseless Recovery) -/

/-- A finite $\delta$-net $\mathcal{T}(\delta)$ of a subset $D$: a nonempty finite subset of $D$
covering every $\theta \in D$ within radius $\delta$. -/
def IsDeltaNet {E : Type*} [SeminormedAddCommGroup E] (D : Set E) (δ : ℝ)
    (grid : Finset E) : Prop :=
  (grid : Set E) ⊆ D ∧ grid.Nonempty ∧ ∀ θ ∈ D, ∃ t ∈ grid, ‖t - θ‖ ≤ δ

/-- Definitional unfolding of `IsDeltaNet`. -/
theorem isDeltaNet_def {E : Type*} [SeminormedAddCommGroup E] (D : Set E) (δ : ℝ)
    (grid : Finset E) :
    IsDeltaNet D δ grid =
      ((grid : Set E) ⊆ D ∧ grid.Nonempty ∧ ∀ θ ∈ D, ∃ t ∈ grid, ‖t - θ‖ ≤ δ) := by
  rfl

/-- Equivalence unfolding of `IsDeltaNet`. -/
@[simp, grind =] theorem isDeltaNet_iff {E : Type*} [SeminormedAddCommGroup E] (D : Set E)
    (δ : ℝ) (grid : Finset E) :
    IsDeltaNet D δ grid ↔
      (grid : Set E) ⊆ D ∧ grid.Nonempty ∧ ∀ θ ∈ D, ∃ t ∈ grid, ‖t - θ‖ ≤ δ := by
  rfl

/-- Equivalence between `IsDeltaNet` and the minimum-distance formulation
$\forall \theta \in D,\; \min_{t \in \mathcal{T}(\delta)} \|t - \theta\| \le \delta$. -/
theorem isDeltaNet_iff_inf'_le {E : Type*} [SeminormedAddCommGroup E] (D : Set E) (δ : ℝ)
    (grid : Finset E) :
    IsDeltaNet D δ grid ↔
      (grid : Set E) ⊆ D ∧ ∃ hne : grid.Nonempty,
        ∀ θ ∈ D, grid.inf' hne (fun t ↦ ‖t - θ‖) ≤ δ := by
  rw [isDeltaNet_iff]
  constructor
  · rintro ⟨hsub, hne, hcov⟩
    refine ⟨hsub, hne, fun θ hθ ↦ ?_⟩
    obtain ⟨t, ht, hle⟩ := hcov θ hθ
    exact (Finset.inf'_le (fun s ↦ ‖s - θ‖) ht).trans hle
  · rintro ⟨hsub, hne, hinf⟩
    refine ⟨hsub, hne, fun θ hθ ↦ ?_⟩
    obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf' hne (fun s ↦ ‖s - θ‖)
    exact ⟨t, ht, heq ▸ hinf θ hθ⟩

/-- Existence of a finite $\delta$-net on the compact parameter set `bilevelParamSet` whenever
$\underline{\varepsilon} \le \bar{\varepsilon}$ and $\delta > 0$. -/
theorem exists_deltaNet_bilevelParamSet {p m : ℕ} {ε_low ε_high δ : ℝ}
    (hle : ε_low ≤ ε_high) (hδ : 0 < δ) :
    ∃ grid : Finset (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)),
      IsDeltaNet (bilevelParamSet p m ε_low ε_high) δ grid := by
  have htb : TotallyBounded (bilevelParamSet p m ε_low ε_high) :=
    (isCompact_bilevelParamSet p m ε_low ε_high).totallyBounded
  obtain ⟨t, ht_sub, ht_fin, hcov⟩ :=
    EMetric.totallyBounded_iff'.mp htb (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨ht_fin.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact ht_sub (ht_fin.mem_toFinset.mp hx)
  · obtain ⟨θ₀, hθ₀⟩ := bilevelParamSet_nonempty (p := p) (m := m) hle
    obtain ⟨y, hy_t, _⟩ := Set.mem_iUnion₂.mp (hcov hθ₀)
    exact ⟨y, ht_fin.mem_toFinset.mpr hy_t⟩
  · intro θ hθ
    obtain ⟨y, hy_t, hy_ball⟩ := Set.mem_iUnion₂.mp (hcov hθ)
    refine ⟨y, ht_fin.mem_toFinset.mpr hy_t, ?_⟩
    rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hy_ball
    rw [dist_comm, dist_eq_norm] at hy_ball
    exact hy_ball.le

/-- Solution set $\mathcal{I}_3 = \arg\min\{\mathcal{S}(\theta) \mid \theta \in \mathcal{T}\}$
returned by the Enumeration BLO-3DIOC procedure on a finite candidate grid. -/
noncomputable def enumBLOSolutionSet {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))) :
    Set (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :=
  {θ | θ ∈ grid ∧ ∀ t ∈ grid,
    bilevelObjective K_p K_f z_ini u_tilde θ ≤ bilevelObjective K_p K_f z_ini u_tilde t}

/-- Definitional unfolding of `enumBLOSolutionSet`. -/
theorem enumBLOSolutionSet_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (grid : Finset (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))) :
    enumBLOSolutionSet K_p K_f z_ini u_tilde grid =
      {θ | θ ∈ grid ∧ ∀ t ∈ grid,
        bilevelObjective K_p K_f z_ini u_tilde θ ≤ bilevelObjective K_p K_f z_ini u_tilde t} := by
  rfl

/-- Membership characterization for `enumBLOSolutionSet`. -/
@[simp, grind =] theorem mem_enumBLOSolutionSet_iff {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {grid : Finset (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))}
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)} :
    θ ∈ enumBLOSolutionSet K_p K_f z_ini u_tilde grid ↔
      θ ∈ grid ∧ ∀ t ∈ grid,
        bilevelObjective K_p K_f z_ini u_tilde θ ≤ bilevelObjective K_p K_f z_ini u_tilde t := by
  rfl

/-- Nonemptiness of the enumeration solution set whenever the finite candidate grid is nonempty. -/
theorem enumBLOSolutionSet_nonempty {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {grid : Finset (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))}
    (hne : grid.Nonempty) :
    (enumBLOSolutionSet K_p K_f z_ini u_tilde grid).Nonempty := by
  obtain ⟨θ, hθ_mem, hθ_min⟩ :=
    Finset.exists_min_image grid (bilevelObjective K_p K_f z_ini u_tilde) hne
  exact ⟨θ, hθ_mem, hθ_min⟩

/-- Explicit global Lipschitz constant
$L_{\mathrm{obj}} = C_{l_u} \cdot (C_{j_{u\theta}} / \mu_j)$ for the upper-level objective
$\mathcal{S}(\theta) = \|\tilde{u} - u^*_\theta\|_2^2$ on `bilevelParamSet`. -/
noncomputable def bilevelObjectiveLipschitzConst {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) : ℝ :=
  upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde *
    (mixedGradNormBound ε_low ε_high K_p K_f z_ini / innerStrongConvexityConst ε_low)

/-- Definitional unfolding of `bilevelObjectiveLipschitzConst`. -/
theorem bilevelObjectiveLipschitzConst_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) :
    bilevelObjectiveLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde =
      upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde *
        (mixedGradNormBound ε_low ε_high K_p K_f z_ini / innerStrongConvexityConst ε_low) := by
  rfl

/-- Nonnegativity of `bilevelObjectiveLipschitzConst` whenever
$0 < \underline{\varepsilon} \le \bar{\varepsilon}$. -/
theorem bilevelObjectiveLipschitzConst_nonneg {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    0 ≤ bilevelObjectiveLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde := by
  rw [bilevelObjectiveLipschitzConst_def, upperLossGradBound_def, innerStrongConvexityConst_def]
  have hR := innerOptRadius_nonneg hε hle K_p K_f z_ini
  have hM := mixedGradNormBound_nonneg hε hle K_p K_f z_ini
  positivity

/-- Lipschitz continuity of the bi-level objective $\theta \mapsto \mathcal{S}(\theta)$ on
`bilevelParamSet` with explicit constant `bilevelObjectiveLipschitzConst`. -/
theorem abs_bilevelObjective_sub_le {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ₁ : θ₁ ∈ bilevelParamSet p m ε_low ε_high)
    (hθ₂ : θ₂ ∈ bilevelParamSet p m ε_low ε_high) :
    |bilevelObjective K_p K_f z_ini u_tilde θ₁ - bilevelObjective K_p K_f z_ini u_tilde θ₂| ≤
      bilevelObjectiveLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde * ‖θ₁ - θ₂‖ := by
  let u_tgt : EuclideanSpace ℝ (Fin N × Fin m) := WithLp.toLp 2 u_tilde
  let u₁ := innerOptInput K_p K_f z_ini θ₁
  let u₂ := innerOptInput K_p K_f z_ini θ₂
  have hsq_diff : bilevelObjective K_p K_f z_ini u_tilde θ₁ -
      bilevelObjective K_p K_f z_ini u_tilde θ₂ =
      (‖u_tgt - u₁‖ + ‖u_tgt - u₂‖) * (‖u_tgt - u₁‖ - ‖u_tgt - u₂‖) := by
    rw [bilevelObjective_apply, bilevelObjective_apply]; ring
  rw [hsq_diff, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    bilevelObjectiveLipschitzConst_def]
  have hsum : ‖u_tgt - u₁‖ + ‖u_tgt - u₂‖ ≤
      upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde := by
    rw [upperLossGradBound_def, innerOptRadius_def]
    have h1 : ‖u_tgt - u₁‖ ≤ ‖u_tgt‖ + ‖u₁‖ := norm_sub_le u_tgt u₁
    have h2 : ‖u_tgt - u₂‖ ≤ ‖u_tgt‖ + ‖u₂‖ := norm_sub_le u_tgt u₂
    have hr1 : ‖u₁‖ ≤ ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f *
        ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖ := norm_innerOptInput_le hε K_p K_f z_ini hθ₁
    have hr2 : ‖u₂‖ ≤ ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f *
        ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖ := norm_innerOptInput_le hε K_p K_f z_ini hθ₂
    linarith
  have hdiff_norm : |‖u_tgt - u₁‖ - ‖u_tgt - u₂‖| ≤ ‖u₁ - u₂‖ := by
    calc |‖u_tgt - u₁‖ - ‖u_tgt - u₂‖| ≤ ‖(u_tgt - u₁) - (u_tgt - u₂)‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖-(u₁ - u₂)‖ := by congr 1; abel
      _ = ‖u₁ - u₂‖ := norm_neg _
  have hlip : |‖u_tgt - u₁‖ - ‖u_tgt - u₂‖| ≤
      (mixedGradNormBound ε_low ε_high K_p K_f z_ini / innerStrongConvexityConst ε_low) *
        ‖θ₁ - θ₂‖ :=
    hdiff_norm.trans (norm_innerOptInput_sub_le hε K_p K_f z_ini hθ₁ hθ₂)
  calc (‖u_tgt - u₁‖ + ‖u_tgt - u₂‖) * |‖u_tgt - u₁‖ - ‖u_tgt - u₂‖|
      ≤ upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde *
          ((mixedGradNormBound ε_low ε_high K_p K_f z_ini / innerStrongConvexityConst ε_low) *
            ‖θ₁ - θ₂‖) :=
        mul_le_mul hsum hlip (abs_nonneg _)
          ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsum)
    _ = upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde *
          (mixedGradNormBound ε_low ε_high K_p K_f z_ini / innerStrongConvexityConst ε_low) *
          ‖θ₁ - θ₂‖ := by ring

/-- Global optimality error bound for Enumeration BLO-3DIOC over a finite $\delta$-net:
every $\hat{\theta} \in \mathcal{I}_3$ satisfies
$\mathcal{S}(\hat{\theta}) \le \mathcal{S}(\theta) + L_{\mathrm{obj}} \delta$ for all
$\theta \in \mathcal{D}$. -/
theorem bilevelObjective_enum_sub_opt_le {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high δ : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {grid : Finset (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))}
    (hnet : IsDeltaNet (bilevelParamSet p m ε_low ε_high) δ grid)
    {θ_hat θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hhat : θ_hat ∈ enumBLOSolutionSet K_p K_f z_ini u_tilde grid)
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) :
    bilevelObjective K_p K_f z_ini u_tilde θ_hat ≤
      bilevelObjective K_p K_f z_ini u_tilde θ +
        bilevelObjectiveLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde * δ := by
  obtain ⟨t, ht_grid, ht_dist⟩ := hnet.2.2 θ hθ
  have ht_D : t ∈ bilevelParamSet p m ε_low ε_high := hnet.1 ht_grid
  have hmin : bilevelObjective K_p K_f z_ini u_tilde θ_hat ≤
      bilevelObjective K_p K_f z_ini u_tilde t := hhat.2 t ht_grid
  have hlip := abs_bilevelObjective_sub_le hε K_p K_f z_ini u_tilde ht_D hθ
  have hL := bilevelObjectiveLipschitzConst_nonneg hε hle K_p K_f z_ini u_tilde
  have hmul : bilevelObjectiveLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde * ‖t - θ‖ ≤
      bilevelObjectiveLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde * δ :=
    mul_le_mul_of_nonneg_left ht_dist hL
  linarith [(abs_le.mp hlip).2]

/-- Convergence of Enumeration BLO-3DIOC to the global minimum of `bilevelObjective` over
`bilevelParamSet` as the grid resolution $\delta_k \to 0$. -/
theorem tendsto_bilevelObjective_enum_opt {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (δ : ℕ → ℝ) (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (grid : ℕ → Finset (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)))
    (hnet : ∀ k, IsDeltaNet (bilevelParamSet p m ε_low ε_high) (δ k) (grid k))
    (θ_hat : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (hhat : ∀ k, θ_hat k ∈ enumBLOSolutionSet K_p K_f z_ini u_tilde (grid k)) :
    Filter.Tendsto (fun k ↦ bilevelObjective K_p K_f z_ini u_tilde (θ_hat k)) Filter.atTop
      (𝓝 (sInf (bilevelObjective K_p K_f z_ini u_tilde '' bilevelParamSet p m ε_low ε_high))) := by
  obtain ⟨θ_star, hθ_star, hmin_star⟩ := exists_bilevelGlobalMin hε hle K_p K_f z_ini u_tilde
  have hsInf_eq : sInf (bilevelObjective K_p K_f z_ini u_tilde ''
      bilevelParamSet p m ε_low ε_high) = bilevelObjective K_p K_f z_ini u_tilde θ_star := by
    have hne : (bilevelObjective K_p K_f z_ini u_tilde ''
        bilevelParamSet p m ε_low ε_high).Nonempty := ⟨_, θ_star, hθ_star, rfl⟩
    have hlb : BddBelow (bilevelObjective K_p K_f z_ini u_tilde ''
        bilevelParamSet p m ε_low ε_high) :=
      ⟨bilevelObjective K_p K_f z_ini u_tilde θ_star, fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hmin_star θ hθ⟩
    exact le_antisymm (csInf_le hlb ⟨θ_star, hθ_star, rfl⟩)
      (le_csInf hne fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hmin_star θ hθ)
  rw [hsInf_eq]
  have htop : Filter.Tendsto (fun k ↦ bilevelObjective K_p K_f z_ini u_tilde θ_star +
      bilevelObjectiveLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde * δ k)
      Filter.atTop (𝓝 (bilevelObjective K_p K_f z_ini u_tilde θ_star)) := by
    simpa using tendsto_const_nhds.add
      (hδ.const_mul (bilevelObjectiveLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Filter.Eventually.of_forall fun k ↦ hmin_star (θ_hat k) ((hnet k).1 (hhat k).1))
    (Filter.Eventually.of_forall fun k ↦
      bilevelObjective_enum_sub_opt_le hε hle K_p K_f z_ini u_tilde (hnet k) (hhat k) hθ_star)

/-- Exact noiseless recovery ($\mathcal{I}_3 \subseteq \Theta$): in the noiseless identifiable
regime ($\mathrm{rank}(\tilde{\Phi}) = d - 1$ with positive-definite ground-truth weights
$(Q, R)$ generating $\tilde{u}$), whenever the finite grid $\mathcal{T} \subseteq \mathcal{D}$
contains at least one representative of the scaling-invariant set $\Theta(Q, R)$, every
$\hat{\theta} \in \mathcal{I}_3$ achieves zero objective loss $\mathcal{S}(\hat{\theta}) = 0$ and
recovers $(Q(\hat{\theta}), R(\hat{\theta})) \in \Theta(Q, R)$. -/
theorem enumBLOSolutionSet_subset_scalingInvariantSet {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hmp : 0 < m + p)
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hOpt : IsSimplifiedLQOptimal Q R K_p K_f z_ini u_tilde)
    (hRank : (simplifiedPhiMatrix K_p K_f z_ini u_tilde).rank =
      (p * (p + 1) / 2 + m * (m + 1) / 2) - 1)
    {grid : Finset (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))}
    (hgrid : (grid : Set _) ⊆ bilevelParamSet p m ε_low ε_high)
    (hproper : ∃ θ₀ ∈ grid,
      (symmQOfParam θ₀.ofLp, symmROfParam θ₀.ofLp) ∈ scalingInvariantSet Q R) :
    ∀ θ_hat ∈ enumBLOSolutionSet K_p K_f z_ini u_tilde grid,
      bilevelObjective K_p K_f z_ini u_tilde θ_hat = 0 ∧
        (symmQOfParam θ_hat.ofLp, symmROfParam θ_hat.ofLp) ∈ scalingInvariantSet Q R := by
  have hQs : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have hRs : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.1
  have hRes : simplifiedResidual Q R K_p K_f z_ini u_tilde = 0 :=
    (isSimplifiedLQOptimal_iff_simplifiedResidual_eq_zero hQ.posSemidef hR.posSemidef
      K_p K_f z_ini u_tilde).mp hOpt
  have hKer : Module.finrank ℝ
      (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1 :=
    (finrank_ker_simplifiedPhiMatrix_eq_one_iff_rank hmp K_p K_f z_ini u_tilde).mpr hRank
  obtain ⟨θ₀, hθ₀_grid, α₀, _, hpair⟩ := hproper
  obtain ⟨hQ₀, hR₀⟩ := Prod.mk.inj hpair
  have hRes₀ : simplifiedResidual (symmQOfParam θ₀.ofLp) (symmROfParam θ₀.ofLp)
      K_p K_f z_ini u_tilde = 0 := by
    rw [hQ₀, hR₀, ← simplifiedPhiMatrix_mulVec_weightVech (hQs.smul α₀) (hRs.smul α₀),
      weightVech_smul, Matrix.mulVec_smul, simplifiedPhiMatrix_mulVec_weightVech hQs hRs,
      hRes, smul_zero]
  have hcone₀ : θ₀ ∈ posDefParamCone p m :=
    bilevelParamSet_subset_posDefParamCone hε (hgrid hθ₀_grid)
  have hobj₀ : bilevelObjective K_p K_f z_ini u_tilde θ₀ = 0 :=
    (bilevelObjective_eq_zero_iff_simplifiedResidual_eq_zero K_p K_f z_ini u_tilde hcone₀).mpr hRes₀
  intro θ_hat hhat
  have hcone_hat : θ_hat ∈ posDefParamCone p m :=
    bilevelParamSet_subset_posDefParamCone hε (hgrid hhat.1)
  have hobj_hat : bilevelObjective K_p K_f z_ini u_tilde θ_hat = 0 :=
    le_antisymm ((hhat.2 θ₀ hθ₀_grid).trans_eq hobj₀)
      (bilevelObjective_nonneg K_p K_f z_ini u_tilde θ_hat)
  have hRes_hat : simplifiedResidual (symmQOfParam θ_hat.ofLp) (symmROfParam θ_hat.ofLp)
      K_p K_f z_ini u_tilde = 0 :=
    (bilevelObjective_eq_zero_iff_simplifiedResidual_eq_zero
      K_p K_f z_ini u_tilde hcone_hat).mp hobj_hat
  have hpd_hat := mem_posDefParamCone_iff.mp hcone_hat
  obtain ⟨α, hα_pos, hQ_eq, hR_eq⟩ :=
    simplified_identifiability hpd_hat.1 hpd_hat.2 hQ hR hRes_hat hRes hKer
  exact ⟨hobj_hat, α, hα_pos, Prod.ext hQ_eq hR_eq⟩

end Papers.arxiv_2409_10884
