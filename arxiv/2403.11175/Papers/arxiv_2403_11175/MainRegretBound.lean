module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11175.MDP
public import Papers.arxiv_2403_11175.AnalysisTools
public import Papers.arxiv_2403_11175.PSRLProcess
public import Papers.arxiv_2403_11175.PSRLCondIndep
public import Papers.arxiv_2403_11175.PSRLValueDecomp
public import Papers.arxiv_2403_11175.PSRLPosteriorVar
public import Papers.arxiv_2403_11175.VarianceAnalysis
public import Papers.arxiv_2403_11175.CumulativePotential
public import Papers.arxiv_2403_11175.RegretDecomposition

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Main Bayesian Regret Bounds and Lower-Bound Conjecture (`arXiv:2403.11175v1`)

Lean 4 formalization with standard axioms of the main prior-dependent Bayesian regret theorem,
prior-free specialization,
general adapted linear mixture MDP interaction specification, and open minimax/Bayesian
$\Omega(d H \sqrt{T \log T})$ lower-bound conjecture from
Yingru Li and Zhi-Quan Luo, *"Prior-dependent analysis of posterior sampling reinforcement learning
with function approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `Papers.arxiv_2403_11175.thm_inhomo_bayesian_regret`: prior-dependent Bayesian regret bound
  $\mathfrak{B}\Re(\mathrm{prior}, \mathrm{PSRL}, L) \le \sqrt{2 d H^3 L \sum_{h=0}^{H-1}
  \log \det(\mathbf{I} + L \boldsymbol{\Gamma}_{1, h})}$.
- `Papers.arxiv_2403_11175.rem_prior_free_logDet`,
  `Papers.arxiv_2403_11175.rem_prior_free`: bounded-norm log-determinant bound and prior-free
  regret corollary $\sqrt{2} d \sqrt{H^4 L \log(1 + L B^2)}$.
- `Papers.arxiv_2403_11175.IsLinearMixtureInteraction`,
  `Papers.arxiv_2403_11175.isLinearMixtureInteraction_of_isLinearMixturePSRL`,
  `Papers.arxiv_2403_11175.lowerBoundConjecture`: general adapted interaction predicate and
  open lower-bound conjecture expressed strictly as a `Prop`.

## Source correspondence

- `sections/statement.tex`:  (lines 35–43),
   (lines 48–54).
- `sections/sketch.tex`: Section `Put everything together` (lines 89–95).
- `appendix/lower-bound-conjecture.tex`: Conjecture (,
  lines 8–18).

## Formalization notes

See `Papers/arxiv_2403_11175/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Integrability and Potential Helpers -/

section Helpers

variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

private lemma integrable_optExpectedVal
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] :
    Integrable (fun ω ↦ optExpectedVal (M_lin (fun h ↦ θStar h ω))) P := by
  obtain ⟨optPol, hopt_pol, hopt_meas⟩ := hPSRL.exists_optPol
  have hθ : Measurable (fun ω h ↦ θStar h ω) := measurable_pi_iff.mpr hPSRL.measurable_θStar
  have heq : (fun ω ↦ optExpectedVal (M_lin (fun h ↦ θStar h ω))) =
      fun ω ↦ ∫ s₀, valFun (M_lin (fun h ↦ θStar h ω))
        (evalPol (optPol (fun h ↦ θStar h ω))) 0 s₀ ∂(M_lin 0).initDist := by
    ext ω
    rw [optExpectedVal_eq_of_isOptimalPolicy _ (hopt_pol _), expectedVal_def,
      hPSRL.initDist_eq _ 0]
  have hm := measurable_valFun_of_isLinearMixture ν φ hPSRL.measurable_φ M_lin
    hPSRL.reward_eq evalPol hPSRL.measurable_evalPol m₀ hθ (hopt_meas.comp hθ)
    hPSRL.isLinearMixtureKernel_θStar 0
  rw [heq]
  refine Integrable.mono' (integrable_const (H : ℝ))
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hmem := expectedVal_mem_Icc (M_lin (fun h ↦ θStar h ω))
    (evalPol (optPol (fun h ↦ θStar h ω)))
  rw [← hPSRL.initDist_eq (fun h ↦ θStar h ω) 0, ← expectedVal_def, Real.norm_of_nonneg hmem.1]
  exact hmem.2

private lemma integrable_expectedVal_θHat
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) :
    Integrable (fun ω ↦ expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) P := by
  have heq : (fun ω ↦ expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) =
      fun ω ↦ ∫ s₀, valFun (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) 0 s₀
        ∂(M_lin 0).initDist := by
    ext ω; rw [expectedVal_def, hPSRL.initDist_eq _ 0]
  have hm := measurable_valFun_of_isLinearMixture ν φ hPSRL.measurable_φ M_lin hPSRL.reward_eq
    evalPol hPSRL.measurable_evalPol m₀ (measurable_pi_iff.mpr (hPSRL.measurable_θHat ℓ))
    (hPSRL.measurable_π ℓ) (hPSRL.isLinearMixtureKernel_θHat ℓ) 0
  rw [heq]
  refine Integrable.mono' (integrable_const (H : ℝ))
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hmem := expectedVal_mem_Icc (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))
  rw [← hPSRL.initDist_eq (fun h ↦ θHat ℓ h ω) 0, ← expectedVal_def, Real.norm_of_nonneg hmem.1]
  exact hmem.2

private lemma integrable_expectedVal_θStar
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) :
    Integrable (fun ω ↦ expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) P := by
  have heq : (fun ω ↦ expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) =
      fun ω ↦ ∫ s₀, valFun (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω)) 0 s₀
        ∂(M_lin 0).initDist := by
    ext ω; rw [expectedVal_def, hPSRL.initDist_eq _ 0]
  have hm := measurable_valFun_of_isLinearMixture ν φ hPSRL.measurable_φ M_lin hPSRL.reward_eq
    evalPol hPSRL.measurable_evalPol m₀ (measurable_pi_iff.mpr hPSRL.measurable_θStar)
    (hPSRL.measurable_π ℓ) hPSRL.isLinearMixtureKernel_θStar 0
  rw [heq]
  refine Integrable.mono' (integrable_const (H : ℝ))
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hmem := expectedVal_mem_Icc (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))
  rw [← hPSRL.initDist_eq (fun h ↦ θStar h ω) 0, ← expectedVal_def, Real.norm_of_nonneg hmem.1]
  exact hmem.2

private lemma clipped_horizon_pot_props
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hθ_lp : ∀ j, MemLp (θStar j) 2 P) (ℓ : Fin L) (j : Fin H) :
    let pot : Ω → ℝ := fun ω ↦
      min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
          ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
            (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp)) /
        clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j ω)
    Integrable pot P ∧ (∀ᵐ ω ∂P, 0 ≤ pot ω) := by
  let mFun : Unit → MeasurableSpace Ω := fun _ ↦ augHist s a π Vhat ℓ.castSucc
  let X := valueCorFeatHist ν φ evalVal Vhat s a ℓ j
  let Γ := postCov P θStar s a π Vhat ℓ.castSucc j
  let Q : Ω → ℝ := fun ω ↦ (X ω).ofLp ⬝ᵥ ((Γ ω).mulVec (X ω).ofLp)
  let σ₂ : Ω → ℝ := clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j
  have hX_meas : Measurable X :=
    (measurable_valueCorFeatHist hPSRL ℓ j).mono (hPSRL.stageHist_le ℓ j.castSucc) le_rfl
  have hΓ_meas : Measurable Γ :=
    (measurable_condCovMatrix P (mFun ()) (θStar j) (θStar j)).mono
      (hPSRL.augHist_le ℓ.castSucc) le_rfl
  have hQ_meas : Measurable Q := by
    have hsum : Q = fun ω ↦ ∑ i : Fin d, ∑ k : Fin d, X ω i * (Γ ω i k * X ω k) := by
      ext ω; simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hX_meas).mul
        (((Matrix.measurable_apply (i := i) (j := k)).comp hΓ_meas).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k).measurable.comp hX_meas))
  have hσ_meas : Measurable σ₂ :=
    ((stronglyMeasurable_condExp.measurable.mono (hPSRL.stageHist_le ℓ j.castSucc)
      le_rfl).max measurable_const)
  have hpot_meas : Measurable (fun ω ↦ min 1 (Q ω / σ₂ ω)) :=
    measurable_const.min (hQ_meas.div hσ_meas)
  have hQ_nn : ∀ᵐ ω ∂P, 0 ≤ Q ω := by
    have hpsd : ∀ᵐ ω ∂P, (Γ ω).PosSemidef := by
      simpa only [Γ, postCov_def] using posSemidef_condCovMatrix_ae (m := mFun ()) (hθ_lp j)
    filter_upwards [hpsd] with ω hω
    simpa only [Q, star_trivial] using hω.dotProduct_mulVec_nonneg (X ω).ofLp
  have hσ_nn : ∀ ω, 0 ≤ σ₂ ω := fun ω ↦ by
    dsimp only [σ₂]
    rw [clippedStageStdSq_def]
    exact le_trans (sq_nonneg _) (le_max_right _ _)
  have hpot_nn : ∀ᵐ ω ∂P, 0 ≤ min 1 (Q ω / σ₂ ω) := by
    filter_upwards [hQ_nn] with ω hQω
    exact le_min zero_le_one (div_nonneg hQω (hσ_nn ω))
  refine ⟨?_, hpot_nn⟩
  refine Integrable.mono' (integrable_const (1 : ℝ)) hpot_meas.aestronglyMeasurable ?_
  filter_upwards [hpot_nn] with ω hnn
  rw [Real.norm_of_nonneg hnn]
  exact min_le_left _ _

end Helpers

/-! ### 2. Main Prior-Dependent and Prior-Free Bayesian Regret Theorems -/

section MainTheorems

/-- **Prior-dependent Bayesian regret bound** (,
`sections/statement.tex:35-43`): for any linear mixture PSRL process interacting with a
time-inhomogeneous linear mixture MDP satisfying `AsmpFeature`, `AsmpMutualIndependence`, and
square-integrable `θStar`,
$$\mathfrak{B}\Re(\mathrm{prior}, \mathrm{PSRL}, L) \le \sqrt{2 d H^3 L \sum_{h=0}^{H-1}
\log \det(\mathbf{I} + L \boldsymbol{\Gamma}_{1, h})}.$$ -/
theorem thm_inhomo_bayesian_regret
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S}
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hIndep : AsmpMutualIndependence P θStar)
    (hθ_lp : ∀ j, MemLp (θStar j) 2 P) :
    bayesianRegret M_lin θStar (fun ℓ ω ↦ evalPol (π ℓ ω)) P ≤
      Real.sqrt (2 * (d : ℝ) * (H : ℝ) ^ 3 * (L : ℝ) *
        ∑ h : Fin H, potentialLogDet (priorCov P θStar h) L) := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · obtain ⟨optPol, hopt_pol, _⟩ := hPSRL.exists_optPol
    have hzero : ∀ ω, ∑ ℓ : Fin L,
        episodeRegret M_lin θStar (fun ω' ↦ evalPol (π ℓ ω')) ω = 0 := fun ω ↦ by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [episodeRegret_def, optExpectedVal_eq_of_isOptimalPolicy _ (hopt_pol _)]
      simp [expectedVal_def, valFun_horizon]
    rw [bayesianRegret_def]
    simp_rw [hzero, integral_zero]
    exact Real.sqrt_nonneg _
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hopt_int : Integrable (fun ω ↦ optExpectedVal (M_lin (fun h ↦ θStar h ω))) P :=
    integrable_optExpectedVal hPSRL
  have hhat_int : ∀ ℓ : Fin L,
      Integrable (fun ω ↦ expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) P :=
    integrable_expectedVal_θHat hPSRL
  have hstar_int : ∀ ℓ : Fin L,
      Integrable (fun ω ↦ expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) P :=
    integrable_expectedVal_θStar hPSRL
  have hpess_zero : ∀ ℓ : Fin L,
      ∫ ω, (optExpectedVal (M_lin (fun h ↦ θStar h ω)) -
        expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) ∂P = 0 := fun ℓ ↦ by
    calc ∫ ω, (optExpectedVal (M_lin (fun h ↦ θStar h ω)) -
          expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) ∂P
        = ∫ ω, P[fun ω' ↦ optExpectedVal (M_lin (fun h ↦ θStar h ω')) -
              expectedVal (M_lin (fun h ↦ θHat ℓ h ω')) (evalPol (π ℓ ω')) |
            augHist s a π Vhat ℓ.castSucc] ω ∂P :=
          (integral_condExp (hPSRL.augHist_le ℓ.castSucc)).symm
      _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae (pessimism_vanishing hPSRL ℓ)
      _ = 0 := by simp
  have hreg_eq : bayesianRegret M_lin θStar (fun ℓ ω ↦ evalPol (π ℓ ω)) P =
      ∫ ω, ∑ ℓ : Fin L, (expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
        expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) ∂P := by
    rw [bayesianRegret_def]
    simp_rw [episodeRegret_def]
    have h1 : ∀ ℓ : Fin L, Integrable (fun ω ↦ optExpectedVal (M_lin (fun h ↦ θStar h ω)) -
        expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) P :=
      fun ℓ ↦ hopt_int.sub (hstar_int ℓ)
    have h2 : ∀ ℓ : Fin L, Integrable (fun ω ↦
        expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
          expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) P :=
      fun ℓ ↦ (hhat_int ℓ).sub (hstar_int ℓ)
    rw [integral_finsetSum _ fun ℓ _ ↦ h1 ℓ, integral_finsetSum _ fun ℓ _ ↦ h2 ℓ]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hsplit : (fun ω ↦ optExpectedVal (M_lin (fun h ↦ θStar h ω)) -
        expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω))) =
        (fun ω ↦ (optExpectedVal (M_lin (fun h ↦ θStar h ω)) -
          expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) +
          (expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) -
            expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (π ℓ ω)))) := by
      ext ω; ring
    have h1' : Integrable (fun ω ↦ optExpectedVal (M_lin (fun h ↦ θStar h ω)) -
        expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) P :=
      hopt_int.sub (hhat_int ℓ)
    rw [hsplit, integral_add h1' (h2 ℓ), hpess_zero ℓ, zero_add]
  let Q : Fin L → Fin H → Ω → ℝ := fun ℓ j ω ↦
    (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp ⬝ᵥ
      ((postCov P θStar s a π Vhat ℓ.castSucc j ω).mulVec
        (valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω).ofLp)
  let σ₂ : Fin L → Fin H → Ω → ℝ := fun ℓ j ω ↦
    clippedStageStdSq P θStar evalVal Vhat π s a (H : ℝ) ℓ j ω
  let pot : Fin L → Fin H → Ω → ℝ := fun ℓ j ω ↦ min 1 (Q ℓ j ω / σ₂ ℓ j ω)
  let Vsum : ℝ := ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, σ₂ ℓ j ω ∂P
  let Psum : ℝ := ∫ ω, ∑ ℓ : Fin L, ∑ j : Fin H, pot ℓ j ω ∂P
  have hV_nn : 0 ≤ Vsum := integral_nonneg fun ω ↦
    Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦ by
      dsimp only [σ₂]
      rw [clippedStageStdSq_def]
      exact le_trans (sq_nonneg _) (le_max_right _ _)
  have hV_le : Vsum ≤ (L : ℝ) * (H : ℝ) ^ 3 := prop_sum_virtual_value_variance_horizon hPSRL
  have hpot_int : ∀ ℓ j, Integrable (pot ℓ j) P := fun ℓ j ↦
    (clipped_horizon_pot_props hPSRL hθ_lp ℓ j).1
  have hpot_nn : ∀ ℓ j, ∀ᵐ ω ∂P, 0 ≤ pot ℓ j ω := fun ℓ j ↦
    (clipped_horizon_pot_props hPSRL hθ_lp ℓ j).2
  have hP_nn : 0 ≤ Psum := by
    refine integral_nonneg_of_ae ?_
    have hall : ∀ p : Fin L × Fin H, ∀ᵐ ω ∂P, 0 ≤ pot p.1 p.2 ω :=
      fun p ↦ hpot_nn p.1 p.2
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    exact Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦ hω (ℓ, j)
  have hP_eq_swap : Psum = ∑ j : Fin H, ∫ ω, ∑ ℓ : Fin L, pot ℓ j ω ∂P := by
    have hint_inner : ∀ ℓ : Fin L, Integrable (fun ω ↦ ∑ j : Fin H, pot ℓ j ω) P := fun ℓ ↦
      integrable_finsetSum _ fun j _ ↦ hpot_int ℓ j
    have hint_outer : ∀ j : Fin H, Integrable (fun ω ↦ ∑ ℓ : Fin L, pot ℓ j ω) P := fun j ↦
      integrable_finsetSum _ fun ℓ _ ↦ hpot_int ℓ j
    calc Psum
        = ∑ ℓ : Fin L, ∫ ω, ∑ j : Fin H, pot ℓ j ω ∂P :=
          integral_finsetSum _ fun ℓ _ ↦ hint_inner ℓ
      _ = ∑ ℓ : Fin L, ∑ j : Fin H, ∫ ω, pot ℓ j ω ∂P :=
          Finset.sum_congr rfl fun ℓ _ ↦ integral_finsetSum _ fun j _ ↦ hpot_int ℓ j
      _ = ∑ j : Fin H, ∑ ℓ : Fin L, ∫ ω, pot ℓ j ω ∂P := Finset.sum_comm
      _ = ∑ j : Fin H, ∫ ω, ∑ ℓ : Fin L, pot ℓ j ω ∂P :=
          Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun ℓ _ ↦ hpot_int ℓ j).symm
  have hP_le : Psum ≤ 2 * ∑ j : Fin H, potentialLogDet (priorCov P θStar j) L := by
    rw [hP_eq_swap, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcp := prop_cumulative_potential hPSRL hfeat hIndep hθ_lp hH_pos j
    rwa [mul_div_cancel_right₀ (L : ℝ) (pow_ne_zero 2 hH_pos.ne')] at hcp
  have hlogdet_sum_nn : 0 ≤ 2 * ∑ j : Fin H, potentialLogDet (priorCov P θStar j) L :=
    hP_nn.trans hP_le
  have hrad_le : (d : ℝ) * Vsum * Psum ≤
      2 * (d : ℝ) * (H : ℝ) ^ 3 * (L : ℝ) *
        ∑ j : Fin H, potentialLogDet (priorCov P θStar j) L := by
    calc (d : ℝ) * Vsum * Psum
        ≤ (d : ℝ) * ((L : ℝ) * (H : ℝ) ^ 3) *
            (2 * ∑ j : Fin H, potentialLogDet (priorCov P θStar j) L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hV_le (Nat.cast_nonneg d)) hP_le hP_nn
            (mul_nonneg (Nat.cast_nonneg d)
              (mul_nonneg (Nat.cast_nonneg L) (pow_nonneg hH_pos.le 3)))
      _ = 2 * (d : ℝ) * (H : ℝ) ^ 3 * (L : ℝ) *
            ∑ j : Fin H, potentialLogDet (priorCov P θStar j) L := by ring
  rw [hreg_eq]
  exact (prop_regret_decompose_val hPSRL hfeat hIndep hθ_lp).trans (Real.sqrt_le_sqrt hrad_le)

/-- Bounded-norm log-determinant bound (, `sections/statement.tex:50`):
under `AsmpBoundedNorm P θStar B` and measurability of `θStar`,
$\log \det(\mathbf{I} + d L \boldsymbol{\Gamma}_{1, h}) \le d \log(1 + d L B^2)$. -/
theorem rem_prior_free_logDet
    {Ω : Type*} [MeasurableSpace Ω] {H d L : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hmeas : ∀ j, Measurable (θStar j)) (hbdd : AsmpBoundedNorm P θStar B) (h : Fin H) :
    potentialLogDet (priorCov P θStar h) ((d : ℝ) * L) ≤
      (d : ℝ) * Real.log (1 + (d : ℝ) * L * B ^ 2) := by
  obtain ⟨hpsd, _, _, hle⟩ := fact_bounded hmeas hbdd h
  exact potentialLogDet_le_priorFree hpsd (by positivity) (sq_nonneg B) hle

/-- **Prior-free Bayesian regret bound** (,
`sections/statement.tex:48-54`): if `AsmpBoundedNorm P θStar B` holds in addition to the hypotheses
of `thm_inhomo_bayesian_regret`, then
$$\mathfrak{B}\Re(\mathrm{prior}, \mathrm{PSRL}, L) \le
\sqrt{2} \, d \sqrt{H^4 L \log(1 + L B^2)}.$$ -/
theorem rem_prior_free
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S}
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    {B : ℝ}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (hfeat : AsmpFeature ν φ) (hIndep : AsmpMutualIndependence P θStar)
    (hbdd : AsmpBoundedNorm P θStar B) :
    bayesianRegret M_lin θStar (fun ℓ ω ↦ evalPol (π ℓ ω)) P ≤
      Real.sqrt 2 * (d : ℝ) *
        Real.sqrt ((H : ℝ) ^ 4 * (L : ℝ) * Real.log (1 + (L : ℝ) * B ^ 2)) := by
  have hθ_lp : ∀ j, MemLp (θStar j) 2 P := memLp_of_asmpBoundedNorm hPSRL.measurable_θStar hbdd
  have hlog_nn : 0 ≤ Real.log (1 + (L : ℝ) * B ^ 2) :=
    Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) L, sq_nonneg B])
  have hbound := thm_inhomo_bayesian_regret hPSRL hfeat hIndep hθ_lp
  have hsum_le : ∑ h : Fin H, potentialLogDet (priorCov P θStar h) L ≤
      (H : ℝ) * ((d : ℝ) * Real.log (1 + (L : ℝ) * B ^ 2)) := by
    calc ∑ h : Fin H, potentialLogDet (priorCov P θStar h) L
        ≤ ∑ _h : Fin H, (d : ℝ) * Real.log (1 + (L : ℝ) * B ^ 2) := by
          refine Finset.sum_le_sum fun h _ ↦ ?_
          obtain ⟨hpsd, _, _, hle⟩ := fact_bounded hPSRL.measurable_θStar hbdd h
          exact potentialLogDet_le_priorFree hpsd (Nat.cast_nonneg L) (sq_nonneg B) hle
      _ = (H : ℝ) * ((d : ℝ) * Real.log (1 + (L : ℝ) * B ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hrad_le :
      2 * (d : ℝ) * (H : ℝ) ^ 3 * (L : ℝ) * ∑ h : Fin H, potentialLogDet (priorCov P θStar h) L ≤
        2 * (d : ℝ) ^ 2 * ((H : ℝ) ^ 4 * (L : ℝ) * Real.log (1 + (L : ℝ) * B ^ 2)) := by
    calc 2 * (d : ℝ) * (H : ℝ) ^ 3 * (L : ℝ) *
          ∑ h : Fin H, potentialLogDet (priorCov P θStar h) L
        ≤ 2 * (d : ℝ) * (H : ℝ) ^ 3 * (L : ℝ) *
            ((H : ℝ) * ((d : ℝ) * Real.log (1 + (L : ℝ) * B ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * (d : ℝ) ^ 2 * ((H : ℝ) ^ 4 * (L : ℝ) * Real.log (1 + (L : ℝ) * B ^ 2)) := by
          ring
  have hsqrt_eq :
      Real.sqrt (2 * (d : ℝ) ^ 2 * ((H : ℝ) ^ 4 * (L : ℝ) * Real.log (1 + (L : ℝ) * B ^ 2))) =
        Real.sqrt 2 * (d : ℝ) *
          Real.sqrt ((H : ℝ) ^ 4 * (L : ℝ) * Real.log (1 + (L : ℝ) * B ^ 2)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (Nat.cast_nonneg d)]
  exact hbound.trans ((Real.sqrt_le_sqrt hrad_le).trans_eq hsqrt_eq)

end MainTheorems

/-! ### 3. General Adapted Interaction and Lower-Bound Conjecture -/

section LowerBoundConjecture

private lemma stronglyMeasurable_inner_valueCorFeat_m {S A Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [m : MeasurableSpace Ω] {H d : ℕ}
    {ν : Measure S} [SFinite ν]
    (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2))
    (g : S → ℝ) (hg : Measurable g) (h : Fin H)
    (θ : Ω → EuclideanSpace ℝ (Fin d)) (s : Ω → S) (a : Ω → A)
    (hθ : Measurable θ) (hs : Measurable s) (ha : Measurable a) :
    StronglyMeasurable (fun ω ↦ ⟪θ ω, valueCorFeat ν φ g h (s ω) (a ω)⟫_ℝ) :=
  ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
    (hθ.prodMk ((measurable_valueCorFeat_prod ν φ hφ h hg).comp
      (hs.prodMk ha)))).stronglyMeasurable

/-- Adapted interaction specification for an arbitrary (possibly randomized) online RL algorithm
interacting over `L` episodes with a time-inhomogeneous linear mixture MDP family `M_lin`. -/
@[expose]
def IsLinearMixtureInteraction {S A Ω 𝒰 Pol : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [m₀ : MeasurableSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSpace Pol]
    {L H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (evalPol : Pol → DetPolicy S A H)
    (P : Measure Ω)
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (U : Fin L → Ω → 𝒰)
    (π : Fin L → Ω → Pol)
    (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) : Prop :=
  (∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2)) ∧
  (∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2)) ∧
  (∀ h, Measurable (θStar h)) ∧
  (∀ ℓ, Measurable (U ℓ)) ∧
  (∀ ℓ, Measurable (π ℓ)) ∧
  (∀ ℓ j, Measurable (s ℓ j)) ∧
  (∀ ℓ h, Measurable (a ℓ h)) ∧
  (∀ θ₁ θ₂ : Fin H → EuclideanSpace ℝ (Fin d),
    (M_lin θ₁).reward = (M_lin θ₂).reward ∧ (M_lin θ₁).initDist = (M_lin θ₂).initDist) ∧
  (∀ ω, IsLinearMixtureKernel ν φ (M_lin (fun h ↦ θStar h ω)) (fun h ↦ θStar h ω)) ∧
  (∀ ℓ h ω, a ℓ h ω = (evalPol (π ℓ ω)).act h (s ℓ h.castSucc ω)) ∧
  (∀ ℓ : Fin L, IndepFun (U ℓ)
    (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω)) P) ∧
  (∀ ℓ, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
    MeasurableSpace.comap (U ℓ) inferInstance] (π ℓ)) ∧
  (∀ ℓ : Fin L, IndepFun (s ℓ 0)
    (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω,
      algHistMap U ℓ.castSucc ω, U ℓ ω)) P) ∧
  (∀ (ℓ : Fin L) (θ : Fin H → EuclideanSpace ℝ (Fin d)), P.map (s ℓ 0) = (M_lin θ).initDist) ∧
  (∀ (ℓ : Fin L) (h : Fin H) (g : S → ℝ),
    Measurable g → (∃ C : ℝ, ∀ s', |g s'| ≤ C) →
    P[fun ω ↦ g (s ℓ h.succ ω) |
      MeasurableSpace.comap (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
        algHistMap U ℓ.castSucc ω, U ℓ ω,
        fun k : Fin (h.1 + 1) ↦
          (s ℓ ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2 h.2)⟩ ω,
           a ℓ ⟨k.1, Nat.lt_of_lt_of_le k.2 h.2⟩ ω))) inferInstance] =ᵐ[P]
      fun ω ↦ ∫ s', g s' ∂((M_lin (fun j ↦ θStar j ω)).transition h
        (s ℓ h.castSucc ω) (a ℓ h ω)))

/-- Definitional unfolding of `IsLinearMixtureInteraction`. -/
lemma isLinearMixtureInteraction_def {S A Ω 𝒰 Pol : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [m₀ : MeasurableSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSpace Pol]
    {L H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (evalPol : Pol → DetPolicy S A H)
    (P : Measure Ω)
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (U : Fin L → Ω → 𝒰)
    (π : Fin L → Ω → Pol)
    (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) :
    IsLinearMixtureInteraction ν φ M_lin evalPol P θStar U π s a =
      ((∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2)) ∧
      (∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2)) ∧
      (∀ h, Measurable (θStar h)) ∧
      (∀ ℓ, Measurable (U ℓ)) ∧
      (∀ ℓ, Measurable (π ℓ)) ∧
      (∀ ℓ j, Measurable (s ℓ j)) ∧
      (∀ ℓ h, Measurable (a ℓ h)) ∧
      (∀ θ₁ θ₂ : Fin H → EuclideanSpace ℝ (Fin d),
        (M_lin θ₁).reward = (M_lin θ₂).reward ∧ (M_lin θ₁).initDist = (M_lin θ₂).initDist) ∧
      (∀ ω, IsLinearMixtureKernel ν φ (M_lin (fun h ↦ θStar h ω)) (fun h ↦ θStar h ω)) ∧
      (∀ ℓ h ω, a ℓ h ω = (evalPol (π ℓ ω)).act h (s ℓ h.castSucc ω)) ∧
      (∀ ℓ : Fin L, IndepFun (U ℓ)
        (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω)) P) ∧
      (∀ ℓ, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
        MeasurableSpace.comap (U ℓ) inferInstance] (π ℓ)) ∧
      (∀ ℓ : Fin L, IndepFun (s ℓ 0)
        (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω,
          algHistMap U ℓ.castSucc ω, U ℓ ω)) P) ∧
      (∀ (ℓ : Fin L) (θ : Fin H → EuclideanSpace ℝ (Fin d)), P.map (s ℓ 0) = (M_lin θ).initDist) ∧
      (∀ (ℓ : Fin L) (h : Fin H) (g : S → ℝ),
        Measurable g → (∃ C : ℝ, ∀ s', |g s'| ≤ C) →
        P[fun ω ↦ g (s ℓ h.succ ω) |
          MeasurableSpace.comap (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
            algHistMap U ℓ.castSucc ω, U ℓ ω,
            fun k : Fin (h.1 + 1) ↦
              (s ℓ ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2 h.2)⟩ ω,
               a ℓ ⟨k.1, Nat.lt_of_lt_of_le k.2 h.2⟩ ω))) inferInstance] =ᵐ[P]
          fun ω ↦ ∫ s', g s' ∂((M_lin (fun j ↦ θStar j ω)).transition h
            (s ℓ h.castSucc ω) (a ℓ h ω)))) := rfl

/-- Characterization of `IsLinearMixtureInteraction`. -/
@[simp, grind =]
lemma isLinearMixtureInteraction_iff {S A Ω 𝒰 Pol : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [m₀ : MeasurableSpace Ω]
    [MeasurableSpace 𝒰] [MeasurableSpace Pol]
    {L H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (evalPol : Pol → DetPolicy S A H)
    (P : Measure Ω)
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (U : Fin L → Ω → 𝒰)
    (π : Fin L → Ω → Pol)
    (s : Fin L → Fin (H + 1) → Ω → S)
    (a : Fin L → Fin H → Ω → A) :
    IsLinearMixtureInteraction ν φ M_lin evalPol P θStar U π s a ↔
      (∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2)) ∧
      (∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2)) ∧
      (∀ h, Measurable (θStar h)) ∧
      (∀ ℓ, Measurable (U ℓ)) ∧
      (∀ ℓ, Measurable (π ℓ)) ∧
      (∀ ℓ j, Measurable (s ℓ j)) ∧
      (∀ ℓ h, Measurable (a ℓ h)) ∧
      (∀ θ₁ θ₂ : Fin H → EuclideanSpace ℝ (Fin d),
        (M_lin θ₁).reward = (M_lin θ₂).reward ∧ (M_lin θ₁).initDist = (M_lin θ₂).initDist) ∧
      (∀ ω, IsLinearMixtureKernel ν φ (M_lin (fun h ↦ θStar h ω)) (fun h ↦ θStar h ω)) ∧
      (∀ ℓ h ω, a ℓ h ω = (evalPol (π ℓ ω)).act h (s ℓ h.castSucc ω)) ∧
      (∀ ℓ : Fin L, IndepFun (U ℓ)
        (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω)) P) ∧
      (∀ ℓ, Measurable[obsHist s a ℓ.castSucc ⊔ algHist U ℓ.castSucc ⊔
        MeasurableSpace.comap (U ℓ) inferInstance] (π ℓ)) ∧
      (∀ ℓ : Fin L, IndepFun (s ℓ 0)
        (fun ω ↦ (fun h ↦ θStar h ω, obsHistMap s a ℓ.castSucc ω,
          algHistMap U ℓ.castSucc ω, U ℓ ω)) P) ∧
      (∀ (ℓ : Fin L) (θ : Fin H → EuclideanSpace ℝ (Fin d)), P.map (s ℓ 0) = (M_lin θ).initDist) ∧
      (∀ (ℓ : Fin L) (h : Fin H) (g : S → ℝ),
        Measurable g → (∃ C : ℝ, ∀ s', |g s'| ≤ C) →
        P[fun ω ↦ g (s ℓ h.succ ω) |
          MeasurableSpace.comap (fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
            algHistMap U ℓ.castSucc ω, U ℓ ω,
            fun k : Fin (h.1 + 1) ↦
              (s ℓ ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2 h.2)⟩ ω,
               a ℓ ⟨k.1, Nat.lt_of_lt_of_le k.2 h.2⟩ ω))) inferInstance] =ᵐ[P]
          fun ω ↦ ∫ s', g s' ∂((M_lin (fun j ↦ θStar j ω)).transition h
            (s ℓ h.castSucc ω) (a ℓ h ω))) := Iff.rfl

/-- Every linear mixture PSRL process satisfies `IsLinearMixtureInteraction`. -/
theorem isLinearMixtureInteraction_of_isLinearMixturePSRL
    {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱]
    {L H d : ℕ} {ν : Measure S} [SFinite ν]
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)}
    {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱}
    {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a) :
    IsLinearMixtureInteraction ν φ M_lin evalPol P θStar U π s a := by
  refine ⟨hPSRL.measurable_φ, hPSRL.measurable_evalPol, hPSRL.measurable_θStar,
    hPSRL.measurable_U, hPSRL.measurable_π, hPSRL.measurable_s, hPSRL.measurable_a,
    fun θ₁ θ₂ ↦ ⟨hPSRL.reward_eq θ₁ θ₂, hPSRL.initDist_eq θ₁ θ₂⟩,
    hPSRL.isLinearMixtureKernel_θStar, hPSRL.a_eq, hPSRL.indepFun_U,
    hPSRL.measurable_π_hist_U, hPSRL.indepFun_s_zero, hPSRL.map_s_zero, ?_⟩
  intro ℓ h g hg hgbdd
  obtain ⟨C, hC⟩ := hgbdd
  let F_int : Ω → _ := fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
    algHistMap U ℓ.castSucc ω, U ℓ ω,
    fun k : Fin (h.1 + 1) ↦
      (s ℓ ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2 h.2)⟩ ω,
       a ℓ ⟨k.1, Nat.lt_of_lt_of_le k.2 h.2⟩ ω))
  let mInt : Unit → MeasurableSpace Ω := fun _ ↦ MeasurableSpace.comap F_int inferInstance
  obtain ⟨ω₀⟩ := nonempty_of_measure_ne_zero (by simp : P Set.univ ≠ 0)
  let a₀ : A := a ℓ h ω₀
  let projStage : ((j : Fin (h.castSucc.1 + 1)) → S × (Unit ⊕ A) × 𝒱) →
      (Fin (h.1 + 1) → S × A) :=
    fun st k ↦ ((st k).1, Sum.elim (fun _ ↦ a₀) id (st k).2.1)
  have hproj_meas : Measurable projStage :=
    measurable_pi_iff.mpr fun k ↦
      (measurable_fst.comp (measurable_pi_apply k)).prodMk
        ((measurable_const.sumElim measurable_id).comp
          ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply k)))
  let F_full : Ω → _ := fun ω ↦ (fun j ↦ θStar j ω, obsHistMap s a ℓ.castSucc ω,
    algHistMap U ℓ.castSucc ω, U ℓ ω, stageObsMap s a Vhat ℓ h.castSucc ω)
  let projFull : (Fin H → EuclideanSpace ℝ (Fin d)) ×
      (Fin ℓ.castSucc.1 → (Fin (H + 1) → S) × (Fin H → A)) ×
      (Fin ℓ.castSucc.1 → 𝒰) × 𝒰 ×
      ((j : Fin (h.castSucc.1 + 1)) → S × (Unit ⊕ A) × 𝒱) → _ :=
    fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.1, projStage t.2.2.2.2)
  have hprojFull : Measurable projFull :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
          (hproj_meas.comp (measurable_snd.comp (measurable_snd.comp
            (measurable_snd.comp measurable_snd)))))))
  have hF_eq : F_int = projFull ∘ F_full := by
    funext ω
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k ↦ ?_))))
    simp only [F_int, F_full, projFull, projStage, stageObsMap_def, stageStepMap_def,
      Fin.val_castSucc, Function.comp_apply]
    have hkH : k.1 < H := Nat.lt_of_lt_of_le k.2 h.2
    simp only [hkH, ↓reduceDIte, Sum.elim_inr, id_eq]
  have hm_le_full : mInt () ≤ mFull θStar s a U Vhat ℓ h := by
    rw [mFull_def]
    change MeasurableSpace.comap F_int inferInstance ≤ MeasurableSpace.comap F_full inferInstance
    rw [hF_eq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hprojFull.comap_le
  let rhs : Ω → ℝ := fun ω ↦
    ∫ s', g s' ∂((M_lin (fun j ↦ θStar j ω)).transition h (s ℓ h.castSucc ω) (a ℓ h ω))
  have hrhs_eq : rhs = fun ω ↦
      ⟪θStar h ω, valueCorFeat ν φ g h (s ℓ h.castSucc ω) (a ℓ h ω)⟫_ℝ := by
    ext ω
    exact hPSRL.isLinearMixtureKernel_θStar ω h (s ℓ h.castSucc ω) (a ℓ h ω) g hg ⟨C, hC⟩
  have hrhs_sm : StronglyMeasurable[mInt ()] rhs := by
    rw [hrhs_eq]
    have hθh : Measurable[mInt ()] (θStar h) := by
      have heq : θStar h = (fun t ↦ t.1 h) ∘ F_int := rfl
      rw [heq]; exact ((measurable_pi_apply h).comp measurable_fst).comp (comap_measurable F_int)
    have hsh : Measurable[mInt ()] (s ℓ h.castSucc) := by
      let kh : Fin (h.1 + 1) := ⟨h.1, Nat.lt_succ_self h.1⟩
      have heq : s ℓ h.castSucc = (fun t ↦ (t.2.2.2.2 kh).1) ∘ F_int := rfl
      rw [heq]
      exact (measurable_fst.comp ((measurable_pi_apply kh).comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (comap_measurable F_int)
    have hah : Measurable[mInt ()] (a ℓ h) := by
      let kh : Fin (h.1 + 1) := ⟨h.1, Nat.lt_succ_self h.1⟩
      have heq : a ℓ h = (fun t ↦ (t.2.2.2.2 kh).2) ∘ F_int := rfl
      rw [heq]
      exact (measurable_snd.comp ((measurable_pi_apply kh).comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (comap_measurable F_int)
    exact @stronglyMeasurable_inner_valueCorFeat_m S A Ω _ _ (mInt ()) H d ν _ φ
      hPSRL.measurable_φ g hg h (θStar h) (s ℓ h.castSucc) (a ℓ h) hθh hsh hah
  have hrhs_int : Integrable rhs P := by
    refine Integrable.mono' (integrable_const (max C 0))
      (hrhs_sm.mono (hm_le_full.trans (mFull_le hPSRL ℓ h))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have : IsProbabilityMeasure
        ((M_lin (fun j ↦ θStar j ω)).transition h (s ℓ h.castSucc ω) (a ℓ h ω)) :=
      (M_lin _).isProbabilityMeasure_transition h _ _
    have hg_int : Integrable g
        ((M_lin (fun j ↦ θStar j ω)).transition h (s ℓ h.castSucc ω) (a ℓ h ω)) :=
      Integrable.mono' (integrable_const (max C 0)) hg.aestronglyMeasurable
        (Eventually.of_forall fun s' ↦ (hC s').trans (le_max_left C 0))
    calc ‖rhs ω‖
        ≤ ∫ s', ‖g s'‖ ∂((M_lin (fun j ↦ θStar j ω)).transition h (s ℓ h.castSucc ω) (a ℓ h ω)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, max C 0 ∂((M_lin (fun j ↦ θStar j ω)).transition h (s ℓ h.castSucc ω) (a ℓ h ω)) :=
          integral_mono hg_int.norm (integrable_const _) fun s' ↦ (hC s').trans (le_max_left C 0)
      _ = max C 0 := by simp
  have hfull := hPSRL.condExp_s_succ ℓ h g hg ⟨C, hC⟩
  rw [← mFull_def] at hfull
  have htower := condExp_condExp_of_le (μ := P) (f := fun ω ↦ g (s ℓ h.succ ω))
    hm_le_full (mFull_le hPSRL ℓ h)
  have hce_rhs : P[rhs | mInt ()] = rhs :=
    condExp_of_stronglyMeasurable (hm_le_full.trans (mFull_le hPSRL ℓ h)) hrhs_sm hrhs_int
  change P[fun ω ↦ g (s ℓ h.succ ω) | mInt ()] =ᵐ[P] rhs
  exact htower.symm.trans ((condExp_congr_ae hfull).trans (EventuallyEq.of_eq hce_rhs))

/-- **Open lower-bound conjecture** (,
`appendix/lower-bound-conjecture.tex:8-18`): for sufficiently large $d, H$, any norm bound $B > 1$,
and $L \ge \mathrm{poly}(d, H, B)$, there exists a linear mixture MDP instance satisfying
`AsmpFeature` and a prior distribution satisfying `AsmpMutualIndependence` and
`AsmpBoundedNorm ... B` on which every adapted algorithm incurs Bayesian regret at least
$c \, d H \sqrt{T \log T}$ ($T = L H$). Formalized purely as a `Prop` with no custom axioms. -/
@[expose]
def lowerBoundConjecture : Prop :=
  ∃ (c : ℝ) (d₀ H₀ : ℕ) (C_poly : ℝ) (k_poly : ℕ),
    0 < c ∧ 0 < C_poly ∧
    ∀ (d H L : ℕ) (B : ℝ), d₀ ≤ d → H₀ ≤ H → 1 < B →
      C_poly * ((d : ℝ) + (H : ℝ) + B) ^ k_poly ≤ (L : ℝ) →
      ∃ (S A : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace A)
        (_ : Nonempty S) (_ : Nonempty A)
        (ν : Measure S) (_ : SFinite ν)
        (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
        (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
        (priorLaw : Measure (Fin H → EuclideanSpace ℝ (Fin d)))
        (_ : IsProbabilityMeasure priorLaw),
        AsmpFeature ν φ ∧
        (∀ θ₁ θ₂ : Fin H → EuclideanSpace ℝ (Fin d),
          (M_lin θ₁).reward = (M_lin θ₂).reward ∧ (M_lin θ₁).initDist = (M_lin θ₂).initDist) ∧
        (∀ θ : Fin H → EuclideanSpace ℝ (Fin d),
          (∀ h, ‖θ h‖ ≤ B) → IsLinearMixtureKernel ν φ (M_lin θ) θ) ∧
        AsmpMutualIndependence priorLaw (fun h θ ↦ θ h) ∧
        AsmpBoundedNorm priorLaw (fun h θ ↦ θ h) B ∧
        ∀ (Ω 𝒰 Pol : Type) [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace Pol]
          (evalPol : Pol → DetPolicy S A H)
          (P : Measure Ω) [IsProbabilityMeasure P]
          (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
          (U : Fin L → Ω → 𝒰)
          (π : Fin L → Ω → Pol)
          (s : Fin L → Fin (H + 1) → Ω → S)
          (a : Fin L → Fin H → Ω → A),
          IsLinearMixtureInteraction ν φ M_lin evalPol P θStar U π s a →
          P.map (fun ω j ↦ θStar j ω) = priorLaw →
          c * (d : ℝ) * (H : ℝ) * Real.sqrt ((L * H : ℕ) * Real.log (L * H : ℕ)) ≤
            bayesianRegret M_lin θStar (fun ℓ ω ↦ evalPol (π ℓ ω)) P

/-- Definitional unfolding of `lowerBoundConjecture`. -/
lemma lowerBoundConjecture_def :
    lowerBoundConjecture =
      (∃ (c : ℝ) (d₀ H₀ : ℕ) (C_poly : ℝ) (k_poly : ℕ),
        0 < c ∧ 0 < C_poly ∧
        ∀ (d H L : ℕ) (B : ℝ), d₀ ≤ d → H₀ ≤ H → 1 < B →
          C_poly * ((d : ℝ) + (H : ℝ) + B) ^ k_poly ≤ (L : ℝ) →
          ∃ (S A : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace A)
            (_ : Nonempty S) (_ : Nonempty A)
            (ν : Measure S) (_ : SFinite ν)
            (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
            (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
            (priorLaw : Measure (Fin H → EuclideanSpace ℝ (Fin d)))
            (_ : IsProbabilityMeasure priorLaw),
            AsmpFeature ν φ ∧
            (∀ θ₁ θ₂ : Fin H → EuclideanSpace ℝ (Fin d),
              (M_lin θ₁).reward = (M_lin θ₂).reward ∧
              (M_lin θ₁).initDist = (M_lin θ₂).initDist) ∧
            (∀ θ : Fin H → EuclideanSpace ℝ (Fin d),
              (∀ h, ‖θ h‖ ≤ B) → IsLinearMixtureKernel ν φ (M_lin θ) θ) ∧
            AsmpMutualIndependence priorLaw (fun h θ ↦ θ h) ∧
            AsmpBoundedNorm priorLaw (fun h θ ↦ θ h) B ∧
            ∀ (Ω 𝒰 Pol : Type) [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace Pol]
              (evalPol : Pol → DetPolicy S A H)
              (P : Measure Ω) [IsProbabilityMeasure P]
              (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
              (U : Fin L → Ω → 𝒰)
              (π : Fin L → Ω → Pol)
              (s : Fin L → Fin (H + 1) → Ω → S)
              (a : Fin L → Fin H → Ω → A),
              IsLinearMixtureInteraction ν φ M_lin evalPol P θStar U π s a →
              P.map (fun ω j ↦ θStar j ω) = priorLaw →
              c * (d : ℝ) * (H : ℝ) * Real.sqrt ((L * H : ℕ) * Real.log (L * H : ℕ)) ≤
                bayesianRegret M_lin θStar (fun ℓ ω ↦ evalPol (π ℓ ω)) P) := rfl

end LowerBoundConjecture

end Papers.arxiv_2403_11175

end
end
