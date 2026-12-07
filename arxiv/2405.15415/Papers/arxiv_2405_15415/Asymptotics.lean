module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v2), https://arxiv.org/abs/2405.15415v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2405_15415.CrossFitting

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Moments.SecondMomentMatrix
import PaperLib.Statistics.Asymptotic.MEstimator
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2405_15415.AsymptoticsPrep
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Normality of Tuned Cross-Prediction-Powered Inference

This module formalizes Theorem 1 (asymptotic sandwich normality of the tuned CPPI estimator
$\theta^{\mathrm{CP}}_{\hat\lambda_n}$) from Section IV-B of Sifaou and Simeone, *Semi-Supervised
Learning via Cross-Prediction-Powered Inference for Wireless Systems* (`arXiv:2405.15415v2`), in
Lean under standard Lean axioms.

## Main declarations

* `tendstoInDistribution_tunedCppi_multivariateGaussian`: Theorem 1 establishing
  $\sqrt{n}(\theta^{\mathrm{CP}}_{\hat\lambda_n} - \theta^\star) \xrightarrow{d}
  \mathcal{N}(0, \Sigma_\lambda)$ from loss regularity, Fermat optimality, empirical Hessian
  cancellation, cross-fitting swap reductions, and Huber sandwich linearization.
* `exists_tunedCppi_asymptotic_normality_witness`: concrete non-vacuity witness showing all
  hypotheses of Theorem 1 hold simultaneously on a genuinely active binary-covariate mean-estimation
  instance with covariate-dependent fold predictors, strictly positive `V_fbar`, `V_Delta`, and
  `sigmaCppi`, active vanishing fold gradient-difference variance, and `Xtilde`-dependent tuned CPPI
  minimizer.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2405.15415v2`):

* Section IV-B, Theorem 1 (`\label{thm1}`, `\eqref{main_result}`, `\eqref{sigma}`, lines 529–543):
  `tendstoInDistribution_tunedCppi_multivariateGaussian`,
  `exists_tunedCppi_asymptotic_normality_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15415

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Theorem 1: Asymptotic Normality of Tuned CPPI -/

section TheoremOne

variable {𝒳 𝒴 ℳ I₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace ℳ]
  [Fintype I₀] [DecidableEq I₀]

/-- **Theorem 1 (Asymptotic normality of tuned CPPI)**: as `n m → ∞` with
`(n m : ℝ) / (N m : ℝ) → r` (`0 < r`), under equal-sized cross-fitting folds, i.i.d.
labeled/unlabeled sampling, cross-fitting fold independence, local loss differentiability and
second-order Taylor regularity around the population minimizer `θstar` with nonsingular symmetric
Hessian `H_star`, Assumption 1 (`IsVanishingFoldGradVar`), tuning consistency `lam_hat m →ᵖ lam`,
and parameter consistency `θ_hat m →ᵖ θstar` of the tuned CPPI minimizer `θ_hat`, the rescaled
estimation error `√(n m) • (θ_hat m ω - θstar)` converges in distribution to `N(0, sigmaCppi ...)`.
-/
theorem tendstoInDistribution_tunedCppi_multivariateGaussian
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P_XY : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P_XY]
    {K : ℕ} {n N : ℕ → ℕ} {r lam δ : ℝ}
    {loss : EuclideanSpace ℝ I₀ → 𝒳 → 𝒴 → ℝ}
    {gradLoss : EuclideanSpace ℝ I₀ → 𝒳 → 𝒴 → EuclideanSpace ℝ I₀}
    {hessLoss : 𝒳 → 𝒴 → Matrix I₀ I₀ ℝ} {M_rem : 𝒳 → 𝒴 → ℝ}
    {H_star : Matrix I₀ I₀ ℝ} {θstar : EuclideanSpace ℝ I₀}
    {evalModel : ℳ → 𝒳 → 𝒴} {fbar : 𝒳 → 𝒴}
    {X : (m : ℕ) → Ω m → Fin (n m) → 𝒳} {Y : (m : ℕ) → Ω m → Fin (n m) → 𝒴}
    {Xtilde : (m : ℕ) → Ω m → Fin (N m) → 𝒳}
    {fold : (m : ℕ) → Fin (n m) → Fin K} {model : (m : ℕ) → Ω m → Fin K → ℳ}
    {lam_hat : (m : ℕ) → Ω m → ℝ} {θ_hat : (m : ℕ) → Ω m → EuclideanSpace ℝ I₀}
    {W : Ω' → EuclideanSpace ℝ I₀}
    (hn_top : Tendsto n atTop atTop) (hr_pos : 0 < r)
    (hr_lim : Tendsto (fun m ↦ (n m : ℝ) / (N m : ℝ)) atTop (𝓝 r))
    (hfold : ∀ m, IsEqualSizeFold (fold m))
    (hXY_iid : ∀ m, iIndepFun (fun i ω ↦ (X m ω i, Y m ω i)) (P m))
    (hXY_law : ∀ m (i : Fin (n m)), HasLaw (fun ω ↦ (X m ω i, Y m ω i)) P_XY (P m))
    (hXtilde_iid : ∀ m, iIndepFun (fun j ω ↦ Xtilde m ω j) (P m))
    (hXtilde_law : ∀ m (j : Fin (N m)),
      HasLaw (fun ω ↦ Xtilde m ω j) (P_XY.map Prod.fst) (P m))
    (hm_meas : ∀ m k, AEMeasurable (fun ω ↦ model m ω k) (P m))
    (hIndep_unlabeled : ∀ m,
      IndepFun (fun ω ↦ (fun i ↦ (X m ω i, Y m ω i), model m ω)) (Xtilde m) (P m))
    (hIndep_fold : ∀ m k, IndepFun (fun ω ↦ model m ω k)
      (fun ω (i : Finset.univ.filter fun i : Fin (n m) ↦ fold m i = k) ↦ X m ω i.1) (P m))
    (heval_meas : Measurable (Function.uncurry evalModel)) (hfbar_meas : Measurable fbar)
    (hgrad_meas : Measurable (Function.uncurry (gradLoss θstar)))
    (hhess_meas : ∀ a b : I₀, Measurable fun z : 𝒳 × 𝒴 ↦ hessLoss z.1 z.2 a b)
    (hM_meas : Measurable (Function.uncurry M_rem))
    (hδ : 0 < δ)
    (hloss_int : ∀ θ ∈ Metric.ball θstar δ, Integrable (fun z : 𝒳 × 𝒴 ↦ loss θ z.1 z.2) P_XY)
    (hloss_fderiv : ∀ θ ∈ Metric.ball θstar δ, ∀ x y,
      HasFDerivAt (fun t ↦ loss t x y) (innerSL ℝ (gradLoss θ x y)) θ)
    (hgrad_taylor : ∀ θ ∈ Metric.ball θstar δ, ∀ x y,
      ‖gradLoss θ x y - gradLoss θstar x y -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLoss x y) (θ - θstar)‖ ≤
        M_rem x y * ‖θ - θstar‖ ^ 2)
    (hM_nonneg : ∀ x y, 0 ≤ M_rem x y)
    (hM_int : Integrable (fun z : 𝒳 × 𝒴 ↦ M_rem z.1 z.2) P_XY)
    (hM_pred_int : ∀ m_k : ℳ,
      Integrable (fun x ↦ M_rem x (evalModel m_k x)) (P_XY.map Prod.fst))
    (hM_pred_bdd : ∃ C_M : ℝ, ∀ m (k : Fin K),
      Integrable (fun ω ↦ ∫ x, M_rem x (evalModel (model m ω k) x) ∂(P_XY.map Prod.fst)) (P m) ∧
        ∫ ω, (∫ x, M_rem x (evalModel (model m ω k) x) ∂(P_XY.map Prod.fst)) ∂(P m) ≤ C_M)
    (hpop_min : IsPopulationMinimizer loss P_XY θstar)
    (hH_eq : H_star = Matrix.of fun a b ↦ ∫ z : 𝒳 × 𝒴, hessLoss z.1 z.2 a b ∂P_XY)
    (hH_symm : H_star.IsHermitian) (hH_det : IsUnit H_star.det)
    (hg_true_Lp : MemLp (fun z : 𝒳 × 𝒴 ↦ gradLoss θstar z.1 z.2) 2 P_XY)
    (hg_fbar_Lp : MemLp (fun x ↦ gradLoss θstar x (fbar x)) 2 (P_XY.map Prod.fst))
    (hg_pred_Lp : ∀ m_k : ℳ, MemLp (fun x ↦ gradLoss θstar x (evalModel m_k x) -
      gradLoss θstar x (fbar x)) 2 (P_XY.map Prod.fst))
    (hhess_Lp : ∀ a b : I₀, MemLp (fun z : 𝒳 × 𝒴 ↦ hessLoss z.1 z.2 a b) 2 P_XY)
    (hhess_pred_Lp : ∀ (m_k : ℳ) (a b : I₀),
      MemLp (fun x ↦ hessLoss x (evalModel m_k x) a b) 2 (P_XY.map Prod.fst))
    (hhess_var_bdd : ∃ C_H : ℝ, ∀ m (k : Fin K) (a b : I₀),
      Integrable (fun ω ↦ Var[fun x ↦ hessLoss x (evalModel (model m ω k) x) a b;
        P_XY.map Prod.fst]) (P m) ∧
      ∫ ω, Var[fun x ↦ hessLoss x (evalModel (model m ω k) x) a b;
        P_XY.map Prod.fst] ∂(P m) ≤ C_H)
    (hVan : IsVanishingFoldGradVar P (P_XY.map Prod.fst)
      (fun m_k x ↦ gradLoss θstar x (evalModel m_k x))
      (fun x ↦ gradLoss θstar x (fbar x)) model)
    (hlam_meas : ∀ m, AEMeasurable (lam_hat m) (P m))
    (hlam_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |lam_hat m ω - lam|}) atTop (𝓝 0))
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖θ_hat m ω - θstar‖}) atTop (𝓝 0))
    (hθ_min : ∀ m ω, IsTunedCppiMinimizer loss (X m ω) (Y m ω) (Xtilde m ω) (fold m)
      (fun k x ↦ evalModel (model m ω k) x) (lam_hat m ω) (θ_hat m ω))
    (hW : HasLaw W (multivariateGaussian 0 (sigmaCppi P_XY H_star
      (fun z ↦ gradLoss θstar z.1 z.2) (fun x ↦ gradLoss θstar x (fbar x)) r lam)) P') :
    TendstoInDistribution (fun m ω ↦ √(n m : ℝ) • (θ_hat m ω - θstar)) atTop W P P' := by
  let E := EuclideanSpace ℝ I₀
  let P_X : Measure 𝒳 := P_XY.map Prod.fst
  have hProbX : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hN_top : Tendsto N atTop atTop := tendsto_N_atTop_of_div_tendsto hn_top hr_pos hr_lim
  have hr_rate : Tendsto (fun m ↦ √(n m : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨M, hM⟩ := (hn_top.eventually_ge_atTop ⌈max 0 B ^ 2⌉₊).exists_forall_of_atTop
    refine ⟨M, fun m hm ↦ ?_⟩
    have h1 : max 0 B ^ 2 ≤ (n m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM m hm)
    calc B ≤ max 0 B := le_max_right 0 B
      _ = √(max 0 B ^ 2) := (Real.sqrt_sq (le_max_left 0 B)).symm
      _ ≤ √(n m : ℝ) := Real.sqrt_le_sqrt h1
  let g_true : 𝒳 × 𝒴 → E := fun z ↦ gradLoss θstar z.1 z.2
  let g_pred : ℳ → 𝒳 → E := fun m_k x ↦ gradLoss θstar x (evalModel m_k x)
  let g_fbar : 𝒳 → E := fun x ↦ gradLoss θstar x (fbar x)
  have hg_true_meas : Measurable g_true := hgrad_meas
  have hg_pred_meas : Measurable (Function.uncurry g_pred) :=
    hgrad_meas.comp (measurable_snd.prodMk heval_meas)
  have hg_fbar_meas : Measurable g_fbar := hgrad_meas.comp (measurable_id.prodMk hfbar_meas)
  have hX_iid (m : ℕ) : iIndepFun (fun i ω ↦ X m ω i) (P m) :=
    (hXY_iid m).comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hX_law (m : ℕ) (i : Fin (n m)) : HasLaw (fun ω ↦ X m ω i) P_X (P m) :=
    ⟨measurable_fst.comp_aemeasurable (hXY_law m i).aemeasurable, by
      dsimp [P_X]
      rw [← (hXY_law m i).map_eq,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
          (hXY_law m i).aemeasurable]
      rfl⟩
  have hIndepU (m : ℕ) (k : Fin K) :
      IndepFun (fun ω ↦ model m ω k) (fun ω j ↦ Xtilde m ω j) (P m) :=
    (hIndep_unlabeled m).comp ((measurable_pi_apply k).comp measurable_snd) measurable_id
  -- Step 1: Population first-order condition `∫ g_true = 0` from `IsPopulationMinimizer`
  have hscore_zero : ∫ z, g_true z ∂P_XY = 0 :=
    score_integral_eq_zero_of_isPopulationMinimizer hδ hgrad_meas hloss_int hloss_fderiv
      hgrad_taylor hM_nonneg hM_int hpop_min hg_true_Lp hhess_Lp
  -- Define sample estimating map `Ψ_est` and linearized map `Ψ`
  let D_k (m : ℕ) (k : Fin K) : Finset (Fin (n m)) :=
    Finset.univ.filter fun i : Fin (n m) ↦ fold m i = k
  let Ψ_est (m : ℕ) (ω : Ω m) (θ : E) : E :=
    (n m : ℝ)⁻¹ • ∑ i : Fin (n m), gradLoss θ (X m ω i) (Y m ω i) +
      lam_hat m ω • (((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) •
          ∑ k : Fin K, ∑ j : Fin (N m),
            gradLoss θ (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) -
        (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
          gradLoss θ (X m ω i) (evalModel (model m ω k) (X m ω i)))
  let Ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ :=
    fun θ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H_star (θ - θstar)
  have hΨ0 : Ψ θstar = 0 := by simp [Ψ]
  have hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) H_star) θstar := by
    have hcomp := (Matrix.toEuclideanCLM (𝕜 := ℝ) H_star).hasFDerivAt.comp θstar
      ((hasFDerivAt_id θstar).sub_const θstar)
    simpa only [Ψ, ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using hcomp
  -- Step 2: Sample Fermat optimality (`hZ_approx`) from `IsTunedCppiMinimizer`
  have hZ_approx (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖√(n m : ℝ) • Ψ_est m ω (θ_hat m ω)‖})
        atTop (𝓝 0) := by
    have hsub (m : ℕ) : {ω : Ω m | ε ≤ ‖√(n m : ℝ) • Ψ_est m ω (θ_hat m ω)‖} ⊆
        {ω | δ ≤ ‖θ_hat m ω - θstar‖} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra! hlt
      have hmem : θ_hat m ω ∈ Metric.ball θstar δ := Metric.mem_ball.mpr hlt
      let θ₀ := θ_hat m ω
      have hd1 : HasFDerivAt
          (fun t ↦ (n m : ℝ)⁻¹ * ∑ i : Fin (n m), loss t (X m ω i) (Y m ω i))
          (innerSL ℝ ((n m : ℝ)⁻¹ • ∑ i : Fin (n m), gradLoss θ₀ (X m ω i) (Y m ω i))) θ₀ := by
        have hs := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n m))))
          fun i _ ↦ hloss_fderiv θ₀ hmem (X m ω i) (Y m ω i)).const_mul (n m : ℝ)⁻¹
        simpa only [map_smul, map_sum] using hs
      have hd2 : HasFDerivAt
          (fun t ↦ (N m : ℝ)⁻¹ * (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ j : Fin (N m),
            loss t (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)))
          (innerSL ℝ (((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
            gradLoss θ₀ (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)))) θ₀ := by
        have hs := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin K))) fun k _ ↦
          HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (N m)))) fun j _ ↦
            hloss_fderiv θ₀ hmem (Xtilde m ω j)
              (evalModel (model m ω k) (Xtilde m ω j))).const_mul ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹)
        simpa only [map_smul, map_sum] using hs
      have hd3 : HasFDerivAt
          (fun t ↦ (n m : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ D_k m k,
            loss t (X m ω i) (evalModel (model m ω k) (X m ω i)))
          (innerSL ℝ ((n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
            gradLoss θ₀ (X m ω i) (evalModel (model m ω k) (X m ω i)))) θ₀ := by
        have hs := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin K))) fun k _ ↦
          HasFDerivAt.fun_sum (u := D_k m k) fun i _ ↦
            hloss_fderiv θ₀ hmem (X m ω i)
              (evalModel (model m ω k) (X m ω i))).const_mul (n m : ℝ)⁻¹
        simpa only [map_smul, map_sum] using hs
      have hd_tot : HasFDerivAt (tunedCppiLoss loss (X m ω) (Y m ω) (Xtilde m ω) (fold m)
          (fun k x ↦ evalModel (model m ω k) x) (lam_hat m ω))
          (innerSL ℝ (Ψ_est m ω θ₀)) θ₀ := by
        have hcomb := hd1.fun_add ((hd2.fun_sub hd3).const_mul (lam_hat m ω))
        have heq_fn : (fun t ↦ (n m : ℝ)⁻¹ * ∑ i : Fin (n m), loss t (X m ω i) (Y m ω i) +
            lam_hat m ω * ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ j : Fin (N m),
                loss t (Xtilde m ω j) (evalModel (model m ω k) (Xtilde m ω j)) -
              (n m : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ D_k m k,
                loss t (X m ω i) (evalModel (model m ω k) (X m ω i)))) =
            tunedCppiLoss loss (X m ω) (Y m ω) (Xtilde m ω) (fold m)
              (fun k x ↦ evalModel (model m ω k) x) (lam_hat m ω) := by
          funext t; simp [tunedCppiLoss_apply, D_k]
        rw [heq_fn] at hcomb
        simpa only [Ψ_est, map_add, map_smul, map_sub] using hcomb
      have hf0 : fderiv ℝ (tunedCppiLoss loss (X m ω) (Y m ω) (Xtilde m ω) (fold m)
          (fun k x ↦ evalModel (model m ω k) x) (lam_hat m ω)) θ₀ = 0 := by
        have hmin : IsMinOn (tunedCppiLoss loss (X m ω) (Y m ω) (Xtilde m ω) (fold m)
            (fun k x ↦ evalModel (model m ω k) x) (lam_hat m ω)) Set.univ θ₀ := by
          simpa only [isTunedCppiMinimizer_def, θ₀] using hθ_min m ω
        exact (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
      have hsl0 : innerSL ℝ (Ψ_est m ω θ₀) = 0 := hd_tot.fderiv.symm.trans hf0
      have hin0 : ⟪Ψ_est m ω θ₀, Ψ_est m ω θ₀⟫ = 0 := by
        simpa using ContinuousLinearMap.ext_iff.mp hsl0 (Ψ_est m ω θ₀)
      have hpsi0 : Ψ_est m ω θ₀ = 0 := inner_self_eq_zero.mp hin0
      rw [hpsi0, smul_zero, norm_zero] at hω
      exact not_le_of_gt hε hω
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono (hsub m))
      (hθ_cons δ hδ)
  -- Step 3: Stochastic equicontinuity around `θstar`
  have hequicont (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun m ↦ (P m).real
        {ω | ε * ((√(n m : ℝ))⁻¹ + ‖θ_hat m ω - θstar‖) ≤
          ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θstar - Ψ θstar)‖})
        atTop (𝓝 0) :=
    tendsto_measureReal_tunedCppi_equicontinuity hn_top hN_top hfold hXY_iid hXY_law hX_law
      hXtilde_iid hXtilde_law hm_meas hIndepU hIndep_fold heval_meas hhess_meas hM_meas hδ
      hgrad_taylor hM_nonneg hM_int hM_pred_int hM_pred_bdd hH_eq hhess_Lp hhess_pred_Lp
      hhess_var_bdd hlam_cons hθ_cons hε
  -- Step 4: CLT for `√(n m) • Ψ_est m ω θstar →d N(0, r • V_fbar + V_Delta)`
  let S_lin : Matrix I₀ I₀ ℝ :=
    r • V_fbar P_X g_fbar lam + V_Delta P_XY g_true g_fbar lam
  have hS_lin_psd : S_lin.PosSemidef := by
    have hg_fbar_XY : MemLp (fun z : 𝒳 × 𝒴 ↦ g_fbar z.1) 2 P_XY :=
      hg_fbar_Lp.comp_measurePreserving ⟨measurable_fst, rfl⟩
    exact ((posSemidef_V_fbar hg_fbar_Lp lam).smul hr_pos.le).add
      (posSemidef_V_Delta hg_true_Lp hg_fbar_XY lam)
  let Z_lim : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ := id
  let P_lim : Measure (EuclideanSpace ℝ I₀) := multivariateGaussian 0 S_lin
  have hProb_lim : IsProbabilityMeasure P_lim := inferInstance
  have hZ_lim_law : HasLaw Z_lim (multivariateGaussian 0 S_lin) P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hCLT : TendstoInDistribution (fun m ω ↦ √(n m : ℝ) • Ψ_est m ω θstar) atTop
      Z_lim P P_lim := by
    let μ_fbar : Measure E := P_X.map g_fbar
    let μ_delta : Measure E := P_XY.map (fun z ↦ g_true z - lam • g_fbar z.1)
    have hdelta_meas : Measurable (fun z : 𝒳 × 𝒴 ↦ g_true z - lam • g_fbar z.1) :=
      hg_true_meas.sub ((hg_fbar_meas.comp measurable_fst).const_smul lam)
    have hProb_fbar : IsProbabilityMeasure μ_fbar :=
      (Measure.isProbabilityMeasure_map_iff hg_fbar_meas.aemeasurable).mpr hProbX
    have hProb_delta : IsProbabilityMeasure μ_delta :=
      (Measure.isProbabilityMeasure_map_iff hdelta_meas.aemeasurable).mpr inferInstance
    have hLp_fbar : MemLp (id : E → E) 2 μ_fbar :=
      (memLp_map_measure_iff aestronglyMeasurable_id hg_fbar_meas.aemeasurable).mpr hg_fbar_Lp
    have hg_fbar_XY : MemLp (fun z : 𝒳 × 𝒴 ↦ g_fbar z.1) 2 P_XY :=
      hg_fbar_Lp.comp_measurePreserving ⟨measurable_fst, rfl⟩
    have hLp_delta : MemLp (id : E → E) 2 μ_delta :=
      (memLp_map_measure_iff aestronglyMeasurable_id hdelta_meas.aemeasurable).mpr
        (hg_true_Lp.sub (hg_fbar_XY.const_smul lam))
    let m_fbar : E := ∫ x, x ∂μ_fbar
    have hm_fbar_eq : m_fbar = ∫ x, g_fbar x ∂P_X :=
      integral_map hg_fbar_meas.aemeasurable aestronglyMeasurable_id
    have hm_delta_eq : ∫ x, x ∂μ_delta = -lam • m_fbar := by
      have hid : ∫ x : E, id x ∂P_XY.map (fun z ↦ g_true z - lam • g_fbar z.1) =
          ∫ z : 𝒳 × 𝒴, g_true z - lam • g_fbar z.1 ∂P_XY :=
        integral_map hdelta_meas.aemeasurable measurable_id.aestronglyMeasurable
      have hsub := integral_sub (hg_true_Lp.integrable one_le_two)
        ((hg_fbar_XY.const_smul lam).integrable one_le_two)
      have hsm : ∫ a : 𝒳 × 𝒴, (lam • fun z ↦ g_fbar z.1) a ∂P_XY =
          lam • ∫ z : 𝒳 × 𝒴, g_fbar z.1 ∂P_XY :=
        integral_smul lam (fun z : 𝒳 × 𝒴 ↦ g_fbar z.1)
      change ∫ x : E, id x ∂P_XY.map (fun z ↦ g_true z - lam • g_fbar z.1) = -lam • m_fbar
      rw [hid]
      refine hsub.trans ?_
      rw [hscore_zero, zero_sub, hsm, neg_smul]
      congr 1
      have hcomp : ∫ z : 𝒳 × 𝒴, g_fbar z.1 ∂P_XY = m_fbar := by
        rw [hm_fbar_eq]
        exact (integral_map measurable_fst.aemeasurable hg_fbar_Lp.aestronglyMeasurable).symm
      rw [hcomp]
    have hCov_fbar : TauCeti.covMatrix μ_fbar = crossCovMatrix P_X g_fbar g_fbar := by
      rw [show μ_fbar = P_X.map g_fbar from rfl,
        ← crossCovMatrix_self_eq_covMatrix_map hg_fbar_meas.aemeasurable]
    have hCov_delta : TauCeti.covMatrix μ_delta = V_Delta P_XY g_true g_fbar lam := by
      rw [V_Delta_def, show μ_delta = P_XY.map (fun z ↦ g_true z - lam • g_fbar z.1) from rfl,
        ← crossCovMatrix_self_eq_covMatrix_map hdelta_meas.aemeasurable]
    let S₁ : Matrix I₀ I₀ ℝ := r • V_fbar P_X g_fbar lam
    let S₂ : Matrix I₀ I₀ ℝ := V_Delta P_XY g_true g_fbar lam
    have hS₁_psd : S₁.PosSemidef := (posSemidef_V_fbar hg_fbar_Lp lam).smul hr_pos.le
    have hS₂_psd : S₂.PosSemidef := posSemidef_V_Delta hg_true_Lp hg_fbar_XY lam
    have hV_fbar0_psd : (crossCovMatrix P_X g_fbar g_fbar).PosSemidef := by
      simpa only [V_fbar_def, one_pow, one_smul] using posSemidef_V_fbar hg_fbar_Lp 1
    let U_raw (m : ℕ) (ω : Ω m) : E :=
      (√(N m : ℝ))⁻¹ • (∑ j : Fin (N m), g_fbar (Xtilde m ω j) - (N m : ℝ) • m_fbar)
    let U_lam (m : ℕ) (ω : Ω m) : E := (lam * √((n m : ℝ) / (N m : ℝ))) • U_raw m ω
    let P_U : Measure E := multivariateGaussian 0 (crossCovMatrix P_X g_fbar g_fbar)
    have hU_raw_clt : TendstoInDistribution U_raw atTop id P P_U :=
      tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian_array hN_top
        (fun m ↦ (hXtilde_iid m).comp (fun _ ↦ g_fbar) (fun _ ↦ hg_fbar_meas))
        (fun m j ↦ (⟨hg_fbar_meas.aemeasurable, rfl⟩ : HasLaw g_fbar μ_fbar P_X).comp
          (hXtilde_law m j))
        hLp_fbar ⟨aemeasurable_id, by rw [Measure.map_id, hCov_fbar]⟩
    have hU_lam_clt : TendstoInDistribution U_lam atTop
        (fun x : E ↦ (lam * √r) • x) P P_U := by
      have hsc_tend : Tendsto (fun m ↦ lam * √((n m : ℝ) / (N m : ℝ))) atTop (𝓝 (lam * √r)) :=
        tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto r).comp hr_lim)
      exact hU_raw_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
        (W := fun m (_ : Ω m) ↦ lam * √((n m : ℝ) / (N m : ℝ)))
        (c := lam * √r) (g := fun p : E × ℝ ↦ p.2 • p.1)
        (continuous_snd.smul continuous_fst) (fun _ ↦ aemeasurable_const)
        (fun ε hε ↦ by
          simpa only [Real.dist_eq] using tendsto_measureReal_const_seq_sub P hsc_tend ε hε)
    have hU_lim_law : HasLaw (fun x : E ↦ (lam * √r) • x) (multivariateGaussian 0 S₁) P_U := by
      refine ⟨(continuous_const_smul _).measurable.aemeasurable, ?_⟩
      have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : E)
        hV_fbar0_psd (0 : E) (lam * √r)
      have hfun : (fun x : E ↦ (lam * √r) • x) = fun z : E ↦ (0 : E) + (lam * √r) • z := by
        ext x; simp
      have hcov : (lam * √r) ^ 2 • crossCovMatrix P_X g_fbar g_fbar = S₁ := by
        dsimp only [S₁]
        rw [V_fbar_def, smul_smul, mul_pow, Real.sq_sqrt hr_pos.le]
        ring_nf
      rw [hfun, hmap, smul_zero, add_zero, hcov]
    let V_term (m : ℕ) (ω : Ω m) : E :=
      (√(n m : ℝ))⁻¹ •
        (∑ i : Fin (n m), (g_true (X m ω i, Y m ω i) - lam • g_fbar (X m ω i)) -
          (n m : ℝ) • (-lam • m_fbar))
    let P_V : Measure E := multivariateGaussian 0 S₂
    have hV_clt : TendstoInDistribution V_term atTop id P P_V := by
      have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian_array hn_top
        (fun m ↦ (hXY_iid m).comp (fun _ z ↦ g_true z - lam • g_fbar z.1)
          (fun _ ↦ hdelta_meas))
        (fun m i ↦ (⟨hdelta_meas.aemeasurable, rfl⟩ :
          HasLaw (fun z : 𝒳 × 𝒴 ↦ g_true z - lam • g_fbar z.1) μ_delta P_XY).comp
            (hXY_law m i))
        hLp_delta ⟨aemeasurable_id, by rw [Measure.map_id, hCov_delta]⟩
      refine hclt.congr (fun m ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
        Filter.EventuallyEq.rfl
      dsimp only [V_term]
      rw [hm_delta_eq]
      rfl
    have hIndep_UV (m : ℕ) : IndepFun (U_lam m) (V_term m) (P m) := by
      let φU : (Fin (N m) → 𝒳) → E := fun xtilde ↦
        (lam * √((n m : ℝ) / (N m : ℝ))) •
          ((√(N m : ℝ))⁻¹ • (∑ j : Fin (N m), g_fbar (xtilde j) - (N m : ℝ) • m_fbar))
      let φV : ((Fin (n m) → 𝒳 × 𝒴) × (Fin K → ℳ)) → E := fun p ↦
        (√(n m : ℝ))⁻¹ •
          (∑ i : Fin (n m), (g_true (p.1 i) - lam • g_fbar (p.1 i).1) -
            (n m : ℝ) • (-lam • m_fbar))
      have hφU : Measurable φU :=
        (measurable_const_smul _).comp ((measurable_const_smul _).comp
          ((Finset.measurable_sum Finset.univ fun j _ ↦
            hg_fbar_meas.comp (measurable_pi_apply j)).sub_const _))
      have hφV : Measurable φV :=
        (measurable_const_smul _).comp
          ((Finset.measurable_sum Finset.univ fun i _ ↦
            ((hgrad_meas.comp (measurable_pi_apply i |>.comp measurable_fst)).sub
              ((hg_fbar_meas.comp
                (measurable_fst.comp (measurable_pi_apply i |>.comp measurable_fst))).const_smul
                lam))).sub_const _)
      exact (hIndep_unlabeled m).symm.comp hφU hφV
    have hSum_clt : TendstoInDistribution (fun m ω ↦ U_lam m ω + V_term m ω) atTop
        Z_lim P P_lim :=
      tendstoInDistribution_add_multivariateGaussian_of_indepFun hIndep_UV hS₁_psd hS₂_psd
        hU_lam_clt hU_lim_law hV_clt ⟨aemeasurable_id, Measure.map_id⟩
        (by simpa only [S_lin, S₁, S₂] using hZ_lim_law)
    -- Show remainder `√(n m) • Ψ_est m ω θstar - (U_lam m ω + V_term m ω) →ᵖ 0`
    let E_rem (m : ℕ) (ω : Ω m) : E :=
      √(n m : ℝ) • Ψ_est m ω θstar - (U_lam m ω + V_term m ω)
    have hE_rem_meas (m : ℕ) : AEMeasurable (E_rem m) (P m) := by
      have hm_U := hU_lam_clt.forall_aemeasurable m
      have hm_V := hV_clt.forall_aemeasurable m
      have hm_erm : AEMeasurable (fun ω ↦ (n m : ℝ)⁻¹ •
          ∑ i : Fin (n m), g_true (X m ω i, Y m ω i)) (P m) :=
        (measurable_const_smul _).comp_aemeasurable
          (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
            hgrad_meas.comp_aemeasurable (hXY_law m i).aemeasurable)
      have hm_Usum : AEMeasurable (fun ω ↦ ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) •
          ∑ k : Fin K, ∑ j : Fin (N m), g_pred (model m ω k) (Xtilde m ω j)) (P m) :=
        (measurable_const_smul _).comp_aemeasurable
          (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
            Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
              hg_pred_meas.comp_aemeasurable
                ((hm_meas m k).prodMk (hXtilde_law m j).aemeasurable))
      have hm_Lsum : AEMeasurable (fun ω ↦ (n m : ℝ)⁻¹ •
          ∑ k : Fin K, ∑ i ∈ D_k m k, g_pred (model m ω k) (X m ω i)) (P m) :=
        (measurable_const_smul _).comp_aemeasurable
          (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
            Finset.aemeasurable_fun_sum (D_k m k) fun i _ ↦
              hg_pred_meas.comp_aemeasurable
                ((hm_meas m k).prodMk (hX_law m i).aemeasurable))
      have hm_rect := hm_Usum.sub hm_Lsum
      have hm_psi : AEMeasurable (fun ω ↦ Ψ_est m ω θstar) (P m) :=
        hm_erm.add ((hlam_meas m).smul hm_rect)
      exact ((measurable_const_smul _).comp_aemeasurable hm_psi).sub (hm_U.add hm_V)
    have hPsi_est_meas (m : ℕ) : AEMeasurable (fun ω ↦ √(n m : ℝ) • Ψ_est m ω θstar) (P m) := by
      have hadd := (hE_rem_meas m).add
        ((hU_lam_clt.forall_aemeasurable m).add (hV_clt.forall_aemeasurable m))
      exact hadd.congr (Filter.Eventually.of_forall fun ω ↦ by
        change E_rem m ω + (U_lam m ω + V_term m ω) = _; simp [E_rem])
    have hRem_tend (ε : ℝ) (hε : 0 < ε) :
        Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖E_rem m ω‖}) atTop (𝓝 0) := by
      let δ_m : ℳ → E := fun m_k ↦ ∫ x, (g_pred m_k x - g_fbar x) ∂P_X
      let rect (m : ℕ) (ω : Ω m) : E :=
        ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
            g_pred (model m ω k) (Xtilde m ω j) -
          (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k, g_pred (model m ω k) (X m ω i)
      let swap_U (m : ℕ) (ω : Ω m) : E := (K : ℝ)⁻¹ • ∑ k : Fin K,
        (√((n m : ℝ) / (N m : ℝ))) • ((√(N m : ℝ))⁻¹ • ∑ j : Fin (N m),
          ((g_pred (model m ω k) (Xtilde m ω j) - g_fbar (Xtilde m ω j)) - δ_m (model m ω k)))
      let swap_L (m : ℕ) (ω : Ω m) : E := (√(n m : ℝ))⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
        ((g_pred (model m ω k) (X m ω i) - g_fbar (X m ω i)) - δ_m (model m ω k))
      let rect_fbar (m : ℕ) (ω : Ω m) : E :=
        √((n m : ℝ) / (N m : ℝ)) • U_raw m ω -
          ((√(n m : ℝ))⁻¹ • (∑ i : Fin (n m), g_fbar (X m ω i) - (n m : ℝ) • m_fbar))
      have hswap_U_tend (η : ℝ) (hη : 0 < η) :
          Tendsto (fun m ↦ (P m).real {ω | η ≤ ‖swap_U m ω‖}) atTop (𝓝 0) := by
        by_cases hK0 : K = 0
        · subst hK0
          have hemp : ∀ᶠ m in atTop, {ω : Ω m | η ≤ ‖swap_U m ω‖} = ∅ := by
            filter_upwards [hn_top.eventually_gt_atTop 0] with m hm
            exact False.elim (Nat.not_lt_zero _ ((hfold m).pos_of_pos hm))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hemp] with m hm; rw [hm, measureReal_empty]
        have hsum_tend := tendsto_measureReal_finsetSum_norm_ge
          (s := (Finset.univ : Finset (Fin K)))
          (A := fun k m ω ↦ (K : ℝ)⁻¹ •
            (√((n m : ℝ) / (N m : ℝ))) • ((√(N m : ℝ))⁻¹ • ∑ j : Fin (N m),
              ((g_pred (model m ω k) (Xtilde m ω j) - g_fbar (Xtilde m ω j)) -
                δ_m (model m ω k))))
          (fun k _ c hc ↦ by
            have hsc_tend : Tendsto (fun m ↦ (K : ℝ)⁻¹ * √((n m : ℝ) / (N m : ℝ))) atTop
                (𝓝 ((K : ℝ)⁻¹ * √r)) :=
              tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto r).comp hr_lim)
            have hraw (d : ℝ) (hd : 0 < d) := tendsto_measureReal_unlabeled_swap_ge hN_top hm_meas
              hg_pred_meas hg_fbar_meas hg_pred_Lp hXtilde_iid hXtilde_law hIndepU hVan k hd
            have hprod := tendsto_measureReal_smul_zero_of_bounded_prob
              (a := fun m (_ : Ω m) ↦ (K : ℝ)⁻¹ * √((n m : ℝ) / (N m : ℝ)))
              (c := (K : ℝ)⁻¹ * √r)
              (V := fun m ω ↦ (√(N m : ℝ))⁻¹ • ∑ j : Fin (N m),
                ((g_pred (model m ω k) (Xtilde m ω j) - g_fbar (Xtilde m ω j)) -
                  δ_m (model m ω k)))
              (fun d hd ↦ tendsto_measureReal_const_seq_sub P hsc_tend d hd)
              (fun d hd ↦ hraw d hd) hc
            refine hprod.congr fun m ↦ ?_; congr 2; ext ω
            rw [smul_smul, smul_smul, smul_smul, mul_assoc])
          η hη
        refine hsum_tend.congr fun m ↦ ?_; congr 2; ext ω
        simp only [swap_U, Finset.smul_sum]
      have hswap_L_tend (η : ℝ) (hη : 0 < η) :
          Tendsto (fun m ↦ (P m).real {ω | η ≤ ‖swap_L m ω‖}) atTop (𝓝 0) := by
        have hsum_tend := tendsto_measureReal_finsetSum_norm_ge
          (s := (Finset.univ : Finset (Fin K)))
          (A := fun k m ω ↦ (√(n m : ℝ))⁻¹ • ∑ i ∈ D_k m k,
            ((g_pred (model m ω k) (X m ω i) - g_fbar (X m ω i)) - δ_m (model m ω k)))
          (fun k _ c hc ↦ tendsto_measureReal_fold_swap_ge hn_top hfold hm_meas hg_pred_meas
            hg_fbar_meas hg_pred_Lp hX_iid (fun m i ↦ hX_law m i) hIndep_fold hVan k hc)
          η hη
        refine hsum_tend.congr fun m ↦ ?_; congr 2; ext ω
        simp only [swap_L, Finset.smul_sum]
      have hrect_eq : ∀ᶠ m in atTop, ∀ ω,
          √(n m : ℝ) • rect m ω = rect_fbar m ω + swap_U m ω - swap_L m ω := by
        filter_upwards [hn_top.eventually_gt_atTop 0, hN_top.eventually_gt_atTop 0] with m hm hNm ω
        have hK0 : K ≠ 0 := fun h0 ↦ by
          have hpos := (hfold m).pos_of_pos hm; rw [h0] at hpos; exact Nat.not_lt_zero _ hpos
        have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
        have hm0 : (n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hNm0 : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNm.ne'
        have hK0' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
        have hm_pos : (0 : ℝ) < n m := Nat.cast_pos.mpr hm
        have hNm_pos : (0 : ℝ) < N m := Nat.cast_pos.mpr hNm
        have hpart : ∑ k : Fin K, ∑ i ∈ D_k m k, g_fbar (X m ω i) =
            ∑ i : Fin (n m), g_fbar (X m ω i) :=
          Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (fold m i)) _
        have hcard_delta : (n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ _i ∈ D_k m k, δ_m (model m ω k) =
            (K : ℝ)⁻¹ • ∑ k : Fin K, δ_m (model m ω k) := by
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          congr 1
          have hcard : ((D_k m k).card : ℝ) * (K : ℝ) = (n m : ℝ) := by exact_mod_cast hfold m k
          field_simp [hm0, hK0']; linarith [hcard]
        have hU_m : (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹) • ((N m : ℝ) • m_fbar) =
            (√(n m : ℝ) : ℝ) • m_fbar := by
          rw [smul_smul, Real.sqrt_div hm_pos.le]
          have hsq := Real.mul_self_sqrt hNm_pos.le
          congr 1; field_simp [hNm0, (Real.sqrt_pos.mpr hNm_pos).ne']; linarith
        have hU_id : √(n m : ℝ) • (((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) • ∑ k : Fin K, ∑ j : Fin (N m),
            g_pred (model m ω k) (Xtilde m ω j)) =
            √((n m : ℝ) / (N m : ℝ)) • U_raw m ω + swap_U m ω +
              (√(n m : ℝ) * (K : ℝ)⁻¹) • ∑ k : Fin K, δ_m (model m ω k) +
              (√(n m : ℝ) : ℝ) • m_fbar := by
          have hsc : √(n m : ℝ) * ((N m : ℝ)⁻¹ * (K : ℝ)⁻¹) =
              (K : ℝ)⁻¹ * (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹) := by
            rw [Real.sqrt_div hm_pos.le]
            have hsq := Real.mul_self_sqrt hNm_pos.le
            field_simp [hNm0, hK0', (Real.sqrt_pos.mpr hNm_pos).ne']; linarith
          have hsc2 : √(n m : ℝ) * (K : ℝ)⁻¹ =
              (K : ℝ)⁻¹ * (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹ * (N m : ℝ)) := by
            rw [Real.sqrt_div hm_pos.le]
            have hsq := Real.mul_self_sqrt hNm_pos.le
            field_simp [hNm0, hK0', (Real.sqrt_pos.mpr hNm_pos).ne']; linarith
          dsimp only [swap_U, U_raw]
          rw [smul_smul, hsc, Finset.smul_sum]
          have hsum_k (k : Fin K) :
              ((K : ℝ)⁻¹ * (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹)) •
                ∑ j : Fin (N m), g_pred (model m ω k) (Xtilde m ω j) =
              ((K : ℝ)⁻¹ * (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹)) •
                ∑ j : Fin (N m), ((g_pred (model m ω k) (Xtilde m ω j) - g_fbar (Xtilde m ω j)) -
                  δ_m (model m ω k)) +
              ((K : ℝ)⁻¹ * (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹)) •
                ∑ j : Fin (N m), g_fbar (Xtilde m ω j) +
              ((K : ℝ)⁻¹ * (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹) * (N m : ℝ)) •
                δ_m (model m ω k) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_sub, smul_smul]
            abel
          rw [Finset.sum_congr rfl fun k _ ↦ hsum_k k, Finset.sum_add_distrib,
            Finset.sum_add_distrib]
          have hconst_fbar : ∑ _k : Fin K,
              ((K : ℝ)⁻¹ * (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹)) •
                ∑ j : Fin (N m), g_fbar (Xtilde m ω j) =
              (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹) •
                ∑ j : Fin (N m), g_fbar (Xtilde m ω j) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
              smul_smul]
            congr 1; field_simp [hK0']
          have hdelta_sum : ∑ k : Fin K,
              ((K : ℝ)⁻¹ * (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹) * (N m : ℝ)) •
                δ_m (model m ω k) =
              (√(n m : ℝ) * (K : ℝ)⁻¹) • ∑ k : Fin K, δ_m (model m ω k) := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hsc2]; ring_nf
          have hswap_U_eq : ∑ k : Fin K,
              ((K : ℝ)⁻¹ * (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹)) •
                ∑ j : Fin (N m), ((g_pred (model m ω k) (Xtilde m ω j) - g_fbar (Xtilde m ω j)) -
                  δ_m (model m ω k)) =
              (K : ℝ)⁻¹ • ∑ k : Fin K, √((n m : ℝ) / (N m : ℝ)) • (√(N m : ℝ))⁻¹ •
                ∑ j : Fin (N m), ((g_pred (model m ω k) (Xtilde m ω j) - g_fbar (Xtilde m ω j)) -
                  δ_m (model m ω k)) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_smul, smul_smul, mul_assoc]
          have hsplit : (√((n m : ℝ) / (N m : ℝ)) * (√(N m : ℝ))⁻¹) •
              ∑ j : Fin (N m), g_fbar (Xtilde m ω j) =
              √((n m : ℝ) / (N m : ℝ)) • (√(N m : ℝ))⁻¹ •
                (∑ j : Fin (N m), g_fbar (Xtilde m ω j) - (N m : ℝ) • m_fbar) +
              (√(n m : ℝ) : ℝ) • m_fbar := by
            rw [smul_smul, smul_sub, ← hU_m]; abel
          rw [hswap_U_eq, hconst_fbar, hdelta_sum, hsplit]
          abel
        have hL_id : √(n m : ℝ) • ((n m : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ D_k m k,
            g_pred (model m ω k) (X m ω i)) =
            (√(n m : ℝ))⁻¹ • (∑ i : Fin (n m), g_fbar (X m ω i) - (n m : ℝ) • m_fbar) +
              swap_L m ω +
              (√(n m : ℝ) * (K : ℝ)⁻¹) • ∑ k : Fin K, δ_m (model m ω k) +
              (√(n m : ℝ) : ℝ) • m_fbar := by
          have hsc : √(n m : ℝ) * (n m : ℝ)⁻¹ = (√(n m : ℝ))⁻¹ := by
            have hsq := Real.mul_self_sqrt hm_pos.le
            field_simp [hm0, (Real.sqrt_pos.mpr hm_pos).ne']; linarith
          have hm_extra : (√(n m : ℝ))⁻¹ • ((n m : ℝ) • m_fbar) =
              (√(n m : ℝ) : ℝ) • m_fbar := by
            rw [← hsc, smul_smul, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
          rw [smul_smul, hsc]
          have hsum_k (k : Fin K) : ∑ i ∈ D_k m k, g_pred (model m ω k) (X m ω i) =
              ∑ i ∈ D_k m k, ((g_pred (model m ω k) (X m ω i) - g_fbar (X m ω i)) -
                δ_m (model m ω k)) +
              ∑ i ∈ D_k m k, g_fbar (X m ω i) +
              ∑ _i ∈ D_k m k, δ_m (model m ω k) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by abel
          simp_rw [hsum_k, Finset.sum_add_distrib]
          rw [hpart, smul_add, smul_add, show (√(n m : ℝ))⁻¹ • ∑ k : Fin K, ∑ _i ∈ D_k m k,
              δ_m (model m ω k) = (√(n m : ℝ) * (K : ℝ)⁻¹) • ∑ k : Fin K, δ_m (model m ω k) by
            rw [← hsc, ← smul_smul, hcard_delta, smul_smul]]
          have hsub : (√(n m : ℝ))⁻¹ • ∑ i : Fin (n m), g_fbar (X m ω i) =
              (√(n m : ℝ))⁻¹ • (∑ i : Fin (n m), g_fbar (X m ω i) - (n m : ℝ) • m_fbar) +
                (√(n m : ℝ) : ℝ) • m_fbar := by
            rw [smul_sub, hm_extra]; abel
          rw [hsub]; simp only [swap_L]; abel
        dsimp only [rect, rect_fbar]
        rw [smul_sub, hU_id, hL_id]
        abel
      have hE_rem_eq : ∀ᶠ m in atTop, ∀ ω, E_rem m ω =
          (lam_hat m ω - lam) • rect_fbar m ω + lam_hat m ω • (swap_U m ω - swap_L m ω) := by
        filter_upwards [hn_top.eventually_gt_atTop 0, hN_top.eventually_gt_atTop 0, hrect_eq]
          with m hm hNm hreq ω
        have hm0 : (n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hm_pos : (0 : ℝ) < n m := Nat.cast_pos.mpr hm
        have hsc : √(n m : ℝ) * (n m : ℝ)⁻¹ = (√(n m : ℝ))⁻¹ := by
          have hsq := Real.mul_self_sqrt hm_pos.le
          field_simp [hm0, (Real.sqrt_pos.mpr hm_pos).ne']; linarith
        have hsc_V : (√(n m : ℝ))⁻¹ * (n m : ℝ) * (-lam) = -(lam * √(n m : ℝ)) := by
          have heq : (√(n m : ℝ))⁻¹ * (n m : ℝ) = √(n m : ℝ) := by
            rw [← hsc, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
          rw [heq]; ring
        have hV_split : (√(n m : ℝ))⁻¹ • ∑ i : Fin (n m), g_true (X m ω i, Y m ω i) =
            V_term m ω + lam • ((√(n m : ℝ))⁻¹ •
              (∑ i : Fin (n m), g_fbar (X m ω i) - (n m : ℝ) • m_fbar)) := by
          dsimp only [V_term]
          have hpart : ∑ i : Fin (n m), g_true (X m ω i, Y m ω i) =
              ∑ i : Fin (n m), (g_true (X m ω i, Y m ω i) - lam • g_fbar (X m ω i)) +
                lam • ∑ i : Fin (n m), g_fbar (X m ω i) := by
            rw [Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by abel
          have hm1 : (√(n m : ℝ))⁻¹ • ((n m : ℝ) • (-lam • m_fbar)) =
              -(lam * √(n m : ℝ)) • m_fbar := by
            rw [smul_smul, smul_smul, hsc_V]
          have hm2 : lam • ((√(n m : ℝ))⁻¹ • ((n m : ℝ) • m_fbar)) =
              (lam * √(n m : ℝ)) • m_fbar := by
            rw [smul_smul, smul_smul, ← hsc]
            congr 1; field_simp [hm0]
          rw [hpart, smul_add, smul_sub (√(n m : ℝ))⁻¹, smul_sub (√(n m : ℝ))⁻¹,
            smul_sub lam, hm1, smul_comm (√(n m : ℝ))⁻¹ lam, hm2]
          module
        have hsum_lam : lam • rect_fbar m ω =
            U_lam m ω - lam • ((√(n m : ℝ))⁻¹ •
              (∑ i : Fin (n m), g_fbar (X m ω i) - (n m : ℝ) • m_fbar)) := by
          dsimp only [rect_fbar, U_lam]
          rw [smul_sub, smul_smul]
        have hpsi_split : √(n m : ℝ) • Ψ_est m ω θstar =
            (√(n m : ℝ))⁻¹ • ∑ i : Fin (n m), g_true (X m ω i, Y m ω i) +
              lam_hat m ω • (√(n m : ℝ) • rect m ω) := by
          dsimp only [Ψ_est, rect, g_true, g_pred]
          rw [smul_add, smul_smul, hsc, smul_comm √(n m : ℝ) (lam_hat m ω)]
        have htot : √(n m : ℝ) • Ψ_est m ω θstar - (U_lam m ω + V_term m ω) =
            (lam_hat m ω - lam) • rect_fbar m ω +
              lam_hat m ω • (swap_U m ω - swap_L m ω) := by
          rw [hpsi_split, hV_split, hreq ω]
          have heq1 : U_lam m ω + V_term m ω =
              (V_term m ω + lam • ((√(n m : ℝ))⁻¹ •
                (∑ i : Fin (n m), g_fbar (X m ω i) - (n m : ℝ) • m_fbar))) +
                lam • rect_fbar m ω := by
            rw [hsum_lam]; abel
          rw [heq1]
          have hdist : lam_hat m ω • (rect_fbar m ω + swap_U m ω - swap_L m ω) =
              lam_hat m ω • rect_fbar m ω + lam_hat m ω • (swap_U m ω - swap_L m ω) := by
            rw [add_sub_assoc, smul_add]
          rw [hdist, sub_smul]
          abel
        dsimp only [E_rem]
        exact htot
      have hrect_fbar_tight : ∀ η : ℝ, 0 < η → ∃ K_f : ℝ, 1 ≤ K_f ∧
          ∀ᶠ m in atTop, (P m).real {ω | K_f ≤ ‖rect_fbar m ω‖} < η := by
        intro η hη
        simpa only [rect_fbar, U_raw, hm_fbar_eq] using
          exists_tight_bound_rectifier_fbar hn_top hN_top hr_lim hg_fbar_meas hg_fbar_Lp
            hX_iid hX_law hXtilde_iid hXtilde_law hη
      have hterm1 : ∀ c : ℝ, 0 < c → Tendsto (fun m ↦ (P m).real
          {ω | c ≤ ‖(lam_hat m ω - lam) • rect_fbar m ω‖}) atTop (𝓝 0) :=
        fun c hc ↦ tendsto_measureReal_smul_zero_of_tight
          (fun d hd ↦ hlam_cons d hd) hrect_fbar_tight hc
      have hswap_diff : ∀ c : ℝ, 0 < c → Tendsto (fun m ↦ (P m).real
          {ω | c ≤ ‖swap_U m ω - swap_L m ω‖}) atTop (𝓝 0) := by
        intro c hc
        have hadd := tendsto_measureReal_norm_add_le
          (A := swap_U) (B := fun m ω ↦ -swap_L m ω) hswap_U_tend
          (fun d hd ↦ by simpa only [norm_neg] using hswap_L_tend d hd) hc
        simpa only [← sub_eq_add_neg] using hadd
      have hterm2 : ∀ c : ℝ, 0 < c → Tendsto (fun m ↦ (P m).real
          {ω | c ≤ ‖lam_hat m ω • (swap_U m ω - swap_L m ω)‖}) atTop (𝓝 0) :=
        fun c hc ↦ tendsto_measureReal_smul_zero_of_bounded_prob hlam_cons hswap_diff hc
      have hcomb := tendsto_measureReal_norm_add_le hterm1 hterm2 hε
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (by simpa only [zero_add] using hcomb)
      filter_upwards [hE_rem_eq] with m hm_eq
      refine measureReal_mono fun ω hω ↦ ?_
      simpa only [Set.mem_ofPred_eq, hm_eq ω] using hω
    exact tendstoInDistribution_of_tendsto_measure_dist_ge hSum_clt hPsi_est_meas fun ε hε ↦ by
      simpa only [dist_eq_norm, E_rem] using hRem_tend ε hε
  have hW_sand : HasLaw W (multivariateGaussian 0 (H_star⁻¹ * S_lin * H_star⁻¹.transpose)) P' := by
    have hinv_symm : H_star⁻¹.transpose = H_star⁻¹ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH_symm.inv.eq
    simpa only [sigmaCppi_def, S_lin, hinv_symm] using hW
  exact tendstoInDistribution_huber_sandwich_multivariateGaussian hH_det hS_lin_psd hr_rate hΨ0
    hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont hCLT hZ_lim_law hW_sand

end TheoremOne

/-! ### Non-Vacuity Witness for Theorem 1 -/

section Witness

private noncomputable def witnessMu0 : Measure Bool := (2 : ENNReal)⁻¹ • Measure.count
private noncomputable def witnessPairMu : Measure (Bool × Bool) := witnessMu0.prod witnessMu0
private def witnessXVal (b : Bool) : ℝ := if b then 1 else -1
private def witnessEvalModel (b x : Bool) : ℝ := if b then witnessXVal x else 0
private def witnessEmb (p : Bool × Bool) : Bool × ℝ := (p.1, witnessXVal p.1 + witnessXVal p.2)
private noncomputable def witnessPXY : Measure (Bool × ℝ) := witnessPairMu.map witnessEmb

private noncomputable def witnessModelMu (m : ℕ) : Measure Bool :=
  (1 - ((m + 2 : ℕ) : ENNReal)⁻¹) • Measure.dirac true +
    ((m + 2 : ℕ) : ENNReal)⁻¹ • Measure.dirac false
private lemma witnessMu0_isProb : IsProbabilityMeasure witnessMu0 :=
  ⟨by simp [witnessMu0, Measure.count_apply_finite, ENNReal.inv_mul_cancel]⟩
private lemma witnessMu0_real_singleton (b : Bool) : witnessMu0.real {b} = (2 : ℝ)⁻¹ := by
  simp [witnessMu0, Measure.real, Measure.count_apply_finite, ENNReal.toReal_inv]
private lemma witnessPairMu_isProb : IsProbabilityMeasure witnessPairMu := by
  have := witnessMu0_isProb; exact Measure.prod.instIsProbabilityMeasure _ _
private lemma witnessPairMu_real_singleton (p : Bool × Bool) :
    witnessPairMu.real {p} = (4 : ℝ)⁻¹ := by
  have := witnessMu0_isProb; rcases p with ⟨a, b⟩
  rw [witnessPairMu, Measure.real,
    show ({(a, b)} : Set (Bool × Bool)) = {a} ×ˢ {b} from Set.singleton_prod_singleton.symm,
    Measure.prod_prod]
  simp [witnessMu0, Measure.count_apply_finite, ENNReal.toReal_mul, ENNReal.toReal_inv]; norm_num
private lemma witnessModelMu_isProb (m : ℕ) : IsProbabilityMeasure (witnessModelMu m) :=
  ⟨by
    have hle : ((m : ENNReal) + 2)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by norm_cast; omega)
    simpa [witnessModelMu] using tsub_add_cancel_of_le hle⟩
private lemma witnessModelMu_real_false (m : ℕ) :
    (witnessModelMu m).real {false} = ((m + 2 : ℕ) : ℝ)⁻¹ := by
  rw [witnessModelMu, Measure.real]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton false),
    Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (by decide : true ∉ ({false} : Set Bool)),
    Pi.one_apply, mul_zero, zero_add, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
private lemma witnessPXY_isProb : IsProbabilityMeasure witnessPXY := by
  have := witnessPairMu_isProb
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite witnessEmb).aemeasurable).mpr
    witnessPairMu_isProb
private lemma witnessPXY_map_fst : witnessPXY.map Prod.fst = witnessMu0 := by
  have := witnessMu0_isProb
  rw [witnessPXY, Measure.map_map measurable_fst (measurable_of_finite witnessEmb),
    show Prod.fst ∘ witnessEmb = Prod.fst from rfl, witnessPairMu, Measure.map_fst_prod,
    measure_univ, one_smul]
private lemma witnessXVal_int : ∫ b : Bool, witnessXVal b ∂witnessMu0 = 0 := by
  have := witnessMu0_isProb; simp [witnessXVal, integral_fintype, witnessMu0_real_singleton]
private lemma witnessXVal_var : Var[witnessXVal; witnessMu0] = 1 := by
  have := witnessMu0_isProb
  rw [variance_of_integral_eq_zero (measurable_of_finite witnessXVal).aemeasurable witnessXVal_int]
  simp [witnessXVal, integral_fintype, witnessMu0_real_singleton]
private lemma witnessEvalModel_int (b : Bool) :
    ∫ x : Bool, witnessEvalModel b x ∂witnessMu0 = 0 := by
  cases b <;> simp [witnessEvalModel, witnessXVal_int]
private lemma witnessEvalModel_var (b : Bool) :
    Var[witnessEvalModel b; witnessMu0] = if b then 1 else 0 := by
  cases b
  · have h0 : witnessEvalModel false = (0 : Bool → ℝ) := rfl; simp [h0, variance_zero]
  · have h1 : witnessEvalModel true = witnessXVal := rfl; simp [h1, witnessXVal_var]
private lemma witnessPair_sum_int :
    ∫ p : Bool × Bool, (witnessXVal p.1 + witnessXVal p.2) ∂witnessPairMu = 0 := by
  have := witnessPairMu_isProb
  simp [integral_fintype, witnessPairMu_real_singleton, witnessXVal,
    Fintype.sum_prod_type]; norm_num
private lemma witnessPair_sum_sq_int :
    ∫ p : Bool × Bool, (witnessXVal p.1 + witnessXVal p.2) ^ 2 ∂witnessPairMu = 2 := by
  have := witnessPairMu_isProb
  simp [integral_fintype, witnessPairMu_real_singleton, witnessXVal,
    Fintype.sum_prod_type]; norm_num
private lemma witnessPair_sum_var :
    Var[fun p : Bool × Bool ↦ witnessXVal p.1 + witnessXVal p.2; witnessPairMu] = 2 := by
  rw [variance_of_integral_eq_zero (measurable_of_finite _).aemeasurable witnessPair_sum_int]
  exact witnessPair_sum_sq_int

private abbrev WitnessIdx (m : ℕ) : Type := Fin (2 * (m + 1)) ⊕ Fin (2 * (m + 1)) ⊕ Fin 2
private abbrev WitnessOmega (m : ℕ) : Type := WitnessIdx m → Bool × Bool
private noncomputable def witnessCoordMu (m : ℕ) : WitnessIdx m → Measure (Bool × Bool)
  | Sum.inl _ => witnessPairMu
  | Sum.inr (Sum.inl _) => witnessPairMu
  | Sum.inr (Sum.inr _) => (witnessModelMu m).prod witnessMu0
private lemma witnessCoordMu_isProb (m : ℕ) (idx : WitnessIdx m) :
    IsProbabilityMeasure (witnessCoordMu m idx) := by
  have := witnessModelMu_isProb m; have := witnessMu0_isProb
  rcases idx with _ | (_ | _)
  · exact witnessPairMu_isProb
  · exact witnessPairMu_isProb
  · exact Measure.prod.instIsProbabilityMeasure _ _
private noncomputable def witnessP (m : ℕ) : Measure (WitnessOmega m) :=
  Measure.pi (witnessCoordMu m)
private lemma witnessP_isProb (m : ℕ) : IsProbabilityMeasure (witnessP m) := by
  have := witnessCoordMu_isProb m; exact Measure.pi.instIsProbabilityMeasure _

private def witnessLoss (θ : EuclideanSpace ℝ (Fin 1)) (_ : Bool) (y : ℝ) : ℝ := (y - θ 0) ^ 2 / 2
private def witnessGradLoss (θ : EuclideanSpace ℝ (Fin 1)) (_ : Bool) (y : ℝ) :
    EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ θ 0 - y)
private def witnessLamHat (m : ℕ) (_ : WitnessOmega m) : ℝ := (1 / 2 : ℝ) + ((m + 2 : ℕ) : ℝ)⁻¹
private def witnessBarY (m : ℕ) (ω : WitnessOmega m) : ℝ :=
  ((2 * (m + 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * (m + 1)),
    (witnessXVal (ω (Sum.inl i)).1 + witnessXVal (ω (Sum.inl i)).2)
private def witnessBarU (m : ℕ) (ω : WitnessOmega m) : ℝ :=
  ((2 * (m + 1) : ℕ) : ℝ)⁻¹ * (2 : ℝ)⁻¹ * ∑ k : Fin 2, ∑ j : Fin (2 * (m + 1)),
    witnessEvalModel (ω (Sum.inr (Sum.inr k))).1 (ω (Sum.inr (Sum.inl j))).1
private def witnessBarL (m : ℕ) (ω : WitnessOmega m) : ℝ :=
  ((2 * (m + 1) : ℕ) : ℝ)⁻¹ * ∑ k : Fin 2,
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (m + 1)) ↦ finProdFold 2 (m + 1) i = k),
      witnessEvalModel (ω (Sum.inr (Sum.inr k))).1 (ω (Sum.inl i)).1
private def witnessCEst (m : ℕ) (ω : WitnessOmega m) : ℝ :=
  witnessBarY m ω + witnessLamHat m ω * (witnessBarU m ω - witnessBarL m ω)
private def witnessThetaHat (m : ℕ) (ω : WitnessOmega m) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ witnessCEst m ω)

private lemma witness_loss_fderiv (θ : EuclideanSpace ℝ (Fin 1)) (x : Bool) (y : ℝ) :
    HasFDerivAt (fun t ↦ witnessLoss t x y) (innerSL ℝ (witnessGradLoss θ x y)) θ := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have h1 := (((hasFDerivAt_const y θ).sub p₀.hasFDerivAt).pow 2).const_mul (2 : ℝ)⁻¹
  have hfun : (fun t : EuclideanSpace ℝ (Fin 1) ↦ witnessLoss t x y) =
      fun t ↦ (2 : ℝ)⁻¹ * ((fun _ : EuclideanSpace ℝ (Fin 1) ↦ y) - ⇑p₀) t ^ 2 := by
    ext t; simp only [witnessLoss, Pi.sub_apply, p₀, EuclideanSpace.coe_proj]; ring
  have hclm : (2 : ℝ)⁻¹ • ((2 • ((fun _ : EuclideanSpace ℝ (Fin 1) ↦ y) - ⇑p₀) θ ^ (2 - 1)) •
        ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) - p₀)) =
      innerSL ℝ (witnessGradLoss θ x y) := by
    ext v
    simp only [smul_apply, sub_apply, zero_apply, Pi.sub_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial,
      smul_eq_mul, witnessGradLoss, p₀, EuclideanSpace.coe_proj]; ring
  rw [hfun, ← hclm]; exact h1

private lemma witness_pop_min : IsPopulationMinimizer witnessLoss witnessPXY 0 := by
  have := witnessPairMu_isProb; have hemb : Measurable witnessEmb := measurable_of_finite witnessEmb
  rw [isPopulationMinimizer_iff]; intro θ; simp only [populationLoss_apply, witnessPXY]
  have hm (t : EuclideanSpace ℝ (Fin 1)) :
      AEStronglyMeasurable (fun z : Bool × ℝ ↦ witnessLoss t z.1 z.2) witnessPXY :=
    (((continuous_snd.sub continuous_const).pow 2).div_const 2).measurable.aestronglyMeasurable
  rw [integral_map hemb.aemeasurable (hm 0), integral_map hemb.aemeasurable (hm θ)]
  have hdiff : ∫ p : Bool × Bool, witnessLoss θ (witnessEmb p).1 (witnessEmb p).2 ∂witnessPairMu -
      ∫ p : Bool × Bool, witnessLoss 0 (witnessEmb p).1 (witnessEmb p).2 ∂witnessPairMu =
      (θ 0) ^ 2 / 2 := by
    rw [← integral_sub Integrable.of_finite Integrable.of_finite,
      show (fun p : Bool × Bool ↦ witnessLoss θ (witnessEmb p).1 (witnessEmb p).2 -
          witnessLoss 0 (witnessEmb p).1 (witnessEmb p).2) =
        fun p ↦ (θ 0) ^ 2 / 2 - θ 0 * (witnessXVal p.1 + witnessXVal p.2) from
        funext fun p ↦ by simp only [witnessLoss, witnessEmb, PiLp.zero_apply]; ring,
      integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, witnessPair_sum_int, mul_zero, sub_zero]
  linarith [sq_nonneg (θ 0)]

private lemma witness_condCov_eq (b : Bool) :
    condGradDiffCov (witnessPXY.map Prod.fst)
      (fun m' x ↦ witnessGradLoss 0 x (witnessEvalModel m' x))
      (fun x ↦ witnessGradLoss 0 x (witnessXVal x)) b 0 0 = if b then 0 else 1 := by
  rw [condGradDiffCov_apply, witnessPXY_map_fst]
  cases b
  · rw [show (fun x : Bool ↦ witnessGradLoss 0 x (witnessEvalModel false x) 0 -
        witnessGradLoss 0 x (witnessXVal x) 0) = witnessXVal from
      funext fun x ↦ by simp [witnessGradLoss, witnessEvalModel],
      covariance_self (measurable_of_finite _).aemeasurable, witnessXVal_var]; rfl
  · rw [show (fun x : Bool ↦ witnessGradLoss 0 x (witnessEvalModel true x) 0 -
        witnessGradLoss 0 x (witnessXVal x) 0) = fun _ ↦ 0 from
      funext fun x ↦ by simp [witnessGradLoss, witnessEvalModel]]; simp [covariance]

private lemma witness_Vf_eq :
    V_fbar (witnessPXY.map Prod.fst) (fun x ↦ witnessGradLoss 0 x (witnessXVal x)) (1 / 2) 0 0 =
      (4 : ℝ)⁻¹ := by
  rw [V_fbar_apply, witnessPXY_map_fst,
    show (fun x : Bool ↦ witnessGradLoss 0 x (witnessXVal x) 0) = -witnessXVal from
      funext fun x ↦ by simp [witnessGradLoss],
    covariance_self (measurable_of_finite _).aemeasurable, variance_neg, witnessXVal_var]; norm_num

private lemma witness_Vd_eq :
    V_Delta witnessPXY (fun z ↦ witnessGradLoss 0 z.1 z.2)
      (fun x ↦ witnessGradLoss 0 x (witnessXVal x)) (1 / 2) 0 0 = 5 / 4 := by
  have := witnessPairMu_isProb; rw [V_Delta_apply, witnessPXY]
  have hproj : Measurable (fun z : Bool × ℝ ↦
      witnessGradLoss 0 z.1 z.2 0 - (1 / 2 : ℝ) * witnessGradLoss 0 z.1 (witnessXVal z.1) 0) :=
    (measurable_const.sub measurable_snd).sub (measurable_const.mul
      ((measurable_of_finite (fun x : Bool ↦ witnessGradLoss 0 x (witnessXVal x) 0)).comp
        measurable_fst))
  rw [covariance_map hproj.aestronglyMeasurable hproj.aestronglyMeasurable
      (measurable_of_finite witnessEmb).aemeasurable,
    covariance_self (measurable_of_finite _).aemeasurable,
    show ((fun z : Bool × ℝ ↦ witnessGradLoss 0 z.1 z.2 0 -
        (1 / 2 : ℝ) * witnessGradLoss 0 z.1 (witnessXVal z.1) 0) ∘ witnessEmb) =
      fun p : Bool × Bool ↦ -(1 / 2 : ℝ) * witnessXVal p.1 - witnessXVal p.2 from
      funext fun p ↦ by simp [witnessGradLoss, witnessEmb]; ring,
    variance_of_integral_eq_zero (measurable_of_finite _).aemeasurable (by
      simp [integral_fintype, witnessPairMu_real_singleton, witnessXVal, Fintype.sum_prod_type]
      norm_num)]
  simp [integral_fintype, witnessPairMu_real_singleton, witnessXVal,
    Fintype.sum_prod_type]; norm_num

private lemma witness_isTunedCppiMinimizer (m : ℕ) (x : Fin (2 * (m + 1)) → Bool)
    (y : Fin (2 * (m + 1)) → ℝ) (xtilde : Fin (2 * (m + 1)) → Bool)
    (f : Fin 2 → Bool → ℝ) (lam' : ℝ) :
    IsTunedCppiMinimizer witnessLoss x y xtilde (finProdFold 2 (m + 1)) f lam'
      (WithLp.toLp 2 (fun _ : Fin 1 ↦
        ((2 * (m + 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * (m + 1)), y i +
          lam' * (((2 * (m + 1) : ℕ) : ℝ)⁻¹ * (2 : ℝ)⁻¹ *
              ∑ k : Fin 2, ∑ j : Fin (2 * (m + 1)), f k (xtilde j) -
            ((2 * (m + 1) : ℕ) : ℝ)⁻¹ * ∑ k : Fin 2,
              ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (m + 1)) ↦
                finProdFold 2 (m + 1) i = k), f k (x i)))) := by
  let n₀ := 2 * (m + 1); have hn_ne : (n₀ : ℝ) ≠ 0 := by positivity
  let D_k (k : Fin 2) := Finset.univ.filter fun i : Fin n₀ ↦ finProdFold 2 (m + 1) i = k
  let barY := (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, y i
  let barU := (n₀ : ℝ)⁻¹ * (2 : ℝ)⁻¹ * ∑ k : Fin 2, ∑ j : Fin n₀, f k (xtilde j)
  let barL := (n₀ : ℝ)⁻¹ * ∑ k : Fin 2, ∑ i ∈ D_k k, f k (x i)
  let c := barY + lam' * (barU - barL)
  rw [isTunedCppiMinimizer_iff]; intro θ; simp only [tunedCppiLoss_apply, witnessLoss]
  let Aθ := (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (y i - θ 0) ^ 2 / 2
  let Ac := (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (y i - c) ^ 2 / 2
  let Bθ := (n₀ : ℝ)⁻¹ * (2 : ℝ)⁻¹ * ∑ k : Fin 2, ∑ j : Fin n₀, (f k (xtilde j) - θ 0) ^ 2 / 2
  let Bc := (n₀ : ℝ)⁻¹ * (2 : ℝ)⁻¹ * ∑ k : Fin 2, ∑ j : Fin n₀, (f k (xtilde j) - c) ^ 2 / 2
  let Cθ := (n₀ : ℝ)⁻¹ * ∑ k : Fin 2, ∑ i ∈ D_k k, (f k (x i) - θ 0) ^ 2 / 2
  let Cc := (n₀ : ℝ)⁻¹ * ∑ k : Fin 2, ∑ i ∈ D_k k, (f k (x i) - c) ^ 2 / 2
  change Ac + lam' * (Bc - Cc) ≤ Aθ + lam' * (Bθ - Cθ)
  let d : ℝ := θ 0 - c
  have hsum_q (s : Finset (Fin n₀)) (a : Fin n₀ → ℝ) :
      ∑ i ∈ s, (a i - θ 0) ^ 2 / 2 - ∑ i ∈ s, (a i - c) ^ 2 / 2 =
        (s.card : ℝ) * (d ^ 2 / 2 + d * c) - d * ∑ i ∈ s, a i := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ ↦ (by dsimp only [d]; ring :
        (a i - θ 0) ^ 2 / 2 - (a i - c) ^ 2 / 2 = d ^ 2 / 2 + d * c - d * a i),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard (k : Fin 2) : ((D_k k).card : ℝ) = (n₀ : ℝ) / 2 := by
    have h : ((D_k k).card : ℝ) * 2 = (n₀ : ℝ) := by
      exact_mod_cast isEqualSizeFold_finProdFold 2 (m + 1) k
    linarith
  have h1 : Aθ - Ac = d ^ 2 / 2 + d * c - d * barY := by
    dsimp only [Aθ, Ac]; rw [← mul_sub, hsum_q Finset.univ y]
    simp only [Finset.card_univ, Fintype.card_fin]; dsimp only [barY]; field_simp [hn_ne]
  have h2 : Bθ - Bc = d ^ 2 / 2 + d * c - d * barU := by
    dsimp only [Bθ, Bc]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [Finset.sum_congr rfl fun k _ ↦ by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        hsum_q Finset.univ (fun j ↦ f k (xtilde j))]
    dsimp only [barU]; simp only [Fin.sum_univ_two]; field_simp [hn_ne]; ring
  have h3 : Cθ - Cc = d ^ 2 / 2 + d * c - d * barL := by
    dsimp only [Cθ, Cc]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [Finset.sum_congr rfl fun k _ ↦ by
      simpa only [hcard k] using hsum_q (D_k k) (fun i ↦ f k (x i))]
    dsimp only [barL]; simp only [Fin.sum_univ_two]; field_simp [hn_ne]; ring
  have htot : (Aθ + lam' * (Bθ - Cθ)) - (Ac + lam' * (Bc - Cc)) = d ^ 2 / 2 := by
    linear_combination h1 + lam' * (h2 - h3)
  linarith [sq_nonneg d]

private lemma witness_tendsto_inv_sqrt (c : ℝ) :
    Tendsto (fun m : ℕ ↦ c * ((2 * (m + 1) : ℕ) : ℝ)⁻¹ * √((2 * (m + 1) : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hsqrt_top : Tendsto (fun m : ℕ ↦ √((2 * (m + 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨⌈max 0 B ^ 2⌉₊, fun m hm ↦ by
      have h1 : max 0 B ^ 2 ≤ ((2 * (m + 1) : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈max 0 B ^ 2⌉₊ ≤ 2 * (m + 1)))
      exact (le_max_right 0 B).trans
        ((Real.sqrt_sq (le_max_left 0 B)).symm.trans_le (Real.sqrt_le_sqrt h1))⟩
  rw [← mul_zero c]
  refine ((tendsto_inv_atTop_zero.comp hsqrt_top).const_mul c).congr fun m ↦ ?_
  have hm_pos : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by positivity
  simp only [Function.comp_def]; field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
  rw [Real.sq_sqrt hm_pos.le]

private lemma witness_evalModel_sum_cons {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (hcard : ∀ m, Fintype.card (ι m) ≤ 2 * (m + 1))
    {mod : (m : ℕ) → WitnessOmega m → Bool} {Xarr : (m : ℕ) → WitnessOmega m → ι m → Bool}
    (hmod_law : ∀ m, HasLaw (mod m) (witnessModelMu m) (witnessP m))
    (hX_iid : ∀ m, iIndepFun (fun j ω ↦ Xarr m ω j) (witnessP m))
    (hX_law : ∀ m (j : ι m), HasLaw (fun ω ↦ Xarr m ω j) witnessMu0 (witnessP m))
    (hInd : ∀ m, IndepFun (mod m) (Xarr m) (witnessP m)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ (witnessP m).real {ω | ε ≤ ‖((2 * (m + 1) : ℕ) : ℝ)⁻¹ *
      ∑ j : ι m, witnessEvalModel (mod m ω) (Xarr m ω j)‖}) atTop (𝓝 0) := by
  have := witnessMu0_isProb
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) (witness_tendsto_inv_sqrt ε⁻¹)
  have := witnessP_isProb m; have := witnessModelMu_isProb m
  have hInt : Integrable (fun ω ↦ √(Var[witnessEvalModel (mod m ω); witnessMu0])) (witnessP m) :=
    (hmod_law m).integrable_fun_comp (f := fun b : Bool ↦ √(Var[witnessEvalModel b; witnessMu0]))
      Integrable.of_finite
  have hM := mul_measureReal_abs_sum_centered_le
    (P₀ := witnessP m) (P_X := witnessMu0) (h := witnessEvalModel) (mod := mod m) (Xarr := Xarr m)
    (scale := ((2 * (m + 1) : ℕ) : ℝ)⁻¹) (thr := ε) (by positivity) (hmod_law m).aemeasurable
    (measurable_of_finite _) (fun _ ↦ MemLp.of_discrete) (hX_iid m) (hX_law m) (hInd m) hInt
  simp only [witnessEvalModel_int, sub_zero] at hM
  have hint_le : ∫ ω, √(Var[witnessEvalModel (mod m ω); witnessMu0]) ∂(witnessP m) ≤ 1 :=
    (integral_mono hInt (integrable_const 1) fun ω ↦ by
      rw [witnessEvalModel_var]; cases mod m ω <;> simp).trans (by simp [probReal_univ])
  calc (witnessP m).real {ω | ε ≤ ‖((2 * (m + 1) : ℕ) : ℝ)⁻¹ *
          ∑ j : ι m, witnessEvalModel (mod m ω) (Xarr m ω j)‖}
      = ε⁻¹ * (ε * (witnessP m).real {ω | ε ≤ |((2 * (m + 1) : ℕ) : ℝ)⁻¹ *
          ∑ j : ι m, witnessEvalModel (mod m ω) (Xarr m ω j)|}) := by
        simp only [Real.norm_eq_abs]; field_simp [hε.ne']
    _ ≤ ε⁻¹ * (((2 * (m + 1) : ℕ) : ℝ)⁻¹ * √((2 * (m + 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hM.trans ((mul_le_of_le_one_right (by positivity) hint_le).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hcard m))
            (by positivity)))) (inv_nonneg.mpr hε.le)
    _ = ε⁻¹ * ((2 * (m + 1) : ℕ) : ℝ)⁻¹ * √((2 * (m + 1) : ℕ) : ℝ) := by ring

private lemma witness_theta_dep_Xtilde :
    ∃ (m : ℕ) (ω₁ ω₂ : WitnessOmega m),
      (fun i ↦ (ω₁ (Sum.inl i)).1) = (fun i ↦ (ω₂ (Sum.inl i)).1) ∧
      (fun i ↦ witnessXVal (ω₁ (Sum.inl i)).1 + witnessXVal (ω₁ (Sum.inl i)).2) =
        (fun i ↦ witnessXVal (ω₂ (Sum.inl i)).1 + witnessXVal (ω₂ (Sum.inl i)).2) ∧
      (fun k ↦ (ω₁ (Sum.inr (Sum.inr k))).1) = (fun k ↦ (ω₂ (Sum.inr (Sum.inr k))).1) ∧
      witnessLamHat m ω₁ = witnessLamHat m ω₂ ∧ witnessThetaHat m ω₁ ≠ witnessThetaHat m ω₂ := by
  let ω₁ : WitnessOmega 0 := fun _ ↦ (true, true)
  let ω₂ : WitnessOmega 0 := fun | Sum.inr (Sum.inl _) => (false, true) | _ => (true, true)
  refine ⟨0, ω₁, ω₂, rfl, rfl, rfl, rfl, fun heq ↦ ?_⟩
  have h0 : witnessCEst 0 ω₁ = witnessCEst 0 ω₂ := congrArg (fun v ↦ v 0) heq
  have hU1 : witnessBarU 0 ω₁ = 1 := by
    simp only [witnessBarU, ω₁, witnessEvalModel, witnessXVal, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hU2 : witnessBarU 0 ω₂ = -1 := by
    simp only [witnessBarU, ω₂, witnessEvalModel, witnessXVal, ↓reduceIte, Bool.false_eq_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hLam : witnessLamHat 0 ω₁ = 1 := by simp only [witnessLamHat]; norm_num
  have hY : witnessBarY 0 ω₁ = witnessBarY 0 ω₂ := rfl
  have hL : witnessBarL 0 ω₁ = witnessBarL 0 ω₂ := rfl
  have hLam2 : witnessLamHat 0 ω₂ = 1 := hLam
  simp only [witnessCEst, hY, hL, hLam, hLam2, hU1, hU2] at h0; linarith

private lemma witness_theta_meas (m : ℕ) : AEMeasurable (witnessThetaHat m) (witnessP m) := by
  have hm_ev := measurable_of_finite (Function.uncurry witnessEvalModel)
  have hY : Measurable (witnessBarY m) := (Finset.measurable_sum Finset.univ fun _ _ ↦
    ((measurable_of_finite witnessXVal).comp (measurable_fst.comp (measurable_pi_apply _))).add
    ((measurable_of_finite witnessXVal).comp
      (measurable_snd.comp (measurable_pi_apply _)))).const_mul _
  have hU : Measurable (witnessBarU m) := (Finset.measurable_sum Finset.univ fun k _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ hm_ev.comp
      ((measurable_fst.comp (measurable_pi_apply (Sum.inr (Sum.inr k)))).prodMk
        (measurable_fst.comp (measurable_pi_apply (Sum.inr (Sum.inl j)))))).const_mul _
  have hL : Measurable (witnessBarL m) := (Finset.measurable_sum Finset.univ fun k _ ↦
    Finset.measurable_sum _ fun i _ ↦ hm_ev.comp
      ((measurable_fst.comp (measurable_pi_apply (Sum.inr (Sum.inr k)))).prodMk
        (measurable_fst.comp (measurable_pi_apply (Sum.inl i))))).const_mul _
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  rw [show witnessThetaHat m = fun ω ↦ L (witnessCEst m ω) from
    funext fun ω ↦ by ext i; fin_cases i; simp [witnessThetaHat, L]]
  exact (L.measurable.comp (hY.add (measurable_const.mul (hU.sub hL)))).aemeasurable

/-- Concrete non-vacuity witness verifying that all hypotheses of
`tendstoInDistribution_tunedCppi_multivariateGaussian` hold simultaneously on a genuinely active
binary-covariate mean-estimation instance (`I₀ = Fin 1`, `𝒳 = Bool`, `𝒴 = ℝ`, `ℳ = Bool`,
`K = 2`, `r = 1`, `lam = 1 / 2`) with covariate-dependent fold predictors, strictly positive
`V_fbar`, `V_Delta`, and `sigmaCppi`, strictly positive conditional gradient-difference variance
with probability `1 / (m + 2)` at every finite `m`, an `Xtilde`-dependent tuned CPPI minimizer,
and asymptotic Gaussian convergence. -/
theorem exists_tunedCppi_asymptotic_normality_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ m, MeasurableSpace (Ω m)) (P : (m : ℕ) → Measure (Ω m))
      (_ : ∀ m, IsProbabilityMeasure (P m))
      (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (P_XY : Measure (Bool × ℝ))
      (K : ℕ) (n N : ℕ → ℕ) (r lam δ : ℝ)
      (loss : EuclideanSpace ℝ (Fin 1) → Bool → ℝ → ℝ)
      (gradLoss : EuclideanSpace ℝ (Fin 1) → Bool → ℝ → EuclideanSpace ℝ (Fin 1))
      (hessLoss : Bool → ℝ → Matrix (Fin 1) (Fin 1) ℝ) (M_rem : Bool → ℝ → ℝ)
      (H_star : Matrix (Fin 1) (Fin 1) ℝ) (θstar : EuclideanSpace ℝ (Fin 1))
      (evalModel : Bool → Bool → ℝ) (fbar : Bool → ℝ)
      (X : (m : ℕ) → Ω m → Fin (n m) → Bool) (Y : (m : ℕ) → Ω m → Fin (n m) → ℝ)
      (Xtilde : (m : ℕ) → Ω m → Fin (N m) → Bool)
      (fold : (m : ℕ) → Fin (n m) → Fin K) (model : (m : ℕ) → Ω m → Fin K → Bool)
      (lam_hat : (m : ℕ) → Ω m → ℝ) (θ_hat : (m : ℕ) → Ω m → EuclideanSpace ℝ (Fin 1))
      (W : Ω' → EuclideanSpace ℝ (Fin 1)),
      (∀ m, IsProbabilityMeasure (P m)) ∧
      IsProbabilityMeasure P' ∧
      IsProbabilityMeasure P_XY ∧
      K = 2 ∧ r = 1 ∧ lam = 1 / 2 ∧
      Tendsto n atTop atTop ∧ 0 < r ∧
      Tendsto (fun m ↦ (n m : ℝ) / (N m : ℝ)) atTop (𝓝 r) ∧
      (∀ m, IsEqualSizeFold (fold m)) ∧
      (∀ m, iIndepFun (fun i ω ↦ (X m ω i, Y m ω i)) (P m)) ∧
      (∀ m (i : Fin (n m)), HasLaw (fun ω ↦ (X m ω i, Y m ω i)) P_XY (P m)) ∧
      (∀ m, iIndepFun (fun j ω ↦ Xtilde m ω j) (P m)) ∧
      (∀ m (j : Fin (N m)), HasLaw (fun ω ↦ Xtilde m ω j) (P_XY.map Prod.fst) (P m)) ∧
      (∀ m k, AEMeasurable (fun ω ↦ model m ω k) (P m)) ∧
      (∀ m, IndepFun (fun ω ↦ (fun i ↦ (X m ω i, Y m ω i), model m ω)) (Xtilde m) (P m)) ∧
      (∀ m k, IndepFun (fun ω ↦ model m ω k)
        (fun ω (i : Finset.univ.filter fun i : Fin (n m) ↦ fold m i = k) ↦ X m ω i.1) (P m)) ∧
      Measurable (Function.uncurry evalModel) ∧ Measurable fbar ∧
      Measurable (Function.uncurry (gradLoss θstar)) ∧
      (∀ a b : Fin 1, Measurable fun z : Bool × ℝ ↦ hessLoss z.1 z.2 a b) ∧
      Measurable (Function.uncurry M_rem) ∧
      0 < δ ∧
      (∀ θ ∈ Metric.ball θstar δ, Integrable (fun z : Bool × ℝ ↦ loss θ z.1 z.2) P_XY) ∧
      (∀ θ ∈ Metric.ball θstar δ, ∀ x y,
        HasFDerivAt (fun t ↦ loss t x y) (innerSL ℝ (gradLoss θ x y)) θ) ∧
      (∀ θ ∈ Metric.ball θstar δ, ∀ x y,
        ‖gradLoss θ x y - gradLoss θstar x y -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLoss x y) (θ - θstar)‖ ≤
          M_rem x y * ‖θ - θstar‖ ^ 2) ∧
      (∀ x y, 0 ≤ M_rem x y) ∧
      Integrable (fun z : Bool × ℝ ↦ M_rem z.1 z.2) P_XY ∧
      (∀ m_k : Bool, Integrable (fun x ↦ M_rem x (evalModel m_k x)) (P_XY.map Prod.fst)) ∧
      (∃ C_M : ℝ, ∀ m (k : Fin K),
        Integrable (fun ω ↦ ∫ x, M_rem x (evalModel (model m ω k) x) ∂(P_XY.map Prod.fst)) (P m) ∧
          ∫ ω, (∫ x, M_rem x (evalModel (model m ω k) x) ∂(P_XY.map Prod.fst)) ∂(P m) ≤ C_M) ∧
      IsPopulationMinimizer loss P_XY θstar ∧
      H_star = Matrix.of (fun a b ↦ ∫ z : Bool × ℝ, hessLoss z.1 z.2 a b ∂P_XY) ∧
      H_star.IsHermitian ∧ IsUnit H_star.det ∧
      MemLp (fun z : Bool × ℝ ↦ gradLoss θstar z.1 z.2) 2 P_XY ∧
      MemLp (fun x ↦ gradLoss θstar x (fbar x)) 2 (P_XY.map Prod.fst) ∧
      (∀ m_k : Bool, MemLp (fun x ↦ gradLoss θstar x (evalModel m_k x) -
        gradLoss θstar x (fbar x)) 2 (P_XY.map Prod.fst)) ∧
      (∀ a b : Fin 1, MemLp (fun z : Bool × ℝ ↦ hessLoss z.1 z.2 a b) 2 P_XY) ∧
      (∀ (m_k : Bool) (a b : Fin 1),
        MemLp (fun x ↦ hessLoss x (evalModel m_k x) a b) 2 (P_XY.map Prod.fst)) ∧
      (∃ C_H : ℝ, ∀ m (k : Fin K) (a b : Fin 1),
        Integrable (fun ω ↦ Var[fun x ↦ hessLoss x (evalModel (model m ω k) x) a b;
          P_XY.map Prod.fst]) (P m) ∧
        ∫ ω, Var[fun x ↦ hessLoss x (evalModel (model m ω k) x) a b;
          P_XY.map Prod.fst] ∂(P m) ≤ C_H) ∧
      IsVanishingFoldGradVar P (P_XY.map Prod.fst)
        (fun m_k x ↦ gradLoss θstar x (evalModel m_k x))
        (fun x ↦ gradLoss θstar x (fbar x)) model ∧
      (∀ m k, 0 < (P m).real {ω | 0 < condGradDiffCov (P_XY.map Prod.fst)
        (fun b x ↦ gradLoss θstar x (evalModel b x))
        (fun x ↦ gradLoss θstar x (fbar x)) (model m ω k) 0 0}) ∧
      (∀ m, AEMeasurable (lam_hat m) (P m)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ (P m).real {ω | ε ≤ |lam_hat m ω - lam|}) atTop (𝓝 0)) ∧
      (∀ m, AEMeasurable (θ_hat m) (P m)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ (P m).real {ω | ε ≤ ‖θ_hat m ω - θstar‖}) atTop (𝓝 0)) ∧
      (∀ m ω, IsTunedCppiMinimizer loss (X m ω) (Y m ω) (Xtilde m ω) (fold m)
        (fun k x ↦ evalModel (model m ω k) x) (lam_hat m ω) (θ_hat m ω)) ∧
      (∃ m ω₁ ω₂, X m ω₁ = X m ω₂ ∧ Y m ω₁ = Y m ω₂ ∧ model m ω₁ = model m ω₂ ∧
        lam_hat m ω₁ = lam_hat m ω₂ ∧ θ_hat m ω₁ ≠ θ_hat m ω₂) ∧
      HasLaw W (multivariateGaussian 0 (sigmaCppi P_XY H_star
        (fun z ↦ gradLoss θstar z.1 z.2) (fun x ↦ gradLoss θstar x (fbar x)) r lam)) P' ∧
      0 < V_fbar (P_XY.map Prod.fst) (fun x ↦ gradLoss θstar x (fbar x)) lam 0 0 ∧
      0 < V_Delta P_XY (fun z ↦ gradLoss θstar z.1 z.2)
        (fun x ↦ gradLoss θstar x (fbar x)) lam 0 0 ∧
      0 < sigmaCppi P_XY H_star (fun z ↦ gradLoss θstar z.1 z.2)
        (fun x ↦ gradLoss θstar x (fbar x)) r lam 0 0 ∧
      TendstoInDistribution (fun m ω ↦ √(n m : ℝ) • (θ_hat m ω - θstar)) atTop W P P' := by
  have := witnessMu0_isProb; have := witnessPairMu_isProb
  have hPXY_prob : IsProbabilityMeasure witnessPXY := witnessPXY_isProb
  have hProbMod (m : ℕ) := witnessModelMu_isProb m
  have hProbC (m : ℕ) (idx : WitnessIdx m) := witnessCoordMu_isProb m idx
  have hProbP (m : ℕ) : IsProbabilityMeasure (witnessP m) := witnessP_isProb m
  let n : ℕ → ℕ := fun m ↦ 2 * (m + 1)
  let Sigma_lim : Matrix (Fin 1) (Fin 1) ℝ := sigmaCppi witnessPXY 1
    (fun z ↦ witnessGradLoss 0 z.1 z.2) (fun x ↦ witnessGradLoss 0 x (witnessXVal x)) 1 (1 / 2)
  let P' : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 Sigma_lim
  have hemb_meas : Measurable witnessEmb := measurable_of_finite witnessEmb
  have hPi (m : ℕ) : iIndepFun (fun idx (ω : WitnessOmega m) ↦ ω idx) (witnessP m) :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by dsimp [n]; omega⟩
  have hr_lim : Tendsto (fun m ↦ (n m : ℝ) / (n m : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun m ↦ (div_self (by dsimp [n]; positivity)).symm
  have hPair_iid (m : ℕ) := (hPi m).precomp Sum.inl_injective
  have hPair_law (m : ℕ) (i : Fin (n m)) :
      HasLaw (fun ω : WitnessOmega m ↦ ω (Sum.inl i)) witnessPairMu (witnessP m) :=
    (measurePreserving_eval (witnessCoordMu m) (Sum.inl i)).hasLaw
  have hXY_iid (m : ℕ) : iIndepFun (fun (i : Fin (n m)) (ω : WitnessOmega m) ↦
      ((ω (Sum.inl i)).1, witnessXVal (ω (Sum.inl i)).1 + witnessXVal (ω (Sum.inl i)).2))
      (witnessP m) := (hPair_iid m).comp (fun _ ↦ witnessEmb) (fun _ ↦ hemb_meas)
  have hXY_law (m : ℕ) (i : Fin (n m)) : HasLaw (fun ω : WitnessOmega m ↦
      ((ω (Sum.inl i)).1, witnessXVal (ω (Sum.inl i)).1 + witnessXVal (ω (Sum.inl i)).2))
      witnessPXY (witnessP m) :=
    (⟨hemb_meas.aemeasurable,
      rfl⟩ : HasLaw witnessEmb witnessPXY witnessPairMu).comp (hPair_law m i)
  have hX_iid (m : ℕ) := (hPair_iid m).comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hX_law (m : ℕ) (i : Fin (n m)) :
      HasLaw (fun ω : WitnessOmega m ↦ (ω (Sum.inl i)).1) witnessMu0 (witnessP m) :=
    (measurePreserving_fst (μ := witnessMu0) (ν := witnessMu0)).hasLaw.comp (hPair_law m i)
  have hXtilde_iid (m : ℕ) : iIndepFun
      (fun (j : Fin (n m)) (ω : WitnessOmega m) ↦ (ω (Sum.inr (Sum.inl j))).1) (witnessP m) :=
    ((hPi m).precomp (Sum.inr_injective.comp Sum.inl_injective)).comp
      (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hXtilde_law_mu0 (m : ℕ) (j : Fin (n m)) :
      HasLaw (fun ω : WitnessOmega m ↦ (ω (Sum.inr (Sum.inl j))).1) witnessMu0 (witnessP m) :=
    (measurePreserving_fst (μ := witnessMu0) (ν := witnessMu0)).hasLaw.comp
      (measurePreserving_eval (witnessCoordMu m) (Sum.inr (Sum.inl j))).hasLaw
  have hXtilde_law (m : ℕ) (j : Fin (n m)) : HasLaw
      (fun ω : WitnessOmega m ↦ (ω (Sum.inr (Sum.inl j))).1) (witnessPXY.map Prod.fst)
      (witnessP m) := by rw [witnessPXY_map_fst]; exact hXtilde_law_mu0 m j
  have hmod_law (m : ℕ) (k : Fin 2) : HasLaw
      (fun ω : WitnessOmega m ↦ (ω (Sum.inr (Sum.inr k))).1) (witnessModelMu m) (witnessP m) :=
    (measurePreserving_fst (μ := witnessModelMu m) (ν := witnessMu0)).hasLaw.comp
      (measurePreserving_eval (witnessCoordMu m) (Sum.inr (Sum.inr k))).hasLaw
  have hIndep_unlabeled (m : ℕ) : IndepFun (fun ω : WitnessOmega m ↦
      (fun i ↦ ((ω (Sum.inl i)).1,
          witnessXVal (ω (Sum.inl i)).1 + witnessXVal (ω (Sum.inl i)).2),
        fun k ↦ (ω (Sum.inr (Sum.inr k))).1))
      (fun ω j ↦ (ω (Sum.inr (Sum.inl j))).1) (witnessP m) := by
    let S₁₃ : Set (WitnessIdx m) := Set.range Sum.inl ∪ Set.range (Sum.inr ∘ Sum.inr)
    let S₂ : Set (WitnessIdx m) := Set.range (Sum.inr ∘ Sum.inl)
    have hdisj : Disjoint S₁₃ S₂ := Set.disjoint_left.mpr fun _ hx hy ↦ by
      rcases hy with ⟨j, rfl⟩; rcases hx with ⟨i, hi⟩ | ⟨k, hk⟩ <;> cases ‹_›
    exact ((hPi m).indepFun_set S₁₃ S₂ hdisj (fun _ ↦ measurable_pi_apply _)).comp
      ((measurable_pi_iff.mpr fun i ↦
          hemb_meas.comp (measurable_pi_apply (⟨Sum.inl i, Or.inl ⟨i, rfl⟩⟩ : S₁₃))).prodMk
        (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp
          (measurable_pi_apply (⟨Sum.inr (Sum.inr k), Or.inr ⟨k, rfl⟩⟩ : S₁₃))))
      (measurable_pi_iff.mpr fun j ↦
        measurable_fst.comp (measurable_pi_apply (⟨Sum.inr (Sum.inl j), ⟨j, rfl⟩⟩ : S₂)))
  have hIndep_mod_range {α : Type} (m : ℕ) (k : Fin 2) (g : α → WitnessIdx m)
      (hg : ∀ a, g a ≠ Sum.inr (Sum.inr k)) : IndepFun
      (fun ω : WitnessOmega m ↦ (ω (Sum.inr (Sum.inr k))).1) (fun ω a ↦ (ω (g a)).1)
      (witnessP m) := by
    let S₃ : Set (WitnessIdx m) := {Sum.inr (Sum.inr k)}
    have hdisj : Disjoint S₃ (Set.range g) := Set.disjoint_left.mpr fun _ hx ⟨a, ha⟩ ↦
      hg a (ha.trans (Set.mem_singleton_iff.mp hx))
    exact ((hPi m).indepFun_set S₃ (Set.range g) hdisj (fun _ ↦ measurable_pi_apply _)).comp
      (measurable_fst.comp (measurable_pi_apply (⟨Sum.inr (Sum.inr k), rfl⟩ : S₃)))
      (measurable_pi_iff.mpr fun a ↦
        measurable_fst.comp (measurable_pi_apply (⟨g a, ⟨a, rfl⟩⟩ : Set.range g)))
  have hIndep_fold (m : ℕ) (k : Fin 2) :=
    hIndep_mod_range m k (fun (i : Finset.univ.filter fun i : Fin (n m) ↦
      finProdFold 2 (m + 1) i = k) ↦ Sum.inl i.1) (fun _ h ↦ by cases h)
  have hIndep_mod_U (m : ℕ) (k : Fin 2) :=
    hIndep_mod_range m k (fun j : Fin (n m) ↦ Sum.inr (Sum.inl j)) (fun _ h ↦ by cases h)
  have hgrad_meas : Measurable (Function.uncurry (witnessGradLoss 0)) := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))
    rw [show Function.uncurry (witnessGradLoss 0) = fun z : Bool × ℝ ↦ L (0 - z.2) from
      funext fun z ↦ by ext i; fin_cases i; simp [Function.uncurry, witnessGradLoss, L]]
    exact L.measurable.comp (measurable_const.sub measurable_snd)
  have hloss_int : ∀ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      Integrable (fun z : Bool × ℝ ↦ witnessLoss θ z.1 z.2) witnessPXY := fun θ _ ↦ by
    have hm : AEStronglyMeasurable (fun z : Bool × ℝ ↦ witnessLoss θ z.1 z.2) witnessPXY :=
      (((continuous_snd.sub continuous_const).pow 2).div_const 2).measurable.aestronglyMeasurable
    exact (integrable_map_measure hm hemb_meas.aemeasurable).mpr Integrable.of_finite
  have hgrad_taylor : ∀ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ∀ (x : Bool) (y : ℝ),
      ‖witnessGradLoss θ x y - witnessGradLoss 0 x y -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (θ - 0)‖ ≤
        (0 : ℝ) * ‖θ - 0‖ ^ 2 := fun θ _ x y ↦ by
    rw [show witnessGradLoss θ x y - witnessGradLoss 0 x y -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (θ - 0) = 0 by
      ext i; fin_cases i; simp [witnessGradLoss], norm_zero, zero_mul]
  have hH_eq : (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of fun a b ↦ ∫ _z : Bool × ℝ, (1 : Matrix (Fin 1) (Fin 1) ℝ) a b ∂witnessPXY := by
    ext a b; fin_cases a; fin_cases b; simp [integral_const, probReal_univ]
  have hg_true_Lp : MemLp (fun z : Bool × ℝ ↦ witnessGradLoss 0 z.1 z.2) 2 witnessPXY := by
    rw [witnessPXY, show (fun z : Bool × ℝ ↦ witnessGradLoss 0 z.1 z.2) =
        Function.uncurry (witnessGradLoss 0) from rfl,
      memLp_map_measure_iff hgrad_meas.aestronglyMeasurable hemb_meas.aemeasurable]
    exact MemLp.of_discrete
  have hVan : IsVanishingFoldGradVar witnessP (witnessPXY.map Prod.fst)
      (fun m_k x ↦ witnessGradLoss 0 x (witnessEvalModel m_k x))
      (fun x ↦ witnessGradLoss 0 x (witnessXVal x)) (fun _ ω k ↦ (ω (Sum.inr (Sum.inr k))).1) := by
    rw [isVanishingFoldGradVar_iff]
    refine ⟨fun m k i ↦ ?_, fun k i ↦ ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      exact (hmod_law m k).integrable_fun_comp (f := fun b : Bool ↦ √(condGradDiffCov
        (witnessPXY.map Prod.fst) (fun m' x ↦ witnessGradLoss 0 x (witnessEvalModel m' x))
        (fun x ↦ witnessGradLoss 0 x (witnessXVal x)) b 0 0)) Integrable.of_finite
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      refine (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).congr fun m ↦ ?_
      symm
      rw [show (fun ω : WitnessOmega m ↦ √(condGradDiffCov (witnessPXY.map Prod.fst)
            (fun m' x ↦ witnessGradLoss 0 x (witnessEvalModel m' x))
            (fun x ↦ witnessGradLoss 0 x (witnessXVal x)) (ω (Sum.inr (Sum.inr k))).1 0 0)) =
          (fun b : Bool ↦ if b then (0 : ℝ) else 1) ∘ (fun ω ↦ (ω (Sum.inr (Sum.inr k))).1) by
        ext ω; simp only [Function.comp_apply, witness_condCov_eq]
        cases (ω (Sum.inr (Sum.inr k))).1 <;> simp,
        (hmod_law m k).integral_comp (measurable_of_finite _).aestronglyMeasurable]
      simp [integral_fintype, witnessModelMu_real_false]
  have hVan_pos : ∀ m k, 0 < (witnessP m).real {ω | 0 < condGradDiffCov (witnessPXY.map Prod.fst)
      (fun b x ↦ witnessGradLoss 0 x (witnessEvalModel b x))
      (fun x ↦ witnessGradLoss 0 x (witnessXVal x)) (ω (Sum.inr (Sum.inr k))).1 0 0} :=
    fun m k ↦ by
      have hm : Measurable (fun ω : WitnessOmega m ↦ (ω (Sum.inr (Sum.inr k))).1) :=
        measurable_fst.comp (measurable_pi_apply _)
      rw [show {ω : WitnessOmega m | 0 < condGradDiffCov (witnessPXY.map Prod.fst)
            (fun b x ↦ witnessGradLoss 0 x (witnessEvalModel b x))
            (fun x ↦ witnessGradLoss 0 x (witnessXVal x)) (ω (Sum.inr (Sum.inr k))).1 0 0} =
          (fun ω : WitnessOmega m ↦ (ω (Sum.inr (Sum.inr k))).1) ⁻¹' {false} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
          witness_condCov_eq]; cases (ω (Sum.inr (Sum.inr k))).1 <;> simp, Measure.real,
        ← Measure.map_apply hm (measurableSet_singleton false), (hmod_law m k).map_eq,
        ← Measure.real, witnessModelMu_real_false]; positivity
  have hlam_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (witnessP m).real {ω | ε ≤ |witnessLamHat m ω - (1 / 2 : ℝ)|})
        atTop (𝓝 0) := fun ε hε ↦ by
    have hflim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) + ((m + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
      simpa only [add_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).const_add (1 / 2 : ℝ)
    exact tendsto_measureReal_const_seq_sub witnessP hflim ε hε
  have hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (witnessP m).real {ω | ε ≤ ‖witnessThetaHat m ω - 0‖}) atTop (𝓝 0) := by
    have hbarY_cons (ε : ℝ) (hε : 0 < ε) :
        Tendsto (fun m ↦ (witnessP m).real {ω | ε ≤ ‖witnessBarY m ω‖}) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
        (witness_tendsto_inv_sqrt (ε⁻¹ * √2))
      have hM := mul_measureReal_abs_sum_centered_le (P₀ := witnessP m) (P_X := witnessPairMu)
        (h := fun (_ : Unit) (p : Bool × Bool) ↦ witnessXVal p.1 + witnessXVal p.2)
        (mod := fun _ ↦ ()) (Xarr := fun ω (i : Fin (n m)) ↦ ω (Sum.inl i)) (scale := (n m : ℝ)⁻¹)
        (thr := ε) (by positivity) aemeasurable_const (measurable_of_finite _)
        (fun _ ↦ MemLp.of_discrete) (hPair_iid m) (hPair_law m) (indepFun_const_left _ _)
        (integrable_const _)
      simp only [witnessPair_sum_int, sub_zero, witnessPair_sum_var, integral_const, probReal_univ,
        smul_eq_mul, one_mul, Fintype.card_fin] at hM
      calc (witnessP m).real {ω | ε ≤ ‖witnessBarY m ω‖}
          = ε⁻¹ * (ε * (witnessP m).real {ω | ε ≤ |(n m : ℝ)⁻¹ * ∑ i : Fin (n m),
              (witnessXVal (ω (Sum.inl i)).1 + witnessXVal (ω (Sum.inl i)).2)|}) := by
            simp only [witnessBarY, Real.norm_eq_abs, n]; field_simp [hε.ne']
        _ ≤ ε⁻¹ * (((n m : ℝ)⁻¹ * √(n m : ℝ)) * √2) :=
            mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hε.le)
        _ = (ε⁻¹ * √2) * ((2 * (m + 1) : ℕ) : ℝ)⁻¹ * √((2 * (m + 1) : ℕ) : ℝ) := by dsimp [n]; ring
    have hbarU_cons (ε : ℝ) (hε : 0 < ε) :
        Tendsto (fun m ↦ (witnessP m).real {ω | ε ≤ ‖witnessBarU m ω‖}) atTop (𝓝 0) := by
      have hterm (k : Fin 2) (c : ℝ) (hc : 0 < c) :
          Tendsto (fun m ↦ (witnessP m).real {ω | c ≤ ‖(2 : ℝ)⁻¹ * ((n m : ℝ)⁻¹ *
            ∑ j : Fin (n m), witnessEvalModel (ω (Sum.inr (Sum.inr k))).1
              (ω (Sum.inr (Sum.inl j))).1)‖}) atTop (𝓝 0) := by
        refine (witness_evalModel_sum_cons (ι := fun m ↦ Fin (n m)) (fun _ ↦ by simp [n])
          (fun m ↦ hmod_law m k) hXtilde_iid hXtilde_law_mu0 (fun m ↦ hIndep_mod_U m k)
          (2 * c) (by positivity)).congr fun m ↦ ?_
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_pos (two_pos : (0 : ℝ) < 2), n]; constructor <;> intro h <;> linarith
      refine (tendsto_measureReal_norm_add_le (hterm 0) (hterm 1) hε).congr fun m ↦ ?_
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, witnessBarU, Fin.sum_univ_two, n]
      apply iff_of_eq; congr 2; ring
    have hbarL_cons (ε : ℝ) (hε : 0 < ε) :
        Tendsto (fun m ↦ (witnessP m).real {ω | ε ≤ ‖witnessBarL m ω‖}) atTop (𝓝 0) := by
      have hterm (k : Fin 2) (c : ℝ) (hc : 0 < c) :
          Tendsto (fun m ↦ (witnessP m).real {ω | c ≤ ‖(n m : ℝ)⁻¹ *
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n m) ↦ finProdFold 2 (m + 1) i = k),
              witnessEvalModel (ω (Sum.inr (Sum.inr k))).1 (ω (Sum.inl i)).1‖}) atTop (𝓝 0) := by
        refine (witness_evalModel_sum_cons
          (ι := fun m ↦ {i : Fin (n m) // i ∈ Finset.univ.filter fun i ↦
            finProdFold 2 (m + 1) i = k})
          (fun m ↦ by rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans (by simp [n]))
          (fun m ↦ hmod_law m k) (fun m ↦ (hX_iid m).precomp Subtype.val_injective)
          (fun m i ↦ hX_law m i.1) (fun m ↦ hIndep_fold m k) c hc).congr fun m ↦ ?_
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, n]; apply iff_of_eq; congr 3
        exact Finset.sum_coe_sort (Finset.univ.filter fun i : Fin (n m) ↦
          finProdFold 2 (m + 1) i = k)
          fun i ↦ witnessEvalModel (ω (Sum.inr (Sum.inr k))).1 (ω (Sum.inl i)).1
      refine (tendsto_measureReal_norm_add_le (hterm 0) (hterm 1) hε).congr fun m ↦ ?_
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, witnessBarL, Fin.sum_univ_two, mul_add, n]
    have hrect_cons (ε : ℝ) (hε : 0 < ε) := by
      simpa only [← sub_eq_add_neg] using tendsto_measureReal_norm_add_le (A := witnessBarU)
        (B := fun m ω ↦ -witnessBarL m ω) hbarU_cons
        (fun c hc ↦ by simpa only [norm_neg] using hbarL_cons c hc) hε
    have hlam_rect_cons (ε : ℝ) (hε : 0 < ε) := by
      simpa only [smul_eq_mul] using
        tendsto_measureReal_smul_zero_of_bounded_prob hlam_cons hrect_cons hε
    intro ε hε
    have hnorm (m : ℕ) (ω : WitnessOmega m) : ‖witnessThetaHat m ω - 0‖ = ‖witnessCEst m ω‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [witnessThetaHat, Real.norm_eq_abs]
    simpa only [hnorm, witnessCEst] using
      tendsto_measureReal_norm_add_le hbarY_cons hlam_rect_cons hε
  have hθ_min (m : ℕ) (ω : WitnessOmega m) :=
    witness_isTunedCppiMinimizer m (fun i ↦ (ω (Sum.inl i)).1)
      (fun i ↦ witnessXVal (ω (Sum.inl i)).1 + witnessXVal (ω (Sum.inl i)).2)
      (fun j ↦ (ω (Sum.inr (Sum.inl j))).1)
      (fun k x ↦ witnessEvalModel (ω (Sum.inr (Sum.inr k))).1 x) (witnessLamHat m ω)
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (multivariateGaussian 0 Sigma_lim) P' := ⟨aemeasurable_id, Measure.map_id⟩
  have hSigma_pos : 0 < Sigma_lim 0 0 := by
    have hInv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by apply Matrix.inv_eq_right_inv; simp
    dsimp only [Sigma_lim]
    rw [sigmaCppi_def, hInv, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, witness_Vf_eq, witness_Vd_eq]; norm_num
  have hhess_bdd : ∃ C_H : ℝ, ∀ m (k : Fin 2) (a b : Fin 1),
      Integrable (fun _ω : WitnessOmega m ↦
        Var[fun _x : Bool ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) a b; witnessPXY.map Prod.fst])
        (witnessP m) ∧
      ∫ _ω : WitnessOmega m, Var[fun _x : Bool ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) a b;
        witnessPXY.map Prod.fst] ∂(witnessP m) ≤ C_H :=
    ⟨0, fun _ _ a b ↦ by
      have hv : Var[fun _x : Bool ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) a b; witnessPXY.map Prod.fst] =
          0 := by
        rw [witnessPXY_map_fst, variance_eq_integral aemeasurable_const]
        simp [integral_const, witnessMu0, Measure.real, Measure.count_apply_finite]
      simp [hv]⟩
  have hMain :=
    tendstoInDistribution_tunedCppi_multivariateGaussian
      hn_top zero_lt_one hr_lim (fun m ↦ isEqualSizeFold_finProdFold 2 (m + 1))
      hXY_iid hXY_law hXtilde_iid hXtilde_law (fun m k ↦ (hmod_law m k).aemeasurable)
      hIndep_unlabeled hIndep_fold (measurable_of_finite _) (measurable_of_finite _) hgrad_meas
      (fun _ _ ↦ measurable_const) measurable_const zero_lt_one hloss_int
      (fun θ _ x y ↦ witness_loss_fderiv θ x y) hgrad_taylor (fun _ _ ↦ le_rfl)
      (integrable_zero _ _ _) (fun _ ↦ integrable_zero _ _ _)
      ⟨0, fun _ _ ↦ ⟨by simp, by simp⟩⟩ witness_pop_min hH_eq Matrix.isHermitian_one (by simp)
      hg_true_Lp MemLp.of_discrete (fun _ ↦ MemLp.of_discrete)
      (fun _ _ ↦ memLp_const _) (fun _ _ _ ↦ memLp_const _) hhess_bdd hVan
      (fun _ ↦ aemeasurable_const) hlam_cons witness_theta_meas hθ_cons hθ_min hW
  exact ⟨WitnessOmega, inferInstance, witnessP, hProbP, EuclideanSpace ℝ (Fin 1), inferInstance,
    P', inferInstance, witnessPXY, 2, n, n, 1, 1 / 2, 1, witnessLoss, witnessGradLoss,
    fun _ _ ↦ 1, fun _ _ ↦ 0, 1, 0, witnessEvalModel, witnessXVal,
    fun _ ω i ↦ (ω (Sum.inl i)).1,
    fun _ ω i ↦ witnessXVal (ω (Sum.inl i)).1 + witnessXVal (ω (Sum.inl i)).2,
    fun _ ω j ↦ (ω (Sum.inr (Sum.inl j))).1, fun m ↦ finProdFold 2 (m + 1),
    fun _ ω k ↦ (ω (Sum.inr (Sum.inr k))).1, witnessLamHat, witnessThetaHat, id,
    hProbP, inferInstance, hPXY_prob, rfl, rfl, rfl,
    hn_top, zero_lt_one, hr_lim, fun m ↦ isEqualSizeFold_finProdFold 2 (m + 1),
    hXY_iid, hXY_law, hXtilde_iid, hXtilde_law, fun m k ↦ (hmod_law m k).aemeasurable,
    hIndep_unlabeled, hIndep_fold, measurable_of_finite _, measurable_of_finite _, hgrad_meas,
    fun _ _ ↦ measurable_const, measurable_const, zero_lt_one, hloss_int,
    fun θ _ x y ↦ witness_loss_fderiv θ x y, hgrad_taylor, fun _ _ ↦ le_rfl,
    integrable_zero _ _ _, fun _ ↦ integrable_zero _ _ _, ⟨0, fun _ _ ↦ ⟨by simp, by simp⟩⟩,
    witness_pop_min, hH_eq, Matrix.isHermitian_one, by simp, hg_true_Lp, MemLp.of_discrete,
    fun _ ↦ MemLp.of_discrete, fun _ _ ↦ memLp_const _, fun _ _ _ ↦ memLp_const _,
    hhess_bdd, hVan, hVan_pos, (fun _ ↦ aemeasurable_const), hlam_cons, witness_theta_meas,
    hθ_cons, hθ_min, witness_theta_dep_Xtilde, hW, by rw [witness_Vf_eq]; norm_num,
    by rw [witness_Vd_eq]; norm_num, hSigma_pos, hMain⟩

end Witness

end Papers.arxiv_2405_15415
