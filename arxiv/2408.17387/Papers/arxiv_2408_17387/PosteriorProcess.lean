module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Ivo Couckuyt, Juergen
   Branke, "Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems",
   arXiv:2408.17387 (v1), https://arxiv.org/abs/2408.17387. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17387.GaussianConditioning

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Recursive Gaussian Posterior Process and Two-Stage Fubini Identities

This module inductively propagates `HasCondGaussianCharFun` along the sequential observation
filtration `seqFiltration`, identifies `krigingMean` and `krigingCov` with the Banach-valued
conditional expectation $P[f \mid \mathcal{F}_n]$ and conditional covariance kernel, proves
the one-step lookahead Gaussian posterior update and integration formulas for both hypothesized
and realized sequential observations, and establishes the two-stage Fubini identities
(Lemma A.1 of `arXiv:2408.17387v1`) for `twoStageObj` and `twoStageCov`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_17387

open MeasureTheory ProbabilityTheory TopologicalSpace Filter
open scoped ENNReal NNReal Real Topology ProbabilityTheory

private lemma twoStageCov_prodMul {X Y U : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] [MeasurableSpace U]
    (ν : Measure U) (h₁ h₂ : C(X × Y × U, ℝ)) (x x' : X) (g g' : U → Y) :
    twoStageCov ν (h₁.prodMul h₂) x x' g g' = twoStageObj ν h₁ x g * twoStageObj ν h₂ x' g' := by
  rw [twoStageCov_def, twoStageObj_def, twoStageObj_def]
  simp only [ContinuousMap.prodMul_apply]; simp_rw [integral_const_mul, integral_mul_const]

/-! ### General Sub-Sigma-Algebra Two-Stage Fubini Identities -/

section GeneralSubSigmaFubini

variable {X Y U Ω : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Two-stage Fubini identity for an arbitrary sub-$\sigma$-algebra $m \le m_\Omega$:
$P[\bar{f}(x, g) \mid m] = \overline{P[f \mid m]}(x, g)$ almost surely. -/
theorem condExp_twoStageObj_eq_condExp (ν : Measure U) [IsProbabilityMeasure ν]
    {f : Ω → C(X × Y × U, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    (x : X) {g : U → Y} (hg : Measurable g) :
    P[fun ω ↦ twoStageObj ν (f ω) x g | m] =ᵐ[P]
      fun ω ↦ twoStageObj ν (P[f | m] ω) x g := by
  have hcomm := ContinuousLinearMap.comp_condExp_comm
    (m := m) hf.integrable_continuousMap (twoStageObjCLM ν x g hg)
  have hL : (twoStageObjCLM ν x g hg) ∘ f = fun ω ↦ twoStageObj ν (f ω) x g := by
    ext ω; exact twoStageObjCLM_apply ν x g hg (f ω)
  have hR : (twoStageObjCLM ν x g hg) ∘ P[f | m] = fun ω ↦ twoStageObj ν (P[f | m] ω) x g := by
    ext ω; exact twoStageObjCLM_apply ν x g hg (P[f | m] ω)
  rw [hL, hR] at hcomm
  exact hcomm.symm

/-- Two-stage Fubini identity for conditional covariance given an arbitrary sub-$\sigma$-algebra
$m \le m_\Omega$: letting $\mu_m = P[f \mid m]$ and $k_m = P[f \otimes f \mid m] - \mu_m \otimes
\mu_m$, we have
$P[(\bar{f}(x, g) - \overline{\mu_m}(x, g))(\bar{f}(x', g') - \overline{\mu_m}(x', g')) \mid m]
= \overline{k_m}(x, g; x', g')$ almost surely. -/
theorem condExp_twoStageCov_eq_condExp (ν : Measure U) [IsProbabilityMeasure ν]
    (hm : m ≤ mΩ) {f : Ω → C(X × Y × U, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) (x x' : X)
    {g g' : U → Y} (hg : Measurable g) (hg' : Measurable g') :
    P[fun ω ↦
        (twoStageObj ν (f ω) x g - twoStageObj ν (P[f | m] ω) x g) *
        (twoStageObj ν (f ω) x' g' - twoStageObj ν (P[f | m] ω) x' g') | m] =ᵐ[P]
      fun ω ↦ twoStageCov ν
        (P[fun ω' ↦ (f ω').prodMul (f ω') | m] ω - (P[f | m] ω).prodMul (P[f | m] ω))
        x x' g g' := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let A : Ω → ℝ := fun ω ↦ twoStageObj ν (f ω) x g
  let A' : Ω → ℝ := fun ω ↦ twoStageObj ν (f ω) x' g'
  let B : Ω → ℝ := fun ω ↦ twoStageObj ν (P[f | m] ω) x g
  let B' : Ω → ℝ := fun ω ↦ twoStageObj ν (P[f | m] ω) x' g'
  have hpkg : ∀ (z : X) (q : U → Y) (_ : Measurable q),
      MemLp (fun ω ↦ twoStageObj ν (f ω) z q) 2 P ∧
      StronglyMeasurable[m] (fun ω ↦ twoStageObj ν (P[f | m] ω) z q) ∧
      P[fun ω ↦ twoStageObj ν (f ω) z q | m] =ᵐ[P] (fun ω ↦ twoStageObj ν (P[f | m] ω) z q) ∧
      MemLp (fun ω ↦ twoStageObj ν (P[f | m] ω) z q) 2 P := fun z q hq ↦ by
    have hsm : AEStronglyMeasurable (fun ω ↦ twoStageObj ν (f ω) z q) P := by
      simpa only [Function.comp_def, twoStageObjCLM_apply] using
        (twoStageObjCLM ν z q hq).continuous.comp_aestronglyMeasurable
          hf.aestronglyMeasurable_continuousMap
    have hL2 : MemLp (fun ω ↦ twoStageObj ν (f ω) z q) 2 P :=
      (hf.memLp_continuousMap (p := 2) (by simp)).norm.mono' hsm (Filter.Eventually.of_forall
        fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_twoStageObj_le_norm ν (f ω) z q)
    have hBsm : StronglyMeasurable[m] (fun ω ↦ twoStageObj ν (P[f | m] ω) z q) := by
      simpa only [Function.comp_def, twoStageObjCLM_apply] using
        (twoStageObjCLM ν z q hq).continuous.comp_stronglyMeasurable stronglyMeasurable_condExp
    have hce := condExp_twoStageObj_eq_condExp ν (m := m) hf z hq
    exact ⟨hL2, hBsm, hce, (hL2.condExp (m := m) one_le_two).ae_eq hce⟩
  obtain ⟨hA_L2, hB_sm, hA_ce, hB_L2⟩ := hpkg x g hg
  obtain ⟨hA'_L2, hB'_sm, hA'_ce, hB'_L2⟩ := hpkg x' g' hg'
  have hAA' := hA_L2.integrable_mul hA'_L2; have hBA' := hB_L2.integrable_mul hA'_L2
  have hB'A := hB'_L2.integrable_mul hA_L2; have hBB' := hB_L2.integrable_mul hB'_L2
  have hprod_ce : P[A * A' | m] =ᵐ[P] fun ω ↦ twoStageCov ν
      (P[fun ω' ↦ (f ω').prodMul (f ω') | m] ω - (P[f | m] ω).prodMul (P[f | m] ω)) x x' g g' +
      B ω * B' ω := by
    have heq : A * A' = (twoStageCovCLM ν x x' g g' hg hg') ∘ (fun ω ↦ (f ω).prodMul (f ω)) := by
      ext ω; simp [A, A', twoStageCovCLM_apply, twoStageCov_prodMul]
    rw [heq]
    filter_upwards [ContinuousLinearMap.comp_condExp_comm (m := m)
      hf.integrable_prod_continuousMap (twoStageCovCLM ν x x' g g' hg hg')] with ω h1
    simp only [Function.comp_apply, twoStageCovCLM_apply] at h1
    rw [← h1, twoStageCov_sub ν _ _ x x' hg hg', twoStageCov_prodMul]
    dsimp only [B, B']; ring
  change P[fun ω ↦ (A ω - B ω) * (A' ω - B' ω) | m] =ᵐ[P] _
  rw [show (fun ω ↦ (A ω - B ω) * (A' ω - B' ω)) = ((A * A' - B * A') - B' * A) + B * B' by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring]
  have h6 : P[B * B' | m] = B * B' :=
    condExp_of_stronglyMeasurable hm (hB_sm.mul hB'_sm) hBB'
  filter_upwards [condExp_add ((hAA'.sub hBA').sub hB'A) hBB' _,
    condExp_sub (hAA'.sub hBA') hB'A _, condExp_sub hAA' hBA' _,
    condExp_mul_of_stronglyMeasurable_left hB_sm hBA' (hA'_L2.integrable one_le_two),
    condExp_mul_of_stronglyMeasurable_left hB'_sm hB'A (hA_L2.integrable one_le_two),
    hA_ce, hA'_ce, hprod_ce] with ω e1 e2 e3 e4 e5 e6 e7 e8
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at e1 e2 e3 e4 e5
  rw [e1, e2, e3, e4, e5, e6, e7, h6]
  simp only [Pi.mul_apply]; rw [e8]; ring

end GeneralSubSigmaFubini

/-! ### Recursive Posterior Process Along the Sequential Filtration -/

section TwoStagePosterior

variable {X Y U Ω : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  {ℱ₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  (hℱ₀ : ℱ₀ ≤ mΩ) {f : Ω → C(X × Y × U, ℝ)} (hf_meas : Measurable[mΩ] f)
  (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
  {xDesign : ℕ → Ω → X × Y × U} (hx : ∀ k, Measurable[mΩ] (xDesign k))
  {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable[mΩ] (ε k)) {σ : ℝ}
  (hε_law : ∀ k, HasLaw (ε k) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
  (h_init : Indep (MeasurableSpace.comap f inferInstance ⊔
    ⨆ k, MeasurableSpace.comap (ε k) inferInstance) ℱ₀ P)
  (h_fε : IndepFun f (fun ω k ↦ ε k ω) P) (h_ε : iIndepFun ε P)

include hε_law h_init h_fε h_ε

/-- Inductive propagation of `HasCondGaussianCharFun` along `seqFiltration`. -/
theorem hasCondGaussianCharFun_kriging :
    ∀ n : ℕ, (∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) →
      HasCondGaussianCharFun P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n) f
        (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n)
        (krigingCov hf.covarianceContinuousMap σ xDesign n)
  | 0, _ => by
      rw [seqFiltration_zero,
        show krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε 0 =
            fun _ ↦ hf.meanContinuousMap by
          funext ω; exact krigingMean_zero _ _ _ _ _ _ ω,
        show krigingCov hf.covarianceContinuousMap σ xDesign 0 =
            fun _ ↦ hf.covarianceContinuousMap by
          funext ω; exact krigingCov_zero _ _ _ ω]
      exact hasCondGaussianCharFun_of_indep hℱ₀ hf_meas hf
        (indep_of_indep_of_le_left h_init le_sup_left)
  | n + 1, hadapt => by
      have : IsProbabilityMeasure P := hf.isProbabilityMeasure
      have hlt : ∀ k < n,
          Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k) :=
        fun k hk ↦ hadapt k (Nat.lt_succ_of_lt hk)
      have hxn := hadapt n (Nat.lt_succ_self n)
      rw [seqFiltration_succ_of_adapted ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n hxn,
        show seqObs f xDesign ε n = fun ω ↦ f ω (xDesign n ω) + ε n ω by
          funext ω; exact seqObs_def f xDesign ε n ω,
        show krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε (n + 1) =
            fun ω ↦ krigingMeanStep
              (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω)
              (krigingCov hf.covarianceContinuousMap σ xDesign n ω) (σ ^ 2) (xDesign n ω)
              (f ω (xDesign n ω) + ε n ω) by
          funext ω; exact krigingMean_succ _ _ _ _ _ _ n ω,
        show krigingCov hf.covarianceContinuousMap σ xDesign (n + 1) =
            fun ω ↦ krigingCovStep
              (krigingCov hf.covarianceContinuousMap σ xDesign n ω) (σ ^ 2) (xDesign n ω) by
          funext ω; exact krigingCov_succ _ _ _ n ω]
      exact hasCondGaussianCharFun_step
        ((seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε).le n) hf_meas
        (measurable_krigingMean hℱ₀ hf_meas hx hε _ _ σ n hlt)
        (measurable_krigingCov hℱ₀ hf_meas hx hε _ σ n hlt)
        (isSymmetricPSD_krigingCov (isSymmetricPSD_covarianceContinuousMap hf) σ xDesign n)
        (hasCondGaussianCharFun_kriging n hlt) hxn (hε n) (hε_law n)
        (indep_noise_f_sup_seqFiltration hℱ₀ hf_meas hx hε h_init h_fε h_ε n hlt)

/-- The recursive kriging mean `krigingMean` equals the $C(X \times Y \times U, \mathbb{R})$-valued
conditional expectation $P[f \mid \mathcal{F}_n]$ almost surely. -/
theorem krigingMean_ae_eq_condExp (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n =ᵐ[P]
      P[f | seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] :=
  condExp_eq_of_hasCondGaussianCharFun ((seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε).le n) hf
    (measurable_krigingMean hℱ₀ hf_meas hx hε _ _ σ n hadapt)
    (measurable_krigingCov hℱ₀ hf_meas hx hε _ σ n hadapt)
    (isSymmetricPSD_krigingCov (isSymmetricPSD_covarianceContinuousMap hf) σ xDesign n)
    (hasCondGaussianCharFun_kriging hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt)

/-- The recursive kriging covariance `krigingCov` equals the conditional covariance kernel
$P[f \otimes f \mid \mathcal{F}_n] - \mu_n \otimes \mu_n$ almost surely. -/
theorem krigingCov_ae_eq_condExp (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    krigingCov hf.covarianceContinuousMap σ xDesign n =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ (f ω').prodMul (f ω') |
        seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] ω -
        (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω).prodMul
          (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω) :=
  condExp_prodMul_eq_of_hasCondGaussianCharFun
    ((seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε).le n) hf
    (measurable_krigingMean hℱ₀ hf_meas hx hε _ _ σ n hadapt)
    (measurable_krigingCov hℱ₀ hf_meas hx hε _ σ n hadapt)
    (isSymmetricPSD_krigingCov (isSymmetricPSD_covarianceContinuousMap hf) σ xDesign n)
    (hasCondGaussianCharFun_kriging hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt)

/-- One-step lookahead posterior mean formula: conditioning $f$ on
$\mathcal{F}_n \vee \sigma(f(\tilde{x}) + \varepsilon_n)$ yields `krigingMeanStep`. -/
theorem condExp_hypObs_eq_krigingMeanStep (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    (xCand : X × Y × U) :
    P[f | seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n ⊔
        MeasurableSpace.comap (hypObs f ε n xCand) inferInstance] =ᵐ[P]
      fun ω ↦ krigingMeanStep
        (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω)
        (krigingCov hf.covarianceContinuousMap σ xDesign n ω) (σ ^ 2) xCand
        (hypObs f ε n xCand ω) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  have hhyp_eq : hypObs f ε n xCand = fun ω ↦ f ω xCand + ε n ω := by
    ext ω; exact hypObs_def f ε n xCand ω
  have hhyp : Measurable[mΩ] (fun ω ↦ f ω xCand + ε n ω) :=
    ((ContinuousMap.measurable_eval xCand).comp hf_meas).add (hε n)
  have hμn := measurable_krigingMean hℱ₀ hf_meas hx hε hf.meanContinuousMap
    hf.covarianceContinuousMap σ n hadapt
  have hkn := measurable_krigingCov hℱ₀ hf_meas hx hε hf.covarianceContinuousMap σ n hadapt
  have hkpsd := isSymmetricPSD_krigingCov (isSymmetricPSD_covarianceContinuousMap hf) σ xDesign n
  have hμn_mH : Measurable[ℱ n ⊔ MeasurableSpace.comap (fun ω ↦ f ω xCand + ε n ω) inferInstance]
      (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n) :=
    hμn.mono (le_sup_left : ℱ n ≤ ℱ n ⊔
      MeasurableSpace.comap (fun ω ↦ f ω xCand + ε n ω) inferInstance) le_rfl
  have hkn_mH : Measurable[ℱ n ⊔ MeasurableSpace.comap (fun ω ↦ f ω xCand + ε n ω) inferInstance]
      (krigingCov hf.covarianceContinuousMap σ xDesign n) :=
    hkn.mono (le_sup_left : ℱ n ≤ ℱ n ⊔
      MeasurableSpace.comap (fun ω ↦ f ω xCand + ε n ω) inferInstance) le_rfl
  have hhyp_mH : Measurable[ℱ n ⊔ MeasurableSpace.comap (fun ω ↦ f ω xCand + ε n ω) inferInstance]
      (fun ω ↦ f ω xCand + ε n ω) :=
    (comap_measurable (fun ω ↦ f ω xCand + ε n ω)).mono (le_sup_right : _ ≤ ℱ n ⊔
      MeasurableSpace.comap (fun ω ↦ f ω xCand + ε n ω) inferInstance) le_rfl
  simp_rw [hhyp_eq]
  exact (condExp_eq_of_hasCondGaussianCharFun (sup_le (ℱ.le n) hhyp.comap_le) hf
    ((measurable_krigingMeanStep (σ ^ 2)).comp
      (hμn_mH.prodMk (hkn_mH.prodMk (measurable_const.prodMk hhyp_mH))))
    ((measurable_krigingCovStep (σ ^ 2)).comp (hkn_mH.prodMk measurable_const))
    (fun ω ↦ (hkpsd ω).krigingCovStep (sq_nonneg σ) xCand)
    (hasCondGaussianCharFun_step (X := fun _ ↦ xCand) (ℱ.le n) hf_meas hμn hkn hkpsd
      (hasCondGaussianCharFun_kriging hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt)
      measurable_const (hε n) (hε_law n)
      (indep_noise_f_sup_seqFiltration hℱ₀ hf_meas hx hε h_init h_fε h_ε n hadapt))).symm

/-- Conditional expectation of any `(ℱ n ⊗ ℬ(ℝ))`-strongly measurable function of the hypothesized
next observation `hypObs f ε n xCand` expressed as a standard Gaussian integral. -/
theorem condExp_comp_hypObs_eq_integral_stdGaussian (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    (xCand : X × Y × U) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Ω × ℝ → E}
    (hF : @StronglyMeasurable (Ω × ℝ) E _
      ((seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n).prod inferInstance) F)
    (hint : Integrable (fun ω ↦ F (ω, hypObs f ε n xCand ω)) P) :
    P[fun ω ↦ F (ω, hypObs f ε n xCand ω) |
        seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] =ᵐ[P]
      fun ω ↦ ∫ z, F (ω,
        krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω xCand +
        Real.sqrt (krigingCov hf.covarianceContinuousMap σ xDesign n ω (xCand, xCand) + σ ^ 2) * z)
        ∂(gaussianReal 0 1) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  rw [show (fun ω ↦ F (ω, hypObs f ε n xCand ω)) =
      fun ω ↦ F (ω, f ω xCand + ε n ω) by ext ω; rw [hypObs_def]] at hint ⊢
  exact condExp_comp_obs_eq_integral_stdGaussian (X := fun _ ↦ xCand)
    ((seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε).le n) hf_meas
    (measurable_krigingMean hℱ₀ hf_meas hx hε _ _ σ n hadapt)
    (measurable_krigingCov hℱ₀ hf_meas hx hε _ σ n hadapt)
    (isSymmetricPSD_krigingCov (isSymmetricPSD_covarianceContinuousMap hf) σ xDesign n)
    (hasCondGaussianCharFun_kriging hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt)
    measurable_const (hε n) (hε_law n)
    (indep_noise_f_sup_seqFiltration hℱ₀ hf_meas hx hε h_init h_fε h_ε n hadapt) hF hint

/-- Conditional expectation of any `(ℱ n ⊗ ℬ(ℝ))`-strongly measurable function of the adapted
sequential observation `seqObs f xDesign ε n` expressed as a standard Gaussian integral. -/
theorem condExp_comp_seqObs_eq_integral_stdGaussian (n : ℕ)
    (hadapt : ∀ k ≤ n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Ω × ℝ → E}
    (hF : @StronglyMeasurable (Ω × ℝ) E _
      ((seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n).prod inferInstance) F)
    (hint : Integrable (fun ω ↦ F (ω, seqObs f xDesign ε n ω)) P) :
    P[fun ω ↦ F (ω, seqObs f xDesign ε n ω) |
        seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] =ᵐ[P]
      fun ω ↦ ∫ z, F (ω,
        krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω
          (xDesign n ω) +
        Real.sqrt (krigingCov hf.covarianceContinuousMap σ xDesign n ω
          (xDesign n ω, xDesign n ω) + σ ^ 2) * z)
        ∂(gaussianReal 0 1) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hlt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k) :=
    fun k hk ↦ hadapt k (le_of_lt hk)
  rw [show (fun ω ↦ F (ω, seqObs f xDesign ε n ω)) =
      fun ω ↦ F (ω, f ω (xDesign n ω) + ε n ω) by ext ω; rw [seqObs_def]] at hint ⊢
  exact condExp_comp_obs_eq_integral_stdGaussian
    ((seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε).le n) hf_meas
    (measurable_krigingMean hℱ₀ hf_meas hx hε _ _ σ n hlt)
    (measurable_krigingCov hℱ₀ hf_meas hx hε _ σ n hlt)
    (isSymmetricPSD_krigingCov (isSymmetricPSD_covarianceContinuousMap hf) σ xDesign n)
    (hasCondGaussianCharFun_kriging hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hlt)
    (hadapt n le_rfl) (hε n) (hε_law n)
    (indep_noise_f_sup_seqFiltration hℱ₀ hf_meas hx hε h_init h_fε h_ε n hlt) hF hint

/-! ### Two-Stage Fubini Identities -/

/-- Two-stage Fubini identity for the conditional mean:
$P[\bar{f}(x, g) \mid \mathcal{F}_n] = \overline{\mu_n}(x, g)$ almost surely. -/
theorem condExp_twoStageObj_eq (ν : Measure U) [IsProbabilityMeasure ν] (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    (x : X) {g : U → Y} (hg : Measurable g) :
    P[fun ω ↦ twoStageObj ν (f ω) x g |
        seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] =ᵐ[P]
      fun ω ↦ twoStageObj ν
        (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω) x g := by
  filter_upwards [condExp_twoStageObj_eq_condExp ν
      (m := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n) hf x hg,
    krigingMean_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt] with ω h1 h2
  rw [h1, ← h2]

/-- Two-stage Fubini identity for the one-step lookahead conditional mean given
$\mathcal{F}_n \vee \sigma(f(\tilde{x}) + \varepsilon_n)$. -/
theorem condExp_twoStageObj_hypObs_eq (ν : Measure U) [IsProbabilityMeasure ν] (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    (xCand : X × Y × U) (x : X) {g : U → Y} (hg : Measurable g) :
    P[fun ω ↦ twoStageObj ν (f ω) x g |
        seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n ⊔
          MeasurableSpace.comap (hypObs f ε n xCand) inferInstance] =ᵐ[P]
      fun ω ↦ twoStageObj ν (krigingMeanStep
        (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω)
        (krigingCov hf.covarianceContinuousMap σ xDesign n ω) (σ ^ 2) xCand
        (hypObs f ε n xCand ω)) x g := by
  filter_upwards [condExp_twoStageObj_eq_condExp ν
      (m := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n ⊔
        MeasurableSpace.comap (hypObs f ε n xCand) inferInstance) hf x hg,
    condExp_hypObs_eq_krigingMeanStep hℱ₀ hf_meas hf hx hε hε_law h_init h_fε
      h_ε n hadapt xCand] with ω h1 h2
  rw [h1, h2]

/-- Two-stage Fubini identity for the conditional second moment of `twoStageObj`. -/
theorem condExp_twoStageObj_mul_eq (ν : Measure U) [IsProbabilityMeasure ν] (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    (x x' : X) {g g' : U → Y} (hg : Measurable g) (hg' : Measurable g') :
    P[fun ω ↦ twoStageObj ν (f ω) x g * twoStageObj ν (f ω) x' g' |
        seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] =ᵐ[P]
      fun ω ↦ twoStageCov ν (krigingCov hf.covarianceContinuousMap σ xDesign n ω) x x' g g' +
        twoStageObj ν
          (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω) x g *
        twoStageObj ν
          (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω)
          x' g' := by
  rw [show (fun ω ↦ twoStageObj ν (f ω) x g * twoStageObj ν (f ω) x' g') =
      (twoStageCovCLM ν x x' g g' hg hg') ∘ (fun ω ↦ (f ω).prodMul (f ω)) by
    ext ω; simp [twoStageCovCLM_apply, twoStageCov_prodMul]]
  filter_upwards [ContinuousLinearMap.comp_condExp_comm
      (m := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n)
      hf.integrable_prod_continuousMap (twoStageCovCLM ν x x' g g' hg hg'),
    krigingCov_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt] with ω h1 h2
  simp only [Function.comp_apply, twoStageCovCLM_apply] at h1
  rw [← h1, show P[fun ω' ↦ (f ω').prodMul (f ω') |
      seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] ω =
      krigingCov hf.covarianceContinuousMap σ xDesign n ω +
        (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω).prodMul
          (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω) by
    rw [h2]; abel, twoStageCov_add ν _ _ x x' hg hg', twoStageCov_prodMul]

/-- Two-stage Fubini identity for the conditional covariance:
$P[(\bar{f}(x, g) - \overline{\mu_n}(x, g))(\bar{f}(x', g') - \overline{\mu_n}(x', g')) \mid
\mathcal{F}_n] = \overline{k_n}(x, g; x', g')$ almost surely. -/
theorem condExp_twoStageCov_eq (ν : Measure U) [IsProbabilityMeasure ν] (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    (x x' : X) {g g' : U → Y} (hg : Measurable g) (hg' : Measurable g') :
    P[fun ω ↦
        (twoStageObj ν (f ω) x g - twoStageObj ν
          (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω) x g) *
        (twoStageObj ν (f ω) x' g' - twoStageObj ν
          (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω) x' g') |
        seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] =ᵐ[P]
      fun ω ↦ twoStageCov ν (krigingCov hf.covarianceContinuousMap σ xDesign n ω) x x' g g' := by
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  have hμ := krigingMean_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt
  have hk := krigingCov_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt
  have hcongr : P[fun ω ↦
      (twoStageObj ν (f ω) x g - twoStageObj ν
        (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω) x g) *
      (twoStageObj ν (f ω) x' g' - twoStageObj ν
        (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω) x' g') |
      ℱ n] =ᵐ[P]
    P[fun ω ↦
      (twoStageObj ν (f ω) x g - twoStageObj ν (P[f | ℱ n] ω) x g) *
      (twoStageObj ν (f ω) x' g' - twoStageObj ν (P[f | ℱ n] ω) x' g') | ℱ n] :=
    condExp_congr_ae (hμ.mono fun ω hω ↦ by dsimp only [ℱ]; rw [hω])
  filter_upwards [hcongr, condExp_twoStageCov_eq_condExp ν (ℱ.le n) hf x x' hg hg',
    hμ, hk] with ω hc hcov hμω hkω
  rw [hc, hcov, hkω, hμω]

end TwoStagePosterior

end Papers.arxiv_2408_17387
