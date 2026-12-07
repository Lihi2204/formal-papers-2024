module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v4),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.WeakConvergence.MultivariatePolya
public import Papers.arxiv_2403_00140.BootstrapMomentInference
public import Papers.arxiv_2403_00140.BootstrapOTConsistency
public import Papers.arxiv_2403_00140.OptimalTransportCovPositivity

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.WeakConvergence.ContinuousMapping
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Stratified Bootstrap Inference for the Optimal-Transport Estimator

This module formalizes Section 6 optimal-transport stratified bootstrap asymptotic normality,
multivariate Kolmogorov consistency, and percentile confidence interval consistency for Polina
Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot, *"Bootstrap
inference for linear regression between variables that are never jointly observed: application in in
vivo experiments"*, `arXiv:2403.00140v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.ae_tendstoInDistribution_bootstrap_otEstimator`: almost-sure
  conditional stratified-bootstrap Gaussian asymptotic normality
  $\sqrt{n + 1}(\widehat{\boldsymbol{\theta}}_W^* - \widehat{\boldsymbol{\theta}}_W)
  \rightsquigarrow \mathcal{N}(0, \boldsymbol{\Gamma}_W)$.
- `Papers.arxiv_2403_00140.prop_bootW_beta_kolmogorov`: unconditional almost-sure `(d + 1)`-dim
  bootstrap Kolmogorov consistency for the regression coefficients $\boldsymbol{\beta}$.
- `Papers.arxiv_2403_00140.prop_bootW_kolmogorov`: almost-sure joint `(d + 2)`-dimensional
  optimal-transport bootstrap consistency in `multivariateKolmogorovDist` under non-degenerate
  conditional fourth-moment variation `∃ k₀, 0 < Var[(Y - μ_Y^{k₀})^2 | G = k₀]`.
- `Papers.arxiv_2403_00140.prop_bootW_percentile_CI`,
  `Papers.arxiv_2403_00140.prop_bootW_sigmaSq_percentile_CI`,
  `Papers.arxiv_2403_00140.prop_bootW`: coordinatewise `(1 - α)` stratified bootstrap percentile
  confidence interval consistency and the combined Section 6 proposition.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- `\label{prop:bootW}` (`Vivo_LR_11-24.tex:332-338, 815-893`):
  `ae_tendstoInDistribution_bootstrap_otEstimator`, `prop_bootW_beta_kolmogorov`,
  `prop_bootW_kolmogorov`, `prop_bootW_percentile_CI`, `prop_bootW_sigmaSq_percentile_CI`,
  `prop_bootW`.

## Formalization Notes

- In `\label{prop:bootW}` (`Vivo_LR_11-24.tex:332-338, 815-893`), as in
  `\label{prop:ot_asympt_norm}`,
  asymptotic normality and bootstrap consistency require `MemLp Y 4 P` (`MemLp ε 4 P`), interiority
  `joinParam β (Var[ε; P]) ∈ interior Θ` on `Θ ⊆ {θ | 0 ≤ paramSigmaSq θ}` (forcing
  `0 < Var[ε; P]`), and `0 < π k` (supporting general positive weights `π`). Moreover, while
  `(d + 1)`-dim Kolmogorov consistency (`prop_bootW_beta_kolmogorov`) and percentile CIs for all
  regression coordinates `β i` (`prop_bootW_percentile_CI`) hold under `0 < Var[ε; P]` alone via
  `otAsympCov_castSucc_pos`, joint `(d + 2)`-dim Kolmogorov consistency and `σ_ε^2` percentile CI
  consistency require non-degenerate conditional fourth-moment variation
  `∃ k₀, 0 < Var[(Y - condMeanY P Y G k₀)^2 | G = k₀]` so that the `(d + 2)`-th diagonal entry of
  `otAsympCov` is strictly positive (`otAsympCov_last_pos_of_exists_sq_var_pos`). Its sharpness is
  witnessed by `exists_bootW_rademacher_sigmaSq_counterexample` (`BootstrapOTCounterexample.lean`),
  and zero-variance degeneracy by `exists_bootM_bootW_zero_variance_counterexample`
  (`BootstrapCounterexamples.lean`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section BootstrapOTInferenceSection

private lemma aemeasurable_of_stratifiedBootstrapSampleLaw {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    (x : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (y : (k : Fin K) → Fin (ny k) → ℝ)
    {E : Type*} [MeasurableSpace E]
    (f : (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ)) → E) :
    AEMeasurable f (stratifiedBootstrapSampleLaw x y) := by
  classical
  let IdxX := (k : Fin K) → Fin (nx k) → Fin (nx k)
  let IdxY := (k : Fin K) → Fin (ny k) → Fin (ny k)
  let Idx := IdxX × IdxY
  let idx₀ : Idx := (fun _ _ ↦ 0, fun _ _ ↦ 0)
  let resample (idx : Idx) :
      ((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) × ((k : Fin K) → Fin (ny k) → ℝ) :=
    (fun k i ↦ x k (idx.1 k i), fun k i ↦ y k (idx.2 k i))
  let S : Set _ := Set.range resample
  have hS_fin : S.Finite := Set.finite_range resample
  have hS_meas : MeasurableSet S := hS_fin.measurableSet
  let f' (p : (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ))) : E :=
    if p ∈ S then f p else f (resample idx₀)
  have hf'_meas : Measurable f' := by
    intro U _
    have hpre : f' ⁻¹' U = (S ∩ f ⁻¹' U) ∪ (if f (resample idx₀) ∈ U then Sᶜ else ∅) := by
      ext p
      by_cases hp : p ∈ S
      · by_cases h0 : f (resample idx₀) ∈ U <;> simp [f', hp, h0]
      · by_cases h0 : f (resample idx₀) ∈ U <;> simp [f', hp, h0]
    rw [hpre]
    refine (hS_fin.inter_of_left _).measurableSet.union ?_
    split_ifs
    · exact hS_meas.compl
    · exact MeasurableSet.empty
  have hnull : stratifiedBootstrapSampleLaw x y Sᶜ = 0 := by
    let νX (k : Fin K) : Measure (Fin (nx k) → Fin (nx k)) :=
      uniformOn (Set.univ : Set (Fin (nx k) → Fin (nx k)))
    let νY (k : Fin K) : Measure (Fin (ny k) → Fin (ny k)) :=
      uniformOn (Set.univ : Set (Fin (ny k) → Fin (ny k)))
    have hνX (k : Fin K) : IsProbabilityMeasure (νX k) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    have hνY (k : Fin K) : IsProbabilityMeasure (νY k) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let φX : IdxX → (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d) :=
      fun σ k i ↦ x k (σ k i)
    let φY : IdxY → (k : Fin K) → Fin (ny k) → ℝ := fun σ k i ↦ y k (σ k i)
    have hpiX : Measure.pi (fun k ↦ bootstrapSampleLaw (Fin (nx k)) (x k)) =
        (Measure.pi νX).map φX := by
      simp_rw [bootstrapSampleLaw_eq_map_uniformOn]
      exact (Measure.pi_map_pi fun _ ↦ (measurable_of_finite _).aemeasurable).symm
    have hpiY : Measure.pi (fun k ↦ bootstrapSampleLaw (Fin (ny k)) (y k)) =
        (Measure.pi νY).map φY := by
      simp_rw [bootstrapSampleLaw_eq_map_uniformOn]
      exact (Measure.pi_map_pi fun _ ↦ (measurable_of_finite _).aemeasurable).symm
    rw [stratifiedBootstrapSampleLaw_def, hpiX, hpiY, Measure.map_prod_map _ _
      (measurable_of_finite φX) (measurable_of_finite φY),
      Measure.map_apply (measurable_of_finite _) hS_meas.compl]
    have hpre : (Prod.map φX φY) ⁻¹' Sᶜ = ∅ := by
      ext idx
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not,
        S]
      exact ⟨idx, rfl⟩
    rw [hpre, measure_empty]
  refine ⟨f', hf'_meas, ?_⟩
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hnull
  intro hpS
  exact hp (by dsimp only [f']; split_ifs; rfl)

private lemma tendstoInDistribution_congr_ae_seq {ι E Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι}
    {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X l Z P P')
    (hY_meas : ∀ i, AEMeasurable (Y i) (P i))
    (hae : ∀ᶠ i in l, Y i =ᵐ[P i] X i) :
    TendstoInDistribution Y l Z P P' := by
  refine ⟨hY_meas, hX.aemeasurable_limit, hX.tendsto.congr' (hae.mono fun i hi ↦ Subtype.ext ?_)⟩
  exact Measure.map_congr hi.symm

private lemma prop_ot_asympt_norm_ae
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_int : joinParam β (Var[ε; P]) ∈ interior Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    (hθ_aem : ∀ n, AEMeasurable (θHat n) Ps)
    (hEst : ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    {W : Ω' → EuclideanSpace ℝ (Fin (d + 2))}
    (hW : HasLaw W (multivariateGaussian 0 (otAsympCov P X Y G π β ε)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) • (θHat n ω - joinParam β (Var[ε; P])))
      atTop W (fun _ ↦ Ps) P' := by
  classical
  let θ₀ := joinParam β (Var[ε; P])
  let θMod (n : ℕ) (ω : Ωs) : EuclideanSpace ℝ (Fin (d + 2)) :=
    if IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)
        (θHat n ω)
    then θHat n ω
    else Classical.choose (exists_isOtEstimator hΘ_compact ⟨θ₀, interior_subset hΘ_int⟩ π
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω))
  have hMod_est (n : ℕ) (ω : Ωs) :
      IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) (θMod n ω) := by
    dsimp only [θMod]
    split_ifs with hp
    · exact hp
    · exact Classical.choose_spec (exists_isOtEstimator hΘ_compact ⟨θ₀, interior_subset hΘ_int⟩ π
        (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω))
  have hMod_ae (n : ℕ) : θMod n =ᵐ[Ps] θHat n := by
    filter_upwards [hEst n] with ω hω
    dsimp only [θMod]
    split_ifs; rfl
  have hMod_aem (n : ℕ) : AEMeasurable (θMod n) Ps := (hθ_aem n).congr (hMod_ae n).symm
  have hnorm := prop_ot_asympt_norm h hX4 hY4 hRank hπ hΘ_compact hΘ_int hΘ_sub hsamp
    hMod_aem (Eventually.of_forall hMod_est) hW
  refine tendstoInDistribution_congr_ae_seq hnorm
    (fun (n : ℕ) ↦ (continuous_const_smul (√((n : ℝ) + 1))).measurable.comp_aemeasurable
      ((hθ_aem n).sub_const θ₀))
    (Eventually.of_forall fun n ↦ (hMod_ae n).symm.mono fun ω hω ↦ by dsimp only; rw [hω])

private lemma ae_tendstoInDistribution_bootstrap_otScore
    {Ω Ωs : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (π : Fin K → ℝ) {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hΘ_int : joinParam β (Var[ε; P]) ∈ interior Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    (ω : Ωs)
    (hω_θ : Tendsto (fun n ↦ θHat n ω) atTop (𝓝 (joinParam β (Var[ε; P]))))
    (hω_z : Tendsto (fun n ↦ empOtMoments (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω)) atTop (𝓝 (popOtMoments P X Y G)))
    (hω_est : ∀ n, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    (hω_boot_z : TendstoInDistribution
      (fun (n : ℕ) p ↦ √((n : ℝ) + 1) • (empOtMoments p.1 p.2 -
        empOtMoments (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)))
      atTop (id : EuclideanSpace ℝ (OtMomentIdx d K) → _)
      (fun n ↦ stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω))
      (multivariateGaussian 0 (otMomentInputCov P X Y G))) :
    TendstoInDistribution
      (fun (n : ℕ) p ↦ √((n : ℝ) + 1) •
        gradient (otEmpiricalLoss π p.1 p.2) (θHat n ω))
      atTop (id : EuclideanSpace ℝ (Fin (d + 2)) → _)
      (fun n ↦ stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω))
      (multivariateGaussian 0 (otScoreCov P X Y G π β ε)) := by
  have : NeZero K := ⟨fun hK ↦ by
    subst hK
    exact zero_ne_one (by
      rw [← measure_univ (μ := P), Set.univ_eq_empty_iff.mpr ⟨fun ω ↦ Fin.elim0 (G ω)⟩,
        measure_empty])⟩
  have hVar : 0 < Var[ε; P] := var_eps_pos_of_mem_interior P ε β hΘ_sub hΘ_int
  let θ₀ := joinParam β (Var[ε; P])
  let z₀ := popOtMoments P X Y G
  let x_n (n : ℕ) := prefixX Xs (fun _ ↦ n + 1) ω
  let y_n (n : ℕ) := prefixY Ys (fun _ ↦ n + 1) ω
  let z_n (n : ℕ) := empOtMoments (x_n n) (y_n n)
  let PStar (n : ℕ) := stratifiedBootstrapSampleLaw (x_n n) (y_n n)
  have hboot_pair : TendstoInDistribution
      (fun (n : ℕ) p ↦ √((n : ℝ) + 1) •
        ((θHat n ω, empOtMoments p.1 p.2) - (θHat n ω, z_n n)))
      atTop (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
        ((0 : EuclideanSpace ℝ (Fin (d + 2))), z))
      PStar (multivariateGaussian 0 (otMomentInputCov P X Y G)) := by
    have hc := hω_boot_z.continuous_comp
      (g := fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
        ((0 : EuclideanSpace ℝ (Fin (d + 2))), z))
      (continuous_const.prodMk continuous_id)
    refine hc.congr (fun n ↦ EventuallyEq.of_eq (funext fun p ↦ ?_)) EventuallyEq.rfl
    ext i <;> simp [x_n, y_n, z_n]
  have hc2 : ContDiffAt ℝ 2 (otGradJoint π) (θ₀, z₀) :=
    contDiffAt_otGradJoint h hX4 hY4 hVar π
  have hrate : Tendsto (fun n : ℕ ↦ √((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdelta := tendstoInDistribution_smul_sub_moving_center hrate
    (hω_θ.prodMk_nhds hω_z) hboot_pair
    (fun n ↦ aemeasurable_of_stratifiedBootstrapSampleLaw (x_n n) (y_n n) _)
    ((hc2.eventually (by decide)).mono fun _ hx ↦ hx.differentiableAt (by decide))
    (hc2.fderiv_right (m := 1) (by decide)).continuousAt
  let D := otScoreJacobian P X Y G π θ₀
  have hjac_inr : ∀ z : EuclideanSpace ℝ (OtMomentIdx d K),
      fderiv ℝ (otGradJoint π) (θ₀, z₀) (0, z) = D.toEuclideanLin z := by
    intro z
    have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otGradJoint π (θ₀, w))
        ((fderiv ℝ (otGradJoint π) (θ₀, z₀)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (d + 2)))
            (EuclideanSpace ℝ (OtMomentIdx d K)))) z₀ := by
      have hd := (hc2.differentiableAt (by decide)).hasFDerivAt
      have hinr : HasFDerivAt (fun w : EuclideanSpace ℝ (OtMomentIdx d K) ↦ (θ₀, w))
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (d + 2)))
            (EuclideanSpace ℝ (OtMomentIdx d K))) z₀ :=
        (hasFDerivAt_const θ₀ z₀).prodMk (hasFDerivAt_id z₀)
      exact hd.comp z₀ hinr
    have hsc : HasFDerivAt (fun w : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otGradJoint π (θ₀, w))
        (LinearMap.toContinuousLinearMap D.toEuclideanLin) z₀ := by
      simpa only [← otScoreMap_def] using hasFDerivAt_otScoreMap h hX4 hY4 hVar π
    have heq := hcomp.unique hsc
    have hz := DFunLike.congr_fun heq z
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hz
  have hS_in : (otMomentInputCov P X Y G).PosSemidef :=
    posSemidef_otMomentInputCov h hX4 hY4
  have hlim_law : (multivariateGaussian 0 (otMomentInputCov P X Y G)).map
      (fun z ↦ fderiv ℝ (otGradJoint π) (θ₀, z₀) (0, z)) =
      (multivariateGaussian 0 (otScoreCov P X Y G π β ε)).map id := by
    have heq : (fun z ↦ fderiv ℝ (otGradJoint π) (θ₀, z₀) (0, z)) =
        fun z ↦ D.toEuclideanLin z + 0 := funext fun z ↦ by rw [hjac_inr z, add_zero]
    rw [heq, Measure.map_id,
      TauCeti.Probability.map_affine_multivariateGaussian 0 hS_in D 0, map_zero, add_zero,
      otScoreCov_def]
  have hScore_diff : TendstoInDistribution
      (fun (n : ℕ) p ↦ √((n : ℝ) + 1) •
        (otScoreMap π (θHat n ω) (empOtMoments p.1 p.2) - otScoreMap π (θHat n ω) (z_n n)))
      atTop (id : EuclideanSpace ℝ (Fin (d + 2)) → _)
      PStar (multivariateGaussian 0 (otScoreCov P X Y G π β ε)) := by
    simp_rw [otScoreMap_def]
    refine ⟨hdelta.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hlim_pm : (⟨(multivariateGaussian 0 (otMomentInputCov P X Y G)).map
          (fun z ↦ fderiv ℝ (otGradJoint π) (θ₀, z₀) (0, z)),
        (Measure.isProbabilityMeasure_map_iff hdelta.aemeasurable_limit).mpr inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 2)))) =
        ⟨(multivariateGaussian 0 (otScoreCov P X Y G π β ε)).map id, inferInstance⟩ :=
      Subtype.ext hlim_law
    exact hlim_pm ▸ hdelta.tendsto
  have hev_ball : ∀ᶠ n in atTop,
      θHat n ω ∈ interior Θ ∩ Metric.closedBall θ₀ (Var[ε; P] / 2) :=
    hω_θ.eventually (Filter.inter_mem (isOpen_interior.mem_nhds hΘ_int)
      (Metric.closedBall_mem_nhds θ₀ (half_pos hVar)))
  refine tendstoInDistribution_congr_ae_seq hScore_diff
    (fun n ↦ aemeasurable_of_stratifiedBootstrapSampleLaw (x_n n) (y_n n) _) ?_
  filter_upwards [hev_ball] with n hn
  refine EventuallyEq.of_eq (funext fun p ↦ ?_)
  have hgrad0 : gradient (otEmpiricalLoss π (x_n n) (y_n n)) (θHat n ω) = 0 :=
    gradient_eq_zero_of_isMinOn_of_mem_interior hn.1 (isOtEstimator_iff.mp (hω_est n)).2
  rw [← otScoreMap_emp_eq_gradient π p.1 p.2 β hVar hn.2,
    otScoreMap_emp_eq_gradient π (x_n n) (y_n n) β hVar hn.2, hgrad0, sub_zero]

/-- **Conditional stratified bootstrap asymptotic normality for the optimal-transport
estimator**: for `Ps`-almost every sample path `ω`, under
`stratifiedBootstrapSampleLaw`, `√(n + 1) • (θHatStar n p - θHat n ω)` converges in distribution
to `multivariateGaussian 0 (otAsympCov P X Y G π β ε)`. Note that this weak convergence holds
without requiring `∃ k₀, 0 < Var[(Y - condMeanY P Y G k₀)^2 | G = k₀]`. -/
theorem ae_tendstoInDistribution_bootstrap_otEstimator
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_int : joinParam β (Var[ε; P]) ∈ interior Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    {θHatStar : (n : ℕ) → (((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hEst : ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    (hEstStar : ∀ n, ∀ᵐ ω ∂Ps, ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
      IsOtEstimator Θ π p.1 p.2 (θHatStar n p))
    {W : Ω' → EuclideanSpace ℝ (Fin (d + 2))}
    (hW : HasLaw W (multivariateGaussian 0 (otAsympCov P X Y G π β ε)) P') :
    ∀ᵐ ω ∂Ps, TendstoInDistribution
      (fun (n : ℕ) p ↦ √((n : ℝ) + 1) • (θHatStar n p - θHat n ω))
      atTop W
      (fun n ↦ stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω))
      P' := by
  classical
  have : NeZero K := ⟨fun hK ↦ by
    subst hK
    exact zero_ne_one (by
      rw [← measure_univ (μ := P), Set.univ_eq_empty_iff.mpr ⟨fun ω ↦ Fin.elim0 (G ω)⟩,
        measure_empty])⟩
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hVar : 0 < Var[ε; P] := var_eps_pos_of_mem_interior P ε β hΘ_sub hΘ_int
  let θ₀ := joinParam β (Var[ε; P])
  let z₀ := popOtMoments P X Y G
  let μX₀ := condMeanX P X G; let μY₀ := condMeanY P Y G
  let σY₀ := condStdY P Y G; let ΓX₀ := condCovX P X G
  let H_lim := otHessianMatrix π μX₀ σY₀ ΓX₀
  let H₀ := euclidHessianMatrix (otLoss π μX₀ μY₀ σY₀ ΓX₀) θ₀
  have hPos : ∀ k, (ΓX₀ k).PosSemidef := posSemidef_condCovX_of_memLp h hX2
  have hH₀_eq : H_lim θ₀ = H₀ :=
    (euclidHessianMatrix_otLoss_eq π μX₀ μY₀ σY₀ ΓX₀
      (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hPos k).isHermitian)
      (quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β hVar hPos
        (Metric.mem_closedBall_self (half_pos hVar).le))).symm
  have hH₀_unit : IsUnit H₀.det := isUnit_det_otPopHessian h hX2 hRank hπ hVar
  have hH₀_symm : H₀.IsSymm := isSymm_otPopHessian h hX2 hRank hπ hVar
  have hH_cont : ContinuousAt H_lim θ₀ := by
    have hmem : (μX₀, σY₀, ΓX₀, θ₀) ∈
        {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
            (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) |
          ∀ k : Fin K, 0 < quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) +
            paramSigmaSq p.2.2.2} :=
      quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β hVar hPos
        (Metric.mem_closedBall_self (half_pos hVar).le)
    have hopen : IsOpen {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
        (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) |
        ∀ k : Fin K, 0 < quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) +
          paramSigmaSq p.2.2.2} := by
      have hset : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
            (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) |
            ∀ k : Fin K, 0 < quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) +
              paramSigmaSq p.2.2.2} =
          ⋂ k : Fin K, (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
            (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) ↦
            quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) + paramSigmaSq p.2.2.2) ⁻¹'
            Set.Ioi 0 := by ext p; simp
      rw [hset]
      refine isOpen_iInter_of_finite fun k ↦ isOpen_Ioi.preimage ?_
      have hcov : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
          (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) :=
        (Matrix.continuous_toEuclideanCLM.comp ((continuous_apply k).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))).clm_apply
          (continuous_slopeVec_paramBeta.comp (continuous_snd.comp
            (continuous_snd.comp continuous_snd)))
      have hq : Continuous fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
          (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) ↦
          quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) := by
        simp_rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
        exact (continuous_slopeVec_paramBeta.comp (continuous_snd.comp
          (continuous_snd.comp continuous_snd))).inner hcov
      exact hq.add (continuous_paramSigmaSq.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))
    exact ((continuousOn_otHessianMatrix π).continuousAt (hopen.mem_nhds hmem)).comp_of_eq
      (continuousAt_const.prodMk (continuousAt_const.prodMk
        (continuousAt_const.prodMk continuousAt_id))) rfl
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_interior.mem_nhds hΘ_int)
      (Metric.ball_mem_nhds θ₀ (half_pos hVar)))
  filter_upwards [ae_all_iff.mpr hEst, ae_all_iff.mpr hEstStar,
    ae_tendsto_otEstimator h hX2 hRank hπ hΘ_compact (interior_subset hΘ_int) hΘ_sub hsamp hEst,
    ae_tendsto_empOtMoments h hX4 hY4 hsamp,
    ae_tendsto_prob_otEstimatorStar h hX4 hY4 hRank hπ hΘ_compact (interior_subset hΘ_int)
      hΘ_sub hsamp hEstStar,
    ae_tendsto_prob_empOtMomentsStar h hX4 hY4 hsamp,
    ae_tendstoInDistribution_bootstrap_empOtMoments h hX4 hY4 hsamp
      (HasLaw.id (μ := multivariateGaussian 0 (otMomentInputCov P X Y G)))]
    with ω hω_est hω_estS hω_θ hω_z hω_θS hω_zS hω_boot_z
  let x_n (n : ℕ) := prefixX Xs (fun _ ↦ n + 1) ω
  let y_n (n : ℕ) := prefixY Ys (fun _ ↦ n + 1) ω
  let PStar (n : ℕ) := stratifiedBootstrapSampleLaw (x_n n) (y_n n)
  have hScore := ae_tendstoInDistribution_bootstrap_otScore h hX4 hY4 π
    hΘ_int hΘ_sub ω hω_θ hω_z hω_est hω_boot_z
  let MatFn := Fin (d + 2) → Fin (d + 2) → ℝ
  let H₀Fn : MatFn := fun j m ↦ H₀ j m
  have htoMat_cont : Continuous (Matrix.of : MatFn → Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) :=
    continuous_matrix fun r c ↦ (continuous_apply c).comp (continuous_apply r)
  have hseg_diff (n : ℕ)
      (p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
        ((k : Fin K) → Fin (n + 1) → ℝ))
      (hball : θHat n ω ∈ Metric.ball θ₀ r₀ ∧ θHatStar n p ∈ Metric.ball θ₀ r₀) :
      ∀ j : Fin (d + 2), ∀ x ∈ segment ℝ (θHat n ω) (θHatStar n p),
        DifferentiableAt ℝ (fun y ↦ gradient (otEmpiricalLoss π p.1 p.2) y j) x := by
    intro j x hx
    have hx_ball := (convex_ball θ₀ (Var[ε; P] / 2)).segment_subset
      (hr₀_sub hball.1).2 (hr₀_sub hball.2).2 hx
    exact (differentiableOn_gradient_of_contDiffOn Metric.isOpen_ball
      (contDiffOn_otEmpiricalLoss_ball π p.1 p.2 β hVar) j x hx_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx_ball)
  let HBar (n : ℕ) (p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) : MatFn :=
    if hball : θHat n ω ∈ Metric.ball θ₀ r₀ ∧ θHatStar n p ∈ Metric.ball θ₀ r₀ then
      let θBar :=
        Classical.choose (exists_euclidHessianMatrix_mvt_segment (hseg_diff n p hball))
      fun j m ↦ euclidHessianMatrix (otEmpiricalLoss π p.1 p.2) (θBar j) j m
    else H₀Fn
  have hHBar_mvt (n : ℕ) (p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ))
      (hball : θHat n ω ∈ Metric.ball θ₀ r₀ ∧ θHatStar n p ∈ Metric.ball θ₀ r₀)
      (hp_est : IsOtEstimator Θ π p.1 p.2 (θHatStar n p)) :
      -gradient (otEmpiricalLoss π p.1 p.2) (θHat n ω) =
        (Matrix.of (HBar n p)).toEuclideanLin (θHatStar n p - θHat n ω) := by
    have hgrad_p : gradient (otEmpiricalLoss π p.1 p.2) (θHatStar n p) = 0 :=
      gradient_eq_zero_of_isMinOn_of_mem_interior (hr₀_sub hball.2).1
        (isOtEstimator_iff.mp hp_est).2
    have hspec :=
      Classical.choose_spec (exists_euclidHessianMatrix_mvt_segment (hseg_diff n p hball))
    have hHBar_eq : Matrix.of (HBar n p) = Matrix.of (fun j m ↦
        euclidHessianMatrix (otEmpiricalLoss π p.1 p.2)
          (Classical.choose
            (exists_euclidHessianMatrix_mvt_segment (hseg_diff n p hball)) j) j m) := by
      ext j m; dsimp only [HBar]; split_ifs; rfl
    rw [hHBar_eq, ← hspec.2, hgrad_p, zero_sub]
  have hHBar_dist : ∀ ε₀ : ℝ, 0 < ε₀ →
      Tendsto (fun n ↦ (PStar n).real {p | ε₀ ≤ dist (HBar n p) H₀Fn}) atTop (𝓝 0) := by
    intro ε₀ hε₀
    obtain ⟨δ_H0, hδ_H0, hH_ball⟩ := Metric.continuousAt_iff.mp
      ((Matrix.continuous_toEuclideanCLM.continuousAt (x := H_lim θ₀)).comp_of_eq
        hH_cont rfl) (ε₀ / 2) (half_pos hε₀)
    let δ_H := min r₀ δ_H0
    have hδ_H_pos : 0 < δ_H := lt_min hr₀_pos hδ_H0
    obtain ⟨δ_m, hδ_m_pos, hδ_m⟩ := uniform_opNorm_otHessianMatrix_sub_lt π μX₀ σY₀ ΓX₀ hPos
      β hVar (half_pos hε₀)
    have hcmX : ContinuousAt (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
        fun k ↦ otStackMeanX z k) z₀ := by
      refine continuousAt_pi.mpr fun k ↦ ?_
      have heq : (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackMeanX z k) =
          fun z ↦ WithLp.toLp 2 fun r : Fin d ↦ z (Sum.inl ⟨k, Sum.inl r⟩ : OtMomentIdx d K) :=
        funext fun z ↦ by ext r; exact otStackMeanX_apply z k r
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun r ↦
        (EuclideanSpace.proj (𝕜 := ℝ)
          (Sum.inl ⟨k, Sum.inl r⟩ : OtMomentIdx d K)).continuous.continuousAt)
    have hcsY : ContinuousAt (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
        fun k ↦ otStackStdY z k) z₀ :=
      continuousAt_pi.mpr fun k ↦ Continuous.continuousAt <| by
        simp_rw [otStackStdY_apply, otStackVarY_apply, otStackMeanY_apply]
        exact Continuous.sqrt <|
          (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ⟨k, (1 : OtYIdx)⟩ :
            OtMomentIdx d K)).continuous.sub ((EuclideanSpace.proj (𝕜 := ℝ)
              (Sum.inr ⟨k, (0 : OtYIdx)⟩ : OtMomentIdx d K)).continuous.pow 2)
    have hccX : ContinuousAt (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
        fun k r c ↦ otStackCovX z k r c) z₀ :=
      continuousAt_pi.mpr fun k ↦ continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun c ↦
        Continuous.continuousAt <| by
          simp_rw [otStackCovX_apply, otStackMeanX_apply]
          exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ⟨k, Sum.inr (r, c)⟩ :
            OtMomentIdx d K)).continuous.sub
            ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ⟨k, Sum.inl r⟩ :
              OtMomentIdx d K)).continuous.mul
              (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ⟨k, Sum.inl c⟩ :
                OtMomentIdx d K)).continuous)
    obtain ⟨δ_X, hδ_X, hX_ball⟩ := Metric.continuousAt_iff.mp hcmX δ_m hδ_m_pos
    obtain ⟨δ_Y, hδ_Y, hY_ball⟩ := Metric.continuousAt_iff.mp hcsY δ_m hδ_m_pos
    obtain ⟨δ_G, hδ_G, hG_ball⟩ := Metric.continuousAt_iff.mp hccX δ_m hδ_m_pos
    let δ_z := min δ_X (min δ_Y δ_G)
    have hδ_z_pos : 0 < δ_z := lt_min hδ_X (lt_min hδ_Y hδ_G)
    have hsum : Tendsto (fun n ↦ (PStar n).real {p | δ_H ≤ ‖θHatStar n p - θ₀‖} +
        (PStar n).real {p | δ_z ≤ ‖empOtMoments p.1 p.2 - z₀‖}) atTop (𝓝 0) := by
      simpa only [add_zero] using (hω_θS δ_H hδ_H_pos).add (hω_zS δ_z hδ_z_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hω_θ.eventually (Metric.ball_mem_nhds θ₀ hδ_H_pos)] with n hn_θ
    have hsub : {p | ε₀ ≤ dist (HBar n p) H₀Fn} ⊆
        {p | δ_H ≤ ‖θHatStar n p - θ₀‖} ∪ {p | δ_z ≤ ‖empOtMoments p.1 p.2 - z₀‖} := by
      intro p hp
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      by_contra! hlt
      have hp_ball : θHatStar n p ∈ Metric.ball θ₀ δ_H := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hlt.1
      have hball : θHat n ω ∈ Metric.ball θ₀ r₀ ∧ θHatStar n p ∈ Metric.ball θ₀ r₀ :=
        ⟨Metric.ball_subset_ball (min_le_left _ _) hn_θ,
          Metric.ball_subset_ball (min_le_left _ _) hp_ball⟩
      have hspec :=
        Classical.choose_spec (exists_euclidHessianMatrix_mvt_segment (hseg_diff n p hball))
      let θBar :=
        Classical.choose (exists_euclidHessianMatrix_mvt_segment (hseg_diff n p hball))
      have hz_d : dist (empOtMoments p.1 p.2) z₀ < δ_z := by
        simpa only [dist_eq_norm] using hlt.2
      have hmX_lt : ∀ k, ‖sampleGroupMeanX p.1 k - μX₀ k‖ < δ_m := fun k ↦ by
        have h1 := hX_ball (hz_d.trans_le (min_le_left _ _))
        rw [dist_pi_lt_iff hδ_m_pos] at h1
        simpa only [z₀, μX₀, otStackMeanX_empOtMoments, otStackMeanX_popOtMoments h hX4,
          dist_eq_norm] using h1 k
      have hsY_lt : ∀ k, |sampleGroupStdY p.2 k - σY₀ k| < δ_m := fun k ↦ by
        have h1 := hY_ball (hz_d.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        rw [dist_pi_lt_iff hδ_m_pos] at h1
        simpa only [z₀, σY₀, otStackStdY_empOtMoments, otStackStdY_popOtMoments h hY4,
          Real.dist_eq] using h1 k
      have hcX_lt : ∀ k r c, |sampleGroupCovX p.1 k r c - ΓX₀ k r c| < δ_m := fun k r c ↦ by
        have h1 := hG_ball (hz_d.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        rw [dist_pi_lt_iff hδ_m_pos] at h1
        have h2 := h1 k
        rw [dist_pi_lt_iff hδ_m_pos] at h2
        have h3 := h2 r
        rw [dist_pi_lt_iff hδ_m_pos] at h3
        simpa only [z₀, ΓX₀, otStackCovX_empOtMoments, otStackCovX_popOtMoments h hX4,
          Real.dist_eq] using h3 c
      have hdist_lt : dist (HBar n p) H₀Fn < ε₀ := by
        rw [dist_pi_lt_iff hε₀]
        intro j
        rw [dist_pi_lt_iff hε₀]
        intro m
        have hj_mem : θBar j ∈ Metric.ball θ₀ δ_H :=
          (convex_ball θ₀ δ_H).segment_subset hn_θ hp_ball (hspec.1 j).1
        have hj_cb : θBar j ∈ Metric.closedBall θ₀ (Var[ε; P] / 2) :=
          Metric.ball_subset_closedBall
            (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hj_mem)).2
        have h1 : |euclidHessianMatrix (otEmpiricalLoss π p.1 p.2) (θBar j) j m -
            H_lim (θBar j) j m| < ε₀ / 2 := by
          rw [euclidHessianMatrix_otEmpiricalLoss_eq π p.1 p.2 β hVar hj_cb]
          have hnorm := (hδ_m hmX_lt hsY_lt hcX_lt (θBar j) hj_cb).2
          simpa only [Matrix.sub_apply] using
            (abs_entry_le_norm_toEuclideanCLM _ j m).trans_lt hnorm
        have h2 : |H_lim (θBar j) j m - H₀ j m| < ε₀ / 2 := by
          have hnorm := hH_ball (Metric.ball_subset_ball (min_le_right _ _) hj_mem)
          rw [dist_eq_norm, Function.comp_apply, Function.comp_apply, ← map_sub] at hnorm
          simpa only [Matrix.sub_apply, hH₀_eq] using
            (abs_entry_le_norm_toEuclideanCLM (H_lim (θBar j) - H_lim θ₀) j m).trans_lt hnorm
        have hHBar_jm : HBar n p j m =
            euclidHessianMatrix (otEmpiricalLoss π p.1 p.2) (θBar j) j m := by
          dsimp only [HBar]; split_ifs; rfl
        rw [Real.dist_eq, hHBar_jm]
        change |euclidHessianMatrix (otEmpiricalLoss π p.1 p.2) (θBar j) j m - H₀ j m| < ε₀
        calc |euclidHessianMatrix (otEmpiricalLoss π p.1 p.2) (θBar j) j m - H₀ j m|
            ≤ |euclidHessianMatrix (otEmpiricalLoss π p.1 p.2) (θBar j) j m -
                H_lim (θBar j) j m| +
              |H_lim (θBar j) j m - H₀ j m| := abs_sub_le _ _ _
          _ < ε₀ / 2 + ε₀ / 2 := add_lt_add h1 h2
          _ = ε₀ := add_halves ε₀
      exact not_le_of_gt hdist_lt hp
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hPair := hScore.prodMk_of_tendsto_measure_dist_ge
    (fun n ↦ aemeasurable_of_stratifiedBootstrapSampleLaw (x_n n) (y_n n) _) hHBar_dist
  let g : EuclideanSpace ℝ (Fin (d + 2)) × MatFn → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun q ↦ -WithLp.toLp 2 ((Matrix.of q.2)⁻¹ *ᵥ q.1.ofLp)
  have hg_meas : Measurable g := by
    have hinv : Measurable (fun A : MatFn ↦ (Matrix.of A)⁻¹) := by
      have heq : (fun A : MatFn ↦ (Matrix.of A)⁻¹) =
          fun A ↦ (Ring.inverse (Matrix.of A).det) • (Matrix.of A).adjugate :=
        funext fun A ↦ Matrix.inv_def (Matrix.of A)
      rw [heq]
      have hring : Measurable (Ring.inverse : ℝ → ℝ) := by
        have heq_r : (Ring.inverse : ℝ → ℝ) = fun x ↦ x⁻¹ := funext fun x ↦ by
          by_cases hx : x = 0 <;> simp [hx]
        rw [heq_r]
        exact measurable_inv
      exact (hring.comp htoMat_cont.matrix_det.measurable).smul
        htoMat_cont.matrix_adjugate.measurable
    refine Measurable.neg ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_))
    simp_rw [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun m _ ↦
      ((measurable_pi_apply m).comp ((measurable_pi_apply i).comp
        (hinv.comp measurable_snd))).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) m).continuous.measurable.comp measurable_fst)
  have hmatInv : ContinuousAt (fun A : MatFn ↦ (Matrix.of A)⁻¹) H₀Fn := by
    have hdet : (Matrix.of H₀Fn).det ≠ 0 := hH₀_unit.ne_zero
    have hev : ∀ᶠ A : MatFn in 𝓝 H₀Fn,
        (Matrix.of A)⁻¹ = (Matrix.of A).det⁻¹ • (Matrix.of A).adjugate :=
      ((htoMat_cont.matrix_det.continuousAt).eventually_ne hdet).mono fun _ _ ↦ by
        simp [Matrix.inv_def]
    exact (((htoMat_cont.matrix_det.continuousAt).inv₀ hdet).smul
      htoMat_cont.matrix_adjugate.continuousAt).congr (hev.mono fun _ hA ↦ hA.symm)
  have hg_cont : ∀ᵐ z ∂(multivariateGaussian 0 (otScoreCov P X Y G π β ε)),
      ContinuousAt g (z, H₀Fn) := by
    refine ae_of_all _ fun z ↦ ?_
    let invOf : MatFn → Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := fun A ↦ (Matrix.of A)⁻¹
    have hinv_snd : ContinuousAt (invOf ∘ Prod.snd) (z, H₀Fn) :=
      @ContinuousAt.comp_of_eq (EuclideanSpace ℝ (Fin (d + 2)) × MatFn) MatFn
        (Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ) _ _ _ Prod.snd (z, H₀Fn) H₀Fn invOf
        hmatInv continuousAt_snd rfl
    have hclm : ContinuousAt (fun q : EuclideanSpace ℝ (Fin (d + 2)) × MatFn ↦
        -Matrix.toEuclideanCLM (𝕜 := ℝ) ((invOf ∘ Prod.snd) q) q.1) (z, H₀Fn) :=
      ((Matrix.continuous_toEuclideanCLM.continuousAt.comp hinv_snd).clm_apply
        continuousAt_fst).neg
    have heq_g : (fun q : EuclideanSpace ℝ (Fin (d + 2)) × MatFn ↦
        -Matrix.toEuclideanCLM (𝕜 := ℝ) ((invOf ∘ Prod.snd) q) q.1) = g :=
      funext fun q ↦ by ext i; simp [g, invOf, Matrix.mulVec, dotProduct]
    rwa [heq_g] at hclm
  have hg_dist := hPair.comp_of_ae_continuousAt_limit hg_meas hg_cont
  have hS_sc : (otScoreCov P X Y G π β ε).PosSemidef := posSemidef_otScoreCov h hX4 hY4 π
  have hg_law : (multivariateGaussian 0 (otScoreCov P X Y G π β ε)).map (fun z ↦ g (z, H₀Fn)) =
      P'.map W := by
    let M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := -H₀⁻¹
    have hH₀_mat : Matrix.of H₀Fn = H₀ := rfl
    have heq : (fun z ↦ g (z, H₀Fn)) = fun z ↦ M.toEuclideanLin z + 0 := funext fun z ↦ by
      ext i; simp [g, M, hH₀_mat]
    have hinv_symm : H₀⁻¹ᵀ = H₀⁻¹ := by rw [Matrix.transpose_nonsing_inv, hH₀_symm.eq]
    rw [heq, TauCeti.Probability.map_affine_multivariateGaussian 0 hS_sc M 0, map_zero, add_zero,
      show M * otScoreCov P X Y G π β ε * Mᵀ = otAsympCov P X Y G π β ε by
        simp only [M, Matrix.transpose_neg, neg_mul, mul_neg, neg_neg, hinv_symm]
        rw [otAsympCov_def],
      hW.map_eq]
  have hg_W : TendstoInDistribution
      (fun (n : ℕ) p ↦ g (√((n : ℝ) + 1) • gradient (otEmpiricalLoss π p.1 p.2) (θHat n ω),
        HBar n p))
      atTop W PStar P' := by
    refine ⟨hg_dist.forall_aemeasurable, hW.aemeasurable, ?_⟩
    have hlim : (⟨(multivariateGaussian 0 (otScoreCov P X Y G π β ε)).map (fun z ↦ g (z, H₀Fn)),
        (Measure.isProbabilityMeasure_map_iff hg_dist.aemeasurable_limit).mpr inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 2)))) = ⟨P'.map W, inferInstance⟩ :=
      Subtype.ext hg_law
    exact hlim ▸ hg_dist.tendsto
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hg_W
    (fun n ↦ aemeasurable_of_stratifiedBootstrapSampleLaw (x_n n) (y_n n) _) ?_
  intro η _
  obtain ⟨δ_det, hδ_det, hdet_ball⟩ := Metric.continuousAt_iff.mp
    (htoMat_cont.matrix_det.continuousAt (x := H₀Fn))
    (|H₀.det| / 2) (half_pos (abs_pos.mpr hH₀_unit.ne_zero))
  have hunit_of_dist {A : MatFn} (hA : dist A H₀Fn < δ_det) : IsUnit (Matrix.of A).det := by
    have hlt := hdet_ball hA
    rw [Real.dist_eq] at hlt
    exact isUnit_iff_ne_zero.mpr fun hz ↦ by
      rw [hz, zero_sub, abs_neg] at hlt
      have heq_det : (Matrix.of H₀Fn).det = H₀.det := rfl
      rw [heq_det] at hlt
      linarith [abs_pos.mpr hH₀_unit.ne_zero]
  have hzero : Tendsto (fun n ↦ (PStar n).real {p | r₀ ≤ ‖θHatStar n p - θ₀‖} +
      (PStar n).real {p | δ_det ≤ dist (HBar n p) H₀Fn}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hω_θS r₀ hr₀_pos).add (hHBar_dist δ_det hδ_det)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hω_θ.eventually (Metric.ball_mem_nhds θ₀ hr₀_pos)] with n hn_θ
  have hgood_eq : {p | η ≤ dist (√((n : ℝ) + 1) • (θHatStar n p - θHat n ω))
      (g (√((n : ℝ) + 1) • gradient (otEmpiricalLoss π p.1 p.2) (θHat n ω),
        HBar n p))} ⊆
      {p | r₀ ≤ ‖θHatStar n p - θ₀‖} ∪ {p | δ_det ≤ dist (HBar n p) H₀Fn} ∪
        {p | ¬ IsOtEstimator Θ π p.1 p.2 (θHatStar n p)} := by
    intro p hp
    by_cases h1 : r₀ ≤ ‖θHatStar n p - θ₀‖
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : δ_det ≤ dist (HBar n p) H₀Fn
      · exact Or.inl (Or.inr h2)
      · by_cases h3 : IsOtEstimator Θ π p.1 p.2 (θHatStar n p)
        · exfalso
          push Not at h1 h2
          have hp_ball : θHatStar n p ∈ Metric.ball θ₀ r₀ := by
            simpa only [Metric.mem_ball, dist_eq_norm] using h1
          have hmvt := hHBar_mvt n p ⟨hn_θ, hp_ball⟩ h3
          have hdet_u := hunit_of_dist h2
          have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 2)) ↦
            (Matrix.of (HBar n p))⁻¹ *ᵥ v.ofLp) hmvt
          change (Matrix.of (HBar n p))⁻¹ *ᵥ
              -((gradient (otEmpiricalLoss π p.1 p.2) (θHat n ω)).ofLp) =
            (Matrix.of (HBar n p))⁻¹ *ᵥ
              ((Matrix.of (HBar n p)) *ᵥ (θHatStar n p - θHat n ω).ofLp) at hmul
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec] at hmul
          have h_id : √((n : ℝ) + 1) • (θHatStar n p - θHat n ω) =
              g (√((n : ℝ) + 1) • gradient (otEmpiricalLoss π p.1 p.2) (θHat n ω),
                HBar n p) := by
            ext i
            dsimp only [g]
            change √((n : ℝ) + 1) * (θHatStar n p - θHat n ω).ofLp i =
              -((Matrix.of (HBar n p))⁻¹ *ᵥ
                (√((n : ℝ) + 1) • (gradient (otEmpiricalLoss π p.1 p.2) (θHat n ω)).ofLp)) i
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_neg, ← Pi.neg_apply,
              hmul]
          rw [Set.mem_ofPred_eq, h_id, dist_self] at hp
          linarith
        · exact Or.inr h3
  have hnull3 : (PStar n).real {p | ¬ IsOtEstimator Θ π p.1 p.2 (θHatStar n p)} = 0 := by
    rw [Measure.real, ae_iff.mp (hω_estS n), ENNReal.toReal_zero]
  calc (PStar n).real _
      ≤ (PStar n).real ({p | r₀ ≤ ‖θHatStar n p - θ₀‖} ∪ {p | δ_det ≤ dist (HBar n p) H₀Fn} ∪
          {p | ¬ IsOtEstimator Θ π p.1 p.2 (θHatStar n p)}) := measureReal_mono hgood_eq
    _ ≤ (PStar n).real ({p | r₀ ≤ ‖θHatStar n p - θ₀‖} ∪ {p | δ_det ≤ dist (HBar n p) H₀Fn}) +
          (PStar n).real {p | ¬ IsOtEstimator Θ π p.1 p.2 (θHatStar n p)} :=
        measureReal_union_le _ _
    _ ≤ (PStar n).real {p | r₀ ≤ ‖θHatStar n p - θ₀‖} +
          (PStar n).real {p | δ_det ≤ dist (HBar n p) H₀Fn} := by
        rw [hnull3, add_zero]; exact measureReal_union_le _ _

/-- **Bootstrap consistency for the regression coefficients $\boldsymbol{\beta}$ in `(d + 1)`-dim
Kolmogorov metric**: without requiring fourth-moment non-degeneracy of
`Y - μ_Y^k`, under `0 < Var[ε; P]` (implied by interiority), the conditional bootstrap law of
`√(n + 1) • (paramBeta (θHatStar n p) - paramBeta (θHat n ω))` converges almost surely in the
`(d + 1)`-dimensional multivariate Kolmogorov metric to that of
`√(n + 1) • (paramBeta (θHat n ω') - β)`. -/
theorem prop_bootW_beta_kolmogorov
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_int : joinParam β (Var[ε; P]) ∈ interior Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    {θHatStar : (n : ℕ) → (((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hθ_aem : ∀ n, AEMeasurable (θHat n) Ps)
    (hEst : ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    (hEstStar : ∀ n, ∀ᵐ ω ∂Ps, ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
      IsOtEstimator Θ π p.1 p.2 (θHatStar n p)) :
    ∀ᵐ ω ∂Ps, Tendsto (fun n ↦ multivariateKolmogorovDist
      (multivariateCdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦ √((n : ℝ) + 1) •
          (paramBeta (θHatStar n p) - paramBeta (θHat n ω))))
      (multivariateCdf (Ps.map fun ω' ↦ √((n : ℝ) + 1) •
        (paramBeta (θHat n ω') - β)))) atTop (𝓝 0) := by
  have hVar : 0 < Var[ε; P] := var_eps_pos_of_mem_interior P ε β hΘ_sub hΘ_int
  let S := otAsympCov P X Y G π β ε
  have hS_psd : S.PosSemidef := posSemidef_otAsympCov h hX4 hY4 hVar π
  let S_β : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := S.submatrix Fin.castSucc Fin.castSucc
  have hSβ_psd : S_β.PosSemidef := hS_psd.submatrix Fin.castSucc
  have hdiag : ∀ i : Fin (d + 1), 0 < S_β i i := fun i ↦
    otAsympCov_castSucc_pos h hX4 hY4 hRank hπ hVar i
  have heq_β : (paramBeta :
      EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 1))) =
      fun z ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦ z i.castSucc :=
    funext paramBeta_def
  have hcont_β : Continuous (paramBeta :
      EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [heq_β]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous)
  have hlaw_β : (multivariateGaussian 0 S).map paramBeta = multivariateGaussian 0 S_β := by
    rw [heq_β, TauCeti.Probability.map_comp_multivariateGaussian 0 hS_psd Fin.castSucc]
    have h0 : (WithLp.toLp 2 fun i : Fin (d + 1) ↦
        (0 : EuclideanSpace ℝ (Fin (d + 2))) i.castSucc) = 0 := by ext i; rfl
    rw [h0]
  have hnorm_β := (prop_ot_asympt_norm_ae h hX4 hY4 hRank hπ hΘ_compact hΘ_int hΘ_sub hsamp
    hθ_aem hEst (HasLaw.id (μ := multivariateGaussian 0 S))).continuous_comp hcont_β
  have hnorm_eq : (fun (n : ℕ) ↦ paramBeta ∘ fun ω' ↦ √((n : ℝ) + 1) •
      (θHat n ω' - joinParam β (Var[ε; P]))) =
      fun (n : ℕ) ω' ↦ √((n : ℝ) + 1) • (paramBeta (θHat n ω') - β) := by
    ext n ω' i; simp [paramBeta_apply]
  rw [hnorm_eq] at hnorm_β
  filter_upwards [ae_tendstoInDistribution_bootstrap_otEstimator h hX4 hY4 hRank hπ hΘ_compact
    hΘ_int hΘ_sub hsamp hEst hEstStar (HasLaw.id (μ := multivariateGaussian 0 S))]
    with ω hboot
  have hboot_β := hboot.continuous_comp hcont_β
  have hboot_eq : (fun (n : ℕ) ↦ paramBeta ∘ fun p ↦
      √((n : ℝ) + 1) • (θHatStar n p - θHat n ω)) =
      fun (n : ℕ) p ↦ √((n : ℝ) + 1) • (paramBeta (θHatStar n p) - paramBeta (θHat n ω)) := by
    ext n p i; simp [paramBeta_apply]
  rw [hboot_eq] at hboot_β
  exact tendsto_multivariateKolmogorovDist_same_gaussian_law hboot_β hnorm_β hlaw_β hlaw_β
    hSβ_psd hdiag

/-- **Joint `(d + 2)`-dim optimal-transport bootstrap Kolmogorov consistency**: under `hSq : ∃
k₀, 0 < Var[(Y - condMeanY P Y G k₀)^2 | G = k₀]`, for
`Ps`-almost every sample path `ω`, the multivariate Kolmogorov distance between the conditional
bootstrap law of `√(n + 1) • (θHatStar n p - θHat n ω)` and the sampling law of
`√(n + 1) • (θHat n ω' - joinParam β (Var[ε; P]))` converges to `0`. -/
theorem prop_bootW_kolmogorov
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_int : joinParam β (Var[ε; P]) ∈ interior Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    (hSq : ∃ k₀ : Fin K,
      0 < Var[fun ω ↦ (Y ω - condMeanY P Y G k₀) ^ 2; P[|G ⁻¹' {k₀}]])
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    {θHatStar : (n : ℕ) → (((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hθ_aem : ∀ n, AEMeasurable (θHat n) Ps)
    (hEst : ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    (hEstStar : ∀ n, ∀ᵐ ω ∂Ps, ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
      IsOtEstimator Θ π p.1 p.2 (θHatStar n p)) :
    ∀ᵐ ω ∂Ps, Tendsto (fun n ↦ multivariateKolmogorovDist
      (multivariateCdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦ √((n : ℝ) + 1) •
          (θHatStar n p - θHat n ω)))
      (multivariateCdf (Ps.map fun ω' ↦ √((n : ℝ) + 1) •
        (θHat n ω' - joinParam β (Var[ε; P]))))) atTop (𝓝 0) := by
  have hVar : 0 < Var[ε; P] := var_eps_pos_of_mem_interior P ε β hΘ_sub hΘ_int
  let S := otAsympCov P X Y G π β ε
  have hS_psd : S.PosSemidef := posSemidef_otAsympCov h hX4 hY4 hVar π
  have hdiag : ∀ j : Fin (d + 2), 0 < S j j := Fin.lastCases
    (otAsympCov_last_pos_of_exists_sq_var_pos h hX4 hY4 hRank hπ hVar hSq)
    (fun i ↦ otAsympCov_castSucc_pos h hX4 hY4 hRank hπ hVar i)
  have hnorm := prop_ot_asympt_norm_ae h hX4 hY4 hRank hπ hΘ_compact hΘ_int hΘ_sub hsamp
    hθ_aem hEst (HasLaw.id (μ := multivariateGaussian 0 S))
  filter_upwards [ae_tendstoInDistribution_bootstrap_otEstimator h hX4 hY4 hRank hπ hΘ_compact
    hΘ_int hΘ_sub hsamp hEst hEstStar (HasLaw.id (μ := multivariateGaussian 0 S))]
    with ω hboot
  exact tendsto_multivariateKolmogorovDist_same_gaussian_law hboot hnorm
    Measure.map_id Measure.map_id hS_psd hdiag

private lemma bootW_percentile_CI_of_diag_pos
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_int : joinParam β (Var[ε; P]) ∈ interior Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    {θHatStar : (n : ℕ) → (((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hθ_aem : ∀ n, AEMeasurable (θHat n) Ps) (hθStar_meas : ∀ n, Measurable (θHatStar n))
    (hEst : ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    (hEstStar : ∀ n, ∀ᵐ ω ∂Ps, ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
      IsOtEstimator Θ π p.1 p.2 (θHatStar n p))
    (j : Fin (d + 2)) (hj : 0 < otAsympCov P X Y G π β ε j j)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ Ps.real {ω | joinParam β (Var[ε; P]) j ∈ bootstrapPercentileCI
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)
      (fun p ↦ θHatStar n p j) α}) atTop (𝓝 (1 - α)) := by
  have : NeZero K := ⟨fun hK ↦ by
    subst hK
    exact zero_ne_one (by
      rw [← measure_univ (μ := P), Set.univ_eq_empty_iff.mpr ⟨fun ω ↦ Fin.elim0 (G ω)⟩,
        measure_empty])⟩
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  have hVar : 0 < Var[ε; P] := var_eps_pos_of_mem_interior P ε β hΘ_sub hΘ_int
  let S := otAsympCov P X Y G π β ε
  let P' : Measure (EuclideanSpace ℝ (Fin (d + 2))) := multivariateGaussian 0 S
  let eⱼ : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single j (1 : ℝ)
  let σSq : ℝ := eⱼ.ofLp ⬝ᵥ S.mulVec eⱼ.ofLp
  have hS_psd : S.PosSemidef := posSemidef_otAsympCov h hX4 hY4 hVar π
  have hσ_eq : σSq = S j j := by simp [σSq, eⱼ, dotProduct, Matrix.mulVec]
  have hσ : 0 < σSq := hσ_eq.symm ▸ hj
  let Z : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun z ↦ z j
  have hZ_eq : Z = fun z ↦ ⟪z, eⱼ⟫_ℝ := by ext z; simp [Z, eⱼ, PiLp.inner_apply]
  have hZ : HasLaw Z (gaussianReal 0 ⟨σSq, hσ.le⟩) P' := by
    rw [hZ_eq]
    have hlaw := hasLaw_inner_right_multivariateGaussian hS_psd (HasLaw.id (μ := P')) eⱼ
    rwa [inner_zero_left] at hlaw
  let proj : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  have hproj_apply (x : EuclideanSpace ℝ (Fin (d + 2))) : proj x = x j := rfl
  have hθ_clt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n + 1 : ℝ) * (θHat n ω j - joinParam β (Var[ε; P]) j))
      atTop Z (fun _ ↦ Ps) P' := by
    have hnorm := (prop_ot_asympt_norm_ae h hX4 hY4 hRank hπ hΘ_compact hΘ_int hΘ_sub hsamp
      hθ_aem hEst (HasLaw.id (μ := P'))).continuous_comp proj.continuous
    simpa only [Function.comp_def, id_eq, Z, hproj_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul] using hnorm
  have hT_meas (n : ℕ) (ω : Ωs) : AEMeasurable
      (fun p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
          ((k : Fin K) → Fin (n + 1) → ℝ) ↦ θHatStar n p j)
      (stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)) :=
    (proj.measurable.comp (hθStar_meas n)).aemeasurable
  have hboot : ∀ᵐ ω ∂Ps, TendstoInDistribution
      (fun (n : ℕ) p ↦ √(n + 1 : ℝ) * (θHatStar n p j - θHat n ω j))
      atTop Z
      (fun n ↦ stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)) P' := by
    filter_upwards [ae_tendstoInDistribution_bootstrap_otEstimator h hX4 hY4 hRank hπ hΘ_compact
      hΘ_int hΘ_sub hsamp hEst hEstStar (HasLaw.id (μ := P'))] with ω hω
    have hproj := hω.continuous_comp proj.continuous
    simpa only [Function.comp_def, id_eq, Z, hproj_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul] using hproj
  have hL_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ genInvCdf (cdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦ θHatStar n p j)) (α / 2)) Ps :=
    aemeasurable_genInvCdf_cdf_stratifiedBootstrapSampleLaw_map
      (fun k i ↦ (hs.1 k i.1).aemeasurable) (fun k i ↦ (hs.2.1 k i.1).aemeasurable)
      (proj.measurable.comp (hθStar_meas n)) (half_pos hα.1) (by linarith [hα.2])
  have hU_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ genInvCdf (cdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦ θHatStar n p j)) (1 - α / 2)) Ps :=
    aemeasurable_genInvCdf_cdf_stratifiedBootstrapSampleLaw_map
      (fun k i ↦ (hs.1 k i.1).aemeasurable) (fun k i ↦ (hs.2.1 k i.1).aemeasurable)
      (proj.measurable.comp (hθStar_meas n)) (by linarith [hα.2]) (by linarith [hα.1])
  simp_rw [bootstrapPercentileCI_def, bootstrapPercentileLower_def, bootstrapPercentileUpper_def]
  exact tendsto_coverage_bootstrap_percentile_Icc hσ hθ_clt hZ hT_meas hboot hα hL_meas hU_meas

/-- **Optimal-transport bootstrap percentile confidence interval consistency for `β`**: without
requiring fourth-moment non-degeneracy of `Y - μ_Y^k`, for
every regression coordinate `i : Fin (d + 1)` and risk level `α ∈ (0, 1)`, the empirical coverage
probability of the `(1 - α)` stratified bootstrap percentile interval for `β i` converges to
`1 - α`. -/
theorem prop_bootW_percentile_CI
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_int : joinParam β (Var[ε; P]) ∈ interior Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    {θHatStar : (n : ℕ) → (((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hθ_aem : ∀ n, AEMeasurable (θHat n) Ps) (hθStar_meas : ∀ n, Measurable (θHatStar n))
    (hEst : ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    (hEstStar : ∀ n, ∀ᵐ ω ∂Ps, ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
      IsOtEstimator Θ π p.1 p.2 (θHatStar n p))
    (i : Fin (d + 1)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ Ps.real {ω | β i ∈ bootstrapPercentileCI
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)
      (fun p ↦ paramBeta (θHatStar n p) i) α}) atTop (𝓝 (1 - α)) := by
  have hVar : 0 < Var[ε; P] := var_eps_pos_of_mem_interior P ε β hΘ_sub hΘ_int
  simpa only [joinParam_castSucc, paramBeta_apply] using
    bootW_percentile_CI_of_diag_pos h hX4 hY4 hRank hπ hΘ_compact hΘ_int hΘ_sub hsamp
      hθ_aem hθStar_meas hEst hEstStar i.castSucc
      (otAsympCov_castSucc_pos h hX4 hY4 hRank hπ hVar i) hα

/-- **Optimal-transport bootstrap percentile confidence interval consistency for `Var[ε; P]`**:
under `hSq : ∃ k₀, 0 < Var[(Y - condMeanY P Y G k₀)^2 | G = k₀]`, for
every risk level `α ∈ (0, 1)`, the empirical coverage probability of the `(1 - α)` stratified
bootstrap percentile interval for `Var[ε; P]` converges to `1 - α`. -/
theorem prop_bootW_sigmaSq_percentile_CI
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_int : joinParam β (Var[ε; P]) ∈ interior Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    (hSq : ∃ k₀ : Fin K,
      0 < Var[fun ω ↦ (Y ω - condMeanY P Y G k₀) ^ 2; P[|G ⁻¹' {k₀}]])
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    {θHatStar : (n : ℕ) → (((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hθ_aem : ∀ n, AEMeasurable (θHat n) Ps) (hθStar_meas : ∀ n, Measurable (θHatStar n))
    (hEst : ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    (hEstStar : ∀ n, ∀ᵐ ω ∂Ps, ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
      IsOtEstimator Θ π p.1 p.2 (θHatStar n p))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ Ps.real {ω | Var[ε; P] ∈ bootstrapPercentileCI
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)
      (fun p ↦ paramSigmaSq (θHatStar n p)) α}) atTop (𝓝 (1 - α)) := by
  have hVar : 0 < Var[ε; P] := var_eps_pos_of_mem_interior P ε β hΘ_sub hΘ_int
  simpa only [joinParam_last, paramSigmaSq_apply] using
    bootW_percentile_CI_of_diag_pos h hX4 hY4 hRank hπ hΘ_compact hΘ_int hΘ_sub hsamp
      hθ_aem hθStar_meas hEst hEstStar (Fin.last (d + 1))
      (otAsympCov_last_pos_of_exists_sq_var_pos h hX4 hY4 hRank hπ hVar hSq) hα

/-- **Optimal-transport stratified bootstrap theorem**: under fourth-moment
integrability, `HasFullDesignRank`, positive weights `π k > 0`, compact `Θ ⊆ {θ | 0 ≤ paramSigmaSq
θ}` containing `joinParam β (Var[ε; P])` in its interior, and non-degenerate conditional
fourth-moment variation `hSq`, the stratified bootstrap estimator is almost surely consistent in the
`(d + 2)`-dimensional multivariate Kolmogorov metric and produces asymptotically exact `(1 - α)`
percentile confidence intervals for every coordinate of `(β, Var[ε; P])`. -/
theorem prop_bootW
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hΘ_compact : IsCompact Θ)
    (hΘ_int : joinParam β (Var[ε; P]) ∈ interior Θ) (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    (hSq : ∃ k₀ : Fin K,
      0 < Var[fun ω ↦ (Y ω - condMeanY P Y G k₀) ^ 2; P[|G ⁻¹' {k₀}]])
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {θHat : (n : ℕ) → Ωs → EuclideanSpace ℝ (Fin (d + 2))}
    {θHatStar : (n : ℕ) → (((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin (d + 2))}
    (hθ_aem : ∀ n, AEMeasurable (θHat n) Ps) (hθStar_meas : ∀ n, Measurable (θHatStar n))
    (hEst : ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ π (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω))
    (hEstStar : ∀ n, ∀ᵐ ω ∂Ps, ∀ᵐ p ∂(stratifiedBootstrapSampleLaw
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)),
      IsOtEstimator Θ π p.1 p.2 (θHatStar n p)) :
    (∀ᵐ ω ∂Ps, Tendsto (fun n ↦ multivariateKolmogorovDist
      (multivariateCdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦ √((n : ℝ) + 1) •
          (θHatStar n p - θHat n ω)))
      (multivariateCdf (Ps.map fun ω' ↦ √((n : ℝ) + 1) •
        (θHat n ω' - joinParam β (Var[ε; P]))))) atTop (𝓝 0)) ∧
    (∀ (j : Fin (d + 2)) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ Ps.real {ω | joinParam β (Var[ε; P]) j ∈ bootstrapPercentileCI
        (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)
        (fun p ↦ θHatStar n p j) α}) atTop (𝓝 (1 - α))) := by
  have hVar : 0 < Var[ε; P] := var_eps_pos_of_mem_interior P ε β hΘ_sub hΘ_int
  refine ⟨prop_bootW_kolmogorov h hX4 hY4 hRank hπ hΘ_compact hΘ_int hΘ_sub hSq hsamp
      hθ_aem hEst hEstStar, fun j {_} hα ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact bootW_percentile_CI_of_diag_pos h hX4 hY4 hRank hπ hΘ_compact hΘ_int hΘ_sub hsamp
      hθ_aem hθStar_meas hEst hEstStar (Fin.last (d + 1))
      (otAsympCov_last_pos_of_exists_sq_var_pos h hX4 hY4 hRank hπ hVar hSq) hα
  · exact bootW_percentile_CI_of_diag_pos h hX4 hY4 hRank hπ hΘ_compact hΘ_int hΘ_sub hsamp
      hθ_aem hθStar_meas hEst hEstStar i.castSucc
      (otAsympCov_castSucc_pos h hX4 hY4 hRank hπ hVar i) hα

end BootstrapOTInferenceSection

end Papers.arxiv_2403_00140
