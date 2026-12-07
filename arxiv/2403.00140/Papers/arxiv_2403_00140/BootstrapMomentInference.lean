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
public import Papers.arxiv_2403_00140.MomentAsymptotics

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Stratified Bootstrap Inference for the Method-of-Moments Estimator

This module formalizes Section 6 method-of-moments stratified bootstrap consistency in the
multivariate Kolmogorov metric and bootstrap percentile confidence interval consistency,
together with the reusable stratified bootstrap quantile measurability
lemma, for Polina Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot, *"Bootstrap inference
for linear regression between variables that are never jointly observed: application in in vivo
experiments"*, `arXiv:2403.00140v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.aemeasurable_genInvCdf_cdf_stratifiedBootstrapSampleLaw_map`:
  `AEMeasurable` regularity of stratified bootstrap quantile endpoints at any interior level
  `u ∈ (0, 1)`.
- `Papers.arxiv_2403_00140.ae_tendstoInDistribution_bootstrap_groupMeans`:
  almost-sure conditional multivariate Gaussian CLT for the stacked stratified bootstrap group
  means under `stratifiedBootstrapSampleLaw`.
- `Papers.arxiv_2403_00140.ae_tendstoInDistribution_bootstrap_momentBetaEst`:
  almost-sure conditional bootstrap asymptotic normality of `momentBetaEst` via the moving-center
  delta method.
- `Papers.arxiv_2403_00140.prop_bootM_kolmogorov`:
  almost-sure bootstrap consistency of `momentBetaEst` in the multivariate Kolmogorov metric.
- `Papers.arxiv_2403_00140.prop_bootM_percentile_CI` and `Papers.arxiv_2403_00140.prop_bootM`:
  coordinatewise bootstrap percentile confidence interval consistency and the combined Section 6
  proposition.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- `\label{prop:bootM}` (`Vivo_LR_11-24.tex:317-330, 805-813`):
  `ae_tendstoInDistribution_bootstrap_groupMeans`,
  `ae_tendstoInDistribution_bootstrap_momentBetaEst`, `prop_bootM_kolmogorov`,
  `prop_bootM_percentile_CI`, `prop_bootM`.

## Formalization Notes

- In `\label{prop:bootM}` (`Vivo_LR_11-24.tex:326-330, 805-813`), both consistency of the
  bootstrap distribution in the Kolmogorov metric and asymptotic $1 - \alpha$ coverage of the
  bootstrap percentile confidence intervals require non-degenerate noise `0 < Var[ε; P]` so that
  the asymptotic covariance `momentAsympCov P X Y G w β` has strictly positive diagonal entries and
  continuous limit marginals. When `Var[ε; P] = 0` and `slopeVec β = 0`, all standing model,
  moment, full-rank, weight, and sampling assumptions hold while percentile intervals collapse to
  point masses with coverage `1 ≠ 1 - α`, as witnessed in `BootstrapCounterexamples.lean` and
  documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section QuantileMeasurability

/-- Automatic `AEMeasurable` regularity of a stratified nonparametric bootstrap quantile endpoint
`ω ↦ genInvCdf (cdf ((stratifiedBootstrapSampleLaw (prefixX Xs nx ω) (prefixY Ys ny ω)).map T)) u`
at any interior level `u ∈ (0, 1)` for a measurable real statistic `T`. -/
theorem aemeasurable_genInvCdf_cdf_stratifiedBootstrapSampleLaw_map
    {Ωs : Type*} [MeasurableSpace Ωs] {Ps : Measure Ωs}
    {d K : ℕ} {nx ny : Fin K → ℕ} [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hXs : ∀ k (i : Fin (nx k)), AEMeasurable (Xs k i.1) Ps)
    (hYs : ∀ k (i : Fin (ny k)), AEMeasurable (Ys k i.1) Ps)
    {T : (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ)) → ℝ}
    (hT : Measurable T) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    AEMeasurable
      (fun ω ↦ genInvCdf (cdf ((stratifiedBootstrapSampleLaw (prefixX Xs nx ω)
        (prefixY Ys ny ω)).map T)) u) Ps := by
  let DX := (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)
  let DY := (k : Fin K) → Fin (ny k) → ℝ
  let IdxX := (k : Fin K) → Fin (nx k) → Fin (nx k)
  let IdxY := (k : Fin K) → Fin (ny k) → Fin (ny k)
  let Idx := IdxX × IdxY
  let νX (k : Fin K) : Measure (Fin (nx k) → Fin (nx k)) :=
    uniformOn (Set.univ : Set (Fin (nx k) → Fin (nx k)))
  let νY (k : Fin K) : Measure (Fin (ny k) → Fin (ny k)) :=
    uniformOn (Set.univ : Set (Fin (ny k) → Fin (ny k)))
  have hνX (k : Fin K) : IsProbabilityMeasure (νX k) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hνY (k : Fin K) : IsProbabilityMeasure (νY k) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let μIdxX : Measure IdxX := Measure.pi νX
  let μIdxY : Measure IdxY := Measure.pi νY
  let μIdx : Measure Idx := μIdxX.prod μIdxY
  have hμIdx_prob : IsProbabilityMeasure μIdx := inferInstance
  let resampleFun (x : DX) (y : DY) (idx : Idx) : DX × DY :=
    (fun k i ↦ x k (idx.1 k i), fun k i ↦ y k (idx.2 k i))
  have hlaw_eq (x : DX) (y : DY) :
      stratifiedBootstrapSampleLaw x y = μIdx.map (resampleFun x y) := by
    let φX : IdxX → DX := fun σX k i ↦ x k (σX k i)
    let φY : IdxY → DY := fun σY k i ↦ y k (σY k i)
    have hφX_m : ∀ k, Measurable (fun σ : Fin (nx k) → Fin (nx k) ↦ fun i ↦ x k (σ i)) :=
      fun _ ↦ measurable_of_finite _
    have hφY_m : ∀ k, Measurable (fun σ : Fin (ny k) → Fin (ny k) ↦ fun i ↦ y k (σ i)) :=
      fun _ ↦ measurable_of_finite _
    have hpiX : Measure.pi (fun k ↦ bootstrapSampleLaw (Fin (nx k)) (x k)) = μIdxX.map φX := by
      simp_rw [bootstrapSampleLaw_eq_map_uniformOn]
      exact (Measure.pi_map_pi fun k ↦ (hφX_m k).aemeasurable).symm
    have hpiY : Measure.pi (fun k ↦ bootstrapSampleLaw (Fin (ny k)) (y k)) = μIdxY.map φY := by
      simp_rw [bootstrapSampleLaw_eq_map_uniformOn]
      exact (Measure.pi_map_pi fun k ↦ (hφY_m k).aemeasurable).symm
    rw [stratifiedBootstrapSampleLaw_def, hpiX, hpiY]
    exact Measure.map_prod_map μIdxX μIdxY (measurable_of_finite φX) (measurable_of_finite φY)
  have hmeas_q : Measurable (fun p : DX × DY ↦
      genInvCdf (cdf ((stratifiedBootstrapSampleLaw p.1 p.2).map T)) u) := by
    refine measurable_of_Iic fun r ↦ ?_
    have hpre : (fun p : DX × DY ↦
        genInvCdf (cdf ((stratifiedBootstrapSampleLaw p.1 p.2).map T)) u) ⁻¹' Set.Iic r =
        {p : DX × DY | u ≤ cdf ((stratifiedBootstrapSampleLaw p.1 p.2).map T) r} := by
      ext p; exact (isCdf_cdf _).genInvCdf_le_iff hu0 hu1
    rw [hpre]
    have hcdf_eq (p : DX × DY) :
        cdf ((stratifiedBootstrapSampleLaw p.1 p.2).map T) r =
          ∑ idx : Idx, μIdx.real {idx} *
            Set.indicator (Set.Iic r) (fun _ ↦ (1 : ℝ)) (T (resampleFun p.1 p.2 idx)) := by
      have hres_m : Measurable (resampleFun p.1 p.2) := measurable_of_finite _
      have hT_res : Measurable (fun idx : Idx ↦ T (resampleFun p.1 p.2 idx)) := hT.comp hres_m
      rw [hlaw_eq p.1 p.2, Measure.map_map hT hres_m,
        Measure.cdf_map μIdx (T ∘ resampleFun p.1 p.2) (hT.comp hres_m).aemeasurable r,
        ← integral_indicator_one ((hT.comp hres_m) measurableSet_Iic)]
      have hint_eq : (∫ x : Idx,
          ((T ∘ resampleFun p.1 p.2) ⁻¹' Set.Iic r).indicator 1 x ∂μIdx) =
          ∫ idx : Idx,
            Set.indicator (Set.Iic r) (fun _ ↦ (1 : ℝ)) (T (resampleFun p.1 p.2 idx)) ∂μIdx := by
        rfl
      rw [hint_eq, integral_fintype (Integrable.of_finite)]
      simp only [smul_eq_mul]
    simp_rw [hcdf_eq]
    have hmeas_sum : Measurable (fun p : DX × DY ↦ ∑ idx : Idx, μIdx.real {idx} *
        Set.indicator (Set.Iic r) (fun _ ↦ (1 : ℝ)) (T (resampleFun p.1 p.2 idx))) := by
      refine Finset.measurable_sum Finset.univ fun idx _ ↦ Measurable.const_mul ?_ _
      have hres_p : Measurable (fun p : DX × DY ↦ resampleFun p.1 p.2 idx) :=
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply (idx.1 k i)).comp
            ((measurable_pi_apply k).comp measurable_fst)).prodMk
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply (idx.2 k i)).comp
            ((measurable_pi_apply k).comp measurable_snd))
      exact (measurable_const.indicator measurableSet_Iic).comp (hT.comp hres_p)
    exact measurableSet_le measurable_const hmeas_sum
  have hXY_aem : AEMeasurable (fun ω : Ωs ↦ (prefixX Xs nx ω, prefixY Ys ny ω)) Ps := by
    simp only [prefixX_def, prefixY_def]
    exact (AEMeasurable.of_eval fun k ↦ AEMeasurable.of_eval fun i ↦ hXs k i).prodMk
      (AEMeasurable.of_eval fun k ↦ AEMeasurable.of_eval fun i ↦ hYs k i)
  exact hmeas_q.comp_aemeasurable hXY_aem

end QuantileMeasurability

section BootstrapMomentAsymptotics

private lemma map_bootstrapSampleLaw_pi {n : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {g : α → β} (hg : Measurable g) (x : Fin (n + 1) → α) :
    (bootstrapSampleLaw (Fin (n + 1)) x).map (fun y j ↦ g (y j)) =
      bootstrapSampleLaw (Fin (n + 1)) (g ∘ x) := by
  rw [bootstrapSampleLaw_eq_pi, bootstrapSampleLaw_eq_pi,
    Measure.pi_map_pi fun _ : Fin (n + 1) ↦ hg.aemeasurable]
  congr 1; funext j
  exact congrArg ProbabilityMeasure.toMeasure
    (TauCeti.Probability.map_empiricalMeasureOfFintype hg x)

/-- Conditional multivariate bootstrap CLT for the stacked group means under
`stratifiedBootstrapSampleLaw`: for `Ps`-almost every sample path `ω`, the centered scaled
bootstrap group means converge in distribution to
`multivariateGaussian 0 (jointMeanCovMatrix P X Y G)`. -/
theorem ae_tendstoInDistribution_bootstrap_groupMeans
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {Z : Ω' → EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 (jointMeanCovMatrix P X Y G)) P') :
    ∀ᵐ ω ∂Ps, TendstoInDistribution
      (fun (n : ℕ) p ↦ √((n : ℝ) + 1) •
        (packGroupMeans (sampleGroupMeanX p.1) (sampleGroupMeanY p.2) -
          packGroupMeans (sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω))
            (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω))))
      atTop Z
      (fun n ↦ stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω))
      P' := by
  obtain ⟨hX_meas, hY_meas, _, _, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hemb_apply (y : ℝ) : emb y = WithLp.toLp 2 fun _ : Fin 1 ↦ y := by
    ext u; fin_cases u; simp [emb]
  let Ys_vec : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin 1) := fun k i ω ↦ emb (Ys k i ω)
  let covX : Fin K → Matrix (Fin d) (Fin d) ℝ := condCovX P X G
  let covY : Fin K → Matrix (Fin 1) (Fin 1) ℝ :=
    fun k ↦ TauCeti.covMatrix (Ps.map (Ys_vec k 0))
  have hLpX (k : Fin K) : MemLp (Xs k 0) 2 Ps :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (hs.2.2.2.2.2.2.2.1 k 0).aemeasurable).mp
      ((hs.2.2.2.2.2.2.2.1 k 0).map_eq ▸
        (memLp_map_measure_iff aestronglyMeasurable_id hX_meas.aemeasurable).mpr
          (memLp_X_cond h hX k))
  have hLpY_r (k : Fin K) : MemLp (Ys k 0) 2 Ps :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (hs.2.2.2.2.2.2.2.2 k 0).aemeasurable).mp
      ((hs.2.2.2.2.2.2.2.2 k 0).map_eq ▸
        (memLp_map_measure_iff aestronglyMeasurable_id hY_meas.aemeasurable).mpr
          (memLp_Y_cond h hX k))
  have hLpY (k : Fin K) : MemLp (Ys_vec k 0) 2 Ps := emb.comp_memLp' (hLpY_r k)
  have hcovX_eq (k : Fin K) : TauCeti.covMatrix (Ps.map (Xs k 0)) = covX k := by
    dsimp only [covX]
    rw [(hs.2.2.2.2.2.2.2.1 k 0).map_eq, condCovX_apply]
  have hcovY_zero (k : Fin K) : covY k 0 0 = condVarY P Y G k := by
    dsimp only [covY]
    rw [covMatrix_map_apply (hLpY k) 0 0]
    have heval (ω : Ωs) : Ys_vec k 0 ω 0 = Ys k 0 ω := by simp [Ys_vec, emb]
    simp_rw [heval, covariance_self (hs.2.1 k 0).aemeasurable,
      ← variance_id_map (hs.2.1 k 0).aemeasurable, (hs.2.2.2.2.2.2.2.2 k 0).map_eq,
      variance_id_map hY_meas.aemeasurable, condVarY_apply]
  have haeX : ∀ᵐ ω ∂Ps, ∀ k : Fin K, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ↦
        √(n + 1 : ℝ) •
          (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Xs k i.1 ω)))
      atTop (id : EuclideanSpace ℝ (Fin d) → _)
      (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Xs k i.1 ω))
      (multivariateGaussian 0 (covX k)) := by
    rw [ae_all_iff]; intro k
    have hident (i : ℕ) : IdentDistrib (Xs k i) (Xs k 0) Ps Ps :=
      ⟨(hs.1 k i).aemeasurable, (hs.1 k 0).aemeasurable,
        (hs.2.2.2.2.2.2.2.1 k i).map_eq.trans (hs.2.2.2.2.2.2.2.1 k 0).map_eq.symm⟩
    exact the_bmclt (hs.2.2.2.2.2.1 k) hident (hLpX k)
      (hcovX_eq k ▸ HasLaw.id (μ := multivariateGaussian 0 (covX k)))
  have haeY : ∀ᵐ ω ∂Ps, ∀ k : Fin K, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → ℝ) ↦
        √(n + 1 : ℝ) • (emb (TauCeti.finiteMean ℝ y) -
          emb (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys k i.1 ω))))
      atTop (id : EuclideanSpace ℝ (Fin 1) → _)
      (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys k i.1 ω))
      (multivariateGaussian 0 (covY k)) := by
    rw [ae_all_iff]; intro k
    have hident (i : ℕ) : IdentDistrib (Ys_vec k i) (Ys_vec k 0) Ps Ps :=
      ⟨(emb.measurable.comp (hs.2.1 k i)).aemeasurable,
        (emb.measurable.comp (hs.2.1 k 0)).aemeasurable, by
        change Ps.map (emb ∘ Ys k i) = Ps.map (emb ∘ Ys k 0)
        rw [← Measure.map_map emb.measurable (hs.2.1 k i),
          ← Measure.map_map emb.measurable (hs.2.1 k 0),
          (hs.2.2.2.2.2.2.2.2 k i).map_eq, (hs.2.2.2.2.2.2.2.2 k 0).map_eq]⟩
    have hbm := the_bmclt (X := Ys_vec k)
      ((hs.2.2.2.2.2.2.1 k).comp (fun _ ↦ emb) (fun _ ↦ emb.measurable))
      hident (hLpY k) (HasLaw.id (μ := multivariateGaussian 0 (covY k)))
    filter_upwards [hbm] with ω hω
    let x_r (n : ℕ) : Fin (n + 1) → ℝ := fun i ↦ Ys k i.1 ω
    have haemeas_n (n : ℕ) : AEMeasurable (fun y : Fin (n + 1) → ℝ ↦
        √(n + 1 : ℝ) •
          (emb (TauCeti.finiteMean ℝ y) - emb (TauCeti.finiteMean ℝ (x_r n))))
        (bootstrapSampleLaw (Fin (n + 1)) (x_r n)) := by
      have hc : Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) := by
        rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) =
            fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), z i from
          funext fun z ↦ by
            rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_apply _)
      exact (((emb.continuous.comp hc).sub continuous_const).const_smul
        (√(n + 1 : ℝ))).measurable.aemeasurable
    have hmap_law (n : ℕ) :
        (bootstrapSampleLaw (Fin (n + 1)) (x_r n)).map
          (fun y ↦ √(n + 1 : ℝ) •
            (emb (TauCeti.finiteMean ℝ y) - emb (TauCeti.finiteMean ℝ (x_r n)))) =
        (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys_vec k i.1 ω)).map
          (fun y' ↦ √(n + 1 : ℝ) •
            (TauCeti.finiteMean ℝ y' -
              TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys_vec k i.1 ω))) := by
      have hpi := map_bootstrapSampleLaw_pi emb.measurable (x_r n)
      have hcont_emp :
          Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) → _) := by
        rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) → _) =
            fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), z i from
          funext fun z ↦ by rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
        fun_prop
      have hm1 : Measurable (fun y' : Fin (n + 1) → EuclideanSpace ℝ (Fin 1) ↦
          √(n + 1 : ℝ) • (TauCeti.finiteMean ℝ y' - TauCeti.finiteMean ℝ (emb ∘ x_r n))) :=
        ((hcont_emp.sub continuous_const).const_smul (√(n + 1 : ℝ))).measurable
      have hpi_emb : Measurable (fun (y : Fin (n + 1) → ℝ) j ↦ emb (y j)) :=
        measurable_pi_iff.mpr fun j ↦ emb.measurable.comp (measurable_pi_apply j)
      rw [show (fun i : Fin (n + 1) ↦ Ys_vec k i.1 ω) = emb ∘ x_r n from rfl, ← hpi,
        Measure.map_map hm1 hpi_emb]
      congr 1; ext y u; fin_cases u
      simp [emb, x_r, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
    refine ⟨haemeas_n, aemeasurable_id, ?_⟩
    exact hω.tendsto.congr fun n ↦ Subtype.ext (hmap_law n).symm
  filter_upwards [haeX, haeY] with ω hωX hωY
  have hcovX_psd (k : Fin K) : (covX k).PosSemidef := by
    rw [← hcovX_eq k]; exact posSemidef_covMatrix_map (hLpX k)
  have hcovY_psd (k : Fin K) : (covY k).PosSemidef := posSemidef_covMatrix_map (hLpY k)
  let SX := Matrix.blockDiagonal' covX
  let SY := Matrix.blockDiagonal' covY
  let S₀ := Matrix.fromBlocks SX 0 0 SY
  have hSX_psd : SX.PosSemidef := posSemidef_blockDiagonal' hcovX_psd
  have hSY_psd : SY.PosSemidef := posSemidef_blockDiagonal' hcovY_psd
  have hS₀_psd : S₀.PosSemidef := posSemidef_fromBlocks_zero hSX_psd hSY_psd
  have h0X : (WithLp.toLp 2 fun p : Σ _ : Fin K, Fin d ↦
      (0 : EuclideanSpace ℝ (Fin d)) p.2) = 0 := by ext p; rfl
  have h0Y : (WithLp.toLp 2 fun p : Σ _ : Fin K, Fin 1 ↦
      (0 : EuclideanSpace ℝ (Fin 1)) p.2) = 0 := by ext p; rfl
  have h0_elim : (WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℝ (Σ _ : Fin K, Fin d)).ofLp
      (0 : EuclideanSpace ℝ (Σ _ : Fin K, Fin 1)).ofLp) :
      EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ (Σ _ : Fin K, Fin 1))) = 0 := by
    ext (p | q) <;> rfl
  have hpiX := tendstoInDistribution_pi_multivariateGaussian hcovX_psd hωX
    (fun k ↦ HasLaw.id (μ := multivariateGaussian 0 (covX k)))
    (by rw [h0X]; exact HasLaw.id (μ := multivariateGaussian 0 SX))
  have hpiY := tendstoInDistribution_pi_multivariateGaussian hcovY_psd hωY
    (fun k ↦ HasLaw.id (μ := multivariateGaussian 0 (covY k)))
    (by rw [h0Y]; exact HasLaw.id (μ := multivariateGaussian 0 SY))
  have hprod := tendstoInDistribution_prod_multivariateGaussian hSX_psd hSY_psd hpiX hpiY
    (HasLaw.id (μ := multivariateGaussian 0 SX)) (HasLaw.id (μ := multivariateGaussian 0 SY))
    (by rw [h0_elim]; exact HasLaw.id (μ := multivariateGaussian 0 S₀))
  let idx : (Σ _ : Fin K, Fin d) ⊕ Fin K → (Σ _ : Fin K, Fin d) ⊕ (Σ _ : Fin K, Fin 1) :=
    Sum.elim Sum.inl fun k ↦ Sum.inr ⟨k, 0⟩
  let reidx : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ (Σ _ : Fin K, Fin 1)) →
      EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) :=
    fun z ↦ WithLp.toLp 2 fun u ↦ z (idx u)
  have htd := hprod.continuous_comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun u ↦ (EuclideanSpace.proj (𝕜 := ℝ) (idx u)).continuous))
  have hmap_law : (multivariateGaussian 0 S₀).map (reidx ∘ id) = P'.map Z := by
    rw [Function.comp_id, hZ.map_eq,
      TauCeti.Probability.map_comp_multivariateGaussian 0 hS₀_psd idx]
    have hm0 : (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ _) (idx k)) =
        (0 : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K)) := by ext u; rfl
    have hsub_eq : S₀.submatrix idx idx = jointMeanCovMatrix P X Y G := by
      ext u v; rcases u with ⟨k₁, j₁⟩ | k₁ <;> rcases v with ⟨k₂, j₂⟩ | k₂
      · by_cases hk : k₁ = k₂
        · subst hk; simp [S₀, SX, idx, covX, Matrix.blockDiagonal'_apply]
        · simp [S₀, SX, idx, Matrix.blockDiagonal'_apply, hk]
      · simp [S₀, idx]
      · simp [S₀, idx]
      · by_cases hk : k₁ = k₂
        · subst hk; simp [S₀, SY, idx, Matrix.blockDiagonal'_apply, hcovY_zero k₁]
        · simp [S₀, SY, idx, Matrix.blockDiagonal'_apply, hk]
    rw [hm0, hsub_eq]
  have hcomp_eq : (fun (n : ℕ) (p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
        ((k : Fin K) → Fin (n + 1) → ℝ)) ↦
      reidx (WithLp.toLp 2 (Sum.elim
        (WithLp.toLp 2 fun q : Σ _ : Fin K, Fin d ↦ (√(n + 1 : ℝ) •
          (TauCeti.finiteMean ℝ (p.1 q.1) -
            TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Xs q.1 i.1 ω))) q.2).ofLp
        (WithLp.toLp 2 fun q : Σ _ : Fin K, Fin 1 ↦ (√(n + 1 : ℝ) •
          (emb (TauCeti.finiteMean ℝ (p.2 q.1)) -
            emb (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ Ys q.1 i.1 ω)))) q.2).ofLp))) =
      fun (n : ℕ) p ↦ √((n : ℝ) + 1) •
        (packGroupMeans (sampleGroupMeanX p.1) (sampleGroupMeanY p.2) -
          packGroupMeans (sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω))
            (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω))) := by
    ext n p u; rcases u with ⟨k, j⟩ | k
    · simp only [reidx, idx, Sum.elim_inl, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        sampleGroupMeanX_eq_finiteMean, packGroupMeans_inl, prefixX_def]
    · simp only [reidx, idx, Sum.elim_inr, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        hemb_apply, sampleGroupMeanY_eq_finiteMean, packGroupMeans_inr, prefixY_def]
  have hprefix_eq (n : ℕ) :
      (Measure.pi fun k : Fin K ↦
          bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Xs k i.1 ω)).prod
        (Measure.pi fun k : Fin K ↦
          bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ Ys k i.1 ω)) =
      stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) := by
    rw [stratifiedBootstrapSampleLaw_def, prefixX_def, prefixY_def]
  simp_rw [hprefix_eq] at htd
  rw [← hcomp_eq]
  have hlim : (⟨(multivariateGaussian 0 S₀).map (reidx ∘ id),
      (Measure.isProbabilityMeasure_map_iff htd.aemeasurable_limit).mpr inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K))) =
      ⟨P'.map Z, inferInstance⟩ := Subtype.ext hmap_law
  exact ⟨htd.forall_aemeasurable, hZ.aemeasurable, hlim ▸ htd.tendsto⟩

/-- Almost-sure conditional bootstrap asymptotic normality of the weighted method-of-moments
regression estimator `momentBetaEst`: for `Ps`-almost every sample path `ω`, under
`stratifiedBootstrapSampleLaw`, `√(n + 1) • (momentBetaEst* - momentBetaEst)` converges in
distribution to `multivariateGaussian 0 (momentAsympCov P X Y G w β)`. -/
theorem ae_tendstoInDistribution_bootstrap_momentBetaEst
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {W : Ω' → EuclideanSpace ℝ (Fin (d + 1))}
    (hW : HasLaw W (multivariateGaussian 0 (momentAsympCov P X Y G w β)) P') :
    ∀ᵐ ω ∂Ps, TendstoInDistribution
      (fun (n : ℕ) p ↦ √((n : ℝ) + 1) •
        (momentBetaEst w p.1 p.2 -
          momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)))
      atTop W
      (fun n ↦ stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω))
      P' := by
  have : NeZero K := ⟨by have := le_of_hasFullDesignRank hRank; omega⟩
  have hmin : Tendsto (fun m ↦ minSampleSize (fun _ : Fin K ↦ m + 1) (fun _ : Fin K ↦ m + 1))
      atTop atTop := by
    simpa only [show (fun m ↦ minSampleSize (fun _ : Fin K ↦ m + 1) (fun _ : Fin K ↦ m + 1)) =
        fun m ↦ m + 1 from funext fun m ↦ by rw [minSampleSize_def, Finset.inf'_const, min_self]]
      using tendsto_add_atTop_nat 1
  let S := jointMeanCovMatrix P X Y G
  have hS : S.PosSemidef := posSemidef_jointMeanCovMatrix h hX
  have hX_int := hX.integrable one_le_two
  filter_upwards [ae_tendsto_sampleGroupMeanX h hX_int hsamp hmin,
    ae_tendsto_sampleGroupMeanY h hX_int hsamp hmin,
    ae_tendstoInDistribution_bootstrap_groupMeans h hX hsamp
      (HasLaw.id (μ := multivariateGaussian 0 S))] with ω hμX hμY hboot
  let θHat (n : ℕ) := packGroupMeans (sampleGroupMeanX (prefixX Xs (fun _ ↦ n + 1) ω))
    (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω))
  let θ₀ := packGroupMeans (condMeanX P X G) (condMeanY P Y G)
  let g : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun z ↦ momentMap w ((packGroupMeansCLE d K).symm z).1 ((packGroupMeansCLE d K).symm z).2
  let TStar (n : ℕ) (p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (n + 1) → ℝ)) :=
    packGroupMeans (sampleGroupMeanX p.1) (sampleGroupMeanY p.2)
  have hsymm a b : (packGroupMeansCLE d K).symm (packGroupMeans a b) = (a, b) := by
    rw [← packGroupMeansCLE_apply (a, b)]; exact (packGroupMeansCLE d K).symm_apply_apply (a, b)
  have hθ : Tendsto θHat atTop (𝓝 θ₀) :=
    continuous_packGroupMeans.continuousAt.tendsto.comp (hμX.prodMk_nhds hμY)
  have hc2 : ContDiffAt ℝ 2 g θ₀ := contDiffAt_momentMap_packed hw hRank (condMeanY P Y G)
  have hdelta := tendstoInDistribution_delta_moving_center hS hθ hboot HasLaw.id
    (fun n ↦ by
      rw [show (fun p ↦ g (TStar n p)) = fun p ↦ momentBetaEst w p.1 p.2 from funext fun p ↦ by
        dsimp only [g, TStar]; rw [hsymm, momentBetaEst_def]]
      exact (measurable_momentBetaEst w).aemeasurable)
    ((hc2.eventually (by decide)).mono fun _ hx ↦ hx.differentiableAt (by decide))
    (hc2.fderiv_right (m := 1) (by decide)).continuousAt
    (hasFDerivAt_momentMap_packed h hX_int hRank hw).fderiv
    (by simpa only [momentAsympCov_def] using hW)
  rwa [← show (fun (n : ℕ) p ↦ √((n : ℝ) + 1) • (g (TStar n p) - g (θHat n))) =
      fun (n : ℕ) p ↦ √((n : ℝ) + 1) • (momentBetaEst w p.1 p.2 -
        momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)) from
    funext fun n ↦ funext fun p ↦ by
      dsimp only [g, TStar, θHat]; rw [hsymm, hsymm, momentBetaEst_def, momentBetaEst_def]]

/-- **Bootstrap consistency in the multivariate Kolmogorov metric**:
under a grouped linear regression model with `MemLp X 2 P`, `HasFullDesignRank`, strictly positive
weights `w k > 0`, and non-degenerate residual variance `0 < Var[ε; P]`, for `Ps`-almost every
sample path `ω`, the multivariate Kolmogorov distance between the conditional bootstrap law of
`√(n + 1) • (momentBetaEst* - momentBetaEst)` and the unconditional sampling law of
`√(n + 1) • (momentBetaEst - β)` converges to `0`. -/
theorem prop_bootM_kolmogorov
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hVar : 0 < Var[ε; P])
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) :
    ∀ᵐ ω ∂Ps, Tendsto (fun n ↦ multivariateKolmogorovDist
      (multivariateCdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦ √((n : ℝ) + 1) •
          (momentBetaEst w p.1 p.2 -
            momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω))))
      (multivariateCdf (Ps.map fun ω' ↦ √((n : ℝ) + 1) •
        (momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω')
          (prefixY Ys (fun _ ↦ n + 1) ω') - β)))) atTop (𝓝 0) := by
  let S := momentAsympCov P X Y G w β
  have hS_pd : S.PosDef := posDef_momentAsympCov h hX hRank hw hVar
  have hS_psd : S.PosSemidef := posSemidef_momentAsympCov h hX w
  have hdiag : ∀ j : Fin (d + 1), 0 < S j j := fun _ ↦ hS_pd.diag_pos
  have hnorm := prop_mm_asympt_norm h hX hRank hw hsamp
    (HasLaw.id (μ := multivariateGaussian 0 S))
  filter_upwards [ae_tendstoInDistribution_bootstrap_momentBetaEst h hX hRank hw hsamp
    (HasLaw.id (μ := multivariateGaussian 0 S))] with ω hboot
  exact tendsto_multivariateKolmogorovDist_same_gaussian_law hboot hnorm
    Measure.map_id Measure.map_id hS_psd hdiag

/-- **Bootstrap percentile confidence interval consistency**:
under a grouped linear regression model with `MemLp X 2 P`, `HasFullDesignRank`, strictly positive
weights `w k > 0`, and non-degenerate residual variance `0 < Var[ε; P]`, for every parameter
coordinate `i : Fin (d + 1)` and risk level `α ∈ (0, 1)`, the empirical coverage probability of
the $(1 - \alpha)$ stratified bootstrap percentile interval for `β i` converges to `1 - α`. -/
theorem prop_bootM_percentile_CI
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hVar : 0 < Var[ε; P])
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) (i : Fin (d + 1)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ Ps.real {ω | β i ∈ bootstrapPercentileCI
      (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)
      (fun p ↦ momentBetaEst w p.1 p.2 i) α}) atTop (𝓝 (1 - α)) := by
  have : NeZero K := ⟨by have := le_of_hasFullDesignRank hRank; omega⟩
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  let S := momentAsympCov P X Y G w β
  let P' : Measure (EuclideanSpace ℝ (Fin (d + 1))) := multivariateGaussian 0 S
  let eᵢ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i (1 : ℝ)
  let σSq : ℝ := eᵢ.ofLp ⬝ᵥ S.mulVec eᵢ.ofLp
  have hS_pd : S.PosDef := posDef_momentAsympCov h hX hRank hw hVar
  have hS_psd : S.PosSemidef := posSemidef_momentAsympCov h hX w
  have hσ_eq : σSq = S i i := by
    simp [σSq, eᵢ, dotProduct, Matrix.mulVec]
  have hσ : 0 < σSq := hσ_eq.symm ▸ hS_pd.diag_pos
  let Z : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦ z i
  have hZ_eq : Z = fun z ↦ ⟪z, eᵢ⟫_ℝ := by
    ext z; simp [Z, eᵢ, PiLp.inner_apply]
  have hZ : HasLaw Z (gaussianReal 0 ⟨σSq, hσ.le⟩) P' := by
    rw [hZ_eq]
    have hlaw := hasLaw_inner_right_multivariateGaussian hS_psd (HasLaw.id (μ := P')) eᵢ
    rw [inner_zero_left] at hlaw
    exact hlaw
  let proj : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hproj_apply (x : EuclideanSpace ℝ (Fin (d + 1))) : proj x = x i := rfl
  have hθ_clt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n + 1 : ℝ) *
        (momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω) i - β i))
      atTop Z (fun _ ↦ Ps) P' := by
    have hnorm := (prop_mm_asympt_norm h hX hRank hw hsamp
      (HasLaw.id (μ := P'))).continuous_comp proj.continuous
    simpa only [Function.comp_def, id_eq, Z, hproj_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul] using hnorm
  have hT_meas (n : ℕ) (ω : Ωs) : AEMeasurable
      (fun p : ((k : Fin K) → Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
          ((k : Fin K) → Fin (n + 1) → ℝ) ↦ momentBetaEst w p.1 p.2 i)
      (stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)) :=
    (proj.measurable.comp (measurable_momentBetaEst w)).aemeasurable
  have hboot : ∀ᵐ ω ∂Ps, TendstoInDistribution
      (fun (n : ℕ) p ↦ √(n + 1 : ℝ) *
        (momentBetaEst w p.1 p.2 i -
          momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω) i))
      atTop Z
      (fun n ↦ stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)) P' := by
    filter_upwards [ae_tendstoInDistribution_bootstrap_momentBetaEst h hX hRank hw hsamp
      (HasLaw.id (μ := P'))] with ω hω
    have hproj := hω.continuous_comp proj.continuous
    simpa only [Function.comp_def, id_eq, Z, hproj_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul] using hproj
  have hL_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ genInvCdf (cdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦ momentBetaEst w p.1 p.2 i)) (α / 2)) Ps :=
    aemeasurable_genInvCdf_cdf_stratifiedBootstrapSampleLaw_map
      (fun k j ↦ (hs.1 k j.1).aemeasurable) (fun k j ↦ (hs.2.1 k j.1).aemeasurable)
      (proj.measurable.comp (measurable_momentBetaEst w)) (half_pos hα.1) (by linarith [hα.2])
  have hU_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ genInvCdf (cdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦ momentBetaEst w p.1 p.2 i))
        (1 - α / 2)) Ps :=
    aemeasurable_genInvCdf_cdf_stratifiedBootstrapSampleLaw_map
      (fun k j ↦ (hs.1 k j.1).aemeasurable) (fun k j ↦ (hs.2.1 k j.1).aemeasurable)
      (proj.measurable.comp (measurable_momentBetaEst w)) (by linarith [hα.2]) (by linarith [hα.1])
  simp_rw [bootstrapPercentileCI_def, bootstrapPercentileLower_def, bootstrapPercentileUpper_def]
  exact tendsto_coverage_bootstrap_percentile_Icc hσ hθ_clt hZ hT_meas hboot hα hL_meas hU_meas

/-- **Method-of-moments stratified bootstrap theorem**:
under a grouped linear regression model with `MemLp X 2 P`, `HasFullDesignRank`, strictly positive
weights `w k > 0`, and non-degenerate residual variance `0 < Var[ε; P]`, the stratified bootstrap
estimator is almost surely consistent in the multivariate Kolmogorov metric and produces
asymptotically exact $(1 - \alpha)$ percentile confidence intervals for every coordinate of `β`. -/
theorem prop_bootM
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hVar : 0 < Var[ε; P])
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) :
    (∀ᵐ ω ∂Ps, Tendsto (fun n ↦ multivariateKolmogorovDist
      (multivariateCdf ((stratifiedBootstrapSampleLaw (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω)).map fun p ↦ √((n : ℝ) + 1) •
          (momentBetaEst w p.1 p.2 -
            momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω))))
      (multivariateCdf (Ps.map fun ω' ↦ √((n : ℝ) + 1) •
        (momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω')
          (prefixY Ys (fun _ ↦ n + 1) ω') - β)))) atTop (𝓝 0)) ∧
    (∀ (i : Fin (d + 1)) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ Ps.real {ω | β i ∈ bootstrapPercentileCI
        (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)
        (fun p ↦ momentBetaEst w p.1 p.2 i) α}) atTop (𝓝 (1 - α))) :=
  ⟨prop_bootM_kolmogorov h hX hRank hw hVar hsamp,
    fun i {_} hα ↦ prop_bootM_percentile_CI h hX hRank hw hVar hsamp i hα⟩

end BootstrapMomentAsymptotics

end Papers.arxiv_2403_00140
