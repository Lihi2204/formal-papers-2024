module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v6), https://arxiv.org/abs/2410.14116v6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.BaillonBruckReich
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2410_14116.Defs
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Disturbance-Driven Kernels, Parametric Wasserstein Bounds, and Projected Additive Dynamics

Controlled transition kernels induced by i.i.d. disturbance processes $X_{t+1} = f(X_t, U_t, W_t)$,
their weak continuity and Wasserstein-1 Lipschitz regularity, Lipschitz dependence of Lebesgue
density families in Wasserstein-1 distance, and Euclidean convex-projected additive dynamics
together with the three-term empirical residual discrepancy decomposition.

## Main declarations

- `Papers.arxiv_2410_14116.disturbanceKernel`,
  `Papers.arxiv_2410_14116.disturbanceKernel_apply`,
  `Papers.arxiv_2410_14116.integral_disturbanceKernel`,
  `Papers.arxiv_2410_14116.kernelFunDist_disturbanceKernel`,
  `Papers.arxiv_2410_14116.kernelFunDist_disturbanceKernel_empiricalMeasure`: controlled
  transition kernel $\mathcal{T}_\mu$ and expectation/discrepancy identities.
- `Papers.arxiv_2410_14116.disturbanceKernel_weaklyContinuous`,
  `Papers.arxiv_2410_14116.basicRegularity_disturbanceKernel`,
  `Papers.arxiv_2410_14116.disturbanceKernel_jointWassersteinLipschitz`,
  `Papers.arxiv_2410_14116.wassersteinEDist_disturbanceKernel_le`,
  `Papers.arxiv_2410_14116.wassersteinRegular_disturbanceKernel`,
  `Papers.arxiv_2410_14116.averageWassersteinRegular_disturbanceKernel`,
  `Papers.arxiv_2410_14116.kernelWassersteinEDist_disturbanceKernel_le`: weak continuity,
  joint/statewise Wasserstein-1 Lipschitz regularity, and uniform $d_{W_1}$ comparison.
- `Papers.arxiv_2410_14116.densityMeasure`,
  `Papers.arxiv_2410_14116.wassersteinEDist_one_densityMeasure_le_of_hasFDerivWithinAt`,
  `Papers.arxiv_2410_14116.wassersteinEDist_one_densityMeasure_le`,
  `Papers.arxiv_2410_14116.wassersteinEDist_one_densityMeasure_le_of_hasGradientAt`: parametric
  Lebesgue densities and $W_1(\mu_{\theta_1}, \mu_{\theta_2}) \le C_\Theta \|\theta_1 - \theta_2\|$.
- `Papers.arxiv_2410_14116.lipschitzWith_one_convexProjection`,
  `Papers.arxiv_2410_14116.subtypeConvexProjection`, `Papers.arxiv_2410_14116.projAdditiveMap`,
  `Papers.arxiv_2410_14116.projAdditiveKernel`, `Papers.arxiv_2410_14116.projResidualSample`,
  `Papers.arxiv_2410_14116.kernelFunDist_projAdditive_le_three_terms`,
  `Papers.arxiv_2410_14116.kernelFunDist_projAdditive_le_three_terms_of_isCompact`: Hilbert
  projection nonexpansiveness, projected additive kernels, and the three-term residual bound.

## Source correspondence

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v6`),
under standard Lean axioms: Section 4.1 (`\label{drivingnoiseapprox}`, Lemmas 4.1 & 4.2), Section
4.2.2 parametric disturbance remark (lines 1998–2034), and Section 4.3 projected additive dynamics
and empirical residual discrepancy bound (lines 2043–2073, 2093–2119).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2410_14116

/-! ### 1. Disturbance-Driven Controlled Transition Kernel (Section 4.1) -/

section DisturbanceKernel

variable {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]

private lemma measurable_section_disturbance {f : X × U × W → X} (hf : Measurable f) (p : X × U) :
    Measurable (fun w : W ↦ f (p.1, p.2, w)) :=
  hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Controlled transition kernel $\mathcal{T}_\mu$ associated with a measurable state-transition
map `f : X × U × W → X` and disturbance measure `μ : Measure W`, pushing `μ` forward along
`w ↦ f (x, u, w)` at each state-action pair `(x, u)`. -/
def disturbanceKernel (f : X × U × W → X) (hf : Measurable f) (μ : Measure W) : Kernel (X × U) X :=
  Kernel.mapOfMeasurable ((Kernel.id : Kernel (X × U) (X × U)) ×ₖ Kernel.const (X × U) μ)
    (fun q : (X × U) × W ↦ f (q.1.1, q.1.2, q.2))
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

/-- Definitional expansion of `disturbanceKernel`. -/
theorem disturbanceKernel_def (f : X × U × W → X) (hf : Measurable f) (μ : Measure W) :
    disturbanceKernel f hf μ =
      Kernel.mapOfMeasurable ((Kernel.id : Kernel (X × U) (X × U)) ×ₖ Kernel.const (X × U) μ)
        (fun q : (X × U) × W ↦ f (q.1.1, q.1.2, q.2))
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) := by
  rw [disturbanceKernel]

/-- Pointwise evaluation of `disturbanceKernel`: for s-finite `μ`, `disturbanceKernel f hf μ p`
pushes `μ` forward along `w ↦ f (p.1, p.2, w)`. -/
@[simp]
theorem disturbanceKernel_apply (f : X × U × W → X) (hf : Measurable f) (μ : Measure W)
    [SFinite μ] (p : X × U) :
    disturbanceKernel f hf μ p = μ.map (fun w ↦ f (p.1, p.2, w)) := by
  have hm : Measurable (fun q : (X × U) × W ↦ f (q.1.1, q.1.2, q.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [disturbanceKernel_def, Kernel.mapOfMeasurable_eq_map, Kernel.map_apply _ hm,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]
  rfl

/-- Measurable-set evaluation `disturbanceKernel f hf μ p A = μ {w | f (p.1, p.2, w) ∈ A}`. -/
theorem disturbanceKernel_apply_set (f : X × U × W → X) (hf : Measurable f) (μ : Measure W)
    [SFinite μ] (p : X × U) {A : Set X} (hA : MeasurableSet A) :
    disturbanceKernel f hf μ p A = μ {w : W | f (p.1, p.2, w) ∈ A} := by
  rw [disturbanceKernel_apply, Measure.map_apply (measurable_section_disturbance hf p) hA]; rfl

/-- `disturbanceKernel f hf μ` is a Markov kernel whenever `μ` is a probability measure. -/
instance instIsMarkovKernelDisturbanceKernel (f : X × U × W → X) (hf : Measurable f)
    (μ : Measure W) [IsProbabilityMeasure μ] : IsMarkovKernel (disturbanceKernel f hf μ) := by
  rw [disturbanceKernel_def, Kernel.mapOfMeasurable_eq_map]
  exact Kernel.IsMarkovKernel.map _
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

/-- `disturbanceKernel f hf μ` is a finite kernel whenever `μ` is a finite measure. -/
instance instIsFiniteKernelDisturbanceKernel (f : X × U × W → X) (hf : Measurable f)
    (μ : Measure W) [IsFiniteMeasure μ] : IsFiniteKernel (disturbanceKernel f hf μ) := by
  rw [disturbanceKernel_def, Kernel.mapOfMeasurable_eq_map]; infer_instance

/-- `disturbanceKernel f hf μ` is an s-finite kernel. -/
instance instIsSFiniteKernelDisturbanceKernel (f : X × U × W → X) (hf : Measurable f)
    (μ : Measure W) : IsSFiniteKernel (disturbanceKernel f hf μ) := by
  rw [disturbanceKernel_def, Kernel.mapOfMeasurable_eq_map]; infer_instance

/-- Expectation identity `∫ y, v y ∂(disturbanceKernel f hf μ p) = ∫ w, v (f (p.1, p.2, w)) ∂μ`. -/
theorem integral_disturbanceKernel (f : X × U × W → X) (hf : Measurable f) (μ : Measure W)
    [SFinite μ] {v : X → ℝ} (hv : Measurable v) (p : X × U) :
    ∫ y, v y ∂(disturbanceKernel f hf μ p) = ∫ w, v (f (p.1, p.2, w)) ∂μ := by
  rw [disturbanceKernel_apply]
  exact integral_map (measurable_section_disturbance hf p).aemeasurable hv.aestronglyMeasurable

/-- Test-function discrepancy between two disturbance-driven transition kernels sharing `f`:
`d_g(T_μ, T_ν) = sup_{(x, u)} |∫ g(f(x, u, w)) dμ(w) - ∫ g(f(x, u, w)) dν(w)|`. -/
theorem kernelFunDist_disturbanceKernel (f : X × U × W → X) (hf : Measurable f)
    (μ ν : Measure W) [SFinite μ] [SFinite ν] {g : X → ℝ} (hg : Measurable g) :
    kernelFunDist g (disturbanceKernel f hf μ) (disturbanceKernel f hf ν) =
      sSup (Set.range fun p : X × U ↦
        |∫ w, g (f (p.1, p.2, w)) ∂μ - ∫ w, g (f (p.1, p.2, w)) ∂ν|) := by
  rw [kernelFunDist_def]; congr 1; ext r; simp only [Set.mem_range]
  exact exists_congr fun p ↦ by
    rw [integral_disturbanceKernel f hf μ hg p, integral_disturbanceKernel f hf ν hg p]

/-- Empirical-measure specialization of `kernelFunDist_disturbanceKernel` for samples `Wseq`. -/
theorem kernelFunDist_disturbanceKernel_empiricalMeasure (f : X × U × W → X) (hf : Measurable f)
    (μ : Measure W) [SFinite μ] (Wseq : ℕ → W) (n : ℕ) {g : X → ℝ} (hg : Measurable g) :
    kernelFunDist g (disturbanceKernel f hf μ)
        (disturbanceKernel f hf (TauCeti.Probability.empiricalMeasure Wseq n : Measure W)) =
      sSup (Set.range fun p : X × U ↦
        |((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), g (f (p.1, p.2, Wseq i))) -
          ∫ w, g (f (p.1, p.2, w)) ∂μ|) := by
  rw [kernelFunDist_disturbanceKernel f hf μ _ hg]; congr 1; ext r; simp only [Set.mem_range]
  refine exists_congr fun p ↦ ?_
  have hsm : StronglyMeasurable (fun w : W ↦ g (f (p.1, p.2, w))) :=
    (hg.comp (measurable_section_disturbance hf p)).stronglyMeasurable
  rw [TauCeti.Probability.integral_empiricalMeasure hsm, Nat.cast_add, Nat.cast_one, smul_eq_mul,
    abs_sub_comm]

end DisturbanceKernel

/-! ### 2. Continuity and Lipschitz Regularity of Disturbance Kernels (Lemma 4.1 & Lemma 4.2) -/

section DisturbanceRegularity

/-- Weak continuity of `disturbanceKernel`: if `(x, u) ↦ f (x, u, w)` is continuous for each `w`
on a first-countable product `X × U`, then `(x, u) ↦ ∫ y, v y ∂(disturbanceKernel f hf μ (x, u))`
is continuous for every `v : X →ᵇ ℝ`. -/
theorem disturbanceKernel_weaklyContinuous {X U W : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [MeasurableSpace U] [FirstCountableTopology (X × U)] [MeasurableSpace W]
    {f : X × U × W → X} (hf : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    (μ : Measure W) [IsFiniteMeasure μ] (v : X →ᵇ ℝ) :
    Continuous (fun p : X × U ↦ ∫ y, v y ∂(disturbanceKernel f hf μ p)) := by
  have hv_meas : Measurable (v : X → ℝ) := v.continuous.measurable
  have heq : (fun p : X × U ↦ ∫ y, v y ∂(disturbanceKernel f hf μ p)) =
      fun p : X × U ↦ ∫ w, v (f (p.1, p.2, w)) ∂μ :=
    funext fun p ↦ integral_disturbanceKernel f hf μ hv_meas p
  rw [heq]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ : W ↦ ‖v‖)
    (fun p ↦ (hv_meas.comp (measurable_section_disturbance hf p)).aestronglyMeasurable)
    (fun p ↦ Filter.Eventually.of_forall fun w ↦ v.norm_coe_le_norm (f (p.1, p.2, w)))
    (integrable_const ‖v‖) (Filter.Eventually.of_forall fun w ↦ v.continuous.comp (hf_cont w))

/-- Basic MDP regularity for a nonnegative bounded continuous cost `c` and `disturbanceKernel`. -/
theorem basicRegularity_disturbanceKernel {X U W : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace U] [MeasurableSpace U] [FirstCountableTopology (X × U)] [MeasurableSpace W]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (hc_cont : Continuous c) {f : X × U × W → X} (hf : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    (μ : Measure W) [IsFiniteMeasure μ] :
    BasicRegularity c (disturbanceKernel f hf μ) :=
  (basicRegularity_iff c (disturbanceKernel f hf μ)).mpr
    ⟨hc_nonneg, hc_bdd, hc_cont, disturbanceKernel_weaklyContinuous hf hf_cont μ⟩

/-- Joint Lipschitz expectation bound for `disturbanceKernel`: if `f (·, ·, w)` is `Lfxu`-Lipschitz
with respect to `dist x y + dist u u'` and `v : X → ℝ` is bounded `Lv`-Lipschitz, then expectations
against `disturbanceKernel f hf μ` are `(Lfxu * Lv)`-Lipschitz in `(x, u)`. -/
theorem abs_integral_disturbanceKernel_sub_le {X U W : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoMetricSpace U] [MeasurableSpace U] [MeasurableSpace W]
    {f : X × U × W → X} (hf : Measurable f) {Lfxu : ℝ≥0}
    (hf_lip_xu : ∀ (w : W) (x y : X) (u u' : U),
      dist (f (x, u, w)) (f (y, u', w)) ≤ (Lfxu : ℝ) * (dist x y + dist u u'))
    (μ : Measure W) [IsProbabilityMeasure μ] {Lv : ℝ≥0} {v : X → ℝ}
    (hv_lip : LipschitzWith Lv v) (hv_bdd : ∃ M : ℝ, ∀ x, |v x| ≤ M) (x y : X) (u u' : U) :
    |∫ x', v x' ∂(disturbanceKernel f hf μ (x, u)) -
        ∫ x', v x' ∂(disturbanceKernel f hf μ (y, u'))| ≤
      (Lfxu : ℝ) * (Lv : ℝ) * (dist x y + dist u u') := by
  have hv_meas : Measurable v := hv_lip.continuous.measurable
  rw [integral_disturbanceKernel f hf μ hv_meas (x, u),
    integral_disturbanceKernel f hf μ hv_meas (y, u')]
  obtain ⟨M, hM⟩ := hv_bdd
  have hint_xu : Integrable (fun w ↦ v (f (x, u, w))) μ := Integrable.of_bound
    (hv_meas.comp (measurable_section_disturbance hf (x, u))).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hM (f (x, u, w)))
  have hint_yu : Integrable (fun w ↦ v (f (y, u', w))) μ := Integrable.of_bound
    (hv_meas.comp (measurable_section_disturbance hf (y, u'))).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hM (f (y, u', w)))
  rw [← integral_sub hint_xu hint_yu]
  calc |∫ w, (v (f (x, u, w)) - v (f (y, u', w))) ∂μ|
      ≤ ∫ w, |v (f (x, u, w)) - v (f (y, u', w))| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _w, (Lfxu : ℝ) * (Lv : ℝ) * (dist x y + dist u u') ∂μ := by
        refine integral_mono (hint_xu.sub hint_yu).abs (integrable_const _) fun w ↦ ?_
        calc |v (f (x, u, w)) - v (f (y, u', w))|
            = dist (v (f (x, u, w))) (v (f (y, u', w))) := (Real.dist_eq _ _).symm
          _ ≤ (Lv : ℝ) * dist (f (x, u, w)) (f (y, u', w)) := hv_lip.dist_le_mul _ _
          _ ≤ (Lv : ℝ) * ((Lfxu : ℝ) * (dist x y + dist u u')) :=
              mul_le_mul_of_nonneg_left (hf_lip_xu w x y u u') (NNReal.coe_nonneg Lv)
          _ = (Lfxu : ℝ) * (Lv : ℝ) * (dist x y + dist u u') := by ring
    _ = (Lfxu : ℝ) * (Lv : ℝ) * (dist x y + dist u u') := by simp

private lemma isCoupling_diag {W : Type*} [MeasurableSpace W] (μ : Measure W) :
    TauCeti.IsCoupling (μ.map (fun w : W ↦ (w, w))) μ μ := by
  have hdiag : Measurable (fun w : W ↦ (w, w)) := measurable_id.prodMk measurable_id
  exact ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag]; exact Measure.map_id,
    by rw [Measure.snd, Measure.map_map measurable_snd hdiag]; exact Measure.map_id⟩

private lemma wassersteinEDist_one_map_same_le {X W : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [MeasurableSpace W] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {g₁ g₂ : W → X} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (μ : Measure W) [IsProbabilityMeasure μ] {C : ℝ≥0∞} (hC : ∀ w : W, edist (g₁ w) (g₂ w) ≤ C) :
    TauCeti.wassersteinEDist 1 (μ.map g₁) (μ.map g₂) ≤ C := by
  have hdiag : Measurable (fun w : W ↦ (w, w)) := measurable_id.prodMk measurable_id
  have hcost : Measurable (fun q : W × W ↦ edist (g₁ q.1) (g₂ q.2)) := hd.comp (hg₁.prodMap hg₂)
  calc TauCeti.wassersteinEDist 1 (μ.map g₁) (μ.map g₂)
      ≤ eLpNorm (fun q : W × W ↦ edist (g₁ q.1) (g₂ q.2)) 1 (μ.map (fun w ↦ (w, w))) :=
        TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist (isCoupling_diag μ) hd
          hg₁.aemeasurable hg₂.aemeasurable
    _ = eLpNorm (fun w : W ↦ edist (g₁ w) (g₂ w)) 1 μ :=
        eLpNorm_map_measure hcost.aestronglyMeasurable hdiag.aemeasurable
    _ ≤ C := by
        have hm : Measurable (fun w : W ↦ edist (g₁ w) (g₂ w)) := hd.comp (hg₁.prodMk hg₂)
        rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
        exact (lintegral_mono fun w ↦ by simpa only [eNorm_eq_self] using hC w).trans (by simp)

/-- Joint Wasserstein-1 Lipschitz regularity of `disturbanceKernel` on a second-countable
pseudometric state space: proved directly via diagonal coupling without moment assumptions. -/
theorem disturbanceKernel_jointWassersteinLipschitz {X U W : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [PseudoMetricSpace U] [MeasurableSpace U] [MeasurableSpace W]
    {f : X × U × W → X} (hf : Measurable f) {Lfxu : ℝ≥0}
    (hf_lip_xu : ∀ (w : W) (x y : X) (u u' : U),
      dist (f (x, u, w)) (f (y, u', w)) ≤ (Lfxu : ℝ) * (dist x y + dist u u'))
    (μ : Measure W) [IsProbabilityMeasure μ] :
    KernelJointWassersteinLipschitz (disturbanceKernel f hf μ) Lfxu := by
  rw [kernelJointWassersteinLipschitz_iff]; intro x y u u'
  rw [disturbanceKernel_apply, disturbanceKernel_apply]
  refine wassersteinEDist_one_map_same_le measurable_edist
    (measurable_section_disturbance hf (x, u)) (measurable_section_disturbance hf (y, u')) μ
    fun w ↦ ?_
  rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg Lfxu)]
  exact ENNReal.ofReal_le_ofReal (hf_lip_xu w x y u u')

/-- Statewise Wasserstein-1 Lipschitz bound for `disturbanceKernel`: if `x ↦ f (x, u, w)` is
`Lfx`-Lipschitz for all `u` and `w`, then `W_1(T_μ(x, u), T_μ(y, u)) ≤ Lfx * edist x y`. -/
theorem wassersteinEDist_disturbanceKernel_le {X U W : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [MeasurableSpace U] [MeasurableSpace W] {f : X × U × W → X} (hf : Measurable f) {Lfx : ℝ≥0}
    (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (μ : Measure W) [IsProbabilityMeasure μ] (u : U) (x y : X) :
    TauCeti.wassersteinEDist 1 (disturbanceKernel f hf μ (x, u))
        (disturbanceKernel f hf μ (y, u)) ≤ (Lfx : ℝ≥0∞) * edist x y := by
  rw [disturbanceKernel_apply, disturbanceKernel_apply]
  exact wassersteinEDist_one_map_same_le measurable_edist
    (measurable_section_disturbance hf (x, u)) (measurable_section_disturbance hf (y, u)) μ
    fun w ↦ (hf_lip_x u w).edist_le_mul x y

/-- Discounted `WassersteinRegular` verification for a disturbance-driven MDP when `f` is
continuous in `(x, u)`, `Lfx`-Lipschitz in `x`, and satisfies `β * Lfx < 1`. -/
theorem wassersteinRegular_disturbanceKernel {X U W : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [TopologicalSpace U] [MeasurableSpace U] [FirstCountableTopology (X × U)] [MeasurableSpace W]
    {c : X × U → ℝ} {β : ℝ} {Lc Lfx : ℝ≥0} (hc_nonneg : ∀ p, 0 ≤ c p)
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) (hc_cont : Continuous c)
    (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcontr : β * (Lfx : ℝ) < 1) {f : X × U × W → X} (hf : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (μ : Measure W) [IsProbabilityMeasure μ] :
    WassersteinRegular c (disturbanceKernel f hf μ) β Lc Lfx :=
  (wassersteinRegular_iff c (disturbanceKernel f hf μ) β Lc Lfx).mpr
    ⟨basicRegularity_disturbanceKernel hc_nonneg hc_bdd hc_cont hf hf_cont μ,
      hβ0, hβ1, hc_lip_x, wassersteinEDist_disturbanceKernel_le hf hf_lip_x μ, hcontr⟩

/-- Average-cost `AverageWassersteinRegular` verification for a disturbance-driven MDP when `f` is
continuous in `(x, u)`, `Lfx`-Lipschitz in `x`, and strictly contracting (`Lfx < 1`). -/
theorem averageWassersteinRegular_disturbanceKernel {X U W : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [TopologicalSpace U] [MeasurableSpace U] [FirstCountableTopology (X × U)] [MeasurableSpace W]
    {c : X × U → ℝ} {Lc Lfx : ℝ≥0} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (hc_cont : Continuous c) (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    (hcontr : (Lfx : ℝ) < 1) {f : X × U × W → X} (hf : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (μ : Measure W) [IsProbabilityMeasure μ] :
    AverageWassersteinRegular c (disturbanceKernel f hf μ) Lc Lfx :=
  (averageWassersteinRegular_iff c (disturbanceKernel f hf μ) Lc Lfx).mpr
    ⟨basicRegularity_disturbanceKernel hc_nonneg hc_bdd hc_cont hf hf_cont μ,
      hc_lip_x, wassersteinEDist_disturbanceKernel_le hf hf_lip_x μ, hcontr⟩

/-- Uniform Wasserstein-1 discrepancy bound `d_{W_1}(T_μ, T_ν) ≤ Lfw * W_1(μ, ν)` when
`w ↦ f (x, u, w)` is `Lfw`-Lipschitz for every `(x, u)`. -/
theorem kernelWassersteinEDist_disturbanceKernel_le {X U W : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [MeasurableSpace U] [PseudoEMetricSpace W] [MeasurableSpace W]
    {f : X × U × W → X} (hf : Measurable f) {Lfw : ℝ≥0}
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kernelWassersteinEDist (disturbanceKernel f hf μ) (disturbanceKernel f hf ν) ≤
      (Lfw : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν := by
  rw [kernelWassersteinEDist_le_iff]; intro p; rw [disturbanceKernel_apply, disturbanceKernel_apply]
  exact TauCeti.wassersteinEDist_map_le_mul measurable_edist (measurable_section_disturbance hf p)
    (hf_lip_w p.1 p.2) μ ν

end DisturbanceRegularity

/-! ### 3. Parametric Disturbance Density Wasserstein-Lipschitz Bound (Section 4.2.2 Remark) -/

section ParametricDensity

/-- Measure on `EuclideanSpace ℝ (Fin d)` with real-valued Lebesgue density `p`, defined via
`volume.withDensity (fun w ↦ ENNReal.ofReal (p w))`. -/
def densityMeasure {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun w ↦ ENNReal.ofReal (p w))

/-- Definitional expansion of `densityMeasure`. -/
theorem densityMeasure_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure p = volume.withDensity (fun w ↦ ENNReal.ofReal (p w)) := by
  rw [densityMeasure]

/-- Evaluation of `densityMeasure p` on a measurable set `s`. -/
@[simp]
theorem densityMeasure_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    densityMeasure p s = ∫⁻ w in s, ENNReal.ofReal (p w) := by
  rw [densityMeasure_def, withDensity_apply _ hs]

/-- A function `p` with `∫ w, p w = 1` is Lebesgue integrable. -/
theorem integrable_of_nonneg_of_integral_eq_one {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_int_one : ∫ w, p w = 1) : Integrable p volume := by
  by_contra hni; linarith [integral_undef hni]

/-- `densityMeasure p` is a probability measure when `p ≥ 0` integrates to `1`. -/
theorem isProbabilityMeasure_densityMeasure {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nonneg : ∀ w, 0 ≤ p w) (hp_int_one : ∫ w, p w = 1) :
    IsProbabilityMeasure (densityMeasure p) := by
  have hint := integrable_of_nonneg_of_integral_eq_one hp_int_one
  exact ⟨by rw [densityMeasure_apply p MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hp_nonneg), hp_int_one,
    ENNReal.ofReal_one]⟩

/-- Expectation of `g` under `densityMeasure p` for a nonnegative measurable density `p`. -/
theorem integral_densityMeasure {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nonneg : ∀ w, 0 ≤ p w) (hp_meas : Measurable p) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ w, g w ∂(densityMeasure p) = ∫ w, p w * g w := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hp_nonneg w), smul_eq_mul]

/-- If `p ≥ 0` is measurable with `∫ w, p w = 1` and `w ↦ ‖w‖ * p w` is Lebesgue integrable, then
`densityMeasure p` has finite first Wasserstein moment. -/
theorem hasFiniteMoment_one_densityMeasure {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nonneg : ∀ w, 0 ≤ p w) (hp_meas : Measurable p) (hp_int_one : ∫ w, p w = 1)
    (hwp_int : Integrable (fun w ↦ ‖w‖ * p w) volume) :
    TauCeti.HasFiniteMoment 1 (densityMeasure p) := by
  have : IsProbabilityMeasure (densityMeasure p) :=
    isProbabilityMeasure_densityMeasure hp_nonneg hp_int_one
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0
    (densityMeasure p)]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one]
  rw [densityMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
    hp_meas.ennreal_ofReal.aemeasurable measurable_edist_right.aemeasurable]
  have heq : ((fun w : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (p w)) * edist 0) =
      fun w ↦ ENNReal.ofReal (‖w‖ * p w) := funext fun w ↦ by
    dsimp only [Pi.mul_apply]
    rw [edist_dist 0 w, dist_zero_left, mul_comm, ← ENNReal.ofReal_mul (norm_nonneg w)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hwp_int
    (Filter.Eventually.of_forall fun w ↦ mul_nonneg (norm_nonneg w) (hp_nonneg w))]
  exact ENNReal.ofReal_ne_top

private def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clampUnit_eq_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clampUnit t = t := by
  rw [clampUnit, min_eq_right ht.2, max_eq_right ht.1]

private lemma aemeasurable_uncurry_Ioc_of_continuousOn_of_aemeasurable {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {F : ℝ → α → ℝ≥0∞}
    (hcont : ∀ w : α, ContinuousOn (fun t ↦ F t w) (Set.Icc (0 : ℝ) 1))
    (hmeas : ∀ t ∈ Set.Icc (0 : ℝ) 1, AEMeasurable (fun w ↦ F t w) ν) :
    AEMeasurable (fun q : ℝ × α ↦ F q.1 q.2) ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod ν) := by
  let gridPt : ℕ → ℤ → ℝ := fun n k ↦ clampUnit ((k : ℝ) / (n + 1 : ℝ))
  have hgrid_mem : ∀ n k, gridPt n k ∈ Set.Icc (0 : ℝ) 1 := fun n k ↦ clampUnit_mem_Icc _
  let gmk : ℕ → ℤ → α → ℝ≥0∞ := fun n k ↦ (hmeas (gridPt n k) (hgrid_mem n k)).mk _
  have hgmk_meas : ∀ n k, Measurable (gmk n k) :=
    fun n k ↦ (hmeas (gridPt n k) (hgrid_mem n k)).measurable_mk
  have hgmk_ae : ∀ᵐ w ∂ν, ∀ (n : ℕ) (k : ℤ), F (gridPt n k) w = gmk n k w := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    exact (hmeas (gridPt n k) (hgrid_mem n k)).ae_eq_mk
  let idx : ℕ → ℝ → ℤ := fun n t ↦ ⌊(n + 1 : ℝ) * t⌋
  have hidx_meas : ∀ n, Measurable (idx n) := fun n ↦
    (Int.measurable_floor (R := ℝ)).comp (measurable_const.mul measurable_id)
  let fn : ℕ → ℝ × α → ℝ≥0∞ := fun n q ↦ gmk n (idx n q.1) q.2
  have hfn_meas : ∀ n, Measurable (fn n) := fun n S hS ↦ by
    have hpre : fn n ⁻¹' S = ⋃ k : ℤ, (idx n ⁻¹' {k}) ×ˢ (gmk n k ⁻¹' S) := by
      ext ⟨t, w⟩; simp only [fn, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨idx n t, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hidx_meas n (MeasurableSet.singleton k)).prod (hgmk_meas n k hS)
  have hgrid_tendsto : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ gridPt n (idx n t)) atTop (𝓝 t) := fun t ht ↦ by
    have hsqueeze : ∀ n : ℕ, t - 1 / (n + 1 : ℝ) ≤ gridPt n (idx n t) ∧
        gridPt n (idx n t) ≤ t := fun n ↦ by
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hfl_le : (idx n t : ℝ) ≤ (n + 1 : ℝ) * t := Int.floor_le _
      have hlt_fl : (n + 1 : ℝ) * t < (idx n t : ℝ) + 1 := Int.lt_floor_add_one _
      have h0 : 0 ≤ (idx n t : ℝ) := by
        dsimp only [idx]; exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hn.le ht.1)
      have hdiv_le_t : (idx n t : ℝ) / (n + 1 : ℝ) ≤ t := (div_le_iff₀ hn).mpr (by linarith)
      have hcl : gridPt n (idx n t) = (idx n t : ℝ) / (n + 1 : ℝ) :=
        clampUnit_eq_self ⟨div_nonneg h0 hn.le, hdiv_le_t.trans ht.2⟩
      rw [hcl]; refine ⟨?_, hdiv_le_t⟩
      rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']; linarith
    have hlow : Tendsto (fun n : ℕ ↦ t - 1 / (n + 1 : ℝ)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n ↦ (hsqueeze n).1) (fun n ↦ (hsqueeze n).2)
  let limFn : ℝ × α → ℝ≥0∞ := fun q ↦ limsup (fun n : ℕ ↦ fn n q) atTop
  refine ⟨limFn, .limsup hfn_meas, ?_⟩
  have hIoc_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ Set.Ioc_subset_Icc_self ht
  have hprod_ae : ∀ᵐ q : ℝ × α ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod ν),
      q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ (n : ℕ) (k : ℤ), F (gridPt n k) q.2 = gmk n k q.2 :=
    (QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (ν := ν)) hIoc_ae).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hgmk_ae)
  filter_upwards [hprod_ae] with ⟨t, w⟩ ⟨ht, hw⟩
  have htend : Tendsto (fun n : ℕ ↦ F (gridPt n (idx n t)) w) atTop (𝓝 (F t w)) :=
    ((hcont w).continuousWithinAt ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hgrid_tendsto t ht)
        (Filter.Eventually.of_forall fun n ↦ hgrid_mem n (idx n t)))
  dsimp only [limFn]
  rw [show (fun n : ℕ ↦ fn n (t, w)) = fun n : ℕ ↦ F (gridPt n (idx n t)) w from
    funext fun n ↦ (hw n (idx n t)).symm, htend.limsup_eq]

private lemma abs_density_sub_le_setIntegral_Ioc {m d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : Convex ℝ Θ)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Dp : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hp_deriv : ∀ w, ∀ θ ∈ Θ, HasFDerivWithinAt (fun θ' ↦ p θ' w) (Dp θ w) Θ θ)
    (hDp_cont : ∀ w, ContinuousOn (fun θ ↦ Dp θ w) Θ)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (w : EuclideanSpace ℝ (Fin d)) :
    |p θ₁ w - p θ₂ w| ≤
      (∫ t in Set.Ioc (0 : ℝ) 1, ‖Dp (θ₂ + t • (θ₁ - θ₂)) w‖) * ‖θ₁ - θ₂‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ θ₂ + t • (θ₁ - θ₂)
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) Θ := fun t ht ↦ hΘ.add_smul_sub_mem hθ₂ hθ₁ ht
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let g : ℝ → ℝ := fun t ↦ p (γ t) w
  let g' : ℝ → ℝ := fun t ↦ (Dp (γ t) w) (θ₁ - θ₂)
  have hg_deriv_within : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (g' t) (Set.Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hd0 : HasDerivAt (fun s : ℝ ↦ θ₂ + s • (θ₁ - θ₂)) ((1 : ℝ) • (θ₁ - θ₂)) t :=
      ((hasDerivAt_id t).smul_const (θ₁ - θ₂)).const_add θ₂
    rw [one_smul] at hd0
    exact (hp_deriv w (γ t) (hγ_maps ht)).comp_hasDerivWithinAt t hd0.hasDerivWithinAt hγ_maps
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hg_deriv_within t ht).continuousWithinAt
  have hg_deriv_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t :=
    fun t ht ↦ (hg_deriv_within t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hDp_γ_cont : ContinuousOn (fun t ↦ Dp (γ t) w) (Set.Icc (0 : ℝ) 1) :=
    (hDp_cont w).comp hγ_cont.continuousOn hγ_maps
  have hg'_int : IntervalIntegrable g' volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ (θ₁ - θ₂)).continuous.comp_continuousOn
      hDp_γ_cont).intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, g' t = p θ₁ w - p θ₂ w := by
    simpa [g, γ] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont
      hg_deriv_Ioo hg'_int
  have hnorm_int : IntervalIntegrable (fun t ↦ ‖Dp (γ t) w‖ * ‖θ₁ - θ₂‖) volume 0 1 :=
    ((continuous_norm.comp_continuousOn hDp_γ_cont).mul
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  calc |p θ₁ w - p θ₂ w|
      = ‖∫ t in (0 : ℝ)..1, g' t‖ := by rw [hftc, Real.norm_eq_abs]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖g' t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, ‖Dp (γ t) w‖ * ‖θ₁ - θ₂‖ :=
        intervalIntegral.integral_mono_on zero_le_one hg'_int.norm hnorm_int
          fun t _ ↦ ContinuousLinearMap.le_opNorm (Dp (γ t) w) (θ₁ - θ₂)
    _ = (∫ t in Set.Ioc (0 : ℝ) 1, ‖Dp (γ t) w‖) * ‖θ₁ - θ₂‖ := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const]

/-- **Wasserstein-1 Lipschitz bound for parametric disturbance density families** (within-set
Fréchet derivative form): if `Θ ⊆ ℝ^m` is convex, each `p θ` (`θ ∈ Θ`) is a probability density
on `ℝ^d` continuously differentiable within `Θ`, and `∫ ‖w‖ * (‖Dp θ w‖ + p θ w) dw ≤ CΘ` on `Θ`,
then `W_1(densityMeasure (p θ₁), densityMeasure (p θ₂)) ≤ ENNReal.ofReal (CΘ * ‖θ₁ - θ₂‖)`. -/
theorem wassersteinEDist_one_densityMeasure_le_of_hasFDerivWithinAt {m d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : Convex ℝ Θ)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Dp : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hp_nonneg : ∀ θ ∈ Θ, ∀ w, 0 ≤ p θ w) (hp_meas : ∀ θ ∈ Θ, Measurable (p θ))
    (hp_int_one : ∀ θ ∈ Θ, ∫ w, p θ w = 1)
    (hp_deriv : ∀ w, ∀ θ ∈ Θ, HasFDerivWithinAt (fun θ' ↦ p θ' w) (Dp θ w) Θ θ)
    (hDp_cont : ∀ w, ContinuousOn (fun θ ↦ Dp θ w) Θ) {CΘ : ℝ}
    (hCΘ_int : ∀ θ ∈ Θ, Integrable (fun w ↦ ‖w‖ * (‖Dp θ w‖ + p θ w)) volume)
    (hCΘ_le : ∀ θ ∈ Θ, ∫ w, ‖w‖ * (‖Dp θ w‖ + p θ w) ≤ CΘ)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    TauCeti.wassersteinEDist 1 (densityMeasure (p θ₁)) (densityMeasure (p θ₂)) ≤
      ENNReal.ofReal (CΘ * ‖θ₁ - θ₂‖) := by
  have hwp_int : ∀ θ ∈ Θ, Integrable (fun w ↦ ‖w‖ * p θ w) volume := fun θ hθ ↦
    (hCΘ_int θ hθ).mono' (measurable_norm.mul (hp_meas θ hθ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg w) (hp_nonneg θ hθ w))]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (norm_nonneg (Dp θ w))) (norm_nonneg w))
  have hwDp_int : ∀ θ ∈ Θ, Integrable (fun w ↦ ‖w‖ * ‖Dp θ w‖) volume := fun θ hθ ↦
    ((hCΘ_int θ hθ).sub (hwp_int θ hθ)).congr (Filter.Eventually.of_forall fun w ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have hwDp_le : ∀ θ ∈ Θ, ∫ w, ‖w‖ * ‖Dp θ w‖ ≤ CΘ := fun θ hθ ↦
    (integral_mono (hwDp_int θ hθ) (hCΘ_int θ hθ) fun w ↦
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hp_nonneg θ hθ w)) (norm_nonneg w)).trans
      (hCΘ_le θ hθ)
  have hCΘ_nonneg : 0 ≤ CΘ :=
    (integral_nonneg fun w ↦ mul_nonneg (norm_nonneg w) (norm_nonneg _)).trans (hwDp_le θ₁ hθ₁)
  have : IsProbabilityMeasure (densityMeasure (p θ₁)) :=
    isProbabilityMeasure_densityMeasure (hp_nonneg θ₁ hθ₁) (hp_int_one θ₁ hθ₁)
  have : IsProbabilityMeasure (densityMeasure (p θ₂)) :=
    isProbabilityMeasure_densityMeasure (hp_nonneg θ₂ hθ₂) (hp_int_one θ₂ hθ₂)
  have hmom₁ := hasFiniteMoment_one_densityMeasure (hp_nonneg θ₁ hθ₁) (hp_meas θ₁ hθ₁)
    (hp_int_one θ₁ hθ₁) (hwp_int θ₁ hθ₁)
  have hmom₂ := hasFiniteMoment_one_densityMeasure (hp_nonneg θ₂ hθ₂) (hp_meas θ₂ hθ₂)
    (hp_int_one θ₂ hθ₂) (hwp_int θ₂ hθ₂)
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ θ₂ + t • (θ₁ - θ₂)
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) Θ := fun t ht ↦ hΘ.add_smul_sub_mem hθ₂ hθ₁ ht
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun t w ↦ ENNReal.ofReal (‖w‖ * ‖Dp (γ t) w‖)
  have hF_prod_aem : AEMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) :=
    aemeasurable_uncurry_Ioc_of_continuousOn_of_aemeasurable
      (fun w ↦ ENNReal.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (continuous_norm.comp_continuousOn
          ((hDp_cont w).comp hγ_cont.continuousOn hγ_maps))))
      (fun t ht ↦ (hwDp_int (γ t) (hγ_maps ht)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have htonelli : ∫⁻ w, (∫⁻ t in Set.Ioc (0 : ℝ) 1, F t w) ∂volume ≤ ENNReal.ofReal CΘ := by
    rw [← MeasureTheory.lintegral_prod_symm _ hF_prod_aem,
      MeasureTheory.lintegral_prod _ hF_prod_aem]
    calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, (∫⁻ w, F t w ∂volume)
        ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal CΘ := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
          dsimp only [F]
          rw [← ofReal_integral_eq_lintegral_ofReal (hwDp_int (γ t) (hγ_maps ht'))
            (Filter.Eventually.of_forall fun w ↦ mul_nonneg (norm_nonneg w) (norm_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (hwDp_le (γ t) (hγ_maps ht'))
      _ = ENNReal.ofReal CΘ := by simp [Real.volume_Ioc]
  have hdiff_lint : ∫⁻ w, ENNReal.ofReal (‖w‖ * |p θ₁ w - p θ₂ w|) ∂volume ≤
      ENNReal.ofReal (CΘ * ‖θ₁ - θ₂‖) := by
    have hpt : ∀ w : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖w‖ * |p θ₁ w - p θ₂ w|) ≤
        (∫⁻ t in Set.Ioc (0 : ℝ) 1, F t w) * ENNReal.ofReal ‖θ₁ - θ₂‖ := fun w ↦ by
      have h1 := mul_le_mul_of_nonneg_left
        (abs_density_sub_le_setIntegral_Ioc hΘ hp_deriv hDp_cont hθ₁ hθ₂ w) (norm_nonneg w)
      have hint_Ioc : IntegrableOn (fun t ↦ ‖w‖ * ‖Dp (γ t) w‖) (Set.Ioc (0 : ℝ) 1) volume :=
        ((continuousOn_const.mul (continuous_norm.comp_continuousOn ((hDp_cont w).comp
          hγ_cont.continuousOn hγ_maps))).integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have hpull : ‖w‖ * ((∫ t in Set.Ioc (0 : ℝ) 1, ‖Dp (γ t) w‖) * ‖θ₁ - θ₂‖) =
          (∫ t in Set.Ioc (0 : ℝ) 1, ‖w‖ * ‖Dp (γ t) w‖) * ‖θ₁ - θ₂‖ := by
        rw [← mul_assoc, ← integral_const_mul]
      calc ENNReal.ofReal (‖w‖ * |p θ₁ w - p θ₂ w|)
          ≤ ENNReal.ofReal ((∫ t in Set.Ioc (0 : ℝ) 1, ‖w‖ * ‖Dp (γ t) w‖) * ‖θ₁ - θ₂‖) :=
            ENNReal.ofReal_le_ofReal (hpull ▸ h1)
        _ = ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, ‖w‖ * ‖Dp (γ t) w‖) *
              ENNReal.ofReal ‖θ₁ - θ₂‖ :=
            ENNReal.ofReal_mul (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg w) (norm_nonneg _))
        _ = (∫⁻ t in Set.Ioc (0 : ℝ) 1, F t w) * ENNReal.ofReal ‖θ₁ - θ₂‖ := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_Ioc
              (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg w) (norm_nonneg _))]
    calc ∫⁻ w, ENNReal.ofReal (‖w‖ * |p θ₁ w - p θ₂ w|) ∂volume
        ≤ ∫⁻ w, (∫⁻ t in Set.Ioc (0 : ℝ) 1, F t w) * ENNReal.ofReal ‖θ₁ - θ₂‖ ∂volume :=
          lintegral_mono hpt
      _ = (∫⁻ w, (∫⁻ t in Set.Ioc (0 : ℝ) 1, F t w) ∂volume) * ENNReal.ofReal ‖θ₁ - θ₂‖ :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal CΘ * ENNReal.ofReal ‖θ₁ - θ₂‖ := mul_le_mul_left htonelli _
      _ = ENNReal.ofReal (CΘ * ‖θ₁ - θ₂‖) := (ENNReal.ofReal_mul hCΘ_nonneg).symm
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hmom₁ hmom₂ 0]
  refine iSup₂_le fun k hk ↦ iSup_le fun hk0 ↦ ?_
  have hk_abs : ∀ w : EuclideanSpace ℝ (Fin d), |k w| ≤ ‖w‖ := fun w ↦ by
    simpa [hk0, Real.dist_eq, dist_zero_right] using hk.dist_le_mul w 0
  have hpk_int : ∀ θ ∈ Θ, Integrable (fun w ↦ p θ w * k w) volume := fun θ hθ ↦
    (hwp_int θ hθ).mono' ((hp_meas θ hθ).mul hk.continuous.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg θ hθ w), mul_comm]
        exact mul_le_mul_of_nonneg_right (hk_abs w) (hp_nonneg θ hθ w))
  rw [integral_densityMeasure (hp_nonneg θ₁ hθ₁) (hp_meas θ₁ hθ₁) k,
    integral_densityMeasure (hp_nonneg θ₂ hθ₂) (hp_meas θ₂ hθ₂) k,
    ← integral_sub (hpk_int θ₁ hθ₁) (hpk_int θ₂ hθ₂)]
  have hint_sub := (hpk_int θ₁ hθ₁).sub (hpk_int θ₂ hθ₂)
  calc ENNReal.ofReal (∫ w, (p θ₁ w * k w - p θ₂ w * k w) ∂volume)
      ≤ ENNReal.ofReal (∫ w, |p θ₁ w * k w - p θ₂ w * k w| ∂volume) :=
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans abs_integral_le_integral_abs)
    _ = ∫⁻ w, ENNReal.ofReal |p θ₁ w * k w - p θ₂ w * k w| ∂volume :=
        ofReal_integral_eq_lintegral_ofReal hint_sub.abs
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ ≤ ∫⁻ w, ENNReal.ofReal (‖w‖ * |p θ₁ w - p θ₂ w|) ∂volume :=
        lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (by
          rw [show p θ₁ w * k w - p θ₂ w * k w = k w * (p θ₁ w - p θ₂ w) by ring, abs_mul]
          exact mul_le_mul_of_nonneg_right (hk_abs w) (abs_nonneg _))
    _ ≤ ENNReal.ofReal (CΘ * ‖θ₁ - θ₂‖) := hdiff_lint

/-- **Wasserstein-1 Lipschitz bound for parametric disturbance density families** (`HasFDerivAt`
form): `W_1(densityMeasure (p θ₁), densityMeasure (p θ₂)) ≤ ENNReal.ofReal (CΘ * ‖θ₁ - θ₂‖)`. -/
theorem wassersteinEDist_one_densityMeasure_le {m d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : Convex ℝ Θ)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Dp : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    (hp_nonneg : ∀ θ ∈ Θ, ∀ w, 0 ≤ p θ w) (hp_meas : ∀ θ ∈ Θ, Measurable (p θ))
    (hp_int_one : ∀ θ ∈ Θ, ∫ w, p θ w = 1)
    (hp_deriv : ∀ w, ∀ θ ∈ Θ, HasFDerivAt (fun θ' ↦ p θ' w) (Dp θ w) θ)
    (hDp_cont : ∀ w, ContinuousOn (fun θ ↦ Dp θ w) Θ) {CΘ : ℝ}
    (hCΘ_int : ∀ θ ∈ Θ, Integrable (fun w ↦ ‖w‖ * (‖Dp θ w‖ + p θ w)) volume)
    (hCΘ_le : ∀ θ ∈ Θ, ∫ w, ‖w‖ * (‖Dp θ w‖ + p θ w) ≤ CΘ)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    TauCeti.wassersteinEDist 1 (densityMeasure (p θ₁)) (densityMeasure (p θ₂)) ≤
      ENNReal.ofReal (CΘ * ‖θ₁ - θ₂‖) :=
  wassersteinEDist_one_densityMeasure_le_of_hasFDerivWithinAt hΘ hp_nonneg hp_meas hp_int_one
    (fun w θ hθ ↦ (hp_deriv w θ hθ).hasFDerivWithinAt) hDp_cont hCΘ_int hCΘ_le hθ₁ hθ₂

/-- **Wasserstein-1 Lipschitz bound for parametric disturbance density families** (`HasGradientAt`
form) in terms of the Euclidean gradient `grad_p θ w : EuclideanSpace ℝ (Fin m)`. -/
theorem wassersteinEDist_one_densityMeasure_le_of_hasGradientAt {m d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : Convex ℝ Θ)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hp_nonneg : ∀ θ ∈ Θ, ∀ w, 0 ≤ p θ w) (hp_meas : ∀ θ ∈ Θ, Measurable (p θ))
    (hp_int_one : ∀ θ ∈ Θ, ∫ w, p θ w = 1)
    (hp_grad : ∀ w, ∀ θ ∈ Θ, HasGradientAt (fun θ' ↦ p θ' w) (grad_p θ w) θ)
    (hgrad_cont : ∀ w, ContinuousOn (fun θ ↦ grad_p θ w) Θ) {CΘ : ℝ}
    (hCΘ_int : ∀ θ ∈ Θ, Integrable (fun w ↦ ‖w‖ * (‖grad_p θ w‖ + p θ w)) volume)
    (hCΘ_le : ∀ θ ∈ Θ, ∫ w, ‖w‖ * (‖grad_p θ w‖ + p θ w) ≤ CΘ)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    TauCeti.wassersteinEDist 1 (densityMeasure (p θ₁)) (densityMeasure (p θ₂)) ≤
      ENNReal.ofReal (CΘ * ‖θ₁ - θ₂‖) := by
  let Dp : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    fun θ w ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (grad_p θ w)
  have hnorm : ∀ θ w, ‖Dp θ w‖ = ‖grad_p θ w‖ := fun θ w ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).norm_map (grad_p θ w)
  refine wassersteinEDist_one_densityMeasure_le hΘ hp_nonneg hp_meas hp_int_one
    (Dp := Dp) (fun w θ hθ ↦ (hp_grad w θ hθ).hasFDerivAt)
    (fun w ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).continuous.comp_continuousOn
      (hgrad_cont w))
    (fun θ hθ ↦ by simp_rw [hnorm]; exact hCΘ_int θ hθ)
    (fun θ hθ ↦ by simp_rw [hnorm]; exact hCΘ_le θ hθ) hθ₁ hθ₂

end ParametricDensity

/-! ### 4. Euclidean Convex Projection and Projected Additive Dynamics (Section 4.3) -/

section ProjectedAdditive

private lemma bddAbove_kernelFunDist_range_of_bdd {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] {f : X → ℝ} (T S : Kernel (X × U) X) [IsMarkovKernel T] [IsMarkovKernel S]
    (hf_meas : Measurable f) (hf_bdd : ∃ B : ℝ, ∀ x : X, |f x| ≤ B) :
    BddAbove (Set.range fun p : X × U ↦ |∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)|) := by
  obtain ⟨B, hB⟩ := hf_bdd
  refine ⟨max 0 (2 * B), forall_mem_range.2 fun p ↦ ?_⟩
  have hle (μ : Measure X) [IsProbabilityMeasure μ] : |∫ y, f y ∂μ| ≤ B :=
    abs_integral_le_integral_abs.trans ((integral_mono
      (Integrable.of_bound hf_meas.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hB y)).abs
      (integrable_const B) hB).trans (by simp))
  exact ((abs_sub _ _).trans (add_le_add (hle (T p)) (hle (S p)))).trans
    (by linarith [le_max_right (0 : ℝ) (2 * B)])

private lemma kernelFunDist_four_le {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {J : X → ℝ} (hJ_meas : Measurable J) (hJ_bdd : ∃ B : ℝ, ∀ x : X, |J x| ≤ B)
    (T₀ T₁ T₂ T₃ : Kernel (X × U) X) [IsMarkovKernel T₀] [IsMarkovKernel T₁]
    [IsMarkovKernel T₂] [IsMarkovKernel T₃] {c : ℝ}
    (h12 : kernelFunDist J T₁ T₂ ≤ c) (h23 : kernelFunDist J T₂ T₃ ≤ c) :
    kernelFunDist J T₀ T₃ ≤ kernelFunDist J T₀ T₁ + 2 * c := by
  have hb (A B : Kernel (X × U) X) [IsMarkovKernel A] [IsMarkovKernel B] :=
    bddAbove_kernelFunDist_range_of_bdd A B hJ_meas hJ_bdd
  linarith [kernelFunDist_triangle (hb T₀ T₂) (hb T₂ T₃),
    kernelFunDist_triangle (hb T₀ T₁) (hb T₁ T₂)]

/-- Metric projection `convexProjection K` onto a nonempty closed convex subset `K` of a real
Hilbert space is `1`-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_convexProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) :
    LipschitzWith 1 (convexProjection K) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let px := convexProjection K x
  let py := convexProjection K y
  have hin1 : ⟪x - px, py - px⟫_ℝ ≤ 0 :=
    convexProjection_inner_le_zero hKne hKcl hKconv x (convexProjection_mem hKne hKcl hKconv y)
  have hin2 : ⟪y - py, px - py⟫_ℝ ≤ 0 :=
    convexProjection_inner_le_zero hKne hKcl hKconv y (convexProjection_mem hKne hKcl hKconv x)
  have hneg : ⟪x - px, px - py⟫_ℝ = -⟪x - px, py - px⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  have hdecomp : px - py = (x - y) - (x - px) + (y - py) := by abel
  have hsq : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ := calc
    ‖px - py‖ ^ 2 = ⟪px - py, px - py⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪(x - y) - (x - px) + (y - py), px - py⟫_ℝ := by nth_rw 1 [hdecomp]
    _ = ⟪x - y, px - py⟫_ℝ - ⟪x - px, px - py⟫_ℝ + ⟪y - py, px - py⟫_ℝ := by
        rw [inner_add_left, inner_sub_left]
    _ ≤ ⟪x - y, px - py⟫_ℝ := by linarith
    _ ≤ ‖x - y‖ * ‖px - py‖ := real_inner_le_norm (x - y) (px - py)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  change ‖px - py‖ ≤ ‖x - y‖
  rcases eq_or_lt_of_le (norm_nonneg (px - py)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg (x - y)
  · exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- `convexProjection K` fixes every point of a nonempty closed convex set `K`. -/
@[simp]
theorem convexProjection_eq_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    {x : E} (hx : x ∈ K) : convexProjection K x = x :=
  (convexProjection_eq_iff_inner_le_zero hKne hKcl hKconv x x).mpr ⟨hx, fun _ _ ↦ by simp⟩

/-- Continuity of `convexProjection K` on a real Hilbert space. -/
theorem continuous_convexProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) :
    Continuous (convexProjection K) :=
  (lipschitzWith_one_convexProjection hKne hKcl hKconv).continuous

section SubtypeProjection

variable {d₁ : ℕ} {S : Set (EuclideanSpace ℝ (Fin d₁))}

/-- Subtype-valued Euclidean metric projection $\Pi_S : \mathbb{R}^{d_1} \to S$ onto a nonempty
closed convex subset $S \subseteq \mathbb{R}^{d_1}$. -/
def subtypeConvexProjection (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (z : EuclideanSpace ℝ (Fin d₁)) : S :=
  ⟨convexProjection S z, convexProjection_mem hSne hScl hSconv z⟩

/-- Definitional expansion of `subtypeConvexProjection`. -/
theorem subtypeConvexProjection_def (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S) :
    subtypeConvexProjection hSne hScl hSconv =
      fun z ↦ ⟨convexProjection S z, convexProjection_mem hSne hScl hSconv z⟩ := by
  funext z; rw [subtypeConvexProjection]

/-- Coercion of `subtypeConvexProjection` to the ambient Euclidean space is `convexProjection`. -/
@[simp]
theorem subtypeConvexProjection_coe (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (z : EuclideanSpace ℝ (Fin d₁)) :
    (subtypeConvexProjection hSne hScl hSconv z : EuclideanSpace ℝ (Fin d₁)) =
      convexProjection S z := by rw [subtypeConvexProjection_def]

/-- `subtypeConvexProjection` acts as the identity on elements of `S`. -/
@[simp]
theorem subtypeConvexProjection_self (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (x : S) : subtypeConvexProjection hSne hScl hSconv (x : EuclideanSpace ℝ (Fin d₁)) = x := by
  apply Subtype.ext; rw [subtypeConvexProjection_coe]
  exact convexProjection_eq_self hSne hScl hSconv x.2

/-- `subtypeConvexProjection` is `1`-Lipschitz with respect to the induced Euclidean metric. -/
theorem lipschitzWith_one_subtypeConvexProjection (hSne : S.Nonempty) (hScl : IsClosed S)
    (hSconv : Convex ℝ S) : LipschitzWith 1 (subtypeConvexProjection hSne hScl hSconv) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Subtype.dist_eq, subtypeConvexProjection_coe, subtypeConvexProjection_coe]
  exact (lipschitzWith_one_convexProjection hSne hScl hSconv).dist_le_mul x y

/-- Continuity of `subtypeConvexProjection`. -/
theorem continuous_subtypeConvexProjection (hSne : S.Nonempty) (hScl : IsClosed S)
    (hSconv : Convex ℝ S) : Continuous (subtypeConvexProjection hSne hScl hSconv) :=
  (lipschitzWith_one_subtypeConvexProjection hSne hScl hSconv).continuous

/-- Borel measurability of `subtypeConvexProjection`. -/
theorem measurable_subtypeConvexProjection (hSne : S.Nonempty) (hScl : IsClosed S)
    (hSconv : Convex ℝ S) : Measurable (subtypeConvexProjection hSne hScl hSconv) :=
  (continuous_subtypeConvexProjection hSne hScl hSconv).measurable

end SubtypeProjection

section ProjAdditiveDynamics

variable {d₁ : ℕ} {S₁ : Set (EuclideanSpace ℝ (Fin d₁))} {U : Type*}

/-- Euclidean convex-projected additive state-transition map `f(x, u, w) = Π_{S₁}(r(x, u) + w)`
on a nonempty closed convex state set `S₁ ⊆ EuclideanSpace ℝ (Fin d₁)`. -/
def projAdditiveMap (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    (r : S₁ × U → EuclideanSpace ℝ (Fin d₁)) (q : S₁ × U × EuclideanSpace ℝ (Fin d₁)) : S₁ :=
  subtypeConvexProjection hS₁ne hS₁cl hS₁conv (r (q.1, q.2.1) + q.2.2)

/-- Definitional expansion of `projAdditiveMap`. -/
theorem projAdditiveMap_def (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    (r : S₁ × U → EuclideanSpace ℝ (Fin d₁)) :
    projAdditiveMap hS₁ne hS₁cl hS₁conv r =
      fun q ↦ subtypeConvexProjection hS₁ne hS₁cl hS₁conv (r (q.1, q.2.1) + q.2.2) := by
  funext q; rw [projAdditiveMap]

/-- Pointwise evaluation of `projAdditiveMap`. -/
@[simp]
theorem projAdditiveMap_apply (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    (r : S₁ × U → EuclideanSpace ℝ (Fin d₁)) (x : S₁) (u : U) (w : EuclideanSpace ℝ (Fin d₁)) :
    projAdditiveMap hS₁ne hS₁cl hS₁conv r (x, u, w) =
      subtypeConvexProjection hS₁ne hS₁cl hS₁conv (r (x, u) + w) := by rw [projAdditiveMap_def]

/-- Joint measurability of `projAdditiveMap` when the drift `r` is measurable. -/
theorem measurable_projAdditiveMap [MeasurableSpace U]
    (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    {r : S₁ × U → EuclideanSpace ℝ (Fin d₁)} (hr : Measurable r) :
    Measurable (projAdditiveMap hS₁ne hS₁cl hS₁conv r) := by
  rw [projAdditiveMap_def]
  exact (measurable_subtypeConvexProjection hS₁ne hS₁cl hS₁conv).comp
    ((hr.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
      (measurable_snd.comp measurable_snd))

/-- Continuity of `projAdditiveMap` in `(x, u)` when `r` is continuous. -/
theorem continuous_projAdditiveMap_xu [TopologicalSpace U]
    (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    {r : S₁ × U → EuclideanSpace ℝ (Fin d₁)} (hr : Continuous r) (w : EuclideanSpace ℝ (Fin d₁)) :
    Continuous (fun p : S₁ × U ↦ projAdditiveMap hS₁ne hS₁cl hS₁conv r (p.1, p.2, w)) := by
  simp_rw [projAdditiveMap_apply, Prod.mk.eta]
  exact (continuous_subtypeConvexProjection hS₁ne hS₁cl hS₁conv).comp (hr.add continuous_const)

/-- `projAdditiveMap` inherits `Lrx`-Lipschitz continuity in `x` from `r`. -/
theorem lipschitzWith_projAdditiveMap_x (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁)
    (hS₁conv : Convex ℝ S₁) {r : S₁ × U → EuclideanSpace ℝ (Fin d₁)} {Lrx : ℝ≥0}
    (hr_lip_x : ∀ u : U, LipschitzWith Lrx (fun x : S₁ ↦ r (x, u)))
    (u : U) (w : EuclideanSpace ℝ (Fin d₁)) :
    LipschitzWith Lrx (fun x : S₁ ↦ projAdditiveMap hS₁ne hS₁cl hS₁conv r (x, u, w)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [projAdditiveMap_apply, projAdditiveMap_apply]
  have hproj := (lipschitzWith_one_subtypeConvexProjection hS₁ne hS₁cl hS₁conv).dist_le_mul
    (r (x, u) + w) (r (y, u) + w)
  rw [NNReal.coe_one, one_mul, dist_add_right] at hproj
  exact hproj.trans ((hr_lip_x u).dist_le_mul x y)

/-- `projAdditiveMap` inherits joint `Lrxu`-Lipschitz continuity in `(x, u)` from `r`. -/
theorem dist_projAdditiveMap_xu_le [PseudoMetricSpace U]
    (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    {r : S₁ × U → EuclideanSpace ℝ (Fin d₁)} {Lrxu : ℝ≥0}
    (hr_lip_xu : ∀ (x y : S₁) (u u' : U),
      dist (r (x, u)) (r (y, u')) ≤ (Lrxu : ℝ) * (dist x y + dist u u'))
    (w : EuclideanSpace ℝ (Fin d₁)) (x y : S₁) (u u' : U) :
    dist (projAdditiveMap hS₁ne hS₁cl hS₁conv r (x, u, w))
        (projAdditiveMap hS₁ne hS₁cl hS₁conv r (y, u', w)) ≤
      (Lrxu : ℝ) * (dist x y + dist u u') := by
  rw [projAdditiveMap_apply, projAdditiveMap_apply]
  have hproj := (lipschitzWith_one_subtypeConvexProjection hS₁ne hS₁cl hS₁conv).dist_le_mul
    (r (x, u) + w) (r (y, u') + w)
  rw [NNReal.coe_one, one_mul, dist_add_right] at hproj
  exact hproj.trans (hr_lip_xu x y u u')

/-- `projAdditiveMap` is always `1`-Lipschitz in the additive disturbance `w`. -/
theorem lipschitzWith_one_projAdditiveMap_w (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁)
    (hS₁conv : Convex ℝ S₁) (r : S₁ × U → EuclideanSpace ℝ (Fin d₁)) (x : S₁) (u : U) :
    LipschitzWith 1 (fun w ↦ projAdditiveMap hS₁ne hS₁cl hS₁conv r (x, u, w)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [projAdditiveMap_apply, projAdditiveMap_apply]
  simpa only [dist_add_left] using
    (lipschitzWith_one_subtypeConvexProjection hS₁ne hS₁cl hS₁conv).dist_le_mul
      (r (x, u) + w₁) (r (x, u) + w₂)

/-- Controlled transition kernel $\mathcal{T}_{r, \mu}$ for Euclidean convex-projected additive
dynamics $X_{t+1} = \Pi_{S_1}(r(X_t, U_t) + W_t)$ with disturbance measure $\mu$. -/
def projAdditiveKernel [MeasurableSpace U]
    (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    (r : S₁ × U → EuclideanSpace ℝ (Fin d₁)) (hr : Measurable r)
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) : Kernel (S₁ × U) S₁ :=
  disturbanceKernel (projAdditiveMap hS₁ne hS₁cl hS₁conv r)
    (measurable_projAdditiveMap hS₁ne hS₁cl hS₁conv hr) μ

/-- Definitional expansion of `projAdditiveKernel`. -/
theorem projAdditiveKernel_def [MeasurableSpace U] (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁)
    (hS₁conv : Convex ℝ S₁) (r : S₁ × U → EuclideanSpace ℝ (Fin d₁)) (hr : Measurable r)
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) :
    projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ =
      disturbanceKernel (projAdditiveMap hS₁ne hS₁cl hS₁conv r)
        (measurable_projAdditiveMap hS₁ne hS₁cl hS₁conv hr) μ := by rw [projAdditiveKernel]

/-- Pointwise evaluation of `projAdditiveKernel`. -/
@[simp]
theorem projAdditiveKernel_apply [MeasurableSpace U] (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁)
    (hS₁conv : Convex ℝ S₁) (r : S₁ × U → EuclideanSpace ℝ (Fin d₁)) (hr : Measurable r)
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) [SFinite μ] (p : S₁ × U) :
    projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ p =
      μ.map (fun w ↦ subtypeConvexProjection hS₁ne hS₁cl hS₁conv (r p + w)) := by
  rw [projAdditiveKernel_def, disturbanceKernel_apply]; simp_rw [projAdditiveMap_apply]

/-- `projAdditiveKernel` is a Markov kernel whenever `μ` is a probability measure. -/
instance instIsMarkovKernelProjAdditiveKernel [MeasurableSpace U] (hS₁ne : S₁.Nonempty)
    (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁) (r : S₁ × U → EuclideanSpace ℝ (Fin d₁))
    (hr : Measurable r) (μ : Measure (EuclideanSpace ℝ (Fin d₁))) [IsProbabilityMeasure μ] :
    IsMarkovKernel (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ) := by
  rw [projAdditiveKernel_def]; infer_instance

/-- Expectation identity for `projAdditiveKernel`. -/
theorem integral_projAdditiveKernel [MeasurableSpace U] (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁)
    (hS₁conv : Convex ℝ S₁) (r : S₁ × U → EuclideanSpace ℝ (Fin d₁)) (hr : Measurable r)
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) [SFinite μ] {v : S₁ → ℝ} (hv : Measurable v)
    (p : S₁ × U) :
    ∫ y, v y ∂(projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ p) =
      ∫ w, v (subtypeConvexProjection hS₁ne hS₁cl hS₁conv (r p + w)) ∂μ := by
  rw [projAdditiveKernel_def, integral_disturbanceKernel _ _ μ hv p]
  simp_rw [projAdditiveMap_apply]

/-- Weak continuity of `projAdditiveKernel` when `r` is continuous. -/
theorem projAdditiveKernel_weaklyContinuous [TopologicalSpace U] [MeasurableSpace U]
    [FirstCountableTopology U] (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    {r : S₁ × U → EuclideanSpace ℝ (Fin d₁)} (hr_meas : Measurable r) (hr_cont : Continuous r)
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) [IsFiniteMeasure μ] (v : S₁ →ᵇ ℝ) :
    Continuous
      (fun p : S₁ × U ↦ ∫ y, v y ∂(projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr_meas μ p)) := by
  rw [projAdditiveKernel_def]
  exact disturbanceKernel_weaklyContinuous (measurable_projAdditiveMap hS₁ne hS₁cl hS₁conv hr_meas)
    (continuous_projAdditiveMap_xu hS₁ne hS₁cl hS₁conv hr_cont) μ v

/-- Statewise Wasserstein-1 Lipschitz bound for `projAdditiveKernel`. -/
theorem wassersteinEDist_projAdditiveKernel_le [MeasurableSpace U] (hS₁ne : S₁.Nonempty)
    (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁) {r : S₁ × U → EuclideanSpace ℝ (Fin d₁)}
    (hr : Measurable r) {Lrx : ℝ≥0} (hr_lip_x : ∀ u : U, LipschitzWith Lrx (fun x : S₁ ↦ r (x, u)))
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) [IsProbabilityMeasure μ] (u : U) (x y : S₁) :
    TauCeti.wassersteinEDist 1 (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ (x, u))
        (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ (y, u)) ≤ (Lrx : ℝ≥0∞) * edist x y := by
  rw [projAdditiveKernel_def]
  exact wassersteinEDist_disturbanceKernel_le (measurable_projAdditiveMap hS₁ne hS₁cl hS₁conv hr)
    (lipschitzWith_projAdditiveMap_x hS₁ne hS₁cl hS₁conv hr_lip_x) μ u x y

/-- Joint Wasserstein-1 Lipschitz regularity of `projAdditiveKernel`. -/
theorem projAdditiveKernel_jointWassersteinLipschitz [PseudoMetricSpace U] [MeasurableSpace U]
    (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    {r : S₁ × U → EuclideanSpace ℝ (Fin d₁)} (hr : Measurable r) {Lrxu : ℝ≥0}
    (hr_lip_xu : ∀ (x y : S₁) (u u' : U),
      dist (r (x, u)) (r (y, u')) ≤ (Lrxu : ℝ) * (dist x y + dist u u'))
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) [IsProbabilityMeasure μ] :
    KernelJointWassersteinLipschitz (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ) Lrxu := by
  rw [projAdditiveKernel_def]
  exact disturbanceKernel_jointWassersteinLipschitz
    (measurable_projAdditiveMap hS₁ne hS₁cl hS₁conv hr)
    (dist_projAdditiveMap_xu_le hS₁ne hS₁cl hS₁conv hr_lip_xu) μ

/-- Uniform Wasserstein-1 nonexpansiveness `d_{W_1}(T_{r, μ}, T_{r, ν}) ≤ W_1(μ, ν)`. -/
theorem kernelWassersteinEDist_projAdditiveKernel_le [MeasurableSpace U] (hS₁ne : S₁.Nonempty)
    (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁) (r : S₁ × U → EuclideanSpace ℝ (Fin d₁))
    (hr : Measurable r) (μ ν : Measure (EuclideanSpace ℝ (Fin d₁)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kernelWassersteinEDist (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ)
        (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr ν) ≤ TauCeti.wassersteinEDist 1 μ ν := by
  rw [projAdditiveKernel_def, projAdditiveKernel_def]
  simpa only [ENNReal.coe_one, one_mul] using
    kernelWassersteinEDist_disturbanceKernel_le (measurable_projAdditiveMap hS₁ne hS₁cl hS₁conv hr)
      (lipschitzWith_one_projAdditiveMap_w hS₁ne hS₁cl hS₁conv r) μ ν

/-- Drift perturbation bound for `projAdditiveKernel` under a common probability measure `ν`. -/
theorem kernelFunDist_projAdditiveKernel_drift_le [MeasurableSpace U]
    (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    {r rHat : S₁ × U → EuclideanSpace ℝ (Fin d₁)} (hr : Measurable r) (hrHat : Measurable rHat)
    (herr_bdd : ∃ M : ℝ, ∀ p : S₁ × U, ‖rHat p - r p‖ ≤ M)
    (ν : Measure (EuclideanSpace ℝ (Fin d₁))) [IsProbabilityMeasure ν]
    {m : ℝ≥0} {J : S₁ → ℝ} (hJ_lip : LipschitzWith m J) (hJ_bdd : ∃ B : ℝ, ∀ x : S₁, |J x| ≤ B) :
    kernelFunDist J (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr ν)
        (projAdditiveKernel hS₁ne hS₁cl hS₁conv rHat hrHat ν) ≤
      (m : ℝ) * supNorm (fun p : S₁ × U ↦ ‖rHat p - r p‖) := by
  have hJ_meas : Measurable J := hJ_lip.continuous.measurable
  obtain ⟨B, hB⟩ := hJ_bdd
  have herr_abs : ∃ M : ℝ, ∀ p : S₁ × U, |‖rHat p - r p‖| ≤ M :=
    let ⟨M, hM⟩ := herr_bdd; ⟨M, fun p ↦ by simpa only [abs_norm] using hM p⟩
  let C : ℝ := (m : ℝ) * supNorm (fun p : S₁ × U ↦ ‖rHat p - r p‖)
  refine kernelFunDist_le (mul_nonneg (NNReal.coe_nonneg m) (supNorm_nonneg _)) fun p ↦ ?_
  rw [integral_projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr ν hJ_meas p,
    integral_projAdditiveKernel hS₁ne hS₁cl hS₁conv rHat hrHat ν hJ_meas p]
  let projS := subtypeConvexProjection hS₁ne hS₁cl hS₁conv
  have hp_meas : Measurable projS := measurable_subtypeConvexProjection hS₁ne hS₁cl hS₁conv
  have hp_lip : LipschitzWith 1 projS :=
    lipschitzWith_one_subtypeConvexProjection hS₁ne hS₁cl hS₁conv
  have hint (z : EuclideanSpace ℝ (Fin d₁)) : Integrable (fun w ↦ J (projS (z + w))) ν :=
    Integrable.of_bound
      (hJ_meas.comp (hp_meas.comp (measurable_const.add measurable_id))).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hB _)
  rw [← integral_sub (hint (r p)) (hint (rHat p))]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono ((hint (r p)).sub (hint (rHat p))).abs (integrable_const C) fun w ↦ ?_).trans
      (by simp [C]))
  have hstep : |J (projS (r p + w)) - J (projS (rHat p + w))| ≤ (m : ℝ) * ‖rHat p - r p‖ := calc
    |J (projS (r p + w)) - J (projS (rHat p + w))|
        = dist (J (projS (r p + w))) (J (projS (rHat p + w))) := (Real.dist_eq _ _).symm
    _ ≤ (m : ℝ) * dist (projS (r p + w)) (projS (rHat p + w)) := hJ_lip.dist_le_mul _ _
    _ ≤ (m : ℝ) * ((1 : ℝ) * dist (r p + w) (rHat p + w)) :=
        mul_le_mul_of_nonneg_left (hp_lip.dist_le_mul _ _) (NNReal.coe_nonneg m)
    _ = (m : ℝ) * ‖rHat p - r p‖ := by rw [one_mul, dist_add_right, dist_eq_norm, norm_sub_rev]
  exact hstep.trans (mul_le_mul_of_nonneg_left
    (by simpa only [abs_norm] using abs_le_supNorm_of_bdd herr_abs p) (NNReal.coe_nonneg m))

/-- Residual disturbance sequence $\hat{W}_i = r(\tilde{X}_i, \tilde{U}_i) + W_i -
\tilde{r}_n(\tilde{X}_i, \tilde{U}_i)$ formed from unprojected simulator observations and `rHat`. -/
def projResidualSample (r rHat : S₁ × U → EuclideanSpace ℝ (Fin d₁)) (Xtilde : ℕ → S₁)
    (Utilde : ℕ → U) (W : ℕ → EuclideanSpace ℝ (Fin d₁)) (i : ℕ) : EuclideanSpace ℝ (Fin d₁) :=
  r (Xtilde i, Utilde i) + W i - rHat (Xtilde i, Utilde i)

/-- Definitional expansion of `projResidualSample`. -/
theorem projResidualSample_def (r rHat : S₁ × U → EuclideanSpace ℝ (Fin d₁))
    (Xtilde : ℕ → S₁) (Utilde : ℕ → U) (W : ℕ → EuclideanSpace ℝ (Fin d₁)) :
    projResidualSample r rHat Xtilde Utilde W =
      fun i ↦ r (Xtilde i, Utilde i) + W i - rHat (Xtilde i, Utilde i) := by
  funext i; rw [projResidualSample]

/-- Pointwise evaluation of `projResidualSample`. -/
@[simp]
theorem projResidualSample_apply (r rHat : S₁ × U → EuclideanSpace ℝ (Fin d₁))
    (Xtilde : ℕ → S₁) (Utilde : ℕ → U) (W : ℕ → EuclideanSpace ℝ (Fin d₁)) (i : ℕ) :
    projResidualSample r rHat Xtilde Utilde W i =
      r (Xtilde i, Utilde i) + W i - rHat (Xtilde i, Utilde i) := by rw [projResidualSample_def]

/-- Pointwise norm error between the residual sample $\hat{W}_i$ and true noise $W_i$. -/
theorem norm_projResidualSample_sub_eq (r rHat : S₁ × U → EuclideanSpace ℝ (Fin d₁))
    (Xtilde : ℕ → S₁) (Utilde : ℕ → U) (W : ℕ → EuclideanSpace ℝ (Fin d₁)) (i : ℕ) :
    ‖projResidualSample r rHat Xtilde Utilde W i - W i‖ =
      ‖rHat (Xtilde i, Utilde i) - r (Xtilde i, Utilde i)‖ := by
  rw [projResidualSample_apply, norm_sub_rev]
  exact congrArg norm (by abel)

/-- Empirical-residual perturbation bound for `projAdditiveKernel` under fixed drift `rHat`. -/
theorem kernelFunDist_projAdditiveKernel_residual_le [MeasurableSpace U]
    (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    {r rHat : S₁ × U → EuclideanSpace ℝ (Fin d₁)} (hrHat : Measurable rHat)
    (herr_bdd : ∃ M : ℝ, ∀ p : S₁ × U, ‖rHat p - r p‖ ≤ M)
    (Xtilde : ℕ → S₁) (Utilde : ℕ → U) (W : ℕ → EuclideanSpace ℝ (Fin d₁)) (n : ℕ)
    {m : ℝ≥0} {J : S₁ → ℝ} (hJ_lip : LipschitzWith m J) :
    kernelFunDist J
        (projAdditiveKernel hS₁ne hS₁cl hS₁conv rHat hrHat
          (TauCeti.Probability.empiricalMeasure W n : Measure (EuclideanSpace ℝ (Fin d₁))))
        (projAdditiveKernel hS₁ne hS₁cl hS₁conv rHat hrHat
          (TauCeti.Probability.empiricalMeasure (projResidualSample r rHat Xtilde Utilde W) n :
            Measure (EuclideanSpace ℝ (Fin d₁)))) ≤
      (m : ℝ) * supNorm (fun p : S₁ × U ↦ ‖rHat p - r p‖) := by
  have hJ_meas : Measurable J := hJ_lip.continuous.measurable
  have herr_abs : ∃ M : ℝ, ∀ p : S₁ × U, |‖rHat p - r p‖| ≤ M :=
    let ⟨M, hM⟩ := herr_bdd; ⟨M, fun p ↦ by simpa only [abs_norm] using hM p⟩
  let C : ℝ := (m : ℝ) * supNorm (fun p : S₁ × U ↦ ‖rHat p - r p‖)
  refine kernelFunDist_le (mul_nonneg (NNReal.coe_nonneg m) (supNorm_nonneg _)) fun p ↦ ?_
  have hsm : StronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin d₁) ↦
        J (subtypeConvexProjection hS₁ne hS₁cl hS₁conv (rHat p + w))) :=
    (hJ_meas.comp ((measurable_subtypeConvexProjection hS₁ne hS₁cl hS₁conv).comp
      (measurable_const.add measurable_id))).stronglyMeasurable
  rw [integral_projAdditiveKernel hS₁ne hS₁cl hS₁conv rHat hrHat
      (TauCeti.Probability.empiricalMeasure W n : Measure (EuclideanSpace ℝ (Fin d₁))) hJ_meas p,
    integral_projAdditiveKernel hS₁ne hS₁cl hS₁conv rHat hrHat
      (TauCeti.Probability.empiricalMeasure (projResidualSample r rHat Xtilde Utilde W) n :
        Measure (EuclideanSpace ℝ (Fin d₁))) hJ_meas p,
    TauCeti.Probability.integral_empiricalMeasure hsm,
    TauCeti.Probability.integral_empiricalMeasure hsm,
    Nat.cast_add, Nat.cast_one, smul_eq_mul, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  let projS := subtypeConvexProjection hS₁ne hS₁cl hS₁conv
  have hp_lip : LipschitzWith 1 projS :=
    lipschitzWith_one_subtypeConvexProjection hS₁ne hS₁cl hS₁conv
  let Wh := projResidualSample r rHat Xtilde Utilde W
  have hterm (i : ℕ) : |J (projS (rHat p + W i)) - J (projS (rHat p + Wh i))| ≤ C := by
    have hstep : |J (projS (rHat p + W i)) - J (projS (rHat p + Wh i))| ≤
        (m : ℝ) * ‖rHat (Xtilde i, Utilde i) - r (Xtilde i, Utilde i)‖ := calc
      |J (projS (rHat p + W i)) - J (projS (rHat p + Wh i))|
          = dist (J (projS (rHat p + W i))) (J (projS (rHat p + Wh i))) := (Real.dist_eq _ _).symm
      _ ≤ (m : ℝ) * dist (projS (rHat p + W i)) (projS (rHat p + Wh i)) := hJ_lip.dist_le_mul _ _
      _ ≤ (m : ℝ) * ((1 : ℝ) * dist (rHat p + W i) (rHat p + Wh i)) :=
          mul_le_mul_of_nonneg_left (hp_lip.dist_le_mul _ _) (NNReal.coe_nonneg m)
      _ = (m : ℝ) * ‖rHat (Xtilde i, Utilde i) - r (Xtilde i, Utilde i)‖ := by
          rw [one_mul, dist_add_left, dist_eq_norm, norm_sub_rev, norm_projResidualSample_sub_eq]
    exact hstep.trans (mul_le_mul_of_nonneg_left
      (by simpa only [abs_norm] using abs_le_supNorm_of_bdd herr_abs (Xtilde i, Utilde i))
      (NNReal.coe_nonneg m))
  calc ((n : ℝ) + 1)⁻¹ * |∑ i ∈ Finset.range (n + 1),
        (J (projS (rHat p + W i)) - J (projS (rHat p + Wh i)))|
      ≤ ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1),
          |J (projS (rHat p + W i)) - J (projS (rHat p + Wh i))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ _i ∈ Finset.range (n + 1), C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hn_pos.le)
    _ = C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          inv_mul_cancel_left₀ hn_pos.ne']

/-- **Three-term residual discrepancy bound** for projected additive dynamics:
`d_J(T_{r, μ}, T_{rHat, μ̃_n}) ≤ d_J(T_{r, μ}, T_{r, μ_n}) + 2 * m * ‖rHat - r‖_∞`. -/
theorem kernelFunDist_projAdditive_le_three_terms [MeasurableSpace U]
    (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
    {r rHat : S₁ × U → EuclideanSpace ℝ (Fin d₁)} (hr : Measurable r) (hrHat : Measurable rHat)
    (herr_bdd : ∃ M : ℝ, ∀ p : S₁ × U, ‖rHat p - r p‖ ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) [IsProbabilityMeasure μ]
    (Xtilde : ℕ → S₁) (Utilde : ℕ → U) (W : ℕ → EuclideanSpace ℝ (Fin d₁)) (n : ℕ)
    {m : ℝ≥0} {J : S₁ → ℝ} (hJ_lip : LipschitzWith m J) (hJ_bdd : ∃ B : ℝ, ∀ x : S₁, |J x| ≤ B) :
    kernelFunDist J (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ)
        (projAdditiveKernel hS₁ne hS₁cl hS₁conv rHat hrHat
          (TauCeti.Probability.empiricalMeasure (projResidualSample r rHat Xtilde Utilde W) n :
            Measure (EuclideanSpace ℝ (Fin d₁)))) ≤
      kernelFunDist J (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ)
          (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr
            (TauCeti.Probability.empiricalMeasure W n : Measure (EuclideanSpace ℝ (Fin d₁)))) +
        2 * (m : ℝ) * supNorm (fun p : S₁ × U ↦ ‖rHat p - r p‖) := by
  have hII := kernelFunDist_projAdditiveKernel_drift_le hS₁ne hS₁cl hS₁conv hr hrHat herr_bdd
    (TauCeti.Probability.empiricalMeasure W n : Measure (EuclideanSpace ℝ (Fin d₁))) hJ_lip hJ_bdd
  have hIII := kernelFunDist_projAdditiveKernel_residual_le hS₁ne hS₁cl hS₁conv hrHat herr_bdd
    Xtilde Utilde W n hJ_lip
  exact (kernelFunDist_four_le hJ_lip.continuous.measurable hJ_bdd
    (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ)
    (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr
      (TauCeti.Probability.empiricalMeasure W n : Measure (EuclideanSpace ℝ (Fin d₁))))
    (projAdditiveKernel hS₁ne hS₁cl hS₁conv rHat hrHat
      (TauCeti.Probability.empiricalMeasure W n : Measure (EuclideanSpace ℝ (Fin d₁))))
    (projAdditiveKernel hS₁ne hS₁cl hS₁conv rHat hrHat
      (TauCeti.Probability.empiricalMeasure (projResidualSample r rHat Xtilde Utilde W) n :
        Measure (EuclideanSpace ℝ (Fin d₁)))) hII hIII).trans_eq (by ring)

/-- Compact-domain specialization of `kernelFunDist_projAdditive_le_three_terms` for compact convex
`S₁`, compact Borel action space `U`, and continuous `r, rHat`. -/
theorem kernelFunDist_projAdditive_le_three_terms_of_isCompact [TopologicalSpace U]
    [CompactSpace U] [MeasurableSpace U] [OpensMeasurableSpace (S₁ × U)]
    (hS₁ne : S₁.Nonempty) (hS₁comp : IsCompact S₁) (hS₁conv : Convex ℝ S₁)
    {r rHat : S₁ × U → EuclideanSpace ℝ (Fin d₁)} (hr_cont : Continuous r)
    (hrHat_cont : Continuous rHat) (μ : Measure (EuclideanSpace ℝ (Fin d₁)))
    [IsProbabilityMeasure μ]
    (Xtilde : ℕ → S₁) (Utilde : ℕ → U) (W : ℕ → EuclideanSpace ℝ (Fin d₁)) (n : ℕ)
    {m : ℝ≥0} {J : S₁ → ℝ} (hJ_lip : LipschitzWith m J) :
    kernelFunDist J (projAdditiveKernel hS₁ne hS₁comp.isClosed hS₁conv r hr_cont.measurable μ)
        (projAdditiveKernel hS₁ne hS₁comp.isClosed hS₁conv rHat hrHat_cont.measurable
          (TauCeti.Probability.empiricalMeasure (projResidualSample r rHat Xtilde Utilde W) n :
            Measure (EuclideanSpace ℝ (Fin d₁)))) ≤
      kernelFunDist J (projAdditiveKernel hS₁ne hS₁comp.isClosed hS₁conv r hr_cont.measurable μ)
          (projAdditiveKernel hS₁ne hS₁comp.isClosed hS₁conv r hr_cont.measurable
            (TauCeti.Probability.empiricalMeasure W n : Measure (EuclideanSpace ℝ (Fin d₁)))) +
        2 * (m : ℝ) * supNorm (fun p : S₁ × U ↦ ‖rHat p - r p‖) := by
  have : CompactSpace S₁ := isCompact_iff_compactSpace.mp hS₁comp
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hrHat_cont.sub hr_cont).continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hJ_lip.continuous.continuousOn
  exact kernelFunDist_projAdditive_le_three_terms hS₁ne hS₁comp.isClosed hS₁conv
    hr_cont.measurable hrHat_cont.measurable ⟨M, fun p ↦ hM p (Set.mem_univ p)⟩ μ Xtilde Utilde W n
    hJ_lip ⟨B, fun x ↦ by simpa only [Real.norm_eq_abs] using hB x (Set.mem_univ x)⟩

end ProjAdditiveDynamics

end ProjectedAdditive

end Papers.arxiv_2410_14116
