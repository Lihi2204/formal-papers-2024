module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niclas Göring, Florian Hess, Manuel
   Brenner, Zahra Monfared, Daniel Durstewitz, "Out-of-Domain Generalization in Dynamical
   Systems Reconstruction", arXiv:2402.18377 (v1), https://arxiv.org/abs/2402.18377v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.TrajectoryEquiv
public import PaperLib.Dynamics.Topological.FlowMixing
public import PaperLib.MeasureTheory.OptimalTransport.SphericalSlicedWasserstein
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Foundations for Out-of-Domain Generalization in Dynamical Systems Reconstruction

This module formalizes the dynamical systems, ergodic-theoretic, topological, and statistical
learning definitions from Sections 2–3 and Appendices B and D of Göring, Hess, Brenner,
Monfared, and Durstewitz (*Out-of-Domain Generalization in Dynamical Systems Reconstruction*,
`arXiv:2402.18377v1`).

## Main declarations

- **Occupation measures and sliced Wasserstein-1 distance** (`occupationMeasure`,
  `slicedWassersteinOne`): time-averaged trajectory occupation measures $\mu_{\bm{x}_0, T}^{\Phi}$
  on Euclidean state spaces, probability-measure verification, integral and indicator evaluations,
  pointwise Cramér–Wold separation (`slicedWassersteinOne_occupationMeasure_eq_zero_iff`),
  mean-difference lower bounds (`mul_le_slicedWassersteinOne_of_subset`), and continuity of
  $\bm{x} \mapsto \mathrm{SW}_1(\mu_{\bm{x}, T}^{\Phi_1}, \mu_{\bm{x}, T}^{\Phi_2})$.
- **Attractors and multistable state-space decompositions** (`IsAttractor`,
  `IsMultistableDecomposition`): closed invariant attractors with open forward-invariant basins,
  minimality, and finite basin decompositions up to Lebesgue-null separatrices.
- **OODG generalization errors** (`statisticalError`, `singularValuesAt`, `lyapunovExponent`,
  `topologicalAgreeIndicator`, `topologicalError`): statistical sliced-Wasserstein error
  $\mathcal{E}_{\mathrm{stat}}^U(\Phi_R)$ and Lyapunov-spectrum / Hausdorff-distance topological
  error $\mathcal{E}_{\mathrm{top}}^U(\Phi_R)$.
- **Learnability and model architectures** (`IsStrictlyLearnableStat`,
  `IsStrictlyLearnableStatAllHorizons`, `IsStrictlyLearnableTop`, `learnabilityDistribution`,
  `IsPhysicalMeasure`, `IsTopologicallyEquivalent`, `paramFunctionMap`, `shPlrnnStep`,
  `reservoirStep`, `reservoirReadout`, `trajectoryMseLoss`).

## Source correspondence

- Section 2.1, 2.3, 2.4: `occupationMeasure`, `IsAttractor`.
- Section 3.1, 3.2, 3.3: `IsMultistableDecomposition`, `slicedWassersteinOne`,
  `statisticalError`, `lyapunovExponent`, `topologicalAgreeIndicator`, `topologicalError`,
  `IsStrictlyLearnableStat`, `IsStrictlyLearnableStatAllHorizons`, `IsStrictlyLearnableTop`,
  `learnabilityDistribution`.
- Appendix B.1, D.2, & D.6: `IsPhysicalMeasure`, `IsTopologicallyEquivalent`,
  `paramFunctionMap`, `shPlrnnStep`, `reservoirStep`, `reservoirReadout`, `trajectoryMseLoss`.

## Formalization Notes

None in this foundational definitions module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2402_18377

section OccupationAndSlicedWasserstein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Time-averaged occupation measure $\mu_{\bm{x}_0, T}^{\varphi}$ of a continuous flow $\varphi$
starting from $\bm{x}_0 \in E$ over $[0, T]$, defined as the pushforward of normalized Lebesgue
measure on $[0, T]$ along $s \mapsto \varphi(s, \bm{x}_0)$. -/
def occupationMeasure (φ : Flow ℝ E) (x₀ : E) (T : ℝ) : Measure E :=
  Measure.map (fun s : ℝ ↦ φ s x₀) ((ENNReal.ofReal T)⁻¹ • volume.restrict (Icc 0 T))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional equality for `occupationMeasure`. -/
lemma occupationMeasure_def (φ : Flow ℝ E) (x₀ : E) (T : ℝ) :
    occupationMeasure φ x₀ T =
      Measure.map (fun s : ℝ ↦ φ s x₀) ((ENNReal.ofReal T)⁻¹ • volume.restrict (Icc 0 T)) :=
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_flow_orbit (φ : Flow ℝ E) (x₀ : E) :
    Continuous (fun s : ℝ ↦ φ s x₀) :=
  φ.continuous continuous_id continuous_const

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For every positive horizon $T > 0$, `occupationMeasure φ x₀ T` is a probability measure. -/
theorem isProbabilityMeasure_occupationMeasure (φ : Flow ℝ E) (x₀ : E) {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (occupationMeasure φ x₀ T) := by
  have hT_ne_zero : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT).ne'
  have hT_ne_top : ENNReal.ofReal T ≠ ∞ := ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure ((ENNReal.ofReal T)⁻¹ • volume.restrict (Icc (0 : ℝ) T)) := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    exact ENNReal.inv_mul_cancel hT_ne_zero hT_ne_top
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_flow_orbit φ x₀).measurable.aemeasurable).2 hprob

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Occupation measure agrees when two flows agree along the trajectory on $[0, T]$. -/
theorem occupationMeasure_congr_of_eqOn {φ₁ φ₂ : Flow ℝ E} {x₀ : E} {T : ℝ}
    (heq : ∀ s ∈ Icc 0 T, φ₁ s x₀ = φ₂ s x₀) :
    occupationMeasure φ₁ x₀ T = occupationMeasure φ₂ x₀ T := by
  rw [occupationMeasure_def, occupationMeasure_def]
  refine Measure.map_congr ?_
  change ∀ᵐ s ∂((ENNReal.ofReal T)⁻¹ • volume.restrict (Icc 0 T)), φ₁ s x₀ = φ₂ s x₀
  rw [ae_iff, smul_apply, smul_eq_mul]
  exact mul_eq_zero_of_right _ (ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall heq)))

omit [InnerProductSpace ℝ E] in
/-- Integration of any continuous function $f : E \to F$ against `occupationMeasure φ x₀ T` equals
the normalized interval integral $T^{-1} \int_0^T f(\varphi(s, \bm{x}_0)) \, ds$. -/
theorem integral_occupationMeasure_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] (φ : Flow ℝ E) (x₀ : E) {T : ℝ} (hT : 0 < T) {f : E → F}
    (hf : Continuous f) :
    ∫ y, f y ∂occupationMeasure φ x₀ T = T⁻¹ • ∫ s in (0 : ℝ)..T, f (φ s x₀) := by
  have hcont_orb := continuous_flow_orbit φ x₀
  rw [occupationMeasure_def,
    integral_map hcont_orb.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le]
  congr 1
  rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]

omit [InnerProductSpace ℝ E] in
/-- Evaluation of `occupationMeasure φ x₀ T` on any measurable set $B \subseteq E$ equals the
time-averaged indicator integral $T^{-1} \int_0^T \mathbbm{1}_B(\varphi(s, \bm{x}_0)) \, ds$. -/
theorem occupationMeasure_real_eq_integral_indicator (φ : Flow ℝ E) (x₀ : E) {T : ℝ} (hT : 0 < T)
    {B : Set E} (hB : MeasurableSet B) :
    (occupationMeasure φ x₀ T).real B =
      T⁻¹ * ∫ s in (0 : ℝ)..T, B.indicator (fun _ ↦ (1 : ℝ)) (φ s x₀) := by
  have hcont_orb := continuous_flow_orbit φ x₀
  have hmeas_ind : AEStronglyMeasurable (B.indicator fun _ ↦ (1 : ℝ))
      (Measure.map (fun s : ℝ ↦ φ s x₀) ((ENNReal.ofReal T)⁻¹ • volume.restrict (Icc 0 T))) :=
    (measurable_const.indicator hB).aestronglyMeasurable
  rw [← integral_indicator_one hB, occupationMeasure_def]
  change ∫ x, B.indicator (fun _ ↦ (1 : ℝ)) x ∂Measure.map (fun s : ℝ ↦ φ s x₀)
      ((ENNReal.ofReal T)⁻¹ • volume.restrict (Icc 0 T)) =
    T⁻¹ * ∫ s in (0 : ℝ)..T, B.indicator (fun _ ↦ (1 : ℝ)) (φ s x₀)
  rw [integral_map hcont_orb.measurable.aemeasurable hmeas_ind,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Support of `occupationMeasure φ x₀ T` is contained in the compact trajectory image
`(fun s ↦ φ s x₀) '' Icc 0 T`. -/
theorem occupationMeasure_compl_image_eq_zero (φ : Flow ℝ E) (x₀ : E) (T : ℝ) :
    occupationMeasure φ x₀ T (((fun s : ℝ ↦ φ s x₀) '' Icc 0 T)ᶜ) = 0 := by
  have himg_meas : MeasurableSet ((fun s : ℝ ↦ φ s x₀) '' Icc 0 T) :=
    (isCompact_Icc.image (continuous_flow_orbit φ x₀)).isClosed.measurableSet
  rw [occupationMeasure_def,
    Measure.map_apply (continuous_flow_orbit φ x₀).measurable himg_meas.compl]
  have hpre : (fun s : ℝ ↦ φ s x₀) ⁻¹' ((fun s : ℝ ↦ φ s x₀) '' Icc 0 T)ᶜ ⊆ (Icc 0 T)ᶜ :=
    fun s hs hmem ↦ hs ⟨s, hmem, rfl⟩
  refine measure_mono_null hpre ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self,
    measure_empty, mul_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Uniform $L^\infty$ closeness of two trajectories on $[0, T]$ bounds their ambient
$1$-Wasserstein distance. -/
theorem wassersteinEDist_occupationMeasure_le_of_forall_dist_le [SecondCountableTopology E]
    {φ₁ φ₂ : Flow ℝ E} {x y : E} {T C : ℝ} (hT : 0 < T)
    (hdist : ∀ s ∈ Icc 0 T, dist (φ₁ s x) (φ₂ s y) ≤ C) :
    TauCeti.wassersteinEDist 1 (occupationMeasure φ₁ x T) (occupationMeasure φ₂ y T) ≤
      ENNReal.ofReal C := by
  let τ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Icc 0 T)
  have hτ_prob : IsProbabilityMeasure τ := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top
  let γ : ℝ → E × E := fun s ↦ (φ₁ s x, φ₂ s y)
  have hγ_cont : Continuous γ :=
    (continuous_flow_orbit φ₁ x).prodMk (continuous_flow_orbit φ₂ y)
  let π : Measure (E × E) := τ.map γ
  have hπ : TauCeti.IsCoupling π (occupationMeasure φ₁ x T) (occupationMeasure φ₂ y T) := by
    refine ⟨?_, ?_⟩
    · simp only [π, Measure.fst]
      rw [Measure.map_map measurable_fst hγ_cont.measurable]
      rfl
    · simp only [π, Measure.snd]
      rw [Measure.map_map measurable_snd hγ_cont.measurable]
      rfl
  refine (TauCeti.wassersteinEDist_le hπ 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm]
  · rw [lintegral_map (by fun_prop) hγ_cont.measurable]
    calc ∫⁻ s, ‖edist (φ₁ s x) (φ₂ s y)‖ₑ ∂τ
        = ∫⁻ s, edist (φ₁ s x) (φ₂ s y) ∂τ := by
          refine lintegral_congr fun s ↦ ?_
          rw [eNorm_eq_self]
      _ ≤ ∫⁻ _, ENNReal.ofReal C ∂τ := by
          refine lintegral_mono_ae ?_
          change ∀ᵐ s ∂((ENNReal.ofReal T)⁻¹ • volume.restrict (Icc 0 T)),
            edist (φ₁ s x) (φ₂ s y) ≤ ENNReal.ofReal C
          rw [ae_iff, smul_apply, smul_eq_mul]
          refine mul_eq_zero_of_right _ (ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mpr
            (Eventually.of_forall fun s hs ↦ ?_)))
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (hdist s hs)
      _ = ENNReal.ofReal C := by simp
  · exact continuous_edist.aestronglyMeasurable

/-- Uniform-sphere sliced $1$-Wasserstein distance $\mathrm{SW}_1(\mu, \nu)$ on Euclidean space
$E$, defined as the real value of `MeasureTheory.sphericalSlicedWassersteinEDist 1 μ ν`. -/
def slicedWassersteinOne (μ ν : Measure E) : ℝ :=
  (MeasureTheory.sphericalSlicedWassersteinEDist 1 μ ν).toReal

/-- Definitional equality for `slicedWassersteinOne`. -/
lemma slicedWassersteinOne_def (μ ν : Measure E) :
    slicedWassersteinOne μ ν = (MeasureTheory.sphericalSlicedWassersteinEDist 1 μ ν).toReal :=
  rfl

/-- Nonnegativity of `slicedWassersteinOne`. -/
theorem slicedWassersteinOne_nonneg (μ ν : Measure E) : 0 ≤ slicedWassersteinOne μ ν :=
  ENNReal.toReal_nonneg

/-- `slicedWassersteinOne` vanishes on the diagonal. -/
@[simp, grind =]
theorem slicedWassersteinOne_self (μ : Measure E) : slicedWassersteinOne μ μ = 0 := by
  simp [slicedWassersteinOne_def]

/-- Symmetry of `slicedWassersteinOne`. -/
theorem slicedWassersteinOne_comm (μ ν : Measure E) :
    slicedWassersteinOne μ ν = slicedWassersteinOne ν μ := by
  rw [slicedWassersteinOne_def, slicedWassersteinOne_def,
    MeasureTheory.sphericalSlicedWassersteinEDist_comm]

private lemma wassersteinEDist_one_le_two_mul_of_closedBall
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {μ ν : Measure F} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {R : ℝ}
    (hμ : μ (closedBall 0 R)ᶜ = 0) (hν : ν (closedBall 0 R)ᶜ = 0) :
    TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (2 * R) := by
  let π : Measure (F × F) := μ.prod ν
  have hπ : TauCeti.IsCoupling π μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
  refine (TauCeti.wassersteinEDist_le hπ 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm]
  · have hprod : ∀ᵐ z ∂π, ‖edist z.1 z.2‖ₑ ≤ ENNReal.ofReal (2 * R) := by
      rw [ae_iff]
      have hsub : {z : F × F | ¬ ‖edist z.1 z.2‖ₑ ≤ ENNReal.ofReal (2 * R)} ⊆
          ((closedBall (0 : F) R)ᶜ ×ˢ univ) ∪ (univ ×ˢ (closedBall (0 : F) R)ᶜ) := by
        rintro ⟨x, y⟩ hxy
        by_cases hx : x ∈ closedBall (0 : F) R
        · refine Or.inr ⟨mem_univ x, fun hy ↦ hxy ?_⟩
          rw [eNorm_eq_self, edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          calc dist x y ≤ dist x 0 + dist y 0 := dist_triangle_right x y 0
            _ ≤ R + R := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)
            _ = 2 * R := by ring
        · exact Or.inl ⟨hx, mem_univ y⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, hμ, zero_mul]
      · rw [Measure.prod_prod, hν, mul_zero]
    calc ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂π
        ≤ ∫⁻ _, ENNReal.ofReal (2 * R) ∂π := lintegral_mono_ae hprod
      _ = ENNReal.ofReal (2 * R) := by simp
  · exact continuous_edist.aestronglyMeasurable

/-- For probability measures supported on a bounded set, `sphericalSlicedWassersteinEDist 1 μ ν`
is finite. -/
theorem sphericalSlicedWassersteinEDist_one_ne_top_of_bounded [Nontrivial E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (hμ : μ (closedBall 0 R)ᶜ = 0) (hν : ν (closedBall 0 R)ᶜ = 0) :
    MeasureTheory.sphericalSlicedWassersteinEDist 1 μ ν ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((MeasureTheory.sphericalSlicedWassersteinEDist_le_wassersteinEDist 1 μ ν).trans
      (wassersteinEDist_one_le_two_mul_of_closedBall hμ hν))

/-- For occupation measures over $[0, T]$ ($T > 0$), `slicedWassersteinOne` vanishes if and only
if the two occupation measures are equal. -/
theorem slicedWassersteinOne_occupationMeasure_eq_zero_iff [Nontrivial E]
    (φ₁ φ₂ : Flow ℝ E) (x y : E) {T : ℝ} (hT : 0 < T) :
    slicedWassersteinOne (occupationMeasure φ₁ x T) (occupationMeasure φ₂ y T) = 0 ↔
      occupationMeasure φ₁ x T = occupationMeasure φ₂ y T := by
  have : IsProbabilityMeasure (occupationMeasure φ₁ x T) :=
    isProbabilityMeasure_occupationMeasure φ₁ x hT
  have : IsProbabilityMeasure (occupationMeasure φ₂ y T) :=
    isProbabilityMeasure_occupationMeasure φ₂ y hT
  let K : Set E := ((fun s ↦ φ₁ s x) '' Icc 0 T) ∪ ((fun s ↦ φ₂ s y) '' Icc 0 T)
  have hK_cpt : IsCompact K :=
    (isCompact_Icc.image (continuous_flow_orbit φ₁ x)).union
      (isCompact_Icc.image (continuous_flow_orbit φ₂ y))
  obtain ⟨R, _, hK_sub⟩ := hK_cpt.isBounded.subset_closedBall_lt 0 (0 : E)
  have hμ1 : occupationMeasure φ₁ x T (closedBall 0 R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (subset_union_left.trans hK_sub))
      (occupationMeasure_compl_image_eq_zero φ₁ x T)
  have hμ2 : occupationMeasure φ₂ y T (closedBall 0 R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (subset_union_right.trans hK_sub))
      (occupationMeasure_compl_image_eq_zero φ₂ y T)
  have hne_top := sphericalSlicedWassersteinEDist_one_ne_top_of_bounded hμ1 hμ2
  rw [slicedWassersteinOne_def, ENNReal.toReal_eq_zero_iff]
  simp only [hne_top, or_false]
  exact MeasureTheory.sphericalSlicedWassersteinEDist_eq_zero_iff one_ne_zero _ _

/-- Triangle inequality for `slicedWassersteinOne` on compactly supported probability measures. -/
theorem slicedWassersteinOne_triangle [Nontrivial E]
    {μ ρ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {R : ℝ} (hμ : μ (closedBall 0 R)ᶜ = 0)
    (hρ : ρ (closedBall 0 R)ᶜ = 0) (hν : ν (closedBall 0 R)ᶜ = 0) :
    slicedWassersteinOne μ ν ≤ slicedWassersteinOne μ ρ + slicedWassersteinOne ρ ν := by
  have h1 := sphericalSlicedWassersteinEDist_one_ne_top_of_bounded hμ hρ
  have h2 := sphericalSlicedWassersteinEDist_one_ne_top_of_bounded hρ hν
  rw [slicedWassersteinOne_def, slicedWassersteinOne_def, slicedWassersteinOne_def,
    ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (MeasureTheory.sphericalSlicedWassersteinEDist_triangle le_rfl μ ρ ν)

/-- Continuity of the pointwise sliced Wasserstein-1 distance
$\bm{x} \mapsto \mathrm{SW}_1(\mu_{\bm{x}, T}^{\varphi_1}, \mu_{\bm{x}, T}^{\varphi_2})$ for any
two continuous flows and any horizon $T > 0$. -/
theorem continuous_slicedWassersteinOne_occupationMeasure [Nontrivial E]
    (φ₁ φ₂ : Flow ℝ E) {T : ℝ} (hT : 0 < T) :
    Continuous (fun x : E ↦
      slicedWassersteinOne (occupationMeasure φ₁ x T) (occupationMeasure φ₂ x T)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let B₀ : Set E := closedBall x₀ 1
  have hK_prod : IsCompact (Icc (0 : ℝ) T ×ˢ B₀) := isCompact_Icc.prod (isCompact_closedBall x₀ 1)
  have hcont₁ : Continuous (fun p : ℝ × E ↦ φ₁ p.1 p.2) := φ₁.cont'
  have hcont₂ : Continuous (fun p : ℝ × E ↦ φ₂ p.1 p.2) := φ₂.cont'
  have hK_img : IsCompact (((fun p : ℝ × E ↦ φ₁ p.1 p.2) '' (Icc 0 T ×ˢ B₀)) ∪
      ((fun p : ℝ × E ↦ φ₂ p.1 p.2) '' (Icc 0 T ×ˢ B₀))) :=
    (hK_prod.image hcont₁).union (hK_prod.image hcont₂)
  obtain ⟨R, _, hR_sub⟩ := hK_img.isBounded.subset_closedBall_lt 0 (0 : E)
  have huc₁ : UniformContinuousOn (fun p : ℝ × E ↦ φ₁ p.1 p.2) (Icc 0 T ×ˢ B₀) :=
    hK_prod.uniformContinuousOn_of_continuous hcont₁.continuousOn
  have huc₂ : UniformContinuousOn (fun p : ℝ × E ↦ φ₂ p.1 p.2) (Icc 0 T ×ˢ B₀) :=
    hK_prod.uniformContinuousOn_of_continuous hcont₂.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc₁ huc₂
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc₁ (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := huc₂ (ε / 3) (by positivity)
  refine ⟨min 1 (min δ₁ δ₂), lt_min one_pos (lt_min hδ₁_pos hδ₂_pos), fun x hx ↦ ?_⟩
  have hx_B₀ : x ∈ B₀ := mem_closedBall.mpr (hx.le.trans (min_le_left _ _))
  have hx₀_B₀ : x₀ ∈ B₀ := mem_closedBall_self zero_le_one
  have hsupp (φ : Flow ℝ E) (y : E) (hy : y ∈ B₀)
      (hsub : (fun p : ℝ × E ↦ φ p.1 p.2) '' (Icc 0 T ×ˢ B₀) ⊆ closedBall 0 R) :
      occupationMeasure φ y T (closedBall 0 R)ᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl.mpr ?_)
      (occupationMeasure_compl_image_eq_zero φ y T)
    rintro z ⟨s, hs, rfl⟩
    exact hsub ⟨(s, y), ⟨hs, hy⟩, rfl⟩
  have hs₁x := hsupp φ₁ x hx_B₀ (subset_union_left.trans hR_sub)
  have hs₁x₀ := hsupp φ₁ x₀ hx₀_B₀ (subset_union_left.trans hR_sub)
  have hs₂x := hsupp φ₂ x hx_B₀ (subset_union_right.trans hR_sub)
  have hs₂x₀ := hsupp φ₂ x₀ hx₀_B₀ (subset_union_right.trans hR_sub)
  have := isProbabilityMeasure_occupationMeasure φ₁ x hT
  have := isProbabilityMeasure_occupationMeasure φ₁ x₀ hT
  have := isProbabilityMeasure_occupationMeasure φ₂ x hT
  have := isProbabilityMeasure_occupationMeasure φ₂ x₀ hT
  have hsw_le_of_dist {ψ₁ ψ₂ : Flow ℝ E} {u v : E} {C : ℝ} (hC : 0 ≤ C)
      (hd : ∀ s ∈ Icc 0 T, dist (ψ₁ s u) (ψ₂ s v) ≤ C) :
      slicedWassersteinOne (occupationMeasure ψ₁ u T) (occupationMeasure ψ₂ v T) ≤ C := by
    have := isProbabilityMeasure_occupationMeasure ψ₁ u hT
    have := isProbabilityMeasure_occupationMeasure ψ₂ v hT
    have hle := (MeasureTheory.sphericalSlicedWassersteinEDist_le_wassersteinEDist 1
      (occupationMeasure ψ₁ u T) (occupationMeasure ψ₂ v T)).trans
      (wassersteinEDist_occupationMeasure_le_of_forall_dist_le hT hd)
    rw [slicedWassersteinOne_def]
    exact ENNReal.toReal_le_of_le_ofReal hC hle
  have hdist₁ : ∀ s ∈ Icc 0 T, dist (φ₁ s x) (φ₁ s x₀) ≤ ε / 3 := fun s hs ↦ by
    refine (hδ₁ (s, x) ⟨hs, hx_B₀⟩ (s, x₀) ⟨hs, hx₀_B₀⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist₂ : ∀ s ∈ Icc 0 T, dist (φ₂ s x) (φ₂ s x₀) ≤ ε / 3 := fun s hs ↦ by
    refine (hδ₂ (s, x) ⟨hs, hx_B₀⟩ (s, x₀) ⟨hs, hx₀_B₀⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsw₁ := hsw_le_of_dist (by positivity) hdist₁
  have hsw₂ := hsw_le_of_dist (by positivity) hdist₂
  have t1 := slicedWassersteinOne_triangle hs₁x hs₁x₀ hs₂x
  have t2 := slicedWassersteinOne_triangle hs₁x₀ hs₂x₀ hs₂x
  have t3 := slicedWassersteinOne_triangle hs₁x₀ hs₁x hs₂x₀
  have t4 := slicedWassersteinOne_triangle hs₁x hs₂x hs₂x₀
  have hcomm1 : slicedWassersteinOne (occupationMeasure φ₂ x T) (occupationMeasure φ₂ x₀ T) =
      slicedWassersteinOne (occupationMeasure φ₂ x₀ T) (occupationMeasure φ₂ x T) :=
    slicedWassersteinOne_comm _ _
  have hcomm2 : slicedWassersteinOne (occupationMeasure φ₁ x₀ T) (occupationMeasure φ₁ x T) =
      slicedWassersteinOne (occupationMeasure φ₁ x T) (occupationMeasure φ₁ x₀ T) :=
    slicedWassersteinOne_comm _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- One-dimensional mean-difference lower bound on `TauCeti.wassersteinEDist 1`: for compactly
supported probability measures $\alpha, \beta$ on $\mathbb{R}$,
$\left|\int x \, d\alpha(x) - \int y \, d\beta(y)\right| \le
(\mathrm{W}_1(\alpha, \beta)).\mathrm{toReal}$. -/
theorem abs_integral_sub_le_wassersteinEDist_one
    {α β : Measure ℝ} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {R : ℝ} (hα : α (closedBall 0 R)ᶜ = 0) (hβ : β (closedBall 0 R)ᶜ = 0) :
    |∫ x, x ∂α - ∫ y, y ∂β| ≤ (TauCeti.wassersteinEDist 1 α β).toReal := by
  have hint_id (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (closedBall 0 R)ᶜ = 0) :
      Integrable (fun x : ℝ ↦ x) ν := by
    refine Integrable.of_mem_Icc (-R) R continuous_id.aemeasurable ?_
    filter_upwards [ae_iff.mpr hν] with x hx
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
    exact hx
  have hintα := hint_id α hα
  have hintβ := hint_id β hβ
  have hle_coup : ∀ (π : Measure (ℝ × ℝ)), TauCeti.IsCoupling π α β →
      ENNReal.ofReal |∫ x, x ∂α - ∫ y, y ∂β| ≤ eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π := by
    intro π hπ
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hfst : Measure.map Prod.fst π = α := hπ.fst_eq
    have hsnd : Measure.map Prod.snd π = β := hπ.snd_eq
    have hf1 : Integrable (fun z : ℝ × ℝ ↦ z.1) π :=
      (integrable_map_measure continuous_id.aestronglyMeasurable
        measurable_fst.aemeasurable).mp (hfst ▸ hintα)
    have hf2 : Integrable (fun z : ℝ × ℝ ↦ z.2) π :=
      (integrable_map_measure continuous_id.aestronglyMeasurable
        measurable_snd.aemeasurable).mp (hsnd ▸ hintβ)
    have h1 : ∫ x, x ∂α = ∫ z : ℝ × ℝ, z.1 ∂π := by
      rw [← hfst]
      exact integral_map measurable_fst.aemeasurable continuous_id.aestronglyMeasurable
    have h2 : ∫ y, y ∂β = ∫ z : ℝ × ℝ, z.2 ∂π := by
      rw [← hsnd]
      exact integral_map measurable_snd.aemeasurable continuous_id.aestronglyMeasurable
    have habs : |∫ x, x ∂α - ∫ y, y ∂β| ≤ ∫ z : ℝ × ℝ, ‖z.1 - z.2‖ ∂π := by
      rw [h1, h2, ← integral_sub hf1 hf2]
      exact norm_integral_le_integral_norm (fun z : ℝ × ℝ ↦ z.1 - z.2)
    rw [eLpNorm_one_eq_lintegral_eNorm]
    · have hlin : ∫⁻ z : ℝ × ℝ, ‖edist z.1 z.2‖ₑ ∂π =
          ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ‖z.1 - z.2‖ ∂π := by
        refine lintegral_congr fun z ↦ ?_
        rw [eNorm_eq_self, edist_dist, Real.dist_eq, Real.norm_eq_abs]
      have hof : ENNReal.ofReal (∫ z : ℝ × ℝ, ‖z.1 - z.2‖ ∂π) =
          ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ‖z.1 - z.2‖ ∂π :=
        ofReal_integral_eq_lintegral_ofReal (hf1.sub hf2).norm (.of_forall fun _ ↦ norm_nonneg _)
      rw [hlin, ← hof]
      exact ENNReal.ofReal_le_ofReal habs
    · exact continuous_edist.aestronglyMeasurable
  have hw_le : ENNReal.ofReal |∫ x, x ∂α - ∫ y, y ∂β| ≤ TauCeti.wassersteinEDist 1 α β := by
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    simpa only [eLpNorm_one_eq_lintegral_eNorm] using hle_coup π hπ
  have hw_ne_top : TauCeti.wassersteinEDist 1 α β ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (wassersteinEDist_one_le_two_mul_of_closedBall hα hβ)
  exact ENNReal.ofReal_le_iff_le_toReal hw_ne_top |>.mp hw_le

/-- Mean-difference lower bound on `slicedWassersteinOne`: if $W \subseteq \mathbb{S}(0, 1)$ is
measurable and $|⟪u, \mathbb{E}[\mu] - \mathbb{E}[\nu]⟫| \ge c$ for all $u \in W$, then
$\mathcal{U}(\mathbb{S}^{n-1})(W) \cdot c \le \mathrm{SW}_1(\mu, \nu)$. -/
theorem mul_le_slicedWassersteinOne_of_subset [Nontrivial E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R c : ℝ}
    (hμ : μ (closedBall 0 R)ᶜ = 0) (hν : ν (closedBall 0 R)ᶜ = 0)
    {W : Set (sphere (0 : E) 1)} (hW : MeasurableSet W)
    (hW_bound : ∀ u ∈ W, c ≤ |⟪(u : E), (∫ x, x ∂μ) - (∫ x, x ∂ν)⟫_ℝ|) :
    (TauCeti.Probability.uniformSphereMeasure E W).toReal * c ≤ slicedWassersteinOne μ ν := by
  have hint_id (η : Measure E) [IsProbabilityMeasure η] (hη : η (closedBall 0 R)ᶜ = 0) :
      Integrable (fun x : E ↦ x) η := by
    have hae : ∀ᵐ x ∂η, ‖x‖ ≤ R := by
      filter_upwards [ae_iff.mpr hη] with x hx
      rw [mem_closedBall, dist_zero_right] at hx
      exact hx
    exact Integrable.of_bound continuous_id.aestronglyMeasurable R hae
  have hintμ := hint_id μ hμ
  have hintν := hint_id ν hν
  have hsw_ne_top := sphericalSlicedWassersteinEDist_one_ne_top_of_bounded hμ hν
  have hmeas_proj : Measurable (Function.uncurry fun (u : sphere (0 : E) 1) (x : E) ↦
      ⟪(u : E), x⟫_ℝ) :=
    (continuous_inner.comp (continuous_subtype_val.prodMap continuous_id)).measurable
  have hsw_eq :
      MeasureTheory.sphericalSlicedWassersteinEDist 1 μ ν =
        ∫⁻ u : sphere (0 : E) 1,
          MeasureTheory.projectedWassersteinEDist 1 (fun x ↦ ⟪(u : E), x⟫_ℝ) μ ν
          ∂TauCeti.Probability.uniformSphereMeasure E := by
    rw [MeasureTheory.sphericalSlicedWassersteinEDist_def,
      MeasureTheory.slicedWassersteinEDist_eq_lintegral_rpow one_ne_zero ENNReal.one_ne_top
        (MeasureTheory.measurable_projectedWassersteinEDist hmeas_proj 1 μ ν).aestronglyMeasurable]
    simp
  have hle_enn :
      ENNReal.ofReal ((TauCeti.Probability.uniformSphereMeasure E W).toReal * c) ≤
        MeasureTheory.sphericalSlicedWassersteinEDist 1 μ ν := by
    rw [hsw_eq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
    calc ENNReal.ofReal c * TauCeti.Probability.uniformSphereMeasure E W
        = ∫⁻ _ in W, ENNReal.ofReal c ∂TauCeti.Probability.uniformSphereMeasure E := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ u in W,
            MeasureTheory.projectedWassersteinEDist 1 (fun x ↦ ⟪(u : E), x⟫_ℝ) μ ν
            ∂TauCeti.Probability.uniformSphereMeasure E := by
          refine setLIntegral_mono' hW fun u hu ↦ ?_
          rw [MeasureTheory.projectedWassersteinEDist_def]
          have hm_u : Measurable (fun x : E ↦ ⟪(u : E), x⟫_ℝ) := by fun_prop
          have : IsProbabilityMeasure (μ.map fun x ↦ ⟪(u : E), x⟫_ℝ) :=
            (Measure.isProbabilityMeasure_map_iff hm_u.aemeasurable).2 inferInstance
          have : IsProbabilityMeasure (ν.map fun x ↦ ⟪(u : E), x⟫_ℝ) :=
            (Measure.isProbabilityMeasure_map_iff hm_u.aemeasurable).2 inferInstance
          have hsupp_u (η : Measure E) (hη : η (closedBall 0 R)ᶜ = 0) :
              (η.map fun x ↦ ⟪(u : E), x⟫_ℝ) (closedBall (0 : ℝ) R)ᶜ = 0 := by
            rw [Measure.map_apply hm_u measurableSet_closedBall.compl]
            refine measure_mono_null (fun x hx ↦ ?_) hη
            by_contra hmem
            refine hx ?_
            have hnorm : ‖x‖ ≤ R := by
              simpa [mem_closedBall, dist_zero_right] using hmem
            rw [mem_closedBall, Real.dist_eq, sub_zero]
            calc |⟪(u : E), x⟫_ℝ| ≤ ‖(u : E)‖ * ‖x‖ := abs_real_inner_le_norm (u : E) x
              _ = 1 * ‖x‖ := by rw [norm_eq_of_mem_sphere u]
              _ ≤ R := by linarith
          have hmeanμ : ∫ t : ℝ, t ∂(μ.map fun x ↦ ⟪(u : E), x⟫_ℝ) =
              ⟪(u : E), ∫ x, x ∂μ⟫_ℝ := by
            have him : ∫ t : ℝ, t ∂(μ.map fun x ↦ ⟪(u : E), x⟫_ℝ) =
                ∫ x, ⟪(u : E), x⟫_ℝ ∂μ :=
              integral_map hm_u.aemeasurable continuous_id.aestronglyMeasurable
            rw [him]
            exact (InnerProductSpace.toDual ℝ E (u : E)).integral_comp_comm hintμ
          have hmeanν : ∫ t : ℝ, t ∂(ν.map fun x ↦ ⟪(u : E), x⟫_ℝ) =
              ⟪(u : E), ∫ x, x ∂ν⟫_ℝ := by
            have him : ∫ t : ℝ, t ∂(ν.map fun x ↦ ⟪(u : E), x⟫_ℝ) =
                ∫ x, ⟪(u : E), x⟫_ℝ ∂ν :=
              integral_map hm_u.aemeasurable continuous_id.aestronglyMeasurable
            rw [him]
            exact (InnerProductSpace.toDual ℝ E (u : E)).integral_comp_comm hintν
          have hw1 := abs_integral_sub_le_wassersteinEDist_one
            (hsupp_u μ hμ) (hsupp_u ν hν)
          rw [hmeanμ, hmeanν, ← inner_sub_right] at hw1
          have hw1_ne_top : TauCeti.wassersteinEDist 1
              (μ.map fun x ↦ ⟪(u : E), x⟫_ℝ) (ν.map fun x ↦ ⟪(u : E), x⟫_ℝ) ≠ ∞ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top
              (wassersteinEDist_one_le_two_mul_of_closedBall (hsupp_u μ hμ) (hsupp_u ν hν))
          exact ENNReal.ofReal_le_iff_le_toReal hw1_ne_top |>.mpr
            ((hW_bound u hu).trans hw1)
      _ ≤ ∫⁻ u : sphere (0 : E) 1,
            MeasureTheory.projectedWassersteinEDist 1 (fun x ↦ ⟪(u : E), x⟫_ℝ) μ ν
            ∂TauCeti.Probability.uniformSphereMeasure E :=
          setLIntegral_le_lintegral _ _
  rw [slicedWassersteinOne_def]
  exact ENNReal.ofReal_le_iff_le_toReal hsw_ne_top |>.mp hle_enn

end OccupationAndSlicedWasserstein

section AttractorsAndMultistability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definition 2.1 of `arXiv:2402.18377v1`: an attractor $A \subseteq M$ of a continuous flow
$\varphi$ is a nonempty closed invariant subset admitting an open (in $M$) forward-invariant
basin of attraction $B = \{\bm{x} \in M \mid \omega(\bm{x}, \varphi) \subseteq A\}$ with
$\omega(B) = \overline{\bigcup_{\bm{x} \in B} \omega(\bm{x}, \varphi)} = A$, minimal among closed
invariant sets with this property. -/
structure IsAttractor (φ : Flow ℝ E) (M A B : Set E) : Prop where
  attractor_subset : A ⊆ M
  basin_subset : B ⊆ M
  attractor_nonempty : A.Nonempty
  isClosed_attractor : IsClosed A
  isInvariant_attractor : IsInvariant φ A
  isOpen_basin : IsOpen ((Subtype.val : M → E) ⁻¹' B)
  forward_invariant_basin : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ B, φ t x ∈ B
  basin_eq : B = {x ∈ M | φ.omegaLimitPt x ⊆ A}
  omegaLimit_basin_eq : closure (⋃ x ∈ B, φ.omegaLimitPt x) = A
  minimal : ∀ A' B', A' ⊆ A → A'.Nonempty → IsClosed A' → IsInvariant φ A' →
    IsOpen ((Subtype.val : M → E) ⁻¹' B') →
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ B', φ t x ∈ B') →
    B' = {x ∈ M | φ.omegaLimitPt x ⊆ A'} →
    closure (⋃ x ∈ B', φ.omegaLimitPt x) = A' → A' = A

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every point of an attractor $A$ lies in its basin $B$. -/
theorem IsAttractor.attractor_subset_basin {φ : Flow ℝ E} {M A B : Set E}
    (h : IsAttractor φ M A B) : A ⊆ B := by
  intro x hx
  rw [h.basin_eq]
  refine ⟨h.attractor_subset hx, fun y hy ↦ ?_⟩
  obtain ⟨s, _, hs_lim⟩ := (Flow.mem_omegaLimitPt_iff_exists_seq (φ := φ)).mp hy
  exact h.isClosed_attractor.mem_of_tendsto hs_lim
    (Eventually.of_forall fun n ↦ h.isInvariant_attractor (s n) hx)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a compact forward-invariant set $M$, every trajectory has a nonempty $\omega$-limit set. -/
theorem omegaLimitPt_nonempty_of_isCompact {φ : Flow ℝ E} {M : Set E} (hM : IsCompact M)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ M, φ t x ∈ M) {x : E} (hx : x ∈ M) :
    (φ.omegaLimitPt x).Nonempty := by
  have hle : map (fun t : ℝ ↦ φ t x) (atTop ⊓ principal (Ici 0)) ≤ principal M := by
    rw [Filter.le_principal_iff]
    exact mem_map.mpr (mem_inf_of_right (mem_principal.mpr fun t ht ↦ hinv t ht x hx))
  have hne_bot : (atTop ⊓ principal (Ici (0 : ℝ))).NeBot := by
    refine Filter.inf_neBot_iff.mpr fun s hs t ht ↦ ?_
    obtain ⟨a, ha⟩ := eventually_atTop.mp hs
    exact ⟨max a 0, ha _ (le_max_left _ _), ht (le_max_right _ _)⟩
  obtain ⟨y, _, hy⟩ := hM.exists_clusterPt hle
  exact ⟨y, (Flow.mem_omegaLimitPt_iff_mapClusterPt (φ := φ)).mpr (hy.mono (map_mono inf_le_left))⟩

/-- Equation (7) of `arXiv:2402.18377v1`: multistable decomposition of state space $M \subseteq E$
into $k \ge 2$ pairwise disjoint basins of attraction $B(A_1), \dots, B(A_k)$ and a
Lebesgue-null remainder $\tilde{M}$. -/
structure IsMultistableDecomposition {k : ℕ} (φ : Flow ℝ E) (M : Set E)
    (A B : Fin k → Set E) (Mtilde : Set E) : Prop where
  two_le : 2 ≤ k
  isAttractor : ∀ i, IsAttractor φ M (A i) (B i)
  pairwise_disjoint : Pairwise (Disjoint on B)
  disjoint_rem : ∀ i, Disjoint (B i) Mtilde
  union_eq : (⋃ i, B i) ∪ Mtilde = M
  volume_rem_eq_zero : volume Mtilde = 0

end AttractorsAndMultistability

section OODGErrorsAndLearnability

section StatisticalError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definition 3.1 (Eq. (9)) of `arXiv:2402.18377v1`: statistical OODG error of a reconstructed
flow $\varphi_R$ relative to ground-truth $\varphi$ over $U \subseteq M$ at trajectory horizon
$T$, $\mathcal{E}_{\mathrm{stat}}^U(\varphi_R) :=
\int_U \mathrm{SW}_1(\mu_{\bm{x}, T}^{\varphi}, \mu_{\bm{x}, T}^{\varphi_R}) \, d\bm{x}$. -/
def statisticalError (φ φR : Flow ℝ E) (T : ℝ) (U : Set E) : ℝ :=
  ∫ x in U, slicedWassersteinOne (occupationMeasure φ x T) (occupationMeasure φR x T)

/-- Definitional equality for `statisticalError`. -/
lemma statisticalError_def (φ φR : Flow ℝ E) (T : ℝ) (U : Set E) :
    statisticalError φ φR T U =
      ∫ x in U, slicedWassersteinOne (occupationMeasure φ x T) (occupationMeasure φR x T) :=
  rfl

/-- Nonnegativity of `statisticalError`. -/
theorem statisticalError_nonneg (φ φR : Flow ℝ E) (T : ℝ) (U : Set E) :
    0 ≤ statisticalError φ φR T U :=
  integral_nonneg fun _ ↦ slicedWassersteinOne_nonneg _ _

/-- Diagonal vanishing of `statisticalError`. -/
@[simp, grind =]
theorem statisticalError_self (φ : Flow ℝ E) (T : ℝ) (U : Set E) :
    statisticalError φ φ T U = 0 := by
  simp [statisticalError_def]

end StatisticalError

section LyapunovAndTopologicalError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma isSymmetric_adjoint_comp_self (L : E →L[ℝ] E) :
    (L.adjoint.comp L).toLinearMap.IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Finite-time singular values $\sigma_1 \le \dots \le \sigma_n$ of the tangent map
$D\varphi_t(\bm{x})$, ordered ascending via `Fin.rev`. -/
def singularValuesAt (φ : Flow ℝ E) (t : ℝ) (x : E) : Fin (Module.finrank ℝ E) → ℝ :=
  fun i ↦
    let L : E →L[ℝ] E := fderiv ℝ (φ t) x
    Real.sqrt ((isSymmetric_adjoint_comp_self L).eigenvalues rfl (Fin.rev i))

/-- Definitional equality for `singularValuesAt`. -/
lemma singularValuesAt_def (φ : Flow ℝ E) (t : ℝ) (x : E) :
    singularValuesAt φ t x = fun i ↦
      let L : E →L[ℝ] E := fderiv ℝ (φ t) x
      Real.sqrt ((isSymmetric_adjoint_comp_self L).eigenvalues rfl (Fin.rev i)) :=
  rfl

/-- The $i$-th Lyapunov exponent $\lambda_i(\varphi, \bm{x}) = \limsup_{t \to \infty} \frac{1}{t}
\log \sigma_i(D\varphi_t(\bm{x}))$ (Eq. (27) of `arXiv:2402.18377v1`). -/
def lyapunovExponent (φ : Flow ℝ E) (x : E) (i : Fin (Module.finrank ℝ E)) : ℝ :=
  Filter.limsup (fun t : ℝ ↦ t⁻¹ * Real.log (singularValuesAt φ t x i)) Filter.atTop

/-- Definitional equality for `lyapunovExponent`. -/
lemma lyapunovExponent_def (φ : Flow ℝ E) (x : E) (i : Fin (Module.finrank ℝ E)) :
    lyapunovExponent φ x i =
      Filter.limsup (fun t : ℝ ↦ t⁻¹ * Real.log (singularValuesAt φ t x i)) Filter.atTop :=
  rfl

/-- When the finite-time Lyapunov exponent ratio converges as $t \to \infty$, `lyapunovExponent`
equals that limit. -/
theorem lyapunovExponent_eq_of_tendsto {φ : Flow ℝ E} {x : E}
    {i : Fin (Module.finrank ℝ E)} {l : ℝ}
    (htend : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (singularValuesAt φ t x i)) atTop (𝓝 l)) :
    lyapunovExponent φ x i = l :=
  htend.limsup_eq

/-- Topological agreement indicator $\mathbbm{1}_{\varphi_R}(\bm{x}) \in \{0, 1\}$ (Section 3.2,
Eq. (10)): equals $1$ iff all Lyapunov exponents agree in sign, the maximal Lyapunov exponent
satisfies $|\lambda_n - \lambda_n^R| < \varepsilon_\lambda |\lambda_n|$, and
$d_H(\omega(\bm{x}, \varphi_R), \omega(\bm{x}, \varphi)) < \varepsilon_{d_H}$. -/
def topologicalAgreeIndicator (φ φR : Flow ℝ E) (epsLam epsDist : ℝ) (x : E) : ℝ := by
  classical
  exact if
    (∀ i : Fin (Module.finrank ℝ E),
      SignType.sign (lyapunovExponent φ x i) = SignType.sign (lyapunovExponent φR x i)) ∧
    (∀ hpos : 0 < Module.finrank ℝ E,
      let idx : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ E - 1, Nat.sub_lt hpos one_pos⟩
      |lyapunovExponent φ x idx - lyapunovExponent φR x idx| <
        epsLam * |lyapunovExponent φ x idx|) ∧
    Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x) < epsDist
  then 1 else 0

/-- Definitional equality for `topologicalAgreeIndicator`. -/
lemma topologicalAgreeIndicator_def (φ φR : Flow ℝ E) (epsLam epsDist : ℝ) (x : E) :
    topologicalAgreeIndicator φ φR epsLam epsDist x = by
      classical
      exact if
        (∀ i : Fin (Module.finrank ℝ E),
          SignType.sign (lyapunovExponent φ x i) = SignType.sign (lyapunovExponent φR x i)) ∧
        (∀ hpos : 0 < Module.finrank ℝ E,
          let idx : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ E - 1, Nat.sub_lt hpos one_pos⟩
          |lyapunovExponent φ x idx - lyapunovExponent φR x idx| <
            epsLam * |lyapunovExponent φ x idx|) ∧
        Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x) < epsDist
      then 1 else 0 :=
  rfl

/-- Characterization of `topologicalAgreeIndicator φ φR epsLam epsDist x = 1`. -/
@[simp, grind =]
theorem topologicalAgreeIndicator_eq_one_iff (φ φR : Flow ℝ E) (epsLam epsDist : ℝ) (x : E) :
    topologicalAgreeIndicator φ φR epsLam epsDist x = 1 ↔
      (∀ i : Fin (Module.finrank ℝ E),
        SignType.sign (lyapunovExponent φ x i) = SignType.sign (lyapunovExponent φR x i)) ∧
      (∀ hpos : 0 < Module.finrank ℝ E,
        let idx : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ E - 1, Nat.sub_lt hpos one_pos⟩
        |lyapunovExponent φ x idx - lyapunovExponent φR x idx| <
          epsLam * |lyapunovExponent φ x idx|) ∧
      Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x) < epsDist := by
  classical
  rw [topologicalAgreeIndicator_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Characterization of `topologicalAgreeIndicator φ φR epsLam epsDist x = 0`. -/
@[simp, grind =]
theorem topologicalAgreeIndicator_eq_zero_iff (φ φR : Flow ℝ E) (epsLam epsDist : ℝ) (x : E) :
    topologicalAgreeIndicator φ φR epsLam epsDist x = 0 ↔
      ¬ ((∀ i : Fin (Module.finrank ℝ E),
          SignType.sign (lyapunovExponent φ x i) = SignType.sign (lyapunovExponent φR x i)) ∧
        (∀ hpos : 0 < Module.finrank ℝ E,
          let idx : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ E - 1, Nat.sub_lt hpos one_pos⟩
          |lyapunovExponent φ x idx - lyapunovExponent φR x idx| <
            epsLam * |lyapunovExponent φ x idx|) ∧
        Metric.hausdorffDist (φR.omegaLimitPt x) (φ.omegaLimitPt x) < epsDist) := by
  classical
  rw [topologicalAgreeIndicator_def]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- On the diagonal, when the maximal Lyapunov exponent is nonzero and tolerances are positive,
`topologicalAgreeIndicator` equals $1$. -/
theorem topologicalAgreeIndicator_self_eq_one (φ : Flow ℝ E) {epsLam epsDist : ℝ}
    (hLam : 0 < epsLam) (hd : 0 < epsDist) (x : E)
    (hne : ∀ hpos : 0 < Module.finrank ℝ E,
      lyapunovExponent φ x ⟨Module.finrank ℝ E - 1, Nat.sub_lt hpos one_pos⟩ ≠ 0) :
    topologicalAgreeIndicator φ φ epsLam epsDist x = 1 := by
  rw [topologicalAgreeIndicator_eq_one_iff]
  refine ⟨fun _ ↦ rfl, fun hpos ↦ ?_, ?_⟩
  · dsimp only
    rw [sub_self, abs_zero]
    exact mul_pos hLam (abs_pos.mpr (hne hpos))
  · simpa using hd

end LyapunovAndTopologicalError

section TopologicalErrorAndLearnability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Topological OODG generalization error on $U \subseteq M$ (Definition 3.2, Eq. (10) of
`arXiv:2402.18377v1`), $\mathcal{E}_{\mathrm{top}}^U(\varphi_R) :=
1 - \frac{1}{\mathrm{vol}(U)} \int_U \mathbbm{1}_{\varphi_R}(\bm{x}) \, d\bm{x}$. -/
def topologicalError (φ φR : Flow ℝ E) (epsLam epsDist : ℝ) (U : Set E) : ℝ :=
  1 - (volume.real U)⁻¹ * ∫ x in U, topologicalAgreeIndicator φ φR epsLam epsDist x

/-- Definitional equality for `topologicalError`. -/
lemma topologicalError_def (φ φR : Flow ℝ E) (epsLam epsDist : ℝ) (U : Set E) :
    topologicalError φ φR epsLam epsDist U =
      1 - (volume.real U)⁻¹ * ∫ x in U, topologicalAgreeIndicator φ φR epsLam epsDist x :=
  rfl

/-- Definition 3.4 (Eq. (12)) of `arXiv:2402.18377v1`: strict learnability with respect to
statistical error at horizon $T$: every model in $\mathcal{H}$ with zero statistical error on
$M_{\mathrm{train}}$ also has zero statistical error on $M_{\mathrm{test}}$. -/
def IsStrictlyLearnableStat (φ : Flow ℝ E) (H : Set (Flow ℝ E))
    (M_train M_test : Set E) (T : ℝ) : Prop :=
  ∀ φR ∈ H, statisticalError φ φR T M_train = 0 → statisticalError φ φR T M_test = 0

/-- Definitional equality for `IsStrictlyLearnableStat`. -/
lemma isStrictlyLearnableStat_def (φ : Flow ℝ E) (H : Set (Flow ℝ E))
    (M_train M_test : Set E) (T : ℝ) :
    IsStrictlyLearnableStat φ H M_train M_test T =
      (∀ φR ∈ H, statisticalError φ φR T M_train = 0 → statisticalError φ φR T M_test = 0) :=
  rfl

/-- Strict learnability with respect to statistical error across all observation horizons $T > 0$
(used in the proof of Theorem 4.1, Eq. (96)). -/
def IsStrictlyLearnableStatAllHorizons (φ : Flow ℝ E) (H : Set (Flow ℝ E))
    (M_train M_test : Set E) : Prop :=
  ∀ φR ∈ H, (∀ T > 0, statisticalError φ φR T M_train = 0) →
    ∀ T > 0, statisticalError φ φR T M_test = 0

/-- Definitional equality for `IsStrictlyLearnableStatAllHorizons`. -/
lemma isStrictlyLearnableStatAllHorizons_def (φ : Flow ℝ E) (H : Set (Flow ℝ E))
    (M_train M_test : Set E) :
    IsStrictlyLearnableStatAllHorizons φ H M_train M_test =
      (∀ φR ∈ H, (∀ T > 0, statisticalError φ φR T M_train = 0) →
        ∀ T > 0, statisticalError φ φR T M_test = 0) :=
  rfl

/-- Definition 3.4 (Eq. (12)) of `arXiv:2402.18377v1`: strict learnability with respect to
topological error at tolerances $(\varepsilon_\lambda, \varepsilon_{d_H})$. -/
def IsStrictlyLearnableTop (φ : Flow ℝ E) (H : Set (Flow ℝ E))
    (M_train M_test : Set E) (epsLam epsDist : ℝ) : Prop :=
  ∀ φR ∈ H, topologicalError φ φR epsLam epsDist M_train = 0 →
    topologicalError φ φR epsLam epsDist M_test = 0

/-- Definitional equality for `IsStrictlyLearnableTop`. -/
lemma isStrictlyLearnableTop_def (φ : Flow ℝ E) (H : Set (Flow ℝ E))
    (M_train M_test : Set E) (epsLam epsDist : ℝ) :
    IsStrictlyLearnableTop φ H M_train M_test epsLam epsDist =
      (∀ φR ∈ H, topologicalError φ φR epsLam epsDist M_train = 0 →
        topologicalError φ φR epsLam epsDist M_test = 0) :=
  rfl

/-- Definition 3.5 (Eq. (13)) of `arXiv:2402.18377v1`: learnability distribution
$p(\varepsilon_{\mathrm{gen}} \mid \mathcal{D}) = \frac{1}{\mathrm{vol}(\Theta_0)}
\int_{\Theta_0} \mathbbm{1}[\mathcal{E}_{\mathrm{gen}}^{M_{\mathrm{test}}}(\Phi_{\bm{\theta}})
= \varepsilon_{\mathrm{gen}}] \, d\bm{\theta}$. -/
def learnabilityDistribution {P : ℕ} (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E)
    (Θ₀ : Set (EuclideanSpace ℝ (Fin P))) (err : Flow ℝ E → ℝ) (ε_gen : ℝ) : ℝ := by
  classical
  exact (volume.real Θ₀)⁻¹ *
    ∫ θ in Θ₀, if err (Φ θ) = ε_gen then (1 : ℝ) else 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional equality for `learnabilityDistribution`. -/
lemma learnabilityDistribution_def {P : ℕ} (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E)
    (Θ₀ : Set (EuclideanSpace ℝ (Fin P))) (err : Flow ℝ E → ℝ) (ε_gen : ℝ) :
    learnabilityDistribution Φ Θ₀ err ε_gen = by
      classical
      exact (volume.real Θ₀)⁻¹ *
        ∫ θ in Θ₀, if err (Φ θ) = ε_gen then (1 : ℝ) else 0 :=
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- When a parameterized class is strictly learnable, the learnability distribution assigns mass
$1$ to zero error ($\varepsilon_{\mathrm{gen}} = 0$) whenever $0 < \mathrm{vol}(\Theta_0) < \infty$
and $\Theta_0$ is measurable. -/
theorem learnabilityDistribution_zero_eq_one_of_strict {P : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E) (Θ₀ : Set (EuclideanSpace ℝ (Fin P)))
    (err : Flow ℝ E → ℝ) (hΘ₀_meas : MeasurableSet Θ₀)
    (hΘ₀_pos : 0 < volume.real Θ₀)
    (hstrict : ∀ θ ∈ Θ₀, err (Φ θ) = 0) :
    learnabilityDistribution Φ Θ₀ err 0 = 1 := by
  classical
  rw [learnabilityDistribution_def]
  have hcongr : Set.EqOn (fun θ ↦ if err (Φ θ) = 0 then (1 : ℝ) else 0) (fun _ ↦ 1) Θ₀ :=
    fun θ hθ ↦ ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (hstrict θ hθ))
  rw [setIntegral_congr_fun hΘ₀_meas hcongr, setIntegral_const, smul_eq_mul, mul_one,
    inv_mul_cancel₀ hΘ₀_pos.ne']

end TopologicalErrorAndLearnability

end OODGErrorsAndLearnability

section AppendixDefinitionsAndArchitectures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Appendix B.1 of `arXiv:2402.18377v1`: $\mu^*$ is a physical
measure on $U \subseteq E$ if $\mathrm{vol}(U) > 0$ and for every $\bm{x}_0 \in U$, the
occupation measures $\mu_{\bm{x}_0, T}^{\varphi}$ converge weakly to $\mu^*$ as $T \to \infty$. -/
def IsPhysicalMeasure (φ : Flow ℝ E) (U : Set E) (μ_star : Measure E) : Prop :=
  0 < volume U ∧
    ∀ x₀ ∈ U, ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun T : ℝ ↦ ∫ y, f y ∂occupationMeasure φ x₀ T) atTop (𝓝 (∫ y, f y ∂μ_star))

/-- Definitional equality for `IsPhysicalMeasure`. -/
lemma isPhysicalMeasure_def (φ : Flow ℝ E) (U : Set E) (μ_star : Measure E) :
    IsPhysicalMeasure φ U μ_star =
      (0 < volume U ∧
        ∀ x₀ ∈ U, ∀ f : BoundedContinuousFunction E ℝ,
          Tendsto (fun T : ℝ ↦ ∫ y, f y ∂occupationMeasure φ x₀ T) atTop
            (𝓝 (∫ y, f y ∂μ_star))) :=
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Appendix B.1 of `arXiv:2402.18377v1`: two flows
$\varphi_1, \varphi_2$ on an invariant set $U \subseteq E$ are topologically equivalent if there
exists a self-homeomorphism $h : U \simeq_t U$ and an orientation-preserving surjective orbit
reparametrization conjugating `φ₁.restrict hinv₁` onto `φ₂.restrict hinv₂`. -/
def IsTopologicallyEquivalent (φ₁ φ₂ : Flow ℝ E) (U : Set E)
    (hinv₁ : IsInvariant φ₁ U) (hinv₂ : IsInvariant φ₂ U) : Prop :=
  ∃ h : U ≃ₜ U, Flow.IsFlowEquivalence h (φ₁.restrict hinv₁) (φ₂.restrict hinv₂)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional equality for `IsTopologicallyEquivalent`. -/
lemma isTopologicallyEquivalent_def (φ₁ φ₂ : Flow ℝ E) (U : Set E)
    (hinv₁ : IsInvariant φ₁ U) (hinv₂ : IsInvariant φ₂ U) :
    IsTopologicallyEquivalent φ₁ φ₂ U hinv₁ hinv₂ =
      (∃ h : U ≃ₜ U, Flow.IsFlowEquivalence h (φ₁.restrict hinv₁) (φ₂.restrict hinv₂)) :=
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Appendix D.6, Definition D.1 of `arXiv:2402.18377v1`: the
parameter-function map $\mathcal{M} : \Theta \to \mathcal{H}_{\bm{\theta}}$,
$\bm{\theta} \mapsto \Phi_{\bm{\theta}}$. -/
def paramFunctionMap {P : Type*} (Φ : P → Flow ℝ E) (Θ : Set P) : Θ → Flow ℝ E :=
  fun θ ↦ Φ θ.1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluation of `paramFunctionMap`. -/
@[simp, grind =]
lemma paramFunctionMap_apply {P : Type*} (Φ : P → Flow ℝ E) (Θ : Set P) (θ : Θ) :
    paramFunctionMap Φ Θ θ = Φ θ.1 :=
  rfl

/-- Appendix D.2, Eq. (35) of `arXiv:2402.18377v1`: single time
step of a clipped shallow piecewise-linear RNN (shPLRNN) with latent dimension $M$ and hidden
dimension $H$, $\bm{z}_t = \bm{A} \bm{z}_{t-1} + \bm{W}_1 [\phi(\bm{W}_2 \bm{z}_{t-1} + \bm{h}_2) -
\phi(\bm{W}_2 \bm{z}_{t-1})] + \bm{h}_1$, where $\phi(u) = \max(u, 0)$. -/
def shPlrnnStep {M H : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (W₁ : Matrix (Fin M) (Fin H) ℝ) (W₂ : Matrix (Fin H) (Fin M) ℝ)
    (h₁ : EuclideanSpace ℝ (Fin M)) (h₂ : EuclideanSpace ℝ (Fin H))
    (z : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  let hidden : Fin H → ℝ := fun j ↦
    max (∑ i : Fin M, W₂ j i * z i + h₂ j) 0 - max (∑ i : Fin M, W₂ j i * z i) 0
  (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦
    (∑ j : Fin M, A i j * z j) + (∑ j : Fin H, W₁ i j * hidden j) + h₁ i

/-- Coordinate evaluation of `shPlrnnStep`. -/
@[simp, grind =]
lemma shPlrnnStep_apply {M H : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (W₁ : Matrix (Fin M) (Fin H) ℝ) (W₂ : Matrix (Fin H) (Fin M) ℝ)
    (h₁ : EuclideanSpace ℝ (Fin M)) (h₂ : EuclideanSpace ℝ (Fin H))
    (z : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    shPlrnnStep A W₁ W₂ h₁ h₂ z i =
      (∑ j : Fin M, A i j * z j) +
        (∑ j : Fin H, W₁ i j *
          (max (∑ k : Fin M, W₂ j k * z k + h₂ j) 0 - max (∑ k : Fin M, W₂ j k * z k) 0)) +
        h₁ i :=
  rfl

/-- Positive weight-rescaling invariance of `shPlrnnStep` (Appendix D.6,
): scaling $\bm{W}_1$ by $c > 0$ and $(\bm{W}_2, \bm{h}_2)$ by $c^{-1}$
leaves `shPlrnnStep` unchanged. -/
theorem shPlrnnStep_scale {M H : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (W₁ : Matrix (Fin M) (Fin H) ℝ) (W₂ : Matrix (Fin H) (Fin M) ℝ)
    (h₁ : EuclideanSpace ℝ (Fin M)) (h₂ : EuclideanSpace ℝ (Fin H))
    {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin M)) :
    shPlrnnStep A (c • W₁) (c⁻¹ • W₂) h₁ (c⁻¹ • h₂) z = shPlrnnStep A W₁ W₂ h₁ h₂ z := by
  ext i
  simp only [shPlrnnStep_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (∑ k : Fin M, c⁻¹ * W₂ j k * z.ofLp k + c⁻¹ * h₂.ofLp j) =
      c⁻¹ * (∑ k : Fin M, W₂ j k * z.ofLp k + h₂.ofLp j) := by
    simp only [Finset.mul_sum, mul_add, mul_assoc]
  have h2 : (∑ k : Fin M, c⁻¹ * W₂ j k * z.ofLp k) =
      c⁻¹ * (∑ k : Fin M, W₂ j k * z.ofLp k) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [h1, h2]
  have hm1 : max (c⁻¹ * (∑ k : Fin M, W₂ j k * z.ofLp k + h₂.ofLp j)) 0 =
      c⁻¹ * max (∑ k : Fin M, W₂ j k * z.ofLp k + h₂.ofLp j) 0 := by
    have hmul := mul_max_of_nonneg (∑ k : Fin M, W₂ j k * z.ofLp k + h₂.ofLp j) (0 : ℝ)
      (inv_nonneg.mpr hc.le)
    rw [mul_zero] at hmul
    exact hmul.symm
  have hm2 : max (c⁻¹ * ∑ k : Fin M, W₂ j k * z.ofLp k) 0 =
      c⁻¹ * max (∑ k : Fin M, W₂ j k * z.ofLp k) 0 := by
    have hmul := mul_max_of_nonneg (∑ k : Fin M, W₂ j k * z.ofLp k) (0 : ℝ)
      (inv_nonneg.mpr hc.le)
    rw [mul_zero] at hmul
    exact hmul.symm
  rw [hm1, hm2]
  have hne : c ≠ 0 := hc.ne'
  field_simp

/-- Appendix D.2, Eq. (37) of `arXiv:2402.18377v1`: single reservoir
state update $\bm{r}_t = \alpha \bm{r}_{t-1} +
(1 - \alpha) \tanh(\bm{W} \bm{r}_{t-1} + \bm{W}_{\mathrm{in}} \bm{u}_t + \bm{b})$. -/
def reservoirStep {M N : ℕ} (α : ℝ) (W : Matrix (Fin M) (Fin M) ℝ)
    (Win : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (r : EuclideanSpace ℝ (Fin M)) (u : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦
    α * r i + (1 - α) * Real.tanh
      ((∑ j : Fin M, W i j * r j) + (∑ j : Fin N, Win i j * u j) + b i)

/-- Coordinate evaluation of `reservoirStep`. -/
@[simp, grind =]
lemma reservoirStep_apply {M N : ℕ} (α : ℝ) (W : Matrix (Fin M) (Fin M) ℝ)
    (Win : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (r : EuclideanSpace ℝ (Fin M)) (u : EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    reservoirStep α W Win b r u i =
      α * r i + (1 - α) * Real.tanh
        ((∑ j : Fin M, W i j * r j) + (∑ j : Fin N, Win i j * u j) + b i) :=
  rfl

/-- Appendix D.2, Eq. (38) of `arXiv:2402.18377v1`: linear reservoir
readout $\hat{\bm{x}}_t = \bm{W}_{\mathrm{out}} \bm{r}_t$. -/
def reservoirReadout {M N : ℕ} (Wout : Matrix (Fin N) (Fin M) ℝ)
    (r : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ ∑ j : Fin M, Wout i j * r j

/-- Coordinate evaluation of `reservoirReadout`. -/
@[simp, grind =]
lemma reservoirReadout_apply {M N : ℕ} (Wout : Matrix (Fin N) (Fin M) ℝ)
    (r : EuclideanSpace ℝ (Fin M)) (i : Fin N) :
    reservoirReadout Wout r i = ∑ j : Fin M, Wout i j * r j :=
  rfl

/-- Appendix D.2, Eq. (36) of `arXiv:2402.18377v1`: trajectory
mean-squared error $\ell_{\mathrm{MSE}}(\hat{\bm{X}}, \bm{X}) =
\frac{1}{N T_s} \sum_{t=1}^{T_s} \lVert \hat{\bm{x}}_t - \bm{x}_t \rVert_2^2$. -/
def trajectoryMseLoss {N Ts : ℕ} (xHat x : Fin Ts → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((N : ℝ) * (Ts : ℝ))⁻¹ * ∑ t : Fin Ts, ‖xHat t - x t‖ ^ 2

/-- Definitional equality for `trajectoryMseLoss`. -/
lemma trajectoryMseLoss_def {N Ts : ℕ} (xHat x : Fin Ts → EuclideanSpace ℝ (Fin N)) :
    trajectoryMseLoss xHat x = ((N : ℝ) * (Ts : ℝ))⁻¹ * ∑ t : Fin Ts, ‖xHat t - x t‖ ^ 2 :=
  rfl

/-- Nonnegativity of `trajectoryMseLoss`. -/
theorem trajectoryMseLoss_nonneg {N Ts : ℕ} (xHat x : Fin Ts → EuclideanSpace ℝ (Fin N)) :
    0 ≤ trajectoryMseLoss xHat x := by
  rw [trajectoryMseLoss_def]
  positivity

end AppendixDefinitionsAndArchitectures

end Papers.arxiv_2402_18377
