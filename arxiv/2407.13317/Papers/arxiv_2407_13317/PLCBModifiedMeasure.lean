module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Isidro, Claudio F. Paganini,
   Alessandro Pesci, "Gravitation as a Statistical Theory on the Light Cone", arXiv:2407.13317
   (v1), https://arxiv.org/abs/2407.13317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13317.LightConeGeometry
public import Papers.arxiv_2407_13317.LightConeProbability
public import Papers.arxiv_2407_13317.ModifiedMeasureAction

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PLCB State Density, Action Reduction, and Volume-Constrained Variation

Formalization of Definition 6.1 (`gravitationalStateDensity`, `fiberStateDensity`, Eq. `(6.3)`),
Lorentz-tetrad frame independence, the PLCB-to-MMT Fubini reduction (Eqs. `(6.4)`–`(6.7)`,
`\eqref{eq:unconstraint}`–`\eqref{eq:mmtaction}`), state variation under `P ↦ P + δP`
(Eqs. `(6.8)`–`(6.10)`, `\eqref{eq:unconstraintvariation}`–`\eqref{eq:mmtactionvariation}`), and
volume-constrained Euler-Lagrange stationarity `(-1 / κ) R + L_m = M_const` from Section 6 of
Isidro, Paganini, and Pesci, *Gravitation as a Statistical Theory on the
Light Cone* (`arXiv:2407.13317v1`), under standard Lean axioms.

## Main declarations

* `gravitationalStateDensity`, `fiberStateDensity`, `toReal_univ_densityToFiberMeasure`,
  `fiberStateDensity_densityToFiberMeasure`, `fiberStateDensity_frame_independent`
* `plcbAction`, `plcbFiberAction`, `mmtScalarAction`, `plcbFiberAction_eq_mmtScalarAction`,
  `plcbAction_eq_mmtScalarAction`, `plcbAction_eq_mmtFormAction`
* `gravitationalStateDensity_add`, `plcbAction_add_variation`,
  `exists_plcbDensity_of_scalar`, `eq_const_of_volumeConstrained_scalarVariation`,
  `eq_const_of_volumeConstrained_plcbVariation`

## Source correspondence

* `main.tex` (`arXiv:2407.13317v1`, Section 6 `\label{sec:mmt}`):
  - Definition 6.1, Eq. `(6.3)`, `main.tex` L526 (frame independence), Eqs. `(6.4)`–`(6.10)`,
    and `main.tex` L497 (volume-constrained variation).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_13317

open Bundle Filter LorentzianGeometry MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Matrix Topology

section PLCBModifiedMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Definition 6.1 (Coordinate density of gravitational states, Eq. `(6.3)`)**:
`χ(x) = ∫_{ℝ₊ × S²} P(x, λ, k) dλ dΩ` against `tetradProductMeasure 3`. -/
def gravitationalStateDensity {X : Type*} (P : X → RadialSphere → ℝ) (x : X) : ℝ :=
  ∫ q : RadialSphere, P x q ∂tetradProductMeasure 3

theorem gravitationalStateDensity_def {X : Type*} (P : X → RadialSphere → ℝ) (x : X) :
    gravitationalStateDensity P x = ∫ q : RadialSphere, P x q ∂tetradProductMeasure 3 := by rfl

/-- **Intrinsic fiber density of gravitational states**: the total measure
`χ(x) = μ_x(PLCB_x)` of a family of Borel measures `μ` on the past light cone fibers. -/
def fiberStateDensity {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} (μ : ∀ x : M, Measure (PastLightConeFiber τ x)) (x : M) : ℝ :=
  (μ x Set.univ).toReal

theorem fiberStateDensity_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} (μ : ∀ x : M, Measure (PastLightConeFiber τ x)) (x : M) :
    fiberStateDensity μ x = (μ x Set.univ).toReal := by rfl

/-- When `P x` is nonnegative and measurable on `ℝ₊ × S²`, the intrinsic fiber total mass of
`densityToFiberMeasure F hg (P x)` equals `gravitationalStateDensity P x`. -/
theorem toReal_univ_densityToFiberMeasure [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    {P : M → RadialSphere → ℝ} (hP_nn : ∀ q, 0 ≤ P x q) (hP_meas : Measurable (P x)) :
    (densityToFiberMeasure F hg (P x) Set.univ).toReal = gravitationalStateDensity P x := by
  have h := integral_densityToFiberMeasure F hg hP_nn hP_meas (fun _ ↦ (1 : ℝ))
  rw [integral_const, Measure.real_def, smul_eq_mul, mul_one] at h
  simpa only [smul_eq_mul, mul_one, gravitationalStateDensity_def] using h

/-- Global family form of `toReal_univ_densityToFiberMeasure` for a tetrad section `F`. -/
theorem fiberStateDensity_densityToFiberMeasure [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g}
    (F : ∀ x : M, LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    {P : M → RadialSphere → ℝ} {x : M} (hP_nn : ∀ q, 0 ≤ P x q) (hP_meas : Measurable (P x)) :
    fiberStateDensity (fun y ↦ densityToFiberMeasure (F y) hg (P y)) x =
      gravitationalStateDensity P x :=
  toReal_univ_densityToFiberMeasure (F x) hg hP_nn hP_meas

/-- **Lorentz-tetrad invariance of `gravitationalStateDensity` (`main.tex` L526)**: if two
coordinate weights `P₁, P₂` represent the same intrinsic PLCB fiber measure in two tetrads
`F₁, F₂`, then they define the exact same state density `χ(x)` and expectation `⟨n⟩(x)`. -/
theorem fiberStateDensity_frame_independent [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}
    (F₁ F₂ : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    {P₁ P₂ : M → RadialSphere → ℝ}
    (hP₁_nn : ∀ q, 0 ≤ P₁ x q) (hP₁_meas : Measurable (P₁ x))
    (hP₂_nn : ∀ q, 0 ≤ P₂ x q) (hP₂_meas : Measurable (P₂ x))
    (hμ : densityToFiberMeasure F₁ hg (P₁ x) = densityToFiberMeasure F₂ hg (P₂ x)) :
    gravitationalStateDensity P₁ x = gravitationalStateDensity P₂ x ∧
      lightConeExpectation (densityToFiberMeasure F₁ hg (P₁ x)) =
        lightConeExpectation (densityToFiberMeasure F₂ hg (P₂ x)) := by
  refine ⟨?_, congrArg lightConeExpectation hμ⟩
  rw [← toReal_univ_densityToFiberMeasure F₁ hg hP₁_nn hP₁_meas, hμ,
    toReal_univ_densityToFiberMeasure F₂ hg hP₂_nn hP₂_meas]

private theorem sigmaFinite_tetradProductMeasure : SigmaFinite (tetradProductMeasure 3) := by
  have hIoi : SigmaFinite (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume) := by
    refine SigmaFinite.of_map _ continuous_subtype_val.aemeasurable ?_
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap]
    infer_instance
  rw [tetradProductMeasure_def]
  infer_instance

section SpacetimeIntegration

variable [FiniteDimensional ℝ E] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Unconstrained PLCB action (`\eqref{eq:unconstraint}`, Eq. `(6.4)`)** in coordinate-density
representation against `g.volume.prod (tetradProductMeasure 3)`. -/
def plcbAction (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ)
    (R_scal Lm : M → ℝ) (P : M → RadialSphere → ℝ) : ℝ :=
  ∫ z : M × RadialSphere, ((-1 / κ) * R_scal z.1 + Lm z.1) * P z.1 z.2
    ∂(g.volume.prod (tetradProductMeasure 3))

theorem plcbAction_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ)
    (R_scal Lm : M → ℝ) (P : M → RadialSphere → ℝ) :
    plcbAction g κ R_scal Lm P =
      ∫ z : M × RadialSphere, ((-1 / κ) * R_scal z.1 + Lm z.1) * P z.1 z.2
        ∂(g.volume.prod (tetradProductMeasure 3)) := by rfl

/-- **Intrinsic fiber-expectation PLCB action (`\eqref{eq:unconstraint}`, Eq. `(6.4)` RHS)**:
`∫_M ⟨(-1 / κ) R + L_m⟩_L ∂g.volume`. -/
def plcbFiberAction {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g}
    (κ : ℝ) (R_scal Lm : M → ℝ) (μ : ∀ x : M, Measure (PastLightConeFiber τ x)) : ℝ :=
  ∫ x : M, (∫ _ : PastLightConeFiber τ x, ((-1 / κ) * R_scal x + Lm x) ∂μ x) ∂g.volume

theorem plcbFiberAction_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} (κ : ℝ) (R_scal Lm : M → ℝ)
    (μ : ∀ x : M, Measure (PastLightConeFiber τ x)) :
    plcbFiberAction κ R_scal Lm μ =
      ∫ x : M, (∫ _ : PastLightConeFiber τ x, ((-1 / κ) * R_scal x + Lm x) ∂μ x) ∂g.volume := by
  rfl

/-- **Scalar modified-measure spacetime action (`\eqref{eq:mmtaction}`, Eq. `(6.7)`)**:
`∫_M ((-1 / κ) R + L_m) χ(x) ∂g.volume`. -/
def mmtScalarAction (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ)
    (R_scal Lm χ : M → ℝ) : ℝ :=
  ∫ x : M, ((-1 / κ) * R_scal x + Lm x) * χ x ∂g.volume

theorem mmtScalarAction_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ)
    (R_scal Lm χ : M → ℝ) :
    mmtScalarAction g κ R_scal Lm χ =
      ∫ x : M, ((-1 / κ) * R_scal x + Lm x) * χ x ∂g.volume := by rfl

/-- Integrating a base-point Lagrangian over each PLCB fiber reduces `plcbFiberAction` directly
to `mmtScalarAction` with `χ = fiberStateDensity μ`. -/
theorem plcbFiberAction_eq_mmtScalarAction {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} (κ : ℝ) (R_scal Lm : M → ℝ)
    (μ : ∀ x : M, Measure (PastLightConeFiber τ x)) :
    plcbFiberAction κ R_scal Lm μ = mmtScalarAction g κ R_scal Lm (fiberStateDensity μ) := by
  rw [plcbFiberAction_def, mmtScalarAction_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm, fiberStateDensity_def]

/-- **PLCB-to-MMT Fubini action reduction (`\eqref{eq:unconstraint}`–`\eqref{eq:mmtaction}`,
Eqs. `(6.5)`–`(6.7)`)**: integrating over the null-cone fiber coordinates `(λ, k)` reduces
`plcbAction` to `mmtScalarAction` with `χ(x) = gravitationalStateDensity P x`. -/
theorem plcbAction_eq_mmtScalarAction (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (κ : ℝ) (R_scal Lm : M → ℝ) {P : M → RadialSphere → ℝ}
    (h_int : Integrable (fun z : M × RadialSphere ↦ ((-1 / κ) * R_scal z.1 + Lm z.1) * P z.1 z.2)
      (g.volume.prod (tetradProductMeasure 3))) :
    plcbAction g κ R_scal Lm P =
      mmtScalarAction g κ R_scal Lm (gravitationalStateDensity P) := by
  have _ : SigmaFinite (tetradProductMeasure 3) := sigmaFinite_tetradProductMeasure
  rw [plcbAction_def, integral_prod _ h_int, mmtScalarAction_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_const_mul, gravitationalStateDensity_def]

/-- **Equivalence with the 3-form potential MMT action (`\eqref{eq:mmtaction}` RHS)**: when
`gravitationalStateDensity P` matches `modifiedMeasureRatio g o (mextDeriv A)`, `plcbAction`
equals `mmtFormAction o κ R_scal Lm A`. -/
theorem plcbAction_eq_mmtFormAction
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (κ : ℝ) {R_scal Lm : M → ℝ}
    (hR : Continuous R_scal) (hLm : Continuous Lm) {A : RoughForm I M ℝ 3}
    (hA : IsSmoothForm I 1 A)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ) (TauCeti.mextDeriv A)))
    {P : M → RadialSphere → ℝ}
    (h_int : Integrable (fun z : M × RadialSphere ↦ ((-1 / κ) * R_scal z.1 + Lm z.1) * P z.1 z.2)
      (g.volume.prod (tetradProductMeasure 3)))
    (hχ : gravitationalStateDensity P = modifiedMeasureRatio g o (TauCeti.mextDeriv A)) :
    plcbAction g κ R_scal Lm P = mmtFormAction o κ R_scal Lm A := by
  rw [plcbAction_eq_mmtScalarAction g κ R_scal Lm h_int, hχ, mmtScalarAction_def,
    mmtFormAction_eq_integral_modifiedMeasureRatio g o κ hR hLm hA hc]

/-- Linearity of `gravitationalStateDensity` under state perturbations `P + δP`. -/
theorem gravitationalStateDensity_add {X : Type*} {P δP : X → RadialSphere → ℝ} {x : X}
    (hP : Integrable (P x) (tetradProductMeasure 3))
    (hδP : Integrable (δP x) (tetradProductMeasure 3)) :
    gravitationalStateDensity (fun y q ↦ P y q + δP y q) x =
      gravitationalStateDensity P x + gravitationalStateDensity δP x :=
  integral_add hP hδP

/-- **State variation of the PLCB action (`\eqref{eq:unconstraintvariation}`–
`\eqref{eq:mmtactionvariation}`, Eqs. `(6.8)`–`(6.10)`)**: varying `P ↦ P + δP` induces the
modified-measure variation `χ ↦ χ + δχ` with `δχ = gravitationalStateDensity δP`. -/
theorem plcbAction_add_variation (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (κ : ℝ) (R_scal Lm : M → ℝ) {P δP : M → RadialSphere → ℝ}
    (hP_prod : Integrable (fun z : M × RadialSphere ↦ ((-1 / κ) * R_scal z.1 + Lm z.1) * P z.1 z.2)
      (g.volume.prod (tetradProductMeasure 3)))
    (hδP_prod : Integrable (fun z : M × RadialSphere ↦
      ((-1 / κ) * R_scal z.1 + Lm z.1) * δP z.1 z.2) (g.volume.prod (tetradProductMeasure 3)))
    (hP_fib : ∀ x, Integrable (P x) (tetradProductMeasure 3))
    (hδP_fib : ∀ x, Integrable (δP x) (tetradProductMeasure 3)) :
    plcbAction g κ R_scal Lm (fun x q ↦ P x q + δP x q) =
      mmtScalarAction g κ R_scal Lm
        (fun x ↦ gravitationalStateDensity P x + gravitationalStateDensity δP x) ∧
    plcbAction g κ R_scal Lm (fun x q ↦ P x q + δP x q) - plcbAction g κ R_scal Lm P =
      mmtScalarAction g κ R_scal Lm (gravitationalStateDensity δP) := by
  have _ : SigmaFinite (tetradProductMeasure 3) := sigmaFinite_tetradProductMeasure
  have hsum_fn : (fun z : M × RadialSphere ↦
      ((-1 / κ) * R_scal z.1 + Lm z.1) * (P z.1 z.2 + δP z.1 z.2)) =
      fun z : M × RadialSphere ↦ ((-1 / κ) * R_scal z.1 + Lm z.1) * P z.1 z.2 +
        ((-1 / κ) * R_scal z.1 + Lm z.1) * δP z.1 z.2 := by
    ext z; ring
  have hsum_prod : Integrable (fun z : M × RadialSphere ↦
      ((-1 / κ) * R_scal z.1 + Lm z.1) * (P z.1 z.2 + δP z.1 z.2))
      (g.volume.prod (tetradProductMeasure 3)) := by
    rw [hsum_fn]; exact hP_prod.add hδP_prod
  have h1 : plcbAction g κ R_scal Lm (fun x q ↦ P x q + δP x q) =
      mmtScalarAction g κ R_scal Lm
        (fun x ↦ gravitationalStateDensity P x + gravitationalStateDensity δP x) := by
    rw [plcbAction_eq_mmtScalarAction g κ R_scal Lm hsum_prod, mmtScalarAction_def,
      mmtScalarAction_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [gravitationalStateDensity_add (hP_fib x) (hδP_fib x)]
  refine ⟨h1, ?_⟩
  rw [plcbAction_def g κ R_scal Lm (fun x q ↦ P x q + δP x q), hsum_fn,
    integral_add hP_prod hδP_prod, ← plcbAction_def, ← plcbAction_def,
    plcbAction_eq_mmtScalarAction g κ R_scal Lm hδP_prod]
  ring

private def unitShellDensity (q : RadialSphere) : ℝ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (4 * Real.pi)⁻¹) q.1.1

private theorem integrable_and_integral_unitShellDensity :
    Integrable unitShellDensity (tetradProductMeasure 3) ∧
      ∫ q, unitShellDensity q ∂tetradProductMeasure 3 = 1 := by
  let μIoi : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
  have _ : SigmaFinite μIoi := by
    refine SigmaFinite.of_map _ continuous_subtype_val.aemeasurable ?_
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap]; infer_instance
  let f_rad : Set.Ioi (0 : ℝ) → ℝ :=
    fun lam ↦ (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (4 * Real.pi)⁻¹) lam.1
  have hf_full : Integrable ((Set.Ioc (0 : ℝ) 1).indicator fun _ ↦ (4 * Real.pi)⁻¹) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hf_rad : Integrable f_rad μIoi :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hf_full.integrableOn
  have h1_sph : Integrable (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (1 : ℝ))
      (sphericalSurfaceMeasure 3) := integrable_const 1
  have hprod_eq : unitShellDensity = fun q : RadialSphere ↦ f_rad q.1 * (1 : ℝ) := by
    ext q; simp [unitShellDensity, f_rad]
  refine ⟨by rw [tetradProductMeasure_def, hprod_eq]; exact hf_rad.mul_prod h1_sph, ?_⟩
  rw [tetradProductMeasure_def, hprod_eq, integral_prod_mul f_rad (fun _ ↦ (1 : ℝ))]
  dsimp only [f_rad]
  rw [integral_subtype_comap measurableSet_Ioi
      (fun y ↦ (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (4 * Real.pi)⁻¹) y),
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2 Set.Ioc_subset_Ioi_self,
    setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul, integral_const,
    Measure.real_def, sphericalSurfaceMeasure_univ_fin3_toReal, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (by positivity)]

/-- Any scalar field `χ : M → ℝ` (and any integrable product weight) can be realized as
`gravitationalStateDensity δP` of a PLCB coordinate density `δP : M → RadialSphere → ℝ`. -/
theorem exists_plcbDensity_of_scalar (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (χ : M → ℝ) :
    ∃ δP : M → RadialSphere → ℝ,
      (∀ x, Integrable (δP x) (tetradProductMeasure 3)) ∧
      gravitationalStateDensity δP = χ ∧
      (∀ f : M → ℝ, Integrable (fun x ↦ f x * χ x) g.volume →
        Integrable (fun z : M × RadialSphere ↦ f z.1 * δP z.1 z.2)
          (g.volume.prod (tetradProductMeasure 3))) := by
  obtain ⟨hunit_int, hunit_one⟩ := integrable_and_integral_unitShellDensity
  refine ⟨fun y q ↦ χ y * unitShellDensity q, fun y ↦ hunit_int.const_mul (χ y), ?_, ?_⟩
  · ext y; rw [gravitationalStateDensity_def, integral_const_mul, hunit_one, mul_one]
  · intro f hf
    rw [show (fun z : M × RadialSphere ↦ f z.1 * (χ z.1 * unitShellDensity z.2)) =
        fun z ↦ (f z.1 * χ z.1) * unitShellDensity z.2 by ext z; ring]
    exact hf.mul_prod hunit_int

private theorem integral_pos_of_continuous_nonneg_pos
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hcont : Continuous φ) (hnn : ∀ x, 0 ≤ φ x) (hint : Integrable φ g.volume)
    (x₀ : M) (hpos : 0 < φ x₀) : 0 < ∫ x, φ x ∂g.volume := by
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  exact ((isOpen_Ioi.preimage hcont).measure_pos g.volume ⟨x₀, hpos⟩).trans_le
    (measure_mono fun x hx ↦ ne_of_gt hx)

/-- **Volume-constrained scalar Euler-Lagrange lemma**: if `f : M → ℝ` is continuous and
`∫_M f δχ ∂g.volume = 0` for every continuous compactly supported `δχ` with `∫_M δχ ∂g.volume = 0`,
then `f` is constant on `M`. -/
theorem eq_const_of_volumeConstrained_scalarVariation [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {f : M → ℝ} (hf : Continuous f)
    (hstat : ∀ δχ : M → ℝ, Continuous δχ → HasCompactSupport δχ →
      ∫ x, δχ x ∂g.volume = 0 → ∫ x, f x * δχ x ∂g.volume = 0)
    (x₁ x₂ : M) : f x₁ = f x₂ := by
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  suffices hle : ∀ a b : M, ¬ f a < f b by
    exact le_antisymm (not_lt.1 (hle x₂ x₁)) (not_lt.1 (hle x₁ x₂))
  intro a b hab
  let m : ℝ := (f a + f b) / 2
  obtain ⟨b₁, -, hb₁⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) a).mem_iff.1
    ((isOpen_Iio.preimage hf).mem_nhds (show f a < m by dsimp [m]; linarith))
  obtain ⟨b₂, -, hb₂⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) b).mem_iff.1
    ((isOpen_Ioi.preimage hf).mem_nhds (show m < f b by dsimp [m]; linarith))
  have hb₁_int : Integrable (b₁ : M → ℝ) g.volume :=
    b₁.continuous.integrable_of_hasCompactSupport b₁.hasCompactSupport
  have hb₂_int : Integrable (b₂ : M → ℝ) g.volume :=
    b₂.continuous.integrable_of_hasCompactSupport b₂.hasCompactSupport
  let I₁ : ℝ := ∫ x, b₁ x ∂g.volume
  let I₂ : ℝ := ∫ x, b₂ x ∂g.volume
  have hI₁_pos : 0 < I₁ := integral_pos_of_continuous_nonneg_pos g b₁.continuous
    (fun _ ↦ b₁.nonneg) hb₁_int a (by rw [b₁.eq_one]; exact zero_lt_one)
  have hI₂_pos : 0 < I₂ := integral_pos_of_continuous_nonneg_pos g b₂.continuous
    (fun _ ↦ b₂.nonneg) hb₂_int b (by rw [b₂.eq_one]; exact zero_lt_one)
  let δχ : M → ℝ := fun x ↦ I₁ * b₂ x - I₂ * b₁ x
  have hδχ_cont : Continuous δχ :=
    (continuous_const.mul b₂.continuous).sub (continuous_const.mul b₁.continuous)
  have hδχ_supp : HasCompactSupport δχ :=
    b₂.hasCompactSupport.mul_left.sub b₁.hasCompactSupport.mul_left
  have hδχ_int : Integrable δχ g.volume := (hb₂_int.const_mul I₁).sub (hb₁_int.const_mul I₂)
  have hδχ_zero : ∫ x, δχ x ∂g.volume = 0 := by
    change ∫ x, (I₁ * b₂ x - I₂ * b₁ x) ∂g.volume = 0
    rw [integral_sub (hb₂_int.const_mul I₁) (hb₁_int.const_mul I₂),
      integral_const_mul, integral_const_mul]; dsimp only [I₁, I₂]; ring
  have hfδχ_int : Integrable (fun x ↦ f x * δχ x) g.volume :=
    (hf.mul hδχ_cont).integrable_of_hasCompactSupport hδχ_supp.mul_left
  have hvanish : ∫ x, (f x - m) * δχ x ∂g.volume = 0 := by
    rw [show (fun x ↦ (f x - m) * δχ x) = fun x ↦ f x * δχ x - m * δχ x by ext x; ring,
      integral_sub hfδχ_int (hδχ_int.const_mul m), hstat δχ hδχ_cont hδχ_supp hδχ_zero,
      integral_const_mul, hδχ_zero, mul_zero, sub_zero]
  let ψ₂ : M → ℝ := fun x ↦ (f x - m) * b₂ x
  let ψ₁ : M → ℝ := fun x ↦ (m - f x) * b₁ x
  have hψ₂_cont : Continuous ψ₂ := (hf.sub continuous_const).mul b₂.continuous
  have hψ₁_cont : Continuous ψ₁ := (continuous_const.sub hf).mul b₁.continuous
  have hψ₂_int : Integrable ψ₂ g.volume :=
    hψ₂_cont.integrable_of_hasCompactSupport b₂.hasCompactSupport.mul_left
  have hψ₁_int : Integrable ψ₁ g.volume :=
    hψ₁_cont.integrable_of_hasCompactSupport b₁.hasCompactSupport.mul_left
  have hψ₂_nn : ∀ x, 0 ≤ ψ₂ x := fun x ↦ by
    by_cases hx : x ∈ tsupport (b₂ : M → ℝ)
    · exact mul_nonneg (sub_nonneg.2 (hb₂ hx).le) b₂.nonneg
    · simp [ψ₂, image_eq_zero_of_notMem_tsupport hx]
  have hψ₁_nn : ∀ x, 0 ≤ ψ₁ x := fun x ↦ by
    by_cases hx : x ∈ tsupport (b₁ : M → ℝ)
    · exact mul_nonneg (sub_nonneg.2 (hb₁ hx).le) b₁.nonneg
    · simp [ψ₁, image_eq_zero_of_notMem_tsupport hx]
  have hψ₂_pos : 0 < ∫ x, ψ₂ x ∂g.volume :=
    integral_pos_of_continuous_nonneg_pos g hψ₂_cont hψ₂_nn hψ₂_int b
      (by dsimp only [ψ₂]; rw [b₂.eq_one, mul_one]; dsimp [m]; linarith)
  have hψ₁_nonneg : 0 ≤ ∫ x, ψ₁ x ∂g.volume := integral_nonneg hψ₁_nn
  rw [show (fun x ↦ (f x - m) * δχ x) = fun x ↦ I₁ * ψ₂ x + I₂ * ψ₁ x by
      ext x; dsimp only [δχ, ψ₂, ψ₁]; ring,
    integral_add (hψ₂_int.const_mul I₁) (hψ₁_int.const_mul I₂),
    integral_const_mul, integral_const_mul] at hvanish
  nlinarith

/-- **Volume-constrained PLCB Euler-Lagrange stationarity (`main.tex` L497)**: if
`(-1 / κ) R + L_m` is continuous on `M` and the PLCB variation vanishes for every product-integrable
variation `δP` whose induced state-density variation `δχ` has compact support and zero total
`g.volume` integral, then `(-1 / κ) R + L_m` equals an integration constant `M_const` everywhere
on `M`. -/
theorem eq_const_of_volumeConstrained_plcbVariation [T2Space M] [Nonempty M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) {R_scal Lm : M → ℝ}
    (hR : Continuous R_scal) (hLm : Continuous Lm)
    (hstat : ∀ δP : M → RadialSphere → ℝ,
      Integrable (fun z : M × RadialSphere ↦ ((-1 / κ) * R_scal z.1 + Lm z.1) * δP z.1 z.2)
        (g.volume.prod (tetradProductMeasure 3)) →
      Continuous (gravitationalStateDensity δP) →
      HasCompactSupport (gravitationalStateDensity δP) →
      ∫ x, gravitationalStateDensity δP x ∂g.volume = 0 →
      mmtScalarAction g κ R_scal Lm (gravitationalStateDensity δP) = 0) :
    ∃ M_const : ℝ, ∀ x : M, (-1 / κ) * R_scal x + Lm x = M_const := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let f : M → ℝ := fun x ↦ (-1 / κ) * R_scal x + Lm x
  have hf : Continuous f := (continuous_const.mul hR).add hLm
  refine ⟨f x₀, fun x ↦ eq_const_of_volumeConstrained_scalarVariation g hf
    (fun δχ hcont hsupp h0 ↦ ?_) x x₀⟩
  obtain ⟨δP, -, hχ_eq, hprod⟩ := exists_plcbDensity_of_scalar g δχ
  have hfδχ_int : Integrable (fun y ↦ f y * δχ y) g.volume :=
    (hf.mul hcont).integrable_of_hasCompactSupport hsupp.mul_left
  have hres := hstat δP (hprod f hfδχ_int) (hχ_eq.symm ▸ hcont) (hχ_eq.symm ▸ hsupp)
    (hχ_eq.symm ▸ h0)
  rwa [hχ_eq, mmtScalarAction_def] at hres

end SpacetimeIntegration

end PLCBModifiedMeasure

end Papers.arxiv_2407_13317
end
