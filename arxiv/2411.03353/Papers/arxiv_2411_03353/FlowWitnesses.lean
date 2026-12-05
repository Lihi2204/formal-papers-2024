module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "Evolution of
   Functionals Under Extended Ricci Flow", arXiv:2411.03353, https://arxiv.org/abs/2411.03353.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03353.DeTurckRicciEvolution
public import Papers.arxiv_2411_03353.FunctionalEvolution
public import PaperLib.Geometry.GeometricFlowsMinMax.MetricLimit
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Intended-Domain Non-Vacuity Witnesses and Formalization Notes Counterexamples

This module provides:

1. **Compact boundaryless curved joint witness on the shrinking round 2-sphere** (`Sphere2`,
   `sphereFlowMetric`, `isSmoothExtendedRicciFlowOn_sphereFlow`,
   `isSmoothDeTurckExtendedRicciFlowOn_sphereFlow`, and `sphereFlow_joint_witness`):
   an explicit closed-form solution on $S^2 = \{x \in \mathbb{R}^3 : \|x\| = 1\}$ over
   $U = (-\infty, \tfrac{1}{4})$ with $g(r) = (1 - 2r) g_{S^2}$, $\Phi \equiv 0$, and
   $u(r, x) = 1 - 2r > 0$ ($a = 0, B = 1$) that simultaneously satisfies
   `IsSmoothExtendedRicciFlowOn`, `IsSmoothDeTurckExtendedRicciFlowOn`, $u > 0$, and
   $\partial_r u = -F$, with strictly positive curvature $S(0) = 2 > 0$, $\partial_t S(0) = 4 > 0$,
   $F(0) = 2 > 0$, and strictly negative volume-coupled functional derivative
   $\frac{d}{dt}\bigl(\frac{1}{6}\int_{S^2} F^6 \, d\mu_{g(t)}\bigr)\big|_{t=0}
   = -\frac{64}{3}\,\mathrm{Vol}(S^2) < 0$.
2. **Non-zero scalar-gradient extended Ricci flow witness on $\mathbb{R}$**
   (`lineFlowMetric`, `isSmoothExtendedRicciFlowOn_lineFlow`, `lineFlow_gradNormSq_at_zero`):
   $g(r) = (1 + 2r) g_{\mathbb{R}}$ with $\Phi(r, x) = x$ on $U = (-\tfrac{1}{4}, \infty)$ solves
   Bernard List's extended Ricci flow globally with $\|\nabla\Phi\|_{g(0)}^2 = 1 \neq 0$.
3. **Machine-checked counterexample theorems for all four source-paper calculation discrepancies**
   documented in `README.md#formalization-notes` (under standard Lean axioms):
   - `errata_item7_laplaceBeltrami_timeDependent_counterexample` (`main.tex` line 57),
   - `errata_thm1_ricciEvolution_counterexample` (`main.tex` lines 71–74),
   - `errata_thm2_thm3_extendedScalarEvolution_counterexample` (`main.tex` lines 414, 581, 587,
     593),
   - `errata_thm2_thm3_laplacianTimeDeriv_christoffel_counterexample` (`main.tex` lines 392, 402,
     424, 504, 547, 556, 598, 686).
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_2411_03353

/-- Typeclass witness `dim ℝ ℝ³ = 2 + 1` enabling round-sphere geometry on `Sphere2`. -/
local instance instFactFinrankSphere2 : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

/-! ### 1. Compact Boundaryless Joint Witness on the Shrinking Round 2-Sphere -/

section SphereWitness

/-- Type alias for the unit 2-sphere in `ℝ³`. -/
abbrev Sphere2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The smooth round metric on the unit 2-sphere `S²`. -/
def sphereBaseMetric :
    ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Sphere2 ↦ TangentSpace (𝓡 2) x) :=
  (sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE le_top

private theorem sphereBaseMetric_inner_eq
    (y : Sphere2) (v w : TangentSpace (𝓡 2) y) :
    sphereBaseMetric.inner y v w = inner ℝ v w := by
  rw [sphereBaseMetric, ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner,
    ← inner_tangentSpace_sphere]

/-- Positive time-dependent scale factor `1 - 2r` on `(-∞, 1/2)` (clamped to `1` for `r ≥ 1/2`). -/
def sphereScale (r : ℝ) : ℝ :=
  if r < 1 / 2 then 1 - 2 * r else 1

/-- `sphereScale r` is strictly positive for all `r : ℝ`. -/
theorem sphereScale_pos (r : ℝ) : 0 < sphereScale r := by
  dsimp only [sphereScale]; split_ifs <;> linarith

/-- Shrinking round 2-sphere metric family `g(r) = (1 - 2r) g_{S²}` for `r < 1/2`. -/
def sphereFlowMetric (r : ℝ) :
    ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Sphere2 ↦ TangentSpace (𝓡 2) x) :=
  metricRescaleConst sphereBaseMetric (sphereScale_pos r)

/-- Zero scalar field `Φ(r, x) = 0` on `S²`. -/
def sphereZeroPhi : ℝ → Sphere2 → ℝ := fun _ _ ↦ 0

/-- Positive test function `u(r, x) = sphereScale r` on `S²`. -/
def spherePosU : ℝ → Sphere2 → ℝ := fun r _ ↦ sphereScale r

private theorem contMDiffOn_const_metricFamily
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (g₀.inner q.2))
      (Set.univ ×ˢ Set.univ) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  have hsnd : ContMDiff (𝓘(ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M) := contMDiff_snd
  have hsl := ((contMDiff_innerSL (I := I) (M := M)).comp hsnd).contMDiffOn
    (s := Set.univ ×ˢ Set.univ)
  refine hsl.congr fun q _ ↦ congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2) ?_
  ext v w
  exact (g₀.inner_eq q.2 v w).symm

private theorem contDiffOn_sphereScale : ContDiffOn ℝ ∞ sphereScale (Iio (1 / 4 : ℝ)) := by
  have haff : ContDiffOn ℝ ∞ (fun r : ℝ ↦ (1 : ℝ) - (2 : ℝ) * r) (Iio (1 / 4 : ℝ)) :=
    contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)
  refine haff.congr fun r hr ↦ ?_
  have hr2 : r < 1 / 2 := by linarith [mem_Iio.mp hr]
  simp only [sphereScale, hr2, ↓reduceIte]

private theorem connDiff_metricRescaleConst_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) (u v : TangentSpace I x) :
    connDiff (metricRescaleConst g₀ hc) g₀ x u v = 0 := by
  obtain ⟨Y, hY_sm, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hY_md : MDiffAt (T% Y) x := (hY_sm x).mdifferentiableAt (by simp)
  rw [← hYx, connDiff_apply_section (metricRescaleConst g₀ hc) g₀ hY_md u]
  set gc := metricRescaleConst g₀ hc
  have h1 : gc.toNondegenerateMetric.leviCivitaConnection Y x u =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gc.toRiemannianMetric⟩;
        leviCivitaConnection I M Y x u) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨gc.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle gc
    exact gc.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun z a b ↦ gc.toNondegenerateMetric_apply z a b) hY_md u
  have h2 : g₀.toNondegenerateMetric.leviCivitaConnection Y x u =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩;
        leviCivitaConnection I M Y x u) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g₀
    exact g₀.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (fun z a b ↦ g₀.toNondegenerateMetric_apply z a b) hY_md u
  rw [h1, h2]
  dsimp only [gc]
  rw [leviCivitaConnection_metricRescaleConst_apply g₀ hc hY_md u, sub_self]

private theorem deTurckField_metricRescaleConst_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    deTurckField (metricRescaleConst g₀ hc) g₀ x = 0 := by
  rw [deTurckField_eq_sum_basis (metricRescaleConst g₀ hc) g₀ x
    (finBasis ℝ (TangentSpace I x))]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  rw [connDiff_metricRescaleConst_eq_zero g₀ hc x, smul_zero]

/-- **Shrinking round 2-sphere solves Bernard List's extended Ricci flow** on `(-∞, 1/4)`. -/
theorem isSmoothExtendedRicciFlowOn_sphereFlow :
    IsSmoothExtendedRicciFlowOn sphereFlowMetric sphereZeroPhi (Iio (1 / 4 : ℝ)) where
  smooth_g :=
    contMDiffOn_metricRescaleConst_family
      (g := fun _ ↦ sphereBaseMetric) (tmap := id) (smap := sphereScale)
      (contMDiffOn_const_metricFamily sphereBaseMetric)
      contDiffOn_id (mapsTo_univ _ _) contDiffOn_sphereScale sphereScale_pos
  smooth_phi := contMDiffOn_const
  deriv_g t ht x u v := by
    have ht2 : t < 1 / 2 := by linarith [mem_Iio.mp ht]
    have hev : (fun τ ↦ (sphereFlowMetric τ).inner x u v) =ᶠ[𝓝 t]
        fun τ ↦ (1 - 2 * τ) * sphereBaseMetric.inner x u v := by
      filter_upwards [isOpen_Iio.mem_nhds ht2] with τ hτ
      have hτ2 : τ < 1 / 2 := mem_Iio.mp hτ
      rw [sphereFlowMetric, metricRescaleConst_inner]
      simp only [sphereScale, hτ2, ↓reduceIte]
    have hd_aff : HasDerivAt (fun τ : ℝ ↦ (1 - 2 * τ) * sphereBaseMetric.inner x u v)
        (-2 * sphereBaseMetric.inner x u v) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_id t).const_mul 2)).mul_const _).congr_deriv ?_
      ring
    refine (hd_aff.congr_of_eventuallyEq hev).congr_deriv ?_
    congr 1
    have hric_base : metricRicciCLM sphereBaseMetric x u v = sphereBaseMetric.inner x u v := by
      rw [metricRicciCLM_eq_ricciTensorCLM sphereBaseMetric sphereBaseMetric_inner_eq x,
        ricciTensorCLM_apply, ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2),
        Nat.cast_ofNat, sphereBaseMetric_inner_eq x u v]
      ring
    have hric_flow :
        (let _ := RiemannianBundle.mk (sphereFlowMetric t).toRiemannianMetric
         let _ := Bundle.instIsContMDiffRiemannianBundle (sphereFlowMetric t)
         (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor x u v) =
        metricRicciCLM (sphereFlowMetric t) x u v := by
      let _ := RiemannianBundle.mk (sphereFlowMetric t).toRiemannianMetric
      let _ := Bundle.instIsContMDiffRiemannianBundle (sphereFlowMetric t)
      rw [metricRicciCLM_eq_ricciTensorCLM (sphereFlowMetric t) (fun _ _ _ ↦ rfl) x,
        ricciTensorCLM_apply]
    have hric_inv : metricRicciCLM (sphereFlowMetric t) x u v =
        metricRicciCLM sphereBaseMetric x u v :=
      congrArg (fun T : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ ↦ T u v)
        (metricRicciCLM_metricRescaleConst sphereBaseMetric (sphereScale_pos t) x)
    have hric_eq :
        (let _ := RiemannianBundle.mk (sphereFlowMetric t).toRiemannianMetric
         let _ := Bundle.instIsContMDiffRiemannianBundle (sphereFlowMetric t)
         (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor x u v) =
        sphereBaseMetric.inner x u v :=
      hric_flow.trans (hric_inv.trans hric_base)
    let _ := RiemannianBundle.mk (sphereFlowMetric t).toRiemannianMetric
    let _ := Bundle.instIsContMDiffRiemannianBundle (sphereFlowMetric t)
    rw [extendedRicciTensor_apply]
    have hd0 : mvfderiv (𝓡 2) (sphereZeroPhi t) x = 0 := mvfderiv_const (c := (0 : ℝ))
    rw [hd0, zero_apply, zero_mul, sub_zero]
    exact hric_eq.symm
  deriv_phi t _ x := by
    let _ := RiemannianBundle.mk (sphereFlowMetric t).toRiemannianMetric
    let _ := Bundle.instIsContMDiffRiemannianBundle (sphereFlowMetric t)
    have h0 : laplaceBeltrami (𝓡 2) (sphereZeroPhi t) x = 0 := by
      have hz : sphereZeroPhi t = (0 : Sphere2 → ℝ) := rfl
      rw [hz, laplaceBeltrami_zero (𝓡 2) x]
    exact (hasDerivAt_const t (0 : ℝ)).congr_deriv h0.symm

/-- **Shrinking round 2-sphere solves the DeTurck-modified extended Ricci flow** on `(-∞, 1/4)`
relative to `sphereBaseMetric`. -/
theorem isSmoothDeTurckExtendedRicciFlowOn_sphereFlow :
    IsSmoothDeTurckExtendedRicciFlowOn sphereBaseMetric sphereFlowMetric sphereZeroPhi
      (Iio (1 / 4 : ℝ)) where
  smooth_g := isSmoothExtendedRicciFlowOn_sphereFlow.smooth_g
  smooth_phi := isSmoothExtendedRicciFlowOn_sphereFlow.smooth_phi
  deriv_g t ht x u v := by
    have hW : deTurckField (sphereFlowMetric t) sphereBaseMetric = fun _ ↦ 0 :=
      funext fun y ↦ deTurckField_metricRescaleConst_eq_zero sphereBaseMetric (sphereScale_pos t) y
    rw [hW, lieDerivMetric_zero, add_zero]
    exact isSmoothExtendedRicciFlowOn_sphereFlow.deriv_g t ht x u v
  deriv_phi t ht x := by
    dsimp only [sphereFlowMetric]
    rw [deTurckField_metricRescaleConst_eq_zero sphereBaseMetric (sphereScale_pos t) x,
      map_zero, add_zero]
    exact isSmoothExtendedRicciFlowOn_sphereFlow.deriv_phi t ht x

private theorem sphereFlow_extendedScalar_eq {r : ℝ} (hr : r ∈ Iio (1 / 4 : ℝ)) (x : Sphere2) :
    metricExtendedScalarCurvature (𝓡 2) (sphereFlowMetric r) (sphereZeroPhi r) x =
      (1 - 2 * r)⁻¹ * 2 := by
  rw [metricExtendedScalarCurvature_eq_sub, sphereFlowMetric,
    metricScalarCurvature_metricRescaleConst sphereBaseMetric (sphereScale_pos r) x]
  have hsc0 : metricScalarCurvature sphereBaseMetric x = 2 := by
    rw [metricScalarCurvature_eq_scalarCurvature sphereBaseMetric
      (fun y a c ↦ sphereBaseMetric_inner_eq y a c) x,
      scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2), Nat.cast_ofNat]
    ring
  have hgr0 : metricGradNormSq (metricRescaleConst sphereBaseMetric (sphereScale_pos r))
      (sphereZeroPhi r) x = 0 := by
    rw [metricGradNormSq_def]
    let _ : RiemannianBundle (fun y : Sphere2 ↦ TangentSpace (𝓡 2) y) :=
      ⟨(metricRescaleConst sphereBaseMetric (sphereScale_pos r)).toRiemannianMetric⟩
    change ‖mgradient (𝓡 2) (fun _ : Sphere2 ↦ (0 : ℝ)) x‖ ^ 2 = 0
    rw [mgradient_const, Pi.zero_apply, norm_zero, sq, mul_zero]
  have hr2 : r < 1 / 2 := by linarith [mem_Iio.mp hr]
  rw [hsc0, hgr0, sub_zero]
  simp only [sphereScale, hr2, ↓reduceIte]

private theorem sphereFlow_metricFunctionalF_eq {r : ℝ} (hr : r ∈ Iio (1 / 4 : ℝ)) (x : Sphere2) :
    metricFunctionalF (𝓡 2) (sphereFlowMetric r) 0 1 (sphereZeroPhi r) (spherePosU r) x = 2 := by
  rw [metricFunctionalF_def, sphereFlow_extendedScalar_eq hr x]
  have hlap0 : metricLaplaceBeltrami (𝓡 2) (sphereFlowMetric r) (spherePosU r) x = 0 := by
    rw [metricLaplaceBeltrami_def]
    let _ := RiemannianBundle.mk (sphereFlowMetric r).toRiemannianMetric
    let _ := Bundle.instIsContMDiffRiemannianBundle (sphereFlowMetric r)
    exact laplaceBeltrami_const (I := 𝓡 2) (c := sphereScale r) (x := x)
  have hr2 : r < 1 / 2 := by linarith [mem_Iio.mp hr]
  have hpos : 1 - 2 * r ≠ 0 := by linarith
  have hu : spherePosU r x = 1 - 2 * r := by simp only [spherePosU, sphereScale, hr2, ↓reduceIte]
  rw [hlap0, hu, neg_zero, zero_mul, zero_mul, add_zero, zero_add]
  field_simp [hpos]

/-- **Intended-domain joint non-vacuity witness on compact boundaryless `S²`**:
`sphereFlowMetric`, `sphereZeroPhi`, and `spherePosU` jointly satisfy all hypotheses of Theorems 1,
2, and 3 on `U = (-∞, 1/4)` at `t = 0`, with strictly positive extended scalar curvature `S = 2`,
strictly positive `∂_t S = 4`, strictly positive functional `F = 2`, and strictly negative full
volume-coupled functional derivative `d/dt ((1/6) ∫_{S²} F^6 dμ_{g(t)})|_{t=0} < 0`. -/
theorem sphereFlow_joint_witness :
    IsSmoothExtendedRicciFlowOn sphereFlowMetric sphereZeroPhi (Iio (1 / 4 : ℝ)) ∧
    IsSmoothDeTurckExtendedRicciFlowOn sphereBaseMetric sphereFlowMetric sphereZeroPhi
      (Iio (1 / 4 : ℝ)) ∧
    ContMDiffOn (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞ (uncurry spherePosU) (Iio (1 / 4 : ℝ) ×ˢ Set.univ) ∧
    (∀ r ∈ Iio (1 / 4 : ℝ), ∀ x : Sphere2, 0 < spherePosU r x) ∧
    (∀ x : Sphere2,
      metricExtendedScalarCurvature (𝓡 2) (sphereFlowMetric 0) (sphereZeroPhi 0) x = 2 ∧
      deriv (fun r ↦ metricExtendedScalarCurvature (𝓡 2) (sphereFlowMetric r)
        (sphereZeroPhi r) x) 0 = 4 ∧
      metricFunctionalF (𝓡 2) (sphereFlowMetric 0) 0 1 (sphereZeroPhi 0) (spherePosU 0) x = 2 ∧
      HasDerivAt (fun r ↦ spherePosU r x)
        (-metricFunctionalF (𝓡 2) (sphereFlowMetric 0) 0 1 (sphereZeroPhi 0) (spherePosU 0) x) 0) ∧
    ∃ c : ℝ, c < 0 ∧
      HasDerivAt
        (fun r ↦ (6 : ℝ)⁻¹ *
          ∫ x, metricFunctionalF (𝓡 2) (sphereFlowMetric r) 0 1
            (sphereZeroPhi r) (spherePosU r) x ^ 6
            ∂metricRiemannianVolume (𝓡 2) Sphere2 (sphereFlowMetric r))
        c 0 := by
  have h0_mem : (0 : ℝ) ∈ Iio (1 / 4 : ℝ) := by norm_num
  have hu_sm : ContMDiffOn (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
      (uncurry spherePosU) (Iio (1 / 4 : ℝ) ×ˢ Set.univ) :=
    (contMDiffOn_iff_contDiffOn.mpr contDiffOn_sphereScale).comp contMDiff_fst.contMDiffOn
      fun q hq ↦ hq.1
  have hgt0 : ∀ y (v w : TangentSpace (𝓡 2) y), (sphereFlowMetric 0).inner y v w = inner ℝ v w := by
    intro y v w
    have h0 : sphereScale 0 = 1 := by simp [sphereScale]
    rw [sphereFlowMetric, metricRescaleConst_inner, h0, one_mul, sphereBaseMetric_inner_eq]
  have hdu0 : ∀ x : Sphere2,
      HasDerivAt (fun r ↦ spherePosU r x)
        (-functionalF (𝓡 2) 0 1 (sphereZeroPhi 0) (spherePosU 0) x) 0 := by
    intro x
    have hF0 : functionalF (𝓡 2) 0 1 (sphereZeroPhi 0) (spherePosU 0) x = 2 := by
      rw [← metricFunctionalF_eq_functionalF (𝓡 2) (sphereFlowMetric 0) hgt0]
      exact sphereFlow_metricFunctionalF_eq h0_mem x
    rw [hF0]
    have hev : (fun r ↦ spherePosU r x) =ᶠ[𝓝 (0 : ℝ)] fun r ↦ 1 - 2 * r := by
      filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      have hr2 : r < 1 / 2 := mem_Iio.mp hr
      simp only [spherePosU, sphereScale, hr2, ↓reduceIte]
    exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul 2)).congr_deriv (by ring)).congr_of_eventuallyEq hev
  refine ⟨isSmoothExtendedRicciFlowOn_sphereFlow,
    isSmoothDeTurckExtendedRicciFlowOn_sphereFlow,
    hu_sm, fun r _ _ ↦ sphereScale_pos r, fun x ↦ ?_, ?_⟩
  · refine ⟨by simpa using sphereFlow_extendedScalar_eq h0_mem x, ?_,
      sphereFlow_metricFunctionalF_eq h0_mem x, ?_⟩
    · have hev : (fun r ↦ metricExtendedScalarCurvature (𝓡 2) (sphereFlowMetric r)
          (sphereZeroPhi r) x) =ᶠ[𝓝 (0 : ℝ)] fun r ↦ (1 - 2 * r)⁻¹ * 2 := by
        filter_upwards [isOpen_Iio.mem_nhds h0_mem] with r hr
        exact sphereFlow_extendedScalar_eq hr x
      have hd_explicit : HasDerivAt (fun r : ℝ ↦ (1 - 2 * r)⁻¹ * 2) 4 0 := by
        have hlin : HasDerivAt (fun r : ℝ ↦ 1 - 2 * r) (-2) 0 :=
          ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
            ((hasDerivAt_id (0 : ℝ)).const_mul 2)).congr_deriv (by ring)
        exact ((hlin.inv (by norm_num)).mul_const 2).congr_deriv (by norm_num)
      exact (hd_explicit.congr_of_eventuallyEq hev).deriv
    · rw [metricFunctionalF_eq_functionalF (𝓡 2) (sphereFlowMetric 0) hgt0]
      exact hdu0 x
  · have hint_deriv := hasDerivAt_integral_metricFunctionalF_pow (𝓡 2) 4 isOpen_Iio
      isSmoothExtendedRicciFlowOn_sphereFlow h0_mem hgt0 hu_sm (fun r _ _ ↦ sphereScale_pos r)
      0 1 hdu0
    have hF_const : functionalF (𝓡 2) 0 1 (sphereZeroPhi 0) (spherePosU 0) = fun _ ↦ 2 := by
      funext x
      rw [← metricFunctionalF_eq_functionalF (𝓡 2) (sphereFlowMetric 0) hgt0]
      exact sphereFlow_metricFunctionalF_eq h0_mem x
    have hS_const : extendedScalarCurvature (𝓡 2) (sphereZeroPhi 0) = fun _ ↦ 2 := by
      funext x
      rw [← metricExtendedScalarCurvature_eq_extendedScalarCurvature (𝓡 2)
        (sphereFlowMetric 0) hgt0]
      simpa using sphereFlow_extendedScalar_eq h0_mem x
    have hdS_const (x : Sphere2) :
        extendedScalarCurvatureFlowRHS (I := 𝓡 2) (sphereZeroPhi 0) x = 4 := by
      have hd1 := isSmoothExtendedRicciFlowOn_sphereFlow.hasDerivAt_extendedScalarCurvature_eq_rhs
        isOpen_Iio h0_mem hgt0 x
      have hev : (fun r ↦
          let _ := RiemannianBundle.mk (sphereFlowMetric r).toRiemannianMetric
          let _ := Bundle.instIsContMDiffRiemannianBundle (sphereFlowMetric r)
          extendedScalarCurvature (𝓡 2) (sphereZeroPhi r) x) =ᶠ[𝓝 (0 : ℝ)]
          fun r ↦ (1 - 2 * r)⁻¹ * 2 := by
        filter_upwards [isOpen_Iio.mem_nhds h0_mem] with r hr
        rw [← metricExtendedScalarCurvature_def]
        exact sphereFlow_extendedScalar_eq hr x
      have hlin : HasDerivAt (fun r : ℝ ↦ 1 - 2 * r) (-2) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          ((hasDerivAt_id (0 : ℝ)).const_mul 2)).congr_deriv (by ring)
      have hd2 := (((hlin.inv (by norm_num)).mul_const 2).congr_deriv
        (by norm_num : -(-2) / (1 - 2 * 0) ^ 2 * 2 = (4 : ℝ))).congr_of_eventuallyEq hev
      exact hd1.unique hd2
    have hu0 : spherePosU 0 = fun _ ↦ 1 := by
      funext x; simp [spherePosU, sphereScale]
    have _ : Nonempty Sphere2 := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    have hvol_pos : 0 < metricTotalVolume (𝓡 2) Sphere2 sphereBaseMetric :=
      metricTotalVolume_pos sphereBaseMetric
    refine ⟨-(64 / 3 : ℝ) * metricTotalVolume (𝓡 2) Sphere2 sphereBaseMetric,
      by nlinarith, ?_⟩
    have hcast6 : ((4 : ℕ) + 2 : ℝ) = 6 := by norm_num
    refine (hint_deriv.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      rw [hcast6])).congr_deriv ?_
    rw [hcast6, hF_const, hS_const, hu0]
    have hz1 : ∫ x : Sphere2, (2 : ℝ) ^ 4 * ‖mgradient (𝓡 2) (fun _ : Sphere2 ↦ (2 : ℝ)) x‖ ^ 2
        ∂riemannianVolume (𝓡 2) Sphere2 = 0 := by
      simp [mgradient_const]
    have hz2 : ∫ x : Sphere2, (2 : ℝ) ^ 4 * extendedRicciTensor (𝓡 2) (sphereZeroPhi 0) x
        (mgradient (𝓡 2) (fun _ : Sphere2 ↦ (2 : ℝ)) x)
        (mgradient (𝓡 2) (fun _ : Sphere2 ↦ (1 : ℝ)) x)
        ∂riemannianVolume (𝓡 2) Sphere2 = 0 := by
      simp [mgradient_const]
    have hz3 : ∫ x : Sphere2, (2 : ℝ) ^ (4 + 1) *
        inner ℝ (mgradient (𝓡 2) (fun _ : Sphere2 ↦ (2 : ℝ)) x)
          (mgradient (𝓡 2) (fun _ : Sphere2 ↦ (1 : ℝ)) x)
        ∂riemannianVolume (𝓡 2) Sphere2 = 0 := by
      simp [mgradient_const]
    have hint128 :
        ∫ _ : Sphere2, (2 : ℝ) ^ (4 + 2) * 2 ∂riemannianVolume (𝓡 2) Sphere2 =
          128 * metricTotalVolume (𝓡 2) Sphere2 sphereBaseMetric := by
      rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def,
        ← metricTotalVolume_eq_riemannianTotalVolume sphereBaseMetric
          (fun y a c ↦ sphereBaseMetric_inner_eq y a c)]
      ring
    have hint_rhs :
        ∫ x : Sphere2, (2 : ℝ) ^ (4 + 1) *
          (extendedScalarCurvatureFlowRHS (I := 𝓡 2) (sphereZeroPhi 0) x * 1)
          ∂riemannianVolume (𝓡 2) Sphere2 =
          128 * metricTotalVolume (𝓡 2) Sphere2 sphereBaseMetric := by
      have hcongr : (fun x : Sphere2 ↦ (2 : ℝ) ^ (4 + 1) *
          (extendedScalarCurvatureFlowRHS (I := 𝓡 2) (sphereZeroPhi 0) x * 1)) =
          fun _ ↦ (128 : ℝ) := by
        funext x; rw [hdS_const x]; norm_num
      rw [integral_congr_ae (Eventually.of_forall fun x ↦ congrFun hcongr x), integral_const,
        smul_eq_mul, ← riemannianTotalVolume_def,
        ← metricTotalVolume_eq_riemannianTotalVolume sphereBaseMetric
          (fun y a c ↦ sphereBaseMetric_inner_eq y a c)]
      ring
    rw [hz1, hz2, hz3, hint128, hint_rhs]
    ring

end SphereWitness

/-! ### 2. Non-Zero Scalar-Gradient Extended Ricci Flow Witness on `ℝ` -/

section LineWitness

/-- Standard Euclidean metric on `ℝ` packaged as a `C^∞` Riemannian metric. -/
def lineBaseMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x)

private theorem lineBaseMetric_inner_eq (y : ℝ) (u v : TangentSpace 𝓘(ℝ) y) :
    lineBaseMetric.inner y u v = inner ℝ u v :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner y u v

/-- Positive scale factor `1 + 2r` on `(-1/2, ∞)` (clamped to `1` for `r ≤ -1/2`). -/
def lineScale (r : ℝ) : ℝ :=
  if -1 / 2 < r then 1 + 2 * r else 1

/-- `lineScale r` is strictly positive for all `r : ℝ`. -/
theorem lineScale_pos (r : ℝ) : 0 < lineScale r := by
  dsimp only [lineScale]; split_ifs <;> linarith

/-- Expanding 1D metric family `g(r) = (1 + 2r) g_ℝ` for `r > -1/2`. -/
def lineFlowMetric (r : ℝ) :
    ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
  metricRescaleConst lineBaseMetric (lineScale_pos r)

/-- Linear scalar field `Φ(r, x) = x` with non-zero gradient on `ℝ`. -/
def lineLinearPhi : ℝ → ℝ → ℝ := fun _ x ↦ x

private lemma real_inner_eq_mul (a b : ℝ) : inner ℝ a b = a * b := by
  have h1 := real_inner_self_eq_norm_sq (a + b)
  have h2 := real_inner_self_eq_norm_sq (a - b)
  rw [Real.norm_eq_abs, sq_abs] at h1 h2
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm a b] at h1
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a b] at h2
  have hdiff : (a + b) ^ 2 - (a - b) ^ 2 = 4 * (a * b) := by ring
  linarith

private lemma curvatureTensor_real_standard (x : ℝ) (u v w : TangentSpace 𝓘(ℝ) x) :
    (leviCivitaConnection 𝓘(ℝ) ℝ).curvatureTensor x u v w = 0 := by
  let e : TangentSpace 𝓘(ℝ) x := (NormedSpace.fromTangentSpace x).symm 1
  have hu : u = (NormedSpace.fromTangentSpace x u) • e := by
    apply (NormedSpace.fromTangentSpace x).injective
    simp [e]
  have hv : v = (NormedSpace.fromTangentSpace x v) • e := by
    apply (NormedSpace.fromTangentSpace x).injective
    simp [e]
  have hee : (leviCivitaConnection 𝓘(ℝ) ℝ).curvatureTensor x e e w = 0 := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_zero_left, ← CovariantDerivative.riemannCurvatureTensor_apply]
    have hanti := (leviCivitaConnection 𝓘(ℝ) ℝ).riemannCurvatureTensor_antisymm_first x e e w z
    linarith
  have h1 : (leviCivitaConnection 𝓘(ℝ) ℝ).curvatureTensor x u v =
      (NormedSpace.fromTangentSpace x u * NormedSpace.fromTangentSpace x v) •
        (leviCivitaConnection 𝓘(ℝ) ℝ).curvatureTensor x e e := by
    conv_lhs => rw [hu, hv, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [congrArg (fun L : TangentSpace 𝓘(ℝ) x →ₗ[ℝ] TangentSpace 𝓘(ℝ) x ↦ L w) h1,
    LinearMap.smul_apply, hee, smul_zero]

private lemma ricciTensor_real_standard (x : ℝ) (u v : TangentSpace 𝓘(ℝ) x) :
    (leviCivitaConnection 𝓘(ℝ) ℝ).ricciTensor x u v = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ) x)
  rw [(leviCivitaConnection 𝓘(ℝ) ℝ).ricciTensor_eq_sum_inner x b u v]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [curvatureTensor_real_standard, inner_zero_right]

private lemma scalarCurvature_real_standard (x : ℝ) :
    (leviCivitaConnection 𝓘(ℝ) ℝ).scalarCurvature x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ) x)
  rw [(leviCivitaConnection 𝓘(ℝ) ℝ).scalarCurvature_eq_sum x b]
  exact Finset.sum_eq_zero fun i _ ↦ ricciTensor_real_standard x (b i) (b i)

private lemma hessian_constMetric_linear_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)]
    {g₀ : F →L[ℝ] F →L[ℝ] ℝ}
    (hg : ∀ (y : F) (v w : TangentSpace 𝓘(ℝ, F) y),
      inner ℝ v w = g₀ (tangentSpaceCastModel 𝓘(ℝ, F) y v) (tangentSpaceCastModel 𝓘(ℝ, F) y w))
    (ℓ : F →L[ℝ] ℝ) (x : F) (u v : TangentSpace 𝓘(ℝ, F) x) :
    hessian 𝓘(ℝ, F) ℓ x u v = 0 := by
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let U : Π y : F, TangentSpace 𝓘(ℝ, F) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (tangentSpaceCastModel 𝓘(ℝ, F) x u)
  let V : Π y : F, TangentSpace 𝓘(ℝ, F) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (tangentSpaceCastModel 𝓘(ℝ, F) x v)
  have hUx : U x = u := (tangentSpaceCastModel 𝓘(ℝ, F) x).symm_apply_apply u
  have hVx : V x = v := (tangentSpaceCastModel 𝓘(ℝ, F) x).symm_apply_apply v
  have hV_diff : DifferentiableAt ℝ V x := differentiableAt_const _
  have hV_md : MDiffAt (T% V) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hV_diff
  have hℓ_md : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 ℓ x := ℓ.contDiff.contMDiff.contMDiffAt
  rw [← hUx, ← hVx, hessian_apply_eq_mvfderiv_sub x hℓ_md U V hV_md]
  have hfn : (fun y : F ↦ mvfderiv 𝓘(ℝ, F) ℓ y (V y)) =
      fun _ ↦ ℓ (tangentSpaceCastModel 𝓘(ℝ, F) x v) := by
    funext y
    rw [mvfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ℓ.fderiv, ContinuousLinearEquiv.coe_coe]
    exact congrArg ℓ ((tangentSpaceCastModel 𝓘(ℝ, F) y).apply_symm_apply _)
  have hconn : leviCivitaConnection 𝓘(ℝ, F) F V x (U x) = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, F) x).injective
    have hg_inner : ∀ (y : F) (a b : TangentSpace 𝓘(ℝ, F) y),
        inner ℝ a b = (fun _ : F ↦ g₀) y (tangentSpaceCastModel 𝓘(ℝ, F) y a)
          (tangentSpaceCastModel 𝓘(ℝ, F) y b) := hg
    have hlc := leviCivitaConnection_model_space_eq_fderiv_add hg_inner
      hV_diff (tangentSpaceCastModel 𝓘(ℝ, F) x (U x)) 0
      (fun w ↦ by simp [fderiv_const_apply])
    rw [(tangentSpaceCastModel 𝓘(ℝ, F) x).symm_apply_apply] at hlc
    have hdv : fderiv ℝ V x = 0 := fderiv_const_apply _
    rw [hlc, hdv, zero_apply, add_zero, map_zero]
  rw [hfn, mvfderiv_const, zero_apply, hconn, map_zero, sub_self]

private lemma hessian_lineBase_id_eq_zero (x : ℝ) (u v : TangentSpace 𝓘(ℝ) x) :
    hessian 𝓘(ℝ) (id : ℝ → ℝ) x u v = 0 :=
  hessian_constMetric_linear_eq_zero (g₀ := innerSL ℝ) (fun y a b ↦ by
    rw [innerSL_apply_apply, inner_tangentSpace_vectorSpace]; rfl)
    (ContinuousLinearMap.id ℝ ℝ) x u v

private lemma laplaceBeltrami_lineBase_id_eq_zero (x : ℝ) :
    laplaceBeltrami 𝓘(ℝ) (id : ℝ → ℝ) x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ) x)
  rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ) (id : ℝ → ℝ) x b]
  exact Finset.sum_eq_zero fun i _ ↦ hessian_lineBase_id_eq_zero x (b i) (b i)

private theorem contDiffOn_lineScale : ContDiffOn ℝ ∞ lineScale (Ioi (-1 / 4 : ℝ)) := by
  have haff : ContDiffOn ℝ ∞ (fun r : ℝ ↦ (1 : ℝ) + (2 : ℝ) * r) (Ioi (-1 / 4 : ℝ)) :=
    contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
  refine haff.congr fun r hr ↦ ?_
  have hr2 : -1 / 2 < r := by linarith [mem_Ioi.mp hr]
  simp only [lineScale, hr2, ↓reduceIte]

/-- **`(lineFlowMetric, lineLinearPhi)` solves Bernard List's extended Ricci flow on
`(-1/4, ∞)`** with non-zero scalar-field gradient. -/
theorem isSmoothExtendedRicciFlowOn_lineFlow :
    IsSmoothExtendedRicciFlowOn lineFlowMetric lineLinearPhi (Ioi (-1 / 4 : ℝ)) where
  smooth_g :=
    contMDiffOn_metricRescaleConst_family
      (g := fun _ ↦ lineBaseMetric) (tmap := id) (smap := lineScale)
      (contMDiffOn_const_metricFamily lineBaseMetric)
      contDiffOn_id (mapsTo_univ _ _) contDiffOn_lineScale lineScale_pos
  smooth_phi := contMDiff_snd.contMDiffOn
  deriv_g t ht x u v := by
    have ht2 : -1 / 2 < t := by linarith [mem_Ioi.mp ht]
    have hev : (fun τ ↦ (lineFlowMetric τ).inner x u v) =ᶠ[𝓝 t]
        fun τ ↦ (1 + 2 * τ) * lineBaseMetric.inner x u v := by
      filter_upwards [isOpen_Ioi.mem_nhds ht2] with τ hτ
      have hτ2 : -1 / 2 < τ := mem_Ioi.mp hτ
      rw [lineFlowMetric, metricRescaleConst_inner]
      simp only [lineScale, hτ2, ↓reduceIte]
    have hd_aff : HasDerivAt (fun τ : ℝ ↦ (1 + 2 * τ) * lineBaseMetric.inner x u v)
        (2 * lineBaseMetric.inner x u v) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).add
        ((hasDerivAt_id t).const_mul 2)).mul_const _).congr_deriv ?_
      ring
    refine (hd_aff.congr_of_eventuallyEq hev).congr_deriv ?_
    have hric_base : metricRicciCLM lineBaseMetric x u v = 0 := by
      rw [metricRicciCLM_eq_ricciTensorCLM lineBaseMetric lineBaseMetric_inner_eq x,
        ricciTensorCLM_apply, ricciTensor_real_standard]
    have hric_flow :
        (let _ := RiemannianBundle.mk (lineFlowMetric t).toRiemannianMetric
         let _ := Bundle.instIsContMDiffRiemannianBundle (lineFlowMetric t)
         (leviCivitaConnection 𝓘(ℝ) ℝ).ricciTensor x u v) =
        metricRicciCLM (lineFlowMetric t) x u v := by
      let _ := RiemannianBundle.mk (lineFlowMetric t).toRiemannianMetric
      let _ := Bundle.instIsContMDiffRiemannianBundle (lineFlowMetric t)
      rw [metricRicciCLM_eq_ricciTensorCLM (lineFlowMetric t) (fun _ _ _ ↦ rfl) x,
        ricciTensorCLM_apply]
    have hric0 :
        (let _ := RiemannianBundle.mk (lineFlowMetric t).toRiemannianMetric
         let _ := Bundle.instIsContMDiffRiemannianBundle (lineFlowMetric t)
         (leviCivitaConnection 𝓘(ℝ) ℝ).ricciTensor x u v) = 0 := by
      rw [hric_flow, lineFlowMetric,
        congrArg (fun T : TangentSpace 𝓘(ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ ↦ T u v)
          (metricRicciCLM_metricRescaleConst lineBaseMetric (lineScale_pos t) x),
        hric_base]
    have hinn : lineBaseMetric.inner x u v =
        NormedSpace.fromTangentSpace x u * NormedSpace.fromTangentSpace x v := by
      rw [lineBaseMetric_inner_eq, inner_tangentSpace_vectorSpace, real_inner_eq_mul]
    let _ := RiemannianBundle.mk (lineFlowMetric t).toRiemannianMetric
    let _ := Bundle.instIsContMDiffRiemannianBundle (lineFlowMetric t)
    rw [extendedRicciTensor_apply, hric0]
    have hphi : lineLinearPhi t = id := rfl
    rw [hphi, mvfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, fderiv_id, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [hinn]; ring
  deriv_phi t _ x := by
    have hb_std (y : ℝ) (a b : TangentSpace 𝓘(ℝ) y) :
        lineBaseMetric.inner y a b =
          (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
            (tangentSpaceCastModel 𝓘(ℝ, ℝ) y a) (tangentSpaceCastModel 𝓘(ℝ, ℝ) y b) := by
      rw [lineBaseMetric_inner_eq, innerSL_apply_apply, inner_tangentSpace_vectorSpace]; rfl
    have h0 :
        (let _ := RiemannianBundle.mk (lineFlowMetric t).toRiemannianMetric
         let _ := Bundle.instIsContMDiffRiemannianBundle (lineFlowMetric t)
         laplaceBeltrami 𝓘(ℝ) (lineLinearPhi t) x) = 0 := by
      let _ := RiemannianBundle.mk (lineFlowMetric t).toRiemannianMetric
      let _ := Bundle.instIsContMDiffRiemannianBundle (lineFlowMetric t)
      let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ) x)
      change laplaceBeltrami 𝓘(ℝ) (id : ℝ → ℝ) x = 0
      rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ) (id : ℝ → ℝ) x b]
      refine Finset.sum_eq_zero fun i _ ↦
        hessian_constMetric_linear_eq_zero
          (g₀ := lineScale t • (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (fun y u v ↦ ?_)
          (ContinuousLinearMap.id ℝ ℝ) x (b i) (b i)
      change (lineFlowMetric t).inner y u v = _
      rw [lineFlowMetric, metricRescaleConst_inner, hb_std]
      simp only [smul_apply, smul_eq_mul]
    exact (hasDerivAt_const t x).congr_deriv h0.symm

/-- At `t = 0`, `lineLinearPhi` has non-zero squared gradient norm `‖∇Φ‖² = 1`. -/
theorem lineFlow_gradNormSq_at_zero (x : ℝ) :
    metricGradNormSq (lineFlowMetric 0) (lineLinearPhi 0) x = 1 := by
  have h0 : lineScale 0 = 1 := by simp [lineScale]
  have hgt : ∀ y (u v : TangentSpace 𝓘(ℝ) y), (lineFlowMetric 0).inner y u v = inner ℝ u v := by
    intro y u v
    rw [lineFlowMetric, metricRescaleConst_inner, h0, one_mul, lineBaseMetric_inner_eq]
  rw [metricGradNormSq_eq_inverse]
  let u := ((lineFlowMetric 0).toNondegenerateMetric x).inverse
    (mvfderiv 𝓘(ℝ) (lineLinearPhi 0) x)
  have hinv := congrArg
    (fun L : TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ ↦ L ((NormedSpace.fromTangentSpace x).symm 1))
    (((lineFlowMetric 0).toNondegenerateMetric.isInvertible x).self_apply_inverse
      (mvfderiv 𝓘(ℝ) (lineLinearPhi 0) x))
  change (lineFlowMetric 0).toNondegenerateMetric x u
    ((NormedSpace.fromTangentSpace x).symm 1) =
    mvfderiv 𝓘(ℝ) (id : ℝ → ℝ) x ((NormedSpace.fromTangentSpace x).symm 1) at hinv
  rw [(lineFlowMetric 0).toNondegenerateMetric_apply, hgt, inner_tangentSpace_vectorSpace,
    real_inner_eq_mul, mvfderiv_eq_fderiv] at hinv
  simp only [ContinuousLinearMap.comp_apply, fderiv_id, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, mul_one] at hinv
  change mvfderiv 𝓘(ℝ) (id : ℝ → ℝ) x u = 1
  rw [mvfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, fderiv_id, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe]
  exact hinv

end LineWitness

/-! ### 3. Machine-Checked Counterexamples for All Four `README.md#formalization-notes`
Discrepancies -/

section ErrataCounterexamples

/-- Printed right-hand side of Besse's Laplace–Beltrami variation formula (`main.tex` Section 4,
item 7, line 57) for a static metric (`h = 0`), omitting `Δ(∂_t Φ)`. -/
def item7PrintedLaplaceVariationRHS (Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  let h0 : Π y : ℝ, TangentSpace 𝓘(ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ) y →L[ℝ] ℝ := 0;
  -bilinHessianInner 𝓘(ℝ) h0 Φ x -
    (tensorDivergence 𝓘(ℝ) h0 x (mgradient 𝓘(ℝ) Φ x) -
      (1 / 2 : ℝ) * mvfderiv 𝓘(ℝ)
        (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (h0 y)))
        x (mgradient 𝓘(ℝ) Φ x))

/-- **Counterexample 1 (`README.md#formalization-notes` Item 1 — `main.tex` Section 4, item 7, line
57)**:
on `(ℝ, g_ℝ)` with static metric (`∂_t g = 0`) and smooth time-dependent scalar field
`Φ(r, x) = r * ‖x‖²`, the actual time derivative `∂_r(Δ_{g(r)} Φ(r))|_{r=0, x=0}` equals `2`,
whereas the fixed-function formula printed in Section 4, item 7 (omitting `Δ(∂_t Φ)`) evaluates to
`0 ≠ 2`. -/
theorem errata_item7_laplaceBeltrami_timeDependent_counterexample :
    deriv (fun r ↦ metricLaplaceBeltrami 𝓘(ℝ) lineBaseMetric (fun x ↦ r * ‖x‖ ^ 2) 0) 0 = 2 ∧
      item7PrintedLaplaceVariationRHS (fun x ↦ (0 : ℝ) * ‖x‖ ^ 2) 0 = 0 ∧
      deriv (fun r ↦ metricLaplaceBeltrami 𝓘(ℝ) lineBaseMetric (fun x ↦ r * ‖x‖ ^ 2) 0) 0 ≠
        item7PrintedLaplaceVariationRHS (fun x ↦ (0 : ℝ) * ‖x‖ ^ 2) 0 := by
  dsimp only [item7PrintedLaplaceVariationRHS]
  have hfn : (fun r : ℝ ↦ metricLaplaceBeltrami 𝓘(ℝ) lineBaseMetric (fun x ↦ r * ‖x‖ ^ 2) 0) =
      fun r ↦ 2 * r := by
    funext r
    rw [metricLaplaceBeltrami_eq_laplaceBeltrami 𝓘(ℝ) lineBaseMetric lineBaseMetric_inner_eq]
    have hsm : (fun x : ℝ ↦ r * ‖x‖ ^ 2) = r • fun x : ℝ ↦ ‖x‖ ^ 2 := rfl
    rw [hsm, laplaceBeltrami_smul 𝓘(ℝ) r
      ((contDiff_norm_sq ℝ (E := ℝ) (n := 2)).contMDiff) 0, laplaceBeltrami_norm_sq]
    simp [mul_comm]
  have hd : deriv (fun r : ℝ ↦ 2 * r) 0 = 2 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 2).congr_deriv (mul_one 2)).deriv
  have hrhs :
      -bilinHessianInner 𝓘(ℝ) 0 (fun x : ℝ ↦ (0 : ℝ) * ‖x‖ ^ 2) 0 -
        (tensorDivergence 𝓘(ℝ) 0 0 (mgradient 𝓘(ℝ) (fun x : ℝ ↦ (0 : ℝ) * ‖x‖ ^ 2) 0) -
          (1 / 2 : ℝ) * mvfderiv 𝓘(ℝ)
            (fun y : ℝ ↦ TauCeti.bilinFormTrace
              (ContinuousLinearMap.toLinearMap₁₂
                ((0 : Π z : ℝ, TangentSpace 𝓘(ℝ) z →L[ℝ] TangentSpace 𝓘(ℝ) z →L[ℝ] ℝ) y)))
            0 (mgradient 𝓘(ℝ) (fun x : ℝ ↦ (0 : ℝ) * ‖x‖ ^ 2) 0)) = 0 := by
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ) (0 : ℝ))
    rw [bilinHessianInner_eq_sum 𝓘(ℝ) _ _ 0 b, tensorDivergence_eq_sum 𝓘(ℝ) _ 0 b]
    have htr0 : (fun y : ℝ ↦ TauCeti.bilinFormTrace
        (ContinuousLinearMap.toLinearMap₁₂
          ((0 : Π z : ℝ, TangentSpace 𝓘(ℝ) z →L[ℝ] TangentSpace 𝓘(ℝ) z →L[ℝ] ℝ) y))) =
        fun _ ↦ 0 := by
      funext y
      rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ) y))]
      simp
    have hconn0 (i : Fin (finrank ℝ (TangentSpace 𝓘(ℝ) (0 : ℝ)))) :
        bilinTensorConn 𝓘(ℝ) ℝ
          (0 : Π z : ℝ, TangentSpace 𝓘(ℝ) z →L[ℝ] TangentSpace 𝓘(ℝ) z →L[ℝ] ℝ) 0 (b i) = 0 :=
      congrArg (fun L : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] _ ↦ L (b i))
        ((bilinTensorConn 𝓘(ℝ) ℝ).isCovariantDerivativeOn.zero (mem_univ (0 : ℝ)))
    rw [htr0, mvfderiv_const]
    simp_rw [hconn0]
    simp
  rw [hfn, hd, hrhs]
  exact ⟨rfl, rfl, by norm_num⟩

private theorem sphere2_bilinTensorLaplacian_ricci_eq_zero
    (x : Sphere2) (v : TangentSpace (𝓡 2) x) :
    bilinTensorLaplacian (𝓡 2) Sphere2 (ricciTensorCLM (𝓡 2) Sphere2) x v v = 0 := by
  have hric_inner : ricciTensorCLM (𝓡 2) Sphere2 =
      fun y : Sphere2 ↦ (innerSL ℝ : TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ) := by
    funext y; ext a c
    rw [ricciTensorCLM_apply, ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2),
      Nat.cast_ofNat, innerSL_apply_apply]
    ring
  rw [hric_inner]
  exact bilinTensorLaplacian_innerSL x v v

private theorem sphere2_sum_riemann_mul_ricci_eq
    (x : Sphere2) (v : TangentSpace (𝓡 2) x)
    (b : OrthonormalBasis (Fin (finrank ℝ (TangentSpace (𝓡 2) x))) ℝ (TangentSpace (𝓡 2) x)) :
    ∑ i, ∑ j, (leviCivitaConnection (𝓡 2) Sphere2).riemannCurvatureTensor x (b i) v v (b j) *
        (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor x (b i) (b j) = ‖v‖ ^ 2 := by
  have hterm (i j : Fin (finrank ℝ (TangentSpace (𝓡 2) x))) :
      (leviCivitaConnection (𝓡 2) Sphere2).riemannCurvatureTensor x (b i) v v (b j) *
        (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor x (b i) (b j) =
      if i = j then
        (leviCivitaConnection (𝓡 2) Sphere2).riemannCurvatureTensor x (b i) v v (b i)
      else 0 := by
    have hric_ij : (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor x (b i) (b j) =
        inner ℝ (b i) (b j) := by
      rw [ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2), Nat.cast_ofNat]; ring
    rw [hric_ij, orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs with hij
    · subst hij; ring
    · ring
  have hsum1 :
      (∑ i, ∑ j, (leviCivitaConnection (𝓡 2) Sphere2).riemannCurvatureTensor x (b i) v v (b j) *
        (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor x (b i) (b j)) =
      ∑ i, (leviCivitaConnection (𝓡 2) Sphere2).riemannCurvatureTensor x (b i) v v (b i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun j _ ↦ hterm i j]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum1,
    ← (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor_eq_sum_riemannCurvatureTensor x b v v,
    ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2), Nat.cast_ofNat,
    real_inner_self_eq_norm_sq]
  ring

private theorem sphere2_printedRicciRHS_eq
    (x : Sphere2) (v : TangentSpace (𝓡 2) x)
    (b : OrthonormalBasis (Fin (finrank ℝ (TangentSpace (𝓡 2) x))) ℝ (TangentSpace (𝓡 2) x))
    (Φ : Sphere2 → ℝ) (W : Π y : Sphere2, TangentSpace (𝓡 2) y)
    (hΦ : Φ = fun _ ↦ 0) (hW : W = 0) :
    bilinTensorLaplacian (𝓡 2) Sphere2 (ricciTensorCLM (𝓡 2) Sphere2) x v v +
      2 * ∑ i, ∑ j, (leviCivitaConnection (𝓡 2) Sphere2).riemannCurvatureTensor
        x (b i) v v (b j) *
        (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor x (b i) (b j) -
      2 * (leviCivitaConnection (𝓡 2) Sphere2).riemannCurvatureTensor
        x (mgradient (𝓡 2) Φ x) v v (mgradient (𝓡 2) Φ x) -
      2 * ∑ i, hessian (𝓡 2) Φ x v (b i) * hessian (𝓡 2) Φ x v (b i) +
      4 * (mvfderiv (𝓡 2) Φ x v * mvfderiv (𝓡 2) (laplaceBeltrami (𝓡 2) Φ) x v) -
      hessian (𝓡 2) (fun y ↦ ‖mgradient (𝓡 2) Φ y‖ ^ 2) x v v +
      hessian (𝓡 2)
        (fun y ↦ divergence (𝓡 2) W y - (1 / 2 : ℝ) * divergence (𝓡 2) W y) x v v -
      2 * (leviCivitaConnection (𝓡 2) Sphere2).derivRicciTensor x v (W x) v +
      2 * (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor
        x v (leviCivitaConnection (𝓡 2) Sphere2 W x v) = 2 * ‖v‖ ^ 2 := by
  subst hΦ
  subst hW
  have hgrad_sq0 :
      (fun y : Sphere2 ↦ ‖mgradient (𝓡 2) (fun _ : Sphere2 ↦ (0 : ℝ)) y‖ ^ 2) = fun _ ↦ 0 := by
    funext y
    rw [mgradient_const, Pi.zero_apply, norm_zero, sq, mul_zero]
  have hQ0 :
      (fun y : Sphere2 ↦
        divergence (𝓡 2) (0 : Π z : Sphere2, TangentSpace (𝓡 2) z) y -
          (1 / 2 : ℝ) *
            divergence (𝓡 2) (0 : Π z : Sphere2, TangentSpace (𝓡 2) z) y) =
      fun _ ↦ 0 := by
    funext y
    rw [divergence_zero]
    simp
  have hcov0 :
      leviCivitaConnection (𝓡 2) Sphere2
        (0 : Π z : Sphere2, TangentSpace (𝓡 2) z) x v = 0 :=
    congrArg (fun L : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x ↦ L v)
      ((leviCivitaConnection (𝓡 2) Sphere2).isCovariantDerivativeOn.zero (mem_univ x))
  rw [sphere2_bilinTensorLaplacian_ricci_eq_zero x v,
    sphere2_sum_riemann_mul_ricci_eq x v b,
    hgrad_sq0, hQ0, hcov0, mgradient_const, hessian_const, mvfderiv_const, Pi.zero_apply]
  simp only [hessian_const, map_zero, LinearMap.zero_apply, zero_apply, mul_zero,
    zero_mul, sub_zero, add_zero, zero_add, Finset.sum_const_zero]

/-- Printed right-hand side of `main.tex` Section 5, Theorem 1 Eq. (3) (lines 71–74) on `S²`. -/
def printedThm1RicciRHS (x : Sphere2) (v : TangentSpace (𝓡 2) x)
    (b : OrthonormalBasis (Fin (finrank ℝ (TangentSpace (𝓡 2) x))) ℝ (TangentSpace (𝓡 2) x))
    (Φ : Sphere2 → ℝ) (W : Π y : Sphere2, TangentSpace (𝓡 2) y) : ℝ :=
  bilinTensorLaplacian (𝓡 2) Sphere2 (ricciTensorCLM (𝓡 2) Sphere2) x v v +
    2 * ∑ i, ∑ j, (leviCivitaConnection (𝓡 2) Sphere2).riemannCurvatureTensor
      x (b i) v v (b j) *
      (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor x (b i) (b j) -
    2 * (leviCivitaConnection (𝓡 2) Sphere2).riemannCurvatureTensor
      x (mgradient (𝓡 2) Φ x) v v (mgradient (𝓡 2) Φ x) -
    2 * ∑ i, hessian (𝓡 2) Φ x v (b i) * hessian (𝓡 2) Φ x v (b i) +
    4 * (mvfderiv (𝓡 2) Φ x v * mvfderiv (𝓡 2) (laplaceBeltrami (𝓡 2) Φ) x v) -
    hessian (𝓡 2) (fun y ↦ ‖mgradient (𝓡 2) Φ y‖ ^ 2) x v v +
    hessian (𝓡 2)
      (fun y ↦ divergence (𝓡 2) W y - (1 / 2 : ℝ) * divergence (𝓡 2) W y) x v v -
    2 * (leviCivitaConnection (𝓡 2) Sphere2).derivRicciTensor x v (W x) v +
    2 * (leviCivitaConnection (𝓡 2) Sphere2).ricciTensor
      x v (leviCivitaConnection (𝓡 2) Sphere2 W x v)

/-- **Counterexample 2 (`README.md#formalization-notes` Item 2 — `main.tex` Section 5, Theorem 1 Eq.
(3),
lines 71–74)**:
on compact boundaryless `S²` evolving under `isSmoothDeTurckExtendedRicciFlowOn_sphereFlow`
(`Φ = 0` and `W = deTurckField (g t) g₀ = 0`, so all `Φ`- and `W`-dependent terms vanish
identically), there exist `x : Sphere2` and a nonzero `v : TangentSpace (𝓡 2) x` such that for
every orthonormal basis `b` of `TangentSpace (𝓡 2) x`, at `t = 0` the actual time derivative
`∂_t Ric_{g(t)}(v, v)|_{t=0}` equals `0`, whereas the literal RHS printed in Theorem 1 Eq. (3)
(omitting `-2 ∑_k Ric(v, b_k) Ric(v, b_k)`) evaluates to `2 * ‖v‖² > 0` (`0 ≠ 2 * ‖v‖²`). -/
theorem errata_thm1_ricciEvolution_counterexample :
    IsSmoothDeTurckExtendedRicciFlowOn sphereBaseMetric sphereFlowMetric sphereZeroPhi
      (Iio (1 / 4 : ℝ)) ∧
    (∀ t ∈ Iio (1 / 4 : ℝ), deTurckField (sphereFlowMetric t) sphereBaseMetric = 0) ∧
    ∃ (x : Sphere2) (v : TangentSpace (𝓡 2) x), v ≠ 0 ∧
      ∀ b : OrthonormalBasis (Fin (finrank ℝ (TangentSpace (𝓡 2) x))) ℝ (TangentSpace (𝓡 2) x),
        deriv (fun r ↦ metricRicciCLM (sphereFlowMetric r) x v v) 0 = 0 ∧
        printedThm1RicciRHS x v b (sphereZeroPhi 0)
          (deTurckField (sphereFlowMetric 0) sphereBaseMetric) = 2 * ‖v‖ ^ 2 ∧
        deriv (fun r ↦ metricRicciCLM (sphereFlowMetric r) x v v) 0 ≠
          printedThm1RicciRHS x v b (sphereZeroPhi 0)
            (deTurckField (sphereFlowMetric 0) sphereBaseMetric) := by
  have hW_zero : ∀ t ∈ Iio (1 / 4 : ℝ),
      deTurckField (sphereFlowMetric t) sphereBaseMetric = 0 :=
    fun t _ ↦ funext fun y ↦
      deTurckField_metricRescaleConst_eq_zero sphereBaseMetric (sphereScale_pos t) y
  refine ⟨isSmoothDeTurckExtendedRicciFlowOn_sphereFlow, hW_zero, ?_⟩
  obtain ⟨x⟩ : Nonempty Sphere2 := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have hdim : 0 < finrank ℝ (TangentSpace (𝓡 2) x) := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; omega
  let _ : Nontrivial (TangentSpace (𝓡 2) x) := Module.finrank_pos_iff.mp hdim
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : TangentSpace (𝓡 2) x)
  refine ⟨x, v, hv_ne, fun b ↦ ?_⟩
  have hlhs_const : (fun r : ℝ ↦ metricRicciCLM (sphereFlowMetric r) x v v) =
      fun _ ↦ metricRicciCLM sphereBaseMetric x v v := by
    funext r
    rw [sphereFlowMetric, metricRicciCLM_metricRescaleConst sphereBaseMetric (sphereScale_pos r) x]
  have hlhs : deriv (fun r ↦ metricRicciCLM (sphereFlowMetric r) x v v) 0 = 0 := by
    rw [hlhs_const, deriv_const]
  have hrhs : printedThm1RicciRHS x v b (sphereZeroPhi 0)
      (deTurckField (sphereFlowMetric 0) sphereBaseMetric) = 2 * ‖v‖ ^ 2 :=
    sphere2_printedRicciRHS_eq x v b (sphereZeroPhi 0)
      (deTurckField (sphereFlowMetric 0) sphereBaseMetric) rfl (hW_zero 0 (by norm_num))
  have hv_pos : 0 < 2 * ‖v‖ ^ 2 := by
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    positivity
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; linarith⟩

/-- Printed right-hand side for `∂_t S` in `main.tex` Section 5, Theorems 2 and 3 (lines 414,
581, 587, 593) on `ℝ`. -/
def printedExtendedScalarEvolutionRHS (Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  laplaceBeltrami 𝓘(ℝ) (leviCivitaConnection 𝓘(ℝ) ℝ).scalarCurvature x +
    2 * bilinTensorNormSq 𝓘(ℝ) ℝ (ricciTensorCLM 𝓘(ℝ) ℝ x) -
    2 * hessianNormSq 𝓘(ℝ) Φ x +
    2 * laplaceBeltrami 𝓘(ℝ) Φ x ^ 2 -
    2 * inner ℝ (mgradient 𝓘(ℝ) (laplaceBeltrami 𝓘(ℝ) Φ) x) (mgradient 𝓘(ℝ) Φ x) -
    4 * ‖mgradient 𝓘(ℝ) Φ x‖ ^ 4

/-- **Counterexample 3 (`README.md#formalization-notes` Item 3 — `main.tex` Section 5, Theorems 2 &
3 `∂_t S`,
lines 414, 581, 587, 593)**:
along the exact global solution `(lineFlowMetric, lineLinearPhi)` of Bernard List's extended Ricci
flow on `(-1/4, ∞)` (`M = ℝ`, `g(r) = (1 + 2r) g_ℝ`, `Φ(r, x) = x`), at `(t = 0, x = 0)` the
actual time derivative `∂_r S(r, 0)|_{r=0}` equals `+2`, whereas the formula printed in `main.tex`
lines 414 and 593 evaluates to `-4` (`2 ≠ -4`). -/
theorem errata_thm2_thm3_extendedScalarEvolution_counterexample :
    IsSmoothExtendedRicciFlowOn lineFlowMetric lineLinearPhi (Ioi (-1 / 4 : ℝ)) ∧
      deriv (fun r ↦ metricExtendedScalarCurvature 𝓘(ℝ) (lineFlowMetric r)
        (lineLinearPhi r) 0) 0 = 2 ∧
      printedExtendedScalarEvolutionRHS (lineLinearPhi 0) 0 = -4 ∧
      deriv (fun r ↦ metricExtendedScalarCurvature 𝓘(ℝ) (lineFlowMetric r)
        (lineLinearPhi r) 0) 0 ≠ printedExtendedScalarEvolutionRHS (lineLinearPhi 0) 0 := by
  dsimp only [printedExtendedScalarEvolutionRHS]
  have hgt0 : ∀ y (u v : TangentSpace 𝓘(ℝ) y), (lineFlowMetric 0).inner y u v = inner ℝ u v := by
    intro y u v
    have h0 : lineScale 0 = 1 := by simp [lineScale]
    rw [lineFlowMetric, metricRescaleConst_inner, h0, one_mul, lineBaseMetric_inner_eq]
  have hd_S := isSmoothExtendedRicciFlowOn_lineFlow.hasDerivAt_extendedScalarCurvature_eq_rhs
    isOpen_Ioi (by norm_num : (0 : ℝ) ∈ Ioi (-1 / 4 : ℝ)) hgt0 0
  have hfnS : (fun r ↦ metricExtendedScalarCurvature 𝓘(ℝ) (lineFlowMetric r) (lineLinearPhi r) 0) =
      fun r ↦
        let _ := RiemannianBundle.mk (lineFlowMetric r).toRiemannianMetric
        let _ := Bundle.instIsContMDiffRiemannianBundle (lineFlowMetric r)
        extendedScalarCurvature 𝓘(ℝ) (lineLinearPhi r) 0 :=
    funext fun r ↦ metricExtendedScalarCurvature_def 𝓘(ℝ) (lineFlowMetric r) (lineLinearPhi r) 0
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ) (0 : ℝ))
  have hscal0 : (leviCivitaConnection 𝓘(ℝ) ℝ).scalarCurvature = fun _ ↦ 0 :=
    funext scalarCurvature_real_standard
  have hric_norm0 : bilinTensorNormSq 𝓘(ℝ) ℝ (ricciTensorCLM 𝓘(ℝ) ℝ 0) = 0 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum 𝓘(ℝ) ℝ b]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ricciTensorCLM_apply, ricciTensor_real_standard, mul_zero]
  have hhess_norm0 : hessianNormSq 𝓘(ℝ) (lineLinearPhi 0) 0 = 0 := by
    change hessianNormSq 𝓘(ℝ) (id : ℝ → ℝ) 0 = 0
    rw [hessianNormSq_eq_sum 𝓘(ℝ) (id : ℝ → ℝ) 0 b]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hessian_lineBase_id_eq_zero, sq, mul_zero]
  have hlap_id : laplaceBeltrami 𝓘(ℝ) (lineLinearPhi 0) = fun _ ↦ 0 :=
    funext laplaceBeltrami_lineBase_id_eq_zero
  have hgrad_sq : ‖mgradient 𝓘(ℝ) (lineLinearPhi 0) 0‖ ^ 2 = 1 := by
    rw [← metricGradNormSq_eq_norm_sq (lineFlowMetric 0) hgt0]
    exact lineFlow_gradNormSq_at_zero 0
  have hgrad_pow4 : ‖mgradient 𝓘(ℝ) (lineLinearPhi 0) 0‖ ^ 4 = 1 := by
    calc ‖mgradient 𝓘(ℝ) (lineLinearPhi 0) 0‖ ^ 4
        = (‖mgradient 𝓘(ℝ) (lineLinearPhi 0) 0‖ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hgrad_sq]; norm_num
  have hlhs : deriv (fun r ↦ metricExtendedScalarCurvature 𝓘(ℝ) (lineFlowMetric r)
      (lineLinearPhi r) 0) 0 = 2 := by
    rw [hfnS, hd_S.deriv, extendedScalarCurvatureFlowRHS_def, hscal0, laplaceBeltrami_const,
      hric_norm0, ricciTensor_real_standard, hhess_norm0, hlap_id, mgradient_const,
      Pi.zero_apply, inner_zero_left, hgrad_pow4]
    norm_num
  have hrhs :
      laplaceBeltrami 𝓘(ℝ) (leviCivitaConnection 𝓘(ℝ) ℝ).scalarCurvature 0 +
        2 * bilinTensorNormSq 𝓘(ℝ) ℝ (ricciTensorCLM 𝓘(ℝ) ℝ 0) -
        2 * hessianNormSq 𝓘(ℝ) (lineLinearPhi 0) 0 +
        2 * laplaceBeltrami 𝓘(ℝ) (lineLinearPhi 0) 0 ^ 2 -
        2 * inner ℝ (mgradient 𝓘(ℝ) (laplaceBeltrami 𝓘(ℝ) (lineLinearPhi 0)) 0)
          (mgradient 𝓘(ℝ) (lineLinearPhi 0) 0) -
        4 * ‖mgradient 𝓘(ℝ) (lineLinearPhi 0) 0‖ ^ 4 = -4 := by
    rw [hscal0, laplaceBeltrami_const, hric_norm0, hhess_norm0, hlap_id, mgradient_const,
      Pi.zero_apply, inner_zero_left, hgrad_pow4]
    norm_num
  exact ⟨isSmoothExtendedRicciFlowOn_lineFlow, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Exponentially conformally rescaled metric `g_{exp}(x) = exp(2x) g_ℝ` on `ℝ`, whose coordinate
Christoffel symbol `Γ_{11}^1(0)` in the standard chart equals `1 ≠ 0`. -/
def expLineMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
  lineBaseMetric.rescale (fun x : ℝ ↦ Real.exp (2 * x))
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff)
    (fun x ↦ Real.exp_pos (2 * x))

/-- Coordinate Christoffel residual `-g^{11}(x) Γ_{11}^1(x) ∂_x F(x)` for `expLineMetric`
in the standard chart on `ℝ`. -/
def expLineChristoffelResidual (F_fn : ℝ → ℝ) (x : ℝ) : ℝ :=
  let dx : Π y : ℝ, TangentSpace 𝓘(ℝ) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm 1
  (expLineMetric.inner x (dx x) (dx x))⁻¹ *
    (-mvfderiv 𝓘(ℝ) F_fn x
      (expLineMetric.toNondegenerateMetric.leviCivitaConnection dx x (dx x)))

/-- **Counterexample 4 (`README.md#formalization-notes` Item 4 — `main.tex` Section 5, Theorems 2 &
3 `∂_t(Δu)` and
non-tensorial `-g^{ij} Γ_{ij}^k ∇_k F`, lines 392, 402, 424, 504, 547, 556, 598, 686)**:
for `expLineMetric` (`g(x) = exp(2x) dx²`) on `ℝ` with static metric (`∂_r g = 0`, `∂_r Γ = 0`)
and `u(r, x) = 2 - r * x` (`∂_r u = -F` with `F(x) = x`), at `(r = 0, x = 0)`:
1. The coordinate frame vector `dx` satisfies `∇^{expLineMetric}_{dx} dx = dx` (`Γ_{11}^1(0) =
   1`), so the coordinate expression `-g^{11}(0) Γ_{11}^1(0) ∂_x F(0)` evaluates to `-1 ≠ 0`.
2. The true negative Laplacian time derivative `-∂_r(Δ_{expLineMetric} u(r))(0)|_{r=0}` equals
   `-Δ_{expLineMetric} (∂_r u)(0)` with zero extra Christoffel residual, and therefore disagrees
   with `-Δ_{expLineMetric} (∂_r u)(0) - g^{11}(0) Γ_{11}^1(0) ∂_x F(0)` by `1 ≠ 0`. -/
theorem errata_thm2_thm3_laplacianTimeDeriv_christoffel_counterexample :
    expLineChristoffelResidual id 0 = -1 ∧
      -deriv (fun r ↦ metricLaplaceBeltrami 𝓘(ℝ) expLineMetric (fun x ↦ 2 - r * x) 0) 0 =
        metricLaplaceBeltrami 𝓘(ℝ) expLineMetric id 0 ∧
      -deriv (fun r ↦ metricLaplaceBeltrami 𝓘(ℝ) expLineMetric (fun x ↦ 2 - r * x) 0) 0 ≠
        metricLaplaceBeltrami 𝓘(ℝ) expLineMetric id 0 + expLineChristoffelResidual id 0 := by
  dsimp only [expLineChristoffelResidual]
  set dx : Π y : ℝ, TangentSpace 𝓘(ℝ) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm 1
  have hb_std (y : ℝ) (v w : TangentSpace 𝓘(ℝ) y) :
      lineBaseMetric.inner y v w =
        (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) y v) (tangentSpaceCastModel 𝓘(ℝ, ℝ) y w) := by
    rw [lineBaseMetric_inner_eq, innerSL_apply_apply, inner_tangentSpace_vectorSpace]; rfl
  have hg00 : expLineMetric.inner 0 (dx 0) (dx 0) = 1 := by
    rw [expLineMetric, Bundle.ContMDiffRiemannianMetric.rescale_inner, lineBaseMetric_inner_eq,
      inner_tangentSpace_vectorSpace, real_inner_eq_mul]
    have hV0 : tangentSpaceCastModel 𝓘(ℝ, ℝ) 0 (dx 0) = 1 :=
      (NormedSpace.fromTangentSpace (0 : ℝ)).apply_symm_apply 1
    change Real.exp (2 * 0) *
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) 0 (dx 0) * tangentSpaceCastModel 𝓘(ℝ, ℝ) 0 (dx 0)) = 1
    rw [hV0]
    norm_num
  have hchrist :
      mvfderiv 𝓘(ℝ) (id : ℝ → ℝ) 0
        (expLineMetric.toNondegenerateMetric.leviCivitaConnection dx 0 (dx 0)) = 1 := by
    let _ : RiemannianBundle (fun y : ℝ ↦ TangentSpace 𝓘(ℝ) y) := ⟨expLineMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun y : ℝ ↦ TangentSpace 𝓘(ℝ) y) :=
      Bundle.instIsContMDiffRiemannianBundle expLineMetric
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ (fun y : ℝ ↦ TangentSpace 𝓘(ℝ) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hdx_md : MDiffAt (T% dx) 0 :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const (1 : ℝ))
    have hlc_eq :=
      expLineMetric.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
        (fun z a b ↦ expLineMetric.toNondegenerateMetric_apply z a b) hdx_md (dx 0)
    rw [hlc_eq, mvfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, fderiv_id, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]
    let g_bilin : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
      fun y ↦ Real.exp (2 * y) • (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
    have hg_inner : ∀ y (v w : TangentSpace 𝓘(ℝ) y),
        inner ℝ v w = g_bilin y (tangentSpaceCastModel 𝓘(ℝ, ℝ) y v)
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) y w) := by
      intro y v w
      change expLineMetric.inner y v w = _
      rw [expLineMetric, Bundle.ContMDiffRiemannianMetric.rescale_inner, hb_std]
      simp only [g_bilin, smul_apply, smul_eq_mul]
    have hg_diff : HasFDerivAt g_bilin
        ((2 : ℝ) • (1 : ℝ →L[ℝ] ℝ).smulRight (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) 0 := by
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y)) 2 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp).congr_deriv (by norm_num)
      exact (hexp.hasFDerivAt.smul_const (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).congr_fderiv
        (by ext; simp [mul_comm])
    have hdx_diff : DifferentiableAt ℝ dx 0 := differentiableAt_const _
    have hkoszul := two_mul_leviCivitaConnection_model_space (F := ℝ) hg_inner
      hdx_diff 1 1
    have hdv0 : fderiv ℝ dx 0 = 0 := fderiv_const_apply _
    have hV0 : tangentSpaceCastModel 𝓘(ℝ, ℝ) 0 (dx 0) = 1 :=
      (NormedSpace.fromTangentSpace (0 : ℝ)).apply_symm_apply 1
    have hsymm1 : (tangentSpaceCastModel 𝓘(ℝ, ℝ) 0).symm 1 = dx 0 := rfl
    rw [hdv0, zero_apply, hg_diff.fderiv, hV0, hsymm1] at hkoszul
    change 2 * g_bilin 0 (NormedSpace.fromTangentSpace 0
        (leviCivitaConnection 𝓘(ℝ) ℝ dx 0 (dx 0))) 1 = _ at hkoszul
    simp only [g_bilin, mul_zero, Real.exp_zero, one_smul, smul_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self] at hkoszul
    rw [smul_eq_mul, innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_eq_mul, real_inner_eq_mul, real_inner_eq_mul] at hkoszul
    linarith
  have hlap_lin (r : ℝ) :
      metricLaplaceBeltrami 𝓘(ℝ) expLineMetric (fun x : ℝ ↦ 2 - r * x) 0 =
        -r * metricLaplaceBeltrami 𝓘(ℝ) expLineMetric id 0 := by
    let _ := RiemannianBundle.mk expLineMetric.toRiemannianMetric
    let _ := Bundle.instIsContMDiffRiemannianBundle expLineMetric
    rw [metricLaplaceBeltrami_eq_laplaceBeltrami 𝓘(ℝ) expLineMetric (fun _ _ _ ↦ rfl),
      metricLaplaceBeltrami_eq_laplaceBeltrami 𝓘(ℝ) expLineMetric (fun _ _ _ ↦ rfl)]
    have hfn : (fun x : ℝ ↦ 2 - r * x) = (fun _ : ℝ ↦ (2 : ℝ)) + (-r) • (id : ℝ → ℝ) := by
      funext x; simp [sub_eq_add_neg]
    have hc2_const : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 (fun _ : ℝ ↦ (2 : ℝ)) := contDiff_const.contMDiff
    have hc2_smul : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 ((-r) • (id : ℝ → ℝ)) :=
      (contDiff_const.smul contDiff_id).contMDiff
    have hc2_id : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 (id : ℝ → ℝ) := contDiff_id.contMDiff
    rw [hfn, laplaceBeltrami_add 𝓘(ℝ) hc2_const hc2_smul 0,
      laplaceBeltrami_const, zero_add,
      laplaceBeltrami_smul 𝓘(ℝ) (-r) hc2_id 0]
  have hderiv_lap :
      -deriv (fun r ↦ metricLaplaceBeltrami 𝓘(ℝ) expLineMetric (fun x : ℝ ↦ 2 - r * x) 0) 0 =
        metricLaplaceBeltrami 𝓘(ℝ) expLineMetric id 0 := by
    simp_rw [hlap_lin]
    have hd : HasDerivAt (fun r : ℝ ↦ -r * metricLaplaceBeltrami 𝓘(ℝ) expLineMetric id 0)
        (-metricLaplaceBeltrami 𝓘(ℝ) expLineMetric id 0) 0 :=
      (((hasDerivAt_id (0 : ℝ)).neg).mul_const _).congr_deriv (by ring)
    rw [hd.deriv, neg_neg]
  rw [hg00, hchrist, hderiv_lap]
  exact ⟨by norm_num, rfl, by linarith⟩

end ErrataCounterexamples

end Papers.arxiv_2411_03353
