module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import Papers.arxiv_2403_12270.DeSitterDiffusion

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Ehlers' Transport Divergence Identities on Lorentzian Mass-Shell Bundles

This module proves the genuine Levi-Civita divergence identities (Ehlers' transport identities)
used in Section 3.3 (Theorems 13–15 and Corollary 16) of Basquens, Lasanta, Mompó, Varo, and
Villaseñor (`arXiv:2403.12270v2`, *Spacetime symmetries and geometric diffusion*):

1. **Spacetime Levi-Civita divergence & global divergence**: `spacetimeDivergence`,
   `spacetimeDivergence_smul_const`, and `integral_spacetimeDivergence_eq_zero`.
2. **Parallel section vs. spray derivative & chain rules**: `chartTrivializedScalar`,
   `mvfderiv_comp_parallelSection_eq_sprayDeriv`, and `massShellGeodesicSprayDeriv_mul_log`.
3. **Lorentzian energy bounds & local-frame differentiation**:
   `integrable_massShellTimeCoord_rpow`, `massShellTimeCoord_le_timeOrientation_pair`, and
   `mvfderiv_integral_massShellFrameSection`.
4. **Vector Ehlers transport divergence theorem**: `spacetimeDivergence_fiberMomentVec` proving
   both `MDiffAt (T% X) x₀` and `(div_g X_Φ)(x₀) = m⁻¹ ∫ (𝓛_{L_m} Φ) dσ^m_{x₀}`.

## Source correspondence

* `main.tex` (`arXiv:2403.12270v2`, Section 3.3, lines 776–854).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix

namespace Papers.arxiv_2403_12270

/-! ### 1. Spacetime Levi-Civita Divergence & Global Divergence Theorem -/

section SpacetimeDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Spacetime divergence `(div_g X)(x) := tr(v ↦ ∇_v X)` of a vector field `X ∈ 𝔛(M)` with
respect to the Levi-Civita connection `g.leviCivitaConnection` of `g`. -/
@[expose] def spacetimeDivergence
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (g.leviCivitaConnection X x).toLinearMap

theorem spacetimeDivergence_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : (x : M) → TangentSpace I x) (x : M) :
    spacetimeDivergence g X x =
      LinearMap.trace ℝ (TangentSpace I x) (g.leviCivitaConnection X x).toLinearMap := rfl

theorem spacetimeDivergence_eq_divVec (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : (x : M) → TangentSpace I x) (x : M) :
    spacetimeDivergence g X x = divVec g.leviCivitaConnection X x := by
  rw [spacetimeDivergence, divVec_def]

/-- Constant scalar linearity `div_g(c • X)(x) = c · (div_g X)(x)` of the Levi-Civita
divergence. -/
theorem spacetimeDivergence_smul_const
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) (X : (x : M) → TangentSpace I x) (x : M)
    (hX : MDiffAt (T% X) x) :
    spacetimeDivergence g (fun y ↦ c • X y) x = c * spacetimeDivergence g X x := by
  have hleib :=
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hX
      ((contMDiffAt_const (n := 1) (c := c) (x := x)).mdifferentiableAt one_ne_zero)
  have hd0 : (d% (fun _ : M ↦ c) x) = 0 := mfderiv_const
  have hconn : (g.leviCivitaConnection (fun y ↦ c • X y) x).toLinearMap =
      c • (g.leviCivitaConnection X x).toLinearMap := by
    ext v
    have hv := DFunLike.congr_fun hleib v
    have hfun : ((fun _ : M ↦ c) • X) = fun y ↦ c • X y := rfl
    rw [hfun] at hv
    simpa [hd0] using hv
  rw [spacetimeDivergence, hconn, map_smul, smul_eq_mul, spacetimeDivergence]

/-- **Global pseudo-Riemannian divergence theorem** for `spacetimeDivergence` on a boundaryless
manifold: for any compactly supported `C¹` vector field `X`, `∫ div_g X ∂g.volume = 0`. -/
theorem integral_spacetimeDivergence_eq_zero [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [SigmaCompactSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    (hc : HasCompactSupport (β := E) X) :
    ∫ x, spacetimeDivergence g X x ∂g.volume = 0 := by
  simp_rw [spacetimeDivergence_eq_divVec]
  exact g.integral_divVec_eq_zero hX hc

/-- **Global pseudo-Riemannian divergence theorem on a compact boundaryless manifold**:
for every `C¹` vector field `X`, `∫ div_g X ∂g.volume = 0`. -/
theorem integral_spacetimeDivergence_eq_zero_of_compactSpace [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X)) :
    ∫ x, spacetimeDivergence g X x ∂g.volume = 0 := by
  simp_rw [spacetimeDivergence_eq_divVec]
  exact g.integral_divVec_eq_zero_of_compactSpace hX

end SpacetimeDivergence

/-! ### 2. Parallel Section Derivative vs. Geodesic Spray Derivative & Chain Rules -/

section ParallelSectionSpray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local chart-trivialization representation of a scalar observable
`Φ : TotalSpace E (TangentSpace I (M := M)) → ℝ` around a base point `x₀ : M`:
`(z, u) ↦ Φ ⟨ψ₀.symm z, e₀.symmL ℝ (ψ₀.symm z) u⟩`. -/
@[expose] def chartTrivializedScalar (x₀ : M)
    (Φ : TotalSpace E (TangentSpace I (M := M)) → ℝ) (p : E × E) : ℝ :=
  Φ ⟨(extChartAt I x₀).symm p.1,
    (trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm p.1) p.2⟩

omit [FiniteDimensional ℝ E] in
theorem chartTrivializedScalar_def (x₀ : M)
    (Φ : TotalSpace E (TangentSpace I (M := M)) → ℝ) (p : E × E) :
    chartTrivializedScalar (I := I) x₀ Φ p =
      Φ ⟨(extChartAt I x₀).symm p.1,
        (trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm p.1) p.2⟩ := rfl

/-- Differentiating `y ↦ Φ ⟨y, V y⟩` at `x₀` along `w ∈ T_{x₀} M` when `(∇ V)(x₀) = 0` yields the
horizontal directional derivative `observerDirectionalDeriv g Φ ⟨x₀, V x₀⟩ (w, 0)`: the Christoffel
term `-Γ_{x₀}(w, V x₀)` arises directly from `mvfderiv I v_coord x₀ w + Γ_{x₀}(V x₀, w) = 0` and
torsion-freeness `Γ_{x₀}(V x₀, w) = Γ_{x₀}(w, V x₀)`. -/
theorem mvfderiv_comp_parallelSection_eq_observerDirectionalDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x₀ : M} {V : (y : M) → TangentSpace I y}
    (hV_mdiff : MDiffAt (T% V) x₀)
    (hV_par : g.leviCivitaConnection V x₀ = 0)
    {Φ : TotalSpace E (TangentSpace I (M := M)) → ℝ}
    (hΦ_diff : DifferentiableAt ℝ (chartTrivializedScalar (I := I) x₀ Φ)
      (extChartAt I x₀ x₀,
        (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ (V x₀)))
    (w : TangentSpace I x₀) :
    mvfderiv I (fun y : M ↦ Φ ⟨y, V y⟩) x₀ w =
      observerDirectionalDeriv g Φ ⟨x₀, V x₀⟩ { baseVec := w, connVec := 0 } := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  set ψ₀ := extChartAt I x₀
  set e₀ := trivializationAt E (TangentSpace I) x₀
  let z₀ : E := ψ₀ x₀
  let v₀ : E := e₀.continuousLinearMapAt ℝ x₀ (V x₀)
  have hx₀_src : x₀ ∈ ψ₀.source := mem_extChartAt_source x₀
  have hx₀_chart : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hx₀_base : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let v_coord : M → E := fun y ↦ (e₀ ⟨y, V y⟩).2
  have hv_mdiff : MDiffAt v_coord x₀ :=
    (e₀.mdifferentiableAt_section_iff I _ hx₀_base).mp hV_mdiff
  have hv_at : v_coord x₀ = v₀ :=
    (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₀ hx₀_base (V x₀)).symm
  have hV_ev : (fun y ↦ e₀.symm y (v_coord y)) =ᶠ[𝓝 x₀] V := by
    filter_upwards [e₀.open_baseSet.mem_nhds hx₀_base] with y hy
    exact e₀.symm_apply_apply_mk hy (V y)
  have hsymm_mdiff : MDiffAt (T% (fun y ↦ e₀.symm y (v_coord y))) x₀ :=
    hV_mdiff.congr_of_eventuallyEq (hV_ev.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy)
  have hcov_eq :
      g.leviCivitaConnection (fun y ↦ e₀.symm y (v_coord y)) x₀ =
        g.leviCivitaConnection V x₀ :=
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hsymm_mdiff hV_mdiff univ_mem hV_ev
  let u_w : E := e₀.continuousLinearMapAt ℝ x₀ w
  have hu_symm : e₀.symm x₀ u_w = w := by
    rw [← e₀.symmL_apply (R := ℝ) hx₀_base]
    exact e₀.symmL_continuousLinearMapAt hx₀_base w
  have hu_self : u_w = (w : E) := continuousLinearMapAt_trivializationAt_self x₀ w
  have hcov_coord :=
    covariantDerivative_symm_comp_apply_symm (Module.finBasis ℝ E)
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet))
      hx₀_base hv_mdiff u_w
  rw [hcov_eq, hV_par, zero_apply, hu_symm, hv_at] at hcov_coord
  have hdv_add :
      mvfderiv I v_coord x₀ w +
        christoffelMap (Module.finBasis ℝ E)
          (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) x₀ v₀ u_w = 0 := by
    have hclm := congrArg (e₀.continuousLinearMapAt ℝ x₀) hcov_coord.symm
    rw [map_zero, ← e₀.symmL_apply (R := ℝ) hx₀_base,
      e₀.continuousLinearMapAt_symmL (R := ℝ) hx₀_base] at hclm
    exact hclm
  have hΓ_comm :
      christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) x₀ v₀ u_w =
      christoffelMap (Module.finBasis ℝ E)
        (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) x₀ w v₀ := by
    rw [hu_self]
    exact christoffelMap_comm
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
        g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      (Module.finBasis ℝ E) x₀ hx₀_src v₀ w
  have hdv_eq :
      mvfderiv I v_coord x₀ w =
        -christoffelMap (Module.finBasis ℝ E)
          (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) x₀ w v₀ := by
    rw [hΓ_comm] at hdv_add
    exact eq_neg_of_add_eq_zero_left hdv_add
  have hψ_mdiff : MDiffAt ψ₀ x₀ := mdifferentiableAt_extChartAt hx₀_chart
  let γ : M → E × E := fun y ↦
    ContinuousLinearMap.inl ℝ E E (ψ₀ y) + ContinuousLinearMap.inr ℝ E E (v_coord y)
  let γ₀ : M → E × E := fun y ↦
    ContinuousLinearMap.inl ℝ E E (ψ₀ y) + ContinuousLinearMap.inr ℝ E E v₀
  have hγ_at : γ x₀ = (z₀, v₀) := by
    ext <;> simp [γ, z₀, hv_at]
  have hγ₀_at : γ₀ x₀ = (z₀, v₀) := by
    ext <;> simp [γ₀, z₀]
  have hγ_mdiff : MDifferentiableAt I 𝓘(ℝ, E × E) γ x₀ :=
    (((ContinuousLinearMap.inl ℝ E E).mdifferentiableAt).comp x₀ hψ_mdiff).add
      (((ContinuousLinearMap.inr ℝ E E).mdifferentiableAt).comp x₀ hv_mdiff)
  have hγ₀_mdiff : MDifferentiableAt I 𝓘(ℝ, E × E) γ₀ x₀ :=
    (((ContinuousLinearMap.inl ℝ E E).mdifferentiableAt).comp x₀ hψ_mdiff).add
      (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, E × E)))
  have hγ_mvf : mvfderiv I γ x₀ w = (tangentToModel w, mvfderiv I v_coord x₀ w) := by
    have h1 : MDifferentiableAt I 𝓘(ℝ, E × E) (ContinuousLinearMap.inl ℝ E E ∘ ψ₀) x₀ :=
      ((ContinuousLinearMap.inl ℝ E E).mdifferentiableAt).comp x₀ hψ_mdiff
    have h2 : MDifferentiableAt I 𝓘(ℝ, E × E) (ContinuousLinearMap.inr ℝ E E ∘ v_coord) x₀ :=
      ((ContinuousLinearMap.inr ℝ E E).mdifferentiableAt).comp x₀ hv_mdiff
    change mvfderiv I ((ContinuousLinearMap.inl ℝ E E ∘ ψ₀) +
      (ContinuousLinearMap.inr ℝ E E ∘ v_coord)) x₀ w = _
    rw [mvfderiv_add h1 h2, add_apply,
      (ContinuousLinearMap.inl ℝ E E).mvfderiv_comp_apply hψ_mdiff w,
      (ContinuousLinearMap.inr ℝ E E).mvfderiv_comp_apply hv_mdiff w,
      mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl w]
    change (tangentToModel w + 0, 0 + mvfderiv I v_coord x₀ w) = _
    simp only [add_zero, zero_add]
  have hγ₀_mvf : mvfderiv I γ₀ x₀ w = (tangentToModel w, (0 : E)) := by
    have h1 : MDifferentiableAt I 𝓘(ℝ, E × E) (ContinuousLinearMap.inl ℝ E E ∘ ψ₀) x₀ :=
      ((ContinuousLinearMap.inl ℝ E E).mdifferentiableAt).comp x₀ hψ_mdiff
    change mvfderiv I ((ContinuousLinearMap.inl ℝ E E ∘ ψ₀) +
      fun _ ↦ ContinuousLinearMap.inr ℝ E E v₀) x₀ w = _
    rw [mvfderiv_add h1 (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, E × E))), add_apply,
      (ContinuousLinearMap.inl ℝ E E).mvfderiv_comp_apply hψ_mdiff w,
      mvfderiv_const, zero_apply,
      mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl w]
    change ContinuousLinearMap.inl ℝ E E (tangentToModel w) + 0 = _
    ext <;> simp
  have hΦ_ev : (fun y ↦ Φ ⟨y, V y⟩) =ᶠ[𝓝 x₀] chartTrivializedScalar (I := I) x₀ Φ ∘ γ := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx₀_src] with y hy
    have hyb : y ∈ e₀.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]
      exact hy
    have hγy : γ y = (ψ₀ y, v_coord y) := by ext <;> simp [γ]
    dsimp only [Function.comp_apply, chartTrivializedScalar]
    rw [hγy, ψ₀.left_inv hy, e₀.symmL_apply (R := ℝ) hyb, e₀.symm_apply_apply_mk hyb (V y)]
  have hΦ₀_ev :
      (fun y ↦ Φ ⟨y, e₀.symmL ℝ y v₀⟩) =ᶠ[𝓝 x₀]
        chartTrivializedScalar (I := I) x₀ Φ ∘ γ₀ := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx₀_src] with y hy
    have hγ₀y : γ₀ y = (ψ₀ y, v₀) := by ext <;> simp [γ₀]
    dsimp only [Function.comp_apply, chartTrivializedScalar]
    rw [hγ₀y, ψ₀.left_inv hy]
  have hΦ_γ : DifferentiableAt ℝ (chartTrivializedScalar (I := I) x₀ Φ) (γ x₀) :=
    hγ_at.symm ▸ hΦ_diff
  have hΦ_γ₀ : DifferentiableAt ℝ (chartTrivializedScalar (I := I) x₀ Φ) (γ₀ x₀) :=
    hγ₀_at.symm ▸ hΦ_diff
  have hlhs :
      mvfderiv I (fun y ↦ Φ ⟨y, V y⟩) x₀ w =
        fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z₀, v₀)
          (tangentToModel w, mvfderiv I v_coord x₀ w) := by
    rw [hΦ_ev.mvfderiv_eq,
      mvfderiv_comp_apply_of_differentiableAt (g := γ) hΦ_γ hγ_mdiff w, hγ_at, hγ_mvf]
  have hbase_term :
      mvfderiv I (fun y ↦ Φ ⟨y, e₀.symmL ℝ y v₀⟩) x₀ w =
        fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z₀, v₀) (tangentToModel w, 0) := by
    rw [hΦ₀_ev.mvfderiv_eq,
      mvfderiv_comp_apply_of_differentiableAt (g := γ₀) hΦ_γ₀ hγ₀_mdiff w, hγ₀_at, hγ₀_mvf]
  let g_fib : E → ℝ := fun z ↦ Φ ⟨x₀, z⟩
  let ι_E : E → E × E := fun z ↦ (z₀, 0) + ContinuousLinearMap.inr ℝ E E z
  have hg_fib_eq : g_fib = chartTrivializedScalar (I := I) x₀ Φ ∘ ι_E := by
    ext z
    have hp : ι_E z = (z₀, z) := by ext <;> simp [ι_E]
    dsimp only [g_fib, Function.comp_apply, chartTrivializedScalar, z₀]
    rw [hp, extChartAt_to_inv x₀, symmL_trivializationAt_self x₀ z]
  have hv₀_self : v₀ = tangentToModel (V x₀) :=
    continuousLinearMapAt_trivializationAt_self x₀ (V x₀)
  have hι_at : ι_E (tangentToModel (V x₀)) = (z₀, v₀) := by
    rw [hv₀_self]; ext <;> simp [ι_E]
  have hfib_term :
      fderiv ℝ g_fib (tangentToModel (V x₀))
          (tangentToModel (0 - e₀.symmL ℝ x₀
            (christoffelMap (Module.finBasis ℝ E)
              (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) x₀ w v₀))) =
        fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z₀, v₀)
          (0, mvfderiv I v_coord x₀ w) := by
    have hι_hd : HasFDerivAt ι_E (ContinuousLinearMap.inr ℝ E E) (tangentToModel (V x₀)) := by
      have h0 := (hasFDerivAt_const (z₀, (0 : E)) (tangentToModel (V x₀))).add
        ((ContinuousLinearMap.inr ℝ E E).hasFDerivAt (x := tangentToModel (V x₀)))
      rw [zero_add] at h0
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hΦ_at : HasFDerivAt (chartTrivializedScalar (I := I) x₀ Φ)
        (fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z₀, v₀))
        (ι_E (tangentToModel (V x₀))) :=
      hι_at.symm ▸ hΦ_diff.hasFDerivAt
    have hcomp := hΦ_at.comp (tangentToModel (V x₀)) hι_hd
    rw [hg_fib_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, zero_sub]
    have hneg_symm :
        tangentToModel (-(e₀.symmL ℝ x₀
          (christoffelMap (Module.finBasis ℝ E)
            (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) x₀ w v₀))) =
        mvfderiv I v_coord x₀ w := by
      rw [symmL_trivializationAt_self x₀, hdv_eq]
      rfl
    rw [hneg_symm]
    rfl
  rw [observerDirectionalDeriv_def]
  dsimp only
  change mvfderiv I (fun y ↦ Φ ⟨y, V y⟩) x₀ w =
    mvfderiv I (fun y ↦ Φ ⟨y, e₀.symmL ℝ y v₀⟩) x₀ w +
      fderiv ℝ g_fib (tangentToModel (V x₀))
        (tangentToModel (0 - e₀.symmL ℝ x₀
          (christoffelMap (Module.finBasis ℝ E)
            (g.leviCivitaConnection.isCovariantDerivativeOn (s := e₀.baseSet)) x₀ w v₀)))
  rw [hlhs, hbase_term, hfib_term, ← map_add]
  congr 1
  ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]

/-- **Key Geometric Identity for Ehlers' Transport Formula**:
Along any vector field `V` covariant-constant at `x₀` (`(∇ V)(x₀) = 0`), the base-manifold
directional derivative of `y ↦ Φ ⟨y, V y⟩` at `x₀` in direction `V x₀` equals the geodesic spray
derivative `(𝓛_{L_m} Φ)(x₀, V x₀)`. -/
theorem mvfderiv_comp_parallelSection_eq_sprayDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x₀ : M} {V : (y : M) → TangentSpace I y}
    (hV_mdiff : MDiffAt (T% V) x₀)
    (hV_par : g.leviCivitaConnection V x₀ = 0)
    {Φ : TotalSpace E (TangentSpace I (M := M)) → ℝ}
    (hΦ_diff : DifferentiableAt ℝ (chartTrivializedScalar (I := I) x₀ Φ)
      (extChartAt I x₀ x₀,
        (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ (V x₀))) :
    mvfderiv I (fun y : M ↦ Φ ⟨y, V y⟩) x₀ (V x₀) =
      massShellGeodesicSprayDeriv g Φ ⟨x₀, V x₀⟩ :=
  mvfderiv_comp_parallelSection_eq_observerDirectionalDeriv g hV_mdiff hV_par hΦ_diff (V x₀)

/-- Constant scalar linearity `𝓛_{L_m}(c · Φ)(v) = c · (𝓛_{L_m} Φ)(v)`. -/
theorem massShellGeodesicSprayDeriv_const_mul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) (Φ : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (v : TotalSpace E (TangentSpace I (M := M))) :
    massShellGeodesicSprayDeriv g (fun p ↦ c * Φ p) v =
      c * massShellGeodesicSprayDeriv g Φ v := by
  rw [massShellGeodesicSprayDeriv_def, massShellGeodesicSprayDeriv_def,
    observerDirectionalDeriv_def, observerDirectionalDeriv_def]
  dsimp only
  let f₀ : M → ℝ := fun y ↦ Φ ⟨y, (trivializationAt E (TangentSpace I) v.1).symmL ℝ y
    ((trivializationAt E (TangentSpace I) v.1).continuousLinearMapAt ℝ v.1 v.2)⟩
  have h1 : mvfderiv I (fun y ↦ c * f₀ y) v.1 (geodesicSprayVec v).baseVec =
      c * mvfderiv I f₀ v.1 (geodesicSprayVec v).baseVec := by
    change mvfderiv I (c • f₀) v.1 (geodesicSprayVec v).baseVec = _
    rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  have h2 : fderiv ℝ (fun z : E ↦ c * Φ ⟨v.1, z⟩) (tangentToModel v.2) =
      c • fderiv ℝ (fun z : E ↦ Φ ⟨v.1, z⟩) (tangentToModel v.2) :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun z : E ↦ Φ ⟨v.1, z⟩) c) _
  change mvfderiv I (fun y ↦ c * f₀ y) v.1 (geodesicSprayVec v).baseVec +
      fderiv ℝ (fun z : E ↦ c * Φ ⟨v.1, z⟩) (tangentToModel v.2) (tangentToModel _) =
    c * (mvfderiv I f₀ v.1 (geodesicSprayVec v).baseVec +
      fderiv ℝ (fun z : E ↦ Φ ⟨v.1, z⟩) (tangentToModel v.2) (tangentToModel _))
  rw [h1, h2, smul_apply, smul_eq_mul]; ring

/-- Entropy chain rule for the geodesic spray derivative:
`𝓛_{L_m}(f log f)(v) = (𝓛_{L_m} f)(v) · (log f(v) + 1)` whenever `f(v) > 0` and `f` is
chart-differentiable at `v`. -/
theorem massShellGeodesicSprayDeriv_mul_log
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : TotalSpace E (TangentSpace I (M := M)) → ℝ}
    {v : TotalSpace E (TangentSpace I (M := M))}
    (hf_diff : DifferentiableAt ℝ (chartTrivializedScalar (I := I) v.1 f)
      (extChartAt I v.1 v.1,
        (trivializationAt E (TangentSpace I) v.1).continuousLinearMapAt ℝ v.1 v.2))
    (hf_pos : 0 < f v) :
    massShellGeodesicSprayDeriv g (fun p ↦ f p * Real.log (f p)) v =
      massShellGeodesicSprayDeriv g f v * (Real.log (f v) + 1) := by
  set x₀ := v.1
  set ψ₀ := extChartAt I x₀
  set e₀ := trivializationAt E (TangentSpace I) x₀
  let z₀ : E := ψ₀ x₀
  let v₀ : E := e₀.continuousLinearMapAt ℝ x₀ v.2
  have hx₀_src : x₀ ∈ ψ₀.source := mem_extChartAt_source x₀
  have hx₀_chart : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hx₀_base : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let η : ℝ → ℝ := fun t ↦ t * Real.log t
  have hη_deriv : HasDerivAt η (Real.log (f v) + 1) (f v) := by
    refine ((hasDerivAt_id (f v)).mul (Real.hasDerivAt_log hf_pos.ne')).congr_deriv ?_
    simp [mul_inv_cancel₀ hf_pos.ne']
  let g_base : M → ℝ := fun y ↦ f ⟨y, e₀.symmL ℝ y v₀⟩
  have hg_at : g_base x₀ = f v := by
    dsimp only [g_base, v₀]
    rw [e₀.symmL_continuousLinearMapAt hx₀_base v.2]
  have hψ_mdiff : MDiffAt ψ₀ x₀ := mdifferentiableAt_extChartAt hx₀_chart
  let γ₀ : M → E × E := fun y ↦
    ContinuousLinearMap.inl ℝ E E (ψ₀ y) + ContinuousLinearMap.inr ℝ E E v₀
  have hγ₀_at : γ₀ x₀ = (z₀, v₀) := by ext <;> simp [γ₀, z₀]
  have hγ₀_mdiff : MDifferentiableAt I 𝓘(ℝ, E × E) γ₀ x₀ :=
    (((ContinuousLinearMap.inl ℝ E E).mdifferentiableAt).comp x₀ hψ_mdiff).add
      (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, E × E)))
  have hg_ev : g_base =ᶠ[𝓝 x₀] chartTrivializedScalar (I := I) x₀ f ∘ γ₀ := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx₀_src] with y hy
    have hγ₀y : γ₀ y = (ψ₀ y, v₀) := by ext <;> simp [γ₀]
    dsimp only [g_base, Function.comp_apply, chartTrivializedScalar]
    rw [hγ₀y, ψ₀.left_inv hy]
  have hf_γ₀ : MDifferentiableAt 𝓘(ℝ, E × E) 𝓘(ℝ, ℝ)
      (chartTrivializedScalar (I := I) x₀ f) (γ₀ x₀) :=
    (hγ₀_at.symm ▸ hf_diff).mdifferentiableAt
  have hg_mdiff : MDiffAt g_base x₀ :=
    (hf_γ₀.comp x₀ hγ₀_mdiff).congr_of_eventuallyEq hg_ev
  have hbase_chain :
      mvfderiv I (η ∘ g_base) x₀ (geodesicSprayVec v).baseVec =
        (Real.log (f v) + 1) * mvfderiv I g_base x₀ (geodesicSprayVec v).baseVec := by
    rw [mvfderiv_scalar_comp hg_mdiff (by rw [hg_at]; exact hη_deriv.differentiableAt),
      hg_at, hη_deriv.deriv, smul_apply, smul_eq_mul]
  let g_fib : E → ℝ := fun z ↦ f ⟨x₀, z⟩
  let ι_E : E → E × E := fun z ↦ (z₀, 0) + ContinuousLinearMap.inr ℝ E E z
  have hg_fib_eq : g_fib = chartTrivializedScalar (I := I) x₀ f ∘ ι_E := by
    ext z
    have hp : ι_E z = (z₀, z) := by ext <;> simp [ι_E]
    dsimp only [g_fib, Function.comp_apply, chartTrivializedScalar, z₀]
    rw [hp, extChartAt_to_inv x₀, symmL_trivializationAt_self x₀ z]
  have hv₀_self : v₀ = tangentToModel v.2 :=
    continuousLinearMapAt_trivializationAt_self x₀ v.2
  have hι_at : ι_E (tangentToModel v.2) = (z₀, v₀) := by
    rw [hv₀_self]; ext <;> simp [ι_E]
  have hg_fib_diff : DifferentiableAt ℝ g_fib (tangentToModel v.2) := by
    rw [hg_fib_eq]
    have hlin : DifferentiableAt ℝ ι_E (tangentToModel v.2) :=
      (differentiableAt_const _).add ((ContinuousLinearMap.inr ℝ E E).differentiableAt)
    exact (hι_at.symm ▸ hf_diff).comp (tangentToModel v.2) hlin
  have hfib_hd :
      HasFDerivAt (η ∘ g_fib)
        ((Real.log (f v) + 1) • fderiv ℝ g_fib (tangentToModel v.2))
        (tangentToModel v.2) := by
    have hfv : g_fib (tangentToModel v.2) = f v := rfl
    exact (hfv ▸ hη_deriv).comp_hasFDerivAt (tangentToModel v.2) hg_fib_diff.hasFDerivAt
  rw [massShellGeodesicSprayDeriv_def, massShellGeodesicSprayDeriv_def,
    observerDirectionalDeriv_def, observerDirectionalDeriv_def]
  dsimp only
  change mvfderiv I (η ∘ g_base) x₀ (geodesicSprayVec v).baseVec +
      fderiv ℝ (η ∘ g_fib) (tangentToModel v.2) (tangentToModel _) =
    (mvfderiv I g_base x₀ (geodesicSprayVec v).baseVec +
      fderiv ℝ g_fib (tangentToModel v.2) (tangentToModel _)) *
      (Real.log (f v) + 1)
  rw [hbase_chain, hfib_hd.fderiv, smul_apply, smul_eq_mul]
  ring

end ParallelSectionSpray

/-! ### 3. Lorentzian Energy Bounds & Master Parametric Integral Differentiation -/

/-- **Optimal polynomial `L¹` integrability on `U^m_x M`**:
`w ↦ (massShellTimeCoord m w) ^ (-p)` is integrable on `(Fin n → ℝ, volume)` for every `m > 0`
and every real exponent `p > n`. -/
theorem integrable_massShellTimeCoord_rpow (n : ℕ) {m p : ℝ} (hm : 0 < m) (hp : (n : ℝ) < p) :
    Integrable (fun w : Fin n → ℝ ↦ (massShellTimeCoord m w) ^ (-p)) volume := by
  have hc_pos : 0 < min (m ^ 2) 1 := lt_min (sq_pos_of_pos hm) one_pos
  have hnorm_sq : ∀ w : Fin n → ℝ, ‖w‖ ^ 2 ≤ ∑ i : Fin n, (w i) ^ 2 := fun w ↦ by
    have hsqrt : ‖w‖ ≤ Real.sqrt (∑ i : Fin n, (w i) ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hsqrt 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hdom : Integrable (fun w : Fin n → ℝ ↦
      (min (m ^ 2) 1) ^ (-p / 2) * (1 + ‖w‖ ^ 2) ^ (-p / 2)) volume :=
    (integrable_rpow_neg_one_add_norm_sq (by simpa using hp)).const_mul _
  have hcont : Continuous (fun w : Fin n → ℝ ↦ (massShellTimeCoord m w) ^ (-p)) :=
    (contDiff_massShellTimeCoord hm).continuous.rpow_const fun w ↦
      Or.inl (massShellTimeCoord_pos hm w).ne'
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  set R := massShellTimeCoord m w
  have hR_pos : 0 < R := massShellTimeCoord_pos hm w
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _)]
  have hR_sq : R ^ 2 = m ^ 2 + ∑ i : Fin n, (w i) ^ 2 := massShellTimeCoord_sq w
  have hbase_le : min (m ^ 2) 1 * (1 + ‖w‖ ^ 2) ≤ R ^ 2 := by
    rw [hR_sq, mul_add, mul_one]
    have h1 : min (m ^ 2) 1 ≤ m ^ 2 := min_le_left _ _
    have h2 : min (m ^ 2) 1 * ‖w‖ ^ 2 ≤ 1 * ∑ i : Fin n, (w i) ^ 2 :=
      mul_le_mul (min_le_right _ _) (hnorm_sq w) (sq_nonneg _) zero_le_one
    linarith
  have hpow_eq : R ^ (-p) = (R ^ 2) ^ (-p / 2) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]; ring_nf
  rw [hpow_eq, ← Real.mul_rpow hc_pos.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hc_pos (by positivity)) hbase_le (by linarith)

section MasterParametricIntegral

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Coordinate bound `|prependCoord (massShellTimeCoord m w) w K| ≤ massShellTimeCoord m w` for
every `K : Fin (1 + n)` when `m > 0`. -/
lemma abs_prependCoord_massShellTimeCoord_le {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ)
    (K : Fin (1 + n)) :
    |prependCoord (massShellTimeCoord m w) w K| ≤ massShellTimeCoord m w := by
  rcases K with ⟨_ | i, hi⟩
  · rw [show (⟨0, hi⟩ : Fin (1 + n)) = 0 from rfl, prependCoord_zero,
      abs_of_pos (massShellTimeCoord_pos hm w)]
  · rw [show (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ from
      Fin.ext (Nat.add_comm i 1), prependCoord_natAdd]
    exact abs_coord_le_massShellTimeCoord hm w ⟨i, by omega⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma continuous_prependCoord_massShellTimeCoord {m : ℝ} (hm : 0 < m) (K : Fin (1 + n)) :
    Continuous (fun w : Fin n → ℝ ↦ prependCoord (massShellTimeCoord m w) w K) := by
  rcases K with ⟨_ | i, hi⟩
  · simpa [show (⟨0, hi⟩ : Fin (1 + n)) = 0 from rfl, prependCoord_zero] using
      (contDiff_massShellTimeCoord hm).continuous
  · rw [show (fun w : Fin n → ℝ ↦ prependCoord (massShellTimeCoord m w) w ⟨i + 1, hi⟩) =
        fun w ↦ w ⟨i, by omega⟩ from funext fun w ↦ by
      rw [show (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ from
        Fin.ext (Nat.add_comm i 1), prependCoord_natAdd]]
    exact (continuous_apply (⟨i, by omega⟩ : Fin n) :
      Continuous fun w : Fin n → ℝ ↦ w ⟨i, by omega⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma continuousAt_sum_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {a₀ : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a₀) : ContinuousAt (fun a ↦ ∑ i ∈ s, f i a) a₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [FiniteDimensional ℝ E] in
/-- **Lorentzian Cauchy–Schwarz Energy Comparison on `U^m_y M`**:
In any orthochronous Lorentzian frame `b` at `y`, with `q = -g_y(τ_y, τ_y) > 0` and
`τ_0 = -g_y(τ_y, b(e_0)) > 0`, every mass-shell vector `V(w) = b(prependCoord v⁰(w) w)` (`m > 0`)
satisfies
`(q / (2 τ_0)) v⁰(w) ≤ -g_y(τ_y, V(w)) ≤ (∑_K |g_y(τ_y, b(e_K))|) v⁰(w)`. -/
theorem massShellTimeCoord_le_timeOrientation_pair
    {τ_or : TimeOrientation g} {y : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I y}
    (hb : IsOrthochronousFrame τ_or n y b)
    {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ) :
    let q : ℝ := -g y (τ_or y) (τ_or y)
    let τ_0 : ℝ := -g y (τ_or y) (b (Pi.single 0 1))
    let V : TangentSpace I y := b (prependCoord (massShellTimeCoord m w) w)
    0 < q ∧ 0 < τ_0 ∧
      (q / (2 * τ_0)) * massShellTimeCoord m w ≤ -g y (τ_or y) V ∧
      -g y (τ_or y) V ≤
        (∑ K : Fin (1 + n), |g y (τ_or y) (b (Pi.single K 1))|) * massShellTimeCoord m w := by
  intro q τ_0 V
  have hq_pos : 0 < q := neg_pos.mpr (τ_or.timelike y)
  have hτ0_pos : 0 < τ_0 := neg_pos.mpr ((isFutureTimelikeVector_iff _ _ _).mp hb.2).2
  set R := massShellTimeCoord m w
  have hR_pos : 0 < R := massShellTimeCoord_pos hm w
  have hc_coord : ∀ K : Fin (1 + n),
      b.symm (τ_or y) K = minkowskiSign n K * g y (τ_or y) (b (Pi.single K 1)) := by
    intro K
    have hpair : g y (τ_or y) (b (Pi.single K 1)) = minkowskiSign n K * b.symm (τ_or y) K := by
      conv_lhs => rw [← b.apply_symm_apply (τ_or y)]
      rw [g_orthochronousFrame_sum hb, Finset.sum_eq_single K]
      · simp
      · intro L _ hLK; simp [Pi.single_eq_of_ne hLK]
      · intro h; exact absurd (Finset.mem_univ K) h
    calc b.symm (τ_or y) K
        = (minkowskiSign n K * minkowskiSign n K) * b.symm (τ_or y) K := by
            rw [minkowskiSign_mul_self, one_mul]
      _ = minkowskiSign n K * (minkowskiSign n K * b.symm (τ_or y) K) := by ring
      _ = minkowskiSign n K * g y (τ_or y) (b (Pi.single K 1)) := by rw [← hpair]
  have hq_expand :
      q = τ_0 ^ 2 - ∑ i : Fin n, (g y (τ_or y) (b (Pi.single (Fin.natAdd 1 i) 1))) ^ 2 := by
    have hnorm : g y (τ_or y) (τ_or y) = g y (b (b.symm (τ_or y))) (b (b.symm (τ_or y))) := by
      rw [b.apply_symm_apply]
    dsimp only [q]
    rw [hnorm, g_orthochronousFrame_sum hb, sum_fin_one_add]
    simp only [hc_coord, minkowskiSign_zero, minkowskiSign_natAdd]
    have hsp : (∑ i : Fin n,
        (1 : ℝ) * ((1 : ℝ) * g y (τ_or y) (b (Pi.single (Fin.natAdd 1 i) 1))) *
          ((1 : ℝ) * g y (τ_or y) (b (Pi.single (Fin.natAdd 1 i) 1)))) =
        ∑ i : Fin n, (g y (τ_or y) (b (Pi.single (Fin.natAdd 1 i) 1))) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsp]
    dsimp only [τ_0]
    ring
  have hV_pair :
      -g y (τ_or y) V =
        τ_0 * R - ∑ i : Fin n, g y (τ_or y) (b (Pi.single (Fin.natAdd 1 i) 1)) * w i := by
    have h1 : g y (τ_or y) V = g y (b (b.symm (τ_or y))) (b (prependCoord R w)) := by
      rw [b.apply_symm_apply]
    rw [h1, g_orthochronousFrame_sum hb, sum_fin_one_add]
    simp only [hc_coord, minkowskiSign_zero, minkowskiSign_natAdd, prependCoord_zero,
      prependCoord_natAdd]
    have hsp : (∑ i : Fin n,
        (1 : ℝ) * ((1 : ℝ) * g y (τ_or y) (b (Pi.single (Fin.natAdd 1 i) 1))) * w i) =
        ∑ i : Fin n, g y (τ_or y) (b (Pi.single (Fin.natAdd 1 i) 1)) * w i :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsp]
    dsimp only [τ_0]
    ring
  let S : ℝ := ∑ i : Fin n, g y (τ_or y) (b (Pi.single (Fin.natAdd 1 i) 1)) * w i
  have hcs : S ^ 2 ≤ (τ_0 ^ 2 - q) * R ^ 2 := by
    have h1 : S ^ 2 ≤
        (∑ i : Fin n, (g y (τ_or y) (b (Pi.single (Fin.natAdd 1 i) 1))) ^ 2) *
          (∑ i : Fin n, (w i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hτ_sum : (∑ i : Fin n, (g y (τ_or y) (b (Pi.single (Fin.natAdd 1 i) 1))) ^ 2) =
        τ_0 ^ 2 - q := by linarith [hq_expand]
    have hw_sum : (∑ i : Fin n, (w i) ^ 2) ≤ R ^ 2 := by
      have hsq := massShellTimeCoord_sq (m := m) w
      linarith [sq_pos_of_pos hm]
    have hτ_nn : 0 ≤ τ_0 ^ 2 - q := by
      rw [← hτ_sum]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact h1.trans (by rw [hτ_sum]; exact mul_le_mul_of_nonneg_left hw_sum hτ_nn)
  have hS_sq_le : S ^ 2 ≤ (τ_0 * R) ^ 2 := by
    nlinarith [hq_pos, sq_nonneg R]
  have hS_abs : |S| ≤ τ_0 * R := by
    have hpos_rhs : 0 ≤ τ_0 * R := mul_nonneg hτ0_pos.le hR_pos.le
    simpa [abs_of_nonneg hpos_rhs] using (sq_le_sq.mp hS_sq_le)
  have hlow : (q / (2 * τ_0)) * R ≤ -g y (τ_or y) V := by
    rw [hV_pair]
    change (q / (2 * τ_0)) * R ≤ τ_0 * R - S
    have hdiff_nn : 0 ≤ τ_0 * R - S := by linarith [le_abs_self S, hS_abs]
    have hsum_le : τ_0 * R + S ≤ 2 * τ_0 * R := by linarith [le_abs_self S, hS_abs]
    have hprod : q * R ^ 2 ≤ (τ_0 * R - S) * (2 * τ_0 * R) := by
      have h1 : q * R ^ 2 ≤ (τ_0 * R - S) * (τ_0 * R + S) := by nlinarith [hcs]
      exact h1.trans (mul_le_mul_of_nonneg_left hsum_le hdiff_nn)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hR_pos, hprod]
  have hhigh : -g y (τ_or y) V ≤
      (∑ K : Fin (1 + n), |g y (τ_or y) (b (Pi.single K 1))|) * R := by
    have hV_sum : V = ∑ K : Fin (1 + n), prependCoord R w K • b (Pi.single K 1) := by
      dsimp only [V]
      have hp : prependCoord R w = ∑ K : Fin (1 + n), prependCoord R w K • Pi.single K 1 := by
        ext K; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hp, map_sum]
      exact Finset.sum_congr rfl fun K _ ↦ map_smul b _ _
    have hexp : -g y (τ_or y) V =
        ∑ K : Fin (1 + n), -(prependCoord R w K * g y (τ_or y) (b (Pi.single K 1))) := by
      rw [hV_sum, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [hexp, Finset.sum_mul]
    refine Finset.sum_le_sum fun K _ ↦ ?_
    calc -(prependCoord R w K * g y (τ_or y) (b (Pi.single K 1)))
        ≤ |prependCoord R w K * g y (τ_or y) (b (Pi.single K 1))| := neg_le_abs _
      _ = |g y (τ_or y) (b (Pi.single K 1))| * |prependCoord R w K| := by
            rw [abs_mul, mul_comm]
      _ ≤ |g y (τ_or y) (b (Pi.single K 1))| * R :=
            mul_le_mul_of_nonneg_left (abs_prependCoord_massShellTimeCoord_le hm w K) (abs_nonneg _)
  exact ⟨hq_pos, hτ0_pos, hlow, hhigh⟩

/-- **Master Local Frame Parametric Integral Differentiation Lemma**:
For any smooth local orthochronous frame `(E_vec K)` on an open neighborhood `U` of `x₀` in a
boundaryless Lorentzian manifold, any continuous weight `κ : (Fin n → ℝ) → ℝ` of polynomial growth
`|κ w| ≤ C_κ * v⁰(w)^d_κ`, and any scalar `Φ` on `TM` whose chart derivative along `MassShellFiber`
satisfies the optimal polynomial decay bound `‖D(Φ_chart)‖ ≤ C_dom * (-g(τ, v))^(-p_dom)` with
`p_dom > n + d_κ + 1`, the fiber integral `I_κ(y) = ∫_{ℝ^n} κ(w) Φ(y, V(w, y)) dw` is
differentiable at `x₀` and differentiates under the integral sign. -/
theorem mvfderiv_integral_massShellFrameSection [I.Boundaryless]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m) {x₀ : M}
    {U : Set M} (hU_open : IsOpen U) (hx₀_U : x₀ ∈ U) (hU_sub : U ⊆ (extChartAt I x₀).source)
    {E_vec : Fin (1 + n) → (y : M) → TangentSpace I y}
    {b_loc : (y : M) → (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I y}
    (hE_smooth : ∀ K : Fin (1 + n), ContMDiffOn I I.tangent ∞ (T% (E_vec K)) U)
    (hb_single : ∀ y ∈ U, ∀ K : Fin (1 + n), b_loc y (Pi.single K 1) = E_vec K y)
    (hb_ortho : ∀ y ∈ U, IsOrthochronousFrame τ_or n y (b_loc y))
    {κ : (Fin n → ℝ) → ℝ} (hκ_cont : Continuous κ)
    {C_κ : ℝ} {d_κ : ℕ}
    (hκ_le : ∀ w : Fin n → ℝ, |κ w| ≤ C_κ * (massShellTimeCoord m w) ^ d_κ)
    {Φ : TotalSpace E (TangentSpace I (M := M)) → ℝ}
    (hΦ_int : Integrable
      (fun w : Fin n → ℝ ↦
        κ w * Φ ⟨x₀, ∑ L : Fin (1 + n),
          prependCoord (massShellTimeCoord m w) w L • E_vec L x₀⟩)
      volume)
    {U_dom : Set M} (hU_dom_nhds : U_dom ∈ 𝓝 x₀)
    {C_dom p_dom : ℝ} (hp_dom : (n : ℝ) + (d_κ : ℝ) + 1 < p_dom)
    (hΦ_c1 : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) x₀ Φ)
        (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2))
    (hΦ_dom : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ)
          (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2)‖ ≤
        C_dom * (-g y (τ_or y) v.1) ^ (-p_dom)) :
    let V : (Fin n → ℝ) → (y : M) → TangentSpace I y :=
      fun w y ↦ ∑ L : Fin (1 + n), prependCoord (massShellTimeCoord m w) w L • E_vec L y
    MDiffAt (fun y : M ↦ ∫ w : Fin n → ℝ, κ w * Φ ⟨y, V w y⟩ ∂volume) x₀ ∧
      ∀ u : TangentSpace I x₀,
        Integrable (fun w : Fin n → ℝ ↦ κ w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u) volume ∧
        mvfderiv I (fun y : M ↦ ∫ w : Fin n → ℝ, κ w * Φ ⟨y, V w y⟩ ∂volume) x₀ u =
          ∫ w : Fin n → ℝ, κ w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u ∂volume := by
  intro V
  set ψ₀ := extChartAt I x₀
  set e₀ := trivializationAt E (TangentSpace I) x₀
  let z₀ : E := ψ₀ x₀
  have hx₀_src : x₀ ∈ ψ₀.source := mem_extChartAt_source x₀
  have hx₀_chart : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hz₀_tgt : z₀ ∈ ψ₀.target := ψ₀.map_source hx₀_src
  have hψ_mdiff : MDiffAt ψ₀ x₀ := mdifferentiableAt_extChartAt hx₀_chart
  have hV_eq_b : ∀ (y : M) (hy : y ∈ U) (w : Fin n → ℝ),
      V w y = (massShellCoordHomeomorph hg (hb_ortho y hy) hm w).1 := by
    intro y hy w
    rw [massShellCoordHomeomorph_apply_coe]
    dsimp only [V]
    have hp : prependCoord (massShellTimeCoord m w) w =
        ∑ L : Fin (1 + n), prependCoord (massShellTimeCoord m w) w L • Pi.single L 1 := by
      ext L; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hp, map_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [map_smul, hb_single y hy L]
  let E_z : E → Fin (1 + n) → E := fun z L ↦ (e₀ ⟨ψ₀.symm z, E_vec L (ψ₀.symm z)⟩).2
  have hEz_c1 : ∀ L : Fin (1 + n), ∀ z : E,
      z ∈ ψ₀.target → ψ₀.symm z ∈ U → ContDiffAt ℝ ∞ (fun z' ↦ E_z z' L) z := by
    intro L z hz_t hy_U
    have hy_base : ψ₀.symm z ∈ e₀.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]
      exact hU_sub hy_U
    have hsec : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y ↦ (e₀ ⟨y, E_vec L y⟩).2) (ψ₀.symm z) :=
      (e₀.contMDiffAt_section_iff hy_base).mp
        ((hE_smooth L (ψ₀.symm z) hy_U).contMDiffAt (hU_open.mem_nhds hy_U))
    have hsymm_sm : ContMDiffAt 𝓘(ℝ, E) I ∞ ψ₀.symm z :=
      (contMDiffOn_extChartAt_symm (n := ∞) x₀ z hz_t).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz_t)
    exact contMDiffAt_iff_contDiffAt.mp (hsec.comp z hsymm_sm)
  let q_fn : M → ℝ := fun y ↦ -g y (τ_or y) (τ_or y)
  let τ0_fn : M → ℝ := fun y ↦ -g y (τ_or y) (E_vec 0 y)
  let τsum_fn : M → ℝ := fun y ↦ ∑ K : Fin (1 + n), |g y (τ_or y) (E_vec K y)|
  have hpair_cont : ∀ K : Fin (1 + n), ContinuousAt (fun y ↦ g y (τ_or y) (E_vec K y)) x₀ := by
    intro K
    have hEK_at : ContMDiffAt I I.tangent ∞ (T% (E_vec K)) x₀ :=
      (hE_smooth K x₀ hx₀_U).contMDiffAt (hU_open.mem_nhds hx₀_U)
    have hclm :=
      ((g.contMDiff.contMDiffAt (x := x₀)).clm_bundle_apply
        (τ_or.contMDiff.contMDiffAt (x := x₀))).clm_bundle_apply hEK_at
    exact (contMDiffAt_totalSpace_iff.mp hclm).2.continuousAt
  have hq_cont : ContinuousAt q_fn x₀ := by
    have hclm :=
      ((g.contMDiff.contMDiffAt (x := x₀)).clm_bundle_apply
        (τ_or.contMDiff.contMDiffAt (x := x₀))).clm_bundle_apply
        (τ_or.contMDiff.contMDiffAt (x := x₀))
    exact (contMDiffAt_totalSpace_iff.mp hclm).2.continuousAt.neg
  have hτ0_cont : ContinuousAt τ0_fn x₀ := (hpair_cont 0).neg
  have hτsum_cont : ContinuousAt τsum_fn x₀ :=
    continuousAt_sum_finset Finset.univ fun K _ ↦ (hpair_cont K).abs
  have hq0_pos : 0 < q_fn x₀ := neg_pos.mpr (τ_or.timelike x₀)
  have hτ0_x0 : τ0_fn x₀ = -g x₀ (τ_or x₀) (b_loc x₀ (Pi.single 0 1)) := by
    dsimp only [τ0_fn]
    rw [hb_single x₀ hx₀_U 0]
  have hτ0_pos : 0 < τ0_fn x₀ := by
    rw [hτ0_x0]
    exact neg_pos.mpr ((isFutureTimelikeVector_iff _ _ _).mp (hb_ortho x₀ hx₀_U).2).2
  let c₀ : ℝ := q_fn x₀ / (8 * τ0_fn x₀)
  have hc₀_pos : 0 < c₀ := div_pos hq0_pos (by positivity)
  let M_τ : ℝ := τsum_fn x₀ + 1
  have hM_τ_pos : 0 < M_τ := by
    have hnn : 0 ≤ τsum_fn x₀ := Finset.sum_nonneg fun K _ ↦ abs_nonneg _
    linarith
  have hnhds_M :
      (U ∩ U_dom ∩ {y : M | q_fn x₀ / 2 < q_fn y} ∩
        {y : M | 0 < τ0_fn y ∧ τ0_fn y < 2 * τ0_fn x₀} ∩
        {y : M | τsum_fn y < M_τ}) ∈ 𝓝 x₀ := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem (hU_open.mem_nhds hx₀_U) hU_dom_nhds) ?_) ?_) ?_
    · exact hq_cont.eventually (Ioi_mem_nhds (by linarith))
    · exact Filter.inter_mem (hτ0_cont.eventually (Ioi_mem_nhds hτ0_pos))
        (hτ0_cont.eventually (Iio_mem_nhds (by linarith)))
    · exact hτsum_cont.eventually (Iio_mem_nhds (by dsimp [M_τ]; linarith))
  have hsymm_cont : ContinuousAt ψ₀.symm z₀ := by
    have hsm : ContMDiffAt 𝓘(ℝ, E) I ∞ ψ₀.symm z₀ :=
      (contMDiffOn_extChartAt_symm (n := ∞) x₀ z₀ hz₀_tgt).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz₀_tgt)
    exact hsm.continuousAt
  have hsymm_z0 : ψ₀.symm z₀ = x₀ := extChartAt_to_inv x₀
  let M_dE : ℝ := (∑ L : Fin (1 + n), ‖fderiv ℝ (fun z ↦ E_z z L) z₀‖) + 1
  have hMdE_pos : 0 < M_dE := by
    have hnn : 0 ≤ ∑ L : Fin (1 + n), ‖fderiv ℝ (fun z ↦ E_z z L) z₀‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hdE_nhds :
      (∀ᶠ z in 𝓝 z₀, ∀ L : Fin (1 + n),
        ‖fderiv ℝ (fun z' ↦ E_z z' L) z‖ ≤
          ‖fderiv ℝ (fun z' ↦ E_z z' L) z₀‖ + 1 / ((1 + n : ℕ) : ℝ)) := by
    rw [Filter.eventually_all]
    intro L
    have hc : ContinuousAt (fun z ↦ ‖fderiv ℝ (fun z' ↦ E_z z' L) z‖) z₀ :=
      (((hEz_c1 L z₀ hz₀_tgt (hsymm_z0.symm ▸ hx₀_U)).fderiv_right
        (m := 0) (by simp)).continuousAt).norm
    have hpos_step : (0 : ℝ) < 1 / ((1 + n : ℕ) : ℝ) := by positivity
    exact hc.eventually (Iic_mem_nhds (by linarith))
  have hz_all :
      ∀ᶠ z in 𝓝 z₀,
        z ∈ ψ₀.target ∧
        ψ₀.symm z ∈ (U ∩ U_dom ∩ {y : M | q_fn x₀ / 2 < q_fn y} ∩
          {y : M | 0 < τ0_fn y ∧ τ0_fn y < 2 * τ0_fn x₀} ∩
          {y : M | τsum_fn y < M_τ}) ∧
        (∀ L : Fin (1 + n),
          ‖fderiv ℝ (fun z' ↦ E_z z' L) z‖ ≤
            ‖fderiv ℝ (fun z' ↦ E_z z' L) z₀‖ + 1 / ((1 + n : ℕ) : ℝ)) :=
    Filter.inter_mem ((isOpen_extChartAt_target x₀).mem_nhds hz₀_tgt)
      (Filter.inter_mem (hsymm_cont.eventually (hsymm_z0 ▸ hnhds_M)) hdE_nhds)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hz_all
  let v_z : (Fin n → ℝ) → E → E :=
    fun w z ↦ ∑ L : Fin (1 + n), prependCoord (massShellTimeCoord m w) w L • E_z z L
  let F_z : E → (Fin n → ℝ) → ℝ :=
    fun z w ↦ κ w * chartTrivializedScalar (I := I) x₀ Φ (z, v_z w z)
  let F'_z : E → (Fin n → ℝ) → (E →L[ℝ] ℝ) :=
    fun z w ↦ fderiv ℝ (fun z' ↦ F_z z' w) z
  have hvz_eq : ∀ z ∈ ball z₀ δ, ∀ w : Fin n → ℝ,
      v_z w z = (e₀ ⟨ψ₀.symm z, V w (ψ₀.symm z)⟩).2 := by
    intro z hz w
    have hy_U : ψ₀.symm z ∈ U := (hδ z hz).2.1.1.1.1.1
    have hy_base : ψ₀.symm z ∈ e₀.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]
      exact hU_sub hy_U
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₀ hy_base]
    dsimp only [V, v_z, E_z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [map_smul, Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₀ hy_base]
  have hFz_eval : ∀ z ∈ ball z₀ δ, ∀ w : Fin n → ℝ,
      F_z z w = κ w * Φ ⟨ψ₀.symm z, V w (ψ₀.symm z)⟩ := by
    intro z hz w
    have hy_U : ψ₀.symm z ∈ U := (hδ z hz).2.1.1.1.1.1
    have hy_base : ψ₀.symm z ∈ e₀.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]
      exact hU_sub hy_U
    dsimp only [F_z, chartTrivializedScalar]
    rw [hvz_eq z hz w, e₀.symmL_apply (R := ℝ) hy_base,
      e₀.symm_apply_apply_mk hy_base (V w (ψ₀.symm z))]
  have hFz_diff : ∀ w : Fin n → ℝ, ∀ z ∈ ball z₀ δ,
      HasFDerivAt (fun z' ↦ F_z z' w) (F'_z z w) z := by
    intro w z hz
    have hz_t : z ∈ ψ₀.target := (hδ z hz).1
    have hy_U : ψ₀.symm z ∈ U := (hδ z hz).2.1.1.1.1.1
    have hy_dom : ψ₀.symm z ∈ U_dom := (hδ z hz).2.1.1.1.1.2
    have hvz_diff : DifferentiableAt ℝ (v_z w) z :=
      DifferentiableAt.fun_sum fun L _ ↦
        ((hEz_c1 L z hz_t hy_U).differentiableAt (by simp)).const_smul _
    let v_mem : MassShellFiber τ_or m (ψ₀.symm z) :=
      massShellCoordHomeomorph hg (hb_ortho (ψ₀.symm z) hy_U) hm w
    have hv_val : v_mem.1 = V w (ψ₀.symm z) := (hV_eq_b (ψ₀.symm z) hy_U w).symm
    have hpt : (z, v_z w z) = (ψ₀ (ψ₀.symm z), (e₀ ⟨ψ₀.symm z, v_mem.1⟩).2) := by
      rw [ψ₀.right_inv hz_t, hvz_eq z hz w, hv_val]
    have hΦ_d : DifferentiableAt ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z, v_z w z) := by
      rw [hpt]
      exact (hΦ_c1 (ψ₀.symm z) hy_dom v_mem).differentiableAt one_ne_zero
    have hgraph : DifferentiableAt ℝ (fun z' ↦ (z', v_z w z')) z :=
      differentiableAt_id.prodMk hvz_diff
    exact ((hΦ_d.comp z hgraph).const_mul (κ w)).hasFDerivAt
  have hFz_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F_z z) volume := by
    filter_upwards [ball_mem_nhds z₀ hδ_pos] with z hz
    refine Continuous.aestronglyMeasurable ?_
    have hcont_vz : Continuous (fun w : Fin n → ℝ ↦ (z, v_z w z)) :=
      continuous_const.prodMk (continuous_sum_finset Finset.univ fun L _ ↦
        (continuous_prependCoord_massShellTimeCoord hm L).smul continuous_const)
    refine hκ_cont.mul (continuous_iff_continuousAt.mpr fun w ↦ ?_)
    have hz_t : z ∈ ψ₀.target := (hδ z hz).1
    have hy_U : ψ₀.symm z ∈ U := (hδ z hz).2.1.1.1.1.1
    have hy_dom : ψ₀.symm z ∈ U_dom := (hδ z hz).2.1.1.1.1.2
    let v_mem : MassShellFiber τ_or m (ψ₀.symm z) :=
      massShellCoordHomeomorph hg (hb_ortho (ψ₀.symm z) hy_U) hm w
    have hpt : (z, v_z w z) = (ψ₀ (ψ₀.symm z), (e₀ ⟨ψ₀.symm z, v_mem.1⟩).2) := by
      rw [ψ₀.right_inv hz_t, hvz_eq z hz w, hV_eq_b (ψ₀.symm z) hy_U w]
    have hc_at : ContinuousAt (chartTrivializedScalar (I := I) x₀ Φ) (z, v_z w z) := by
      rw [hpt]
      exact (hΦ_c1 (ψ₀.symm z) hy_dom v_mem).continuousAt
    exact ContinuousAt.comp (g := chartTrivializedScalar (I := I) x₀ Φ)
      (f := fun w' : Fin n → ℝ ↦ (z, v_z w' z)) hc_at hcont_vz.continuousAt
  have hFz0_int : Integrable (F_z z₀) volume := by
    refine hΦ_int.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [hFz_eval z₀ (mem_ball_self hδ_pos) w, hsymm_z0]
  have hF'_formula : ∀ w : Fin n → ℝ, ∀ z ∈ ball z₀ δ,
      F'_z z w =
        κ w • ((fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z, v_z w z)).comp
          ((ContinuousLinearMap.inl ℝ E E) +
            ∑ L : Fin (1 + n),
              prependCoord (massShellTimeCoord m w) w L •
                ((ContinuousLinearMap.inr ℝ E E).comp (fderiv ℝ (fun z' ↦ E_z z' L) z)))) := by
    intro w z hz
    have hz_t : z ∈ ψ₀.target := (hδ z hz).1
    have hy_U : ψ₀.symm z ∈ U := (hδ z hz).2.1.1.1.1.1
    have hy_dom : ψ₀.symm z ∈ U_dom := (hδ z hz).2.1.1.1.1.2
    have hvz_inr : HasFDerivAt (fun z' ↦ ContinuousLinearMap.inr ℝ E E (v_z w z'))
        (∑ L : Fin (1 + n),
          prependCoord (massShellTimeCoord m w) w L •
            ((ContinuousLinearMap.inr ℝ E E).comp (fderiv ℝ (fun z' ↦ E_z z' L) z))) z := by
      have hsum_fn : (fun z' ↦ ContinuousLinearMap.inr ℝ E E (v_z w z')) =
          fun z' ↦ ∑ L : Fin (1 + n),
            prependCoord (massShellTimeCoord m w) w L •
              ContinuousLinearMap.inr ℝ E E (E_z z' L) := by
        ext z' <;> simp [v_z, map_sum]
      rw [hsum_fn]
      exact HasFDerivAt.fun_sum fun L _ ↦
        ((((ContinuousLinearMap.inr ℝ E E).hasFDerivAt.comp z
          (((hEz_c1 L z hz_t hy_U).differentiableAt (by simp)).hasFDerivAt)).const_smul _
          ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))
    have hgr_hd : HasFDerivAt (fun z' ↦ (z', v_z w z'))
        ((ContinuousLinearMap.inl ℝ E E) +
          ∑ L : Fin (1 + n),
            prependCoord (massShellTimeCoord m w) w L •
              ((ContinuousLinearMap.inr ℝ E E).comp (fderiv ℝ (fun z' ↦ E_z z' L) z))) z := by
      have hsum : (fun z' ↦ (z', v_z w z')) =
          fun z' ↦ ContinuousLinearMap.inl ℝ E E z' + ContinuousLinearMap.inr ℝ E E (v_z w z') := by
        ext z' <;> simp
      rw [hsum]
      exact (ContinuousLinearMap.inl ℝ E E).hasFDerivAt.add hvz_inr
    let v_mem : MassShellFiber τ_or m (ψ₀.symm z) :=
      massShellCoordHomeomorph hg (hb_ortho (ψ₀.symm z) hy_U) hm w
    have hpt : (z, v_z w z) = (ψ₀ (ψ₀.symm z), (e₀ ⟨ψ₀.symm z, v_mem.1⟩).2) := by
      rw [ψ₀.right_inv hz_t, hvz_eq z hz w, hV_eq_b (ψ₀.symm z) hy_U w]
    have hΦ_hd : HasFDerivAt (chartTrivializedScalar (I := I) x₀ Φ)
        (fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z, v_z w z)) (z, v_z w z) := by
      have hd : DifferentiableAt ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z, v_z w z) := by
        rw [hpt]
        exact (hΦ_c1 (ψ₀.symm z) hy_dom v_mem).differentiableAt one_ne_zero
      exact hd.hasFDerivAt
    exact (((hΦ_hd.comp z hgr_hd).const_mul (κ w)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).fderiv
  have hF'z0_cont : Continuous (F'_z z₀) := by
    have hz0_ball : z₀ ∈ ball z₀ δ := mem_ball_self hδ_pos
    rw [funext fun w ↦ hF'_formula w z₀ hz0_ball]
    have hcont_vz : Continuous (fun w : Fin n → ℝ ↦ (z₀, v_z w z₀)) :=
      continuous_const.prodMk (continuous_sum_finset Finset.univ fun L _ ↦
        (continuous_prependCoord_massShellTimeCoord hm L).smul continuous_const)
    have hcont_dΦ : Continuous
        (fun w : Fin n → ℝ ↦ fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z₀, v_z w z₀)) := by
      refine continuous_iff_continuousAt.mpr fun w ↦ ?_
      let v_mem : MassShellFiber τ_or m x₀ :=
        massShellCoordHomeomorph hg (hb_ortho x₀ hx₀_U) hm w
      have hpt : (z₀, v_z w z₀) = (ψ₀ x₀, (e₀ ⟨x₀, v_mem.1⟩).2) := by
        rw [hvz_eq z₀ hz0_ball w, hsymm_z0, hV_eq_b x₀ hx₀_U w]
      have hc1 := hΦ_c1 x₀ (mem_of_mem_nhds hU_dom_nhds) v_mem
      have hcd_at : ContinuousAt (fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ))
          (z₀, v_z w z₀) := by
        rw [hpt]
        exact (hc1.fderiv_right (m := 0) (by simp)).continuousAt
      exact ContinuousAt.comp (g := fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ))
        (f := fun w' : Fin n → ℝ ↦ (z₀, v_z w' z₀)) hcd_at hcont_vz.continuousAt
    have hcont_rhs : Continuous (fun w : Fin n → ℝ ↦
        (ContinuousLinearMap.inl ℝ E E) +
          ∑ L : Fin (1 + n),
            prependCoord (massShellTimeCoord m w) w L •
              ((ContinuousLinearMap.inr ℝ E E).comp (fderiv ℝ (fun z' ↦ E_z z' L) z₀))) :=
      continuous_const.add (continuous_sum_finset Finset.univ fun L _ ↦
        (continuous_prependCoord_massShellTimeCoord hm L).smul continuous_const)
    exact hκ_cont.smul (hcont_dΦ.clm_comp hcont_rhs)
  let C_tot : ℝ :=
    (|C_κ| + 1) * (|C_dom| + 1) * c₀ ^ (-p_dom) * (m⁻¹ + M_dE)
  let bound : (Fin n → ℝ) → ℝ :=
    fun w ↦ C_tot * (massShellTimeCoord m w) ^ (-(p_dom - (d_κ : ℝ) - 1))
  have hbound_int : Integrable bound volume :=
    (integrable_massShellTimeCoord_rpow n hm (by linarith)).const_mul C_tot
  have hF'_le : ∀ w : Fin n → ℝ, ∀ z ∈ ball z₀ δ, ‖F'_z z w‖ ≤ bound w := by
    intro w z hz
    set R := massShellTimeCoord m w
    have hR_pos : 0 < R := massShellTimeCoord_pos hm w
    have hR_ge_m : m ≤ R := by
      rw [← Real.sqrt_sq hm.le]
      exact Real.sqrt_le_sqrt
        (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (w i)])
    have hz_t : z ∈ ψ₀.target := (hδ z hz).1
    have hy_U : ψ₀.symm z ∈ U := (hδ z hz).2.1.1.1.1.1
    have hy_dom : ψ₀.symm z ∈ U_dom := (hδ z hz).2.1.1.1.1.2
    have hq_y : q_fn x₀ / 2 < q_fn (ψ₀.symm z) := (hδ z hz).2.1.1.1.2
    have hτ0_y : 0 < τ0_fn (ψ₀.symm z) ∧ τ0_fn (ψ₀.symm z) < 2 * τ0_fn x₀ := (hδ z hz).2.1.1.2
    have hdE_z := (hδ z hz).2.2
    let v_mem : MassShellFiber τ_or m (ψ₀.symm z) :=
      massShellCoordHomeomorph hg (hb_ortho (ψ₀.symm z) hy_U) hm w
    have hpt : (z, v_z w z) = (ψ₀ (ψ₀.symm z), (e₀ ⟨ψ₀.symm z, v_mem.1⟩).2) := by
      rw [ψ₀.right_inv hz_t, hvz_eq z hz w, hV_eq_b (ψ₀.symm z) hy_U w]
    have hF'_eq := hF'_formula w z hz
    have hgr_norm :
        ‖(ContinuousLinearMap.inl ℝ E E) +
          ∑ L : Fin (1 + n),
            prependCoord R w L •
              ((ContinuousLinearMap.inr ℝ E E).comp (fderiv ℝ (fun z' ↦ E_z z' L) z))‖ ≤
          (m⁻¹ + M_dE) * R := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hR_pos.le) fun u ↦ ?_
      have hpair_u :
          ((ContinuousLinearMap.inl ℝ E E) +
            ∑ L : Fin (1 + n),
              prependCoord R w L •
                ((ContinuousLinearMap.inr ℝ E E).comp (fderiv ℝ (fun z' ↦ E_z z' L) z))) u =
          (u, ∑ L : Fin (1 + n), prependCoord R w L • fderiv ℝ (fun z' ↦ E_z z' L) z u) := by
        ext <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [hpair_u, Prod.norm_mk]
      have hu1 : ‖u‖ ≤ (m⁻¹ * R) * ‖u‖ := by
        have h1 : (1 : ℝ) ≤ m⁻¹ * R := (le_inv_mul_iff₀ hm).mpr (by linarith)
        exact le_mul_of_one_le_left (norm_nonneg u) h1
      have hu2 :
          ‖∑ L : Fin (1 + n), prependCoord R w L • fderiv ℝ (fun z' ↦ E_z z' L) z u‖ ≤
            (M_dE * R) * ‖u‖ := by
        calc ‖∑ L : Fin (1 + n), prependCoord R w L • fderiv ℝ (fun z' ↦ E_z z' L) z u‖
            ≤ ∑ L : Fin (1 + n), ‖prependCoord R w L • fderiv ℝ (fun z' ↦ E_z z' L) z u‖ :=
              norm_sum_le _ _
          _ ≤ ∑ L : Fin (1 + n),
                R * ((‖fderiv ℝ (fun z' ↦ E_z z' L) z₀‖ + 1 / ((1 + n : ℕ) : ℝ)) * ‖u‖) := by
              refine Finset.sum_le_sum fun L _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              refine mul_le_mul (abs_prependCoord_massShellTimeCoord_le hm w L) ?_
                (norm_nonneg _) hR_pos.le
              exact ((fderiv ℝ (fun z' ↦ E_z z' L) z).le_opNorm u).trans
                (mul_le_mul_of_nonneg_right (hdE_z L) (norm_nonneg u))
          _ = R * ((∑ L : Fin (1 + n),
                (‖fderiv ℝ (fun z' ↦ E_z z' L) z₀‖ + 1 / ((1 + n : ℕ) : ℝ))) * ‖u‖) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = (M_dE * R) * ‖u‖ := by
              have hsum_const : (∑ _ : Fin (1 + n), (1 / ((1 + n : ℕ) : ℝ))) = 1 := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                  mul_one_div_cancel (by positivity)]
              rw [Finset.sum_add_distrib, hsum_const]; dsimp only [M_dE]; ring
      refine max_le ?_ ?_
      · linarith [mul_nonneg (mul_nonneg hMdE_pos.le hR_pos.le) (norm_nonneg u)]
      · linarith [mul_nonneg (mul_nonneg (inv_pos.mpr hm).le hR_pos.le) (norm_nonneg u)]
    have henergy :=
      massShellTimeCoord_le_timeOrientation_pair (hb_ortho (ψ₀.symm z) hy_U) hm w
    have hV_vmem : v_mem.1 = b_loc (ψ₀.symm z) (prependCoord R w) :=
      massShellCoordHomeomorph_apply_coe hg (hb_ortho (ψ₀.symm z) hy_U) hm w
    have hq_ratio :
        c₀ ≤ (-g (ψ₀.symm z) (τ_or (ψ₀.symm z)) (τ_or (ψ₀.symm z))) /
          (2 * (-g (ψ₀.symm z) (τ_or (ψ₀.symm z)) (b_loc (ψ₀.symm z) (Pi.single 0 1)))) := by
      have hb0 : b_loc (ψ₀.symm z) (Pi.single 0 1) = E_vec 0 (ψ₀.symm z) :=
        hb_single (ψ₀.symm z) hy_U 0
      rw [hb0]
      change q_fn x₀ / (8 * τ0_fn x₀) ≤ q_fn (ψ₀.symm z) / (2 * τ0_fn (ψ₀.symm z))
      have hden1 : (0 : ℝ) < 8 * τ0_fn x₀ := by positivity
      have hden2 : (0 : ℝ) < 2 * τ0_fn (ψ₀.symm z) := by linarith [hτ0_y.1]
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith [hq0_pos, hτ0_pos, hq_y, hτ0_y.1, hτ0_y.2]
    have hE_low : c₀ * R ≤ -g (ψ₀.symm z) (τ_or (ψ₀.symm z)) v_mem.1 := by
      rw [hV_vmem]
      exact (mul_le_mul_of_nonneg_right hq_ratio hR_pos.le).trans henergy.2.2.1
    have hE_pos : 0 < -g (ψ₀.symm z) (τ_or (ψ₀.symm z)) v_mem.1 :=
      lt_of_lt_of_le (mul_pos hc₀_pos hR_pos) hE_low
    have hrpow_le : (-g (ψ₀.symm z) (τ_or (ψ₀.symm z)) v_mem.1) ^ (-p_dom) ≤
        c₀ ^ (-p_dom) * R ^ (-p_dom) := by
      calc (-g (ψ₀.symm z) (τ_or (ψ₀.symm z)) v_mem.1) ^ (-p_dom)
          ≤ (c₀ * R) ^ (-p_dom) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hc₀_pos hR_pos) hE_low (by linarith)
        _ = c₀ ^ (-p_dom) * R ^ (-p_dom) := Real.mul_rpow hc₀_pos.le hR_pos.le
    have hdΦ_le :
        ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z, v_z w z)‖ ≤
          (|C_dom| + 1) * (c₀ ^ (-p_dom) * R ^ (-p_dom)) := by
      rw [hpt]
      have hdom1 := hΦ_dom (ψ₀.symm z) hy_dom v_mem
      have hC : C_dom ≤ |C_dom| + 1 := by linarith [le_abs_self C_dom]
      have hrpow_nn : 0 ≤ (-g (ψ₀.symm z) (τ_or (ψ₀.symm z)) v_mem.1) ^ (-p_dom) :=
        Real.rpow_nonneg hE_pos.le _
      calc ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ)
              (ψ₀ (ψ₀.symm z), (e₀ ⟨ψ₀.symm z, v_mem.1⟩).2)‖
          ≤ C_dom * (-g (ψ₀.symm z) (τ_or (ψ₀.symm z)) v_mem.1) ^ (-p_dom) := hdom1
        _ ≤ (|C_dom| + 1) * (-g (ψ₀.symm z) (τ_or (ψ₀.symm z)) v_mem.1) ^ (-p_dom) :=
            mul_le_mul_of_nonneg_right hC hrpow_nn
        _ ≤ (|C_dom| + 1) * (c₀ ^ (-p_dom) * R ^ (-p_dom)) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have hκ_bound : |κ w| ≤ (|C_κ| + 1) * R ^ d_κ := by
      have h1 := hκ_le w
      have hC : C_κ ≤ |C_κ| + 1 := by linarith [le_abs_self C_κ]
      have hpow_nn : 0 ≤ R ^ d_κ := pow_nonneg hR_pos.le d_κ
      nlinarith
    rw [hF'_eq, norm_smul, Real.norm_eq_abs]
    calc |κ w| *
          ‖(fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z, v_z w z)).comp
            ((ContinuousLinearMap.inl ℝ E E) +
              ∑ L : Fin (1 + n),
                prependCoord R w L •
                  ((ContinuousLinearMap.inr ℝ E E).comp (fderiv ℝ (fun z' ↦ E_z z' L) z)))‖
        ≤ |κ w| *
            (‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ) (z, v_z w z)‖ *
              ‖(ContinuousLinearMap.inl ℝ E E) +
                ∑ L : Fin (1 + n),
                  prependCoord R w L •
                    ((ContinuousLinearMap.inr ℝ E E).comp (fderiv ℝ (fun z' ↦ E_z z' L) z))‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
      _ ≤ ((|C_κ| + 1) * R ^ d_κ) *
            (((|C_dom| + 1) * (c₀ ^ (-p_dom) * R ^ (-p_dom))) * ((m⁻¹ + M_dE) * R)) := by
          gcongr
      _ = bound w := by
          dsimp only [bound, C_tot]
          have hR_pow : R ^ d_κ * R ^ (-p_dom) * R = R ^ (-(p_dom - (d_κ : ℝ) - 1)) := by
            rw [← Real.rpow_natCast R d_κ]
            conv_lhs => rhs; rw [← Real.rpow_one R]
            rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
            ring_nf
          calc ((|C_κ| + 1) * R ^ d_κ) *
                (((|C_dom| + 1) * (c₀ ^ (-p_dom) * R ^ (-p_dom))) * ((m⁻¹ + M_dE) * R))
              = C_tot * (R ^ d_κ * R ^ (-p_dom) * R) := by dsimp only [C_tot]; ring
            _ = C_tot * R ^ (-(p_dom - (d_κ : ℝ) - 1)) := by rw [hR_pow]
  have hInt_hd :
      HasFDerivAt (fun z : E ↦ ∫ w : Fin n → ℝ, F_z z w ∂volume)
        (∫ w : Fin n → ℝ, F'_z z₀ w ∂volume) z₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (ball_mem_nhds z₀ hδ_pos) hFz_meas hFz0_int hF'z0_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hF'_le) hbound_int (Filter.Eventually.of_forall hFz_diff)
  have hF'z0_int : Integrable (F'_z z₀) volume :=
    hbound_int.mono' hF'z0_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ hF'_le w z₀ (mem_ball_self hδ_pos))
  have hI_ev :
      (fun y : M ↦ ∫ w : Fin n → ℝ, κ w * Φ ⟨y, V w y⟩ ∂volume) =ᶠ[𝓝 x₀]
        (fun z : E ↦ ∫ w : Fin n → ℝ, F_z z w ∂volume) ∘ ψ₀ := by
    have hψ_cont : ContinuousAt ψ₀ x₀ := hψ_mdiff.continuousAt
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx₀_src,
      hψ_cont.eventually (ball_mem_nhds z₀ hδ_pos)] with y hy_src hy_ball
    dsimp only [Function.comp_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [hFz_eval (ψ₀ y) hy_ball w, ψ₀.left_inv hy_src]
  have hI_mdiff : MDiffAt (fun y : M ↦ ∫ w : Fin n → ℝ, κ w * Φ ⟨y, V w y⟩ ∂volume) x₀ :=
    (hInt_hd.differentiableAt.mdifferentiableAt.comp x₀ hψ_mdiff).congr_of_eventuallyEq hI_ev
  refine ⟨hI_mdiff, fun u ↦ ?_⟩
  have hpoint_mvf : ∀ w : Fin n → ℝ,
      F'_z z₀ w (tangentToModel u) = κ w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u := by
    intro w
    have hw_ev : (fun y : M ↦ κ w * Φ ⟨y, V w y⟩) =ᶠ[𝓝 x₀] (fun z : E ↦ F_z z w) ∘ ψ₀ := by
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx₀_src,
        hψ_mdiff.continuousAt.eventually (ball_mem_nhds z₀ hδ_pos)] with y hy_src hy_ball
      dsimp only [Function.comp_apply]
      rw [hFz_eval (ψ₀ y) hy_ball w, ψ₀.left_inv hy_src]
    have h1 : mvfderiv I (fun y : M ↦ κ w * Φ ⟨y, V w y⟩) x₀ u = F'_z z₀ w (tangentToModel u) := by
      rw [hw_ev.mvfderiv_eq,
        mvfderiv_comp_apply_of_differentiableAt (g := ψ₀)
          (hFz_diff w z₀ (mem_ball_self hδ_pos)).differentiableAt hψ_mdiff u,
        mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl u]
      rfl
    have h2 : mvfderiv I (fun y : M ↦ κ w * Φ ⟨y, V w y⟩) x₀ u =
        κ w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u := by
      change mvfderiv I (κ w • fun y : M ↦ Φ ⟨y, V w y⟩) x₀ u = _
      rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    exact h1.symm.trans h2
  have hu_int :
      Integrable (fun w : Fin n → ℝ ↦ κ w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u) volume := by
    have hclm_int : Integrable (fun w : Fin n → ℝ ↦ F'_z z₀ w (tangentToModel u)) volume :=
      (ContinuousLinearMap.apply ℝ ℝ (tangentToModel u)).integrable_comp hF'z0_int
    exact hclm_int.congr (Filter.Eventually.of_forall hpoint_mvf)
  refine ⟨hu_int, ?_⟩
  rw [hI_ev.mvfderiv_eq,
    mvfderiv_comp_apply_of_differentiableAt (g := ψ₀) hInt_hd.differentiableAt hψ_mdiff u,
    mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl u,
    hInt_hd.fderiv]
  change (∫ w : Fin n → ℝ, F'_z z₀ w ∂volume) (tangentToModel u) = _
  rw [ContinuousLinearMap.integral_apply hF'z0_int (tangentToModel u)]
  exact integral_congr_ae (Filter.Eventually.of_forall hpoint_mvf)

end MasterParametricIntegral

/-! ### 4. General Vector & `(0, 2)`-Tensor Ehlers Transport Divergence Theorems -/

section EhlersTheorems

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

omit [FiniteDimensional ℝ E] in
/-- Expansion of any tangent vector `v ∈ T_y M` in an orthochronous Lorentzian frame `b`:
`v = ∑ K : Fin (1 + n), (minkowskiSign n K * g y v (b (Pi.single K 1))) • b (Pi.single K 1)`. -/
lemma orthochronous_frame_expand {τ_or : TimeOrientation g} {y : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I y}
    (hb : IsOrthochronousFrame τ_or n y b) (v : TangentSpace I y) :
    v = ∑ K : Fin (1 + n),
      (minkowskiSign n K * g y v (b (Pi.single K 1))) • b (Pi.single K 1) := by
  have hc : ∀ K : Fin (1 + n),
      b.symm v K = minkowskiSign n K * g y v (b (Pi.single K 1)) := by
    intro K
    have hp : g y v (b (Pi.single K 1)) = minkowskiSign n K * b.symm v K := by
      conv_lhs => rw [← b.apply_symm_apply v]
      rw [g_orthochronousFrame_sum hb, Finset.sum_eq_single K]
      · simp
      · intro L _ hLK; simp [Pi.single_eq_of_ne hLK]
      · intro h; exact absurd (Finset.mem_univ K) h
    calc b.symm v K
        = (minkowskiSign n K * minkowskiSign n K) * b.symm v K := by
            rw [minkowskiSign_mul_self, one_mul]
      _ = minkowskiSign n K * (minkowskiSign n K * b.symm v K) := by ring
      _ = minkowskiSign n K * g y v (b (Pi.single K 1)) := by rw [← hp]
  conv_lhs => rw [← b.apply_symm_apply v]
  have hp : b.symm v = ∑ K : Fin (1 + n), b.symm v K • Pi.single K 1 := by
    ext K; simp [Finset.sum_apply, Pi.single_apply]
  rw [hp, map_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [map_smul, hc K]

/-- **Automatic Smoothness (`MDiffAt`) and Ehlers' Vector Transport Divergence Identity**:
Let `X` be a vector field on a boundaryless time-oriented Lorentzian manifold `(M, g, τ_or)`
defined near `x₀` by the fiber first moment
`g_y(X_y, u) = m⁻¹ ∫_{U^m_y M} g_y(u, v) Φ(y, v) dσ^m_y(v)`.
Under local `C¹` regularity and optimal polynomial decay
`‖fderiv (chartTrivializedScalar x₀ Φ)‖ ≤ C_dom * (-g(τ, v))^(-p_dom)` (`p_dom > n + 1`) along
`MassShellFiber`, `X` is differentiable at `x₀` and its Levi-Civita divergence satisfies
`spacetimeDivergence g X x₀ = m⁻¹ ∫_{U^m_{x₀} M} (𝓛_{L_m} Φ)(x₀, v) dσ^m_{x₀}(v)`. -/
theorem spacetimeDivergence_fiberMomentVec [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m) {x₀ : M}
    {Φ : TotalSpace E (TangentSpace I (M := M)) → ℝ}
    {X : (y : M) → TangentSpace I y}
    (hX_pair : ∀ᶠ y in 𝓝 x₀, ∀ u : TangentSpace I y,
      g y (X y) u =
        m⁻¹ * ∫ v : MassShellFiber τ_or m y,
          g y u v.1 * Φ ⟨y, v.1⟩ ∂(massShellHyperbolicMeasure hg τ_or hm y))
    (hΦ_int : ∀ u : TangentSpace I x₀,
      Integrable (fun v : MassShellFiber τ_or m x₀ ↦ g x₀ u v.1 * Φ ⟨x₀, v.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x₀))
    {U_dom : Set M} (hU_dom_nhds : U_dom ∈ 𝓝 x₀)
    {C_dom p_dom : ℝ} (hp_dom : (n : ℝ) + 1 < p_dom)
    (hΦ_c1 : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ContDiffAt ℝ 1 (chartTrivializedScalar (I := I) x₀ Φ)
        (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2))
    (hΦ_dom : ∀ y ∈ U_dom, ∀ v : MassShellFiber τ_or m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := I) x₀ Φ)
          (extChartAt I x₀ y, (trivializationAt E (TangentSpace I) x₀ ⟨y, v.1⟩).2)‖ ≤
        C_dom * (-g y (τ_or y) v.1) ^ (-p_dom)) :
    MDiffAt (T% X) x₀ ∧
      spacetimeDivergence g X x₀ =
        m⁻¹ * ∫ v : MassShellFiber τ_or m x₀,
          massShellGeodesicSprayDeriv g Φ ⟨x₀, v.1⟩
          ∂(massShellHyperbolicMeasure hg τ_or hm x₀) := by
  obtain ⟨U, E_vec, b_loc, hU_open, hx₀_U, hU_sub, hE_smooth, hb_single, hb_ortho, hE_par⟩ :=
    exists_local_parallel_orthochronousFrame hg τ_or x₀
  let V : (Fin n → ℝ) → (y : M) → TangentSpace I y :=
    fun w y ↦ ∑ L : Fin (1 + n), prependCoord (massShellTimeCoord m w) w L • E_vec L y
  have hV_eq_b : ∀ (y : M) (hy : y ∈ U) (w : Fin n → ℝ),
      V w y = (massShellCoordHomeomorph hg (hb_ortho y hy) hm w).1 := by
    intro y hy w
    rw [massShellCoordHomeomorph_apply_coe]
    dsimp only [V]
    have hp : prependCoord (massShellTimeCoord m w) w =
        ∑ L : Fin (1 + n), prependCoord (massShellTimeCoord m w) w L • Pi.single L 1 := by
      ext L; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hp, map_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [map_smul, hb_single y hy L]
  have hEK_mdiff : ∀ K : Fin (1 + n), MDiffAt (T% (E_vec K)) x₀ := fun K ↦
    ((hE_smooth K x₀ hx₀_U).contMDiffAt (hU_open.mem_nhds hx₀_U)).mdifferentiableAt (by simp)
  have hVw_mdiff : ∀ w : Fin n → ℝ, MDiffAt (T% (V w)) x₀ := fun w ↦ by
    simpa [V, Finset.sum_apply] using
      MDifferentiableAt.sum_section (s := Finset.univ)
        (t := fun (L : Fin (1 + n)) (y : M) ↦ prependCoord (massShellTimeCoord m w) w L • E_vec L y)
        fun L _ ↦ (mdifferentiableAt_const (c := _)).smul_section (hEK_mdiff L)
  have hVw_par : ∀ w : Fin n → ℝ, g.leviCivitaConnection (V w) x₀ = 0 := fun w ↦ by
    have hsum := TauCeti.Manifold.covariantDerivative_sum
      (s := Finset.univ)
      (τ := fun (L : Fin (1 + n)) (y : M) ↦ prependCoord (massShellTimeCoord m w) w L • E_vec L y)
      g.leviCivitaConnection.isCovariantDerivativeOnUniv (mem_univ x₀)
      fun L _ ↦ (mdifferentiableAt_const (c := _)).smul_section (hEK_mdiff L)
    have hfun : (∑ L ∈ Finset.univ,
        fun y : M ↦ prependCoord (massShellTimeCoord m w) w L • E_vec L y) = V w := by
      ext y; simp [V, Finset.sum_apply]
    rw [← hfun, hsum]
    refine Finset.sum_eq_zero fun L _ ↦ ?_
    change g.leviCivitaConnection (prependCoord (massShellTimeCoord m w) w L • E_vec L) x₀ = 0
    rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.smul_const _ (hEK_mdiff L),
      hE_par L, smul_zero]
  let κ : Fin (1 + n) → (Fin n → ℝ) → ℝ := fun K w ↦
    (m / massShellTimeCoord m w) *
      (minkowskiSign n K * prependCoord (massShellTimeCoord m w) w K)
  have hκ_cont : ∀ K : Fin (1 + n), Continuous (κ K) := fun K ↦
    (continuous_const.div (contDiff_massShellTimeCoord hm).continuous
      fun w ↦ (massShellTimeCoord_pos hm w).ne').mul
      (continuous_const.mul (continuous_prependCoord_massShellTimeCoord hm K))
  have hκ_le : ∀ K : Fin (1 + n), ∀ w : Fin n → ℝ,
      |κ K w| ≤ m * (massShellTimeCoord m w) ^ 0 := by
    intro K w
    have hR_pos : 0 < massShellTimeCoord m w := massShellTimeCoord_pos hm w
    have hsign_abs : |minkowskiSign n K| = 1 := by
      rcases K with ⟨_ | i, hi⟩
      · have h0 : (⟨0, hi⟩ : Fin (1 + n)) = 0 := rfl
        rw [h0, minkowskiSign_zero]; norm_num
      · have hL : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 ⟨i, by omega⟩ :=
          Fin.ext (Nat.add_comm i 1)
        rw [hL, minkowskiSign_natAdd]; norm_num
    dsimp only [κ]
    rw [pow_zero, mul_one, abs_mul, abs_mul, abs_of_pos (div_pos hm hR_pos), hsign_abs, one_mul]
    calc (m / massShellTimeCoord m w) * |prependCoord (massShellTimeCoord m w) w K|
        ≤ (m / massShellTimeCoord m w) * massShellTimeCoord m w :=
          mul_le_mul_of_nonneg_left (abs_prependCoord_massShellTimeCoord_le hm w K)
            (div_pos hm hR_pos).le
      _ = m := div_mul_cancel₀ m hR_pos.ne'
  have hpair_frame : ∀ y ∈ U, ∀ K : Fin (1 + n), ∀ w : Fin n → ℝ,
      g y (E_vec K y) (V w y) =
        minkowskiSign n K * prependCoord (massShellTimeCoord m w) w K := by
    intro y hy K w
    have hEK : E_vec K y = b_loc y (Pi.single K 1) := (hb_single y hy K).symm
    have hVw : V w y = b_loc y (prependCoord (massShellTimeCoord m w) w) := by
      rw [hV_eq_b y hy w, massShellCoordHomeomorph_apply_coe]
    rw [hEK, hVw, g_orthochronousFrame_sum (hb_ortho y hy), Finset.sum_eq_single K]
    · simp
    · intro L _ hLK; simp [Pi.single_eq_of_ne hLK]
    · intro h; exact absurd (Finset.mem_univ K) h
  have hpair_ev : ∀ K : Fin (1 + n),
      (fun y : M ↦ g y (X y) (E_vec K y)) =ᶠ[𝓝 x₀]
        fun y : M ↦ m⁻¹ * ∫ w : Fin n → ℝ, κ K w * Φ ⟨y, V w y⟩ ∂volume := by
    intro K
    filter_upwards [hU_open.mem_nhds hx₀_U, hX_pair] with y hy hXy
    rw [hXy (E_vec K y), integral_massShellHyperbolicMeasure_eq hg (hb_ortho y hy) hm]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ← hV_eq_b y hy w, hpair_frame y hy K w]
    dsimp only [κ]
    ring
  have hκ_int : ∀ K : Fin (1 + n),
      Integrable (fun w : Fin n → ℝ ↦ κ K w * Φ ⟨x₀, V w x₀⟩) volume := by
    intro K
    have hi := (integrable_massShellHyperbolicMeasure_iff hg (hb_ortho x₀ hx₀_U) hm _).mp
      (hΦ_int (E_vec K x₀))
    refine hi.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ← hV_eq_b x₀ hx₀_U w, hpair_frame x₀ hx₀_U K w]
    dsimp only [κ]
    ring
  have hmaster : ∀ K : Fin (1 + n),
      MDiffAt (fun y : M ↦ ∫ w : Fin n → ℝ, κ K w * Φ ⟨y, V w y⟩ ∂volume) x₀ ∧
        ∀ u : TangentSpace I x₀,
          Integrable (fun w : Fin n → ℝ ↦ κ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u)
            volume ∧
          mvfderiv I (fun y : M ↦ ∫ w : Fin n → ℝ, κ K w * Φ ⟨y, V w y⟩ ∂volume) x₀ u =
            ∫ w : Fin n → ℝ, κ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ u ∂volume :=
    fun K ↦ mvfderiv_integral_massShellFrameSection (hg := hg) hm hU_open hx₀_U hU_sub hE_smooth
      hb_single hb_ortho (hκ_cont K) (hκ_le K) (hκ_int K) hU_dom_nhds (by simpa using hp_dom)
      hΦ_c1 hΦ_dom
  have hpair_mdiff : ∀ K : Fin (1 + n), MDiffAt (fun y : M ↦ g y (X y) (E_vec K y)) x₀ := by
    intro K
    exact (MDifferentiableAt.const_smul (hmaster K).1 m⁻¹).congr_of_eventuallyEq (hpair_ev K)
  have hX_mdiff : MDiffAt (T% X) x₀ := by
    have hX_exp :
        (T% (fun y : M ↦ ∑ K : Fin (1 + n),
          (minkowskiSign n K * g y (X y) (E_vec K y)) • E_vec K y)) =ᶠ[𝓝 x₀] (T% X) := by
      filter_upwards [hU_open.mem_nhds hx₀_U] with y hy
      refine congrArg (TotalSpace.mk' E y) ?_
      have hex := (orthochronous_frame_expand (hb_ortho y hy) (X y)).symm
      simpa [hb_single y hy] using hex
    have hsum_mdiff : MDiffAt
        (T% (fun y : M ↦ ∑ K : Fin (1 + n),
          (minkowskiSign n K * g y (X y) (E_vec K y)) • E_vec K y)) x₀ := by
      simpa [Finset.sum_apply] using
        MDifferentiableAt.sum_section (s := Finset.univ)
          (t := fun (K : Fin (1 + n)) (y : M) ↦
            (minkowskiSign n K * g y (X y) (E_vec K y)) • E_vec K y)
          fun K _ ↦
            (MDifferentiableAt.const_smul (hpair_mdiff K) (minkowskiSign n K)).smul_section
              (hEK_mdiff K)
    exact hsum_mdiff.congr_of_eventuallyEq hX_exp.symm
  refine ⟨hX_mdiff, ?_⟩
  let b_x0 : Module.Basis (Fin (1 + n)) ℝ (TangentSpace I x₀) :=
    (Pi.basisFun ℝ (Fin (1 + n))).map (b_loc x₀)
  have hb_x0_apply : ∀ K : Fin (1 + n), b_x0 K = E_vec K x₀ := fun K ↦ by
    rw [Module.Basis.map_apply, Pi.basisFun_apply, hb_single x₀ hx₀_U K]
  have hb_x0_orth : ∀ I₁ J₁ : Fin (1 + n),
      g x₀ (b_x0 I₁) (b_x0 J₁) = if I₁ = J₁ then minkowskiSign n I₁ else 0 := by
    intro I₁ J₁
    dsimp only [b_x0]
    rw [Module.Basis.map_apply, Module.Basis.map_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      (hb_ortho x₀ hx₀_U).1 I₁ J₁, minkowskiMetricMatrix_def, Matrix.diagonal_apply]
  have hε_sq : ∀ K : Fin (1 + n), (minkowskiSign n K) ^ 2 = 1 := fun K ↦ by
    rw [sq]; exact minkowskiSign_mul_self n K
  rw [spacetimeDivergence_eq_divVec,
    divVec_eq_sum_pseudoOrthonormal g.leviCivitaConnection g X x₀ b_x0 (minkowskiSign n)
      hε_sq hb_x0_orth]
  have hterm : ∀ K : Fin (1 + n),
      g x₀ (g.leviCivitaConnection X x₀ (b_x0 K)) (b_x0 K) =
        m⁻¹ * ∫ w : Fin n → ℝ,
          κ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀) ∂volume := by
    intro K
    rw [hb_x0_apply K]
    have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      hX_mdiff (hEK_mdiff K) (E_vec K x₀)
    rw [hE_par K, zero_apply, map_zero, add_zero] at hmc
    rw [← hmc, (hpair_ev K).mvfderiv_eq]
    have hsm_app :
        mvfderiv I (fun y : M ↦ m⁻¹ * ∫ w : Fin n → ℝ, κ K w * Φ ⟨y, V w y⟩ ∂volume) x₀
            (E_vec K x₀) =
          m⁻¹ * mvfderiv I (fun y : M ↦ ∫ w : Fin n → ℝ, κ K w * Φ ⟨y, V w y⟩ ∂volume) x₀
            (E_vec K x₀) := by
      change mvfderiv I (m⁻¹ • fun y : M ↦ ∫ w : Fin n → ℝ, κ K w * Φ ⟨y, V w y⟩ ∂volume) x₀
          (E_vec K x₀) = _
      rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    rw [hsm_app, ((hmaster K).2 (E_vec K x₀)).2]
  simp_rw [hterm]
  have hpull :
      (∑ K : Fin (1 + n),
        minkowskiSign n K *
          (m⁻¹ * ∫ w : Fin n → ℝ,
            κ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀) ∂volume)) =
      m⁻¹ * ∑ K : Fin (1 + n),
        ∫ w : Fin n → ℝ,
          minkowskiSign n K * (κ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀))
          ∂volume := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [integral_const_mul]
    ring
  have hsum_int :
      (∑ K : Fin (1 + n),
        ∫ w : Fin n → ℝ,
          minkowskiSign n K * (κ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀))
          ∂volume) =
      ∫ w : Fin n → ℝ,
        (∑ K : Fin (1 + n),
          minkowskiSign n K * (κ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀)))
        ∂volume := by
    let g_fn : Fin (1 + n) → (Fin n → ℝ) → ℝ := fun K w ↦
      minkowskiSign n K * (κ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀))
    have hg_int : ∀ K : Fin (1 + n), Integrable (g_fn K) volume := fun K ↦
      (((hmaster K).2 (E_vec K x₀)).1).const_mul (minkowskiSign n K)
    suffices ∀ s : Finset (Fin (1 + n)),
        Integrable (fun w ↦ ∑ K ∈ s, g_fn K w) volume ∧
        (∑ K ∈ s, ∫ w, g_fn K w ∂volume) = ∫ w, (∑ K ∈ s, g_fn K w) ∂volume from
      (this Finset.univ).2
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert K s hKs ih =>
      refine ⟨((hg_int K).add ih.1).congr (Filter.Eventually.of_forall fun _ ↦ by
        simp [Finset.sum_insert hKs]), ?_⟩
      simp_rw [Finset.sum_insert hKs]
      rw [ih.2, ← integral_add (hg_int K) ih.1]
  rw [hpull, hsum_int, integral_massShellHyperbolicMeasure_eq hg (hb_ortho x₀ hx₀_U) hm]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  have hsum_w :
      (∑ K : Fin (1 + n),
        minkowskiSign n K * (κ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀))) =
      (m / massShellTimeCoord m w) * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (V w x₀) := by
    have hk_eq : ∀ K : Fin (1 + n),
        minkowskiSign n K * (κ K w * mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀)) =
          (m / massShellTimeCoord m w) *
            mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀
              (prependCoord (massShellTimeCoord m w) w K • E_vec K x₀) := fun K ↦ by
      rw [map_smul, smul_eq_mul]
      dsimp only [κ]
      rw [show minkowskiSign n K * ((m / massShellTimeCoord m w *
              (minkowskiSign n K * prependCoord (massShellTimeCoord m w) w K)) *
            mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀)) =
          (m / massShellTimeCoord m w) * ((minkowskiSign n K * minkowskiSign n K) *
            (prependCoord (massShellTimeCoord m w) w K *
              mvfderiv I (fun y ↦ Φ ⟨y, V w y⟩) x₀ (E_vec K x₀))) from by ring,
        minkowskiSign_mul_self, one_mul]
    simp_rw [hk_eq, ← Finset.mul_sum, ← map_sum]
    rfl
  rw [hsum_w]
  congr 1
  let v_mem : MassShellFiber τ_or m x₀ :=
    massShellCoordHomeomorph hg (hb_ortho x₀ hx₀_U) hm w
  have hv_eq : V w x₀ = v_mem.1 := hV_eq_b x₀ hx₀_U w
  have hΦ_diff_at :
      DifferentiableAt ℝ (chartTrivializedScalar (I := I) x₀ Φ)
        (extChartAt I x₀ x₀,
          (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ (V w x₀)) := by
    have hx₀_base : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx₀_base, hv_eq]
    exact (hΦ_c1 x₀ (mem_of_mem_nhds hU_dom_nhds) v_mem).differentiableAt one_ne_zero
  rw [mvfderiv_comp_parallelSection_eq_sprayDeriv g (hVw_mdiff w) (hVw_par w) hΦ_diff_at, hv_eq]

end EhlersTheorems

end Papers.arxiv_2403_12270
