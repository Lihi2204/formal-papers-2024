module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v1), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12270.ObserverBundleProjection
public import Papers.arxiv_2403_12270.LocalSynchronousFrame

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mass-Shell Vertical Laplace–Beltrami Operator, Divergence Identity & Integration by Parts

Riemannian Laplace–Beltrami and gradient calculus on the mass-shell hyperboloid fibers
`(U^m_x M, σ^m_x)` (`g_x(v, v) = -m²`, curvature `-1 / m²`) for Sections 3.2–3.3 of
`arXiv:2403.12270v1`:

1. Spray derivative `massShellGeodesicSprayDeriv`, vertical Laplacian `massShellVerticalLaplacian`,
   fiber gradient `massShellFiberGradNormSq`, `massShellVerticalLaplacian_mul_log`, and
   `SatisfiesMassShellFokkerPlanck`.
2. Coordinate identities `massShellVerticalLaplacian_coord_eq`,
   `massShellVerticalLaplacian_eq_of_vel`, `massShellFiberGradNormSq_coord_eq`,
   `massShellFiberGradNormSq_eq_of_vel`, flux `sum_fderiv_massShellLaplacianFlux_eq`, and Green
   `sum_fderiv_massShellGreenFlux_eq`.
3. Unweighted integration-by-parts `integral_massShellVerticalLaplacian_eq_zero`,
   `integral_massShellVerticalLaplacian_eq_zero_of_hasCompactSupport`, and Green self-adjointness
   `integral_massShellVerticalLaplacian_selfAdjoint`.

## Main declarations

* `massShellGeodesicSprayDeriv`, `massShellVerticalLaplacian`, `massShellVerticalLaplacian_one_eq`,
  `massShellVerticalLaplacian_linearCovector`, `massShellFiberGradNormSq`,
  `massShellVerticalLaplacian_mul_log`, `SatisfiesMassShellFokkerPlanck`
* `massShellInvMetric`, `massShellLaplacianFlux`, `massShellGreenFlux`,
  `massShellVerticalLaplacian_coord_eq`, `massShellVerticalLaplacian_eq_of_vel`,
  `massShellFiberGradNormSq_coord_eq`, `massShellFiberGradNormSq_eq_of_vel`
* `integral_massShellVerticalLaplacian_eq_zero`,
  `integral_massShellVerticalLaplacian_eq_zero_of_hasCompactSupport`,
  `integral_massShellVerticalLaplacian_selfAdjoint`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v1`, Sections 3.2–3.3, lines 739–849). See
  `README.md#formalization-notes` (`integral_massShellVerticalLaplacian_selfAdjoint` is
  unweighted on `L²(U^m_x M, σ^m_x)`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix

namespace Papers.arxiv_2403_12270

/-! ### 1. Mass-Shell Spray Derivative, Vertical Laplacian, Fiber Gradient & Fokker–Planck PDE -/

section Definitions

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- Directional derivative `(𝓛_{L_m} f)(v) = L_m(f)(v)` of `f : TM → ℝ` along the geodesic spray
`geodesicSprayVec v = (v, 0)` on `U^m M` (`\label{tube}`, `\label{FPecuacion}`). -/
@[expose] def massShellGeodesicSprayDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (v : TotalSpace E (TangentSpace I (M := M))) : ℝ :=
  observerDirectionalDeriv g f v (geodesicSprayVec v)

theorem massShellGeodesicSprayDeriv_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (v : TotalSpace E (TangentSpace I (M := M))) :
    massShellGeodesicSprayDeriv g f v =
      observerDirectionalDeriv g f v (geodesicSprayVec v) :=
  rfl

/-- The vertical Laplace–Beltrami operator `(Δ^{\mathrm{ver}}_m f)(v)` on the mass-shell
hyperboloid `U^m_x M` (`g(v, v) = -m²`, curvature `-1 / m²`), evaluated at `v = m · u(e_0)`
in a restricted Lorentzian frame `u ∈ SO⁺(M)` (Section 3.2, eq. `\label{FPecuacion}`, line 739):
`(Δ^{\mathrm{ver}}_m f)(v) = ∑_{i=1}^n d^2_v f(u(e_i), u(e_i)) + (n / m²) d_v f(v)`. -/
@[expose] def massShellVerticalLaplacian
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (m : ℝ) (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) : ℝ :=
  (∑ i : Fin n,
    fderiv ℝ (fun w : TangentSpace I u.1 ↦
      fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩) w (frameBasisVec u (Fin.natAdd 1 i)))
      (m • frameBasisVec u 0) (frameBasisVec u (Fin.natAdd 1 i))) +
    ((n : ℝ) / m ^ 2) *
      fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩)
        (m • frameBasisVec u 0) (m • frameBasisVec u 0)

/-- Unfolding lemma for `massShellVerticalLaplacian`. -/
theorem massShellVerticalLaplacian_def
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (m : ℝ) (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    massShellVerticalLaplacian m f u =
      (∑ i : Fin n,
        fderiv ℝ (fun w : TangentSpace I u.1 ↦
          fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩) w (frameBasisVec u (Fin.natAdd 1 i)))
          (m • frameBasisVec u 0) (frameBasisVec u (Fin.natAdd 1 i))) +
        ((n : ℝ) / m ^ 2) *
          fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩)
            (m • frameBasisVec u 0) (m • frameBasisVec u 0) :=
  rfl

/-- For `m = 1`, `Δ^{\mathrm{ver}}_1` coincides with the unit-observer vertical Laplacian
`Δ^{\mathrm{ver}}` on `UM = U^1 M`. -/
theorem massShellVerticalLaplacian_one_eq
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    massShellVerticalLaplacian 1 f u = verticalLaplacianAtFrame f u := by
  rw [massShellVerticalLaplacian, verticalLaplacianAtFrame_def]
  simp only [one_smul, one_pow, div_one]

/-- **Mass-`m` hyperbolic eigenfunction identity (`Δ^{\mathrm{ver}}_m F^β = (n / m²) F^β`,
line 848)**:
For any mass `m` and continuous linear functional `β : E →L[ℝ] ℝ`, the linear fiber function
`F^β(w) = β(w)` satisfies `(Δ^{\mathrm{ver}}_m F^β)(u) = (n / m²) · β(m · u(e_0))`. -/
theorem massShellVerticalLaplacian_linearCovector
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (m : ℝ) (u : RestrictedFrameBundle hg τ_or o) (β : E →L[ℝ] ℝ) :
    massShellVerticalLaplacian m (fun w : TotalSpace E (TangentSpace I (M := M)) ↦ β w.2) u =
      ((n : ℝ) / m ^ 2) * β (m • frameBasisVec u 0) := by
  let uE : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := u.2.1.toLinearMap
  have hfderiv : ∀ z : E, fderiv ℝ (fun w : E ↦ β w) z = β := fun _ ↦ β.fderiv
  have hc : ∀ i : Fin n,
      fderiv ℝ (fun _ : E ↦ β (uE (Pi.single (Fin.natAdd 1 i) 1))) (m • uE (Pi.single 0 1)) = 0 :=
    fun i ↦ (hasFDerivAt_const (β (uE (Pi.single (Fin.natAdd 1 i) 1)))
      (m • uE (Pi.single 0 1))).fderiv
  rw [massShellVerticalLaplacian_def]
  change (∑ i : Fin n,
      fderiv ℝ (fun w : E ↦ fderiv ℝ (fun z : E ↦ β z) w (uE (Pi.single (Fin.natAdd 1 i) 1)))
        (m • uE (Pi.single 0 1)) (uE (Pi.single (Fin.natAdd 1 i) 1))) +
      ((n : ℝ) / m ^ 2) * fderiv ℝ (fun z : E ↦ β z) (m • uE (Pi.single 0 1))
        (m • uE (Pi.single 0 1)) = _
  simp only [hfderiv, hc, zero_apply, Finset.sum_const_zero, zero_add]; rfl

/-- Squared norm `‖grad_{ℍ_x} f‖²(v) = ∑_{i=1}^n (d_v f(u(e_i)))²` of the Riemannian gradient on
the mass-shell hyperboloid `U^m_x M` at `v = m · u(e_0)` in a restricted Lorentzian frame
`u ∈ SO⁺(M)` (Section 3.3, line 816). -/
@[expose] def massShellFiberGradNormSq
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (m : ℝ) (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) : ℝ :=
  ∑ i : Fin n,
    (fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩)
      (m • frameBasisVec u 0) (frameBasisVec u (Fin.natAdd 1 i))) ^ 2

theorem massShellFiberGradNormSq_def
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (m : ℝ) (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    massShellFiberGradNormSq m f u =
      ∑ i : Fin n,
        (fderiv ℝ (fun z : TangentSpace I u.1 ↦ f ⟨u.1, z⟩)
          (m • frameBasisVec u 0) (frameBasisVec u (Fin.natAdd 1 i))) ^ 2 := rfl

/-- Nonnegativity `‖grad_{ℍ_x} f‖² ≥ 0` on the Riemannian hyperbolic fiber `ℍ_x = U^m_x M`
(Section 3.3, line 818). -/
theorem massShellFiberGradNormSq_nonneg
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (m : ℝ) (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    0 ≤ massShellFiberGradNormSq m f u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pointwise vertical Laplacian chain rule on `U^m_x M`:
`Δ^{\mathrm{ver}}_m(f log f) = (Δ^{\mathrm{ver}}_m f)(log f + 1) + ‖grad_{ℍ_x} f‖² / f`
for `f > 0` twice Fréchet differentiable in the fiber at `v = m · u(e_0)` (lines 814–816). -/
theorem massShellVerticalLaplacian_mul_log
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (m : ℝ) (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o)
    (hf_diff : ContDiffAt ℝ 2 (fun z : E ↦ f ⟨u.1, z⟩) (m • frameBasisVec u 0))
    (hf_pos : 0 < f ⟨u.1, m • frameBasisVec u 0⟩) :
    massShellVerticalLaplacian m (fun p ↦ f p * Real.log (f p)) u =
      massShellVerticalLaplacian m f u * (Real.log (f ⟨u.1, m • frameBasisVec u 0⟩) + 1) +
        massShellFiberGradNormSq m f u / f ⟨u.1, m • frameBasisVec u 0⟩ := by
  let φ : E → ℝ := fun z ↦ f ⟨u.1, z⟩
  let v : E := m • frameBasisVec u 0
  have hf1 : DifferentiableAt ℝ φ v := hf_diff.differentiableAt (by decide)
  have hpos_nhds : ∀ᶠ w in 𝓝 v, 0 < φ w := hf1.continuousAt.eventually (lt_mem_nhds hf_pos)
  have hfirst_nhds : ∀ᶠ w in 𝓝 v,
      fderiv ℝ (fun z ↦ φ z * Real.log (φ z)) w = (Real.log (φ w) + 1) • fderiv ℝ φ w := by
    have hf_diff' : ContDiffAt ℝ 2 φ v := hf_diff
    obtain ⟨U, hU, _, hU_ft⟩ := hf_diff' 1 (by decide)
    rw [insert_eq_of_mem (mem_univ v), nhdsWithin_univ] at hU
    have hU_diff := hU_ft.differentiableOn one_ne_zero
    filter_upwards [hpos_nhds, eventually_mem_nhds_iff.mpr hU] with w hw_pos hwU_nhds
    have hw_diff : DifferentiableAt ℝ φ w := hU_diff.differentiableAt hwU_nhds
    have hw_ne : φ w ≠ 0 := hw_pos.ne'
    have hlog := (Real.hasDerivAt_log hw_ne).comp_hasFDerivAt w hw_diff.hasFDerivAt
    have hmul : HasFDerivAt (fun z ↦ φ z * Real.log (φ z))
        (φ w • ((φ w)⁻¹ • fderiv ℝ φ w) + Real.log (φ w) • fderiv ℝ φ w) w :=
      hw_diff.hasFDerivAt.mul hlog
    rw [hmul.fderiv]; ext y
    simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [hw_ne]; ring
  have hfirst_at :
      fderiv ℝ (fun z ↦ φ z * Real.log (φ z)) v = (Real.log (φ v) + 1) • fderiv ℝ φ v :=
    Filter.EventuallyEq.eq_of_nhds hfirst_nhds
  have hsecond_at : ∀ i : Fin n,
      let ei : E := frameBasisVec u (Fin.natAdd 1 i)
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ z * Real.log (φ z)) w ei) v ei =
        (fderiv ℝ φ v ei) ^ 2 / φ v +
          (Real.log (φ v) + 1) * fderiv ℝ (fun w ↦ fderiv ℝ φ w ei) v ei := by
    intro i ei
    have hcongr : (fun w ↦ fderiv ℝ (fun z ↦ φ z * Real.log (φ z)) w ei) =ᶠ[𝓝 v]
        fun w ↦ (Real.log (φ w) + 1) * fderiv ℝ φ w ei := by
      filter_upwards [hfirst_nhds] with w hw; rw [hw, smul_apply, smul_eq_mul]
    rw [hcongr.fderiv_eq]
    have hv_ne : φ v ≠ 0 := hf_pos.ne'
    have hlog0 : HasFDerivAt (fun w ↦ Real.log (φ w)) ((φ v)⁻¹ • fderiv ℝ φ v) v :=
      (Real.hasDerivAt_log hv_ne).comp_hasFDerivAt v hf1.hasFDerivAt
    have hlog_v : HasFDerivAt (fun w ↦ Real.log (φ w) + 1) ((φ v)⁻¹ • fderiv ℝ φ v) v :=
      hlog0.add_const 1
    have hd2_diff : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w ei) v :=
      ((hf_diff.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt
        (by decide)
    have hprod : HasFDerivAt (fun w ↦ (Real.log (φ w) + 1) * fderiv ℝ φ w ei)
        ((Real.log (φ v) + 1) • fderiv ℝ (fun w ↦ fderiv ℝ φ w ei) v +
          (fderiv ℝ φ v ei) • ((φ v)⁻¹ • fderiv ℝ φ v)) v :=
      hlog_v.mul hd2_diff.hasFDerivAt
    rw [hprod.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  simp only [massShellVerticalLaplacian_def, massShellFiberGradNormSq]
  change (∑ i : Fin n, fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ φ z * Real.log (φ z)) w
      (frameBasisVec u (Fin.natAdd 1 i))) v (frameBasisVec u (Fin.natAdd 1 i))) +
      ((n : ℝ) / m ^ 2) * fderiv ℝ (fun z ↦ φ z * Real.log (φ z)) v v =
    ((∑ i : Fin n, fderiv ℝ (fun w ↦ fderiv ℝ φ w (frameBasisVec u (Fin.natAdd 1 i))) v
        (frameBasisVec u (Fin.natAdd 1 i))) +
      ((n : ℝ) / m ^ 2) * fderiv ℝ φ v v) * (Real.log (φ v) + 1) +
    (∑ i : Fin n, (fderiv ℝ φ v (frameBasisVec u (Fin.natAdd 1 i))) ^ 2) / φ v
  simp_rw [hsecond_at, hfirst_at, smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_div]
  ring

/-- Mass-shell Fokker–Planck equation `𝓛_{L_m} f = (σ² / 2) Δ^{\mathrm{ver}}_m f`
(`(L_m - (σ² / 2) Δ^{\mathrm{ver}}_m) f = 0`, Section 3.2, eq. `\label{FPecuacion}`, line 739). -/
@[expose] def SatisfiesMassShellFokkerPlanck
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (m σ : ℝ) (f : TotalSpace E (TangentSpace I (M := M)) → ℝ) : Prop :=
  ∀ u : RestrictedFrameBundle hg τ_or o,
    massShellGeodesicSprayDeriv g f ⟨u.1, m • frameBasisVec u 0⟩ =
      (σ ^ 2 / 2) * massShellVerticalLaplacian m f u

end Definitions

/-! ### 2. Global `L¹` Divergence Theorem on `ℝ^n` via Fubini & 1D Improper FTC -/

section EuclideanDivergence

/-- Each partial derivative `∂_{w_i} φ` of an `L¹` differentiable function `φ : ℝ^n → ℝ` with
`∂_{w_i} φ ∈ L¹(ℝ^n)` integrates to zero over `ℝ^n`. -/
theorem integral_fderiv_single_eq_zero {n : ℕ} (i : Fin n)
    {φ : (Fin n → ℝ) → ℝ}
    (hφ_diff : ∀ w : Fin n → ℝ, DifferentiableAt ℝ φ w)
    (hφ_int : Integrable φ (volume : Measure (Fin n → ℝ)))
    (hdφ_int : Integrable (fun w : Fin n → ℝ ↦ fderiv ℝ φ w (Pi.single i 1))
      (volume : Measure (Fin n → ℝ))) :
    (∫ w : Fin n → ℝ, fderiv ℝ φ w (Pi.single i 1)) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
    let g₀ : ℝ × (Fin k → ℝ) → ℝ := fun p ↦ φ (e.symm p)
    let g' : ℝ × (Fin k → ℝ) → ℝ := fun p ↦ fderiv ℝ φ (e.symm p) (Pi.single i (1 : ℝ))
    have hg₀_int : Integrable g₀ (volume.prod volume) :=
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hφ_int
    have hg'_int : Integrable g' (volume.prod volume) :=
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hdφ_int
    have hline_deriv : ∀ (y : Fin k → ℝ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ e.symm (s, y))
          (Pi.single (M := fun _ : Fin (k + 1) ↦ ℝ) i 1) t := by
      intro y t
      rw [hasDerivAt_pi]
      intro j
      change HasDerivAt (fun s : ℝ ↦ Fin.insertNth (α := fun _ : Fin (k + 1) ↦ ℝ) i s y j)
        (Pi.single (M := fun _ : Fin (k + 1) ↦ ℝ) i 1 j) t
      by_cases hji : j = i
      · subst hji; simp only [Fin.insertNth_apply_same, Pi.single_eq_same]; exact hasDerivAt_id t
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
        simp only [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne hji]
        exact hasDerivAt_const t (y m)
    have hderiv : ∀ (y : Fin k → ℝ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ g₀ (s, y)) (g' (t, y)) t := fun y t ↦
      (hφ_diff (e.symm (t, y))).hasFDerivAt.comp_hasDerivAt t (hline_deriv y t)
    have hrewrite :
        (∫ w : Fin (k + 1) → ℝ, fderiv ℝ φ w (Pi.single i 1)) =
          ∫ p : ℝ × (Fin k → ℝ), g' p ∂(volume.prod volume) :=
      (hmp.integral_comp e.symm.measurableEmbedding
        (fun w : Fin (k + 1) → ℝ ↦ fderiv ℝ φ w (Pi.single i 1))).symm
    have hswap_int : Integrable (fun z : (Fin k → ℝ) × ℝ ↦ g' z.swap) (volume.prod volume) :=
      hg'_int.swap
    rw [hrewrite, ← integral_prod_swap g', integral_prod (fun z ↦ g' z.swap) hswap_int]
    have hae : ∀ᵐ y : Fin k → ℝ ∂volume, (∫ t : ℝ, g' (t, y)) = 0 := by
      filter_upwards [hg'_int.prod_left_ae, hg₀_int.prod_left_ae] with y hy_g' hy_g₀
      exact integral_eq_zero_of_hasDerivAt_of_integrable (hderiv y) hy_g' hy_g₀
    exact (integral_congr_ae hae).trans (integral_zero (Fin k → ℝ) ℝ)

/-- Global `L¹` divergence theorem on `ℝ^n`: if each component `W i : ℝ^n → ℝ` is everywhere
differentiable and both `W i` and `∂_{w_i} (W i)` lie in `L¹(ℝ^n)`, then
`∫_{ℝ^n} (∑_i ∂_{w_i} (W i)) dw = 0`. -/
theorem integral_sum_fderiv_single_eq_zero {n : ℕ}
    {W : Fin n → (Fin n → ℝ) → ℝ}
    (hW_diff : ∀ (i : Fin n) (w : Fin n → ℝ), DifferentiableAt ℝ (W i) w)
    (hW_int : ∀ i : Fin n, Integrable (W i) (volume : Measure (Fin n → ℝ)))
    (hdW_int : ∀ i : Fin n,
      Integrable (fun w : Fin n → ℝ ↦ fderiv ℝ (W i) w (Pi.single i 1))
        (volume : Measure (Fin n → ℝ))) :
    (∫ w : Fin n → ℝ, ∑ i : Fin n, fderiv ℝ (W i) w (Pi.single i 1)) = 0 := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ hdW_int i]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_fderiv_single_eq_zero i (hW_diff i) (hW_int i) (hdW_int i)

end EuclideanDivergence

/-! ### 3. Inverse Hyperbolic Metric `A_{ij}(w)` & Coordinate Calculus on `U^m_x M` -/

section CoordinateCalculus

/-- Inverse Riemannian metric components `A^{ij}(w) = δ_{ij} + w_i w_j / m²` on the mass-shell
hyperboloid `U^m_x M` in spatial orthonormal frame coordinates `w ∈ ℝ^n`. -/
@[expose] def massShellInvMetric {n : ℕ} (m : ℝ) (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (if i = j then 1 else 0) + (w i * w j) / m ^ 2

theorem massShellInvMetric_def {n : ℕ} (m : ℝ) (w : Fin n → ℝ) (i j : Fin n) :
    massShellInvMetric m w i j = (if i = j then 1 else 0) + (w i * w j) / m ^ 2 := rfl

private lemma sum_sq_eq_massShellTimeCoord_sq_sub {n : ℕ} (m : ℝ) (w : Fin n → ℝ) :
    (∑ i : Fin n, (w i) ^ 2) = (massShellTimeCoord m w) ^ 2 - m ^ 2 := by
  linarith [massShellTimeCoord_sq (m := m) w]

theorem massShellInvMetric_symm {n : ℕ} (m : ℝ) (w : Fin n → ℝ) (i j : Fin n) :
    massShellInvMetric m w i j = massShellInvMetric m w j i := by
  dsimp only [massShellInvMetric]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, mul_comm]

theorem contDiff_massShellInvMetric {n : ℕ} (m : ℝ) (i j : Fin n) :
    ContDiff ℝ ∞ (fun w : Fin n → ℝ ↦ massShellInvMetric m w i j) := by
  let pi_clm := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  let pj_clm := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  exact contDiff_const.add ((pi_clm.contDiff.mul pj_clm.contDiff).div_const (m ^ 2))

theorem fderiv_massShellTimeCoord_apply {n : ℕ} {m : ℝ} (hm : 0 < m) (w u : Fin n → ℝ) :
    fderiv ℝ (massShellTimeCoord m) w u =
      (∑ k : Fin n, w k * u k) / massShellTimeCoord m w := by
  rw [(hasFDerivAt_massShellTimeCoord hm w).fderiv, Finset.sum_div]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, div_mul_eq_mul_div]

theorem fderiv_massShellTimeCoord_single {n : ℕ} {m : ℝ} (hm : 0 < m)
    (w : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (massShellTimeCoord m) w (Pi.single i 1) = w i / massShellTimeCoord m w := by
  rw [fderiv_massShellTimeCoord_apply hm, Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Key divergence identity for `ρ(w) = m / v⁰(w)` times `A^{ij}(w)`:
`∑_{i=1}^n ∂_{w_i}(ρ(w) A^{ij}(w)) = ρ(w) · (n / m²) w_j`. -/
theorem sum_fderiv_rho_mul_invMetric {n : ℕ} {m : ℝ} (hm : 0 < m)
    (w : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n,
      fderiv ℝ (fun w' : Fin n → ℝ ↦
        (m / massShellTimeCoord m w') * massShellInvMetric m w' i j) w (Pi.single i 1)) =
      (m / massShellTimeCoord m w) * (((n : ℝ) / m ^ 2) * w j) := by
  set v0 := massShellTimeCoord m w with hv0_def
  have hv0_ne : v0 ≠ 0 := (massShellTimeCoord_pos hm w).ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hnorm_sq := hv0_def ▸ sum_sq_eq_massShellTimeCoord_sq_sub m w
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fun w' : Fin n → ℝ ↦
        (m / massShellTimeCoord m w') * massShellInvMetric m w' i j) w (Pi.single i 1) =
      -(m * w i / v0 ^ 3) * ((if i = j then 1 else 0) + (w i * w j) / m ^ 2) +
        (m / (v0 * m ^ 2)) * (w i * (if j = i then 1 else 0) + w j) := by
    intro i
    let pi_clm := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
    let pj_clm := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
    have hv0_fd := (hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt
    have hinv_fd : HasFDerivAt (fun w' : Fin n → ℝ ↦ (massShellTimeCoord m w')⁻¹)
        ((-(v0 ^ 2)⁻¹) • fderiv ℝ (massShellTimeCoord m) w) w :=
      (hasDerivAt_inv hv0_ne).comp_hasFDerivAt w hv0_fd
    have hrho_fd : HasFDerivAt (fun w' : Fin n → ℝ ↦ m / massShellTimeCoord m w')
        ((-(m / v0 ^ 2)) • fderiv ℝ (massShellTimeCoord m) w) w := by
      refine ((hinv_fd.const_smul m).congr_of_eventuallyEq
        (Eventually.of_forall fun w' ↦ (div_eq_mul_inv m _).symm)).congr_fderiv ?_
      ext u; simp only [smul_apply, smul_eq_mul]; ring
    have hA_fd : HasFDerivAt (fun w' : Fin n → ℝ ↦ massShellInvMetric m w' i j)
        ((m ^ 2)⁻¹ • (w i • pj_clm + w j • pi_clm)) w := by
      have hmul := (pi_clm.hasFDerivAt (x := w)).mul (pj_clm.hasFDerivAt (x := w))
      have hdiv : HasFDerivAt (fun w' : Fin n → ℝ ↦ (w' i * w' j) / m ^ 2)
          ((m ^ 2)⁻¹ • (w i • pj_clm + w j • pi_clm)) w := by
        refine ((hmul.const_smul ((m ^ 2)⁻¹)).congr_of_eventuallyEq
          (Eventually.of_forall fun w' ↦ by
            change (w' i * w' j) / m ^ 2 = (m ^ 2)⁻¹ * (pi_clm w' * pj_clm w')
            simp [pi_clm, pj_clm, div_eq_inv_mul])).congr_fderiv ?_
        ext u; simp only [smul_apply, add_apply, pi_clm, pj_clm, ContinuousLinearMap.proj_apply,
          smul_eq_mul]
      exact ((hasFDerivAt_const (if i = j then (1 : ℝ) else 0) w).add hdiv).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv (zero_add _)
    have hprod_fd : HasFDerivAt
        (fun w' : Fin n → ℝ ↦ (m / massShellTimeCoord m w') * massShellInvMetric m w' i j)
        ((m / v0) • ((m ^ 2)⁻¹ • (w i • pj_clm + w j • pi_clm)) +
          massShellInvMetric m w i j • ((-(m / v0 ^ 2)) • fderiv ℝ (massShellTimeCoord m) w)) w :=
      (hrho_fd.mul hA_fd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hprod_fd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, pi_clm, pj_clm,
      ContinuousLinearMap.proj_apply, fderiv_massShellTimeCoord_single hm, ← hv0_def,
      massShellInvMetric]
    have h1 : (Pi.single i (1 : ℝ) : Fin n → ℝ) i = 1 := Pi.single_eq_same i 1
    have h2 : (Pi.single i (1 : ℝ) : Fin n → ℝ) j = if j = i then 1 else 0 := by
      simp [Pi.single_apply]
    rw [h1, h2]; field_simp [hv0_ne, hm_ne]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin n,
      -(m * w i / v0 ^ 3) * ((if i = j then (1 : ℝ) else 0) + (w i * w j) / m ^ 2)) =
      -(m * w j / v0 ^ 3) - (m * w j / (v0 ^ 3 * m ^ 2)) * ∑ i : Fin n, (w i) ^ 2 := by
    have hsplit : ∀ i : Fin n,
        -(m * w i / v0 ^ 3) * ((if i = j then (1 : ℝ) else 0) + (w i * w j) / m ^ 2) =
          (if i = j then -(m * w i / v0 ^ 3) else 0) +
            (-(m * w j / (v0 ^ 3 * m ^ 2))) * (w i) ^ 2 := fun i ↦ by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have hs2 : (∑ i : Fin n,
      (m / (v0 * m ^ 2)) * (w i * (if j = i then (1 : ℝ) else 0) + w j)) =
      (m / (v0 * m ^ 2)) * (((n : ℝ) + 1) * w j) := by
    rw [← Finset.mul_sum]
    congr 1
    have hdelta : (∑ i : Fin n, (w i * (if j = i then (1 : ℝ) else 0) + w j)) =
        (∑ i : Fin n, if j = i then w i else 0) + ∑ _i : Fin n, w j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hdelta, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [hs1, hs2, hnorm_sq]; field_simp [hv0_ne, hm_ne]; ring

/-- Hyperbolic gradient flux components `W_i(f̃)(w) := (m / v⁰(w)) ∑_j A^{ij}(w) ∂_{w_j} f̃(w)`
representing `(m / v⁰) Δ^{\mathrm{ver}}_m f = ∑_i ∂_{w_i} W_i(f̃)`. -/
@[expose] def massShellLaplacianFlux {n : ℕ} (m : ℝ)
    (f_coord : (Fin n → ℝ) → ℝ) (i : Fin n) (w : Fin n → ℝ) : ℝ :=
  (m / massShellTimeCoord m w) *
    ∑ j : Fin n, massShellInvMetric m w i j * fderiv ℝ f_coord w (Pi.single j 1)

theorem massShellLaplacianFlux_def {n : ℕ} (m : ℝ)
    (f_coord : (Fin n → ℝ) → ℝ) (i : Fin n) (w : Fin n → ℝ) :
    massShellLaplacianFlux m f_coord i w =
      (m / massShellTimeCoord m w) *
        ∑ j : Fin n, massShellInvMetric m w i j * fderiv ℝ f_coord w (Pi.single j 1) := rfl

/-- Green's identity flux components `G_i(f̃, ψ̃) := ψ̃ W_i(f̃) - f̃ W_i(ψ̃)` on `ℝ^n`. -/
@[expose] def massShellGreenFlux {n : ℕ} (m : ℝ)
    (f_coord ψ_coord : (Fin n → ℝ) → ℝ) (i : Fin n) (w : Fin n → ℝ) : ℝ :=
  ψ_coord w * massShellLaplacianFlux m f_coord i w -
    f_coord w * massShellLaplacianFlux m ψ_coord i w

theorem massShellGreenFlux_def {n : ℕ} (m : ℝ)
    (f_coord ψ_coord : (Fin n → ℝ) → ℝ) (i : Fin n) (w : Fin n → ℝ) :
    massShellGreenFlux m f_coord ψ_coord i w =
      ψ_coord w * massShellLaplacianFlux m f_coord i w -
        f_coord w * massShellLaplacianFlux m ψ_coord i w := rfl

section ManifoldFiberCalculus

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem massShellCoordVec_eq {x : M}
    (b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x) (c0 : ℝ) (w : Fin n → ℝ) :
    b (prependCoord c0 w) =
      c0 • b (Pi.single 0 1) + ∑ k : Fin n, w k • b (Pi.single (Fin.natAdd 1 k) 1) := by
  have hp : prependCoord c0 w = ∑ K : Fin (1 + n), prependCoord c0 w K • Pi.single K 1 := by
    ext K; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hp, map_sum]
  rw [sum_fin_one_add]; simp [map_smul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem contDiff_massShellCoordVec {x : M}
    (b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x) {m : ℝ} (hm : 0 < m) :
    let bE : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := b.toLinearMap
    ContDiff ℝ ∞ (fun w' : Fin n → ℝ ↦ bE (prependCoord (massShellTimeCoord m w') w')) := by
  intro bE
  have hdecomp : (fun w' : Fin n → ℝ ↦ bE (prependCoord (massShellTimeCoord m w') w')) =
      fun w' : Fin n → ℝ ↦
        massShellTimeCoord m w' • bE (Pi.single 0 1) +
          ∑ k : Fin n, w' k • bE (Pi.single (Fin.natAdd 1 k) 1) :=
    funext fun w' ↦ massShellCoordVec_eq b _ w'
  rw [hdecomp]
  refine ((contDiff_massShellTimeCoord hm).smul contDiff_const).add (ContDiff.sum fun k _ ↦ ?_)
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff.smul contDiff_const

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- First coordinate derivative of `V_b(w) = b(prependCoord (v⁰(w)) w)` as an `E`-valued map. -/
private theorem hasFDerivAt_massShellCoordVec
    {x : M} (b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x)
    {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ) :
    let bE : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := b.toLinearMap
    HasFDerivAt (fun w' : Fin n → ℝ ↦ bE (prependCoord (massShellTimeCoord m w') w'))
      ((fderiv ℝ (massShellTimeCoord m) w).smulRight (bE (Pi.single 0 1)) +
        ∑ k : Fin n,
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).smulRight
            (bE (Pi.single (Fin.natAdd 1 k) 1))) w := by
  intro bE
  have hdecomp : (fun w' : Fin n → ℝ ↦ bE (prependCoord (massShellTimeCoord m w') w')) =
      fun w' : Fin n → ℝ ↦
        massShellTimeCoord m w' • bE (Pi.single 0 1) +
          ∑ k : Fin n, w' k • bE (Pi.single (Fin.natAdd 1 k) 1) :=
    funext fun w' ↦ massShellCoordVec_eq b _ w'
  rw [hdecomp]
  have hv0 := ((hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt).smul_const
    (bE (Pi.single 0 1))
  have hsp := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt
      (x := w)).smul_const (bE (Pi.single (Fin.natAdd 1 k) 1))
  exact (hv0.add hsp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Spatial completeness identity in an arbitrary orthochronous base frame `b` at `u.1`:
`∑_{k=1}^n (b⁻¹(u(e_k)))_I (b⁻¹(u(e_k)))_J = η_{IJ} + c_I c_J / m²`. -/
private theorem sum_spatial_frame_coords_eq
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o)
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1}
    (hb : IsOrthochronousFrame τ_or n u.1 b)
    {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ)
    (hu_vel : m • frameBasisVec u 0 = (massShellCoordHomeomorph hg hb hm w).1)
    (I₀ J₀ : Fin (1 + n)) :
    (∑ k : Fin n,
      b.symm (frameBasisVec u (Fin.natAdd 1 k)) I₀ *
        b.symm (frameBasisVec u (Fin.natAdd 1 k)) J₀) =
      minkowskiMetricMatrix n I₀ J₀ +
        (prependCoord (massShellTimeCoord m w) w I₀ *
          prependCoord (massShellTimeCoord m w) w J₀) / m ^ 2 := by
  let α : Fin (1 + n) → (TangentSpace I u.1 →ₗ[ℝ] ℝ) := fun K ↦
    (LinearMap.proj K).comp b.symm.toLinearMap
  have hcomp := frame_spatial_sum_eq_metric_add_time u (α I₀) (α J₀)
  have hsharp : ∀ K : Fin (1 + n),
      (g u.1).toBilinForm.metricSharp (g.nondegenerate u.1) (α K) =
        minkowskiSign n K • b (Pi.single K 1) := by
    intro K
    refine sub_eq_zero.mp ((g.nondegenerate u.1).1 _ fun z ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    have h1 : g u.1 ((g u.1).toBilinForm.metricSharp (g.nondegenerate u.1) (α K)) z = α K z :=
      LinearMap.BilinForm.apply_metricSharp_apply (g u.1).toBilinForm (g.nondegenerate u.1) (α K) z
    have hz : z = ∑ L : Fin (1 + n), b.symm z L • b (Pi.single L 1) := by
      calc z = b (b.symm z) := (b.apply_symm_apply z).symm
        _ = b (∑ L : Fin (1 + n), b.symm z L • Pi.single L 1) := by
            congr 1; ext L; simp [Finset.sum_apply, Pi.single_apply]
        _ = ∑ L : Fin (1 + n), b.symm z L • b (Pi.single L 1) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun L _ ↦ map_smul b _ _
    change g u.1 _ z = g u.1 (minkowskiSign n K • b (Pi.single K 1)) z
    rw [h1]
    conv_rhs => rw [hz]
    rw [map_sum, Finset.sum_eq_single K]
    · simp only [map_smul, smul_apply, smul_eq_mul, hb.1 K K, minkowskiMetricMatrix_def,
        Matrix.diagonal_apply, ite_true, α, LinearMap.comp_apply, LinearMap.proj_apply]
      linear_combination -(b.symm z K) * minkowskiSign_mul_self n K
    · intro L _ hLK
      simp [map_smul, smul_eq_mul, hb.1 K L, minkowskiMetricMatrix_def, Ne.symm hLK]
    · intro h; exact absurd (Finset.mem_univ K) h
  have hg_sharp :
      g u.1 ((g u.1).toBilinForm.metricSharp (g.nondegenerate u.1) (α I₀))
        ((g u.1).toBilinForm.metricSharp (g.nondegenerate u.1) (α J₀)) =
      minkowskiMetricMatrix n I₀ J₀ := by
    rw [hsharp I₀, hsharp J₀]
    simp only [map_smul, smul_apply, smul_eq_mul, hb.1 I₀ J₀, minkowskiMetricMatrix_def,
      Matrix.diagonal_apply]
    by_cases hIJ : I₀ = J₀
    · subst hIJ; simp only [ite_true]
      calc minkowskiSign n I₀ * (minkowskiSign n I₀ * minkowskiSign n I₀)
          = minkowskiSign n I₀ * 1 := by rw [minkowskiSign_mul_self]
        _ = minkowskiSign n I₀ := mul_one _
    · simp [hIJ]
  have htime : ∀ K : Fin (1 + n),
      α K (frameBasisVec u 0) = prependCoord (massShellTimeCoord m w) w K / m := by
    intro K
    have hv0 : frameBasisVec u 0 = m⁻¹ • b (prependCoord (massShellTimeCoord m w) w) := by
      have h := congrArg (m⁻¹ • ·) hu_vel
      simpa [smul_smul, inv_mul_cancel₀ hm.ne', massShellCoordHomeomorph_apply_coe] using h
    rw [hv0]; simp [α, div_eq_inv_mul]
  simpa [α, hg_sharp, htime, div_mul_div_comm, sq] using hcomp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Vector identity `∑_j A^{ij}(w) ∂_{w_j} V_b(w) = e_{1+i} + (w_i / m²) V_b(w)` on `T_x M`. -/
private theorem sum_invMetric_smul_coordTangent
    {x : M} (b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x)
    {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n,
      massShellInvMetric m w i j •
        ((w j / massShellTimeCoord m w) • b (Pi.single 0 1) +
          b (Pi.single (Fin.natAdd 1 j) 1))) =
      b (Pi.single (Fin.natAdd 1 i) 1) +
        (w i / m ^ 2) • b (prependCoord (massShellTimeCoord m w) w) := by
  set v0 := massShellTimeCoord m w with hv0_def
  have hv0_ne : v0 ≠ 0 := (massShellTimeCoord_pos hm w).ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hnorm_sq : (∑ j : Fin n, (w j) ^ 2) = v0 ^ 2 - m ^ 2 := by
    have hsq := massShellTimeCoord_sq (m := m) w; rw [← hv0_def] at hsq; linarith
  rw [massShellCoordVec_eq b v0 w]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, smul_smul, Finset.smul_sum]
  have hc0 : (∑ j : Fin n, massShellInvMetric m w i j * (w j / v0)) = w i / m ^ 2 * v0 := by
    have hsplit : ∀ j : Fin n,
        massShellInvMetric m w i j * (w j / v0) =
          (if j = i then w j / v0 else 0) + (w i / (m ^ 2 * v0)) * (w j) ^ 2 := by
      intro j; dsimp only [massShellInvMetric]
      by_cases hji : j = i
      · subst hji; simp only [ite_true]; ring
      · simp only [hji, Ne.symm hji, ite_false]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm_sq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    field_simp [hv0_ne, hm_ne]; ring
  have hsp :
      (∑ j : Fin n, massShellInvMetric m w i j • b (Pi.single (Fin.natAdd 1 j) 1)) =
        b (Pi.single (Fin.natAdd 1 i) 1) +
          ∑ j : Fin n, (w i / m ^ 2 * w j) • b (Pi.single (Fin.natAdd 1 j) 1) := by
    have hsplit : ∀ j : Fin n,
        massShellInvMetric m w i j • b (Pi.single (Fin.natAdd 1 j) 1) =
          (if j = i then b (Pi.single (Fin.natAdd 1 j) 1) else 0) +
            (w i / m ^ 2 * w j) • b (Pi.single (Fin.natAdd 1 j) 1) := by
      intro j; dsimp only [massShellInvMetric]
      by_cases hji : j = i
      · subst hji; simp only [ite_true, add_smul, one_smul]; congr 2; ring
      · simp only [hji, Ne.symm hji, ite_false, zero_add]; congr 1; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hc0, hsp]; abel

/-- Universal bilinear trace identity on `U^m_x M`: for any bilinear map `B` on `T_x M` and any
restricted frame `u ∈ SO⁺(M)` with `m • u(e_0) = V_b(w)`,
`∑_{k=1}^n B(u(e_k), u(e_k)) = ∑_{i,j=1}^n A^{ij}(w) B(∂_{w_i} V_b(w), ∂_{w_j} V_b(w))`. -/
private theorem sum_frame_bilin_eq_invMetric_coord
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o)
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1}
    (hb : IsOrthochronousFrame τ_or n u.1 b)
    {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ)
    (hu_vel : m • frameBasisVec u 0 = (massShellCoordHomeomorph hg hb hm w).1)
    (B : TangentSpace I u.1 →ₗ[ℝ] TangentSpace I u.1 →ₗ[ℝ] ℝ) :
    (∑ k : Fin n,
      B (frameBasisVec u (Fin.natAdd 1 k)) (frameBasisVec u (Fin.natAdd 1 k))) =
    ∑ i : Fin n, ∑ j : Fin n,
      massShellInvMetric m w i j *
        B ((w i / massShellTimeCoord m w) • b (Pi.single 0 1) +
            b (Pi.single (Fin.natAdd 1 i) 1))
          ((w j / massShellTimeCoord m w) • b (Pi.single 0 1) +
            b (Pi.single (Fin.natAdd 1 j) 1)) := by
  set v0 := massShellTimeCoord m w with hv0_def
  have hv0_ne : v0 ≠ 0 := (massShellTimeCoord_pos hm w).ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hnorm_sq := hv0_def ▸ sum_sq_eq_massShellTimeCoord_sq_sub m w
  let e0 := b (Pi.single 0 1)
  let ei : Fin n → TangentSpace I u.1 := fun i ↦ b (Pi.single (Fin.natAdd 1 i) 1)
  let V := b (prependCoord v0 w)
  have hV_exp : V = v0 • e0 + ∑ i : Fin n, w i • ei i := massShellCoordVec_eq b v0 w
  have hlhs :
      (∑ k : Fin n,
        B (frameBasisVec u (Fin.natAdd 1 k)) (frameBasisVec u (Fin.natAdd 1 k))) =
      -B e0 e0 + (∑ i : Fin n, B (ei i) (ei i)) + (1 / m ^ 2) * B V V := by
    have hexp : ∀ y : TangentSpace I u.1,
        y = ∑ I₀ : Fin (1 + n), b.symm y I₀ • b (Pi.single I₀ 1) := fun y ↦ by
      calc y = b (b.symm y) := (b.apply_symm_apply y).symm
        _ = b (∑ I₀, b.symm y I₀ • Pi.single I₀ 1) := by
            congr 1; ext I₀; simp [Finset.sum_apply, Pi.single_apply]
        _ = _ := by rw [map_sum]; refine Finset.sum_congr rfl fun I₀ _ ↦ map_smul b _ _
    have hk_term : ∀ k : Fin n,
        B (frameBasisVec u (Fin.natAdd 1 k)) (frameBasisVec u (Fin.natAdd 1 k)) =
          ∑ I₀ : Fin (1 + n), ∑ J₀ : Fin (1 + n),
            (b.symm (frameBasisVec u (Fin.natAdd 1 k)) I₀ *
              b.symm (frameBasisVec u (Fin.natAdd 1 k)) J₀) *
              B (b (Pi.single I₀ 1)) (b (Pi.single J₀ 1)) := by
      intro k
      conv_lhs => rw [hexp (frameBasisVec u (Fin.natAdd 1 k))]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I₀ _ ↦ Finset.sum_congr rfl fun J₀ _ ↦ by ring
    simp_rw [hk_term]
    rw [Finset.sum_comm]
    have hstep1 :
        (∑ I₀ : Fin (1 + n), ∑ x : Fin n, ∑ J₀ : Fin (1 + n),
          b.symm (frameBasisVec u (Fin.natAdd 1 x)) I₀ *
            b.symm (frameBasisVec u (Fin.natAdd 1 x)) J₀ *
            B (b (Pi.single I₀ 1)) (b (Pi.single J₀ 1))) =
        ∑ I₀ : Fin (1 + n), ∑ J₀ : Fin (1 + n),
          (minkowskiMetricMatrix n I₀ J₀ +
            (prependCoord v0 w I₀ * prependCoord v0 w J₀) / m ^ 2) *
            B (b (Pi.single I₀ 1)) (b (Pi.single J₀ 1)) := by
      refine Finset.sum_congr rfl fun I₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J₀ _ ↦ ?_
      rw [← Finset.sum_mul, sum_spatial_frame_coords_eq u hb hm w hu_vel I₀ J₀, ← hv0_def]
    rw [hstep1]
    have hBVV : B V V =
        ∑ I₀ : Fin (1 + n), ∑ J₀ : Fin (1 + n),
          (prependCoord v0 w I₀ * prependCoord v0 w J₀) *
            B (b (Pi.single I₀ 1)) (b (Pi.single J₀ 1)) := by
      have hVp : V = ∑ I₀ : Fin (1 + n), prependCoord v0 w I₀ • b (Pi.single I₀ 1) := by
        dsimp only [V]
        have hp : prependCoord v0 w =
            ∑ I₀ : Fin (1 + n), prependCoord v0 w I₀ • Pi.single I₀ 1 := by
          ext I₀; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hp, map_sum]
        refine Finset.sum_congr rfl fun I₀ _ ↦ map_smul b _ _
      conv_lhs => rw [hVp]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I₀ _ ↦ Finset.sum_congr rfl fun J₀ _ ↦ by ring
    have hdiag :
        (∑ I₀ : Fin (1 + n), ∑ J₀ : Fin (1 + n),
          minkowskiMetricMatrix n I₀ J₀ * B (b (Pi.single I₀ 1)) (b (Pi.single J₀ 1))) =
        -B e0 e0 + ∑ i : Fin n, B (ei i) (ei i) := by
      have hrow : ∀ I₀ : Fin (1 + n),
          (∑ J₀ : Fin (1 + n),
            minkowskiMetricMatrix n I₀ J₀ * B (b (Pi.single I₀ 1)) (b (Pi.single J₀ 1))) =
          minkowskiSign n I₀ * B (b (Pi.single I₀ 1)) (b (Pi.single I₀ 1)) := fun I₀ ↦ by
        rw [Finset.sum_eq_single I₀]
        · simp [minkowskiMetricMatrix_def]
        · intro J₀ _ hJ; simp [minkowskiMetricMatrix_def, Ne.symm hJ]
        · intro h; exact absurd (Finset.mem_univ I₀) h
      simp_rw [hrow]; rw [sum_fin_one_add]; simp [minkowskiSign_zero, minkowskiSign_natAdd, e0, ei]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hdiag, hBVV, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun I₀ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J₀ _ ↦ by ring
  have hrhs :
      (∑ i : Fin n, ∑ j : Fin n,
        massShellInvMetric m w i j *
          B ((w i / v0) • e0 + ei i) ((w j / v0) • e0 + ei j)) =
      -B e0 e0 + (∑ i : Fin n, B (ei i) (ei i)) + (1 / m ^ 2) * B V V := by
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n,
          massShellInvMetric m w i j * B ((w i / v0) • e0 + ei i) ((w j / v0) • e0 + ei j)) =
        B ((w i / v0) • e0 + ei i) (ei i + (w i / m ^ 2) • V) := by
      intro i
      have hvec := sum_invMetric_smul_coordTangent b hm w i
      dsimp only [e0, ei, V, v0]
      simp_rw [← smul_eq_mul, ← map_smul (B ((w i / massShellTimeCoord m w) • b (Pi.single 0 1) +
        b (Pi.single (Fin.natAdd 1 i) 1)))]
      rw [← map_sum, hvec]
    simp_rw [hinner]
    have hexp_i : ∀ i : Fin n,
        B ((w i / v0) • e0 + ei i) (ei i + (w i / m ^ 2) • V) =
          (w i / v0) * B e0 (ei i) + ((w i) ^ 2 / (v0 * m ^ 2)) * B e0 V +
            B (ei i) (ei i) + (w i / m ^ 2) * B (ei i) V := fun i ↦ by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    simp_rw [hexp_i, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsum_wi_ei : (∑ i : Fin n, w i • ei i) = V - v0 • e0 := by rw [hV_exp]; abel
    have hBe0_sum : (∑ i : Fin n, (w i / v0) * B e0 (ei i)) =
        v0⁻¹ * (B e0 V - v0 * B e0 e0) := by
      have h1 : (∑ i : Fin n, (w i / v0) * B e0 (ei i)) =
          v0⁻¹ * B e0 (∑ i : Fin n, w i • ei i) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; ring
      rw [h1, hsum_wi_ei, map_sub, map_smul, smul_eq_mul]
    have hBei_V : (∑ i : Fin n, (w i / m ^ 2) * B (ei i) V) =
        (m ^ 2)⁻¹ * (B V V - v0 * B e0 V) := by
      have h1 : (∑ i : Fin n, (w i / m ^ 2) * B (ei i) V) =
          (m ^ 2)⁻¹ * B (∑ i : Fin n, w i • ei i) V := by
        rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      rw [h1, hsum_wi_ei, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hBe0_sum, hBei_V, ← Finset.sum_div, hnorm_sq]
    field_simp [hv0_ne, hm_ne]; ring
  exact hlhs.trans hrhs.symm

/-- **Coordinate representation of `‖grad_{ℍ_x} f‖²`**:
`massShellFiberGradNormSq m f u = ∑_{i,j=1}^n A^{ij}(w) ∂_{w_i} f̃(w) ∂_{w_j} f̃(w)`. -/
theorem massShellFiberGradNormSq_coord_eq
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o)
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1}
    (hb : IsOrthochronousFrame τ_or n u.1 b)
    {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ)
    (hu_vel : m • frameBasisVec u 0 = (massShellCoordHomeomorph hg hb hm w).1)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_diff : DifferentiableAt ℝ (fun z : E ↦ f ⟨u.1, z⟩)
      ((massShellCoordHomeomorph hg hb hm w).1 : E)) :
    let f_coord : (Fin n → ℝ) → ℝ :=
      fun w' ↦ f ⟨u.1, (massShellCoordHomeomorph hg hb hm w').1⟩
    massShellFiberGradNormSq m f u =
      ∑ i : Fin n, ∑ j : Fin n,
        massShellInvMetric m w i j *
          fderiv ℝ f_coord w (Pi.single i 1) * fderiv ℝ f_coord w (Pi.single j 1) := by
  intro f_coord
  let bE : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := b.toLinearMap
  let F : E → ℝ := fun z ↦ f ⟨u.1, z⟩
  let V_w : E := bE (prependCoord (massShellTimeCoord m w) w)
  let D1 : E →L[ℝ] ℝ := fderiv ℝ F V_w
  let d1 : TangentSpace I u.1 →ₗ[ℝ] ℝ := D1.toLinearMap
  let B : TangentSpace I u.1 →ₗ[ℝ] TangentSpace I u.1 →ₗ[ℝ] ℝ :=
    { toFun y₁ := (d1 y₁) • d1
      map_add' y₁ y₂ := by ext z; simp [map_add, add_mul]
      map_smul' r y₁ := by ext z; simp [map_smul, mul_assoc] }
  have hdf_coord : ∀ i : Fin n,
      fderiv ℝ f_coord w (Pi.single i 1) =
        d1 ((w i / massShellTimeCoord m w) • b (Pi.single 0 1) +
          b (Pi.single (Fin.natAdd 1 i) 1)) := by
    intro i
    have hf_diff' : DifferentiableAt ℝ F V_w := hf_diff
    have hcomp := hf_diff'.hasFDerivAt.comp w (hasFDerivAt_massShellCoordVec b hm w)
    change fderiv ℝ (F ∘ fun w' ↦ bE (prependCoord (massShellTimeCoord m w') w')) w
      (Pi.single i 1) = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      fderiv_massShellTimeCoord_single hm]
    change D1 ((w i / massShellTimeCoord m w) • bE (Pi.single 0 1) +
      ∑ k : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) k • bE (Pi.single (Fin.natAdd 1 k) 1)) = _
    have hsi : (∑ k : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) k •
        bE (Pi.single (Fin.natAdd 1 k) 1)) = bE (Pi.single (Fin.natAdd 1 i) 1) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsi]; rfl
  have hmain := sum_frame_bilin_eq_invMetric_coord u hb hm w hu_vel B
  dsimp only [massShellFiberGradNormSq]
  change (∑ k : Fin n,
      (fderiv ℝ F (m • frameBasisVec u 0) (frameBasisVec u (Fin.natAdd 1 k))) ^ 2) = _
  have hu_Vw : (m • frameBasisVec u 0 : E) = V_w := hu_vel
  rw [hu_Vw]
  have hlhs_B :
      (∑ k : Fin n, (D1 (frameBasisVec u (Fin.natAdd 1 k))) ^ 2) =
        ∑ k : Fin n, B (frameBasisVec u (Fin.natAdd 1 k)) (frameBasisVec u (Fin.natAdd 1 k)) :=
    Finset.sum_congr rfl fun k _ ↦ by change (d1 _) ^ 2 = d1 _ * d1 _; ring
  rw [hlhs_B, hmain]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hdf_coord i, hdf_coord j]
  change massShellInvMetric m w i j * (d1 _ * d1 _) = _
  ring

/-- **Frame-invariance of `massShellFiberGradNormSq`** for restricted frames sharing
`m • u₁(e_0) = m • u₂(e_0)`. -/
theorem massShellFiberGradNormSq_eq_of_vel
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m : ℝ} (hm : 0 < m)
    (u₁ u₂ : RestrictedFrameBundle hg τ_or o)
    (hbase : u₁.1 = u₂.1)
    (hvel : hbase ▸ (m • frameBasisVec u₁ 0) = m • frameBasisVec u₂ 0)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_diff : DifferentiableAt ℝ (fun z : E ↦ f ⟨u₂.1, z⟩) (m • frameBasisVec u₂ 0)) :
    massShellFiberGradNormSq m f u₁ = massShellFiberGradNormSq m f u₂ := by
  rcases u₁ with ⟨x₁, f₁⟩; rcases u₂ with ⟨x₂, f₂⟩
  dsimp only at hbase; subst hbase; dsimp only at hvel hf_diff
  let b := f₂.1
  have hb : IsOrthochronousFrame τ_or n x₁ b := f₂.isOrthochronousFrame
  have hw : (massShellCoordHomeomorph hg hb hm 0).1 = m • frameBasisVec ⟨x₁, f₂⟩ 0 := by
    rw [massShellCoordHomeomorph_apply_coe]
    have hm0 : massShellTimeCoord m (0 : Fin n → ℝ) = m := by
      simp [massShellTimeCoord_def, Real.sqrt_sq hm.le]
    have hp0 : prependCoord m (0 : Fin n → ℝ) = m • Pi.single 0 1 := by
      ext ⟨_ | i, _⟩ <;> simp [prependCoord_apply]
    rw [hm0, hp0, map_smul]; rfl
  have hf_diff' : DifferentiableAt ℝ (fun z : E ↦ f ⟨x₁, z⟩)
      ((massShellCoordHomeomorph hg hb hm 0).1 : E) := hw.symm ▸ hf_diff
  rw [massShellFiberGradNormSq_coord_eq ⟨x₁, f₁⟩ hb hm 0 (hvel.trans hw.symm) f hf_diff',
    massShellFiberGradNormSq_coord_eq ⟨x₁, f₂⟩ hb hm 0 hw.symm f hf_diff']

/-- **Coordinate Laplace–Beltrami formula for `massShellVerticalLaplacian`**:
`massShellVerticalLaplacian m f u =
  ∑_{i,j} A^{ij}(w) ∂_{w_i} ∂_{w_j} f_coord(w) + (n / m²) ∑_j w_j ∂_{w_j} f_coord(w)`. -/
theorem massShellVerticalLaplacian_coord_eq
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o)
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1}
    (hb : IsOrthochronousFrame τ_or n u.1 b)
    {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ)
    (hu_vel : m • frameBasisVec u 0 = (massShellCoordHomeomorph hg hb hm w).1)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_c2 : ContDiffAt ℝ 2 (fun z : E ↦ f ⟨u.1, z⟩)
      ((massShellCoordHomeomorph hg hb hm w).1 : E)) :
    let f_coord : (Fin n → ℝ) → ℝ :=
      fun w' ↦ f ⟨u.1, (massShellCoordHomeomorph hg hb hm w').1⟩
    massShellVerticalLaplacian m f u =
      (∑ i : Fin n, ∑ j : Fin n,
        massShellInvMetric m w i j *
          fderiv ℝ (fun w' : Fin n → ℝ ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w (Pi.single i 1)) +
        ((n : ℝ) / m ^ 2) * ∑ j : Fin n, w j * fderiv ℝ f_coord w (Pi.single j 1) := by
  intro f_coord
  let bE : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := b.toLinearMap
  let uE : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := u.2.1.toLinearMap
  let F : E → ℝ := fun z ↦ f ⟨u.1, z⟩
  let V_map : (Fin n → ℝ) → E := fun w' ↦ bE (prependCoord (massShellTimeCoord m w') w')
  let D1 : E →L[ℝ] ℝ := fderiv ℝ F (V_map w)
  let D2 : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ F) (V_map w)
  let d2_1 : TangentSpace I u.1 →ₗ[ℝ] E →L[ℝ] ℝ := D2.toLinearMap
  set v0 := massShellTimeCoord m w with hv0_def
  have hv0_ne : v0 ≠ 0 := (massShellTimeCoord_pos hm w).ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hnorm_sq := hv0_def ▸ sum_sq_eq_massShellTimeCoord_sq_sub m w
  have hf_c2' : ContDiffAt ℝ 2 F (V_map w) := hf_c2
  have hF_d1_diff : DifferentiableAt ℝ (fderiv ℝ F) (V_map w) :=
    (hf_c2'.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  obtain ⟨U_F, hUF_mem, _, hUF_ft⟩ := hf_c2' 1 (by decide)
  rw [insert_eq_of_mem (mem_univ (V_map w)), nhdsWithin_univ] at hUF_mem
  have hUF_diff := hUF_ft.differentiableOn one_ne_zero
  have hV_cont : Continuous V_map := (contDiff_massShellCoordVec b hm).continuous
  have hdf_ev : ∀ j : Fin n,
      (fun w' : Fin n → ℝ ↦ fderiv ℝ f_coord w' (Pi.single j 1)) =ᶠ[𝓝 w]
        fun w' ↦ fderiv ℝ F (V_map w')
          ((w' j / massShellTimeCoord m w') • bE (Pi.single 0 1) +
            bE (Pi.single (Fin.natAdd 1 j) 1)) := by
    intro j
    filter_upwards [hV_cont.continuousAt.eventually (eventually_mem_nhds_iff.mpr hUF_mem)]
      with w' hw'
    have hcomp := (hUF_diff.differentiableAt hw').hasFDerivAt.comp w'
      (hasFDerivAt_massShellCoordVec b hm w')
    change fderiv ℝ (F ∘ V_map) w' (Pi.single j 1) = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      fderiv_massShellTimeCoord_single hm]
    have hsi : (∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k •
        bE (Pi.single (Fin.natAdd 1 k) 1)) = bE (Pi.single (Fin.natAdd 1 j) 1) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    change fderiv ℝ F (V_map w')
      ((w' j / massShellTimeCoord m w') • bE (Pi.single 0 1) +
        ∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k •
          bE (Pi.single (Fin.natAdd 1 k) 1)) = _
    rw [hsi]
  have hdf_at : ∀ j : Fin n,
      fderiv ℝ f_coord w (Pi.single j 1) =
        (w j / v0) * D1 (bE (Pi.single 0 1)) + D1 (bE (Pi.single (Fin.natAdd 1 j) 1)) := fun j ↦ by
    have h0 := (hdf_ev j).self_of_nhds
    dsimp only at h0
    rw [h0]; simp [D1, ← hv0_def, map_add, map_smul, smul_eq_mul]
  have hd2f_at : ∀ i j : Fin n,
      fderiv ℝ (fun w' : Fin n → ℝ ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w (Pi.single i 1) =
        D2 ((w i / v0) • bE (Pi.single 0 1) + bE (Pi.single (Fin.natAdd 1 i) 1))
          ((w j / v0) • bE (Pi.single 0 1) + bE (Pi.single (Fin.natAdd 1 j) 1)) +
          (((if j = i then (1 : ℝ) else 0) * v0 - w j * (w i / v0)) / v0 ^ 2) *
            D1 (bE (Pi.single 0 1)) := by
    intro i j
    rw [(hdf_ev j).fderiv_eq]
    have hV_fd : HasFDerivAt V_map
        ((fderiv ℝ (massShellTimeCoord m) w).smulRight (bE (Pi.single 0 1)) +
          ∑ k : Fin n,
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).smulRight
              (bE (Pi.single (Fin.natAdd 1 k) 1))) w :=
      hasFDerivAt_massShellCoordVec b hm w
    have h1 := hF_d1_diff.hasFDerivAt.comp w hV_fd
    let pj_clm := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
    have hv0_fd := (hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt
    have hinv_fd : HasFDerivAt (fun w' : Fin n → ℝ ↦ (massShellTimeCoord m w')⁻¹)
        ((-(v0 ^ 2)⁻¹) • fderiv ℝ (massShellTimeCoord m) w) w :=
      (hasDerivAt_inv hv0_ne).comp_hasFDerivAt w hv0_fd
    have hquot : HasFDerivAt (fun w' : Fin n → ℝ ↦ w' j / massShellTimeCoord m w')
        ((v0 ^ 2)⁻¹ • (v0 • pj_clm - w j • fderiv ℝ (massShellTimeCoord m) w)) w := by
      refine (((pj_clm.hasFDerivAt (x := w)).mul hinv_fd).congr_of_eventuallyEq
        (Eventually.of_forall fun w' ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
      ext u
      simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, pj_clm,
        ContinuousLinearMap.proj_apply, ← hv0_def]
      field_simp [hv0_ne]; ring
    have h2 : HasFDerivAt
        (fun w' : Fin n → ℝ ↦
          (w' j / massShellTimeCoord m w') • bE (Pi.single 0 1) +
            bE (Pi.single (Fin.natAdd 1 j) 1))
        (((v0 ^ 2)⁻¹ • (v0 • pj_clm - w j • fderiv ℝ (massShellTimeCoord m) w)).smulRight
          (bE (Pi.single 0 1))) w :=
      ((hquot.smul_const (bE (Pi.single 0 1))).add_const
        (bE (Pi.single (Fin.natAdd 1 j) 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hprod : HasFDerivAt
        (fun w' : Fin n → ℝ ↦ fderiv ℝ F (V_map w')
          ((w' j / massShellTimeCoord m w') • bE (Pi.single 0 1) +
            bE (Pi.single (Fin.natAdd 1 j) 1))) _ w :=
      (h1.clm_apply h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hprod.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, sub_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.proj_apply, pj_clm,
      fderiv_massShellTimeCoord_single hm, ← hv0_def, map_smul, smul_eq_mul]
    have hsi :
        (∑ k : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) k •
          bE (Pi.single (Fin.natAdd 1 k) 1)) =
          bE (Pi.single (Fin.natAdd 1 i) 1) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hpji : (Pi.single i (1 : ℝ) : Fin n → ℝ) j = if j = i then 1 else 0 := by
      simp [Pi.single_apply]
    rw [hsi, hpji]; dsimp only [Function.comp_apply, D1, D2]; ring
  have hframe_second : ∀ k : Fin n,
      fderiv ℝ (fun z' : E ↦ fderiv ℝ F z' (uE (Pi.single (Fin.natAdd 1 k) 1)))
        (m • uE (Pi.single 0 1)) (uE (Pi.single (Fin.natAdd 1 k) 1)) =
      D2 (uE (Pi.single (Fin.natAdd 1 k) 1)) (uE (Pi.single (Fin.natAdd 1 k) 1)) := by
    intro k
    have hu_Vw : m • uE (Pi.single 0 1) = V_map w := hu_vel
    rw [hu_Vw]
    let eval_k : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (uE (Pi.single (Fin.natAdd 1 k) 1))
    have hc := eval_k.hasFDerivAt.comp (V_map w) hF_d1_diff.hasFDerivAt
    change fderiv ℝ (eval_k ∘ fderiv ℝ F) (V_map w) (uE (Pi.single (Fin.natAdd 1 k) 1)) = _
    rw [hc.fderiv]; rfl
  let B_D2 : TangentSpace I u.1 →ₗ[ℝ] TangentSpace I u.1 →ₗ[ℝ] ℝ :=
    { toFun y₁ := (d2_1 y₁).toLinearMap
      map_add' y₁ y₂ := by ext z; rw [map_add]; rfl
      map_smul' r y₁ := by ext z; rw [map_smul]; rfl }
  have hD2_match := sum_frame_bilin_eq_invMetric_coord u hb hm w hu_vel B_D2
  change (∑ k : Fin n, D2 (uE (Pi.single (Fin.natAdd 1 k) 1))
      (uE (Pi.single (Fin.natAdd 1 k) 1))) =
    ∑ i : Fin n, ∑ j : Fin n,
      massShellInvMetric m w i j *
        D2 ((w i / v0) • bE (Pi.single 0 1) + bE (Pi.single (Fin.natAdd 1 i) 1))
          ((w j / v0) • bE (Pi.single 0 1) + bE (Pi.single (Fin.natAdd 1 j) 1)) at hD2_match
  rw [massShellVerticalLaplacian_def]
  change (∑ k : Fin n, fderiv ℝ (fun z' : E ↦ fderiv ℝ F z' (uE (Pi.single (Fin.natAdd 1 k) 1)))
      (m • uE (Pi.single 0 1)) (uE (Pi.single (Fin.natAdd 1 k) 1))) +
      ((n : ℝ) / m ^ 2) * fderiv ℝ F (m • uE (Pi.single 0 1)) (m • uE (Pi.single 0 1)) = _
  simp_rw [hframe_second, hd2f_at, hdf_at]
  have hu_Vw : m • uE (Pi.single 0 1) = V_map w := hu_vel
  rw [hD2_match, hu_Vw]
  have hD1_V : fderiv ℝ F (V_map w) (V_map w) =
      v0 * D1 (bE (Pi.single 0 1)) +
        ∑ j : Fin n, w j * D1 (bE (Pi.single (Fin.natAdd 1 j) 1)) := by
    have hV_exp : V_map w =
        v0 • bE (Pi.single 0 1) + ∑ j : Fin n, w j • bE (Pi.single (Fin.natAdd 1 j) 1) :=
      massShellCoordVec_eq b v0 w
    change D1 (V_map w) = _
    rw [hV_exp, map_add, map_smul, map_sum, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hD1_V]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [add_assoc]; congr 1
  have hfirst_order :
      (∑ x : Fin n, ∑ x_1 : Fin n,
        massShellInvMetric m w x x_1 *
          (((if x_1 = x then (1 : ℝ) else 0) * v0 - w x_1 * (w x / v0)) / v0 ^ 2 *
            D1 (bE (Pi.single 0 1)))) =
      (((n : ℝ) - 1 + v0 ^ 2 / m ^ 2) / v0 - (v0 ^ 2 - m ^ 2) / (m ^ 2 * v0)) *
        D1 (bE (Pi.single 0 1)) := by
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n,
          massShellInvMetric m w i j *
            (((if j = i then (1 : ℝ) else 0) * v0 - w j * (w i / v0)) / v0 ^ 2)) =
        1 / v0 := by
      intro i
      have hsplit : ∀ j : Fin n,
          massShellInvMetric m w i j *
            (((if j = i then (1 : ℝ) else 0) * v0 - w j * (w i / v0)) / v0 ^ 2) =
          (if j = i then (1 + (w i) ^ 2 / m ^ 2) / v0 - (w i) ^ 2 / v0 ^ 3 else 0) -
            ((w i) ^ 2 / (m ^ 2 * v0 ^ 3)) * (w j) ^ 2 := by
        intro j; dsimp only [massShellInvMetric]
        by_cases hji : j = i
        · subst hji; simp only [ite_true]; field_simp [hv0_ne, hm_ne]; ring
        · simp only [hji, Ne.symm hji, ite_false]; field_simp [hv0_ne, hm_ne]; ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm_sq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      field_simp [hv0_ne, hm_ne]; ring
    have hpull :
        (∑ i : Fin n, ∑ j : Fin n,
          massShellInvMetric m w i j *
            (((if j = i then (1 : ℝ) else 0) * v0 - w j * (w i / v0)) / v0 ^ 2 *
              D1 (bE (Pi.single 0 1)))) =
        (∑ i : Fin n, ∑ j : Fin n,
          massShellInvMetric m w i j *
            (((if j = i then (1 : ℝ) else 0) * v0 - w j * (w i / v0)) / v0 ^ 2)) *
          D1 (bE (Pi.single 0 1)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull]; congr 1
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hv0_ne, hm_ne]; ring
  have hdrift :
      ((n : ℝ) / m ^ 2) *
        ((∑ j : Fin n, w j * (w j / v0 * D1 (bE (Pi.single 0 1)))) +
          ∑ j : Fin n, w j * D1 (bE (Pi.single (Fin.natAdd 1 j) 1))) =
      ((n : ℝ) * (v0 ^ 2 - m ^ 2) / (m ^ 2 * v0)) * D1 (bE (Pi.single 0 1)) +
        ((n : ℝ) / m ^ 2) * ∑ j : Fin n, w j * D1 (bE (Pi.single (Fin.natAdd 1 j) 1)) := by
    have h1 : (∑ j : Fin n, w j * (w j / v0 * D1 (bE (Pi.single 0 1)))) =
        ((∑ j : Fin n, (w j) ^ 2) / v0) * D1 (bE (Pi.single 0 1)) := by
      rw [Finset.sum_div, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hnorm_sq]; ring
  rw [hfirst_order, hdrift]; field_simp [hv0_ne, hm_ne]; ring

/-- **Frame-invariance of `massShellVerticalLaplacian`** for restricted frames sharing
`m • u₁(e_0) = m • u₂(e_0)`. -/
theorem massShellVerticalLaplacian_eq_of_vel
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {m : ℝ} (hm : 0 < m)
    (u₁ u₂ : RestrictedFrameBundle hg τ_or o)
    (hbase : u₁.1 = u₂.1)
    (hvel : hbase ▸ (m • frameBasisVec u₁ 0) = m • frameBasisVec u₂ 0)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_c2 : ContDiffAt ℝ 2 (fun z : E ↦ f ⟨u₂.1, z⟩) (m • frameBasisVec u₂ 0)) :
    massShellVerticalLaplacian m f u₁ = massShellVerticalLaplacian m f u₂ := by
  rcases u₁ with ⟨x₁, f₁⟩; rcases u₂ with ⟨x₂, f₂⟩
  dsimp only at hbase; subst hbase; dsimp only at hvel hf_c2
  let b := f₂.1
  have hb : IsOrthochronousFrame τ_or n x₁ b := f₂.isOrthochronousFrame
  have hw : (massShellCoordHomeomorph hg hb hm 0).1 = m • frameBasisVec ⟨x₁, f₂⟩ 0 := by
    rw [massShellCoordHomeomorph_apply_coe]
    have hm0 : massShellTimeCoord m (0 : Fin n → ℝ) = m := by
      simp [massShellTimeCoord_def, Real.sqrt_sq hm.le]
    have hp0 : prependCoord m (0 : Fin n → ℝ) = m • Pi.single 0 1 := by
      ext ⟨_ | i, _⟩ <;> simp [prependCoord_apply]
    rw [hm0, hp0, map_smul]; rfl
  have hf_c2' : ContDiffAt ℝ 2 (fun z : E ↦ f ⟨x₁, z⟩)
      ((massShellCoordHomeomorph hg hb hm 0).1 : E) := hw.symm ▸ hf_c2
  rw [massShellVerticalLaplacian_coord_eq ⟨x₁, f₁⟩ hb hm 0 (hvel.trans hw.symm) f hf_c2',
    massShellVerticalLaplacian_coord_eq ⟨x₁, f₂⟩ hb hm 0 hw.symm f hf_c2']

/-! ### 4. Divergence Identity, Green's Identity & Integration by Parts on `(U^m_x M, σ^m_x)` -/

theorem differentiableAt_massShellLaplacianFlux
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {x : M} {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x}
    (hb : IsOrthochronousFrame τ_or n x b) {m : ℝ} (hm : 0 < m)
    {f : TotalSpace E (TangentSpace I (M := M)) → ℝ}
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x, z⟩))
    (i : Fin n) (w : Fin n → ℝ) :
    DifferentiableAt ℝ
      (massShellLaplacianFlux m (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩) i)
      w := by
  let f_coord : (Fin n → ℝ) → ℝ := fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩
  have hfc_c2 : ContDiff ℝ 2 f_coord :=
    hf_c2.comp ((contDiff_massShellCoordVec b hm).of_le (by simp))
  have hrho_diff : DifferentiableAt ℝ (fun w' : Fin n → ℝ ↦ m / massShellTimeCoord m w') w := by
    have hinv : HasFDerivAt (fun w' : Fin n → ℝ ↦ (massShellTimeCoord m w')⁻¹)
        ((-(massShellTimeCoord m w ^ 2)⁻¹) • fderiv ℝ (massShellTimeCoord m) w) w :=
      (hasDerivAt_inv (massShellTimeCoord_pos hm w).ne').comp_hasFDerivAt w
        (hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt
    exact ((hinv.const_smul m).congr_of_eventuallyEq
      (Eventually.of_forall fun w' ↦ (div_eq_mul_inv m _).symm)).differentiableAt
  refine hrho_diff.mul (DifferentiableAt.fun_sum fun j _ ↦ ?_)
  have hA : DifferentiableAt ℝ (fun w' : Fin n → ℝ ↦ massShellInvMetric m w' i j) w :=
    (contDiff_massShellInvMetric m i j).contDiffAt.differentiableAt (by simp)
  have hdf : DifferentiableAt ℝ (fun w' : Fin n → ℝ ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w :=
    ((hfc_c2.contDiffAt.fderiv_right (m := 1) (by decide)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  exact hA.mul hdf

/-- **Exact divergence form of `massShellVerticalLaplacian`**:
`∑_{i=1}^n ∂_{w_i} W_i(f̃)(w) = (m / v⁰(w)) · (Δ^{\mathrm{ver}}_m f)(u)`. -/
theorem sum_fderiv_massShellLaplacianFlux_eq
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o)
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1}
    (hb : IsOrthochronousFrame τ_or n u.1 b)
    {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ)
    (hu_vel : m • frameBasisVec u 0 = (massShellCoordHomeomorph hg hb hm w).1)
    {f : TotalSpace E (TangentSpace I (M := M)) → ℝ}
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨u.1, z⟩)) :
    let f_coord : (Fin n → ℝ) → ℝ :=
      fun w' ↦ f ⟨u.1, (massShellCoordHomeomorph hg hb hm w').1⟩
    (∑ i : Fin n, fderiv ℝ (massShellLaplacianFlux m f_coord i) w (Pi.single i 1)) =
      (m / massShellTimeCoord m w) * massShellVerticalLaplacian m f u := by
  intro f_coord
  have hfc_c2 : ContDiff ℝ 2 f_coord :=
    hf_c2.comp ((contDiff_massShellCoordVec b hm).of_le (by simp))
  have hflux_eq : ∀ i : Fin n,
      massShellLaplacianFlux m f_coord i =
        fun w' ↦ ∑ j : Fin n,
          ((m / massShellTimeCoord m w') * massShellInvMetric m w' i j) *
            fderiv ℝ f_coord w' (Pi.single j 1) :=
    fun i ↦ funext fun w' ↦ by simp [massShellLaplacianFlux, Finset.mul_sum, mul_assoc]
  have hrho_diff : DifferentiableAt ℝ (fun w' : Fin n → ℝ ↦ m / massShellTimeCoord m w') w := by
    have hinv : HasFDerivAt (fun w' : Fin n → ℝ ↦ (massShellTimeCoord m w')⁻¹)
        ((-(massShellTimeCoord m w ^ 2)⁻¹) • fderiv ℝ (massShellTimeCoord m) w) w :=
      (hasDerivAt_inv (massShellTimeCoord_pos hm w).ne').comp_hasFDerivAt w
        (hasFDerivAt_massShellTimeCoord hm w).differentiableAt.hasFDerivAt
    exact ((hinv.const_smul m).congr_of_eventuallyEq
      (Eventually.of_forall fun w' ↦ (div_eq_mul_inv m _).symm)).differentiableAt
  have hterm : ∀ i : Fin n,
      fderiv ℝ (massShellLaplacianFlux m f_coord i) w (Pi.single i 1) =
        ∑ j : Fin n,
          (fderiv ℝ (fun w' ↦ (m / massShellTimeCoord m w') * massShellInvMetric m w' i j) w
              (Pi.single i 1) * fderiv ℝ f_coord w (Pi.single j 1) +
            (m / massShellTimeCoord m w) * massShellInvMetric m w i j *
              fderiv ℝ (fun w' ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w (Pi.single i 1)) := by
    intro i; rw [hflux_eq i]
    have h1 : ∀ j : Fin n, DifferentiableAt ℝ
        (fun w' : Fin n → ℝ ↦ (m / massShellTimeCoord m w') * massShellInvMetric m w' i j) w :=
      fun j ↦ hrho_diff.mul ((contDiff_massShellInvMetric m i j).contDiffAt.differentiableAt
        (by simp))
    have h2 : ∀ j : Fin n,
        DifferentiableAt ℝ (fun w' : Fin n → ℝ ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w :=
      fun j ↦ ((hfc_c2.contDiffAt.fderiv_right (m := 1) (by decide)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    have hsum_fd : HasFDerivAt
        (fun w' : Fin n → ℝ ↦ ∑ j : Fin n,
          ((m / massShellTimeCoord m w') * massShellInvMetric m w' i j) *
            fderiv ℝ f_coord w' (Pi.single j 1))
        (∑ j : Fin n,
          (((m / massShellTimeCoord m w) * massShellInvMetric m w i j) •
              fderiv ℝ (fun w' ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w +
            (fderiv ℝ f_coord w (Pi.single j 1)) •
              fderiv ℝ (fun w' ↦ (m / massShellTimeCoord m w') * massShellInvMetric m w' i j) w))
        w :=
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        ((h1 j).hasFDerivAt.mul (h2 j).hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
    rw [hsum_fd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hpart1 :
      (∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fun w' ↦ (m / massShellTimeCoord m w') * massShellInvMetric m w' i j) w
          (Pi.single i 1) * fderiv ℝ f_coord w (Pi.single j 1)) =
      (m / massShellTimeCoord m w) *
        (((n : ℝ) / m ^ 2) * ∑ j : Fin n, w j * fderiv ℝ f_coord w (Pi.single j 1)) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_fderiv_rho_mul_invMetric hm]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hpart2 :
      (∑ i : Fin n, ∑ j : Fin n,
        (m / massShellTimeCoord m w) * massShellInvMetric m w i j *
          fderiv ℝ (fun w' ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w (Pi.single i 1)) =
      (m / massShellTimeCoord m w) *
        ∑ i : Fin n, ∑ j : Fin n,
          massShellInvMetric m w i j *
            fderiv ℝ (fun w' ↦ fderiv ℝ f_coord w' (Pi.single j 1)) w (Pi.single i 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpart1, hpart2, massShellVerticalLaplacian_coord_eq u hb hm w hu_vel f hf_c2.contDiffAt]
  ring

/-- **Pointwise Green identity on `U^m_x M`**:
`∑_{i=1}^n ∂_{w_i} G_i(f̃, ψ̃)(w) =
  (m / v⁰(w)) · (ψ(u) (Δ^{\mathrm{ver}}_m f)(u) - f(u) (Δ^{\mathrm{ver}}_m ψ)(u))`. -/
theorem sum_fderiv_massShellGreenFlux_eq
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o)
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1}
    (hb : IsOrthochronousFrame τ_or n u.1 b)
    {m : ℝ} (hm : 0 < m) (w : Fin n → ℝ)
    (hu_vel : m • frameBasisVec u 0 = (massShellCoordHomeomorph hg hb hm w).1)
    {f ψ : TotalSpace E (TangentSpace I (M := M)) → ℝ}
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨u.1, z⟩))
    (hψ_c2 : ContDiff ℝ 2 (fun z : E ↦ ψ ⟨u.1, z⟩)) :
    let f_coord : (Fin n → ℝ) → ℝ :=
      fun w' ↦ f ⟨u.1, (massShellCoordHomeomorph hg hb hm w').1⟩
    let ψ_coord : (Fin n → ℝ) → ℝ :=
      fun w' ↦ ψ ⟨u.1, (massShellCoordHomeomorph hg hb hm w').1⟩
    (∑ i : Fin n, fderiv ℝ (massShellGreenFlux m f_coord ψ_coord i) w (Pi.single i 1)) =
      (m / massShellTimeCoord m w) *
        (ψ_coord w * massShellVerticalLaplacian m f u -
          f_coord w * massShellVerticalLaplacian m ψ u) := by
  intro f_coord ψ_coord
  let bE : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := b.toLinearMap
  have hV_diff : DifferentiableAt ℝ
      (fun w' : Fin n → ℝ ↦ bE (prependCoord (massShellTimeCoord m w') w')) w :=
    (hasFDerivAt_massShellCoordVec b hm w).differentiableAt
  have hfc_diff : DifferentiableAt ℝ f_coord w :=
    (hf_c2.contDiffAt.differentiableAt (by decide)).comp w hV_diff
  have hψc_diff : DifferentiableAt ℝ ψ_coord w :=
    (hψ_c2.contDiffAt.differentiableAt (by decide)).comp w hV_diff
  have hterm : ∀ i : Fin n,
      fderiv ℝ (massShellGreenFlux m f_coord ψ_coord i) w (Pi.single i 1) =
        (fderiv ℝ ψ_coord w (Pi.single i 1) * massShellLaplacianFlux m f_coord i w -
          fderiv ℝ f_coord w (Pi.single i 1) * massShellLaplacianFlux m ψ_coord i w) +
          (ψ_coord w * fderiv ℝ (massShellLaplacianFlux m f_coord i) w (Pi.single i 1) -
            f_coord w * fderiv ℝ (massShellLaplacianFlux m ψ_coord i) w (Pi.single i 1)) := by
    intro i
    have hWf : DifferentiableAt ℝ (massShellLaplacianFlux m f_coord i) w :=
      differentiableAt_massShellLaplacianFlux (hg := hg) hb hm hf_c2 i w
    have hWψ : DifferentiableAt ℝ (massShellLaplacianFlux m ψ_coord i) w :=
      differentiableAt_massShellLaplacianFlux (hg := hg) hb hm hψ_c2 i w
    have hfd : HasFDerivAt (massShellGreenFlux m f_coord ψ_coord i)
        ((ψ_coord w • fderiv ℝ (massShellLaplacianFlux m f_coord i) w +
            massShellLaplacianFlux m f_coord i w • fderiv ℝ ψ_coord w) -
          (f_coord w • fderiv ℝ (massShellLaplacianFlux m ψ_coord i) w +
            massShellLaplacianFlux m ψ_coord i w • fderiv ℝ f_coord w)) w :=
      ((hψc_diff.hasFDerivAt.mul hWf.hasFDerivAt).sub
        (hfc_diff.hasFDerivAt.mul hWψ.hasFDerivAt)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hfd.fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hgrad_cancel :
      (∑ i : Fin n, fderiv ℝ ψ_coord w (Pi.single i 1) * massShellLaplacianFlux m f_coord i w) -
        (∑ i : Fin n, fderiv ℝ f_coord w (Pi.single i 1) * massShellLaplacianFlux m ψ_coord i w) =
      0 := by
    simp only [massShellLaplacianFlux]
    have hswap :
        (∑ i : Fin n, fderiv ℝ ψ_coord w (Pi.single i 1) *
          ((m / massShellTimeCoord m w) *
            ∑ j : Fin n, massShellInvMetric m w i j * fderiv ℝ f_coord w (Pi.single j 1))) =
        ∑ j : Fin n, fderiv ℝ f_coord w (Pi.single j 1) *
          ((m / massShellTimeCoord m w) *
            ∑ i : Fin n, massShellInvMetric m w j i * fderiv ℝ ψ_coord w (Pi.single i 1)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [massShellInvMetric_symm m w i j]; ring
    rw [hswap, sub_self]
  rw [hgrad_cancel, zero_add,
    sum_fderiv_massShellLaplacianFlux_eq u hb hm w hu_vel hf_c2,
    sum_fderiv_massShellLaplacianFlux_eq u hb hm w hu_vel hψ_c2]
  ring

/-- **Vanishing fiber integral of the hyperbolic vertical Laplacian**
(`∫ Δ^{\mathrm{ver}}_m f dσ^m_x = 0`) under `L¹` integrability of the hyperbolic gradient flux and
its partial derivatives. -/
theorem integral_massShellVerticalLaplacian_eq_zero [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))} {m : ℝ} (hm : 0 < m) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x} (hb : IsOrthochronousFrame τ_or n x b)
    (u_of : MassShellFiber τ_or m x → RestrictedFrameBundle hg τ_or o)
    (hu_base : ∀ v : MassShellFiber τ_or m x, (u_of v).1 = x)
    (hu_vel : ∀ v : MassShellFiber τ_or m x, m • frameBasisVec (u_of v) 0 = v.1)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x, z⟩))
    (hW_int : ∀ i : Fin n, Integrable (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩) i) volume)
    (hdW_int : ∀ i : Fin n, Integrable (fun w : Fin n → ℝ ↦ fderiv ℝ (massShellLaplacianFlux m
      (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩) i) w (Pi.single i 1)) volume) :
    (∫ v : MassShellFiber τ_or m x,
      massShellVerticalLaplacian m f (u_of v) ∂(massShellHyperbolicMeasure hg τ_or hm x)) = 0 := by
  rw [integral_massShellHyperbolicMeasure_eq hg hb hm]
  let f_coord : (Fin n → ℝ) → ℝ := fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩
  have hpoint : ∀ w : Fin n → ℝ,
      (m / massShellTimeCoord m w) •
          massShellVerticalLaplacian m f (u_of (massShellCoordHomeomorph hg hb hm w)) =
        ∑ i : Fin n, fderiv ℝ (massShellLaplacianFlux m f_coord i) w (Pi.single i 1) := by
    intro w
    let v := massShellCoordHomeomorph hg hb hm w
    rcases h : u_of v with ⟨x', f_u⟩
    have hb_eq : x' = x := by rw [← hu_base v, h]
    subst hb_eq
    have hv_eq : m • frameBasisVec ⟨x', f_u⟩ 0 = v.1 := by rw [← h]; exact hu_vel v
    rw [smul_eq_mul, ← sum_fderiv_massShellLaplacianFlux_eq ⟨x', f_u⟩ hb hm w hv_eq hf_c2]
  simp_rw [hpoint]
  exact integral_sum_fderiv_single_eq_zero
    (fun i w ↦ differentiableAt_massShellLaplacianFlux (hg := hg) hb hm hf_c2 i w) hW_int hdW_int

/-- **Compact-support vanishing of `∫ (Δ^{\mathrm{ver}}_m f) dσ^m_x`**. -/
theorem integral_massShellVerticalLaplacian_eq_zero_of_hasCompactSupport
    [MeasurableSpace E] [BorelSpace E] {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))} {m : ℝ} (hm : 0 < m) {x : M}
    (u_of : MassShellFiber τ_or m x → RestrictedFrameBundle hg τ_or o)
    (hu_base : ∀ v : MassShellFiber τ_or m x, (u_of v).1 = x)
    (hu_vel : ∀ v : MassShellFiber τ_or m x, m • frameBasisVec (u_of v) 0 = v.1)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x, z⟩))
    (hf_supp : HasCompactSupport (fun v : MassShellFiber τ_or m x ↦ f ⟨x, v.1⟩)) :
    (∫ v : MassShellFiber τ_or m x,
      massShellVerticalLaplacian m f (u_of v) ∂(massShellHyperbolicMeasure hg τ_or hm x)) = 0 := by
  let b := canonicalOrthochronousFrame hg τ_or x
  have hb : IsOrthochronousFrame τ_or n x b := isOrthochronousFrame_canonical hg τ_or x
  let e := massShellCoordHomeomorph hg hb hm
  let f_coord : (Fin n → ℝ) → ℝ := fun w' ↦ f ⟨x, (e w').1⟩
  have hfc_supp : HasCompactSupport f_coord := hf_supp.comp_homeomorph e
  have hfc_c2 : ContDiff ℝ 2 f_coord :=
    hf_c2.comp ((contDiff_massShellCoordVec b hm).of_le (by simp))
  have hdf_supp : HasCompactSupport (fderiv ℝ f_coord) := hfc_supp.fderiv ℝ
  have hW_c1 : ∀ i : Fin n, ContDiff ℝ 1 (massShellLaplacianFlux m f_coord i) := fun i ↦
    (contDiff_const.div ((contDiff_massShellTimeCoord hm).of_le (by simp))
      fun w' ↦ (massShellTimeCoord_pos hm w').ne').mul
      (ContDiff.sum fun j _ ↦ ((contDiff_massShellInvMetric m i j).of_le (by simp)).mul
        ((hfc_c2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const))
  have hW_supp : ∀ i : Fin n, HasCompactSupport (massShellLaplacianFlux m f_coord i) := fun i ↦
    HasCompactSupport.intro hdf_supp.isCompact fun w hw ↦ by
      simp [massShellLaplacianFlux, image_eq_zero_of_notMem_tsupport hw]
  have hW_int : ∀ i : Fin n, Integrable (massShellLaplacianFlux m f_coord i) volume :=
    fun i ↦ (hW_c1 i).continuous.integrable_of_hasCompactSupport (hW_supp i)
  have hdW_int : ∀ i : Fin n, Integrable (fun w : Fin n → ℝ ↦
      fderiv ℝ (massShellLaplacianFlux m f_coord i) w (Pi.single i 1)) volume := fun i ↦
    (((hW_c1 i).fderiv_right (m := 0) (by decide)).clm_apply contDiff_const).continuous
      |>.integrable_of_hasCompactSupport
        (HasCompactSupport.intro ((hW_supp i).fderiv ℝ).isCompact fun w hw ↦ by
          simp [image_eq_zero_of_notMem_tsupport hw])
  exact integral_massShellVerticalLaplacian_eq_zero hm hb u_of hu_base hu_vel f hf_c2 hW_int hdW_int

/-- **Genuine Unweighted `L²(U^m_x M, σ^m_x)` Self-Adjointness of `massShellVerticalLaplacian`**:
`∫_{U^m_x M} (Δ^{\mathrm{ver}}_m f)(u_of v) ψ(x, v) dσ^m_x(v) =
  ∫_{U^m_x M} f(x, v) (Δ^{\mathrm{ver}}_m ψ)(u_of v) dσ^m_x(v)`
(with NO spurious `m²` factor). -/
theorem integral_massShellVerticalLaplacian_selfAdjoint [MeasurableSpace E] [BorelSpace E]
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))} {m : ℝ} (hm : 0 < m) {x : M}
    {b : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x} (hb : IsOrthochronousFrame τ_or n x b)
    (u_of : MassShellFiber τ_or m x → RestrictedFrameBundle hg τ_or o)
    (hu_base : ∀ v : MassShellFiber τ_or m x, (u_of v).1 = x)
    (hu_vel : ∀ v : MassShellFiber τ_or m x, m • frameBasisVec (u_of v) 0 = v.1)
    (f ψ : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_c2 : ContDiff ℝ 2 (fun z : E ↦ f ⟨x, z⟩))
    (hψ_c2 : ContDiff ℝ 2 (fun z : E ↦ ψ ⟨x, z⟩))
    (hG_int : ∀ i : Fin n, Integrable (massShellGreenFlux m
      (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩)
      (fun w' ↦ ψ ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩) i) volume)
    (hdG_int : ∀ i : Fin n, Integrable (fun w : Fin n → ℝ ↦ fderiv ℝ (massShellGreenFlux m
      (fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩)
      (fun w' ↦ ψ ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩) i) w (Pi.single i 1)) volume)
    (hint_lhs : Integrable (fun v : MassShellFiber τ_or m x ↦
      massShellVerticalLaplacian m f (u_of v) * ψ ⟨x, v.1⟩)
      (massShellHyperbolicMeasure hg τ_or hm x))
    (hint_rhs : Integrable (fun v : MassShellFiber τ_or m x ↦
      f ⟨x, v.1⟩ * massShellVerticalLaplacian m ψ (u_of v))
      (massShellHyperbolicMeasure hg τ_or hm x)) :
    (∫ v : MassShellFiber τ_or m x,
      massShellVerticalLaplacian m f (u_of v) * ψ ⟨x, v.1⟩
      ∂(massShellHyperbolicMeasure hg τ_or hm x)) =
    ∫ v : MassShellFiber τ_or m x,
      f ⟨x, v.1⟩ * massShellVerticalLaplacian m ψ (u_of v)
      ∂(massShellHyperbolicMeasure hg τ_or hm x) := by
  rw [← sub_eq_zero, ← integral_sub hint_lhs hint_rhs,
    integral_massShellHyperbolicMeasure_eq hg hb hm]
  let f_coord : (Fin n → ℝ) → ℝ := fun w' ↦ f ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩
  let ψ_coord : (Fin n → ℝ) → ℝ := fun w' ↦ ψ ⟨x, (massShellCoordHomeomorph hg hb hm w').1⟩
  have hpoint : ∀ w : Fin n → ℝ,
      (m / massShellTimeCoord m w) •
        (massShellVerticalLaplacian m f (u_of (massShellCoordHomeomorph hg hb hm w)) *
            ψ ⟨x, (massShellCoordHomeomorph hg hb hm w).1⟩ -
          f ⟨x, (massShellCoordHomeomorph hg hb hm w).1⟩ *
            massShellVerticalLaplacian m ψ (u_of (massShellCoordHomeomorph hg hb hm w))) =
      ∑ i : Fin n, fderiv ℝ (massShellGreenFlux m f_coord ψ_coord i) w (Pi.single i 1) := by
    intro w
    let v := massShellCoordHomeomorph hg hb hm w
    rcases h : u_of v with ⟨x', f_u⟩
    have hb_eq : x' = x := by rw [← hu_base v, h]
    subst hb_eq
    have hv_eq : m • frameBasisVec ⟨x', f_u⟩ 0 = v.1 := by rw [← h]; exact hu_vel v
    have hgreen := sum_fderiv_massShellGreenFlux_eq ⟨x', f_u⟩ hb hm w hv_eq hf_c2 hψ_c2
    dsimp only at hgreen; rw [smul_eq_mul]; linarith
  simp_rw [hpoint]
  have hG_diff : ∀ (i : Fin n) (w : Fin n → ℝ),
      DifferentiableAt ℝ (massShellGreenFlux m f_coord ψ_coord i) w := by
    intro i w
    let bE : (Fin (1 + n) → ℝ) →ₗ[ℝ] E := b.toLinearMap
    have hV_diff : DifferentiableAt ℝ
        (fun w' : Fin n → ℝ ↦ bE (prependCoord (massShellTimeCoord m w') w')) w :=
      (hasFDerivAt_massShellCoordVec b hm w).differentiableAt
    have hfc : DifferentiableAt ℝ f_coord w :=
      (hf_c2.contDiffAt.differentiableAt (by decide)).comp w hV_diff
    have hψc : DifferentiableAt ℝ ψ_coord w :=
      (hψ_c2.contDiffAt.differentiableAt (by decide)).comp w hV_diff
    exact (hψc.mul (differentiableAt_massShellLaplacianFlux (hg := hg) hb hm hf_c2 i w)).sub
      (hfc.mul (differentiableAt_massShellLaplacianFlux (hg := hg) hb hm hψ_c2 i w))
  exact integral_sum_fderiv_single_eq_zero hG_diff hG_int hdG_int

end ManifoldFiberCalculus

end CoordinateCalculus

end Papers.arxiv_2403_12270
