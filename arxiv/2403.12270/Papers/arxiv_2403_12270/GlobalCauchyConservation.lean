module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md and
   README.md#formalization-notes.
-/

public import Papers.arxiv_2403_12270.DeSitterBalanceLaws

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Global Cauchy Hypersurface Flux Conservation via Pseudo-Riemannian Divergence

This module establishes global Cauchy hypersurface particle-flux conservation (`main.tex:750,
764–798`) on general compact and non-compact smooth ADM / globally hyperbolic spacetimes
`(M₀ × ℝ, admSpacetimeMetric α hα β γ)` directly from the boundaryless pseudo-Riemannian divergence
theorem `integral_spacetimeDivergence_eq_zero` (`PaperLib.Geometry.PseudoRiemannian.VolumeDensity`)
and Theorem 13 (`div_particleCurrent_eq_zero`):

1. **`cauchyParticleFlux_eq_inv_mul_fiber_integral`**:
   `cauchyParticleFlux ... = m⁻¹ ∫_Σ ∫_{U^m_x M} g(n_x, v) f(x, v) dσ^m_x vol_Σ`.
2. **General weak Stokes / cutoff divergence identity (`spacetimeDivergence_smul_fun`,
   `integral_mvfderiv_eq_zero_of_div_eq_zero`)**:
   On any boundaryless smooth manifold `(X, g)`, for any `C¹` vector field `J` with `div_g J = 0`
   and any `C¹` compactly supported test function `φ : X → ℝ`,
   `∫ mvfderiv I φ x (J x) ∂g.volume = 0`.
3. **1D du Bois-Reymond constancy lemma (`eq_const_of_integral_deriv_mul_eq_zero`)**.
4. **General ADM spacetime metric, volume disintegration, and non-compact spatial exhaustion**:
   `admSpacetimeMetric`, `admSliceMetric`, `admUnitNormal`,
   `admSpacetimeMetric_integral_eq_of_compactSupport`, and
   `exists_smooth_proper_cutoff_exhaustion`.

The global ADM Cauchy flux conservation theorems (compact, spatially-compact, and general
non-compact cutoff exhaustion, plus the `DeSitterSpace n` instantiation) are derived from these
foundations in `Papers.arxiv_2403_12270.GlobalCauchyFluxTheorem`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix Papers.arxiv_2403_12270

namespace Papers.arxiv_2403_12270

/-! ### 1. Outer `m⁻¹` Identity & Weak Manifold Stokes Cutoff Identity -/

section WeakStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pulling `m⁻¹` outside the hypersurface integral connects `cauchyParticleFlux` directly to
`𝓝(Σ) := N(𝒮_Σ) = m⁻¹ ∫_{𝒮_Σ} f ω_m` (`main.tex:753, 796`). -/
theorem cauchyParticleFlux_eq_inv_mul_fiber_integral {n : ℕ}
    [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {m : ℝ} (hm : 0 < m)
    (f : TotalSpace E (TangentSpace I (M := M)) → ℝ)
    (hf_int : ∀ (x : M) (α : TangentSpace I x →ₗ[ℝ] ℝ),
      Integrable (fun w : MassShellFiber τ_or m x ↦ α w.1 * f ⟨x, w.1⟩)
        (massShellHyperbolicMeasure hg τ_or hm x))
    (μHyp : Measure M) (nHyp : ∀ x : M, TangentSpace I x) :
    cauchyParticleFlux g (hg := hg) (τ_or := τ_or) hm f hf_int μHyp nHyp =
      m⁻¹ * ∫ x : M,
        (∫ v : MassShellFiber τ_or m x, g x (nHyp x) v.1 * f ⟨x, v.1⟩
          ∂(massShellHyperbolicMeasure hg τ_or hm x)) ∂μHyp := by
  rw [cauchyParticleFlux_eq_fiber_integral, integral_const_mul]

/-- **Product rule for `spacetimeDivergence`**:
`div_g (φ • J)(x) = mvfderiv I φ x (J x) + φ x * (div_g J)(x)`. -/
theorem spacetimeDivergence_smul_fun
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} {J : (x : M) → TangentSpace I x} {x : M}
    (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) (hJ : MDiffAt (T% J) x) :
    spacetimeDivergence g (fun y ↦ φ y • J y) x =
      mvfderiv I φ x (J x) + φ x * spacetimeDivergence g J x := by
  have hleib := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hJ hφ
  have hconn : (g.leviCivitaConnection (fun y ↦ φ y • J y) x).toLinearMap =
      ((mvfderiv I φ x).toLinearMap).smulRight (J x) +
        φ x • (g.leviCivitaConnection J x).toLinearMap := by
    change (g.leviCivitaConnection (φ • J) x).toLinearMap = _
    ext v
    have hv := DFunLike.congr_fun hleib v
    simpa [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm] using hv
  rw [spacetimeDivergence_def, hconn, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

/-- **General boundaryless weak Stokes / cutoff divergence identity**:
On any boundaryless smooth manifold `(M, g)`, if `J` is `C¹` with `div_g J = 0` on `tsupport φ`
and `φ : M → ℝ` is `C¹` with compact support, then
`∫ x, mvfderiv I φ x (J x) ∂g.volume = 0`. -/
theorem integral_mvfderiv_eq_zero_of_div_eq_zero [I.Boundaryless] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ_sm : ContMDiff I 𝓘(ℝ) 1 φ) (hφ_supp : HasCompactSupport φ)
    {J : (x : M) → TangentSpace I x} (hJ_sm : ContMDiff I I.tangent 1 (T% J))
    (hdiv : ∀ x ∈ tsupport φ, spacetimeDivergence g J x = 0) :
    ∫ x : M, mvfderiv I φ x (J x) ∂g.volume = 0 := by
  let Y : (x : M) → TangentSpace I x := fun x ↦ φ x • J x
  have hY_sm : ContMDiff I I.tangent 1 (T% Y) := hφ_sm.smul_section hJ_sm
  have hY_supp : HasCompactSupport (β := E) Y := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun x hx ↦ ?_
    refine subset_tsupport φ fun h0 ↦ hx ?_
    change φ x • J x = 0
    rw [h0, zero_smul]
  have hzero := integral_spacetimeDivergence_eq_zero g hY_sm hY_supp
  have heq : (fun x : M ↦ spacetimeDivergence g Y x) = fun x : M ↦ mvfderiv I φ x (J x) := by
    ext x
    have hφ_md : MDifferentiableAt I 𝓘(ℝ) φ x := hφ_sm.mdifferentiable one_ne_zero x
    have hJ_md : MDiffAt (T% J) x := hJ_sm.mdifferentiable one_ne_zero x
    rw [spacetimeDivergence_smul_fun g hφ_md hJ_md]
    by_cases hx : x ∈ tsupport φ
    · rw [hdiv x hx, mul_zero, add_zero]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hφ0, zero_mul, add_zero]
  rw [← heq]
  exact hzero

end WeakStokes

/-! ### 2. One-Dimensional Du Bois-Reymond Constancy Lemma -/

section DuBoisReymond

/-- If `F : ℝ → ℝ` is continuous and `∫ t, deriv χ t * F t = 0` for every `C¹` compactly supported
test function `χ : ℝ → ℝ`, then `F` is constant. -/
theorem eq_const_of_integral_deriv_mul_eq_zero {F : ℝ → ℝ} (hF : Continuous F)
    (horth : ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      ∫ t : ℝ, deriv χ t * F t = 0) (t₁ t₂ : ℝ) :
    F t₂ = F t₁ := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this t₂ t₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hφ_cont : Continuous (φ : ℝ → ℝ) := φ.continuous
  have hφ_supp : HasCompactSupport (φ : ℝ → ℝ) := φ.hasCompactSupport
  have hφ_int_pos : 0 < ∫ x : ℝ, φ x :=
    hφ_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφ_supp
      (fun x ↦ φ.nonneg) (x := 0) (φ.pos_of_mem_ball (by simp [φ])).ne'
  let c : ℝ := ∫ x : ℝ, φ x
  let ψ : ℝ → ℝ := fun x ↦ c⁻¹ * φ x
  have hψ_cont : Continuous ψ := continuous_const.mul hφ_cont
  have hψ_sm : ContDiff ℝ 1 ψ := contDiff_const.mul (φ.contDiff (n := 1))
  have hψ_supp : HasCompactSupport ψ := hφ_supp.comp_left (mul_zero _)
  have hψ_int_one : ∫ x : ℝ, ψ x = 1 := by
    simp only [ψ, integral_const_mul, c, inv_mul_cancel₀ hφ_int_pos.ne']
  have hψ_zero : ∀ x : ℝ, |x| ≥ 2 → ψ x = 0 := by
    intro x hx
    have hx_nmem : x ∉ Metric.ball (0 : ℝ) φ.rOut := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
      simpa [φ] using hx
    have h0 : φ x = 0 := by
      by_contra hne
      have hmem : x ∈ Function.support (φ : ℝ → ℝ) := hne
      rw [φ.support_eq] at hmem
      exact hx_nmem hmem
    simp [ψ, h0]
  have hlim : ∀ t₀ : ℝ,
      Tendsto (fun δ : ℝ ↦ ∫ u : ℝ, ψ u * F (t₀ + δ * u)) (𝓝[>] 0) (𝓝 (F t₀)) := by
    intro t₀
    let B : ℝ := sSup ((fun s ↦ |F s|) '' Icc (t₀ - 2) (t₀ + 2))
    have hbound_le : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ u : ℝ,
        ‖ψ u * F (t₀ + δ * u)‖ ≤ |ψ u| * B := by
      intro δ hδ u
      by_cases hu : |u| < 2
      · have hmem : t₀ + δ * u ∈ Icc (t₀ - 2) (t₀ + 2) := by
          have habs : |δ * u| ≤ 2 := by
            rw [abs_mul, abs_of_pos hδ.1]
            nlinarith [hδ.2, hu, abs_nonneg u]
          exact ⟨by linarith [abs_le.mp habs], by linarith [abs_le.mp habs]⟩
        have hF_le : |F (t₀ + δ * u)| ≤ B :=
          le_csSup (isCompact_Icc.image (hF.abs)).bddAbove ⟨_, hmem, rfl⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left hF_le (abs_nonneg _)
      · have h0 : ψ u = 0 := hψ_zero u (le_of_not_gt hu)
        simp [h0]
    have hlim_int :
        Tendsto (fun δ : ℝ ↦ ∫ u : ℝ, ψ u * F (t₀ + δ * u)) (𝓝[>] 0)
          (𝓝 (∫ u : ℝ, ψ u * F t₀)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (F := fun δ u ↦ ψ u * F (t₀ + δ * u)) (fun u ↦ |ψ u| * B)
        (eventually_nhdsWithin_of_forall fun δ _ ↦
          (hψ_cont.mul (hF.comp (continuous_const.add
            (continuous_const.mul continuous_id)))).aestronglyMeasurable)
        ?_ ((hψ_cont.integrable_of_hasCompactSupport hψ_supp).norm.mul_const B) ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        exact Filter.Eventually.of_forall fun u ↦ hbound_le δ hδ u
      · filter_upwards with u
        have hct : Continuous (fun δ : ℝ ↦ ψ u * F (t₀ + δ * u)) :=
          continuous_const.mul (hF.comp (continuous_const.add
            (continuous_id.mul continuous_const)))
        have htend := (hct.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using htend
    simpa only [integral_mul_const, hψ_int_one, one_mul] using hlim_int
  have hdiff_zero : ∀ δ : ℝ, 0 < δ →
      (∫ u : ℝ, ψ u * F (t₂ + δ * u)) - (∫ u : ℝ, ψ u * F (t₁ + δ * u)) = 0 := by
    intro δ hδ
    let gδ : ℝ → ℝ := fun s ↦ δ⁻¹ * ψ ((s - t₂) / δ) - δ⁻¹ * ψ ((s - t₁) / δ)
    have hgδ_cont : Continuous gδ :=
      (continuous_const.mul (hψ_cont.comp ((continuous_id.sub continuous_const).div_const δ))).sub
        (continuous_const.mul (hψ_cont.comp ((continuous_id.sub continuous_const).div_const δ)))
    have hgδ_zero_left : ∀ s : ℝ, s ≤ t₁ - 2 * δ → gδ s = 0 := by
      intro s hs
      have h1 : |(s - t₁) / δ| ≥ 2 := by
        rw [abs_div, abs_of_pos hδ, ge_iff_le, le_div_iff₀ hδ]
        have : -(s - t₁) ≥ 2 * δ := by linarith
        linarith [neg_le_abs (s - t₁)]
      have h2 : |(s - t₂) / δ| ≥ 2 := by
        rw [abs_div, abs_of_pos hδ, ge_iff_le, le_div_iff₀ hδ]
        have : -(s - t₂) ≥ 2 * δ := by linarith
        linarith [neg_le_abs (s - t₂)]
      simp [gδ, hψ_zero _ h1, hψ_zero _ h2]
    have hgδ_zero_right : ∀ s : ℝ, t₂ + 2 * δ ≤ s → gδ s = 0 := by
      intro s hs
      have h1 : |(s - t₁) / δ| ≥ 2 := by
        rw [abs_div, abs_of_pos hδ, ge_iff_le, le_div_iff₀ hδ]
        linarith [le_abs_self (s - t₁)]
      have h2 : |(s - t₂) / δ| ≥ 2 := by
        rw [abs_div, abs_of_pos hδ, ge_iff_le, le_div_iff₀ hδ]
        linarith [le_abs_self (s - t₂)]
      simp [gδ, hψ_zero _ h1, hψ_zero _ h2]
    have hterm_supp (t₀ : ℝ) : HasCompactSupport (fun s : ℝ ↦ δ⁻¹ * ψ ((s - t₀) / δ)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := t₀ - 2 * δ) (b := t₀ + 2 * δ)) fun s hs ↦ ?_
      by_contra hmem
      rw [mem_Icc, not_and_or, not_le, not_le] at hmem
      apply hs
      rcases hmem with h1 | h2
      · have hgt : |(s - t₀) / δ| ≥ 2 := by
          rw [abs_div, abs_of_pos hδ, ge_iff_le, le_div_iff₀ hδ]
          linarith [neg_le_abs (s - t₀)]
        simp [hψ_zero _ hgt]
      · have hgt : |(s - t₀) / δ| ≥ 2 := by
          rw [abs_div, abs_of_pos hδ, ge_iff_le, le_div_iff₀ hδ]
          linarith [le_abs_self (s - t₀)]
        simp [hψ_zero _ hgt]
    have hterm_int (t₀ : ℝ) : Integrable (fun s : ℝ ↦ δ⁻¹ * ψ ((s - t₀) / δ)) volume :=
      (continuous_const.mul (hψ_cont.comp
        ((continuous_id.sub continuous_const).div_const δ))).integrable_of_hasCompactSupport
        (hterm_supp t₀)
    have hgδ_int_zero : ∫ s : ℝ, gδ s = 0 := by
      have hval (t₀ : ℝ) : (∫ s : ℝ, δ⁻¹ * ψ ((s - t₀) / δ)) = 1 := by
        rw [integral_const_mul, ← integral_add_right_eq_self (fun s ↦ ψ ((s - t₀) / δ)) t₀]
        simp only [add_sub_cancel_right]
        rw [Measure.integral_comp_div (fun s ↦ ψ s) δ, smul_eq_mul, abs_of_pos hδ,
          inv_mul_cancel_left₀ hδ.ne', hψ_int_one]
      change ∫ s : ℝ, (δ⁻¹ * ψ ((s - t₂) / δ) - δ⁻¹ * ψ ((s - t₁) / δ)) = 0
      rw [integral_sub (hterm_int t₂) (hterm_int t₁), hval t₂, hval t₁, sub_self]
    let a₀ : ℝ := t₁ - 3 * δ
    let χ : ℝ → ℝ := fun t ↦ ∫ s in a₀..t, gδ s
    have hχ_deriv : ∀ t : ℝ, HasDerivAt χ (gδ t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hgδ_cont.intervalIntegrable _ _)
        (hgδ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgδ_cont.continuousAt
    have hχ_sm : ContDiff ℝ 1 χ := by
      rw [contDiff_one_iff_deriv]
      exact ⟨fun t ↦ (hχ_deriv t).differentiableAt,
        by simpa only [funext fun t ↦ (hχ_deriv t).deriv] using hgδ_cont⟩
    have hχ_supp : HasCompactSupport χ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := a₀) (b := t₂ + 3 * δ)) fun t ht ↦ ?_
      by_contra hmem
      rw [mem_Icc, not_and_or, not_le, not_le] at hmem
      apply ht
      rcases hmem with hlt1 | hgt2
      · change ∫ s in a₀..t, gδ s = 0
        rw [intervalIntegral.integral_of_ge hlt1.le, neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hgδ_zero_left s (by linarith [hs.2])
      · change ∫ s in a₀..t, gδ s = 0
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        have hind : (Ioc a₀ t).indicator gδ = gδ := by
          ext s
          by_cases hs : s ∈ Ioc a₀ t
          · exact indicator_of_mem hs gδ
          · rw [indicator_of_notMem hs]
            rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
            rcases hs with hs1 | hs2
            · exact (hgδ_zero_left s (by linarith)).symm
            · exact (hgδ_zero_right s (by linarith)).symm
        rw [hind, hgδ_int_zero]
    have hzero := horth χ hχ_sm hχ_supp
    have hderiv_eq : deriv χ = gδ := funext fun t ↦ (hχ_deriv t).deriv
    rw [hderiv_eq] at hzero
    have hprod_int (t₀ : ℝ) :
        Integrable (fun s : ℝ ↦ (δ⁻¹ * ψ ((s - t₀) / δ)) * F s) volume :=
      ((continuous_const.mul (hψ_cont.comp
        ((continuous_id.sub continuous_const).div_const δ))).mul hF).integrable_of_hasCompactSupport
        (hterm_supp t₀).mul_right
    have heval (t₀ : ℝ) :
        (∫ s : ℝ, (δ⁻¹ * ψ ((s - t₀) / δ)) * F s) = ∫ u : ℝ, ψ u * F (t₀ + δ * u) := by
      have h1 : (∫ s : ℝ, (δ⁻¹ * ψ ((s - t₀) / δ)) * F s) =
          ∫ s : ℝ, δ⁻¹ * (ψ ((s - t₀) / δ) * F s) := by
        congr 1; ext s; ring
      rw [h1, integral_const_mul,
        ← integral_add_right_eq_self (fun s ↦ ψ ((s - t₀) / δ) * F s) t₀]
      simp only [add_sub_cancel_right]
      simp_rw [add_comm _ t₀]
      have h2 := Measure.integral_comp_div (fun u ↦ ψ u * F (t₀ + δ * u)) δ
      simp only [abs_of_pos hδ, smul_eq_mul] at h2
      have h3 : (∫ s : ℝ, ψ (s / δ) * F (t₀ + s)) =
          ∫ s : ℝ, ψ (s / δ) * F (t₀ + δ * (s / δ)) := by
        congr 1; ext s; rw [mul_div_cancel₀ _ hδ.ne']
      rw [h3, h2, inv_mul_cancel_left₀ hδ.ne']
    have hsub : (fun s : ℝ ↦ gδ s * F s) =
        fun s : ℝ ↦ (δ⁻¹ * ψ ((s - t₂) / δ)) * F s - (δ⁻¹ * ψ ((s - t₁) / δ)) * F s := by
      ext s; simp only [gδ]; ring
    rw [hsub, integral_sub (hprod_int t₂) (hprod_int t₁), heval t₂, heval t₁] at hzero
    exact hzero
  have hsub_tend := (hlim t₂).sub (hlim t₁)
  have hzero_tend : Tendsto (fun δ : ℝ ↦ (∫ u : ℝ, ψ u * F (t₂ + δ * u)) -
      (∫ u : ℝ, ψ u * F (t₁ + δ * u))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun δ hδ ↦ (hdiff_zero δ hδ).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hsub_tend hzero_tend)

end DuBoisReymond

/-! ### 3. Smooth Proper Cutoff Exhaustion on Non-Compact Manifolds -/

section ProperExhaustion

/-- On any Hausdorff second-countable smooth manifold `M₀` (compact or non-compact), there exists a
sequence `η : ℕ → M₀ → ℝ` of smooth compactly supported cutoff functions satisfying `0 ≤ η k ≤ 1`
which identically equal `1` (with vanishing differential) on every compact set `K ⊆ M₀` for all
sufficiently large `k`. -/
theorem exists_smooth_proper_cutoff_exhaustion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [T2Space M₀] [SigmaCompactSpace M₀] :
    ∃ η : ℕ → M₀ → ℝ,
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (η k)) ∧
      (∀ k, HasCompactSupport (η k)) ∧
      (∀ k y, 0 ≤ η k y ∧ η k y ≤ 1) ∧
      (∀ K : Set M₀, IsCompact K → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ y ∈ K,
        η k y = 1 ∧ mvfderiv I (η k) y = 0) := by
  obtain ⟨ρ, hρ_proper, hρ_nonneg⟩ := TauCeti.exists_contMDiffMap_isProperMap_nonneg I (M := M₀)
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let η : ℕ → M₀ → ℝ := fun k y ↦ b (ρ y / ((k : ℝ) + 1))
  refine ⟨η, fun k ↦ ?_, fun k ↦ ?_, fun k y ↦ ?_, fun K hK ↦ ?_⟩
  · have hdiv : ContMDiff I 𝓘(ℝ) ∞ (fun y : M₀ ↦ ρ y / ((k : ℝ) + 1)) :=
      ρ.contMDiff.div_const ((k : ℝ) + 1)
    exact ((b.contDiff : ContDiff ℝ ∞ b).contMDiff).comp hdiv
  · have hcmp_img : IsCompact (Icc (0 : ℝ) (2 * ((k : ℝ) + 1))) := isCompact_Icc
    have hcmp_pre : IsCompact (ρ ⁻¹' Icc 0 (2 * ((k : ℝ) + 1))) :=
      hρ_proper.isCompact_preimage hcmp_img
    refine HasCompactSupport.of_support_subset_isCompact hcmp_pre fun y hy ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hb_mem : ρ y / ((k : ℝ) + 1) ∈ Function.support (b : ℝ → ℝ) := hy
    rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hρ_nonneg y) hk_pos.le)] at hb_mem
    refine ⟨hρ_nonneg y, ?_⟩
    have hle : ρ y < 2 * ((k : ℝ) + 1) := (div_lt_iff₀ hk_pos).mp hb_mem
    exact hle.le
  · exact ⟨b.nonneg, b.le_one⟩
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ _ hy ↦ absurd hy (notMem_empty _)⟩
    · obtain ⟨R, hR⟩ := (hK.image ρ.contMDiff.continuous).bddAbove
      refine ⟨Nat.ceil (max R 0) + 1, fun k hk y hy ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_gt : max R 0 < (k : ℝ) + 1 := by
        have hceil : max R 0 ≤ Nat.ceil (max R 0) := Nat.le_ceil _
        have hnat : (Nat.ceil (max R 0) : ℝ) + 1 ≤ k := by exact_mod_cast hk
        linarith
      have hρ_le : ρ y ≤ R := hR (mem_image_of_mem ρ hy)
      have hρ_lt : ρ y < (k : ℝ) + 1 := lt_of_le_of_lt (hρ_le.trans (le_max_left R 0)) hk_gt
      let U_open : Set M₀ := ρ ⁻¹' Iio ((k : ℝ) + 1)
      have hU_open : IsOpen U_open := isOpen_Iio.preimage ρ.contMDiff.continuous
      have hyU : y ∈ U_open := hρ_lt
      have h_ev : η k =ᶠ[𝓝 y] fun _ : M₀ ↦ (1 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hyU] with z hz
        have hz0 : 0 ≤ ρ z / ((k : ℝ) + 1) := div_nonneg (hρ_nonneg z) hk_pos.le
        have hz1 : ρ z / ((k : ℝ) + 1) ≤ 1 :=
          (div_lt_iff₀ hk_pos).mpr (by simpa [U_open] using hz) |>.le
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hz0]
        exact hz1
      refine ⟨h_ev.eq_of_nhds, ?_⟩
      rw [h_ev.mvfderiv_eq, mvfderiv_const]

end ProperExhaustion

/-! ### 4. General ADM Spacetime Metric, Slice Metric & Unit Normal -/

section AdmSpacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]

/-- Induced Riemannian metric `γ_t` on the cosmic time slice `Σ_t = M₀ × {t}`. -/
@[expose] def admSliceMetric
    (γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ)
    (hγ_symm : ∀ p v w, γ p v w = γ p w v)
    (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    (t : ℝ) :
    ContMDiffNondegenerateMetric (I := I) (M := M₀) where
  toContMDiffSection :=
    { toFun := fun x ↦ γ (x, t)
      contMDiff_toFun := hγ_sm.comp (contMDiff_id.prodMk contMDiff_const) }
  symm x := ⟨fun v w ↦ hγ_symm (x, t) v w⟩
  nondegenerate x := by
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · by_contra hne
      exact (hγ_pos (x, t) v hne).ne' (hv v)
    · by_contra hne
      exact (hγ_pos (x, t) v hne).ne' ((hγ_symm (x, t) v v).trans (hv v))

@[simp] theorem admSliceMetric_apply
    (γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ)
    (hγ_symm : ∀ p v w, γ p v w = γ p w v)
    (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    (t : ℝ) (x : M₀) (v w : TangentSpace I x) :
    admSliceMetric γ hγ_symm hγ_pos hγ_sm t x v w = γ (x, t) v w := rfl

/-- ADM spacetime metric bilinear form `(v, w) ↦ γ(vˣ + v⁰ β, wˣ + w⁰ β) - α² v⁰ w⁰` on
`T_p (M₀ × ℝ)`. -/
@[expose] def admSpacetimeBilin
    (α : M₀ × ℝ → ℝ)
    (β : ∀ p : M₀ × ℝ, TangentSpace I p.1)
    (γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ)
    (p : M₀ × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] ℝ :=
  let e := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  let fstL := ContinuousLinearMap.fst ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2)
  let sndL := (NormedSpace.fromTangentSpace p.2).toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))
  let spatialProj := fstL + ContinuousLinearMap.smulRight sndL (β p)
  let b₁ := (ContinuousLinearMap.precomp ℝ spatialProj).comp ((γ p).comp spatialProj)
  (ContinuousLinearMap.precomp ℝ e.toContinuousLinearMap).comp
    ((b₁ - ((α p) ^ 2) • (sndL.smulRight sndL)).comp e.toContinuousLinearMap)

omit [IsManifold I ∞ M₀] in
theorem admSpacetimeBilin_apply
    (α : M₀ × ℝ → ℝ) (β : ∀ p : M₀ × ℝ, TangentSpace I p.1)
    (γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ)
    (p : M₀ × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    admSpacetimeBilin α β γ p v w =
      γ p ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 +
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 • β p)
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 +
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 • β p) -
        (α p) ^ 2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 := by
  simp only [admSpacetimeBilin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
    smul_eq_mul]
  ring

theorem contMDiff_admSpacetimeBilin
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p))) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) p (admSpacetimeBilin α β γ p)) := by
  intro p₀
  rw [contMDiffAt_section_iff]
  let T := trivializationAt E (TangentSpace I : M₀ → Type _) p₀.1
  have hγ_coord := (contMDiffAt_totalSpace_iff.mp (hγ_sm p₀)).2
  have hβ_coord : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun q : M₀ × ℝ ↦ (T ⟨q.1, β q⟩).2) p₀ :=
    (contMDiffAt_totalSpace_iff.mp (hβ_sm p₀)).2
  let fstL := ContinuousLinearMap.fst ℝ E ℝ
  let sndL := ContinuousLinearMap.snd ℝ E ℝ
  let spatialCoord : (M₀ × ℝ) → (E × ℝ →L[ℝ] E) := fun q ↦
    fstL + (ContinuousLinearMap.smulRightL ℝ (E × ℝ) E sndL) ((T ⟨q.1, β q⟩).2)
  have hspatial : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ →L[ℝ] E) ∞ spatialCoord p₀ :=
    contMDiffAt_const.add ((ContinuousLinearMap.smulRightL ℝ (E × ℝ) E
      sndL).contDiff.contMDiff.contMDiffAt.comp p₀ hβ_coord)
  let postCoord : (M₀ × ℝ) → (E × ℝ →L[ℝ] E →L[ℝ] ℝ) := fun q ↦
    ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p₀.1
      ⟨q.1, γ q⟩).2).comp (spatialCoord q)
  have hpost := ((ContinuousLinearMap.compL ℝ (E × ℝ) E
    (E →L[ℝ] ℝ)).contDiff.contMDiff.contMDiffAt.comp p₀ hγ_coord).clm_apply hspatial
  let precompL := (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip
  let b₁Coord : (M₀ × ℝ) → (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) := fun q ↦
    (precompL (spatialCoord q)).comp (postCoord q)
  have hpre := precompL.contDiff.contMDiff.contMDiffAt.comp p₀ hspatial
  have hb₁ := ((ContinuousLinearMap.compL ℝ (E × ℝ) (E →L[ℝ] ℝ)
    (E × ℝ →L[ℝ] ℝ)).contDiff.contMDiff.contMDiffAt.comp p₀ hpre).clm_apply hpost
  refine (hb₁.sub (((hα_sm p₀).pow 2).smul
    (contMDiffAt_const (c := sndL.smulRight sndL)))).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M₀ × ℝ → Type _)
    p₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt (E × ℝ)
      (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M₀ × ℝ → Type _) p₀)] with q hq
  have hq₁ : q.1 ∈ T.baseSet := by
    simp only [T, TangentBundle.trivializationAt_baseSet] at hq ⊢; exact hq.1
  have hq₂ : q.2 ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) p₀.2).baseSet := by
    simp
  have hq' : q ∈ (chartAt (ModelProd H ℝ) p₀).source := by simpa using hq
  have hsymm₂ (r : ℝ) : NormedSpace.fromTangentSpace q.2
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀.2).symmL ℝ q.2 r) = r := by
    rw [Trivialization.symmL_apply _ hq₂]
    have hs := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀.2).symm_apply_apply_mk hq₂
      ((NormedSpace.fromTangentSpace q.2).symm r)
    rw [trivializationAt_model_space_apply] at hs
    exact congrArg (NormedSpace.fromTangentSpace q.2) hs
  have hβ_eq : T.symmL ℝ q.1 ((T ⟨q.1, β q⟩).2) = β q := by
    rw [Trivialization.symmL_apply _ hq₁]; exact T.symm_apply_apply_mk hq₁ _
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hq hq (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, admSpacetimeBilin_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq,
    tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(ℝ, ℝ)) hq',
    tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(ℝ, ℝ)) hq',
    hsymm₂ v.2, hsymm₂ w.2]
  simp only [sub_apply, Function.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, precompL, fstL, sndL, spatialCoord]
  rw [inCoordinates_apply_eq₂ hq₁ hq₁ (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  have harg (z : E × ℝ) : T.symmL ℝ q.1 (z.1 + z.2 • (T ⟨q.1, β q⟩).2) =
      T.symmL ℝ q.1 z.1 + z.2 • β q := by
    rw [map_add, map_smul, hβ_eq]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hq₁, ← Trivialization.symmL_apply (R := ℝ) _ hq₁,
    harg v, harg w]
  change ((γ q) (T.symmL ℝ q.1 v.1 + v.2 • β q)) (T.symmL ℝ q.1 w.1 + w.2 • β q) -
      α q ^ 2 * v.2 * w.2 =
    ((γ q) (T.symmL ℝ q.1 v.1 + v.2 • β q)) (T.symmL ℝ q.1 w.1 + w.2 • β q) -
      (α q ^ 2 • (sndL.smulRight sndL)) v w
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, sndL]
  ring

/-- Linear isomorphism `T_p (M₀ × ℝ) ≃ₗ[ℝ] T_{p.1} M₀ × ℝ` diagonalizing the ADM metric
`admSpacetimeBilin` into `γ(u.1, v.1) - u.2 * v.2`. -/
@[expose] def admSpacetimeIsoEquiv
    (α : M₀ × ℝ → ℝ) (hα : ∀ p, 0 < α p)
    (β : ∀ p : M₀ × ℝ, TangentSpace I p.1) (p : M₀ × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, ℝ)) p ≃ₗ[ℝ] (TangentSpace I p.1 × ℝ) :=
  let e := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  { toFun := fun v ↦
      ((e v).1 + NormedSpace.fromTangentSpace p.2 (e v).2 • β p,
        α p * NormedSpace.fromTangentSpace p.2 (e v).2)
    invFun := fun u ↦ e.symm (u.1 - ((α p)⁻¹ * u.2) • β p,
      (NormedSpace.fromTangentSpace p.2).symm ((α p)⁻¹ * u.2))
    left_inv := fun v ↦ e.injective <| by
      rw [ContinuousLinearEquiv.apply_symm_apply]; ext <;> simp [inv_mul_cancel_left₀ (hα p).ne']
    right_inv := fun u ↦ by ext <;> simp [mul_inv_cancel_left₀ (hα p).ne']
    map_add' := fun v w ↦ by ext <;> simp [add_smul, mul_add]; abel
    map_smul' := fun c v ↦ by
      ext
      · simp [smul_add, smul_smul]
      · simp only [map_smul, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }

/-- General smooth ADM `(n + 1)`-dimensional Lorentzian spacetime metric on `M₀ × ℝ` with lapse
`α > 0`, shift `β`, and spatial Riemannian metric `γ`. -/
@[expose] def admSpacetimeMetric
    (α : M₀ × ℝ → ℝ) (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    (β : ∀ p : M₀ × ℝ, TangentSpace I p.1)
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    (γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ)
    (hγ_symm : ∀ p v w, γ p v w = γ p w v)
    (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p))) :
    ContMDiffNondegenerateMetric (I := I.prod 𝓘(ℝ, ℝ)) (M := M₀ × ℝ) where
  toContMDiffSection :=
    { toFun := admSpacetimeBilin α β γ
      contMDiff_toFun := contMDiff_admSpacetimeBilin hα_sm hβ_sm hγ_sm }
  symm p := ⟨fun v w ↦ by
    change admSpacetimeBilin α β γ p v w = admSpacetimeBilin α β γ p w v
    rw [admSpacetimeBilin_apply, admSpacetimeBilin_apply, hγ_symm]; ring⟩
  nondegenerate p := by
    let e := admSpacetimeIsoEquiv α hα β p
    have heq (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
        admSpacetimeBilin α β γ p v w = γ p (e v).1 (e w).1 - (e v).2 * (e w).2 := by
      rw [admSpacetimeBilin_apply]
      change γ p ((tangentSpaceProdEquiv p v).1 + _) ((tangentSpaceProdEquiv p w).1 + _) - _ =
        γ p ((tangentSpaceProdEquiv p v).1 + _) ((tangentSpaceProdEquiv p w).1 + _) -
          (α p * _) * (α p * _)
      ring
    have hleft (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p)
        (hv : ∀ w, admSpacetimeBilin α β γ p v w = 0) : v = 0 := e.injective <| by
      rw [map_zero]
      have h1 : (e v).1 = 0 := by
        by_contra hne
        have h := hv (e.symm ((e v).1, 0))
        rw [heq, e.apply_symm_apply] at h
        simp only [mul_zero, sub_zero] at h
        exact (hγ_pos p _ hne).ne' h
      have h2 : (e v).2 = 0 := by
        have h := hv (e.symm (0, 1))
        rw [heq, e.apply_symm_apply, h1] at h
        simp only [map_zero, mul_one, zero_sub, neg_eq_zero] at h
        exact h
      exact Prod.ext h1 h2
    exact ⟨hleft, fun v hv ↦ hleft v fun w ↦
      (by rw [admSpacetimeBilin_apply, admSpacetimeBilin_apply, hγ_symm]; ring :
        admSpacetimeBilin α β γ p v w = admSpacetimeBilin α β γ p w v).trans (hv w)⟩

@[simp] theorem admSpacetimeMetric_apply
    {α : M₀ × ℝ → ℝ} {hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α} {hα : ∀ p, 0 < α p}
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    {hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p))}
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    {hγ_symm : ∀ p v w, γ p v w = γ p w v} {hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v}
    {hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p))}
    (p : M₀ × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm p v w =
      γ p ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 +
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 • β p)
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 +
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 • β p) -
        (α p) ^ 2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 :=
  admSpacetimeBilin_apply α β γ p v w

/-- Every general ADM spacetime `(M₀ × ℝ, admSpacetimeMetric ...)` has Lorentzian signature
`(finrank ℝ E, 1)` everywhere (even on disconnected `M₀`). -/
theorem isLorentzianMetric_admSpacetimeMetric [FiniteDimensional ℝ E]
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p))) :
    IsLorentzianMetric (Module.finrank ℝ E)
      (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm) := by
  rw [isLorentzianMetric_iff]
  intro p
  let g := admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm
  let e := admSpacetimeIsoEquiv α hα β p
  let Q_pos : QuadraticForm ℝ (TangentSpace I p.1) := (γ p).toBilinForm.toQuadraticMap
  let Q_tot : QuadraticForm ℝ (TangentSpace I p.1 × ℝ) := Q_pos.prod (-(QuadraticMap.sq (R := ℝ)))
  let e_iso : ((g p).toBilinForm.toQuadraticMap).IsometryEquiv Q_tot :=
    { toLinearEquiv := e
      map_app' := fun v ↦ by
        change Q_pos (e v).1 + -((e v).2 * (e v).2) = admSpacetimeBilin α β γ p v v
        rw [admSpacetimeBilin_apply]
        change (γ p) ((tangentSpaceProdEquiv p v).1 + _) ((tangentSpaceProdEquiv p v).1 + _) +
            -((α p * _) * (α p * _)) =
          (γ p) ((tangentSpaceProdEquiv p v).1 + _) ((tangentSpaceProdEquiv p v).1 + _) -
            α p ^ 2 * _ * _
        ring }
  have hQ_pd : Q_pos.PosDef := fun v hv ↦ hγ_pos p v hv
  have hneg_pos : sigNeg Q_pos = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q_pos).mp hQ_pd).1
  have hpos_pos : sigPos Q_pos = Module.finrank ℝ E := by
    have hnd : Q_pos.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q_pos).mp hQ_pd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q_pos hnd
    rw [hneg_pos, add_zero] at hsum
    have hfr : Module.finrank ℝ (TangentSpace I p.1) = Module.finrank ℝ E :=
      (trivializationAt E (TangentSpace I) p.1).continuousLinearEquivAt ℝ p.1
        (mem_baseSet_trivializationAt E (TangentSpace I) p.1) |>.toLinearEquiv.finrank_eq
    omega
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hsq_pd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hsq_pd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hsq_pd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum
    omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e_iso⟩,
      QuadraticForm.sigPos_prod, sigPos_neg, hpos_pos, hneg1, add_zero]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e_iso⟩,
      QuadraticForm.sigNeg_prod, sigNeg_neg, hneg_pos, hpos1, zero_add]

/-- Canonical future-directed timelike field `(-β_p, 1)` on `M₀ × ℝ` for `admSpacetimeMetric`. -/
@[expose] def admTimeOrientation
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p))) :
    TimeOrientation (admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm) :=
  let v1 : ∀ p : M₀ × ℝ, TangentSpace I p.1 := fun p ↦ -(β p)
  let v2 : ∀ p : M₀ × ℝ, TangentSpace 𝓘(ℝ, ℝ) p.2 :=
    fun p ↦ (NormedSpace.fromTangentSpace p.2).symm 1
  { timeField :=
      { toFun := fun p ↦ (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm (v1 p, v2 p)
        contMDiff_toFun := by
          have hv1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞
              (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (v1 p)) := by
            intro p₀
            rw [contMDiffAt_totalSpace_iff]
            have hβ₀ := contMDiffAt_totalSpace_iff.mp (hβ_sm p₀)
            refine ⟨hβ₀.1, hβ₀.2.neg.congr_of_eventuallyEq ?_⟩
            let T := trivializationAt E (TangentSpace I : M₀ → Type _) p₀.1
            filter_upwards [(T.open_baseSet.preimage continuous_fst).mem_nhds
              (mem_baseSet_trivializationAt E (TangentSpace I : M₀ → Type _) p₀.1)] with p hp
            have hp' : p.1 ∈ T.baseSet := hp
            exact (T.continuousLinearEquivAt ℝ p.1 hp').map_neg (β p)
          have hv2 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
              (fun p : M₀ × ℝ ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) p.2 (v2 p)) :=
            fun p₀ ↦ contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_snd,
              (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun p ↦ by
                  dsimp only [v2]; rw [trivializationAt_model_space_apply]; rfl)⟩
          have heq : (fun p : M₀ × ℝ ↦ TotalSpace.mk' (E × ℝ)
              (E := TangentSpace (I.prod 𝓘(ℝ, ℝ))) p
              ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm (v1 p, v2 p))) =
            (equivTangentBundleProd I M₀ 𝓘(ℝ, ℝ) ℝ).symm ∘ fun p ↦
              (TotalSpace.mk' E p.1 (v1 p),
                TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) p.2 (v2 p)) :=
            funext fun p ↦ by simp only [Function.comp_apply, tangentSpaceProdEquiv_symm_apply]; rfl
          rw [heq]
          exact (contMDiff_equivTangentBundleProd_symm (I := I) (M := M₀)
            (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp (hv1.prodMk hv2) }
    timelike := fun p ↦ by
      change admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm p
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm (v1 p, v2 p))
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm (v1 p, v2 p)) < 0
      rw [admSpacetimeMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
      have h0 : γ p 0 0 = 0 := map_zero (γ p 0)
      simp only [v1, v2, ContinuousLinearEquiv.apply_symm_apply, one_smul, neg_add_cancel,
        mul_one]
      rw [h0, zero_sub, neg_lt_zero]
      exact sq_pos_of_pos (hα p) }

/-- Past-directed unit hypersurface normal `n_Σ = -(α p)⁻¹ • (-β p, 1)` to `Σ_t = M₀ × {t}`
(matching `g(v, n_Σ) = α v_time > 0` for future-pointing `v`). -/
@[expose] def admUnitNormal
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    (p : M₀ × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, ℝ)) p :=
  -(α p)⁻¹ • admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm p

/-- For any tangent vector `w` at `(y, t)`,
`g(w, admUnitNormal p) = α(y, t) * w_time`. -/
theorem admSpacetimeMetric_apply_admUnitNormal
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    (p : M₀ × ℝ) (w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm p w
        (admUnitNormal hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm p) =
      α p * NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 := by
  dsimp only [admUnitNormal]
  rw [map_smul, smul_eq_mul, admSpacetimeMetric_apply]
  change -(α p)⁻¹ * (γ p _ (_ + NormedSpace.fromTangentSpace p.2
      (tangentSpaceProdEquiv p
        (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm p)).2 • β p) -
    _) = _
  have hn_eq : tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
      (admTimeOrientation hα_sm hα hβ_sm hγ_symm hγ_pos hγ_sm p) =
      (-(β p), (NormedSpace.fromTangentSpace p.2).symm 1) :=
    (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).apply_symm_apply _
  rw [hn_eq]
  simp only [ContinuousLinearEquiv.apply_symm_apply, one_smul, neg_add_cancel, mul_one]
  have h0 : ∀ u, γ p u 0 = 0 := fun u ↦ map_zero (γ p u)
  rw [h0, zero_sub]
  have hα_ne : α p ≠ 0 := (hα p).ne'
  field_simp [hα_ne]

end AdmSpacetime

/-! ### 5. ADM Volume Disintegration Theorem -/

section AdmDisintegration

private def admBlockMatrix {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (a : ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks Γ (Matrix.of fun i (_ : Fin 1) ↦ (Γ *ᵥ b) i)
    (Matrix.of fun (_ : Fin 1) j ↦ (Γ *ᵥ b) j)
    (Matrix.of fun _ _ : Fin 1 ↦ dotProduct b (Γ *ᵥ b) - a ^ 2)

private theorem admBlockMatrix_eq_transpose_mul_mul {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ.IsSymm) (b : Fin n → ℝ) (a : ℝ) :
    let U : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 1 (Matrix.of fun i (_ : Fin 1) ↦ b i) 0 1
    let D : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks Γ 0 0 (Matrix.of fun _ _ : Fin 1 ↦ -a ^ 2)
    admBlockMatrix Γ b a = Uᵀ * D * U := by
  intro U D
  have hUT : Uᵀ = Matrix.fromBlocks 1 0 (Matrix.of fun (_ : Fin 1) j ↦ b j) 1 := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_one]
    rfl
  have hUTD : Uᵀ * D = Matrix.fromBlocks Γ 0
      (Matrix.of fun (_ : Fin 1) j ↦ ∑ k : Fin n, b k * Γ k j)
      (Matrix.of fun _ _ : Fin 1 ↦ -a ^ 2) := by
    rw [hUT, Matrix.fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.mul_apply]
  rw [hUTD, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [admBlockMatrix]
  · simp [admBlockMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp only [admBlockMatrix, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Matrix.mul_one, Matrix.mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (b k) (Γ k j), hΓ.apply k j]
  · simp only [admBlockMatrix, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Matrix.add_apply, Matrix.mul_one, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum, sub_eq_add_neg]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hΓ.apply k l]; ring

private theorem admBlockMatrix_det {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.IsSymm)
    (b : Fin n → ℝ) (a : ℝ) :
    (admBlockMatrix Γ b a).det = -a ^ 2 * Γ.det := by
  rw [admBlockMatrix_eq_transpose_mul_mul hΓ b a, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  have hU : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ)
      (Matrix.of fun i (_ : Fin 1) ↦ b i) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 1 := by
    simp
  have hD : (Matrix.fromBlocks Γ 0 0 (Matrix.of fun _ _ : Fin 1 ↦ -a ^ 2)).det =
      -a ^ 2 * Γ.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one, Matrix.of_apply, mul_comm]
  rw [hU, hD]; ring

private theorem prod_basis_parallelepiped_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (bE : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (eIdx : (Fin (Module.finrank ℝ E) ⊕ Fin 1) ≃ Fin (Module.finrank ℝ E + 1)) :
    (((bE.prod (Module.Basis.singleton (Fin 1) ℝ)).reindex eIdx).parallelepiped : Set (E × ℝ)) =
      (bE.parallelepiped : Set E) ×ˢ Icc (0 : ℝ) 1 := by
  let bR := Module.Basis.singleton (Fin 1) ℝ
  ext ⟨x, y⟩
  simp only [Module.Basis.coe_parallelepiped, mem_parallelepiped_iff, Module.Basis.reindex_apply,
    mem_prod, Module.Basis.prod_apply, mem_Icc]
  constructor
  · rintro ⟨t, ht, hxy⟩
    refine ⟨⟨fun i ↦ t (eIdx (Sum.inl i)), ⟨fun i ↦ ht.1 _, fun i ↦ ht.2 _⟩, ?_⟩, ?_⟩
    · have h1 := congrArg Prod.fst hxy
      have hsum : (∑ k, t k • Sum.elim (⇑(LinearMap.inl ℝ E ℝ) ∘ ⇑bE)
          (⇑(LinearMap.inr ℝ E ℝ) ∘ ⇑bR) (eIdx.symm k)) =
          ∑ z, t (eIdx z) • Sum.elim (⇑(LinearMap.inl ℝ E ℝ) ∘ ⇑bE)
          (⇑(LinearMap.inr ℝ E ℝ) ∘ ⇑bR) z :=
        Fintype.sum_equiv eIdx.symm _ _ fun k ↦ by simp [eIdx.apply_symm_apply]
      rw [hsum, Fintype.sum_sum_type] at h1
      simpa [Prod.fst_sum] using h1
    · have h2 := congrArg Prod.snd hxy
      have hsum : (∑ k, t k • Sum.elim (⇑(LinearMap.inl ℝ E ℝ) ∘ ⇑bE)
          (⇑(LinearMap.inr ℝ E ℝ) ∘ ⇑bR) (eIdx.symm k)) =
          ∑ z, t (eIdx z) • Sum.elim (⇑(LinearMap.inl ℝ E ℝ) ∘ ⇑bE)
          (⇑(LinearMap.inr ℝ E ℝ) ∘ ⇑bR) z :=
        Fintype.sum_equiv eIdx.symm _ _ fun k ↦ by simp [eIdx.apply_symm_apply]
      rw [hsum, Fintype.sum_sum_type] at h2
      have hy : y = t (eIdx (Sum.inr 0)) := by simpa [Prod.snd_sum, bR] using h2
      rw [hy]
      exact ⟨ht.1 _, ht.2 _⟩
  · rintro ⟨⟨tx, htx, rfl⟩, hy0, hy1⟩
    refine ⟨fun k ↦ Sum.elim tx (fun _ ↦ y) (eIdx.symm k), ⟨fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩
    · rcases hcase : eIdx.symm k with i | _
      · simpa [hcase] using htx.1 i
      · simpa [hcase] using hy0
    · rcases hcase : eIdx.symm k with i | _
      · simpa [hcase] using htx.2 i
      · simpa [hcase] using hy1
    · rw [← Equiv.sum_comp eIdx _]
      ext <;> simp [Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum]

private theorem addHaar_prod_volume_eq_smul_finBasis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (eIdx : (Fin (Module.finrank ℝ E) ⊕ Fin 1) ≃ Fin (Module.finrank ℝ (E × ℝ))) :
    let bE := Module.finBasis ℝ E
    let bR := Module.Basis.singleton (Fin 1) ℝ
    let bProd := (bE.prod bR).reindex eIdx
    let b0 := Module.finBasis ℝ (E × ℝ)
    let L : (E × ℝ) ≃ₗ[ℝ] (E × ℝ) := bProd.equiv b0 (Equiv.refl _)
    bE.addHaar.prod (volume : Measure ℝ) =
      ENNReal.ofReal |LinearMap.det L.toLinearMap| • b0.addHaar := by
  intro bE bR bProd b0 L
  have hb0_def : b0.addHaar = Measure.addHaarMeasure b0.parallelepiped := b0.addHaar_def
  rw [hb0_def, Measure.addHaarMeasure_unique (bE.addHaar.prod (volume : Measure ℝ))
    b0.parallelepiped]
  congr 1
  have hmap_par : (b0.parallelepiped : Set (E × ℝ)) =
      L.symm ⁻¹' (bProd.parallelepiped : Set (E × ℝ)) := by
    have hb_eq : b0 = bProd.map L := by
      ext k : 1
      simp [L]
    rw [hb_eq, Module.Basis.parallelepiped_map]
    ext z
    simp only [Set.mem_preimage]
    exact ⟨fun ⟨w, hw, hweq⟩ ↦ by simpa [← hweq] using hw,
      fun hz ↦ ⟨L.symm z, hz, L.apply_symm_apply z⟩⟩
  have heq_idx : (Module.finrank ℝ (E × ℝ)) = Module.finrank ℝ E + 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  let eIdx' : (Fin (Module.finrank ℝ E) ⊕ Fin 1) ≃ Fin (Module.finrank ℝ E + 1) :=
    eIdx.trans (finCongr heq_idx)
  have hprod_par : (bProd.parallelepiped : Set (E × ℝ)) =
      (bE.parallelepiped : Set E) ×ˢ Icc (0 : ℝ) 1 := by
    simpa [bProd, eIdx'] using prod_basis_parallelepiped_eq bE eIdx'
  rw [hmap_par, Measure.addHaar_preimage_linearEquiv (bE.addHaar.prod (volume : Measure ℝ)) L.symm]
  simp only [LinearEquiv.symm_symm, hprod_par, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one]
  rw [bE.addHaar_def, Measure.addHaarMeasure_self, mul_one]

private theorem borel_addHaar_congr_setIntegral_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (Fin (Module.finrank ℝ (E × ℝ))) ℝ (E × ℝ))
    (s : Set (E × ℝ)) (f : E × ℝ → ℝ) :
    @MeasureTheory.integral (E × ℝ) ℝ _ _ (borel (E × ℝ))
        (@Measure.restrict (E × ℝ) (borel (E × ℝ))
          (@Module.Basis.addHaar _ _ _ _ _ (borel (E × ℝ))
            (@BorelSpace.mk _ _ (borel (E × ℝ)) rfl) b) s) f =
      ∫ q in s, f q ∂b.addHaar := by
  have helper : ∀ (m₁ m₂ : MeasurableSpace (E × ℝ)) (hm : m₁ = m₂)
      (hB₁ : @BorelSpace (E × ℝ) _ m₁) (hB₂ : @BorelSpace (E × ℝ) _ m₂),
      @MeasureTheory.integral (E × ℝ) ℝ _ _ m₁
          (@Measure.restrict (E × ℝ) m₁ (@Module.Basis.addHaar _ _ _ _ _ m₁ hB₁ b) s) f =
        @MeasureTheory.integral (E × ℝ) ℝ _ _ m₂
          (@Measure.restrict (E × ℝ) m₂ (@Module.Basis.addHaar _ _ _ _ _ m₂ hB₂ b) s) f := by
    intro m₁ m₂ hm hB₁ hB₂; subst hm; cases Subsingleton.elim hB₁ hB₂; rfl
  exact helper (borel (E × ℝ)) inferInstance
    (@BorelSpace.measurable_eq (E × ℝ) _ inferInstance inferInstance).symm
    (@BorelSpace.mk _ _ (borel (E × ℝ)) rfl) inferInstance

private theorem borel_addHaar_congr_setLIntegral_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (Fin (Module.finrank ℝ (E × ℝ))) ℝ (E × ℝ))
    (s : Set (E × ℝ)) (f : E × ℝ → ℝ≥0∞) :
    @MeasureTheory.lintegral (E × ℝ) (borel (E × ℝ))
        (@Measure.restrict (E × ℝ) (borel (E × ℝ))
          (@Module.Basis.addHaar _ _ _ _ _ (borel (E × ℝ))
            (@BorelSpace.mk _ _ (borel (E × ℝ)) rfl) b) s) f =
      ∫⁻ q in s, f q ∂b.addHaar := by
  have helper : ∀ (m₁ m₂ : MeasurableSpace (E × ℝ)) (hm : m₁ = m₂)
      (hB₁ : @BorelSpace (E × ℝ) _ m₁) (hB₂ : @BorelSpace (E × ℝ) _ m₂),
      @MeasureTheory.lintegral (E × ℝ) m₁
          (@Measure.restrict (E × ℝ) m₁ (@Module.Basis.addHaar _ _ _ _ _ m₁ hB₁ b) s) f =
        @MeasureTheory.lintegral (E × ℝ) m₂
          (@Measure.restrict (E × ℝ) m₂ (@Module.Basis.addHaar _ _ _ _ _ m₂ hB₂ b) s) f := by
    intro m₁ m₂ hm hB₁ hB₂; subst hm; cases Subsingleton.elim hB₁ hB₂; rfl
  exact helper (borel (E × ℝ)) inferInstance
    (@BorelSpace.measurable_eq (E × ℝ) _ inferInstance inferInstance).symm
    (@BorelSpace.mk _ _ (borel (E × ℝ)) rfl) inferInstance

private theorem setIntegral_finset_range_disjoint {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (S : ℕ → Set X) (hS_meas : ∀ j, MeasurableSet (S j))
    (hS_disj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    {φ : X → ℝ} (hφ_int : Integrable φ μ) (m : ℕ) :
    ∫ x in (⋃ j ∈ Finset.range m, S j), φ x ∂μ =
      ∑ j ∈ Finset.range m, ∫ x in S j, φ x ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
    have hbi : (⋃ j ∈ insert m (Finset.range m), S j) = S m ∪ ⋃ j ∈ Finset.range m, S j := by
      ext x; simp [Finset.mem_insert]
    have hdisj : Disjoint (S m) (⋃ j ∈ Finset.range m, S j) := by
      simp only [Set.disjoint_iUnion_right]; intro j hj
      exact hS_disj (Finset.mem_range.mp hj).ne'
    have hum : MeasurableSet (⋃ j ∈ Finset.range m, S j) :=
      Finset.measurableSet_biUnion _ fun j _ ↦ hS_meas j
    rw [hbi, MeasureTheory.setIntegral_union hdisj hum hφ_int.integrableOn hφ_int.integrableOn,
      ih, add_comm]

/-- **ADM spacetime volume disintegration identity** for continuous compactly supported functions:
for any continuous compactly supported `Φ : M₀ × ℝ → ℝ`,
`∫ p, Φ p ∂(admSpacetimeMetric ...).volume =
  ∫ t : ℝ, ∫ y : M₀, α (y, t) * Φ (y, t) ∂(admSliceMetric ... t).volume ∂volume`. -/
theorem admSpacetimeMetric_integral_eq_of_compactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    [MeasurableSpace M₀] [BorelSpace M₀] [T2Space M₀] [SecondCountableTopology M₀]
    {α : M₀ × ℝ → ℝ} (hα_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α) (hα : ∀ p, 0 < α p)
    {β : ∀ p : M₀ × ℝ, TangentSpace I p.1}
    (hβ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M₀ × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    {γ : ∀ p : M₀ × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ}
    (hγ_symm : ∀ p v w, γ p v w = γ p w v) (hγ_pos : ∀ p v, v ≠ 0 → 0 < γ p v v)
    (hγ_sm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M₀ × ℝ ↦
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)))
    {Φ : M₀ × ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ) :
    ∫ p : M₀ × ℝ, Φ p ∂(admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm).volume =
      ∫ t : ℝ, (∫ y : M₀, α (y, t) * Φ (y, t)
        ∂(admSliceMetric γ hγ_symm hγ_pos hγ_sm t).volume) ∂volume := by
  let g := admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm
  let gt := admSliceMetric γ hγ_symm hγ_pos hγ_sm
  let K₀ : Set M₀ := Prod.fst '' tsupport Φ
  have hK₀_cmp : IsCompact K₀ := hΦ_supp.isCompact.image continuous_fst
  obtain ⟨u, hu_cov⟩ := hK₀_cmp.elim_finite_subcover
    (fun y : M₀ ↦ (chartAt H y).source) (fun y ↦ (chartAt H y).open_source)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, mem_chart_source H y⟩)
  let pts := u.toList
  let m := pts.length
  let U_src (j : ℕ) : Set M₀ := if hj : j < m then (chartAt H pts[j]).source else ∅
  have hU_open (j : ℕ) : IsOpen (U_src j) := by
    by_cases hj : j < m
    · simp [U_src, hj, (chartAt H pts[j]).open_source]
    · simp [U_src, hj, isOpen_empty]
  let A (j : ℕ) : Set M₀ := U_src j \ ⋃ i < j, U_src i
  have hA_meas (j : ℕ) : MeasurableSet (A j) :=
    (hU_open j).measurableSet.diff
      (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ (hU_open i).measurableSet)
  have hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [Set.disjoint_left]
      intro y hyi hyj
      exact hyj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hyi.1⟩⟩)
    · rw [Set.disjoint_left]
      intro y hyi hyj
      exact hyi.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hgt, hyj.1⟩⟩)
  have hA_cov : K₀ ⊆ ⋃ j ∈ Finset.range m, A j := by
    classical
    intro y hy
    have hyU : ∃ j < m, y ∈ U_src j := by
      have hy_cov := hu_cov hy
      simp only [mem_iUnion, exists_prop] at hy_cov
      obtain ⟨p, hp, hyp⟩ := hy_cov
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hp)
      refine ⟨j, hj, ?_⟩
      dsimp only [U_src]
      split_ifs with hlt
      · simpa [pts] using hyp
      · exact absurd hj hlt
    let j₀ := Nat.find hyU
    have hj₀ : j₀ < m ∧ y ∈ U_src j₀ := Nat.find_spec hyU
    refine mem_iUnion.mpr ⟨j₀, mem_iUnion.mpr ⟨Finset.mem_range.mpr hj₀.1, hj₀.2, ?_⟩⟩
    intro hmem
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨i, hi, hyi⟩ := hmem
    exact Nat.find_min hyU hi ⟨hi.trans hj₀.1, hyi⟩
  have hΦ_int : Integrable Φ g.volume := hΦ_cont.integrable_of_hasCompactSupport hΦ_supp
  have hLHS_cov : ∫ p : M₀ × ℝ, Φ p ∂g.volume =
      ∫ p in ⋃ j ∈ Finset.range m, (A j ×ˢ (univ : Set ℝ)), Φ p ∂g.volume := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_).symm
    by_cases hsupp : p ∈ tsupport Φ
    · exfalso
      apply hp
      have hp1 := hA_cov (mem_image_of_mem Prod.fst hsupp)
      simp only [mem_iUnion, mem_prod, mem_univ, and_true] at hp1 ⊢
      exact hp1
    · exact image_eq_zero_of_notMem_tsupport hsupp
  have hprod_disj :
      Pairwise (fun i j ↦ Disjoint (A i ×ˢ (univ : Set ℝ)) (A j ×ˢ (univ : Set ℝ))) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦
      Set.disjoint_left.mp (hA_disj hij) hp1.1 hp2.1
  have hprod_meas (j : ℕ) : MeasurableSet (A j ×ˢ (univ : Set ℝ)) :=
    (hA_meas j).prod MeasurableSet.univ
  rw [hLHS_cov, setIntegral_finset_range_disjoint (fun j ↦ A j ×ˢ univ) hprod_meas
    hprod_disj hΦ_int]
  have hchart_piece : ∀ j ∈ Finset.range m,
      (∫ p in (A j ×ˢ (univ : Set ℝ)), Φ p ∂g.volume =
        ∫ t : ℝ, (∫ y in A j, α (y, t) * Φ (y, t) ∂(gt t).volume) ∂volume) ∧
      Integrable (fun t : ℝ ↦ ∫ y in A j, α (y, t) * Φ (y, t) ∂(gt t).volume) volume := by
    intro j hj
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    let _ : MeasurableSpace (E × ℝ) := inferInstance
    have _ : BorelSpace (E × ℝ) := inferInstance
    have hj' : j < m := Finset.mem_range.mp hj
    let y₀ : M₀ := pts[j]
    have hA_sub : A j ⊆ (chartAt H y₀).source := fun y hy ↦ by
      have hy1 := hy.1
      simpa [U_src, hj', y₀] using hy1
    have hP_sub : (A j ×ˢ (univ : Set ℝ)) ⊆ (chartAt (ModelProd H ℝ) (y₀, (0 : ℝ))).source :=
      fun p hp ↦ by simpa [prodChartedSpace_chartAt] using hA_sub hp.1
    have h_img : (extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, (0 : ℝ))) '' (A j ×ˢ (univ : Set ℝ)) =
        ((extChartAt I y₀) '' A j) ×ˢ (univ : Set ℝ) := by
      rw [extChartAt_prod, extChartAt_model_space_eq_id]
      ext ⟨xe, te⟩
      simp [Set.mem_image, Prod.ext_iff]
    let eIdx : (Fin (Module.finrank ℝ E) ⊕ Fin 1) ≃ Fin (Module.finrank ℝ (E × ℝ)) :=
      finSumFinEquiv.trans (finCongr (by rw [Module.finrank_prod, Module.finrank_self]))
    let bE := Module.finBasis ℝ E
    let bR := Module.Basis.singleton (Fin 1) ℝ
    let bProd := (bE.prod bR).reindex eIdx
    let b0 := Module.finBasis ℝ (E × ℝ)
    let L : (E × ℝ) ≃ₗ[ℝ] (E × ℝ) := bProd.equiv b0 (Equiv.refl _)
    have hHaar := addHaar_prod_volume_eq_smul_finBasis eIdx
    let detL : ℝ := |LinearMap.det L.toLinearMap|
    have hdensity_eq : ∀ q : E × ℝ, q ∈ ((extChartAt I y₀) '' A j) ×ˢ (univ : Set ℝ) →
        g.chartVolumeDensity (y₀, 0) ((extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, 0)).symm q) =
          detL * α (((extChartAt I y₀).symm q.1), q.2) *
            (gt q.2).chartVolumeDensity y₀ ((extChartAt I y₀).symm q.1) := by
      intro ⟨xe, te⟩ ⟨hxe_mem, _⟩
      obtain ⟨y, hyA, rfl⟩ := hxe_mem
      have hy_src : y ∈ (chartAt H y₀).source := hA_sub hyA
      have hy_ext : y ∈ (extChartAt I y₀).source := by simpa using hy_src
      have hp_src : (y, te) ∈ (chartAt (ModelProd H ℝ) (y₀, (0 : ℝ))).source := by
        simpa [prodChartedSpace_chartAt] using hy_src
      have hsymm_eq : (extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, (0 : ℝ))).symm (extChartAt I y₀ y, te) =
          (y, te) := by
        rw [extChartAt_prod, extChartAt_model_space_eq_id]
        exact Prod.ext ((extChartAt I y₀).left_inv hy_ext) rfl
      rw [hsymm_eq, (extChartAt I y₀).left_inv hy_ext]
      have hy_triv : y ∈ (trivializationAt E (TangentSpace I : M₀ → Type _) y₀).baseSet := by
        simpa [TangentBundle.trivializationAt_baseSet] using hy_src
      have hp_triv : (y, te) ∈
          (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M₀ × ℝ → Type _)
            (y₀, (0 : ℝ))).baseSet := by
        simpa [TangentBundle.trivializationAt_baseSet] using hp_src
      let Tp := trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M₀ × ℝ → Type _)
        (y₀, (0 : ℝ))
      let Ty := trivializationAt E (TangentSpace I : M₀ → Type _) y₀
      let Tte := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (0 : ℝ)
      let B0 := Tp.basisAt b0 hp_triv
      let BProd := Tp.basisAt bProd hp_triv
      let BSum := Tp.basisAt (bE.prod bR) hp_triv
      let BY := Ty.basisAt bE hy_triv
      have hBProd_eq : BProd = BSum.reindex eIdx := by
        ext k
        simp only [BProd, BSum, bProd, Trivialization.basisAt, Module.Basis.map_apply,
          Module.Basis.reindex_apply]
      have hB_toMat_det : (BProd.toMatrix B0).det = LinearMap.det L.toLinearMap := by
        have hmat : BProd.toMatrix B0 = LinearMap.toMatrix bProd bProd L.toLinearMap := by
          ext i j
          simp only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_coe,
            BProd, B0, Trivialization.basisAt, Module.Basis.map_repr, LinearEquiv.trans_apply,
            LinearEquiv.symm_symm, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
            L, Module.Basis.equiv_apply, Equiv.refl_apply]
        rw [hmat, LinearMap.det_toMatrix]
      have hBSum_inl (i : Fin (Module.finrank ℝ E)) :
          tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, te) (BSum (Sum.inl i)) =
            (BY i, 0) := by
        have h1 : BSum (Sum.inl i) = Tp.symmL ℝ (y, te) (bE i, (0 : ℝ)) := by
          simp only [BSum, Trivialization.basisAt, Module.Basis.map_apply,
            Trivialization.linearEquivAt_symm_apply, Module.Basis.prod_apply, Sum.elim_inl,
            Function.comp_apply, LinearMap.coe_inl]
          rw [← Trivialization.symmL_apply (R := ℝ) Tp hp_triv]
        rw [h1, tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(ℝ, ℝ)) hp_src]
        simp only [BY, Ty, Trivialization.basisAt, Module.Basis.map_apply,
          Trivialization.linearEquivAt_symm_apply, map_zero]
        rw [← Trivialization.symmL_apply (R := ℝ) Ty hy_triv]
      have hte_triv : te ∈ Tte.baseSet := by simp [Tte]
      have hfrom_one : NormedSpace.fromTangentSpace te (Tte.symmL ℝ te (1 : ℝ)) = 1 := by
        rw [Trivialization.symmL_apply _ hte_triv]
        have hs := Tte.symm_apply_apply_mk hte_triv ((NormedSpace.fromTangentSpace te).symm 1)
        rw [trivializationAt_model_space_apply] at hs
        exact congrArg (NormedSpace.fromTangentSpace te) hs
      have hBSum_inr :
          tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (y, te) (BSum (Sum.inr (0 : Fin 1))) =
            (0, Tte.symmL ℝ te 1) := by
        have hbR0 : bR 0 = (1 : ℝ) := by simp [bR]
        have h2 : BSum (Sum.inr (0 : Fin 1)) = Tp.symmL ℝ (y, te) ((0 : E), (1 : ℝ)) := by
          simp only [BSum, Trivialization.basisAt, Module.Basis.map_apply,
            Trivialization.linearEquivAt_symm_apply, Module.Basis.prod_apply, Sum.elim_inr,
            Function.comp_apply, LinearMap.coe_inr, hbR0]
          rw [← Trivialization.symmL_apply (R := ℝ) Tp hp_triv]
        rw [h2, tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(ℝ, ℝ)) hp_src]
        simp [Tte]
      let b_shift : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ BY.repr (β (y, te)) i
      have hβ_sum : β (y, te) = ∑ k, b_shift k • BY k := (BY.sum_repr (β (y, te))).symm
      have hgt_mat : (gt te).chartGramMatrix y₀ y =
          LinearMap.BilinForm.toMatrix BY ((gt te) y).toBilinForm :=
        (gt te).chartGramMatrix_eq_toMatrix y₀ hy_triv
      have hBSum_mat :
          LinearMap.BilinForm.toMatrix BSum (g (y, te)).toBilinForm =
            admBlockMatrix ((gt te).chartGramMatrix y₀ y) b_shift (α (y, te)) := by
        ext u v
        simp only [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply]
        change admSpacetimeMetric α hα_sm hα β hβ_sm γ hγ_symm hγ_pos hγ_sm (y, te)
            (BSum u) (BSum v) = _
        rw [admSpacetimeMetric_apply]
        rcases u with i | u <;> rcases v with j | v
        · rw [hBSum_inl i, hBSum_inl j]
          simp only [map_zero, zero_smul, add_zero, mul_zero, sub_zero,
            admBlockMatrix, Matrix.fromBlocks_apply₁₁]
          have hij := congrArg (fun M ↦ M i j) hgt_mat
          simpa [LinearMap.BilinForm.toMatrix_apply, gt] using hij.symm
        · fin_cases v
          dsimp
          rw [hBSum_inl i, hBSum_inr, hfrom_one]
          simp only [map_zero, zero_smul, add_zero, one_smul, mul_zero, zero_mul, sub_zero,
            admBlockMatrix, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.mulVec, dotProduct]
          rw [zero_add]
          conv_lhs => rw [hβ_sum]
          simp only [map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hik := congrArg (fun M ↦ M i k) hgt_mat
          simp only [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
            admSliceMetric_apply, gt] at hik
          rw [mul_comm, hik]
        · fin_cases u
          dsimp
          rw [hBSum_inr, hBSum_inl j, hfrom_one]
          simp only [map_zero, zero_smul, add_zero, one_smul, mul_zero, sub_zero,
            admBlockMatrix, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.mulVec, dotProduct]
          rw [zero_add]
          conv_lhs => rw [hβ_sum]
          simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hjk := congrArg (fun M ↦ M j k) hgt_mat
          simp only [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
            admSliceMetric_apply, gt] at hjk
          rw [hγ_symm (y, te) (BY k) (BY j), ← hjk, mul_comm]
        · fin_cases u; fin_cases v
          dsimp
          rw [hBSum_inr, hfrom_one]
          simp only [zero_add, one_smul, mul_one, admBlockMatrix, Matrix.fromBlocks_apply₂₂,
            Matrix.of_apply, Matrix.mulVec, dotProduct]
          congr 1
          rw [hβ_sum]
          simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hkl := congrArg (fun M ↦ M k l) hgt_mat
          simp only [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
            admSliceMetric_apply, gt] at hkl
          rw [hγ_symm (y, te) (BY l) (BY k), ← hkl, mul_comm]
      have hdet_gram : (g.chartGramMatrix (y₀, (0 : ℝ)) (y, te)).det =
          (LinearMap.det L.toLinearMap) ^ 2 *
            (-(α (y, te)) ^ 2 * ((gt te).chartGramMatrix y₀ y).det) := by
        rw [g.chartGramMatrix_eq_toMatrix (y₀, (0 : ℝ)) hp_triv,
          ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix BProd B0 (g (y, te)).toBilinForm,
          Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB_toMat_det, hBProd_eq]
        have hre : (LinearMap.BilinForm.toMatrix (BSum.reindex eIdx) (g (y, te)).toBilinForm).det =
            (LinearMap.BilinForm.toMatrix BSum (g (y, te)).toBilinForm).det := by
          have hm : LinearMap.BilinForm.toMatrix (BSum.reindex eIdx) (g (y, te)).toBilinForm =
              Matrix.reindex eIdx eIdx
                (LinearMap.BilinForm.toMatrix BSum (g (y, te)).toBilinForm) := by
            ext a b
            simp [LinearMap.BilinForm.toMatrix_apply, Module.Basis.reindex_apply]
          rw [hm, Matrix.det_reindex_self]
        rw [hre, hBSum_mat, admBlockMatrix_det ((gt te).chartGramMatrix_symm y₀ y)]
        ring
      rw [ContMDiffNondegenerateMetric.chartVolumeDensity_def, hdet_gram, abs_mul, abs_pow, sq_abs,
        abs_mul, abs_neg, abs_pow, sq_abs, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
        abs_of_pos (hα (y, te)), ← ContMDiffNondegenerateMetric.chartVolumeDensity_def]
      ring
    let e := extChartAt I y₀
    let G : E × ℝ → ℝ := fun q ↦
      α (e.symm q.1, q.2) * (gt q.2).chartVolumeDensity y₀ (e.symm q.1) * Φ (e.symm q.1, q.2)
    have hS₁_meas : MeasurableSet (e '' A j) := by
      have hR : MeasurableEmbedding (e.source.domRestrict e) :=
        measurableEmbedding_extChartAt_restrict y₀
      have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' A j) = e '' (A j ∩ e.source) :=
        Set.image_domRestrict _ _ _
      have hsub_ext : A j ∩ e.source = A j := Set.inter_eq_left.mpr fun y hy ↦ by
        simpa [e] using hA_sub hy
      rw [← hsub_ext, ← himage]
      exact hR.measurableSet_image.mpr ((hA_meas j).preimage measurable_subtype_coe)
    have hS_meas : MeasurableSet ((e '' A j) ×ˢ (univ : Set ℝ)) := hS₁_meas.prod MeasurableSet.univ
    have hG_contOn : ContinuousOn G ((e '' A j) ×ˢ (univ : Set ℝ)) := by
      let Ty_hom := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) y₀
      let Ty := trivializationAt E (TangentSpace I : M₀ → Type _) y₀
      have hγ_coord_cont : ContinuousOn
          (fun p : M₀ × ℝ ↦ (Ty_hom ⟨p.1, γ p⟩).2)
          ((chartAt H y₀).source ×ˢ (univ : Set ℝ)) := by
        have hcomp : ContinuousOn
            (fun p : M₀ × ℝ ↦ (Ty_hom ⟨p.1, γ p⟩).2)
            (Ty_hom.baseSet ×ˢ (univ : Set ℝ)) := by
          have hsub_cont : Continuous (fun p : M₀ × ℝ ↦
              TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
                (E := fun x : M₀ ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (γ p)) :=
            hγ_sm.continuous
          refine (Ty_hom.continuousOn.snd).comp
            hsub_cont.continuousOn fun p hp ↦ ?_
          rw [Ty_hom.mem_source]
          exact hp.1
        refine hcomp.mono fun p hp ↦ ⟨?_, trivial⟩
        simpa [Ty_hom, TangentBundle.trivializationAt_baseSet] using hp.1
      have hdens_cont : ContinuousOn
          (fun p : M₀ × ℝ ↦ (gt p.2).chartVolumeDensity y₀ p.1)
          ((chartAt H y₀).source ×ˢ (univ : Set ℝ)) := by
        change ContinuousOn (fun p : M₀ × ℝ ↦ Real.sqrt |((gt p.2).chartGramMatrix y₀ p.1).det|)
          ((chartAt H y₀).source ×ˢ (univ : Set ℝ))
        have hMat : ContinuousOn (fun p : M₀ × ℝ ↦ (gt p.2).chartGramMatrix y₀ p.1)
            ((chartAt H y₀).source ×ˢ (univ : Set ℝ)) := by
          refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ ?_
          have hEntry : EqOn
              (fun p : M₀ × ℝ ↦ (gt p.2).chartGramMatrix y₀ p.1 i k)
              (fun p : M₀ × ℝ ↦ (Ty_hom ⟨p.1, γ p⟩).2 (bE i) (bE k))
              ((chartAt H y₀).source ×ˢ (univ : Set ℝ)) := by
            intro p hp
            have hp_triv : p.1 ∈ Ty.baseSet := by
              simpa [Ty, TangentBundle.trivializationAt_baseSet] using hp.1
            dsimp only [gt]
            rw [(admSliceMetric γ hγ_symm hγ_pos hγ_sm p.2).chartGramMatrix_eq_toMatrix y₀ hp_triv,
              LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply]
            have hfr (idx : Fin (Module.finrank ℝ E)) :
                Ty.basisAt bE hp_triv idx = Ty.symmL ℝ p.1 (bE idx) := by
              simp only [Trivialization.basisAt, Module.Basis.map_apply,
                Trivialization.linearEquivAt_symm_apply]
              rw [← Trivialization.symmL_apply (R := ℝ) Ty hp_triv]
            change γ p (Ty.basisAt bE hp_triv i) (Ty.basisAt bE hp_triv k) = _
            rw [hfr i, hfr k]
            dsimp only [Ty_hom]
            rw [hom_trivializationAt_apply,
              inCoordinates_apply_eq₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
                (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M₀ ↦ ℝ)
                hp_triv hp_triv (by simp)]
            simp only [Ty, Trivial.fiberBundle_trivializationAt',
              Trivial.linearMapAt_trivialization, LinearMap.id_apply,
              Trivialization.symmL_apply _ hp_triv]
          refine (ContinuousOn.clm_apply
            (ContinuousOn.clm_apply hγ_coord_cont continuousOn_const)
            continuousOn_const).congr hEntry
        exact (Real.continuous_sqrt.comp (continuous_abs.comp
          (Continuous.matrix_det continuous_id))).comp_continuousOn hMat
      have he_map : MapsTo (fun q : E × ℝ ↦ (e.symm q.1, q.2))
          ((e '' A j) ×ˢ (univ : Set ℝ)) ((chartAt H y₀).source ×ˢ (univ : Set ℝ)) := by
        intro q hq
        refine ⟨?_, trivial⟩
        obtain ⟨y, hyA, hyq⟩ := hq.1
        dsimp
        rw [← hyq, e.left_inv (by simpa [e] using hA_sub hyA)]
        exact hA_sub hyA
      have he_symm_cont : ContinuousOn (fun q : E × ℝ ↦ (e.symm q.1, q.2))
          ((e '' A j) ×ˢ (univ : Set ℝ)) := by
        refine ((continuousOn_extChartAt_symm y₀).comp continuousOn_fst fun q hq ↦ ?_).prodMk
          continuousOn_snd
        obtain ⟨y, hyA, hyq⟩ := hq.1
        rw [← hyq]
        exact e.map_source (by simpa [e] using hA_sub hyA)
      have hα_comp : ContinuousOn (fun q : E × ℝ ↦ α (e.symm q.1, q.2))
          ((e '' A j) ×ˢ (univ : Set ℝ)) :=
        hα_sm.continuous.comp_continuousOn he_symm_cont
      have hΦ_comp : ContinuousOn (fun q : E × ℝ ↦ Φ (e.symm q.1, q.2))
          ((e '' A j) ×ˢ (univ : Set ℝ)) :=
        hΦ_cont.comp_continuousOn he_symm_cont
      exact (hα_comp.mul (hdens_cont.comp he_symm_cont he_map)).mul hΦ_comp
    have hG_intOn : IntegrableOn G ((e '' A j) ×ˢ (univ : Set ℝ)) (bE.addHaar.prod volume) := by
      refine ⟨hG_contOn.aestronglyMeasurable hS_meas, ?_⟩
      have hΦ_fin : ∫⁻ p in A j ×ˢ (univ : Set ℝ), ‖Φ p‖ₑ ∂g.volume < ⊤ :=
        hΦ_int.integrableOn.2
      rw [g.setLIntegral_volume_of_subset hP_sub (hprod_meas j) (fun p ↦ ‖Φ p‖ₑ), h_img] at hΦ_fin
      rw [borel_addHaar_congr_setLIntegral_prod b0] at hΦ_fin
      have hEq : ∫⁻ q in (e '' A j) ×ˢ (univ : Set ℝ),
            ENNReal.ofReal (g.chartVolumeDensity (y₀, 0)
              ((extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, 0)).symm q)) *
              ‖Φ ((extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, 0)).symm q)‖ₑ ∂b0.addHaar =
          ∫⁻ q in (e '' A j) ×ˢ (univ : Set ℝ),
            ENNReal.ofReal detL * ‖G q‖ₑ ∂b0.addHaar := by
        refine setLIntegral_congr_fun hS_meas fun q hq ↦ ?_
        have hq' : q ∈ ((extChartAt I y₀) '' A j) ×ˢ (univ : Set ℝ) := hq
        rw [hdensity_eq q hq']
        have hsymm_q : (extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, 0)).symm q = (e.symm q.1, q.2) := by
          rw [extChartAt_prod, extChartAt_model_space_eq_id]; rfl
        rw [hsymm_q]
        have hα_nn : 0 ≤ α (e.symm q.1, q.2) := (hα _).le
        have hdens_nn : 0 ≤ (gt q.2).chartVolumeDensity y₀ (e.symm q.1) :=
          ContMDiffNondegenerateMetric.chartVolumeDensity_nonneg _ _ _
        have hdetL_nn : 0 ≤ detL := abs_nonneg _
        have henorm : ‖G q‖ₑ = ENNReal.ofReal (α (e.symm q.1, q.2) *
            (gt q.2).chartVolumeDensity y₀ (e.symm q.1)) * ‖Φ (e.symm q.1, q.2)‖ₑ := by
          dsimp only [G]
          rw [eNorm_mul, Real.eNorm_of_nonneg (mul_nonneg hα_nn hdens_nn)]
        rw [mul_assoc, ENNReal.ofReal_mul hdetL_nn, mul_assoc, ← henorm]
      have hfin_prod : ∫⁻ q in (e '' A j) ×ˢ (univ : Set ℝ), ‖G q‖ₑ ∂(bE.addHaar.prod volume) =
          ∫⁻ q in (e '' A j) ×ˢ (univ : Set ℝ), ENNReal.ofReal detL * ‖G q‖ₑ ∂b0.addHaar := by
        rw [hHaar, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
      dsimp only [HasFiniteIntegral]
      change ∫⁻ q in (e '' A j) ×ˢ (univ : Set ℝ), ‖G q‖ₑ ∂(bE.addHaar.prod volume) < ⊤
      rw [hfin_prod, ← hEq]
      exact hΦ_fin
    have hmeas_prod :
        (bE.addHaar.prod (volume : Measure ℝ)).restrict ((e '' A j) ×ˢ (univ : Set ℝ)) =
          (bE.addHaar.restrict (e '' A j)).prod (volume : Measure ℝ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hG_int_prod : Integrable G ((bE.addHaar.restrict (e '' A j)).prod volume) := by
      simpa [IntegrableOn, hmeas_prod] using hG_intOn
    have hSliceEq : ∀ t : ℝ,
        ∫ xe in e '' A j, G (xe, t) ∂bE.addHaar =
          ∫ y in A j, α (y, t) * Φ (y, t) ∂(gt t).volume := by
      intro t
      rw [(gt t).setIntegral_volume_of_subset hA_sub (hA_meas j) (fun y ↦ α (y, t) * Φ (y, t))]
      refine setIntegral_congr_fun hS₁_meas fun xe _ ↦ ?_
      dsimp only [G]; rw [smul_eq_mul]; ring
    refine ⟨?_, ?_⟩
    · rw [g.setIntegral_volume_of_subset hP_sub (hprod_meas j), h_img,
        borel_addHaar_congr_setIntegral_prod b0]
      have hcongr : ∫ q in (e '' A j) ×ˢ (univ : Set ℝ),
            g.chartVolumeDensity (y₀, 0) ((extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, 0)).symm q) •
              Φ ((extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, 0)).symm q) ∂b0.addHaar =
          ∫ q in (e '' A j) ×ˢ (univ : Set ℝ), detL * G q ∂b0.addHaar := by
        refine setIntegral_congr_fun hS_meas fun q hq ↦ ?_
        have hsymm_q : (extChartAt (I.prod 𝓘(ℝ, ℝ)) (y₀, 0)).symm q = (e.symm q.1, q.2) := by
          rw [extChartAt_prod, extChartAt_model_space_eq_id]; rfl
        rw [smul_eq_mul, hdensity_eq q hq, hsymm_q]
        dsimp only [G]; ring
      have hLHS_prod : ∫ q in (e '' A j) ×ˢ (univ : Set ℝ), G q ∂(bE.addHaar.prod volume) =
          detL * ∫ q in (e '' A j) ×ˢ (univ : Set ℝ), G q ∂b0.addHaar := by
        rw [hHaar, Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
      rw [hcongr, integral_const_mul, ← hLHS_prod]
      change ∫ q, G q ∂((bE.addHaar.prod (volume : Measure ℝ)).restrict ((e '' A j) ×ˢ univ)) = _
      rw [hmeas_prod, integral_prod_symm G hG_int_prod]
      exact integral_congr_ae (Filter.Eventually.of_forall hSliceEq)
    · exact hG_int_prod.integral_prod_right.congr (Filter.Eventually.of_forall hSliceEq)
  rw [Finset.sum_congr rfl fun j hj ↦ (hchart_piece j hj).1,
    ← integral_finsetSum _ fun j hj ↦ (hchart_piece j hj).2]
  have hInt_slice : ∀ t : ℝ, Integrable (fun y ↦ α (y, t) * Φ (y, t)) (gt t).volume := by
    intro t
    refine ((hα_sm.continuous.comp (continuous_id.prodMk continuous_const)).mul
      (hΦ_cont.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hK₀_cmp fun y hy ↦ ?_
    have hΦ_ne : Φ (y, t) ≠ 0 := fun h0 ↦ hy (by dsimp; rw [h0, mul_zero])
    exact mem_image_of_mem Prod.fst (subset_tsupport Φ hΦ_ne)
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  change (∑ j ∈ Finset.range m, ∫ y in A j, α (y, t) * Φ (y, t) ∂(gt t).volume) =
    ∫ y : M₀, α (y, t) * Φ (y, t) ∂(gt t).volume
  rw [← setIntegral_finset_range_disjoint A hA_meas hA_disj (hInt_slice t) m]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  have hyK : y ∉ K₀ := fun hmem ↦ hy (hA_cov hmem)
  have hΦ0 : Φ (y, t) = 0 := image_eq_zero_of_notMem_tsupport fun hsupp ↦
    hyK (mem_image_of_mem Prod.fst hsupp)
  simp [hΦ0]

end AdmDisintegration

end Papers.arxiv_2403_12270
