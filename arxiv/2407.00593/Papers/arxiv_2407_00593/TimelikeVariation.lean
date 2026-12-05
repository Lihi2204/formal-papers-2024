module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Zhao, Shing-Tung Yau, Lars Andersson,
   "A proposal of quasi-local mass for 2-surfaces of timelike mean curvature", arXiv:2407.00593
   (v1), https://arxiv.org/abs/2407.00593. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.00593/README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Papers.arxiv_2407_00593.TimelikeQLE
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

/-!
# First Variation, Strict Positivity, and Sphere Witness for Timelike Quasi-Local Energy

This module formalizes the first variation of `QLE^{new}`, strict positivity of `QLM^{new}`, and
an explicit off-shell negativity witness on the round 2-sphere, following Section 3.2 of Zhao, Yau,
and Andersson (`arXiv:2407.00593v1`).

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2407.00593»`:

* `hasDerivAt_eight_pi_mul_timelikeQLE`: first variation
  `d/dε |_{ε=0} (8π · QLE^{new}(τ + ε η)) = -∫_M η (div j^{new}) dV`.
* `timelikeQLM_pos`: strict positivity `0 < QLM^{new}` on nonempty closed Riemannian manifolds
  with `0 < |H₀|` and `0 < |H|`.
* `laplaceBeltrami_sphere_two_half_coord_zero`, `norm_sq_mgradient_sphere_two_half_coord_zero`,
  `timelikeQLE_sphere_two_neg_witness`: explicit off-shell negativity witness on `S² ⊂ ℝ³`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2407.00593v1`), Section 3.2
(lines 268–297): first variation ($\nabla \cdot j^{\mathrm{new}} = 0$, line 271), positivity of
`QLM^{new}`, and off-shell indefiniteness of `QLE^{new}`.

## Formalization notes

None.
-/

@[expose] public section

open Bundle FiberBundle Manifold MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2407_00593

section VariationAndPositivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma continuous_inner_tangent
    {X Y : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : Continuous (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M))) :
    Continuous (fun x ↦ inner ℝ (X x) (Y x)) :=
  Continuous.inner_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hX hY

private lemma hasDerivAt_cosh_arsinh_add {g L : ℝ → ℝ} {g' L' a₀ t : ℝ}
    (hg : HasDerivAt g g' t) (hL : HasDerivAt L L' t)
    (ha₀ : 0 < a₀) (hg_pos : 0 < 1 + g t) :
    let ϑ := fun s ↦ Real.arsinh (-L s / (a₀ * Real.sqrt (1 + g s)))
    HasDerivAt (fun s ↦ Real.sqrt (1 + g s) * Real.cosh (ϑ s) * a₀ + ϑ s * L s)
      ((g' / (2 * Real.sqrt (1 + g t))) * Real.cosh (ϑ t) * a₀ + ϑ t * L') t := by
  intro ϑ
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (1 + g s)) (g' / (2 * Real.sqrt (1 + g t))) t := by
    simpa using (hg.const_add (1 : ℝ)).sqrt hg_pos.ne'
  have hden : HasDerivAt (fun s ↦ a₀ * Real.sqrt (1 + g s))
      (a₀ * (g' / (2 * Real.sqrt (1 + g t)))) t := hsqrt.const_mul a₀
  have hden_ne : a₀ * Real.sqrt (1 + g t) ≠ 0 := (mul_pos ha₀ (Real.sqrt_pos.mpr hg_pos)).ne'
  have hquot : HasDerivAt (fun s ↦ -L s / (a₀ * Real.sqrt (1 + g s)))
      ((-L' * (a₀ * Real.sqrt (1 + g t)) - (-L t) * (a₀ * (g' / (2 * Real.sqrt (1 + g t))))) /
        (a₀ * Real.sqrt (1 + g t)) ^ 2) t :=
    hL.neg.div hden hden_ne
  set ϑ' := (√(1 + (-L t / (a₀ * Real.sqrt (1 + g t))) ^ 2))⁻¹ *
    ((-L' * (a₀ * Real.sqrt (1 + g t)) - (-L t) * (a₀ * (g' / (2 * Real.sqrt (1 + g t))))) /
      (a₀ * Real.sqrt (1 + g t)) ^ 2)
  have hϑ : HasDerivAt ϑ ϑ' t := by simpa [ϑ, ϑ', smul_eq_mul] using hquot.arsinh
  have hprod1 : HasDerivAt (fun s ↦ Real.sqrt (1 + g s) * Real.cosh (ϑ s) * a₀)
      (((g' / (2 * Real.sqrt (1 + g t))) * Real.cosh (ϑ t) +
        Real.sqrt (1 + g t) * (Real.sinh (ϑ t) * ϑ')) * a₀) t :=
    (hsqrt.mul hϑ.cosh).mul_const a₀
  have hprod2 : HasDerivAt (fun s ↦ ϑ s * L s) (ϑ' * L t + ϑ t * L') t := hϑ.mul hL
  have hsinh : Real.sinh (ϑ t) = -L t / (a₀ * Real.sqrt (1 + g t)) := Real.sinh_arsinh _
  have hs_ne : Real.sqrt (1 + g t) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
  have hcrit : Real.sqrt (1 + g t) * (Real.sinh (ϑ t) * ϑ') * a₀ + ϑ' * L t = 0 := by
    rw [hsinh]; field_simp [ha₀.ne', hs_ne]; ring
  convert hprod1.add hprod2 using 1
  linarith

private lemma hasDerivAt_cosh_arsinh_sub {g L : ℝ → ℝ} {g' L' a t : ℝ}
    (hg : HasDerivAt g g' t) (hL : HasDerivAt L L' t)
    (ha : 0 < a) (hg_pos : 0 < 1 - g t) :
    let ϑ := fun s ↦ Real.arsinh (L s / (a * Real.sqrt (1 - g s)))
    HasDerivAt (fun s ↦ Real.sqrt (1 - g s) * Real.cosh (ϑ s) * a - ϑ s * L s)
      ((-g' / (2 * Real.sqrt (1 - g t))) * Real.cosh (ϑ t) * a - ϑ t * L') t := by
  intro ϑ
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (1 - g s)) (-g' / (2 * Real.sqrt (1 - g t))) t := by
    simpa using (hg.const_sub (1 : ℝ)).sqrt hg_pos.ne'
  have hden : HasDerivAt (fun s ↦ a * Real.sqrt (1 - g s))
      (a * (-g' / (2 * Real.sqrt (1 - g t)))) t := hsqrt.const_mul a
  have hden_ne : a * Real.sqrt (1 - g t) ≠ 0 := (mul_pos ha (Real.sqrt_pos.mpr hg_pos)).ne'
  have hquot : HasDerivAt (fun s ↦ L s / (a * Real.sqrt (1 - g s)))
      ((L' * (a * Real.sqrt (1 - g t)) - L t * (a * (-g' / (2 * Real.sqrt (1 - g t))))) /
        (a * Real.sqrt (1 - g t)) ^ 2) t :=
    hL.div hden hden_ne
  set ϑ' := (√(1 + (L t / (a * Real.sqrt (1 - g t))) ^ 2))⁻¹ *
    ((L' * (a * Real.sqrt (1 - g t)) - L t * (a * (-g' / (2 * Real.sqrt (1 - g t))))) /
      (a * Real.sqrt (1 - g t)) ^ 2)
  have hϑ : HasDerivAt ϑ ϑ' t := by simpa [ϑ, ϑ', smul_eq_mul] using hquot.arsinh
  have hprod1 : HasDerivAt (fun s ↦ Real.sqrt (1 - g s) * Real.cosh (ϑ s) * a)
      (((-g' / (2 * Real.sqrt (1 - g t))) * Real.cosh (ϑ t) +
        Real.sqrt (1 - g t) * (Real.sinh (ϑ t) * ϑ')) * a) t :=
    (hsqrt.mul hϑ.cosh).mul_const a
  have hprod2 : HasDerivAt (fun s ↦ ϑ s * L s) (ϑ' * L t + ϑ t * L') t := hϑ.mul hL
  have hsinh : Real.sinh (ϑ t) = L t / (a * Real.sqrt (1 - g t)) := Real.sinh_arsinh _
  have hs_ne : Real.sqrt (1 - g t) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
  have hcrit : Real.sqrt (1 - g t) * (Real.sinh (ϑ t) * ϑ') * a - ϑ' * L t = 0 := by
    rw [hsinh]; field_simp [ha.ne', hs_ne]; ring
  convert hprod1.sub hprod2 using 1
  linarith

/-- **(e) First variation of `8π · QLE^{new}`.** For any smooth variation `τ + ε η` on a closed
connected smooth Riemannian manifold `M` with `0 < |H₀|`, `0 < |H|`, and `‖∇τ‖ < 1`,
`d/dε |_{ε=0} (8π · QLE^{new}(τ + ε η)) = -∫_M η (div j^{new}) dV`. -/
theorem hasDerivAt_eight_pi_mul_timelikeQLE [ConnectedSpace M]
    (absH0 absH : M → ℝ) (αH0 αJ : (x : M) → TangentSpace I x) (τ η : M → ℝ)
    (habsH0 : ContMDiff I 𝓘(ℝ) ∞ absH0) (habsH0_pos : ∀ x, 0 < absH0 x)
    (habsH : ContMDiff I 𝓘(ℝ) ∞ absH) (habsH_pos : ∀ x, 0 < absH x)
    (hαH0 : ContMDiff I I.tangent ∞ (T% αH0)) (hαJ : ContMDiff I I.tangent ∞ (T% αJ))
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hη : ContMDiff I 𝓘(ℝ) ∞ η)
    (hgrad : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    HasDerivAt
      (fun ε : ℝ ↦ 8 * Real.pi * timelikeQLE I absH0 absH αH0 αJ (fun x ↦ τ x + ε * η x))
      (-∫ x, η x * TauCeti.Manifold.divergence I (timelikeCurrent I absH0 absH αH0 αJ τ) x
        ∂TauCeti.riemannianVolume I M) 0 := by
  let μ := TauCeti.riemannianVolume I M
  have hgrad_τ := contMDiff_mgradient_inf hτ
  have hgrad_η := contMDiff_mgradient_inf hη
  have hτ_grad_cont : Continuous (fun x ↦ ‖TauCeti.Manifold.mgradient I τ x‖) :=
    Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      hgrad_τ.continuous
  have hη_grad_cont : Continuous (fun x ↦ ‖TauCeti.Manifold.mgradient I η x‖) :=
    Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      hgrad_η.continuous
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hτ_grad_cont.continuousOn
  obtain ⟨x₂, -, hx₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hη_grad_cont.continuousOn
  set m := ‖TauCeti.Manifold.mgradient I τ x₁‖
  set B := ‖TauCeti.Manifold.mgradient I η x₂‖
  have hm : m < 1 := hgrad x₁
  have hB : 0 ≤ B := norm_nonneg _
  set r := (1 - m) / (2 * (B + 1))
  have hr : 0 < r := div_pos (sub_pos.mpr hm) (by positivity)
  have hgrad_ε : ∀ ε ∈ Metric.closedBall (0 : ℝ) r, ∀ x : M,
      ‖TauCeti.Manifold.mgradient I (fun y ↦ τ y + ε * η y) x‖ < 1 := by
    intro ε hε x
    have hε_le : |ε| ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hε
    have hfun : (fun y ↦ τ y + ε * η y) = τ + ε • η := rfl
    have hτ_md : MDifferentiable I 𝓘(ℝ) τ := (hτ.of_le (by norm_num)).mdifferentiable one_ne_zero
    have hη_md : MDifferentiable I 𝓘(ℝ) η := (hη.of_le (by norm_num)).mdifferentiable one_ne_zero
    rw [hfun, TauCeti.Manifold.mgradient_add hτ_md (hη_md.const_smul ε),
      TauCeti.Manifold.mgradient_smul ε]
    have htri : ‖TauCeti.Manifold.mgradient I τ x + ε • TauCeti.Manifold.mgradient I η x‖ ≤
        m + r * B := by
      calc ‖TauCeti.Manifold.mgradient I τ x + ε • TauCeti.Manifold.mgradient I η x‖
          ≤ ‖TauCeti.Manifold.mgradient I τ x‖ + ‖ε • TauCeti.Manifold.mgradient I η x‖ :=
            norm_add_le _ _
        _ = ‖TauCeti.Manifold.mgradient I τ x‖ + |ε| * ‖TauCeti.Manifold.mgradient I η x‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ m + r * B := add_le_add (hx₁ (Set.mem_univ x))
            (mul_le_mul hε_le (hx₂ (Set.mem_univ x)) (norm_nonneg _) hr.le)
    have hrB : r * B < (1 - m) / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    simp only [Pi.add_apply, Pi.smul_apply]
    linarith
  let g (ε : ℝ) (x : M) : ℝ :=
    ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 +
      2 * ε * inner ℝ (TauCeti.Manifold.mgradient I η x) (TauCeti.Manifold.mgradient I τ x) +
      ε ^ 2 * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2
  let g' (ε : ℝ) (x : M) : ℝ :=
    2 * inner ℝ (TauCeti.Manifold.mgradient I η x) (TauCeti.Manifold.mgradient I τ x) +
      2 * ε * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2
  let L (ε : ℝ) (x : M) : ℝ :=
    TauCeti.Manifold.laplaceBeltrami I τ x + ε * TauCeti.Manifold.laplaceBeltrami I η x
  let L' (x : M) : ℝ := TauCeti.Manifold.laplaceBeltrami I η x
  let θ₀ (ε : ℝ) (x : M) : ℝ :=
    Real.arsinh (-L ε x / (absH0 x * Real.sqrt (1 + g ε x)))
  let θ (ε : ℝ) (x : M) : ℝ :=
    Real.arsinh (L ε x / (absH x * Real.sqrt (1 - g ε x)))
  let F (ε : ℝ) (x : M) : ℝ :=
    Real.sqrt (1 + g ε x) * Real.cosh (θ₀ ε x) * absH0 x + θ₀ ε x * L ε x -
      inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x + ε • TauCeti.Manifold.mgradient I η x) +
    Real.sqrt (1 - g ε x) * Real.cosh (θ ε x) * absH x - θ ε x * L ε x +
      inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τ x + ε • TauCeti.Manifold.mgradient I η x)
  let F' (ε : ℝ) (x : M) : ℝ :=
    (g' ε x / (2 * Real.sqrt (1 + g ε x))) * Real.cosh (θ₀ ε x) * absH0 x +
      θ₀ ε x * L' x - inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I η x) +
    (-g' ε x / (2 * Real.sqrt (1 - g ε x))) * Real.cosh (θ ε x) * absH x -
      θ ε x * L' x + inner ℝ (αJ x) (TauCeti.Manifold.mgradient I η x)
  have hg_eq : ∀ ε x, g ε x = ‖TauCeti.Manifold.mgradient I (fun y ↦ τ y + ε * η y) x‖ ^ 2 := by
    intro ε x
    have hfun : (fun y ↦ τ y + ε * η y) = τ + ε • η := rfl
    rw [hfun, TauCeti.Manifold.norm_sq_mgradient_add_smul
      ((hτ.of_le (by norm_num)).mdifferentiable one_ne_zero)
      ((hη.of_le (by norm_num)).mdifferentiable one_ne_zero) ε x]
  have h1_add_g_pos : ∀ ε x, 0 < 1 + g ε x := fun ε x ↦ by rw [hg_eq]; positivity
  have hL_eq : ∀ ε x, L ε x = TauCeti.Manifold.laplaceBeltrami I (fun y ↦ τ y + ε * η y) x := by
    intro ε x
    have hfun : (fun y ↦ τ y + ε * η y) = τ + ε • η := rfl
    have hεη : ContMDiff I 𝓘(ℝ) 2 (ε • η) := contMDiff_const.mul (hη.of_le (by norm_num))
    rw [hfun, TauCeti.Manifold.laplaceBeltrami_add I (hτ.of_le (by norm_num)) hεη x,
      TauCeti.Manifold.laplaceBeltrami_smul I ε (hη.of_le (by norm_num)) x]
  have hgrad_sum : ∀ ε x,
      TauCeti.Manifold.mgradient I τ x + ε • TauCeti.Manifold.mgradient I η x =
        TauCeti.Manifold.mgradient I (fun y ↦ τ y + ε * η y) x := by
    intro ε x
    have hfun : (fun y ↦ τ y + ε * η y) = τ + ε • η := rfl
    have hτ_md : MDifferentiable I 𝓘(ℝ) τ := (hτ.of_le (by norm_num)).mdifferentiable one_ne_zero
    have hη_md : MDifferentiable I 𝓘(ℝ) η := (hη.of_le (by norm_num)).mdifferentiable one_ne_zero
    rw [hfun, TauCeti.Manifold.mgradient_add hτ_md (hη_md.const_smul ε),
      TauCeti.Manifold.mgradient_smul ε]
    rfl
  have h1_sub_g_pos : ∀ ε ∈ Metric.closedBall (0 : ℝ) r, ∀ x : M, 0 < 1 - g ε x := by
    intro ε hε x
    rw [hg_eq]
    nlinarith [hgrad_ε ε hε x, norm_nonneg (TauCeti.Manifold.mgradient I (fun y ↦ τ y + ε * η y) x)]
  have hinner_ητ_cont := continuous_inner_tangent hgrad_η.continuous hgrad_τ.continuous
  have hinner_αH0_τ_cont := continuous_inner_tangent hαH0.continuous hgrad_τ.continuous
  have hinner_αH0_η_cont := continuous_inner_tangent hαH0.continuous hgrad_η.continuous
  have hinner_αJ_τ_cont := continuous_inner_tangent hαJ.continuous hgrad_τ.continuous
  have hinner_αJ_η_cont := continuous_inner_tangent hαJ.continuous hgrad_η.continuous
  have hΔτ_cont := (contMDiff_laplaceBeltrami_inf hτ).continuous
  have hΔη_cont := (contMDiff_laplaceBeltrami_inf hη).continuous
  have hqle_eq : ∀ ε ∈ Metric.closedBall (0 : ℝ) r,
      8 * Real.pi * timelikeQLE I absH0 absH αH0 αJ (fun x ↦ τ x + ε * η x) =
        ∫ x, F ε x ∂μ := by
    intro ε hε
    let τε := fun y ↦ τ y + ε * η y
    have hτε : ContMDiff I 𝓘(ℝ) ∞ τε := hτ.add (contMDiff_const.mul hη)
    have hθε := contMDiff_timelikeSurfaceAngle habsH habsH_pos hτε (hgrad_ε ε hε)
    have hθ₀ε := contMDiff_referenceGaugeAngle habsH0 habsH0_pos hτε
    have hgrad_τε := contMDiff_mgradient_inf hτε
    have hgrad_θε := contMDiff_mgradient_inf hθε
    have hgn_ε := contMDiff_norm_sq_mgradient_inf hτε
    have hsub_ε : ∀ x, 0 < 1 - ‖TauCeti.Manifold.mgradient I τε x‖ ^ 2 := fun x ↦ by
      nlinarith [hgrad_ε ε hε x, norm_nonneg (TauCeti.Manifold.mgradient I τε x)]
    have hA_cont : Continuous (fun x ↦
        (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τε x‖ ^ 2) *
            Real.cosh (referenceGaugeAngle I absH0 τε x) * absH0 x +
          referenceGaugeAngle I absH0 τε x * TauCeti.Manifold.laplaceBeltrami I τε x -
          inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τε x)) +
        (Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τε x‖ ^ 2) *
            Real.cosh (timelikeSurfaceAngle I absH τε x) * absH x +
          inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τε x))) :=
      (((((contMDiff_sqrt_pos (contMDiff_const.add hgn_ε) (fun x ↦
          (by positivity : 0 < 1 + ‖TauCeti.Manifold.mgradient I τε x‖ ^ 2))).continuous.mul
          (Real.continuous_cosh.comp hθ₀ε.continuous)).mul habsH0.continuous).add
        (hθ₀ε.continuous.mul (contMDiff_laplaceBeltrami_inf hτε).continuous)).sub
        (continuous_inner_tangent hαH0.continuous hgrad_τε.continuous)).add
        ((((contMDiff_sqrt_pos (contMDiff_const.sub hgn_ε) hsub_ε).continuous.mul
          (Real.continuous_cosh.comp hθε.continuous)).mul habsH.continuous).add
          (continuous_inner_tangent hαJ.continuous hgrad_τε.continuous))
    have hB_cont := continuous_inner_tangent hgrad_θε.continuous hgrad_τε.continuous
    have hC_cont : Continuous (fun x ↦
        timelikeSurfaceAngle I absH τε x * TauCeti.Manifold.laplaceBeltrami I τε x) :=
      hθε.continuous.mul (contMDiff_laplaceBeltrami_inf hτε).continuous
    have hpt1 : (fun x ↦ (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τε x‖ ^ 2) *
            Real.cosh (referenceGaugeAngle I absH0 τε x) * absH0 x +
          referenceGaugeAngle I absH0 τε x * TauCeti.Manifold.laplaceBeltrami I τε x -
          inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τε x)) -
        (-Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τε x‖ ^ 2) *
            Real.cosh (timelikeSurfaceAngle I absH τε x) * absH x -
          inner ℝ (TauCeti.Manifold.mgradient I (timelikeSurfaceAngle I absH τε) x)
            (TauCeti.Manifold.mgradient I τε x) -
          inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τε x))) =
        fun x ↦ ((Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τε x‖ ^ 2) *
            Real.cosh (referenceGaugeAngle I absH0 τε x) * absH0 x +
          referenceGaugeAngle I absH0 τε x * TauCeti.Manifold.laplaceBeltrami I τε x -
          inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τε x)) +
        (Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τε x‖ ^ 2) *
            Real.cosh (timelikeSurfaceAngle I absH τε x) * absH x +
          inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τε x))) +
        inner ℝ (TauCeti.Manifold.mgradient I (timelikeSurfaceAngle I absH τε) x)
          (TauCeti.Manifold.mgradient I τε x) := by funext x; ring
    have hpt2 : (fun x ↦ ((Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τε x‖ ^ 2) *
            Real.cosh (referenceGaugeAngle I absH0 τε x) * absH0 x +
          referenceGaugeAngle I absH0 τε x * TauCeti.Manifold.laplaceBeltrami I τε x -
          inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τε x)) +
        (Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τε x‖ ^ 2) *
            Real.cosh (timelikeSurfaceAngle I absH τε x) * absH x +
          inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τε x))) -
        timelikeSurfaceAngle I absH τε x * TauCeti.Manifold.laplaceBeltrami I τε x) =
        F ε := by
      funext x
      have hθ₀_eq : referenceGaugeAngle I absH0 τε x = θ₀ ε x := by
        simp [referenceGaugeAngle_def, θ₀, hg_eq, hL_eq, τε]
      have hθ_eq : timelikeSurfaceAngle I absH τε x = θ ε x := by
        simp [timelikeSurfaceAngle_def, timelikeGaugeAngle_def, θ, hg_eq, hL_eq, τε]
      dsimp only [F]
      rw [← hθ₀_eq, ← hθ_eq, ← hg_eq ε x, ← hL_eq ε x, ← hgrad_sum ε x]
      ring
    rw [timelikeQLE_def, ← mul_assoc, mul_one_div_cancel (by positivity : (8 * Real.pi) ≠ 0),
      one_mul, hpt1,
      integral_add (hA_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_inner_mgradient_eq_neg_mul_laplace hθε hτε, ← sub_eq_add_neg,
      ← integral_sub
        (hA_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hC_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hpt2]
  have hF_cont : ∀ ε ∈ Metric.ball (0 : ℝ) r, Continuous (F ε) := by
    intro ε hε
    have hg_c : Continuous (g ε) :=
      ((hτ_grad_cont.pow 2).add (continuous_const.mul hinner_ητ_cont)).add
        (continuous_const.mul (hη_grad_cont.pow 2))
    have hL_c : Continuous (L ε) := hΔτ_cont.add (continuous_const.mul hΔη_cont)
    have hθ₀_c : Continuous (θ₀ ε) := Real.continuous_arsinh.comp
      (hL_c.neg.div (habsH0.continuous.mul (continuous_const.add hg_c).sqrt)
        fun x ↦ (mul_pos (habsH0_pos x) (Real.sqrt_pos.mpr (h1_add_g_pos ε x))).ne')
    have hθ_c : Continuous (θ ε) := Real.continuous_arsinh.comp
      (hL_c.div (habsH.continuous.mul (continuous_const.sub hg_c).sqrt) fun x ↦
        (mul_pos (habsH_pos x) (Real.sqrt_pos.mpr
          (h1_sub_g_pos ε (Metric.ball_subset_closedBall hε) x))).ne')
    have hip1 : Continuous (fun x ↦ inner ℝ (αH0 x)
        (TauCeti.Manifold.mgradient I τ x + ε • TauCeti.Manifold.mgradient I η x)) := by
      have heq_ip : (fun x ↦ inner ℝ (αH0 x)
          (TauCeti.Manifold.mgradient I τ x + ε • TauCeti.Manifold.mgradient I η x)) =
          fun x ↦ inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
            ε * inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I η x) := by
        funext x; rw [inner_add_right, real_inner_smul_right]
      rw [heq_ip]
      exact hinner_αH0_τ_cont.add (continuous_const.mul hinner_αH0_η_cont)
    have hip2 : Continuous (fun x ↦ inner ℝ (αJ x)
        (TauCeti.Manifold.mgradient I τ x + ε • TauCeti.Manifold.mgradient I η x)) := by
      have heq_ip : (fun x ↦ inner ℝ (αJ x)
          (TauCeti.Manifold.mgradient I τ x + ε • TauCeti.Manifold.mgradient I η x)) =
          fun x ↦ inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τ x) +
            ε * inner ℝ (αJ x) (TauCeti.Manifold.mgradient I η x) := by
        funext x; rw [inner_add_right, real_inner_smul_right]
      rw [heq_ip]
      exact hinner_αJ_τ_cont.add (continuous_const.mul hinner_αJ_η_cont)
    exact ((((((continuous_const.add hg_c).sqrt.mul (Real.continuous_cosh.comp hθ₀_c)).mul
        habsH0.continuous).add (hθ₀_c.mul hL_c)).sub hip1).add
      (((continuous_const.sub hg_c).sqrt.mul (Real.continuous_cosh.comp hθ_c)).mul
        habsH.continuous)).sub (hθ_c.mul hL_c) |>.add hip2
  have hF'_joint_cont : ContinuousOn (fun p : ℝ × M ↦ ‖F' p.1 p.2‖)
      (Metric.closedBall (0 : ℝ) r ×ˢ Set.univ) := by
    have hg_jc : Continuous (fun p : ℝ × M ↦ g p.1 p.2) :=
      (((hτ_grad_cont.pow 2).comp continuous_snd).add
        ((continuous_const.mul continuous_fst).mul (hinner_ητ_cont.comp continuous_snd))).add
        ((continuous_fst.pow 2).mul ((hη_grad_cont.pow 2).comp continuous_snd))
    have hg'_jc : Continuous (fun p : ℝ × M ↦ g' p.1 p.2) :=
      (continuous_const.mul (hinner_ητ_cont.comp continuous_snd)).add
        ((continuous_const.mul continuous_fst).mul ((hη_grad_cont.pow 2).comp continuous_snd))
    have hL_jc : Continuous (fun p : ℝ × M ↦ L p.1 p.2) :=
      (hΔτ_cont.comp continuous_snd).add (continuous_fst.mul (hΔη_cont.comp continuous_snd))
    have hL'_jc : Continuous (fun p : ℝ × M ↦ L' p.2) := hΔη_cont.comp continuous_snd
    have hθ₀_jc : Continuous (fun p : ℝ × M ↦ θ₀ p.1 p.2) :=
      Real.continuous_arsinh.comp (hL_jc.neg.div
        ((habsH0.continuous.comp continuous_snd).mul (continuous_const.add hg_jc).sqrt)
        fun p ↦ (mul_pos (habsH0_pos p.2) (Real.sqrt_pos.mpr (h1_add_g_pos p.1 p.2))).ne')
    have hθ_jc : ContinuousOn (fun p : ℝ × M ↦ θ p.1 p.2)
        (Metric.closedBall (0 : ℝ) r ×ˢ Set.univ) :=
      Real.continuous_arsinh.comp_continuousOn (hL_jc.continuousOn.div
        (((habsH.continuous.comp continuous_snd).mul
          (continuous_const.sub hg_jc).sqrt).continuousOn)
        fun p hp ↦ (mul_pos (habsH_pos p.2) (Real.sqrt_pos.mpr (h1_sub_g_pos p.1 hp.1 p.2))).ne')
    have hden1 : ContinuousOn (fun p : ℝ × M ↦ 2 * Real.sqrt (1 + g p.1 p.2))
        (Metric.closedBall (0 : ℝ) r ×ˢ Set.univ) :=
      (continuous_const.mul (continuous_const.add hg_jc).sqrt).continuousOn
    have hden2 : ContinuousOn (fun p : ℝ × M ↦ 2 * Real.sqrt (1 - g p.1 p.2))
        (Metric.closedBall (0 : ℝ) r ×ˢ Set.univ) :=
      (continuous_const.mul (continuous_const.sub hg_jc).sqrt).continuousOn
    refine ContinuousOn.norm ?_
    convert (((((hg'_jc.continuousOn.div₀ hden1 fun p _ ↦
        (mul_pos two_pos (Real.sqrt_pos.mpr (h1_add_g_pos p.1 p.2))).ne').fun_mul
        ((Real.continuous_cosh.comp hθ₀_jc).continuousOn)).fun_mul
        (habsH0.continuous.comp continuous_snd).continuousOn).fun_add
      (hθ₀_jc.continuousOn.fun_mul hL'_jc.continuousOn)).fun_sub
      (hinner_αH0_η_cont.comp continuous_snd).continuousOn).fun_add
      (((((hg'_jc.neg.continuousOn.div₀ hden2 fun p hp ↦
          (mul_pos two_pos (Real.sqrt_pos.mpr (h1_sub_g_pos p.1 hp.1 p.2))).ne').fun_mul
        (Real.continuous_cosh.comp_continuousOn hθ_jc)).fun_mul
        (habsH.continuous.comp continuous_snd).continuousOn).fun_sub
      (hθ_jc.fun_mul hL'_jc.continuousOn)).fun_add
      (hinner_αJ_η_cont.comp continuous_snd).continuousOn) using 2
    dsimp only [F', Function.comp_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply]; ring
  have hK_compact : IsCompact (Metric.closedBall (0 : ℝ) r ×ˢ (Set.univ : Set M)) :=
    (ProperSpace.isCompact_closedBall 0 r).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hF'_joint_cont
  have hF'_0_cont : Continuous (F' 0) := by
    have hg0 : Continuous (g 0) :=
      ((hτ_grad_cont.pow 2).add (continuous_const.mul hinner_ητ_cont)).add
        (continuous_const.mul (hη_grad_cont.pow 2))
    have hL0 : Continuous (L 0) := hΔτ_cont.add (continuous_const.mul hΔη_cont)
    have hθ₀0 : Continuous (θ₀ 0) := Real.continuous_arsinh.comp
      (hL0.neg.div (habsH0.continuous.mul (continuous_const.add hg0).sqrt)
        fun x ↦ (mul_pos (habsH0_pos x) (Real.sqrt_pos.mpr (h1_add_g_pos 0 x))).ne')
    have hθ0 : Continuous (θ 0) := Real.continuous_arsinh.comp
      (hL0.div (habsH.continuous.mul (continuous_const.sub hg0).sqrt) fun x ↦
        (mul_pos (habsH_pos x) (Real.sqrt_pos.mpr
          (h1_sub_g_pos 0 (Metric.mem_closedBall_self hr.le) x))).ne')
    have hg'0 : Continuous (g' 0) :=
      (continuous_const.mul hinner_ητ_cont).add (continuous_const.mul (hη_grad_cont.pow 2))
    convert (((((hg'0.div₀ (continuous_const.mul (continuous_const.add hg0).sqrt)
        fun x ↦ (mul_pos two_pos (Real.sqrt_pos.mpr (h1_add_g_pos 0 x))).ne').fun_mul
        (Real.continuous_cosh.comp hθ₀0)).fun_mul habsH0.continuous).fun_add
      (hθ₀0.fun_mul hΔη_cont)).fun_sub hinner_αH0_η_cont).fun_add
      ((((hg'0.neg.div₀ (continuous_const.mul (continuous_const.sub hg0).sqrt)
        fun x ↦ (mul_pos two_pos (Real.sqrt_pos.mpr
          (h1_sub_g_pos 0 (Metric.mem_closedBall_self hr.le) x))).ne').fun_mul
        (Real.continuous_cosh.comp hθ0)).fun_mul habsH.continuous).fun_sub
      (hθ0.fun_mul hΔη_cont) |>.fun_add hinner_αJ_η_cont) using 1
    funext x
    dsimp only [F', L', Function.comp_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply,
      Pi.sub_apply]; ring
  have hdiff_F : ∀ x : M, ∀ ε ∈ Metric.ball (0 : ℝ) r, HasDerivAt (F · x) (F' ε x) ε := by
    intro x ε hε
    have hε_cb : ε ∈ Metric.closedBall (0 : ℝ) r := Metric.ball_subset_closedBall hε
    have hg_d : HasDerivAt (g · x) (g' ε x) ε := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) 0 ε :=
        hasDerivAt_const ε _
      have h2 : HasDerivAt (fun s : ℝ ↦
          2 * s * inner ℝ (TauCeti.Manifold.mgradient I η x) (TauCeti.Manifold.mgradient I τ x))
          (2 * inner ℝ (TauCeti.Manifold.mgradient I η x)
            (TauCeti.Manifold.mgradient I τ x)) ε := by
        simpa using ((hasDerivAt_id ε).const_mul (2 : ℝ)).mul_const
          (inner ℝ (TauCeti.Manifold.mgradient I η x) (TauCeti.Manifold.mgradient I τ x))
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2)
          (2 * ε * ‖TauCeti.Manifold.mgradient I η x‖ ^ 2) ε := by
        simpa [pow_one] using (hasDerivAt_pow 2 ε).mul_const
          (‖TauCeti.Manifold.mgradient I η x‖ ^ 2)
      convert (h1.fun_add h2).fun_add h3 using 1
      dsimp only [g']; ring
    have hL_d : HasDerivAt (L · x) (L' x) ε := by
      have hd : HasDerivAt (fun s : ℝ ↦
          TauCeti.Manifold.laplaceBeltrami I τ x + s * TauCeti.Manifold.laplaceBeltrami I η x)
          (0 + 1 * TauCeti.Manifold.laplaceBeltrami I η x) ε :=
        (hasDerivAt_const ε (TauCeti.Manifold.laplaceBeltrami I τ x)).fun_add
          ((hasDerivAt_id ε).mul_const (TauCeti.Manifold.laplaceBeltrami I η x))
      simpa only [zero_add, one_mul] using hd
    have hA_d := hasDerivAt_cosh_arsinh_add hg_d hL_d (habsH0_pos x) (h1_add_g_pos ε x)
    have hB_d := hasDerivAt_cosh_arsinh_sub hg_d hL_d (habsH_pos x) (h1_sub_g_pos ε hε_cb x)
    have hip1_d : HasDerivAt (fun s : ℝ ↦
        inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x + s • TauCeti.Manifold.mgradient I η x))
        (inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I η x)) ε := by
      have heq_ip : (fun s : ℝ ↦ inner ℝ (αH0 x)
          (TauCeti.Manifold.mgradient I τ x + s • TauCeti.Manifold.mgradient I η x)) =
          fun s : ℝ ↦ inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x) +
            s * inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I η x) := by
        funext s; rw [inner_add_right, real_inner_smul_right]
      rw [heq_ip]
      have hd := (hasDerivAt_const ε (inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I τ x))).fun_add
        ((hasDerivAt_id ε).mul_const (inner ℝ (αH0 x) (TauCeti.Manifold.mgradient I η x)))
      convert hd using 1
      · simp only [id_eq]
      · ring
    have hip2_d : HasDerivAt (fun s : ℝ ↦
        inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τ x + s • TauCeti.Manifold.mgradient I η x))
        (inner ℝ (αJ x) (TauCeti.Manifold.mgradient I η x)) ε := by
      have heq_ip : (fun s : ℝ ↦ inner ℝ (αJ x)
          (TauCeti.Manifold.mgradient I τ x + s • TauCeti.Manifold.mgradient I η x)) =
          fun s : ℝ ↦ inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τ x) +
            s * inner ℝ (αJ x) (TauCeti.Manifold.mgradient I η x) := by
        funext s; rw [inner_add_right, real_inner_smul_right]
      rw [heq_ip]
      have hd := (hasDerivAt_const ε (inner ℝ (αJ x) (TauCeti.Manifold.mgradient I τ x))).fun_add
        ((hasDerivAt_id ε).mul_const (inner ℝ (αJ x) (TauCeti.Manifold.mgradient I η x)))
      convert hd using 1
      · simp only [id_eq]
      · ring
    convert ((hA_d.fun_sub hip1_d).fun_add hB_d).fun_add hip2_d using 1
    · funext s; dsimp only [F, θ₀, θ]; ring
    · dsimp only [F', θ₀, θ]; ring
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (Metric.ball_mem_nhds 0 hr)
    (by
      filter_upwards [Metric.ball_mem_nhds 0 hr] with ε hε
      exact (hF_cont ε hε).aestronglyMeasurable)
    ((hF_cont 0 (Metric.mem_ball_self hr)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hF'_0_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ε hε ↦ by
      simpa only [norm_norm] using hC (ε, x) ⟨Metric.ball_subset_closedBall hε, Set.mem_univ x⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall hdiff_F)).2
  have hev_eq : (fun ε : ℝ ↦ 8 * Real.pi * timelikeQLE I absH0 absH αH0 αJ
      (fun x ↦ τ x + ε * η x)) =ᶠ[nhds 0] (fun ε : ℝ ↦ ∫ x, F ε x ∂μ) := by
    filter_upwards [Metric.ball_mem_nhds 0 hr] with ε hε
    exact hqle_eq ε (Metric.ball_subset_closedBall hε)
  have hderiv_int : ∫ x, F' 0 x ∂μ =
      -∫ x, η x * TauCeti.Manifold.divergence I (timelikeCurrent I absH0 absH αH0 αJ τ) x ∂μ := by
    have hj := contMDiff_timelikeCurrent habsH0 habsH0_pos habsH habsH_pos hαH0 hαJ hτ hgrad
    have hθ₀ := contMDiff_referenceGaugeAngle habsH0 habsH0_pos hτ
    have hθ := contMDiff_timelikeSurfaceAngle habsH habsH_pos hτ hgrad
    have hibp_j := TauCeti.Manifold.integral_mul_divergence (I := I)
      (hη.of_le (by norm_num)) (HasCompactSupport.of_compactSpace η) (hj.of_le (by norm_num))
    have hgn := contMDiff_norm_sq_mgradient_inf hτ
    have hsub_pos : ∀ x, 0 < 1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := fun x ↦ by
      nlinarith [hgrad x, norm_nonneg (TauCeti.Manifold.mgradient I τ x)]
    have h1_cont : Continuous (fun x ↦
        inner ℝ (((absH0 x * Real.cosh (referenceGaugeAngle I absH0 τ x)) /
            Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
          TauCeti.Manifold.mgradient I τ x -
        ((absH x * Real.cosh (timelikeSurfaceAngle I absH τ x)) /
            Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
          TauCeti.Manifold.mgradient I τ x - αH0 x + αJ x)
          (TauCeti.Manifold.mgradient I η x)) := by
      have hc₀ := (habsH0.continuous.mul (Real.continuous_cosh.comp hθ₀.continuous)).div
        (contMDiff_sqrt_pos (contMDiff_const.add hgn) (fun x ↦
          (by positivity : 0 < 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2))).continuous
        fun x ↦ (Real.sqrt_pos.mpr
          (by positivity : 0 < 1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)).ne'
      have hc := (habsH.continuous.mul (Real.continuous_cosh.comp hθ.continuous)).div
        (contMDiff_sqrt_pos (contMDiff_const.sub hgn) hsub_pos).continuous
        fun x ↦ (Real.sqrt_pos.mpr (hsub_pos x)).ne'
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
      exact (((hc₀.mul (hinner_ητ_cont.congr fun x ↦ real_inner_comm _ _)).sub
        (hc.mul (hinner_ητ_cont.congr fun x ↦ real_inner_comm _ _))).sub
        hinner_αH0_η_cont).add hinner_αJ_η_cont
    have h2_cont : Continuous (fun x ↦
        (referenceGaugeAngle I absH0 τ x - timelikeSurfaceAngle I absH τ x) *
          TauCeti.Manifold.laplaceBeltrami I η x) :=
      (hθ₀.continuous.sub hθ.continuous).mul hΔη_cont
    have h3_cont := continuous_inner_tangent (contMDiff_mgradient_inf (hθ₀.sub hθ)).continuous
      hgrad_η.continuous
    have hF'0_eq : F' 0 = fun x ↦
        inner ℝ (((absH0 x * Real.cosh (referenceGaugeAngle I absH0 τ x)) /
            Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
          TauCeti.Manifold.mgradient I τ x -
        ((absH x * Real.cosh (timelikeSurfaceAngle I absH τ x)) /
            Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
          TauCeti.Manifold.mgradient I τ x - αH0 x + αJ x)
          (TauCeti.Manifold.mgradient I η x) +
        (referenceGaugeAngle I absH0 τ x - timelikeSurfaceAngle I absH τ x) *
          TauCeti.Manifold.laplaceBeltrami I η x := by
      funext x
      have hg0 : g 0 x = ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2 := by dsimp only [g]; ring
      have hL0 : L 0 x = TauCeti.Manifold.laplaceBeltrami I τ x := by dsimp only [L]; ring
      have hθ₀0 : θ₀ 0 x = referenceGaugeAngle I absH0 τ x := by
        dsimp only [θ₀]; rw [hg0, hL0, referenceGaugeAngle_def]
      have hθ0 : θ 0 x = timelikeSurfaceAngle I absH τ x := by
        dsimp only [θ]; rw [hg0, hL0, timelikeSurfaceAngle_def, timelikeGaugeAngle_def]
      have hg'0 : g' 0 x =
          2 * inner ℝ (TauCeti.Manifold.mgradient I τ x) (TauCeti.Manifold.mgradient I η x) := by
        dsimp only [g']; rw [real_inner_comm]; ring
      dsimp only [F']
      rw [hθ₀0, hθ0, hg0, hg'0]
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
      have hs1_ne : Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs2_ne : Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (hsub_pos x)).ne'
      field_simp [hs1_ne, hs2_ne]
      ring
    have hj_inner : (fun x ↦
        inner ℝ (((absH0 x * Real.cosh (referenceGaugeAngle I absH0 τ x)) /
            Real.sqrt (1 + ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
          TauCeti.Manifold.mgradient I τ x -
        ((absH x * Real.cosh (timelikeSurfaceAngle I absH τ x)) /
            Real.sqrt (1 - ‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)) •
          TauCeti.Manifold.mgradient I τ x - αH0 x + αJ x)
          (TauCeti.Manifold.mgradient I η x) -
        inner ℝ (TauCeti.Manifold.mgradient I
          (fun y ↦ referenceGaugeAngle I absH0 τ y - timelikeSurfaceAngle I absH τ y) x)
          (TauCeti.Manifold.mgradient I η x)) =
        fun x ↦ inner ℝ (timelikeCurrent I absH0 absH αH0 αJ τ x)
          (TauCeti.Manifold.mgradient I η x) := by
      funext x
      rw [timelikeCurrent_def]
      simp only [inner_add_left, inner_sub_left]
      ring
    have hibp_θ : ∫ x, (referenceGaugeAngle I absH0 τ x - timelikeSurfaceAngle I absH τ x) *
          TauCeti.Manifold.laplaceBeltrami I η x ∂TauCeti.riemannianVolume I M =
        -∫ x, inner ℝ (TauCeti.Manifold.mgradient I
          (fun y ↦ referenceGaugeAngle I absH0 τ y - timelikeSurfaceAngle I absH τ y) x)
          (TauCeti.Manifold.mgradient I η x) ∂TauCeti.riemannianVolume I M := by
      have h := integral_inner_mgradient_eq_neg_mul_laplace (hθ₀.sub hθ) hη
      linarith
    dsimp only [μ] at hibp_j ⊢
    rw [hF'0_eq,
      integral_add (h1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (h2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hibp_θ, ← sub_eq_add_neg,
      ← integral_sub
        (h1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (h3_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hj_inner]
    have hswap : (fun x ↦ inner ℝ (timelikeCurrent I absH0 absH αH0 αJ τ x)
        (TauCeti.Manifold.mgradient I η x)) =
        fun x ↦ mvfderiv I η x (timelikeCurrent I absH0 absH αH0 αJ τ x) := by
      funext x
      rw [real_inner_comm, TauCeti.Manifold.inner_mgradient]
    rw [hswap]
    linarith
  rw [← hderiv_int]
  exact hparam.congr_of_eventuallyEq hev_eq

omit [I.Boundaryless] [T2Space M] in
/-- **(f4) Strict positivity of `QLM^{new}`:** on a nonempty compact smooth Riemannian manifold `M`
with `0 < |H₀|`, `0 < |H|`, and `‖∇τ‖ < 1`, `0 < QLM^{new}`. -/
theorem timelikeQLM_pos [Nonempty M] (absH0 absH τ : M → ℝ)
    (habsH0 : ContMDiff I 𝓘(ℝ) ∞ absH0) (habsH0_pos : ∀ x, 0 < absH0 x)
    (habsH : ContMDiff I 𝓘(ℝ) ∞ absH) (habsH_pos : ∀ x, 0 < absH x)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hgrad : ∀ x, ‖TauCeti.Manifold.mgradient I τ x‖ < 1) :
    0 < timelikeQLM I absH0 absH τ := by
  let μ := TauCeti.riemannianVolume I M
  have hρ_cont :=
    (contMDiff_timelikeMassDensity habsH0 habsH0_pos habsH habsH_pos hτ hgrad).continuous
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hρ_cont.continuousOn
  set m := timelikeMassDensity I absH0 absH τ x₀
  have hm : 0 < m := timelikeMassDensity_pos absH0 absH τ (habsH0_pos x₀) (habsH_pos x₀).le
  have hint : m * TauCeti.riemannianTotalVolume I M ≤
      ∫ x, timelikeMassDensity I absH0 absH τ x ∂μ := by
    have hconst : ∫ _ : M, m ∂μ = m * TauCeti.riemannianTotalVolume I M := by
      rw [integral_const, smul_eq_mul, mul_comm, TauCeti.riemannianTotalVolume_def]
    rw [← hconst]
    exact integral_mono (integrable_const m)
      (hρ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun x ↦ hx₀ (Set.mem_univ x)
  have hvol_pos : 0 < TauCeti.riemannianTotalVolume I M := TauCeti.riemannianTotalVolume_pos
  rw [timelikeQLM_def]
  exact mul_pos (by positivity) (lt_of_lt_of_le (mul_pos hm hvol_pos) hint)

section SphereTwoWitness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma sqrt_sq_add_sq_sub_mul_arsinh_le {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Real.sqrt (a ^ 2 + u ^ 2) - u * Real.arsinh (u / a) ≤ a := by
  let φ : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s ^ 2) - s * Real.arsinh s
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (-Real.arsinh s) s := by
    intro s
    have hs1 : 0 < 1 + s ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
        ((2 * s) / (2 * Real.sqrt (1 + s ^ 2))) s := by
      simpa using ((hasDerivAt_pow 2 s).const_add (1 : ℝ)).sqrt hs1.ne'
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.arsinh t)
        (1 * Real.arsinh s + s * (√(1 + s ^ 2))⁻¹) s :=
      (hasDerivAt_id s).mul (Real.hasDerivAt_arsinh s)
    convert h1.sub h2 using 1
    have hsqrt_ne : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs1).ne'
    field_simp [hsqrt_ne]
    ring
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_pow 2)).sqrt.sub (continuous_id.mul Real.continuous_arsinh)
  have hφ_le_one : ∀ s : ℝ, φ s ≤ 1 := by
    intro s
    have hφ0 : φ 0 = 1 := by simp [φ]
    rcases le_or_gt s 0 with hs | hs
    · have hmono : StrictMonoOn φ (Set.Iic 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Iic 0) hφ_cont.continuousOn fun t ht ↦ ?_
        rw [interior_Iic, Set.mem_Iio] at ht
        rw [(hφ_deriv t).deriv]
        exact neg_pos.mpr (Real.arsinh_neg_iff.mpr ht)
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact hφ0.le
      · exact (hmono (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt).le.trans hφ0.le
    · have hanti : StrictAntiOn φ (Set.Ici 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici 0) hφ_cont.continuousOn fun t ht ↦ ?_
        rw [interior_Ici, Set.mem_Ioi] at ht
        rw [(hφ_deriv t).deriv]
        exact neg_neg_of_pos (Real.arsinh_pos_iff.mpr ht)
      exact (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs).le.trans hφ0.le
  have hmul : a * φ (u / a) ≤ a * 1 := mul_le_mul_of_nonneg_left (hφ_le_one (u / a)) ha.le
  have hsqrt_eq : a * Real.sqrt (1 + (u / a) ^ 2) = Real.sqrt (a ^ 2 + u ^ 2) := by
    calc a * Real.sqrt (1 + (u / a) ^ 2)
        = Real.sqrt (a ^ 2) * Real.sqrt (1 + (u / a) ^ 2) := by rw [Real.sqrt_sq ha.le]
      _ = Real.sqrt (a ^ 2 * (1 + (u / a) ^ 2)) := (Real.sqrt_mul (sq_nonneg a) _).symm
      _ = Real.sqrt (a ^ 2 + u ^ 2) := by congr 1; field_simp [ha.ne']
  have heq : a * φ (u / a) = Real.sqrt (a ^ 2 + u ^ 2) - u * Real.arsinh (u / a) := by
    dsimp only [φ]
    rw [mul_sub, hsqrt_eq]
    congr 1
    field_simp [ha.ne']
  linarith

private lemma sqrt_sq_add_sq_sub_mul_arsinh_le_of_le_of_half_le {a u : ℝ}
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 24) (hu : 1 / 2 ≤ |u|) :
    Real.sqrt (a ^ 2 + u ^ 2) - u * Real.arsinh (u / a) ≤ -11 / 24 := by
  have habs_arsinh : u * Real.arsinh (u / a) = |u| * Real.arsinh (|u| / a) := by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
    · rw [abs_of_neg hu0, neg_div, Real.arsinh_neg, neg_mul_neg]
  have hsqrt_le : Real.sqrt (a ^ 2 + u ^ 2) ≤ a + |u| := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← sq_abs u]
    nlinarith [abs_nonneg u]
  have hratio : 12 ≤ |u| / a := by
    rw [le_div_iff₀ ha_pos]
    linarith
  have hexp2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have harsinh_ge : 2 ≤ Real.arsinh (|u| / a) := by
    rw [Real.arsinh]
    have hlt : Real.exp 2 < |u| / a + Real.sqrt (1 + (|u| / a) ^ 2) := by
      linarith [Real.sqrt_nonneg (1 + (|u| / a) ^ 2)]
    exact (by simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 2) hlt).le)
  have hu_pos : 0 < |u| := by linarith
  have hprod : 2 * |u| ≤ |u| * Real.arsinh (|u| / a) := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left harsinh_ge hu_pos.le
  rw [habs_arsinh]
  linarith

/-- Laplacian of the scaled coordinate function `τ(x) = (1/2) x₀` on the round 2-sphere `S²`:
`Δ_{S²} τ = -2 τ`. -/
theorem laplaceBeltrami_sphere_two_half_coord_zero
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 2)
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (1 / 2 : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 0) x =
      -2 * ((1 / 2 : ℝ) * (x : EuclideanSpace ℝ (Fin 3)) 0) := by
  have heq : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (1 / 2 : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 0) =
      (1 / 2 : ℝ) • (MvPolynomial.sphereEval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) := by
    funext q
    simp [MvPolynomial.sphereEval_apply]
  rw [heq, TauCeti.Manifold.laplaceBeltrami_smul (𝓡 2) (1 / 2 : ℝ)
      ((MvPolynomial.contMDiff_sphereEval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ)).of_le
        (by norm_num)) x,
    MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three x, MvPolynomial.sphereEval_apply]
  simp only [MvPolynomial.eval_X]
  ring

/-- Squared gradient norm of `τ(x) = (1/2) x₀` on the round 2-sphere `S²`:
`‖∇τ(x)‖² = (1/4)(1 - x₀²)`. -/
theorem norm_sq_mgradient_sphere_two_half_coord_zero
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖TauCeti.Manifold.mgradient (𝓡 2)
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (1 / 2 : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 0) x‖ ^ 2 =
      (1 / 4 : ℝ) * (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) := by
  have heq : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (1 / 2 : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 0) =
      (1 / 2 : ℝ) • (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (q : EuclideanSpace ℝ (Fin 3)) 0) := by
    funext q
    simp
  rw [heq, TauCeti.Manifold.mgradient_smul (1 / 2 : ℝ), Pi.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow,
    ← real_inner_self_eq_norm_sq,
    PaperLib.Geometry.Riemannian.inner_mgradient_coord_sphere 0 0 x]
  simp
  ring

private lemma sphere_two_coord_zero_sq_le_one
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 ≤ 1 := by
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere x, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hnorm
  nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1),
    sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 2)]

private lemma sphere_two_coord_zero_contMDiff :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (q : EuclideanSpace ℝ (Fin 3)) 0) := by
  have heq : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (q : EuclideanSpace ℝ (Fin 3)) 0) =
      (MvPolynomial.sphereEval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) := by
    funext q; simp [MvPolynomial.sphereEval_apply]
  rw [heq]
  exact MvPolynomial.contMDiff_sphereEval _

private noncomputable def sphereTwoWitnessIntegrand
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  let τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * (y : EuclideanSpace ℝ (Fin 3)) 0
  let a₀ : ℝ := (1 / 30 : ℝ) * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2)
  let a : ℝ := (1 / 30 : ℝ) * Real.sqrt (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2)
  (Real.sqrt (a₀ ^ 2 + ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) -
    (x : EuclideanSpace ℝ (Fin 3)) 0 * Real.arsinh ((x : EuclideanSpace ℝ (Fin 3)) 0 / a₀)) +
  (Real.sqrt (a ^ 2 + ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) -
    (x : EuclideanSpace ℝ (Fin 3)) 0 * Real.arsinh ((x : EuclideanSpace ℝ (Fin 3)) 0 / a))

private lemma sphereTwoWitnessIntegrand_le
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereTwoWitnessIntegrand x ≤ 3 / 8 - (6 / 5) * ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 := by
  let τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * (y : EuclideanSpace ℝ (Fin 3)) 0
  let a₀ : ℝ := (1 / 30 : ℝ) * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2)
  let a : ℝ := (1 / 30 : ℝ) * Real.sqrt (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2)
  have hgn : ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 =
      (1 / 4 : ℝ) * (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) :=
    norm_sq_mgradient_sphere_two_half_coord_zero x
  have hgn_le : ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 ≤ 1 / 4 := by
    rw [hgn]; nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
  have ha₀_pos : 0 < a₀ := by positivity
  have ha_pos : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have ha₀_le : a₀ ≤ 1 / 24 := by
    have hsqrt : Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) ≤ 5 / 4 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
    dsimp only [a₀]; linarith
  have ha_le : a ≤ 1 / 30 := by
    have hsqrt : Real.sqrt (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by nlinarith [norm_nonneg (TauCeti.Manifold.mgradient (𝓡 2) τ x)]⟩
    dsimp only [a]; linarith
  dsimp only [sphereTwoWitnessIntegrand]
  change (Real.sqrt (a₀ ^ 2 + _) - _) + (Real.sqrt (a ^ 2 + _) - _) ≤ _
  rcases lt_or_ge |(x : EuclideanSpace ℝ (Fin 3)) 0| (1 / 2) with hlt | hge
  · have hsq_lt : ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp hlt]
    have hb0 := sqrt_sq_add_sq_sub_mul_arsinh_le ha₀_pos ((x : EuclideanSpace ℝ (Fin 3)) 0)
    have hb := sqrt_sq_add_sq_sub_mul_arsinh_le ha_pos ((x : EuclideanSpace ℝ (Fin 3)) 0)
    linarith
  · have hb0 := sqrt_sq_add_sq_sub_mul_arsinh_le_of_le_of_half_le ha₀_pos ha₀_le hge
    have hb := sqrt_sq_add_sq_sub_mul_arsinh_le_of_le_of_half_le
      ha_pos (ha_le.trans (by norm_num)) hge
    have hsq_le := sphere_two_coord_zero_sq_le_one x
    linarith

private lemma sphereTwoWitness_pointwise_eq
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun y ↦ (1 / 2 : ℝ) * (y : EuclideanSpace ℝ (Fin 3)) 0
    let absH : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun _ ↦ (1 : ℝ) / 30
    ((Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) *
        Real.cosh (referenceGaugeAngle (𝓡 2) absH τ x) * absH x +
      referenceGaugeAngle (𝓡 2) absH τ x * TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x) +
    Real.sqrt (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) *
      Real.cosh (timelikeSurfaceAngle (𝓡 2) absH τ x) * absH x) -
    timelikeSurfaceAngle (𝓡 2) absH τ x * TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x =
      sphereTwoWitnessIntegrand x := by
  intro τ absH
  have hgn : ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 =
      (1 / 4 : ℝ) * (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) :=
    norm_sq_mgradient_sphere_two_half_coord_zero x
  have hsub_pos : 0 < 1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 := by
    rw [hgn]; nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
  have hΔx : TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x = -(x : EuclideanSpace ℝ (Fin 3)) 0 := by
    rw [laplaceBeltrami_sphere_two_half_coord_zero x]; dsimp only [τ]; ring
  set r₀ : ℝ := Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2)
  set r₁ : ℝ := Real.sqrt (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2)
  set a₀ : ℝ := (1 / 30 : ℝ) * r₀
  set a : ℝ := (1 / 30 : ℝ) * r₁
  set x₀ : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 0
  have ha₀_pos : 0 < a₀ := by positivity
  have ha_pos : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.mpr hsub_pos)
  have hθ₀_eq : referenceGaugeAngle (𝓡 2) absH τ x = Real.arsinh (x₀ / a₀) := by
    rw [referenceGaugeAngle_def, hΔx, neg_neg]
  have hθ_eq : timelikeSurfaceAngle (𝓡 2) absH τ x = -Real.arsinh (x₀ / a) := by
    rw [timelikeSurfaceAngle_def, timelikeGaugeAngle_def, hΔx, neg_div, Real.arsinh_neg]
  have hterm0 : r₀ * Real.cosh (referenceGaugeAngle (𝓡 2) absH τ x) * absH x =
      Real.sqrt (a₀ ^ 2 + x₀ ^ 2) := by
    calc r₀ * Real.cosh (referenceGaugeAngle (𝓡 2) absH τ x) * absH x
        = a₀ * Real.cosh (Real.arsinh (x₀ / a₀)) := by
            rw [hθ₀_eq]; dsimp only [a₀, absH]; ring
      _ = Real.sqrt (a₀ ^ 2) * Real.sqrt (1 + (x₀ / a₀) ^ 2) := by
            rw [Real.sqrt_sq ha₀_pos.le, Real.cosh_arsinh]
      _ = Real.sqrt (a₀ ^ 2 * (1 + (x₀ / a₀) ^ 2)) :=
            (Real.sqrt_mul (sq_nonneg a₀) _).symm
      _ = Real.sqrt (a₀ ^ 2 + x₀ ^ 2) := by
            congr 1; field_simp [ha₀_pos.ne']
  have hterm : r₁ * Real.cosh (timelikeSurfaceAngle (𝓡 2) absH τ x) * absH x =
      Real.sqrt (a ^ 2 + x₀ ^ 2) := by
    calc r₁ * Real.cosh (timelikeSurfaceAngle (𝓡 2) absH τ x) * absH x
        = a * Real.cosh (Real.arsinh (x₀ / a)) := by
            rw [hθ_eq, Real.cosh_neg]; dsimp only [a, absH]; ring
      _ = Real.sqrt (a ^ 2) * Real.sqrt (1 + (x₀ / a) ^ 2) := by
            rw [Real.sqrt_sq ha_pos.le, Real.cosh_arsinh]
      _ = Real.sqrt (a ^ 2 * (1 + (x₀ / a) ^ 2)) :=
            (Real.sqrt_mul (sq_nonneg a) _).symm
      _ = Real.sqrt (a ^ 2 + x₀ ^ 2) := by
            congr 1; field_simp [ha_pos.ne']
  dsimp only [sphereTwoWitnessIntegrand]
  rw [hterm0, hterm, hΔx, hθ₀_eq, hθ_eq]
  ring

private lemma eight_pi_mul_timelikeQLE_sphere_two_witness_eq :
    let τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * (x : EuclideanSpace ℝ (Fin 3)) 0
    8 * Real.pi * timelikeQLE (𝓡 2) (fun _ ↦ (1 : ℝ) / 30) (fun _ ↦ (1 : ℝ) / 30) 0 0 τ =
      ∫ x, sphereTwoWitnessIntegrand x
        ∂TauCeti.riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro τ
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let μ := TauCeti.riemannianVolume (𝓡 2) S
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  have hgn : ∀ x, ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 =
      (1 / 4 : ℝ) * (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) :=
    norm_sq_mgradient_sphere_two_half_coord_zero
  have hgn_le : ∀ x : S, ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 ≤ 1 / 4 := fun x ↦ by
    rw [hgn x]; nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
  have hgrad : ∀ x : S, ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ < 1 := fun x ↦ by
    have hsq : ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 < 1 ^ 2 := by linarith [hgn_le x]
    nlinarith [norm_nonneg (TauCeti.Manifold.mgradient (𝓡 2) τ x)]
  have hτ_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ τ :=
    contMDiff_const.mul sphere_two_coord_zero_contMDiff
  let absH : S → ℝ := fun _ ↦ (1 : ℝ) / 30
  have habsH_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ absH := contMDiff_const
  have habsH_pos : ∀ x : S, 0 < absH x := fun _ ↦ by norm_num [absH]
  have hθ := contMDiff_timelikeSurfaceAngle habsH_smooth habsH_pos hτ_smooth hgrad
  have hθ₀ := contMDiff_referenceGaugeAngle habsH_smooth habsH_pos hτ_smooth
  have hgrad_τ := contMDiff_mgradient_inf hτ_smooth
  have hgrad_θ := contMDiff_mgradient_inf hθ
  have hgn_smooth := contMDiff_norm_sq_mgradient_inf hτ_smooth
  have hsub_pos : ∀ x : S, 0 < 1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 := fun x ↦ by
    linarith [hgn_le x]
  have h1_cont : Continuous (fun x : S ↦
      (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) *
          Real.cosh (referenceGaugeAngle (𝓡 2) absH τ x) * absH x +
        referenceGaugeAngle (𝓡 2) absH τ x * TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x) +
      Real.sqrt (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) *
        Real.cosh (timelikeSurfaceAngle (𝓡 2) absH τ x) * absH x) :=
    ((((contMDiff_sqrt_pos (contMDiff_const.add hgn_smooth) (fun x ↦
        (by positivity : 0 < 1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2))).continuous.mul
        (Real.continuous_cosh.comp hθ₀.continuous)).mul habsH_smooth.continuous).add
      (hθ₀.continuous.mul (contMDiff_laplaceBeltrami_inf hτ_smooth).continuous)).add
      (((contMDiff_sqrt_pos (contMDiff_const.sub hgn_smooth) hsub_pos).continuous.mul
        (Real.continuous_cosh.comp hθ.continuous)).mul habsH_smooth.continuous)
  have h2_cont := continuous_inner_tangent hgrad_θ.continuous hgrad_τ.continuous
  have h3_cont : Continuous (fun x : S ↦
      timelikeSurfaceAngle (𝓡 2) absH τ x * TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x) :=
    hθ.continuous.mul (contMDiff_laplaceBeltrami_inf hτ_smooth).continuous
  have hpt1 : (fun x : S ↦ (Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) *
          Real.cosh (referenceGaugeAngle (𝓡 2) absH τ x) * absH x +
        referenceGaugeAngle (𝓡 2) absH τ x * TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x -
        inner ℝ ((0 : (y : S) → TangentSpace (𝓡 2) y) x)
          (TauCeti.Manifold.mgradient (𝓡 2) τ x)) -
      (-Real.sqrt (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) *
          Real.cosh (timelikeSurfaceAngle (𝓡 2) absH τ x) * absH x -
        inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) (timelikeSurfaceAngle (𝓡 2) absH τ) x)
          (TauCeti.Manifold.mgradient (𝓡 2) τ x) -
        inner ℝ ((0 : (y : S) → TangentSpace (𝓡 2) y) x)
          (TauCeti.Manifold.mgradient (𝓡 2) τ x))) =
      fun x : S ↦ ((Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) *
          Real.cosh (referenceGaugeAngle (𝓡 2) absH τ x) * absH x +
        referenceGaugeAngle (𝓡 2) absH τ x * TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x) +
      Real.sqrt (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) *
        Real.cosh (timelikeSurfaceAngle (𝓡 2) absH τ x) * absH x) +
      inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) (timelikeSurfaceAngle (𝓡 2) absH τ) x)
        (TauCeti.Manifold.mgradient (𝓡 2) τ x) := by
    funext x
    simp only [Pi.zero_apply, inner_zero_left, sub_zero]
    ring
  rw [timelikeQLE_def, ← mul_assoc, mul_one_div_cancel (by positivity : (8 * Real.pi) ≠ 0),
    one_mul, hpt1,
    integral_add (h1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_inner_mgradient_eq_neg_mul_laplace hθ hτ_smooth, ← sub_eq_add_neg,
    ← integral_sub
      (h1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h3_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    funext sphereTwoWitness_pointwise_eq]

/-- **(g) Off-shell negativity witness on `S²`.** On the round unit 2-sphere `S² ⊂ ℝ³` with
`absH0 = absH = 1/30`, `αH0 = αJ = 0`, and `τ(x) = (1/2) x₀` (so `‖∇τ(x)‖² ≤ 1/4 < 1`), the
off-shell quasi-local energy is strictly negative: `QLE^{new} < 0`. -/
theorem timelikeQLE_sphere_two_neg_witness :
    let τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * (x : EuclideanSpace ℝ (Fin 3)) 0
    (∀ x, TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x = -2 * τ x) ∧
    (∀ x, ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 =
      (1 / 4 : ℝ) * (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2)) ∧
    (∀ x, ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ < 1) ∧
    timelikeQLE (𝓡 2) (fun _ ↦ (1 : ℝ) / 30) (fun _ ↦ (1 : ℝ) / 30) 0 0 τ < 0 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let τ : S → ℝ := fun x ↦ (1 / 2 : ℝ) * (x : EuclideanSpace ℝ (Fin 3)) 0
  let μ := TauCeti.riemannianVolume (𝓡 2) S
  have hΔ : ∀ x, TauCeti.Manifold.laplaceBeltrami (𝓡 2) τ x = -2 * τ x :=
    laplaceBeltrami_sphere_two_half_coord_zero
  have hgn : ∀ x, ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 =
      (1 / 4 : ℝ) * (1 - ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) :=
    norm_sq_mgradient_sphere_two_half_coord_zero
  have hgrad : ∀ x : S, ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ < 1 := fun x ↦ by
    have hgn_le : ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 ≤ 1 / 4 := by
      rw [hgn x]; nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
    have hsq : ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 < 1 ^ 2 := by linarith
    nlinarith [norm_nonneg (TauCeti.Manifold.mgradient (𝓡 2) τ x)]
  refine ⟨hΔ, hgn, hgrad, ?_⟩
  have hcoord_smooth := sphere_two_coord_zero_contMDiff
  have hτ_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ τ := contMDiff_const.mul hcoord_smooth
  have hI_cont : Continuous sphereTwoWitnessIntegrand := by
    have hx0 : Continuous (fun x : S ↦ (x : EuclideanSpace ℝ (Fin 3)) 0) := hcoord_smooth.continuous
    have hgn_c := (contMDiff_norm_sq_mgradient_inf hτ_smooth).continuous
    have ha₀_c : Continuous (fun x : S ↦
        (1 / 30 : ℝ) * Real.sqrt (1 + ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2)) :=
      continuous_const.mul (continuous_const.add hgn_c).sqrt
    have ha_c : Continuous (fun x : S ↦
        (1 / 30 : ℝ) * Real.sqrt (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2)) :=
      continuous_const.mul (continuous_const.sub hgn_c).sqrt
    have ha_pos : ∀ x : S,
        0 < (1 / 30 : ℝ) * Real.sqrt (1 - ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2) := fun x ↦ by
      have hgn_le : ‖TauCeti.Manifold.mgradient (𝓡 2) τ x‖ ^ 2 ≤ 1 / 4 := by
        rw [hgn x]; nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
    refine Continuous.fun_add ?_ ?_
    · exact ((ha₀_c.pow 2).fun_add (hx0.pow 2)).sqrt.fun_sub
        (hx0.fun_mul (Real.continuous_arsinh.comp (hx0.div₀ ha₀_c fun _ ↦ by positivity)))
    · exact ((ha_c.pow 2).fun_add (hx0.pow 2)).sqrt.fun_sub
        (hx0.fun_mul (Real.continuous_arsinh.comp (hx0.div₀ ha_c fun x ↦ (ha_pos x).ne')))
  let P : S → ℝ := fun x ↦ 3 / 8 - (6 / 5) * ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2
  have hP_cont : Continuous P :=
    continuous_const.sub (continuous_const.mul (hcoord_smooth.continuous.pow 2))
  have hx0_sq_int : ∫ x : S, ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 ∂μ =
      (1 / 3 : ℝ) * TauCeti.riemannianTotalVolume (𝓡 2) S := by
    dsimp only [S, μ]
    rw [PaperLib.Geometry.Riemannian.integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
      PaperLib.Geometry.Riemannian.integral_coord_sq_uniformSphereMeasure (d := 2) 0, smul_eq_mul]
    ring
  have hP_int : ∫ x : S, P x ∂μ = (-1 / 40 : ℝ) * TauCeti.riemannianTotalVolume (𝓡 2) S := by
    have hconst : ∫ _ : S, (3 / 8 : ℝ) ∂μ =
        (3 / 8 : ℝ) * TauCeti.riemannianTotalVolume (𝓡 2) S := by
      rw [integral_const, smul_eq_mul, mul_comm, TauCeti.riemannianTotalVolume_def]
    have h2 : ∫ x : S, (6 / 5 : ℝ) * ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 ∂μ =
        (6 / 5 : ℝ) * ∫ x : S, ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 ∂μ :=
      integral_const_mul _ _
    have h2_int : Integrable
        (fun x : S ↦ (6 / 5 : ℝ) * ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) μ :=
      (continuous_const.mul (hcoord_smooth.continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [P]
    rw [integral_sub (integrable_const (3 / 8 : ℝ)) h2_int, hconst, h2, hx0_sq_int]
    ring
  have hvol_pos : 0 < TauCeti.riemannianTotalVolume (𝓡 2) S :=
    PaperLib.Geometry.Riemannian.riemannianTotalVolume_sphere_pos (d := 2)
  have hint_le : ∫ x, sphereTwoWitnessIntegrand x ∂μ ≤ ∫ x, P x ∂μ :=
    integral_mono
      (hI_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      sphereTwoWitnessIntegrand_le
  have h8pi_neg : 8 * Real.pi * timelikeQLE (𝓡 2) (fun _ ↦ (1 : ℝ) / 30)
      (fun _ ↦ (1 : ℝ) / 30) 0 0 τ < 0 := by
    rw [eight_pi_mul_timelikeQLE_sphere_two_witness_eq]
    linarith [hP_int, mul_neg_of_neg_of_pos (by norm_num : (-1 / 40 : ℝ) < 0) hvol_pos]
  exact neg_of_mul_neg_right h8pi_neg (by positivity)

end SphereTwoWitness

end VariationAndPositivity

end Papers.arxiv_2407_00593
end
