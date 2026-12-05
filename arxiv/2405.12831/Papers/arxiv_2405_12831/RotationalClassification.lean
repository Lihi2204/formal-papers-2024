module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López, Adela
   Mihai, "Constant sectional curvature surfaces with a semi-symmetric non-metric connection",
   arXiv:2405.12831, https://arxiv.org/abs/2405.12831, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128795. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12831.RotationalCurvature

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Classification of Conical and Circular-Profile Rotational Surfaces

Classification of rotational surfaces about the $z$-axis in $\mathbb{R}^3$ whose unit-speed
generating curve has constant planar Frenet curvature (straight lines and circles) and whose
induced semi-symmetric non-metric (snm) sectional curvature $K$ is constant, proved under standard
Lean axioms:

1. **Straight-line profiles (`lineProfileX`, `lineProfileZ`)**: characterization of smooth
   unit-speed generating curves on $(a, b)$ with `profileCurvature = 0`, forward curvature
   formulas for circular cylinders ($K = 1 / 2$ under $\pm \partial_z$) and horizontal planes
   ($K = (1 - \langle C, \partial_z \rangle^2) / 2$ under any unit $C$), the horizontal-plane
   counterexample under $C = \partial_x$ giving $K = 1 / 2 \neq 0$, the aligned classification
   under $C = \pm \partial_z$, and the unconditional classification under arbitrary canonical
   snm-connections ($\|C\| = 1$).
2. **Circular-arc profiles (`circleProfileX`, `circleProfileZ`)**: characterization of smooth
   unit-speed generating curves on $(a, b)$ with constant nonzero `profileCurvature`, and the
   unconditional non-existence of circular-profile rotational surfaces of constant canonical snm
   sectional curvature on any nonempty open arc $(a, b)$ with $x > 0$ (covering spheres, ovaloids,
   spindle tori, and ring tori) under any canonical snm-connection ($\|C\| = 1$).

## Main declarations

* `isCanonicalSnmConnection_canonicalSnmConnection_iff`,
  `surfaceCanonicalSnmSecCurvature_zRotationalSurface_congr_on`.
* `lineProfileX`, `lineProfileZ`, `profileCurvature_lineProfile`,
  `exists_lineProfile_of_profileCurvature_eq_zero`,
  `zRotationalSurface_lineProfile_cylinder_locus`,
  `surfaceCanonicalSnmSecCurvature_zRotational_cylinder`,
  `zRotationalSurface_lineProfile_plane_locus`,
  `surfaceCanonicalSnmSecCurvature_zRotational_plane`,
  `horizontalPlane_snmSecCurvature_eq_zero_iff`,
  `surfaceCanonicalSnmSecCurvature_zRotational_plane_eq_zero_iff`,
  `zRotational_line_counterexample_unitX`.
* `zRotational_straightLine_classification_unitZ`,
  `zRotational_zero_profileCurvature_classification_unitZ`,
  `zRotational_straightLine_classification`,
  `zRotational_zero_profileCurvature_classification`.
* `circleProfileX`, `circleProfileZ`, `circleProfile_sq_add_sq`, `profileCurvature_circleProfile`,
  `exists_circleProfile_of_profileCurvature_eq_const`,
  `not_constant_curvature_zRotational_circle`,
  `not_constant_curvature_zRotational_const_nonzero_profileCurvature`.

## Source correspondence

- `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`):
  - Sec. 4 (Thm. 4.3, lines 520–539; cf. prose convention on line 485):
    `lineProfileX`, `lineProfileZ`, `exists_lineProfile_of_profileCurvature_eq_zero`,
    `surfaceCanonicalSnmSecCurvature_zRotational_cylinder`,
    `surfaceCanonicalSnmSecCurvature_zRotational_plane`, `zRotational_line_counterexample_unitX`,
    `zRotational_straightLine_classification_unitZ`, `zRotational_straightLine_classification`,
    `zRotational_zero_profileCurvature_classification`.
  - Sec. 4 (Thm. 4.4, lines 541–559):
    `circleProfileX`, `circleProfileZ`, `exists_circleProfile_of_profileCurvature_eq_const`,
    `not_constant_curvature_zRotational_circle`,
    `not_constant_curvature_zRotational_const_nonzero_profileCurvature`.

## Formalization Notes

- In `arXiv:2405.12831v1`, Theorem 4.3 (`\label{t-s}`, lines 522–539) quantifies over an arbitrary
  canonical snm-connection $\widetilde{\nabla}$ while its proof invokes Eq. `\eqref{Kgf}`, which
  uses the prose convention from line 485 that $\mathsf{C} = \partial_z$. When the generating line
  is horizontal ($\sin\theta = 0$), the rotational surface is a horizontal plane $z = c_2$, for
  which Theorem 4.1 does not force $\mathsf{C} = \pm\partial_z$: under a unit
  generator $\mathsf{C}$, its sectional curvature is the constant
  $K = (1 - \langle \mathsf{C}, \partial_z \rangle^2) / 2$, which equals $1 / 2 \neq 0$ for
  $\mathsf{C} = \partial_x$ (`zRotational_line_counterexample_unitX`). Both the aligned statement
  for $\mathsf{C} = \pm\partial_z$ (`zRotational_straightLine_classification_unitZ`) and the sharp
  unconditional classification for arbitrary $\|\mathsf{C}\| = 1$
  (`zRotational_straightLine_classification`) are proved here.
-/

public section
namespace Papers.arxiv_2405_12831

open CovariantDerivative Filter Function Manifold Module ParametricSurface Set TauCeti.Manifold
  TopologicalSpace WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Preliminary generator, congruence, and planar unit-speed ODE lemmas -/

/-- `canonicalSnmConnection C` is a canonical snm-connection if and only if `‖C‖ = 1`. -/
@[grind =] theorem isCanonicalSnmConnection_canonicalSnmConnection_iff (C : E3) :
    IsCanonicalSnmConnection (canonicalSnmConnection C) ↔ ‖C‖ = 1 := by
  rw [isCanonicalSnmConnection_iff]
  refine ⟨?_, fun hC ↦ ⟨C, hC, rfl⟩⟩
  rintro ⟨D, hD, heq⟩; suffices C = D by rwa [this]
  refine ext_inner_left ℝ fun u ↦ ?_
  have hCD := congrArg (fun cov ↦ cov (constFieldEuclid3 u) 0
      ((tangentSpaceCastModel 𝓘(ℝ, E3) 0).symm euclid3UnitX)) heq
  simp only [canonicalSnmConnection_apply, leviCivitaConnection_constFieldEuclid3_eq_zero,
    inner_constFieldEuclid3_self] at hCD
  have hCD' : ⟪u, C⟫_ℝ • euclid3UnitX = ⟪u, D⟫_ℝ • euclid3UnitX := by
    simpa using congrArg (tangentSpaceCastModel 𝓘(ℝ, E3) 0) hCD
  have hne : (euclid3UnitX : E3) ≠ 0 := fun h0 ↦ by
    have h1 := norm_euclid3UnitX; rw [h0, norm_zero] at h1; norm_num at h1
  exact smul_left_injective ℝ hne hCD'
/-- Local congruence of `surfaceCanonicalSnmSecCurvature` for unit-speed `z`-axis rotational
surfaces whose generating curves agree on `I : Opens ℝ`. -/
theorem surfaceCanonicalSnmSecCurvature_zRotationalSurface_congr_on {I : Opens ℝ}
    {x₁ z₁ x₂ z₂ : ℝ → ℝ} (hx₁ : ContDiffOn ℝ ∞ x₁ I) (hz₁ : ContDiffOn ℝ ∞ z₁ I)
    (hx₁_pos : ∀ s ∈ I, 0 < x₁ s) (hunit₁ : ∀ s ∈ I, deriv x₁ s ^ 2 + deriv z₁ s ^ 2 = 1)
    (hx₂ : ContDiffOn ℝ ∞ x₂ I) (hz₂ : ContDiffOn ℝ ∞ z₂ I)
    (hx_eq : EqOn x₁ x₂ I) (hz_eq : EqOn z₁ z₂ I)
    {hσ₁ : ContDiffOn ℝ ∞ (zRotationalSurface x₁ z₁) (rotationalDomain I)}
    {hreg₁ : ∀ q ∈ rotationalDomain I, normalCross (zRotationalSurface x₁ z₁) q ≠ 0}
    {hσ₂ : ContDiffOn ℝ ∞ (zRotationalSurface x₂ z₂) (rotationalDomain I)}
    {hreg₂ : ∀ q ∈ rotationalDomain I, normalCross (zRotationalSurface x₂ z₂) q ≠ 0}
    (C : E3) (p : rotationalDomain I) :
    surfaceCanonicalSnmSecCurvature (rotationalDomain I) (zRotationalSurface x₁ z₁) hσ₁ hreg₁ C p =
      surfaceCanonicalSnmSecCurvature (rotationalDomain I) (zRotationalSurface x₂ z₂)
        hσ₂ hreg₂ C p := by
  have hev_x : ∀ s ∈ I, x₁ =ᶠ[𝓝 s] x₂ := fun s hs ↦
    Filter.eventually_of_mem (I.isOpen.mem_nhds hs) fun r hr ↦ hx_eq hr
  have hev_z : ∀ s ∈ I, z₁ =ᶠ[𝓝 s] z₂ := fun s hs ↦
    Filter.eventually_of_mem (I.isOpen.mem_nhds hs) fun r hr ↦ hz_eq hr
  have hdx : ∀ s ∈ I, deriv x₁ s = deriv x₂ s := fun s hs ↦ (hev_x s hs).deriv_eq
  have hdz : ∀ s ∈ I, deriv z₁ s = deriv z₂ s := fun s hs ↦ (hev_z s hs).deriv_eq
  have hx₂_pos : ∀ s ∈ I, 0 < x₂ s := fun s hs ↦ hx_eq hs ▸ hx₁_pos s hs
  have hunit₂ : ∀ s ∈ I, deriv x₂ s ^ 2 + deriv z₂ s ^ 2 = 1 := fun s hs ↦ by
    rw [← hdx s hs, ← hdz s hs]; exact hunit₁ s hs
  have hs : p.1 0 ∈ I := (mem_rotationalDomain I p.1).mp p.2
  have hev_dx : deriv x₁ =ᶠ[𝓝 (p.1 0)] deriv x₂ :=
    Filter.eventually_of_mem (I.isOpen.mem_nhds hs) fun r hr ↦ hdx r hr
  have hev_dz : deriv z₁ =ᶠ[𝓝 (p.1 0)] deriv z₂ :=
    Filter.eventually_of_mem (I.isOpen.mem_nhds hs) fun r hr ↦ hdz r hr
  have hκ : profileCurvature x₁ z₁ (p.1 0) = profileCurvature x₂ z₂ (p.1 0) := by
    rw [profileCurvature_def, profileCurvature_def, hdx _ hs, hdz _ hs,
      hev_dx.deriv_eq, hev_dz.deriv_eq]
  have hc₁x : ContDiffAt ℝ 2 x₁ (p.1 0) := (hx₁.contDiffAt (I.isOpen.mem_nhds hs)).of_le (by simp)
  have hc₁z : ContDiffAt ℝ 2 z₁ (p.1 0) := (hz₁.contDiffAt (I.isOpen.mem_nhds hs)).of_le (by simp)
  have hc₂x : ContDiffAt ℝ 2 x₂ (p.1 0) := (hx₂.contDiffAt (I.isOpen.mem_nhds hs)).of_le (by simp)
  have hc₂z : ContDiffAt ℝ 2 z₂ (p.1 0) := (hz₂.contDiffAt (I.isOpen.mem_nhds hs)).of_le (by simp)
  rw [surfaceCanonicalSnmSecCurvature_zRotationalSurface_eq hx₁ hz₁ hx₁_pos hunit₁,
    surfaceCanonicalSnmSecCurvature_zRotationalSurface_eq hx₂ hz₂ hx₂_pos hunit₂,
    gaussCurvature_zRotationalSurface hc₁x hc₁z (hx₁_pos _ hs) (hunit₁ _ hs),
    gaussCurvature_zRotationalSurface hc₂x hc₂z (hx₂_pos _ hs) (hunit₂ _ hs),
    meanCurvature_zRotationalSurface hc₁x hc₁z (hx₁_pos _ hs) (hunit₁ _ hs),
    meanCurvature_zRotationalSurface hc₂x hc₂z (hx₂_pos _ hs) (hunit₂ _ hs),
    hx_eq hs, hdx _ hs, hdz _ hs, hκ]
private theorem exists_cos_sin_of_sq_add_sq_eq_one {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = u ∧ Real.sin θ = v := by
  have hu_lo : -1 ≤ u := by nlinarith [sq_nonneg v, sq_nonneg (u + 1)]
  have hu_hi : u ≤ 1 := by nlinarith [sq_nonneg v, sq_nonneg (u - 1)]
  have hsin_arccos : Real.sin (Real.arccos u) = |v| := by
    rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hv : 0 ≤ v
  · exact ⟨Real.arccos u, Real.cos_arccos hu_lo hu_hi, hsin_arccos.trans (abs_of_nonneg hv)⟩
  · exact ⟨-Real.arccos u, by rw [Real.cos_neg, Real.cos_arccos hu_lo hu_hi],
      by rw [Real.sin_neg, hsin_arccos, abs_of_neg (not_le.mp hv), neg_neg]⟩
private theorem deriv_deriv_of_unitSpeed {I : Opens ℝ} {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x I)
    (hz : ContDiffOn ℝ ∞ z I) (hunit : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1) {s : ℝ}
    (hs : s ∈ I) :
    deriv (deriv x) s = -profileCurvature x z s * deriv z s ∧
      deriv (deriv z) s = profileCurvature x z s * deriv x s := by
  have hx2 : ContDiffAt ℝ 2 x s := (hx.contDiffAt (I.isOpen.mem_nhds hs)).of_le (by simp)
  have hz2 : ContDiffAt ℝ 2 z s := (hz.contDiffAt (I.isOpen.mem_nhds hs)).of_le (by simp)
  have hd_unit : HasDerivAt (fun r ↦ deriv x r ^ 2 + deriv z r ^ 2)
      (2 * deriv x s * deriv (deriv x) s + 2 * deriv z s * deriv (deriv z) s) s := by
    convert (hx2.differentiableAt_deriv_two.hasDerivAt.pow 2).add
      (hz2.differentiableAt_deriv_two.hasDerivAt.pow 2) using 1
    push_cast; ring
  have hd_const := (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (I.isOpen.mem_nhds hs) fun r hr ↦ hunit r hr)
  have horth : 2 * deriv x s * deriv (deriv x) s + 2 * deriv z s * deriv (deriv z) s = 0 :=
    hd_unit.unique hd_const
  have hκ := profileCurvature_def x z s
  refine ⟨?_, ?_⟩
  · linear_combination -deriv (deriv x) s * hunit s hs + deriv x s * horth / 2 + deriv z s * hκ
  · linear_combination -deriv (deriv z) s * hunit s hs + deriv z s * horth / 2 - deriv x s * hκ

/-! ### Part 1: Straight-line profiles and vanishing profile curvature -/

/-- Radial coordinate `x(s) = c₁ + s cos θ` of a unit-speed straight-line profile in `ℝ²`. -/
def lineProfileX (c₁ θ s : ℝ) : ℝ := c₁ + s * Real.cos θ
/-- Function-level unfolding identity for `lineProfileX`. -/
theorem lineProfileX_def (c₁ θ : ℝ) : lineProfileX c₁ θ = fun s ↦ c₁ + s * Real.cos θ := by rfl
/-- Pointwise evaluation of `lineProfileX`. -/
@[simp, grind =] theorem lineProfileX_apply (c₁ θ s : ℝ) :
    lineProfileX c₁ θ s = c₁ + s * Real.cos θ := by rfl
/-- Height coordinate `z(s) = c₂ + s sin θ` of a unit-speed straight-line profile in `ℝ²`. -/
def lineProfileZ (c₂ θ s : ℝ) : ℝ := c₂ + s * Real.sin θ
/-- Function-level unfolding identity for `lineProfileZ`. -/
theorem lineProfileZ_def (c₂ θ : ℝ) : lineProfileZ c₂ θ = fun s ↦ c₂ + s * Real.sin θ := by rfl
/-- Pointwise evaluation of `lineProfileZ`. -/
@[simp, grind =] theorem lineProfileZ_apply (c₂ θ s : ℝ) :
    lineProfileZ c₂ θ s = c₂ + s * Real.sin θ := by rfl
/-- Smoothness of `lineProfileX c₁ θ` on any set `S`. -/
theorem contDiffOn_lineProfileX (c₁ θ : ℝ) (S : Set ℝ) : ContDiffOn ℝ ∞ (lineProfileX c₁ θ) S :=
  (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
/-- Smoothness of `lineProfileZ c₂ θ` on any set `S`. -/
theorem contDiffOn_lineProfileZ (c₂ θ : ℝ) (S : Set ℝ) : ContDiffOn ℝ ∞ (lineProfileZ c₂ θ) S :=
  (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
/-- `HasDerivAt` formula for `lineProfileX c₁ θ`. -/
theorem hasDerivAt_lineProfileX (c₁ θ s : ℝ) :
    HasDerivAt (lineProfileX c₁ θ) (Real.cos θ) s := by
  simpa [lineProfileX_def] using (hasDerivAt_id s).mul_const (Real.cos θ) |>.const_add c₁
/-- `HasDerivAt` formula for `lineProfileZ c₂ θ`. -/
theorem hasDerivAt_lineProfileZ (c₂ θ s : ℝ) :
    HasDerivAt (lineProfileZ c₂ θ) (Real.sin θ) s := by
  simpa [lineProfileZ_def] using (hasDerivAt_id s).mul_const (Real.sin θ) |>.const_add c₂
/-- Derivative of `lineProfileX c₁ θ` is `Real.cos θ`. -/
@[simp, grind =] theorem deriv_lineProfileX (c₁ θ s : ℝ) :
    deriv (lineProfileX c₁ θ) s = Real.cos θ := (hasDerivAt_lineProfileX c₁ θ s).deriv
/-- Derivative of `lineProfileZ c₂ θ` is `Real.sin θ`. -/
@[simp, grind =] theorem deriv_lineProfileZ (c₂ θ s : ℝ) :
    deriv (lineProfileZ c₂ θ) s = Real.sin θ := (hasDerivAt_lineProfileZ c₂ θ s).deriv
/-- Every `(lineProfileX c₁ θ, lineProfileZ c₂ θ)` has unit speed `x'(s)² + z'(s)² = 1`. -/
theorem deriv_lineProfileX_sq_add_deriv_lineProfileZ_sq (c₁ c₂ θ s : ℝ) :
    deriv (lineProfileX c₁ θ) s ^ 2 + deriv (lineProfileZ c₂ θ) s ^ 2 = 1 := by
  simp [Real.cos_sq_add_sin_sq]
/-- Every `(lineProfileX c₁ θ, lineProfileZ c₂ θ)` has identically zero `profileCurvature`. -/
@[simp, grind =] theorem profileCurvature_lineProfile (c₁ c₂ θ s : ℝ) :
    profileCurvature (lineProfileX c₁ θ) (lineProfileZ c₂ θ) s = 0 := by
  have hdx : deriv (lineProfileX c₁ θ) = fun _ ↦ Real.cos θ := funext (deriv_lineProfileX c₁ θ)
  have hdz : deriv (lineProfileZ c₂ θ) = fun _ ↦ Real.sin θ := funext (deriv_lineProfileZ c₂ θ)
  simp [profileCurvature_def, hdx, hdz]
/-- Every smooth unit-speed planar curve `(x, z)` on `Ioo a b` (`a < b`) with vanishing
`profileCurvature` has the straight-line form `(lineProfileX c₁ θ, lineProfileZ c₂ θ)`. -/
theorem exists_lineProfile_of_profileCurvature_eq_zero {a b : ℝ} (hab : a < b) {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hκ : ∀ s ∈ Ioo a b, profileCurvature x z s = 0) :
    ∃ c₁ c₂ θ : ℝ, ∀ s ∈ Ioo a b, x s = lineProfileX c₁ θ s ∧ z s = lineProfileZ c₂ θ s := by
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hs₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hdd : ∀ s ∈ Ioo a b, deriv (deriv x) s = 0 ∧ deriv (deriv z) s = 0 := fun s hs ↦ by
    simpa [hκ s hs] using deriv_deriv_of_unitSpeed (I := I) hx hz hunit hs
  have hdx_diff : DifferentiableOn ℝ (deriv x) (Ioo a b) :=
    (hx.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).differentiableOn (by simp)
  have hdz_diff : DifferentiableOn ℝ (deriv z) (Ioo a b) :=
    (hz.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).differentiableOn (by simp)
  obtain ⟨u, hu⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdx_diff
    fun s hs ↦ (hdd s hs).1
  obtain ⟨v, hv⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdz_diff
    fun s hs ↦ (hdd s hs).2
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one
    (show u ^ 2 + v ^ 2 = 1 by rw [← hu _ hs₀, ← hv _ hs₀]; exact hunit _ hs₀)
  have hfx_d : DifferentiableOn ℝ (fun s ↦ x s - s * Real.cos θ) (Ioo a b) :=
    (hx.differentiableOn (by simp)).sub (differentiableOn_id.mul_const _)
  have hfz_d : DifferentiableOn ℝ (fun s ↦ z s - s * Real.sin θ) (Ioo a b) :=
    (hz.differentiableOn (by simp)).sub (differentiableOn_id.mul_const _)
  obtain ⟨c₁, hc₁⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hfx_d
    fun s hs ↦ by
      change deriv _ s = 0
      exact (((hx.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
        |>.fun_sub ((hasDerivAt_id s).mul_const (Real.cos θ))
        |>.congr_deriv (by rw [hu s hs, hcos]; ring)).deriv
  obtain ⟨c₂, hc₂⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hfz_d
    fun s hs ↦ by
      change deriv _ s = 0
      exact (((hz.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
        |>.fun_sub ((hasDerivAt_id s).mul_const (Real.sin θ))
        |>.congr_deriv (by rw [hv s hs, hsin]; ring)).deriv
  exact ⟨c₁, c₂, θ, fun s hs ↦ ⟨by linarith [hc₁ s hs, lineProfileX_apply c₁ θ s],
    by linarith [hc₂ s hs, lineProfileZ_apply c₂ θ s]⟩⟩

/-! ### Part 2: Forward curvatures for cylinders and planes, and the `∂_x` counterexample -/

/-- When `Real.cos θ = 0`, `zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)` lies on the
circular cylinder `x² + y² = c₁²` around the `z`-axis. -/
theorem zRotationalSurface_lineProfile_cylinder_locus {c₁ c₂ θ : ℝ} (hcos : Real.cos θ = 0)
    (q : E2) :
    zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ) q 0 ^ 2 +
      zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ) q 1 ^ 2 = c₁ ^ 2 := by
  simp only [zRotationalSurface_apply_zero, zRotationalSurface_apply_one, lineProfileX_apply,
    hcos, mul_zero, add_zero]
  linear_combination c₁ ^ 2 * Real.cos_sq_add_sin_sq (q 1)
/-- Forward curvature of a circular cylinder (`Real.cos θ = 0`, `0 < c₁`) under `C = ±∂_z`:
its canonical snm sectional curvature is identically `1 / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_zRotational_cylinder {I : Opens ℝ} {c₁ c₂ θ : ℝ}
    (hc₁ : 0 < c₁) (hcos : Real.cos θ = 0)
    {hσ : ContDiffOn ℝ ∞ (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ))
      (rotationalDomain I)}
    {hreg : ∀ q ∈ rotationalDomain I,
      normalCross (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) q ≠ 0}
    {C : E3} (hC : C = euclid3UnitZ ∨ C = -euclid3UnitZ) (p : rotationalDomain I) :
    surfaceCanonicalSnmSecCurvature (rotationalDomain I)
      (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) hσ hreg C p = 1 / 2 := by
  have hx_pos : ∀ s ∈ I, 0 < lineProfileX c₁ θ s := fun s _ ↦ by simp [hcos, hc₁]
  have hunit : ∀ s ∈ I,
      deriv (lineProfileX c₁ θ) s ^ 2 + deriv (lineProfileZ c₂ θ) s ^ 2 = 1 :=
    fun s _ ↦ deriv_lineProfileX_sq_add_deriv_lineProfileZ_sq c₁ c₂ θ s
  have hsin_sq : Real.sin θ ^ 2 = 1 := by
    linear_combination Real.cos_sq_add_sin_sq θ - Real.cos θ * hcos
  rcases hC with rfl | rfl
  · rw [surfaceCanonicalSnmSecCurvature_zRotationalSurface_euclid3UnitZ
      (contDiffOn_lineProfileX c₁ θ I) (contDiffOn_lineProfileZ c₂ θ I) hx_pos hunit]
    simp only [deriv_lineProfileX, deriv_lineProfileZ, lineProfileX_apply,
      profileCurvature_lineProfile, hcos]
    field_simp [hc₁.ne']; linear_combination c₁ * hsin_sq
  · rw [surfaceCanonicalSnmSecCurvature_zRotationalSurface_neg_euclid3UnitZ
      (contDiffOn_lineProfileX c₁ θ I) (contDiffOn_lineProfileZ c₂ θ I) hx_pos hunit]
    simp only [deriv_lineProfileX, deriv_lineProfileZ, lineProfileX_apply,
      profileCurvature_lineProfile, hcos]
    field_simp [hc₁.ne']; linear_combination c₁ * hsin_sq
/-- When `Real.sin θ = 0`, `zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)` lies in the
horizontal plane `{y : ℝ³ | y 2 = c₂}`. -/
theorem zRotationalSurface_lineProfile_plane_locus {c₁ c₂ θ : ℝ} (hsin : Real.sin θ = 0)
    (q : E2) :
    zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ) q 2 = c₂ := by simp [hsin]
/-- Forward curvature of a horizontal-plane rotational surface (`Real.sin θ = 0`, `x > 0` on `I`)
under any unit generator `C`: its canonical snm sectional curvature is
`(1 - ⟪C, euclid3UnitZ⟫_ℝ ^ 2) / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_zRotational_plane {I : Opens ℝ} {c₁ c₂ θ : ℝ}
    (hsin : Real.sin θ = 0) (hx_pos : ∀ s ∈ I, 0 < lineProfileX c₁ θ s)
    {hσ : ContDiffOn ℝ ∞ (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ))
      (rotationalDomain I)}
    {hreg : ∀ q ∈ rotationalDomain I,
      normalCross (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) q ≠ 0}
    {C : E3} (hC : ‖C‖ = 1) (p : rotationalDomain I) :
    surfaceCanonicalSnmSecCurvature (rotationalDomain I)
      (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) hσ hreg C p =
        (1 - ⟪C, euclid3UnitZ⟫_ℝ ^ 2) / 2 := by
  have hx := contDiffOn_lineProfileX c₁ θ I; have hz := contDiffOn_lineProfileZ c₂ θ I
  have hunit : ∀ s ∈ I, deriv (lineProfileX c₁ θ) s ^ 2 + deriv (lineProfileZ c₂ θ) s ^ 2 = 1 :=
    fun s _ ↦ deriv_lineProfileX_sq_add_deriv_lineProfileZ_sq c₁ c₂ θ s
  have hs : p.1 0 ∈ I := (mem_rotationalDomain I p.1).mp p.2
  have hx2 : ContDiffAt ℝ 2 (lineProfileX c₁ θ) (p.1 0) :=
    (hx.contDiffAt (I.isOpen.mem_nhds hs)).of_le (by simp)
  have hz2 : ContDiffAt ℝ 2 (lineProfileZ c₂ θ) (p.1 0) :=
    (hz.contDiffAt (I.isOpen.mem_nhds hs)).of_le (by simp)
  have hcos_sq : Real.cos θ ^ 2 = 1 := by
    linear_combination Real.cos_sq_add_sin_sq θ - Real.sin θ * hsin
  have hN : unitNormal (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) p.1 =
      Real.cos θ • euclid3UnitZ := by
    rw [unitNormal_zRotationalSurface (hx2.differentiableAt (by norm_num))
      (hz2.differentiableAt (by norm_num)) (hx_pos _ hs) (hunit _ hs)]
    ext k; fin_cases k <;> simp [hsin]
  rw [surfaceCanonicalSnmSecCurvature_eq_of_unit_normal _ _ hσ hreg hC p,
    gaussCurvature_zRotationalSurface hx2 hz2 (hx_pos _ hs) (hunit _ hs),
    meanCurvature_zRotationalSurface hx2 hz2 (hx_pos _ hs) (hunit _ hs), hN,
    deriv_lineProfileZ, profileCurvature_lineProfile, hsin, real_inner_smul_left,
    real_inner_comm C euclid3UnitZ]
  linear_combination -⟪C, euclid3UnitZ⟫_ℝ ^ 2 * hcos_sq / 2
/-- For `‖C‖ = 1`, `(1 - ⟪C, euclid3UnitZ⟫_ℝ ^ 2) / 2 = 0` iff `C = ±euclid3UnitZ`. -/
theorem horizontalPlane_snmSecCurvature_eq_zero_iff {C : E3} (hC : ‖C‖ = 1) :
    (1 - ⟪C, euclid3UnitZ⟫_ℝ ^ 2) / 2 = 0 ↔ C = euclid3UnitZ ∨ C = -euclid3UnitZ := by
  have hC_sq : C 0 ^ 2 + C 1 ^ 2 + C 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hC
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      one_pow] using h
  rw [inner_euclid3UnitZ_right]
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have hC0 : C 0 = 0 := by nlinarith [sq_nonneg (C 0), sq_nonneg (C 1)]
  have hC1 : C 1 = 0 := by nlinarith [sq_nonneg (C 0), sq_nonneg (C 1)]
  rcases sq_eq_one_iff.mp (by linarith : C 2 ^ 2 = 1) with hC2 | hC2 <;> [left; right] <;>
    (ext k; fin_cases k <;> simp [hC0, hC1, hC2])
/-- A horizontal-plane rotational surface (`Real.sin θ = 0`, `x > 0` on `I`) under `‖C‖ = 1` has
sectional curvature `0` at `p` if and only if `C = euclid3UnitZ` or `C = -euclid3UnitZ`. -/
theorem surfaceCanonicalSnmSecCurvature_zRotational_plane_eq_zero_iff {I : Opens ℝ} {c₁ c₂ θ : ℝ}
    (hsin : Real.sin θ = 0) (hx_pos : ∀ s ∈ I, 0 < lineProfileX c₁ θ s)
    {hσ : ContDiffOn ℝ ∞ (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ))
      (rotationalDomain I)}
    {hreg : ∀ q ∈ rotationalDomain I,
      normalCross (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) q ≠ 0}
    {C : E3} (hC : ‖C‖ = 1) (p : rotationalDomain I) :
    surfaceCanonicalSnmSecCurvature (rotationalDomain I)
      (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) hσ hreg C p = 0 ↔
        C = euclid3UnitZ ∨ C = -euclid3UnitZ := by
  rw [surfaceCanonicalSnmSecCurvature_zRotational_plane hsin hx_pos hC p,
    horizontalPlane_snmSecCurvature_eq_zero_iff hC]
/-- **Counterexample for unaligned canonical snm-connections (`C = ∂_x`)**: on `I = (0, ∞)` with
`x(s) = s`, `z(s) = 0`, `zRotationalSurface x z` is a smooth regular `z`-axis rotational surface
parameterizing the punctured horizontal plane `z = 0` (`x(1) ≠ x(2)`, not a circular cylinder),
yet under `canonicalSnmConnection euclid3UnitX` its sectional curvature is identically `1 / 2 ≠ 0`.
-/
theorem zRotational_line_counterexample_unitX :
    let I : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
    let x := lineProfileX 0 0
    let z := lineProfileZ 0 0
    IsCanonicalSnmConnection (canonicalSnmConnection euclid3UnitX) ∧
      (∀ s ∈ Ioi (0 : ℝ), 0 < x s) ∧
      (∀ s ∈ Ioi (0 : ℝ), deriv x s ^ 2 + deriv z s ^ 2 = 1) ∧
      (∀ s ∈ Ioi (0 : ℝ), profileCurvature x z s = 0) ∧
      (∀ q : E2, zRotationalSurface x z q 2 = 0) ∧
      x 1 ≠ x 2 ∧
      (¬ ∃ r : ℝ, ∀ q ∈ rotationalDomain I,
        zRotationalSurface x z q 0 ^ 2 + zRotationalSurface x z q 1 ^ 2 = r ^ 2) ∧
      (∀ p : rotationalDomain I,
        surfaceCanonicalSnmSecCurvature (rotationalDomain I) (zRotationalSurface x z)
          (contDiffOn_zRotationalSurface (contDiffOn_lineProfileX 0 0 I)
            (contDiffOn_lineProfileZ 0 0 I))
          (normalCross_zRotationalSurface_ne_zero (contDiffOn_lineProfileX 0 0 I)
            (contDiffOn_lineProfileZ 0 0 I) (fun s hs ↦ by simpa [I, x] using hs)
            (fun s _ ↦ deriv_lineProfileX_sq_add_deriv_lineProfileZ_sq 0 0 0 s))
          euclid3UnitX p = 1 / 2) ∧
      ((1 / 2 : ℝ) ≠ 0) := by
  dsimp only
  refine ⟨isCanonicalSnmConnection_canonicalSnmConnection norm_euclid3UnitX,
    fun s hs ↦ by simpa using hs,
    fun s _ ↦ deriv_lineProfileX_sq_add_deriv_lineProfileZ_sq 0 0 0 s,
    fun s _ ↦ profileCurvature_lineProfile 0 0 0 s,
    zRotationalSurface_lineProfile_plane_locus Real.sin_zero,
    by norm_num [lineProfileX_apply], ?_, ?_, by norm_num⟩
  · rintro ⟨r, hr⟩
    have h1 := hr (toLp 2 ![1, 0])
      ((toLp_mem_rotationalDomain ⟨Ioi 0, isOpen_Ioi⟩ 1 0).mpr (by norm_num))
    have h2 := hr (toLp 2 ![2, 0])
      ((toLp_mem_rotationalDomain ⟨Ioi 0, isOpen_Ioi⟩ 2 0).mpr (by norm_num))
    simp at h1 h2; linarith
  · intro p
    rw [surfaceCanonicalSnmSecCurvature_zRotational_plane (I := ⟨Ioi 0, isOpen_Ioi⟩) Real.sin_zero
      (fun s hs ↦ by simpa using hs) norm_euclid3UnitX p, inner_euclid3UnitZ_right]
    simp

/-! ### Part 3: Classification of constant-curvature conical rotational surfaces -/

private theorem linear_coeff_eq_zero_on_Ioo {a b A B : ℝ} (hab : a < b)
    (h : ∀ s ∈ Ioo a b, A * s + B = 0) : A = 0 ∧ B = 0 := by
  have h1 := h ((2 * a + b) / 3) ⟨by linarith, by linarith⟩
  have h2 := h ((a + 2 * b) / 3) ⟨by linarith, by linarith⟩
  have hA : A = 0 := by nlinarith
  exact ⟨hA, by rw [hA, zero_mul, zero_add] at h1; exact h1⟩
/-- **Classification of constant-curvature straight-line rotational surfaces under `C = ±∂_z`**:
if `zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)` on `Ioo a b` (`a < b`) with `x > 0`
has constant sectional curvature `K` under `C = ±euclid3UnitZ`, then either `Real.cos θ = 0`,
`0 < c₁`, and `K = 1 / 2` (circular cylinder), or `Real.sin θ = 0` and `K = 0` (horizontal plane).
-/
theorem zRotational_straightLine_classification_unitZ {a b c₁ c₂ θ : ℝ} (hab : a < b)
    (hx_pos : ∀ s ∈ Ioo a b, 0 < lineProfileX c₁ θ s)
    {hσ : ContDiffOn ℝ ∞ (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ))
      (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)}
    {hreg : ∀ q ∈ rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      normalCross (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) q ≠ 0}
    {C : E3} (hC : C = euclid3UnitZ ∨ C = -euclid3UnitZ) {K : ℝ}
    (hK : ∀ p : rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      surfaceCanonicalSnmSecCurvature (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)
        (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) hσ hreg C p = K) :
    (Real.cos θ = 0 ∧ 0 < c₁ ∧ K = 1 / 2 ∧
        ∀ q : E2, zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ) q 0 ^ 2 +
          zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ) q 1 ^ 2 = c₁ ^ 2) ∨
      (Real.sin θ = 0 ∧ K = 0 ∧
        ∀ q : E2, zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ) q 2 = c₂) := by
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hx := contDiffOn_lineProfileX c₁ θ I; have hz := contDiffOn_lineProfileZ c₂ θ I
  have hunit : ∀ s ∈ I, deriv (lineProfileX c₁ θ) s ^ 2 + deriv (lineProfileZ c₂ θ) s ^ 2 = 1 :=
    fun s _ ↦ deriv_lineProfileX_sq_add_deriv_lineProfileZ_sq c₁ c₂ θ s
  have hcoeff : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      (2 * K - Real.sin θ ^ 2) * Real.cos θ = 0 ∧
      (2 * K - Real.sin θ ^ 2) * c₁ + τ * (Real.sin θ * Real.cos θ) = 0 := by
    rcases hC with rfl | rfl
    · refine ⟨1, Or.inl rfl, linear_coeff_eq_zero_on_Ioo hab fun s hs ↦ ?_⟩
      have hKgf := hK ⟨toLp 2 ![s, 0], (toLp_mem_rotationalDomain I s 0).mpr hs⟩
      have hxp : lineProfileX c₁ θ s ≠ 0 := (hx_pos s hs).ne'
      rw [surfaceCanonicalSnmSecCurvature_zRotationalSurface_euclid3UnitZ hx hz hx_pos hunit]
        at hKgf
      dsimp at hKgf; field_simp [hxp] at hKgf
      simp only [deriv_lineProfileX, deriv_lineProfileZ, profileCurvature_lineProfile,
        lineProfileX_apply] at hKgf
      linarith
    · refine ⟨-1, Or.inr rfl, linear_coeff_eq_zero_on_Ioo hab fun s hs ↦ ?_⟩
      have hKgf := hK ⟨toLp 2 ![s, 0], (toLp_mem_rotationalDomain I s 0).mpr hs⟩
      have hxp : lineProfileX c₁ θ s ≠ 0 := (hx_pos s hs).ne'
      rw [surfaceCanonicalSnmSecCurvature_zRotationalSurface_neg_euclid3UnitZ hx hz hx_pos hunit]
        at hKgf
      dsimp at hKgf; field_simp [hxp] at hKgf
      simp only [deriv_lineProfileX, deriv_lineProfileZ, profileCurvature_lineProfile,
        lineProfileX_apply] at hKgf
      linarith
  obtain ⟨τ, hτ, hA, hB⟩ := hcoeff
  by_cases hcos : Real.cos θ = 0
  · left
    have hc₁ : 0 < c₁ := by simpa [hcos] using hx_pos ((a + b) / 2) ⟨by linarith, by linarith⟩
    have hsin_sq : Real.sin θ ^ 2 = 1 := by
      linear_combination Real.cos_sq_add_sin_sq θ - Real.cos θ * hcos
    rw [hcos, mul_zero, mul_zero, add_zero, hsin_sq] at hB
    exact ⟨hcos, hc₁, by nlinarith [hc₁], zRotationalSurface_lineProfile_cylinder_locus hcos⟩
  · right
    have h2K : 2 * K - Real.sin θ ^ 2 = 0 := (mul_eq_zero.mp hA).resolve_right hcos
    rw [h2K, zero_mul, zero_add] at hB
    have hτ_ne : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
    have hsin : Real.sin θ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left hτ_ne)).resolve_right hcos
    exact ⟨hsin, by rw [hsin] at h2K; linarith, zRotationalSurface_lineProfile_plane_locus hsin⟩
/-- **Unconditional classification of constant-curvature straight-line rotational surfaces**:
for any canonical snm-connection (`‖C‖ = 1`), if
`zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)` on `Ioo a b` (`a < b`) with `x > 0`
has constant sectional curvature `K`, then either `Real.cos θ = 0`, `0 < c₁`, `C = ±euclid3UnitZ`,
and `K = 1 / 2` (circular cylinder), or `Real.sin θ = 0` and
`K = (1 - ⟪C, euclid3UnitZ⟫_ℝ ^ 2) / 2 ∈ [0, 1 / 2]` (horizontal plane). -/
theorem zRotational_straightLine_classification {a b c₁ c₂ θ : ℝ} (hab : a < b)
    (hx_pos : ∀ s ∈ Ioo a b, 0 < lineProfileX c₁ θ s)
    {hσ : ContDiffOn ℝ ∞ (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ))
      (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)}
    {hreg : ∀ q ∈ rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      normalCross (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) q ≠ 0}
    {C : E3} (hC : ‖C‖ = 1) {K : ℝ}
    (hK : ∀ p : rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      surfaceCanonicalSnmSecCurvature (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)
        (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ)) hσ hreg C p = K) :
    (Real.cos θ = 0 ∧ 0 < c₁ ∧ (C = euclid3UnitZ ∨ C = -euclid3UnitZ) ∧ K = 1 / 2 ∧
        ∀ q : E2, zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ) q 0 ^ 2 +
          zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ) q 1 ^ 2 = c₁ ^ 2) ∨
      (Real.sin θ = 0 ∧ K = (1 - ⟪C, euclid3UnitZ⟫_ℝ ^ 2) / 2 ∧ 0 ≤ K ∧ K ≤ 1 / 2 ∧
        ∀ q : E2, zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ) q 2 = c₂) := by
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hx := contDiffOn_lineProfileX c₁ θ I; have hz := contDiffOn_lineProfileZ c₂ θ I
  have hunit : ∀ s ∈ I, deriv (lineProfileX c₁ θ) s ^ 2 + deriv (lineProfileZ c₂ θ) s ^ 2 = 1 :=
    fun s _ ↦ deriv_lineProfileX_sq_add_deriv_lineProfileZ_sq c₁ c₂ θ s
  rcases constant_curvature_zRotationalSurface_plane_or_parallel (I := I) isPreconnected_Ioo
      (nonempty_Ioo.mpr hab) hx hz hx_pos hunit hC hK with
    ⟨⟨z₀, hz₀, -⟩, hK_eq, hK_lo, hK_hi⟩ | hC_par
  · right
    have hsin : Real.sin θ = 0 :=
      (linear_coeff_eq_zero_on_Ioo (A := Real.sin θ) (B := c₂ - z₀) hab fun s hs ↦ by
        have h := hz₀ s hs; simp only [lineProfileZ_apply] at h; linarith).1
    exact ⟨hsin, hK_eq, hK_lo, hK_hi, zRotationalSurface_lineProfile_plane_locus hsin⟩
  · rcases zRotational_straightLine_classification_unitZ hab hx_pos hC_par hK with
      ⟨hcos, hc₁, hK_half, hcyl⟩ | ⟨hsin, hK0, hpl⟩
    · exact Or.inl ⟨hcos, hc₁, hC_par, hK_half, hcyl⟩
    · right
      have hK_eq : K = (1 - ⟪C, euclid3UnitZ⟫_ℝ ^ 2) / 2 := by
        rw [hK0, eq_comm, horizontalPlane_snmSecCurvature_eq_zero_iff hC]; exact hC_par
      exact ⟨hsin, hK_eq, by linarith, by linarith, hpl⟩
/-- **Unconditional classification of constant-curvature rotational surfaces with
`profileCurvature = 0`**: for any canonical snm-connection (`‖C‖ = 1`), any smooth unit-speed
`(x, z)` on `Ioo a b` (`a < b`) with `x > 0` and `profileCurvature x z = 0` whose rotational
surface has constant sectional curvature `K` yields either a circular cylinder with
`C = ±euclid3UnitZ` and `K = 1 / 2`, or a horizontal plane with
`K = (1 - ⟪C, euclid3UnitZ⟫_ℝ ^ 2) / 2 ∈ [0, 1 / 2]`. -/
theorem zRotational_zero_profileCurvature_classification {a b : ℝ} (hab : a < b) {x z : ℝ → ℝ}
    (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (hx_pos : ∀ s ∈ Ioo a b, 0 < x s)
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hκ : ∀ s ∈ Ioo a b, profileCurvature x z s = 0)
    {hσ : ContDiffOn ℝ ∞ (zRotationalSurface x z) (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)}
    {hreg : ∀ q ∈ rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      normalCross (zRotationalSurface x z) q ≠ 0}
    {C : E3} (hC : ‖C‖ = 1) {K : ℝ}
    (hK : ∀ p : rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      surfaceCanonicalSnmSecCurvature (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)
        (zRotationalSurface x z) hσ hreg C p = K) :
    (∃ c₁ : ℝ, 0 < c₁ ∧ (∀ s ∈ Ioo a b, x s = c₁) ∧
        (C = euclid3UnitZ ∨ C = -euclid3UnitZ) ∧ K = 1 / 2 ∧
        ∀ q ∈ rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
          zRotationalSurface x z q 0 ^ 2 + zRotationalSurface x z q 1 ^ 2 = c₁ ^ 2) ∨
      ((∃ c₂ : ℝ, (∀ s ∈ Ioo a b, z s = c₂) ∧
          ∀ q ∈ rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩, zRotationalSurface x z q 2 = c₂) ∧
        K = (1 - ⟪C, euclid3UnitZ⟫_ℝ ^ 2) / 2 ∧ 0 ≤ K ∧ K ≤ 1 / 2) := by
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  obtain ⟨c₁, c₂, θ, hxz⟩ := exists_lineProfile_of_profileCurvature_eq_zero hab hx hz hunit hκ
  have hx_eq : EqOn x (lineProfileX c₁ θ) I := fun s hs ↦ (hxz s hs).1
  have hz_eq : EqOn z (lineProfileZ c₂ θ) I := fun s hs ↦ (hxz s hs).2
  have hl_pos : ∀ s ∈ Ioo a b, 0 < lineProfileX c₁ θ s := fun s hs ↦ hx_eq hs ▸ hx_pos s hs
  have hl_unit : ∀ s ∈ I,
      deriv (lineProfileX c₁ θ) s ^ 2 + deriv (lineProfileZ c₂ θ) s ^ 2 = 1 :=
    fun s _ ↦ deriv_lineProfileX_sq_add_deriv_lineProfileZ_sq c₁ c₂ θ s
  have hK' : ∀ p : rotationalDomain I,
      surfaceCanonicalSnmSecCurvature (rotationalDomain I)
        (zRotationalSurface (lineProfileX c₁ θ) (lineProfileZ c₂ θ))
        (contDiffOn_zRotationalSurface (contDiffOn_lineProfileX c₁ θ I)
          (contDiffOn_lineProfileZ c₂ θ I))
        (normalCross_zRotationalSurface_ne_zero (contDiffOn_lineProfileX c₁ θ I)
          (contDiffOn_lineProfileZ c₂ θ I) hl_pos hl_unit) C p = K := fun p ↦ by
    rw [← surfaceCanonicalSnmSecCurvature_zRotationalSurface_congr_on (I := I) hx hz hx_pos hunit
      (contDiffOn_lineProfileX c₁ θ I) (contDiffOn_lineProfileZ c₂ θ I) hx_eq hz_eq
      (hσ₁ := hσ) (hreg₁ := hreg) C p, hK p]
  rcases zRotational_straightLine_classification hab hl_pos hC hK' with
    ⟨hcos, hc₁, hC_par, hK_half, hcyl⟩ | ⟨hsin, hK_eq, hK_lo, hK_hi, -⟩
  · left
    refine ⟨c₁, hc₁, fun s hs ↦ by simp [hx_eq hs, hcos], hC_par, hK_half, fun q hq ↦ ?_⟩
    have hxq : x (q 0) = lineProfileX c₁ θ (q 0) := hx_eq ((mem_rotationalDomain I q).mp hq)
    have hc := hcyl q
    simp only [zRotationalSurface_apply_zero, zRotationalSurface_apply_one] at hc ⊢
    rwa [hxq]
  · right
    refine ⟨⟨c₂, fun s hs ↦ by simp [hz_eq hs, hsin], fun q hq ↦ ?_⟩, hK_eq, hK_lo, hK_hi⟩
    have hzq : z (q 0) = lineProfileZ c₂ θ (q 0) := hz_eq ((mem_rotationalDomain I q).mp hq)
    simp [zRotationalSurface_apply_two, hzq, hsin]
/-- **Aligned classification of constant-curvature rotational surfaces with `profileCurvature = 0`**
under `C = ±euclid3UnitZ`. -/
theorem zRotational_zero_profileCurvature_classification_unitZ {a b : ℝ} (hab : a < b)
    {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo a b))
    (hx_pos : ∀ s ∈ Ioo a b, 0 < x s)
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hκ : ∀ s ∈ Ioo a b, profileCurvature x z s = 0)
    {hσ : ContDiffOn ℝ ∞ (zRotationalSurface x z) (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)}
    {hreg : ∀ q ∈ rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      normalCross (zRotationalSurface x z) q ≠ 0}
    {C : E3} (hC : C = euclid3UnitZ ∨ C = -euclid3UnitZ) {K : ℝ}
    (hK : ∀ p : rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      surfaceCanonicalSnmSecCurvature (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)
        (zRotationalSurface x z) hσ hreg C p = K) :
    (∃ c₁ : ℝ, 0 < c₁ ∧ (∀ s ∈ Ioo a b, x s = c₁) ∧ K = 1 / 2 ∧
        ∀ q ∈ rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
          zRotationalSurface x z q 0 ^ 2 + zRotationalSurface x z q 1 ^ 2 = c₁ ^ 2) ∨
      ((∃ c₂ : ℝ, (∀ s ∈ Ioo a b, z s = c₂) ∧
          ∀ q ∈ rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩, zRotationalSurface x z q 2 = c₂) ∧
        K = 0) := by
  have hC_norm : ‖C‖ = 1 := by rcases hC with rfl | rfl <;> simp
  rcases zRotational_zero_profileCurvature_classification hab hx hz hx_pos hunit hκ hC_norm hK with
    ⟨c₁, hc₁, hx_c, -, hK_half, hcyl⟩ | ⟨hpl, hK_eq, -, -⟩
  · exact Or.inl ⟨c₁, hc₁, hx_c, hK_half, hcyl⟩
  · exact Or.inr ⟨hpl, hK_eq.trans ((horizontalPlane_snmSecCurvature_eq_zero_iff hC_norm).mpr hC)⟩

/-! ### Part 4: Circular-arc profiles and non-existence of constant snm-curvature -/

/-- Radial coordinate `x(s) = c₁ + r cos(ε s / r + φ₀)` of a unit-speed circular profile in `ℝ²`. -/
def circleProfileX (c₁ r ε φ₀ s : ℝ) : ℝ := c₁ + r * Real.cos (ε * s / r + φ₀)
/-- Function-level unfolding identity for `circleProfileX`. -/
theorem circleProfileX_def (c₁ r ε φ₀ : ℝ) :
    circleProfileX c₁ r ε φ₀ = fun s ↦ c₁ + r * Real.cos (ε * s / r + φ₀) := by rfl
/-- Pointwise evaluation of `circleProfileX`. -/
@[simp, grind =] theorem circleProfileX_apply (c₁ r ε φ₀ s : ℝ) :
    circleProfileX c₁ r ε φ₀ s = c₁ + r * Real.cos (ε * s / r + φ₀) := by rfl
/-- Height coordinate `z(s) = c₂ + r sin(ε s / r + φ₀)` of a unit-speed circular profile in `ℝ²`. -/
def circleProfileZ (c₂ r ε φ₀ s : ℝ) : ℝ := c₂ + r * Real.sin (ε * s / r + φ₀)
/-- Function-level unfolding identity for `circleProfileZ`. -/
theorem circleProfileZ_def (c₂ r ε φ₀ : ℝ) :
    circleProfileZ c₂ r ε φ₀ = fun s ↦ c₂ + r * Real.sin (ε * s / r + φ₀) := by rfl
/-- Pointwise evaluation of `circleProfileZ`. -/
@[simp, grind =] theorem circleProfileZ_apply (c₂ r ε φ₀ s : ℝ) :
    circleProfileZ c₂ r ε φ₀ s = c₂ + r * Real.sin (ε * s / r + φ₀) := by rfl
/-- Smoothness of `circleProfileX c₁ r ε φ₀` on any set `S`. -/
theorem contDiffOn_circleProfileX (c₁ r ε φ₀ : ℝ) (S : Set ℝ) :
    ContDiffOn ℝ ∞ (circleProfileX c₁ r ε φ₀) S :=
  (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp
    (((contDiff_const.mul contDiff_id).div_const r).add contDiff_const)))).contDiffOn
/-- Smoothness of `circleProfileZ c₂ r ε φ₀` on any set `S`. -/
theorem contDiffOn_circleProfileZ (c₂ r ε φ₀ : ℝ) (S : Set ℝ) :
    ContDiffOn ℝ ∞ (circleProfileZ c₂ r ε φ₀) S :=
  (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
    (((contDiff_const.mul contDiff_id).div_const r).add contDiff_const)))).contDiffOn
/-- `(circleProfileX, circleProfileZ)` lies on the circle of center `(c₁, c₂)` and radius `r`. -/
theorem circleProfile_sq_add_sq (c₁ c₂ r ε φ₀ s : ℝ) :
    (circleProfileX c₁ r ε φ₀ s - c₁) ^ 2 + (circleProfileZ c₂ r ε φ₀ s - c₂) ^ 2 = r ^ 2 := by
  simp only [circleProfileX_apply, circleProfileZ_apply, add_sub_cancel_left]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (ε * s / r + φ₀)
private theorem hasDerivAt_circleAngle {r : ℝ} (ε φ₀ s : ℝ) :
    HasDerivAt (fun t ↦ ε * t / r + φ₀) (ε / r) s := by
  simpa [mul_one] using (((hasDerivAt_id s).const_mul ε).div_const r).add_const φ₀
/-- `HasDerivAt` formula for `circleProfileX c₁ r ε φ₀` when `r ≠ 0`. -/
theorem hasDerivAt_circleProfileX (c₁ : ℝ) {r : ℝ} (hr : r ≠ 0) (ε φ₀ s : ℝ) :
    HasDerivAt (circleProfileX c₁ r ε φ₀) (-ε * Real.sin (ε * s / r + φ₀)) s := by
  rw [circleProfileX_def]
  refine (((hasDerivAt_circleAngle ε φ₀ s).cos.const_mul r).const_add c₁).congr_deriv ?_
  generalize ε * s / r + φ₀ = α; field_simp [hr]
/-- `HasDerivAt` formula for `circleProfileZ c₂ r ε φ₀` when `r ≠ 0`. -/
theorem hasDerivAt_circleProfileZ (c₂ : ℝ) {r : ℝ} (hr : r ≠ 0) (ε φ₀ s : ℝ) :
    HasDerivAt (circleProfileZ c₂ r ε φ₀) (ε * Real.cos (ε * s / r + φ₀)) s := by
  rw [circleProfileZ_def]
  refine (((hasDerivAt_circleAngle ε φ₀ s).sin.const_mul r).const_add c₂).congr_deriv ?_
  generalize ε * s / r + φ₀ = α; field_simp [hr]
/-- Derivative of `circleProfileX c₁ r ε φ₀` when `r ≠ 0`. -/
theorem deriv_circleProfileX (c₁ : ℝ) {r : ℝ} (hr : r ≠ 0) (ε φ₀ s : ℝ) :
    deriv (circleProfileX c₁ r ε φ₀) s = -ε * Real.sin (ε * s / r + φ₀) :=
  (hasDerivAt_circleProfileX c₁ hr ε φ₀ s).deriv
/-- Derivative of `circleProfileZ c₂ r ε φ₀` when `r ≠ 0`. -/
theorem deriv_circleProfileZ (c₂ : ℝ) {r : ℝ} (hr : r ≠ 0) (ε φ₀ s : ℝ) :
    deriv (circleProfileZ c₂ r ε φ₀) s = ε * Real.cos (ε * s / r + φ₀) :=
  (hasDerivAt_circleProfileZ c₂ hr ε φ₀ s).deriv
/-- When `r ≠ 0` and `ε = ±1`, `(circleProfileX, circleProfileZ)` has unit speed `x'² + z'² = 1`. -/
theorem deriv_circleProfileX_sq_add_deriv_circleProfileZ_sq (c₁ c₂ : ℝ) {r ε : ℝ} (hr : r ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (φ₀ s : ℝ) :
    deriv (circleProfileX c₁ r ε φ₀) s ^ 2 + deriv (circleProfileZ c₂ r ε φ₀) s ^ 2 = 1 := by
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [deriv_circleProfileX c₁ hr, deriv_circleProfileZ c₂ hr]
  linear_combination ε ^ 2 * Real.sin_sq_add_cos_sq (ε * s / r + φ₀) + hε_sq
/-- When `r ≠ 0` and `ε = ±1`, `(circleProfileX, circleProfileZ)` has constant signed
`profileCurvature` equal to `ε / r`. -/
theorem profileCurvature_circleProfile (c₁ c₂ : ℝ) {r ε : ℝ} (hr : r ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (φ₀ s : ℝ) :
    profileCurvature (circleProfileX c₁ r ε φ₀) (circleProfileZ c₂ r ε φ₀) s = ε / r := by
  have hε3 : ε ^ 3 = ε := by rcases hε with rfl | rfl <;> norm_num
  have hdx : deriv (circleProfileX c₁ r ε φ₀) = fun t ↦ -ε * Real.sin (ε * t / r + φ₀) :=
    funext (deriv_circleProfileX c₁ hr ε φ₀)
  have hdz : deriv (circleProfileZ c₂ r ε φ₀) = fun t ↦ ε * Real.cos (ε * t / r + φ₀) :=
    funext (deriv_circleProfileZ c₂ hr ε φ₀)
  have hddx : deriv (deriv (circleProfileX c₁ r ε φ₀)) s =
      -(ε ^ 2 / r) * Real.cos (ε * s / r + φ₀) := by
    rw [hdx]
    refine (((hasDerivAt_circleAngle ε φ₀ s).sin.const_mul (-ε)).congr_deriv ?_).deriv
    generalize ε * s / r + φ₀ = α; field_simp [hr]
  have hddz : deriv (deriv (circleProfileZ c₂ r ε φ₀)) s =
      -(ε ^ 2 / r) * Real.sin (ε * s / r + φ₀) := by
    rw [hdz]
    refine (((hasDerivAt_circleAngle ε φ₀ s).cos.const_mul ε).congr_deriv ?_).deriv
    generalize ε * s / r + φ₀ = α; field_simp [hr]
  rw [profileCurvature_def, hddx, hddz, deriv_circleProfileX c₁ hr, deriv_circleProfileZ c₂ hr]
  have hsc := Real.sin_sq_add_cos_sq (ε * s / r + φ₀)
  generalize Real.sin (ε * s / r + φ₀) = sn, Real.cos (ε * s / r + φ₀) = cs at hsc ⊢
  field_simp [hr]; linear_combination ε ^ 3 * hsc + hε3
/-- Every smooth unit-speed planar curve `(x, z)` on `Ioo a b` (`a < b`) with constant nonzero
`profileCurvature x z s = κ₀` (`κ₀ ≠ 0`) has the circular-arc form
`(circleProfileX c₁ r ε φ₀, circleProfileZ c₂ r ε φ₀)` with `r = |κ₀|⁻¹ > 0` and `κ₀ = ε / r`. -/
theorem exists_circleProfile_of_profileCurvature_eq_const {a b κ₀ : ℝ} (hab : a < b)
    (hκ₀ : κ₀ ≠ 0) {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b))
    (hz : ContDiffOn ℝ ∞ z (Ioo a b)) (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hκ : ∀ s ∈ Ioo a b, profileCurvature x z s = κ₀) :
    ∃ c₁ c₂ r ε φ₀ : ℝ, 0 < r ∧ (ε = 1 ∨ ε = -1) ∧ r = |κ₀|⁻¹ ∧ κ₀ = ε / r ∧
      ∀ s ∈ Ioo a b, x s = circleProfileX c₁ r ε φ₀ s ∧ z s = circleProfileZ c₂ r ε φ₀ s := by
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hdd : ∀ s ∈ Ioo a b,
      deriv (deriv x) s = -κ₀ * deriv z s ∧ deriv (deriv z) s = κ₀ * deriv x s := fun s hs ↦ by
    simpa [hκ s hs] using deriv_deriv_of_unitSpeed (I := I) hx hz hunit hs
  have hdx_diff : DifferentiableOn ℝ (deriv x) (Ioo a b) :=
    (hx.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).differentiableOn (by simp)
  have hdz_diff : DifferentiableOn ℝ (deriv z) (Ioo a b) :=
    (hz.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).differentiableOn (by simp)
  have hcx_d : DifferentiableOn ℝ (fun s ↦ x s - deriv z s / κ₀) (Ioo a b) :=
    (hx.differentiableOn (by simp)).sub (hdz_diff.div_const κ₀)
  have hcz_d : DifferentiableOn ℝ (fun s ↦ z s + deriv x s / κ₀) (Ioo a b) :=
    (hz.differentiableOn (by simp)).add (hdx_diff.div_const κ₀)
  obtain ⟨c₁, hc₁⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hcx_d
    fun s hs ↦ by
      change deriv _ s = 0
      have hx2 : ContDiffAt ℝ 2 x s := (hx.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp)
      have hz2 : ContDiffAt ℝ 2 z s := (hz.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp)
      exact (((hx2.differentiableAt (by norm_num)).hasDerivAt.fun_sub
        (hz2.differentiableAt_deriv_two.hasDerivAt.div_const κ₀)).congr_deriv
          (by rw [(hdd s hs).2]; field_simp [hκ₀]; ring)).deriv
  obtain ⟨c₂, hc₂⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hcz_d
    fun s hs ↦ by
      change deriv _ s = 0
      have hx2 : ContDiffAt ℝ 2 x s := (hx.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp)
      have hz2 : ContDiffAt ℝ 2 z s := (hz.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp)
      exact (((hz2.differentiableAt (by norm_num)).hasDerivAt.fun_add
        (hx2.differentiableAt_deriv_two.hasDerivAt.div_const κ₀)).congr_deriv
          (by rw [(hdd s hs).1]; field_simp [hκ₀]; ring)).deriv
  let r : ℝ := |κ₀|⁻¹
  have hr : 0 < r := inv_pos.mpr (abs_pos.mpr hκ₀)
  let ε : ℝ := if 0 < κ₀ then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
  have hε_sq : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  have hκ_eq : κ₀ = ε / r := by
    dsimp [r, ε]; split_ifs with hp
    · rw [abs_of_pos hp, div_inv_eq_mul, one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hκ₀)]; field_simp [hκ₀]
  obtain ⟨α₀, hcos₀, hsin₀⟩ := exists_cos_sin_of_sq_add_sq_eq_one
    (show (ε * deriv z s₀) ^ 2 + (-ε * deriv x s₀) ^ 2 = 1 by
      linear_combination ε ^ 2 * hunit s₀ hs₀ + hε_sq)
  let φ₀ : ℝ := α₀ - ε * s₀ / r
  let Δx : ℝ → ℝ := fun s ↦ deriv x s + ε * Real.sin (ε * s / r + φ₀)
  let Δz : ℝ → ℝ := fun s ↦ deriv z s - ε * Real.cos (ε * s / r + φ₀)
  have hθ_d : Differentiable ℝ (fun s ↦ ε * s / r + φ₀) :=
    ((differentiable_id.const_mul ε).div_const r).add_const φ₀
  have hE_diff : DifferentiableOn ℝ (fun s ↦ Δx s ^ 2 + Δz s ^ 2) (Ioo a b) :=
    ((hdx_diff.add ((Real.differentiable_sin.comp hθ_d).const_mul ε).differentiableOn).pow 2).add
      ((hdz_diff.sub ((Real.differentiable_cos.comp hθ_d).const_mul ε).differentiableOn).pow 2)
  obtain ⟨e₀, he₀⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hE_diff
    fun t ht ↦ by
      change deriv _ t = 0
      have hx2 : ContDiffAt ℝ 2 x t := (hx.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by simp)
      have hz2 : ContDiffAt ℝ 2 z t := (hz.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by simp)
      have hΔx_d : HasDerivAt Δx (-κ₀ * Δz t) t :=
        (hx2.differentiableAt_deriv_two.hasDerivAt.fun_add
          ((hasDerivAt_circleAngle ε φ₀ t).sin.const_mul ε)).congr_deriv
          (by rw [(hdd t ht).1, hκ_eq]; dsimp [Δz]; field_simp [hr.ne']; ring)
      have hΔz_d : HasDerivAt Δz (κ₀ * Δx t) t :=
        (hz2.differentiableAt_deriv_two.hasDerivAt.fun_sub
          ((hasDerivAt_circleAngle ε φ₀ t).cos.const_mul ε)).congr_deriv
          (by rw [(hdd t ht).2, hκ_eq]; dsimp [Δx]; field_simp [hr.ne']; ring)
      exact (((hΔx_d.pow 2).fun_add (hΔz_d.pow 2)).congr_deriv (by push_cast; ring)).deriv
  have hθ₀ : ε * s₀ / r + φ₀ = α₀ := by dsimp [φ₀]; ring
  have hE₀ : Δx s₀ ^ 2 + Δz s₀ ^ 2 = 0 := by
    have h1 : Δx s₀ = 0 := by
      dsimp [Δx]; rw [hθ₀, hsin₀]; linear_combination -deriv x s₀ * hε_sq
    have h2 : Δz s₀ = 0 := by
      dsimp [Δz]; rw [hθ₀, hcos₀]; linear_combination -deriv z s₀ * hε_sq
    rw [h1, h2]; norm_num
  refine ⟨c₁, c₂, r, ε, φ₀, hr, hε, rfl, hκ_eq, fun s hs ↦ ?_⟩
  have hEs : Δx s ^ 2 + Δz s ^ 2 = 0 := ((he₀ s hs).trans (he₀ s₀ hs₀).symm).trans hE₀
  have hdx_s : deriv x s = -ε * Real.sin (ε * s / r + φ₀) := by
    have h0 : Δx s = 0 := by nlinarith [sq_nonneg (Δx s), sq_nonneg (Δz s)]
    dsimp [Δx] at h0; linarith
  have hdz_s : deriv z s = ε * Real.cos (ε * s / r + φ₀) := by
    have h0 : Δz s = 0 := by nlinarith [sq_nonneg (Δx s), sq_nonneg (Δz s)]
    dsimp [Δz] at h0; linarith
  have hcx_s := hc₁ s hs; have hcz_s := hc₂ s hs
  rw [hdz_s, hκ_eq] at hcx_s; rw [hdx_s, hκ_eq] at hcz_s
  have hε_ne : ε ≠ 0 := by rcases hε with h | h <;> simp [h]
  refine ⟨?_, ?_⟩
  · rw [circleProfileX_apply]
    have hdiv : ε * Real.cos (ε * s / r + φ₀) / (ε / r) = r * Real.cos (ε * s / r + φ₀) := by
      field_simp [hε_ne, hr.ne']
    linarith
  · rw [circleProfileZ_apply]
    have hdiv : -ε * Real.sin (ε * s / r + φ₀) / (ε / r) = -(r * Real.sin (ε * s / r + φ₀)) := by
      field_simp [hε_ne, hr.ne']
    linarith

private def trigPoly (c₃ s₃ c₂ s₂ c₁ s₁ c₀ θ : ℝ) : ℝ :=
  c₃ * Real.cos (3 * θ) + s₃ * Real.sin (3 * θ) + c₂ * Real.cos (2 * θ) +
    s₂ * Real.sin (2 * θ) + c₁ * Real.cos θ + s₁ * Real.sin θ + c₀
private theorem deriv_trigPoly (c₃ s₃ c₂ s₂ c₁ s₁ c₀ : ℝ) :
    deriv (trigPoly c₃ s₃ c₂ s₂ c₁ s₁ c₀) =
      trigPoly (3 * s₃) (-3 * c₃) (2 * s₂) (-2 * c₂) s₁ (-c₁) 0 := by
  funext θ
  exact ((((((((Real.hasDerivAt_cos (3 * θ)).comp θ
      ((hasDerivAt_id θ).const_mul 3)).const_mul c₃).add
    (((Real.hasDerivAt_sin (3 * θ)).comp θ ((hasDerivAt_id θ).const_mul 3)).const_mul s₃)).add
    (((Real.hasDerivAt_cos (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).const_mul c₂)).add
    (((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).const_mul s₂)).add
    ((Real.hasDerivAt_cos θ).const_mul c₁)).add
    ((Real.hasDerivAt_sin θ).const_mul s₁) |>.add_const c₀ |>.congr_deriv
      (by simp [trigPoly]; ring)).deriv
private theorem eventuallyEq_zero_deriv {f : ℝ → ℝ} {θ₀ : ℝ} (hf : f =ᶠ[𝓝 θ₀] (0 : ℝ → ℝ)) :
    deriv f =ᶠ[𝓝 θ₀] (0 : ℝ → ℝ) := by
  rw [Filter.EventuallyEq, eventually_nhds_iff] at hf ⊢
  obtain ⟨U, hU_zero, hU_open, hθ₀⟩ := hf
  refine ⟨U, fun θ hθ ↦ ?_, hU_open, hθ₀⟩
  have hev : f =ᶠ[𝓝 θ] (0 : ℝ → ℝ) := Filter.eventually_of_mem (hU_open.mem_nhds hθ) hU_zero
  simpa using hev.deriv_eq
private theorem trigPoly_c3_eq_zero_of_eventuallyEq_zero {c₃ c₂ s₂ c₁ s₁ c₀ θ₀ : ℝ}
    (h0 : trigPoly c₃ 0 c₂ s₂ c₁ s₁ c₀ =ᶠ[𝓝 θ₀] (0 : ℝ → ℝ)) : c₃ = 0 := by
  have h1 := eventuallyEq_zero_deriv h0; rw [deriv_trigPoly] at h1
  have h2 := eventuallyEq_zero_deriv h1; rw [deriv_trigPoly] at h2
  have h3 := eventuallyEq_zero_deriv h2; rw [deriv_trigPoly] at h3
  have h4 := eventuallyEq_zero_deriv h3; rw [deriv_trigPoly] at h4
  have h5 := eventuallyEq_zero_deriv h4; rw [deriv_trigPoly] at h5
  have h6 := eventuallyEq_zero_deriv h5; rw [deriv_trigPoly] at h6
  have e1 : trigPoly _ _ _ _ _ _ _ θ₀ = 0 := h1.self_of_nhds
  have e2 : trigPoly _ _ _ _ _ _ _ θ₀ = 0 := h2.self_of_nhds
  have e3 : trigPoly _ _ _ _ _ _ _ θ₀ = 0 := h3.self_of_nhds
  have e4 : trigPoly _ _ _ _ _ _ _ θ₀ = 0 := h4.self_of_nhds
  have e5 : trigPoly _ _ _ _ _ _ _ θ₀ = 0 := h5.self_of_nhds
  have e6 : trigPoly _ _ _ _ _ _ _ θ₀ = 0 := h6.self_of_nhds
  dsimp [trigPoly] at e1 e2 e3 e4 e5 e6
  have hsin3 : c₃ * Real.sin (3 * θ₀) = 0 := by linarith
  have hcos3 : c₃ * Real.cos (3 * θ₀) = 0 := by linarith
  exact sq_eq_zero_iff.mp (by
    linear_combination -c₃ ^ 2 * Real.cos_sq_add_sin_sq (3 * θ₀) +
      c₃ * Real.cos (3 * θ₀) * hcos3 + c₃ * Real.sin (3 * θ₀) * hsin3)
/-- **Unconditional non-existence of constant-curvature circular-profile rotational surfaces**:
for every canonical snm-connection (`‖C‖ = 1`), every nonempty open arc `Ioo a b` (`a < b`), every
radius `0 < r`, center `(c₁, c₂)`, orientation `ε = ±1`, and phase `φ₀` with
`0 < circleProfileX c₁ r ε φ₀ s` on `Ioo a b` (covering spheres, ovaloids, spindle tori, and ring
tori), `zRotationalSurface (circleProfileX c₁ r ε φ₀) (circleProfileZ c₂ r ε φ₀)` cannot have
constant sectional curvature on `rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩`. -/
theorem not_constant_curvature_zRotational_circle {a b c₁ c₂ r ε φ₀ : ℝ} (hab : a < b)
    (hr : 0 < r) (hε : ε = 1 ∨ ε = -1) (hx_pos : ∀ s ∈ Ioo a b, 0 < circleProfileX c₁ r ε φ₀ s)
    {hσ : ContDiffOn ℝ ∞
      (zRotationalSurface (circleProfileX c₁ r ε φ₀) (circleProfileZ c₂ r ε φ₀))
      (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)}
    {hreg : ∀ q ∈ rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      normalCross (zRotationalSurface (circleProfileX c₁ r ε φ₀) (circleProfileZ c₂ r ε φ₀)) q ≠ 0}
    {C : E3} (hC : ‖C‖ = 1) :
    ¬ ∃ K : ℝ, ∀ p : rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      surfaceCanonicalSnmSecCurvature (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)
        (zRotationalSurface (circleProfileX c₁ r ε φ₀) (circleProfileZ c₂ r ε φ₀))
        hσ hreg C p = K := by
  rintro ⟨K, hK⟩
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let x := circleProfileX c₁ r ε φ₀; let z := circleProfileZ c₂ r ε φ₀
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hx := contDiffOn_circleProfileX c₁ r ε φ₀ I
  have hz := contDiffOn_circleProfileZ c₂ r ε φ₀ I
  have hunit : ∀ s ∈ I, deriv x s ^ 2 + deriv z s ^ 2 = 1 :=
    fun s _ ↦ deriv_circleProfileX_sq_add_deriv_circleProfileZ_sq c₁ c₂ hr.ne' hε φ₀ s
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  let θ₀ : ℝ := ε * s₀ / r + φ₀
  have hz_nonconst : ¬ ∃ z₀ : ℝ, ∀ s ∈ Ioo a b, z s = z₀ := by
    rintro ⟨z₀, hz₀⟩
    have hev0 : z =ᶠ[𝓝 s₀] fun _ ↦ z₀ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hz₀
    have hdz0 : deriv z s₀ = 0 := by simpa using hev0.deriv_eq
    have hev_dz : deriv z =ᶠ[𝓝 s₀] (0 : ℝ → ℝ) := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) fun s hs ↦ ?_
      have hs_ev : z =ᶠ[𝓝 s] fun _ ↦ z₀ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hz₀
      simpa using hs_ev.deriv_eq
    have hddz0 : deriv (deriv z) s₀ = 0 := by simpa using hev_dz.deriv_eq
    have hcos0 : Real.cos θ₀ = 0 :=
      (mul_eq_zero.mp ((deriv_circleProfileZ c₂ hr.ne' ε φ₀ s₀).symm.trans hdz0)).resolve_left hε_ne
    have hddz_val : deriv (deriv z) s₀ = -(1 / r) * Real.sin θ₀ := by
      rw [show deriv z = fun s ↦ ε * Real.cos (ε * s / r + φ₀) from
        funext (deriv_circleProfileZ c₂ hr.ne' ε φ₀)]
      refine ((((hasDerivAt_circleAngle ε φ₀ s₀).cos).const_mul ε).congr_deriv ?_).deriv
      dsimp only [θ₀]; generalize ε * s₀ / r + φ₀ = α
      field_simp [hr.ne']; linear_combination -Real.sin α * hε_sq
    rw [hddz_val] at hddz0
    have hsin0 : Real.sin θ₀ = 0 :=
      (mul_eq_zero.mp hddz0).resolve_left (neg_ne_zero.mpr (one_div_ne_zero hr.ne'))
    have h1 := Real.cos_sq_add_sin_sq θ₀; rw [hcos0, hsin0] at h1; norm_num at h1
  have hC_par : C = euclid3UnitZ ∨ C = -euclid3UnitZ := by
    rcases constant_curvature_zRotationalSurface_plane_or_parallel (I := I) isPreconnected_Ioo
        (nonempty_Ioo.mpr hab) hx hz hx_pos hunit hC hK with
      ⟨⟨z₀, hz₀, -⟩, -⟩ | hC_par
    · exact False.elim (hz_nonconst ⟨z₀, hz₀⟩)
    · exact hC_par
  have hτ_eq : ∃ τ : ℝ, ∀ s ∈ Ioo a b,
      (2 * deriv z s - τ * x s * deriv x s) * profileCurvature x z s +
        deriv z s * (x s * deriv z s - τ * deriv x s) - 2 * K * x s = 0 := by
    rcases hC_par with rfl | rfl
    · refine ⟨1, fun s hs ↦ ?_⟩
      have hKgf := hK ⟨toLp 2 ![s, 0], (toLp_mem_rotationalDomain I s 0).mpr hs⟩
      have hxp : circleProfileX c₁ r ε φ₀ s ≠ 0 := (hx_pos s hs).ne'
      rw [surfaceCanonicalSnmSecCurvature_zRotationalSurface_euclid3UnitZ hx hz hx_pos hunit]
        at hKgf
      dsimp only [x, z]; dsimp at hKgf; field_simp [hxp] at hKgf; linarith
    · refine ⟨-1, fun s hs ↦ ?_⟩
      have hKgf := hK ⟨toLp 2 ![s, 0], (toLp_mem_rotationalDomain I s 0).mpr hs⟩
      have hxp : circleProfileX c₁ r ε φ₀ s ≠ 0 := (hx_pos s hs).ne'
      rw [surfaceCanonicalSnmSecCurvature_zRotationalSurface_neg_euclid3UnitZ hx hz hx_pos hunit]
        at hKgf
      dsimp only [x, z]; dsimp at hKgf; field_simp [hxp] at hKgf; linarith
  obtain ⟨τ, hτ⟩ := hτ_eq
  let sOf : ℝ → ℝ := fun θ ↦ ε * r * (θ - φ₀)
  have hsOf_cont : Continuous sOf := continuous_const.mul (continuous_id.sub continuous_const)
  have hsOf_θ₀ : sOf θ₀ = s₀ := by
    dsimp [sOf, θ₀]; field_simp [hr.ne']; linear_combination s₀ * hε_sq
  have hev_mem : ∀ᶠ θ in 𝓝 θ₀, sOf θ ∈ Ioo a b :=
    hsOf_cont.continuousAt.eventually (hsOf_θ₀.symm ▸ isOpen_Ioo.mem_nhds hs₀)
  have htrig : trigPoly (r / 4) 0 (c₁ / 2) τ (3 * r / 4 + 2 / r - 2 * K * r) (τ * c₁ / r)
      (c₁ / 2 - 2 * K * c₁) =ᶠ[𝓝 θ₀] (0 : ℝ → ℝ) := by
    filter_upwards [hev_mem] with θ hθ
    have hangle : ε * sOf θ / r + φ₀ = θ := by
      dsimp [sOf]; field_simp [hr.ne']; linear_combination (θ - φ₀) * hε_sq
    have hs := hτ (sOf θ) hθ
    rw [show x (sOf θ) = c₁ + r * Real.cos θ by simp [x, hangle],
      show deriv x (sOf θ) = -ε * Real.sin θ by
        simpa [x, hangle] using deriv_circleProfileX c₁ hr.ne' ε φ₀ (sOf θ),
      show deriv z (sOf θ) = ε * Real.cos θ by
        simpa [z, hangle] using deriv_circleProfileZ c₂ hr.ne' ε φ₀ (sOf θ),
      show profileCurvature x z (sOf θ) = ε / r from
        profileCurvature_circleProfile c₁ c₂ hr.ne' hε φ₀ (sOf θ)] at hs
    refine Eq.trans ?_ hs
    rcases hε with rfl | rfl <;>
      { dsimp [trigPoly]
        rw [Real.cos_three_mul, Real.cos_two_mul, Real.sin_two_mul]
        field_simp [hr.ne']; ring }
  have hr4 : r / 4 = 0 := trigPoly_c3_eq_zero_of_eventuallyEq_zero htrig
  linarith
/-- **Unconditional non-existence of constant-curvature rotational surfaces with constant nonzero
`profileCurvature`**: for every canonical snm-connection (`‖C‖ = 1`) and every smooth unit-speed
`(x, z)` on `Ioo a b` (`a < b`) with `0 < x s` and constant nonzero `profileCurvature x z s = κ₀`,
`zRotationalSurface x z` cannot have constant sectional curvature on
`rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩`. -/
theorem not_constant_curvature_zRotational_const_nonzero_profileCurvature {a b κ₀ : ℝ}
    (hab : a < b) (hκ₀ : κ₀ ≠ 0) {x z : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b))
    (hz : ContDiffOn ℝ ∞ z (Ioo a b)) (hx_pos : ∀ s ∈ Ioo a b, 0 < x s)
    (hunit : ∀ s ∈ Ioo a b, deriv x s ^ 2 + deriv z s ^ 2 = 1)
    (hκ : ∀ s ∈ Ioo a b, profileCurvature x z s = κ₀)
    {hσ : ContDiffOn ℝ ∞ (zRotationalSurface x z) (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)}
    {hreg : ∀ q ∈ rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      normalCross (zRotationalSurface x z) q ≠ 0}
    {C : E3} (hC : ‖C‖ = 1) :
    ¬ ∃ K : ℝ, ∀ p : rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩,
      surfaceCanonicalSnmSecCurvature (rotationalDomain ⟨Ioo a b, isOpen_Ioo⟩)
        (zRotationalSurface x z) hσ hreg C p = K := by
  rintro ⟨K, hK⟩
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  obtain ⟨c₁, c₂, r, ε, φ₀, hr, hε, -, -, hxz⟩ :=
    exists_circleProfile_of_profileCurvature_eq_const hab hκ₀ hx hz hunit hκ
  have hx_eq : EqOn x (circleProfileX c₁ r ε φ₀) I := fun s hs ↦ (hxz s hs).1
  have hz_eq : EqOn z (circleProfileZ c₂ r ε φ₀) I := fun s hs ↦ (hxz s hs).2
  have hc_pos : ∀ s ∈ Ioo a b, 0 < circleProfileX c₁ r ε φ₀ s := fun s hs ↦ hx_eq hs ▸ hx_pos s hs
  have hc_unit : ∀ s ∈ I,
      deriv (circleProfileX c₁ r ε φ₀) s ^ 2 + deriv (circleProfileZ c₂ r ε φ₀) s ^ 2 = 1 :=
    fun s _ ↦ deriv_circleProfileX_sq_add_deriv_circleProfileZ_sq c₁ c₂ hr.ne' hε φ₀ s
  refine not_constant_curvature_zRotational_circle hab hr hε hc_pos
    (hσ := contDiffOn_zRotationalSurface (contDiffOn_circleProfileX c₁ r ε φ₀ I)
      (contDiffOn_circleProfileZ c₂ r ε φ₀ I))
    (hreg := normalCross_zRotationalSurface_ne_zero (contDiffOn_circleProfileX c₁ r ε φ₀ I)
      (contDiffOn_circleProfileZ c₂ r ε φ₀ I) hc_pos hc_unit)
    hC ⟨K, fun p ↦ ?_⟩
  rw [← surfaceCanonicalSnmSecCurvature_zRotationalSurface_congr_on (I := I) hx hz hx_pos hunit
    (contDiffOn_circleProfileX c₁ r ε φ₀ I) (contDiffOn_circleProfileZ c₂ r ε φ₀ I) hx_eq hz_eq
    (hσ₁ := hσ) (hreg₁ := hreg) C p, hK p]

end
end Papers.arxiv_2405_12831
end
