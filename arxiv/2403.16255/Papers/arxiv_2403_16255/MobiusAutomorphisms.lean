module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Papers.arxiv_2403_16255.DiskInnerOuter
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Circle

/-!
# Möbius Disc Automorphisms $\Psi_{\omega, \alpha}$ and Circle Parametrization

Möbius automorphisms $\Psi_{\omega, \alpha}(z) = \omega \frac{\alpha - z}{1 - \overline{\alpha} z}$
of the open unit disc, their inverse and involution laws, induced composition operators and a.e.
boundary modulus preservation on `Complex.DiskHardySpace 1`, and parametrization of Euclidean
circles strictly inside `Metric.ball (0 : ℂ) 1` as images $\Psi_{1, \alpha}(r \mathbb{T})$,
supporting I. Chalendar and J. R. Partington, *Phase retrieval on circles and lines*
(`arXiv:2403.16255`, `phase_mar27.tex`).

## Main declarations

- `Papers.«arxiv-2403.16255».psiOmegaAlpha`, `Papers.«arxiv-2403.16255».psiOmegaAlpha_def`,
  `Papers.«arxiv-2403.16255».psiOmegaAlpha_apply`,
  `Papers.«arxiv-2403.16255».psiOmegaAlpha_eq_neg_mul_blaschkeFactor`: the unit-disc Möbius map
  $\Psi_{\omega, \alpha}$ and its relation to `Complex.blaschkeFactor`.
- `Papers.«arxiv-2403.16255».analyticOnNhd_psiOmegaAlpha_closedBall`,
  `Papers.«arxiv-2403.16255».mapsTo_psiOmegaAlpha_ball`,
  `Papers.«arxiv-2403.16255».mapsTo_psiOmegaAlpha_sphere`,
  `Papers.«arxiv-2403.16255».isInnerFunction_psiOmegaAlpha`: holomorphy across the closed disc,
  invariance of the open disc and unit circle, and inner-function property.
- `Papers.«arxiv-2403.16255».psiOmegaAlpha_one_involutive`,
  `Papers.«arxiv-2403.16255».psiOmegaAlpha_left_inv`,
  `Papers.«arxiv-2403.16255».psiOmegaAlpha_right_inv`,
  `Papers.«arxiv-2403.16255».bijOn_psiOmegaAlpha_ball`,
  `Papers.«arxiv-2403.16255».bijOn_psiOmegaAlpha_sphere`: involution law for $\omega = 1$,
  two-sided inverse $\Psi_{\overline{\omega}, \omega \alpha}$, and bijectivity on the open disc and
  unit circle.
- `Papers.«arxiv-2403.16255».compPsiOmegaAlphaDiskHardyOne`,
  `Papers.«arxiv-2403.16255».compPsiOmegaAlphaDiskHardyOne_def`,
  `Papers.«arxiv-2403.16255».compPsiOmegaAlphaDiskHardyOne_apply_of_mem`,
  `Papers.«arxiv-2403.16255».ae_norm_boundaryLp_one_compPsiOmegaAlpha_eq`: precomposition by
  $\Psi_{\omega, \alpha}$ on `Complex.DiskHardySpace 1` and preservation of a.e. boundary modulus
  equality.
- `Papers.«arxiv-2403.16255».exists_psiOmegaAlpha_image_sphere_eq_sphere`: every Euclidean circle
  `Metric.sphere c R` strictly inside `Metric.ball (0 : ℂ) 1` (`0 < R`, `‖c‖ + R < 1`) equals
  `psiOmegaAlpha 1 α '' Metric.sphere (0 : ℂ) r` for some `α ∈ Metric.ball (0 : ℂ) 1` and
  `r ∈ Set.Ioo (0 : ℝ) 1`.

## Source correspondence

- Supports `phase_mar27.tex`, Section 2.2, Corollary 2.9
  (`\label{cor:offcentre}`, lines 410–418) and the circle-parametrization remark (lines 420–422).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_16255

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

local instance instFactOneLeOne : Fact ((1 : ℝ) ≤ (1 : ℝ)) := ⟨le_rfl⟩
local instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### Section 1: Möbius Disc Automorphisms $\Psi_{\omega, \alpha}$ -/

section PsiOmegaAlpha

/-- The unit-disc Möbius transformation
$$\Psi_{\omega, \alpha}(z) := \omega \frac{\alpha - z}{1 - \overline{\alpha} z}.$$ -/
def psiOmegaAlpha (ω α z : ℂ) : ℂ :=
  ω * ((α - z) / (1 - starRingEnd ℂ α * z))

/-- Definitional expansion of `psiOmegaAlpha`. -/
theorem psiOmegaAlpha_def :
    psiOmegaAlpha = fun ω α z ↦ ω * ((α - z) / (1 - starRingEnd ℂ α * z)) := rfl

@[simp, grind =]
theorem psiOmegaAlpha_apply (ω α z : ℂ) :
    psiOmegaAlpha ω α z = ω * ((α - z) / (1 - starRingEnd ℂ α * z)) := rfl

/-- Relation between `psiOmegaAlpha` and `Complex.blaschkeFactor`. -/
theorem psiOmegaAlpha_eq_neg_mul_blaschkeFactor (ω α z : ℂ) :
    psiOmegaAlpha ω α z = (-ω) * Complex.blaschkeFactor α z := by
  simp only [psiOmegaAlpha_apply, Complex.blaschkeFactor_def]
  ring

private lemma one_sub_conj_mul_ne_zero_of_mem_ball {α z : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : 1 - starRingEnd ℂ α * z ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) (mem_ball_zero_iff.mp hα)

/-- For `α ∈ Metric.ball (0 : ℂ) 1`, `psiOmegaAlpha ω α` is analytic on
`Metric.closedBall (0 : ℂ) 1`. -/
theorem analyticOnNhd_psiOmegaAlpha_closedBall (ω : ℂ) {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticOnNhd ℂ (psiOmegaAlpha ω α) (Metric.closedBall (0 : ℂ) 1) := fun _ hz ↦
  analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (one_sub_conj_mul_ne_zero_of_mem_ball hα hz))

/-- For `α ∈ Metric.ball (0 : ℂ) 1`, `psiOmegaAlpha ω α` is complex differentiable on
`Metric.closedBall (0 : ℂ) 1`. -/
theorem differentiableOn_psiOmegaAlpha_closedBall (ω : ℂ) {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (psiOmegaAlpha ω α) (Metric.closedBall (0 : ℂ) 1) :=
  (analyticOnNhd_psiOmegaAlpha_closedBall ω hα).differentiableOn

/-- For `α ∈ Metric.ball (0 : ℂ) 1`, `psiOmegaAlpha ω α` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_psiOmegaAlpha_ball (ω : ℂ) {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (psiOmegaAlpha ω α) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_psiOmegaAlpha_closedBall ω hα).mono Metric.ball_subset_closedBall

/-- For `ω ∈ Metric.sphere (0 : ℂ) 1` and `α ∈ Metric.ball (0 : ℂ) 1`, `psiOmegaAlpha ω α` maps
`Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo_psiOmegaAlpha_ball {ω α : ℂ} (hω : ω ∈ Metric.sphere (0 : ℂ) 1)
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    MapsTo (psiOmegaAlpha ω α) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff, psiOmegaAlpha_eq_neg_mul_blaschkeFactor, norm_mul, norm_neg,
    mem_sphere_zero_iff_norm.mp hω, one_mul]
  exact Complex.norm_blaschkeFactor_lt_one (mem_ball_zero_iff.mp hα) hz

/-- For `ω ∈ Metric.sphere (0 : ℂ) 1` and `α ∈ Metric.ball (0 : ℂ) 1`, `psiOmegaAlpha ω α` maps
`Metric.sphere (0 : ℂ) 1` into `Metric.sphere (0 : ℂ) 1`. -/
theorem mapsTo_psiOmegaAlpha_sphere {ω α : ℂ} (hω : ω ∈ Metric.sphere (0 : ℂ) 1)
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    MapsTo (psiOmegaAlpha ω α) (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
  intro z hz
  rw [mem_sphere_zero_iff_norm, psiOmegaAlpha_eq_neg_mul_blaschkeFactor, norm_mul, norm_neg,
    mem_sphere_zero_iff_norm.mp hω, one_mul]
  exact Complex.norm_blaschkeFactor_eq_one (mem_ball_zero_iff.mp hα) hz

/-- For `ω ∈ Metric.sphere (0 : ℂ) 1` and `α ∈ Metric.ball (0 : ℂ) 1`, `psiOmegaAlpha ω α` maps
`Metric.closedBall (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`. -/
theorem mapsTo_psiOmegaAlpha_closedBall {ω α : ℂ} (hω : ω ∈ Metric.sphere (0 : ℂ) 1)
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    MapsTo (psiOmegaAlpha ω α) (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
  · exact Metric.ball_subset_closedBall
      (mapsTo_psiOmegaAlpha_ball hω hα (mem_ball_zero_iff.mpr hlt))
  · exact Metric.sphere_subset_closedBall
      (mapsTo_psiOmegaAlpha_sphere hω hα (mem_sphere_zero_iff_norm.mpr heq))

/-- For `ω ∈ Metric.sphere (0 : ℂ) 1` and `α ∈ Metric.ball (0 : ℂ) 1`, `psiOmegaAlpha ω α` is
an inner function (`Complex.IsInnerFunction`). -/
theorem isInnerFunction_psiOmegaAlpha {ω α : ℂ} (hω : ω ∈ Metric.sphere (0 : ℂ) 1)
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    Complex.IsInnerFunction (psiOmegaAlpha ω α) := by
  refine ⟨differentiableOn_psiOmegaAlpha_ball ω hα, mapsTo_psiOmegaAlpha_ball hω hα, ?_⟩
  filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
  have hcont : ContinuousAt (psiOmegaAlpha ω α) ξ :=
    (analyticOnNhd_psiOmegaAlpha_closedBall ω hα ξ
      (Metric.sphere_subset_closedBall hξ)).continuousAt
  refine ⟨psiOmegaAlpha ω α ξ, mapsTo_psiOmegaAlpha_sphere hω hα hξ, hcont.tendsto.comp ?_⟩
  have hlim : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℂ) * ξ)) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      tendsto_const_nhds)
  simpa using hlim

/-- **Involution law for $\Psi_{1, \alpha}$**: `psiOmegaAlpha 1 α (psiOmegaAlpha 1 α z) = z` for
`α ∈ Metric.ball (0 : ℂ) 1` and `z ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem psiOmegaAlpha_one_involutive {α z : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    psiOmegaAlpha 1 α (psiOmegaAlpha 1 α z) = z := by
  have h1 : 1 - starRingEnd ℂ α * z ≠ 0 := one_sub_conj_mul_ne_zero_of_mem_ball hα hz
  have h2 : 1 - starRingEnd ℂ α * psiOmegaAlpha 1 α z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_mem_ball hα
      (mapsTo_psiOmegaAlpha_closedBall (by simp) hα hz)
  dsimp only [psiOmegaAlpha] at h2 ⊢
  simp only [one_mul] at h2 ⊢
  rw [div_eq_iff h2]
  apply mul_right_cancel₀ h1
  calc (α - (α - z) / (1 - starRingEnd ℂ α * z)) * (1 - starRingEnd ℂ α * z)
      = α * (1 - starRingEnd ℂ α * z) - (α - z) := by
          rw [sub_mul, div_mul_cancel₀ _ h1]
    _ = z * (1 * (1 - starRingEnd ℂ α * z) - starRingEnd ℂ α * (α - z)) := by ring
    _ = z * (1 - starRingEnd ℂ α * ((α - z) / (1 - starRingEnd ℂ α * z))) *
          (1 - starRingEnd ℂ α * z) := by
          rw [mul_assoc z, sub_mul, mul_assoc (starRingEnd ℂ α), div_mul_cancel₀ _ h1]

/-- **Left-inverse law for $\Psi_{\omega, \alpha}$**: for `ω ∈ Metric.sphere (0 : ℂ) 1`,
`α ∈ Metric.ball (0 : ℂ) 1`, and `z ∈ Metric.closedBall (0 : ℂ) 1`,
`psiOmegaAlpha (starRingEnd ℂ ω) (ω * α) (psiOmegaAlpha ω α z) = z`. -/
theorem psiOmegaAlpha_left_inv {ω α z : ℂ} (hω : ω ∈ Metric.sphere (0 : ℂ) 1)
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    psiOmegaAlpha (starRingEnd ℂ ω) (ω * α) (psiOmegaAlpha ω α z) = z := by
  have hω_norm : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω
  have hω_unit : starRingEnd ℂ ω * ω = 1 := by
    rw [Complex.conj_mul', hω_norm]; norm_num
  have hωα : ω * α ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hω_norm, one_mul]; exact mem_ball_zero_iff.mp hα
  have h1 : 1 - starRingEnd ℂ α * z ≠ 0 := one_sub_conj_mul_ne_zero_of_mem_ball hα hz
  have h2 : 1 - starRingEnd ℂ (ω * α) * psiOmegaAlpha ω α z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_mem_ball hωα (mapsTo_psiOmegaAlpha_closedBall hω hα hz)
  dsimp only [psiOmegaAlpha] at h2 ⊢
  rw [map_mul] at h2 ⊢
  have hnum : starRingEnd ℂ ω * (ω * α - ω * ((α - z) / (1 - starRingEnd ℂ α * z))) =
      ((1 - starRingEnd ℂ α * α) * z) / (1 - starRingEnd ℂ α * z) := by
    have h1' : starRingEnd ℂ ω * (ω * α - ω * ((α - z) / (1 - starRingEnd ℂ α * z))) =
        (starRingEnd ℂ ω * ω) * (α - (α - z) / (1 - starRingEnd ℂ α * z)) := by ring
    rw [h1', hω_unit, one_mul, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    ring
  have hden : 1 - starRingEnd ℂ ω * starRingEnd ℂ α *
      (ω * ((α - z) / (1 - starRingEnd ℂ α * z))) =
      (1 - starRingEnd ℂ α * α) / (1 - starRingEnd ℂ α * z) := by
    have h1' : 1 - starRingEnd ℂ ω * starRingEnd ℂ α *
        (ω * ((α - z) / (1 - starRingEnd ℂ α * z))) =
        1 - (starRingEnd ℂ ω * ω) *
          (starRingEnd ℂ α * ((α - z) / (1 - starRingEnd ℂ α * z))) := by ring
    rw [h1', hω_unit, one_mul, eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  rw [← mul_div_assoc, hnum, hden, div_div_div_cancel_right₀ h1]
  have hα_sq : 1 - starRingEnd ℂ α * α ≠ 0 := by
    have hlt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_ne_zero]
    nlinarith [norm_nonneg α]
  exact mul_div_cancel_left₀ z hα_sq

/-- **Right-inverse law for $\Psi_{\omega, \alpha}$**: for `ω ∈ Metric.sphere (0 : ℂ) 1`,
`α ∈ Metric.ball (0 : ℂ) 1`, and `z ∈ Metric.closedBall (0 : ℂ) 1`,
`psiOmegaAlpha ω α (psiOmegaAlpha (starRingEnd ℂ ω) (ω * α) z) = z`. -/
theorem psiOmegaAlpha_right_inv {ω α z : ℂ} (hω : ω ∈ Metric.sphere (0 : ℂ) 1)
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    psiOmegaAlpha ω α (psiOmegaAlpha (starRingEnd ℂ ω) (ω * α) z) = z := by
  have hω_norm : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω
  have hstarω : starRingEnd ℂ ω ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_conj, hω_norm]
  have hωα : ω * α ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hω_norm, one_mul]; exact mem_ball_zero_iff.mp hα
  have hstar_id : starRingEnd ℂ (starRingEnd ℂ ω) = ω := star_star ω
  have hmul_id : starRingEnd ℂ ω * (ω * α) = α := by
    rw [← mul_assoc, Complex.conj_mul', hω_norm]; norm_num
  have h := psiOmegaAlpha_left_inv hstarω hωα hz
  rwa [hstar_id, hmul_id] at h

/-- For `ω ∈ Metric.sphere (0 : ℂ) 1` and `α ∈ Metric.ball (0 : ℂ) 1`, `psiOmegaAlpha ω α` is a
bijection of `Metric.ball (0 : ℂ) 1` onto itself. -/
theorem bijOn_psiOmegaAlpha_ball {ω α : ℂ} (hω : ω ∈ Metric.sphere (0 : ℂ) 1)
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    BijOn (psiOmegaAlpha ω α) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  have hstarω : starRingEnd ℂ ω ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_conj, mem_sphere_zero_iff_norm.mp hω]
  have hωα : ω * α ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hω, one_mul]
    exact mem_ball_zero_iff.mp hα
  exact BijOn.mk (mapsTo_psiOmegaAlpha_ball hω hα)
    (fun z₁ hz₁ z₂ hz₂ heq ↦ by
      have h := congrArg (psiOmegaAlpha (starRingEnd ℂ ω) (ω * α)) heq
      rwa [psiOmegaAlpha_left_inv hω hα (Metric.ball_subset_closedBall hz₁),
        psiOmegaAlpha_left_inv hω hα (Metric.ball_subset_closedBall hz₂)] at h)
    (fun w hw ↦ ⟨psiOmegaAlpha (starRingEnd ℂ ω) (ω * α) w,
      mapsTo_psiOmegaAlpha_ball hstarω hωα hw,
      psiOmegaAlpha_right_inv hω hα (Metric.ball_subset_closedBall hw)⟩)

/-- For `ω ∈ Metric.sphere (0 : ℂ) 1` and `α ∈ Metric.ball (0 : ℂ) 1`, `psiOmegaAlpha ω α` is a
bijection of `Metric.sphere (0 : ℂ) 1` onto itself. -/
theorem bijOn_psiOmegaAlpha_sphere {ω α : ℂ} (hω : ω ∈ Metric.sphere (0 : ℂ) 1)
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    BijOn (psiOmegaAlpha ω α) (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) := by
  have hstarω : starRingEnd ℂ ω ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_conj, mem_sphere_zero_iff_norm.mp hω]
  have hωα : ω * α ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hω, one_mul]
    exact mem_ball_zero_iff.mp hα
  exact BijOn.mk (mapsTo_psiOmegaAlpha_sphere hω hα)
    (fun z₁ hz₁ z₂ hz₂ heq ↦ by
      have h := congrArg (psiOmegaAlpha (starRingEnd ℂ ω) (ω * α)) heq
      rwa [psiOmegaAlpha_left_inv hω hα (Metric.sphere_subset_closedBall hz₁),
        psiOmegaAlpha_left_inv hω hα (Metric.sphere_subset_closedBall hz₂)] at h)
    (fun w hw ↦ ⟨psiOmegaAlpha (starRingEnd ℂ ω) (ω * α) w,
      mapsTo_psiOmegaAlpha_sphere hstarω hωα hw,
      psiOmegaAlpha_right_inv hω hα (Metric.sphere_subset_closedBall hw)⟩)

end PsiOmegaAlpha

/-! ### Section 2: Induced Composition on $H^1(\mathbb{D})$ and Boundary Modulus Preservation -/

section HardyComposition

/-- Precomposition `f ∘ psiOmegaAlpha ω α` as a bounded linear operator on
`Complex.DiskHardySpace 1` for `ω ∈ Metric.sphere (0 : ℂ) 1` and `α ∈ Metric.ball (0 : ℂ) 1`. -/
def compPsiOmegaAlphaDiskHardyOne {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    Complex.DiskHardySpace 1 →L[ℂ] Complex.DiskHardySpace 1 :=
  Complex.DiskHardySpace.compOp 1
    (differentiableOn_psiOmegaAlpha_ball ω hα) (mapsTo_psiOmegaAlpha_ball hω hα)

/-- Definitional expansion of `compPsiOmegaAlphaDiskHardyOne`. -/
theorem compPsiOmegaAlphaDiskHardyOne_def {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (f : Complex.DiskHardySpace 1) :
    compPsiOmegaAlphaDiskHardyOne hω hα f =
      Complex.DiskHardySpace.compOp 1
        (differentiableOn_psiOmegaAlpha_ball ω hα) (mapsTo_psiOmegaAlpha_ball hω hα) f := rfl

/-- Pointwise evaluation of `compPsiOmegaAlphaDiskHardyOne` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem compPsiOmegaAlphaDiskHardyOne_apply_of_mem {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (f : Complex.DiskHardySpace 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    compPsiOmegaAlphaDiskHardyOne hω hα f z = f (psiOmegaAlpha ω α z) :=
  Complex.DiskHardySpace.compOp_apply_of_mem 1
    (differentiableOn_psiOmegaAlpha_ball ω hα) (mapsTo_psiOmegaAlpha_ball hω hα) f hz

private def circleAutCircle {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    Circle ≃ₜ Circle where
  toFun u := ⟨psiOmegaAlpha ω α (u : ℂ),
    mapsTo_psiOmegaAlpha_sphere hω hα
      (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe u))⟩
  invFun v :=
    let hstarω : starRingEnd ℂ ω ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_conj, mem_sphere_zero_iff_norm.mp hω]
    let hωα : ω * α ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hω, one_mul]
      exact mem_ball_zero_iff.mp hα
    ⟨psiOmegaAlpha (starRingEnd ℂ ω) (ω * α) (v : ℂ),
      mapsTo_psiOmegaAlpha_sphere hstarω hωα
        (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe v))⟩
  left_inv u := Subtype.ext <|
    psiOmegaAlpha_left_inv hω hα (Metric.sphere_subset_closedBall
      (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe u)))
  right_inv v := Subtype.ext <|
    psiOmegaAlpha_right_inv hω hα (Metric.sphere_subset_closedBall
      (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe v)))
  continuous_toFun := Continuous.subtype_mk
    ((differentiableOn_psiOmegaAlpha_closedBall ω hα).continuousOn.comp_continuous
      continuous_subtype_val fun u ↦ Metric.sphere_subset_closedBall
        (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe u))) _
  continuous_invFun := by
    let hstarω : starRingEnd ℂ ω ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_conj, mem_sphere_zero_iff_norm.mp hω]
    let hωα : ω * α ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hω, one_mul]
      exact mem_ball_zero_iff.mp hα
    exact Continuous.subtype_mk
      ((differentiableOn_psiOmegaAlpha_closedBall
        (starRingEnd ℂ ω) hωα).continuousOn.comp_continuous
        continuous_subtype_val fun v ↦ Metric.sphere_subset_closedBall
          (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe v))) _

private def circleAutAddCircle {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) :=
  ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans (circleAutCircle hω hα)).trans
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm

private lemma circleChar_eq_homeomorphCircle (t : AddCircle (1 : ℝ)) :
    PolydiscHardyCore.circleChar t =
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero t : Circle) : ℂ) := by
  rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul,
    AddCircle.homeomorphCircle_apply]

private lemma circleChar_circleAutAddCircle {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (θ : AddCircle (1 : ℝ)) :
    PolydiscHardyCore.circleChar (circleAutAddCircle hω hα θ) =
      psiOmegaAlpha ω α (PolydiscHardyCore.circleChar θ) := by
  rw [circleChar_eq_homeomorphCircle]
  dsimp only [circleAutAddCircle, Homeomorph.trans_apply]
  rw [Homeomorph.apply_symm_apply]
  exact congrArg (psiOmegaAlpha ω α) (circleChar_eq_homeomorphCircle θ).symm

private lemma quasiMeasurePreserving_circleAutAddCircle {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    QuasiMeasurePreserving (circleAutAddCircle hω hα)
      PolydiscHardyCore.unitCircleMeasure PolydiscHardyCore.unitCircleMeasure := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  let τ := circleAutAddCircle hω hα
  let hφ_in := isInnerFunction_psiOmegaAlpha hω hα
  have hnonsing_circle : QuasiMeasurePreserving (Complex.innerRadialMap (psiOmegaAlpha ω α))
      Complex.unitCircleMeasure Complex.unitCircleMeasure :=
    hφ_in.isNonsingular_innerRadialMap.quasiMeasurePreserving
  have hinner_eq : ∀ ξ ∈ Complex.unitCircleSet,
      Complex.innerRadialMap (psiOmegaAlpha ω α) ξ = psiOmegaAlpha ω α ξ := fun ξ hξ ↦
    Complex.innerRadialMap_of_continuousAt hξ
      (analyticOnNhd_psiOmegaAlpha_closedBall ω hα ξ
        (Metric.sphere_subset_closedBall hξ)).continuousAt
  have hcont_char : Continuous PolydiscHardyCore.circleChar := by
    have hfun : PolydiscHardyCore.circleChar =
        fun t : AddCircle (1 : ℝ) ↦ fourier (T := (1 : ℝ)) 1 t :=
      funext PolydiscHardyCore.circleChar_def
    rw [hfun]
    exact (fourier (T := (1 : ℝ)) 1).continuous
  have hinj_char : Function.Injective PolydiscHardyCore.circleChar := by
    intro t₁ t₂ h
    rw [circleChar_eq_homeomorphCircle, circleChar_eq_homeomorphCircle] at h
    exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective (Subtype.ext h)
  have hemb_char : MeasurableEmbedding PolydiscHardyCore.circleChar :=
    (hcont_char.isClosedEmbedding hinj_char).measurableEmbedding
  have hmap_eq : Measure.map PolydiscHardyCore.circleChar μ = Complex.unitCircleMeasure := by
    dsimp only [μ]
    rw [PolydiscHardyCore.unitCircleMeasure_def,
      Complex.map_toCircle_volume_eq_unitCircleMeasure.symm]
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hvol]
    congr 1; funext t
    rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul]
  refine ⟨(circleAutAddCircle hω hα).measurable.aemeasurable, ?_⟩
  intro E hμE
  let E' := toMeasurable μ E
  have hEm : MeasurableSet E' := measurableSet_toMeasurable μ E
  have hμE' : μ E' = 0 := by rwa [measure_toMeasurable]
  have hE_sph : MeasurableSet (PolydiscHardyCore.circleChar '' E') :=
    hemb_char.measurableSet_image.mpr hEm
  have hμ_img : Complex.unitCircleMeasure (PolydiscHardyCore.circleChar '' E') = 0 := by
    rw [← hmap_eq, Measure.map_apply hcont_char.measurable hE_sph,
      Set.preimage_image_eq E' hinj_char]
    exact hμE'
  have hpre_null := hnonsing_circle.preimage_null hμ_img
  have hτE'_meas : MeasurableSet (τ ⁻¹' E') := hEm.preimage τ.measurable
  have himg_τE'_meas : MeasurableSet (PolydiscHardyCore.circleChar '' (τ ⁻¹' E')) :=
    hemb_char.measurableSet_image.mpr hτE'_meas
  have hsub : PolydiscHardyCore.circleChar '' (τ ⁻¹' E') ⊆
      Complex.innerRadialMap (psiOmegaAlpha ω α) ⁻¹' (PolydiscHardyCore.circleChar '' E') := by
    rintro _ ⟨θ, hθ, rfl⟩
    simp only [mem_preimage] at hθ ⊢
    have hmem : PolydiscHardyCore.circleChar θ ∈ Complex.unitCircleSet :=
      Complex.mem_unitCircleSet_iff.mpr (PolydiscHardyCore.norm_circleChar θ)
    rw [hinner_eq _ hmem, ← circleChar_circleAutAddCircle hω hα θ]
    exact ⟨τ θ, hθ, rfl⟩
  have hμ_img_τ : Complex.unitCircleMeasure (PolydiscHardyCore.circleChar '' (τ ⁻¹' E')) = 0 :=
    measure_mono_null hsub hpre_null
  have hμ_τE' : μ (τ ⁻¹' E') = 0 := by
    rw [← Set.preimage_image_eq (τ ⁻¹' E') hinj_char,
      ← Measure.map_apply hcont_char.measurable himg_τE'_meas, hmap_eq]
    exact hμ_img_τ
  refine measure_mono_null (subset_toMeasurable μ E) ?_
  change (Measure.map τ μ) E' = 0
  rw [Measure.map_apply τ.measurable hEm]
  exact hμ_τE'

private lemma exists_seq_Ioo_tendsto_nhdsLT_one :
    ∃ (r : ℕ → ℝ), StrictMono r ∧ (∀ k, 0 < r k ∧ r k < 1) ∧ Tendsto r atTop (𝓝[<] (1 : ℝ)) := by
  let rSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ by
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [rSeq]; linarith
  have hr_lt1 : ∀ k : ℕ, rSeq k < 1 := fun k ↦ sub_lt_self 1 (by positivity)
  have hr_tend : Tendsto rSeq atTop (𝓝[<] (1 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Tendsto rSeq atTop (𝓝 1) := by
      change Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 (Eventually.of_forall hr_lt1)
  refine ⟨rSeq, fun a b hab ↦ ?_, fun k ↦ ⟨hr_pos k, hr_lt1 k⟩, hr_tend⟩
  have hdiv : (1 : ℝ) / ((b : ℝ) + 2) < 1 / ((a : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hab 2)
  dsimp [rSeq]; linarith

private lemma tendstoInMeasure_of_tendsto_Lp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ 0) {u : ι → Lp ℂ p μ} {v : Lp ℂ p μ}
    (hu : Tendsto u l (𝓝 v)) : TendstoInMeasure μ (fun k ↦ u k) l v := by
  refine tendstoInMeasure_of_tendsto_eLpNorm hp ?_
  have hnorm :=
    (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hu)
  simp only [ENNReal.ofReal_zero] at hnorm
  refine hnorm.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (u k - v)).eLpNorm_ne_top]
  exact eLpNorm_congr_ae (Lp.coeFn_sub (u k) v)

private lemma ae_boundaryLp_one_monomial (n : ℕ) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      (Complex.DiskHardySpace.boundaryLp 1 (Complex.DiskHardySpace.monomial 1 n) :
        AddCircle (1 : ℝ) → ℂ) θ = (PolydiscHardyCore.circleChar θ) ^ n := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  obtain ⟨rSeq, _, hr_mem, hr_tend⟩ := exists_seq_Ioo_tendsto_nhdsLT_one
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ (hr_mem k).1
  have hr_lt1 : ∀ k : ℕ, rSeq k < 1 := fun k ↦ (hr_mem k).2
  have hmeas : TendstoInMeasure μ
      (fun k (θ : AddCircle (1 : ℝ)) ↦
        Complex.DiskHardySpace.monomial 1 n ((rSeq k : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (Complex.DiskHardySpace.boundaryLp 1 (Complex.DiskHardySpace.monomial 1 n)) := by
    have ht := tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal 1)
      (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1
        (Complex.DiskHardySpace.monomial 1 n)).comp hr_tend)
    refine ht.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hmem : rSeq k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_pos k).le, hr_lt1 k⟩
    dsimp only [Function.comp_def]
    split_ifs
    · exact Complex.DiskHardySpace.radialSliceLp_ae_eq (rSeq k) hmem.1 hmem.2 _
  obtain ⟨ns, hns_mono, hae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hae] with θ hθ
  have hlim : Tendsto (fun j ↦
      Complex.DiskHardySpace.monomial 1 n ((rSeq (ns j) : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (𝓝 ((PolydiscHardyCore.circleChar θ) ^ n)) := by
    have hrad := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hr_tend.mono_right nhdsWithin_le_nhds)).comp hns_mono.tendsto_atTop)
    have h1 := ((hrad.mul_const (PolydiscHardyCore.circleChar θ)).pow n)
    simp only [Complex.ofReal_one, one_mul] at h1
    refine h1.congr fun j ↦ ?_
    have hball : (rSeq (ns j) : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos _).le,
        PolydiscHardyCore.norm_circleChar θ, mul_one]
      exact hr_lt1 _
    dsimp only [Function.comp_def]
    exact (Complex.DiskHardySpace.monomial_apply_of_mem n hball).symm
  exact tendsto_nhds_unique hθ hlim

private lemma ae_boundaryLp_one_compPsiOmegaAlpha_monomial {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      (Complex.DiskHardySpace.boundaryLp 1
        (compPsiOmegaAlphaDiskHardyOne hω hα (Complex.DiskHardySpace.monomial 1 n)) :
        AddCircle (1 : ℝ) → ℂ) θ =
        (PolydiscHardyCore.circleChar (circleAutAddCircle hω hα θ)) ^ n := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  obtain ⟨rSeq, _, hr_mem, hr_tend⟩ := exists_seq_Ioo_tendsto_nhdsLT_one
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ (hr_mem k).1
  have hr_lt1 : ∀ k : ℕ, rSeq k < 1 := fun k ↦ (hr_mem k).2
  have hmeas : TendstoInMeasure μ
      (fun k (θ : AddCircle (1 : ℝ)) ↦
        compPsiOmegaAlphaDiskHardyOne hω hα (Complex.DiskHardySpace.monomial 1 n)
          ((rSeq k : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (Complex.DiskHardySpace.boundaryLp 1
        (compPsiOmegaAlphaDiskHardyOne hω hα (Complex.DiskHardySpace.monomial 1 n))) := by
    have ht := tendstoInMeasure_of_tendsto_Lp (ENNReal.ofReal 1)
      (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
      ((Complex.DiskHardySpace.tendsto_radialSliceLp_boundaryLp 1
        (compPsiOmegaAlphaDiskHardyOne hω hα (Complex.DiskHardySpace.monomial 1 n))).comp hr_tend)
    refine ht.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    have hmem : rSeq k ∈ Set.Ico (0 : ℝ) 1 := ⟨(hr_pos k).le, hr_lt1 k⟩
    dsimp only [Function.comp_def]
    split_ifs
    · exact Complex.DiskHardySpace.radialSliceLp_ae_eq (rSeq k) hmem.1 hmem.2 _
  obtain ⟨ns, hns_mono, hae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hae] with θ hθ
  have hcont : ContinuousAt (psiOmegaAlpha ω α) (PolydiscHardyCore.circleChar θ) :=
    (analyticOnNhd_psiOmegaAlpha_closedBall ω hα _
      (Metric.sphere_subset_closedBall (Complex.mem_unitCircleSet_iff.mpr
        (PolydiscHardyCore.norm_circleChar θ)))).continuousAt
  have hlim : Tendsto (fun j ↦
      compPsiOmegaAlphaDiskHardyOne hω hα (Complex.DiskHardySpace.monomial 1 n)
        ((rSeq (ns j) : ℂ) * PolydiscHardyCore.circleChar θ))
      atTop (𝓝 ((PolydiscHardyCore.circleChar (circleAutAddCircle hω hα θ)) ^ n)) := by
    have hrad : Tendsto (fun j ↦ (rSeq (ns j) : ℂ) * PolydiscHardyCore.circleChar θ) atTop
        (𝓝 (PolydiscHardyCore.circleChar θ)) := by
      have h0 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hr_tend.mono_right nhdsWithin_le_nhds)).comp hns_mono.tendsto_atTop).mul_const
        (PolydiscHardyCore.circleChar θ)
      simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using h0
    have h1 := ((hcont.tendsto.comp hrad).pow n)
    rw [← circleChar_circleAutAddCircle hω hα θ] at h1
    refine h1.congr fun j ↦ ?_
    have hball : (rSeq (ns j) : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos _).le,
        PolydiscHardyCore.norm_circleChar θ, mul_one]
      exact hr_lt1 _
    dsimp only [Function.comp_def]
    rw [compPsiOmegaAlphaDiskHardyOne_apply_of_mem hω hα _ hball,
      Complex.DiskHardySpace.monomial_apply_of_mem n
        (mapsTo_psiOmegaAlpha_ball hω hα hball)]
  exact tendsto_nhds_unique hθ hlim

private lemma ae_boundaryLp_one_compPsiOmegaAlpha_span {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1)
    {p : Complex.DiskHardySpace 1}
    (hp : p ∈ Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial 1))) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      (Complex.DiskHardySpace.boundaryLp 1 (compPsiOmegaAlphaDiskHardyOne hω hα p) :
        AddCircle (1 : ℝ) → ℂ) θ =
        (Complex.DiskHardySpace.boundaryLp 1 p : AddCircle (1 : ℝ) → ℂ)
          (circleAutAddCircle hω hα θ) := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  let τ := circleAutAddCircle hω hα
  have hτ_qmp := quasiMeasurePreserving_circleAutAddCircle hω hα
  induction hp using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨n, rfl⟩
      filter_upwards [ae_boundaryLp_one_compPsiOmegaAlpha_monomial hω hα n,
        hτ_qmp.ae_eq_comp (ae_boundaryLp_one_monomial n)] with θ h1 h2
      dsimp only [Function.comp_apply] at h2
      rw [h1, h2]
  | zero =>
      filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal 1) μ,
        hτ_qmp.ae_eq_comp (Lp.coeFn_zero ℂ (ENNReal.ofReal 1) μ)] with θ h1 h2
      dsimp only [Function.comp_apply] at h2
      have h0a : (Complex.DiskHardySpace.boundaryLp 1
          (compPsiOmegaAlphaDiskHardyOne hω hα 0) : AddCircle (1 : ℝ) → ℂ) θ = 0 := by
        rw [map_zero, map_zero, h1]; rfl
      have h0b : (Complex.DiskHardySpace.boundaryLp 1 (0 : Complex.DiskHardySpace 1) :
          AddCircle (1 : ℝ) → ℂ) (τ θ) = 0 := by
        rw [map_zero]; exact h2
      rw [h0a, h0b]
  | add x y _ _ ihx ihy =>
      filter_upwards [ihx, ihy,
        Lp.coeFn_add (Complex.DiskHardySpace.boundaryLp 1 (compPsiOmegaAlphaDiskHardyOne hω hα x))
          (Complex.DiskHardySpace.boundaryLp 1 (compPsiOmegaAlphaDiskHardyOne hω hα y)),
        hτ_qmp.ae_eq_comp (Lp.coeFn_add (Complex.DiskHardySpace.boundaryLp 1 x)
          (Complex.DiskHardySpace.boundaryLp 1 y))] with θ hx hy hadd1 hadd2
      dsimp only [Function.comp_apply] at hadd2
      simp only [map_add] at hadd1 hadd2 ⊢
      rw [hadd1, Pi.add_apply, hx, hy, hadd2, Pi.add_apply]
  | smul c x _ ihx =>
      filter_upwards [ihx,
        Lp.coeFn_smul c
          (Complex.DiskHardySpace.boundaryLp 1 (compPsiOmegaAlphaDiskHardyOne hω hα x)),
        hτ_qmp.ae_eq_comp (Lp.coeFn_smul c (Complex.DiskHardySpace.boundaryLp 1 x))] with
        θ hx hsm1 hsm2
      dsimp only [Function.comp_apply] at hsm2
      simp only [map_smul] at hsm1 hsm2 ⊢
      rw [hsm1, Pi.smul_apply, hx, hsm2, Pi.smul_apply]

private lemma ae_eq_comp_of_tendsto_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ 0) {τ : α → α} (hτ_qmp : QuasiMeasurePreserving τ μ μ)
    {u v : ℕ → Lp ℂ p μ} {u₀ v₀ : Lp ℂ p μ}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (hae_seq : ∀ k : ℕ, ∀ᵐ x ∂μ, (u k : α → ℂ) x = (v k : α → ℂ) (τ x)) :
    ∀ᵐ x ∂μ, (u₀ : α → ℂ) x = (v₀ : α → ℂ) (τ x) := by
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp p hp hv).exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hms_ae⟩ :=
    ((tendstoInMeasure_of_tendsto_Lp p hp hu).comp
      hns_mono.tendsto_atTop).exists_seq_tendsto_ae
  have hall_seq : ∀ᵐ x ∂μ, ∀ j : ℕ,
      (u (ns (ms j)) : α → ℂ) x = (v (ns (ms j)) : α → ℂ) (τ x) :=
    ae_all_iff.mpr fun j ↦ hae_seq _
  filter_upwards [hms_ae, hτ_qmp.tendsto_ae.eventually hns_ae, hall_seq] with x h1 h2 h3
  have h2' : Tendsto (fun j ↦ (v (ns (ms j)) : α → ℂ) (τ x)) atTop (𝓝 ((v₀ : α → ℂ) (τ x))) :=
    h2.comp hms_mono.tendsto_atTop
  have h1' : Tendsto (fun j ↦ (v (ns (ms j)) : α → ℂ) (τ x)) atTop (𝓝 ((u₀ : α → ℂ) x)) :=
    h1.congr fun j ↦ h3 j
  exact tendsto_nhds_unique h1' h2'

private lemma ae_boundaryLp_one_op_eq_comp_of_span
    (T : Complex.DiskHardySpace 1 →L[ℂ] Complex.DiskHardySpace 1)
    {τ : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)}
    (hτ_qmp : QuasiMeasurePreserving τ
      PolydiscHardyCore.unitCircleMeasure PolydiscHardyCore.unitCircleMeasure)
    (hspan : ∀ p ∈ Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial 1)),
      ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
        (Complex.DiskHardySpace.boundaryLp 1 (T p) : AddCircle (1 : ℝ) → ℂ) θ =
          (Complex.DiskHardySpace.boundaryLp 1 p : AddCircle (1 : ℝ) → ℂ) (τ θ))
    (f : Complex.DiskHardySpace 1) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      (Complex.DiskHardySpace.boundaryLp 1 (T f) : AddCircle (1 : ℝ) → ℂ) θ =
        (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) (τ θ) := by
  have hdense := Complex.DiskHardySpace.dense_span_monomial 1
  have hseq_exists : ∀ k : ℕ,
      ∃ p ∈ Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial 1)),
        ‖f - p‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hrad_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨p, hp_mem, hp_ball⟩ :=
      hdense.exists_mem_open Metric.isOpen_ball ⟨f, Metric.mem_ball_self hrad_pos⟩
    refine ⟨p, hp_mem, ?_⟩
    rw [mem_ball_iff_norm, norm_sub_rev] at hp_ball
    exact hp_ball
  choose pSeq hpSeq_mem hpSeq_norm using hseq_exists
  have hLp_conv : Tendsto (fun k ↦ Complex.DiskHardySpace.boundaryLp 1 (pSeq k)) atTop
      (𝓝 (Complex.DiskHardySpace.boundaryLp 1 f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev]
    exact (hpSeq_norm k).le
  have hcomp_Lp_conv : Tendsto (fun k ↦ Complex.DiskHardySpace.boundaryLp 1 (T (pSeq k))) atTop
      (𝓝 (Complex.DiskHardySpace.boundaryLp 1 (T f))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun k : ℕ ↦ ‖T‖ * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖T‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim0
    rw [← map_sub, ← map_sub, LinearIsometry.norm_map]
    refine (ContinuousLinearMap.le_opNorm T (pSeq k - f)).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hpSeq_norm k).le (norm_nonneg _)
  exact ae_eq_comp_of_tendsto_Lp (ENNReal.ofReal 1)
    (ENNReal.ofReal_pos.mpr zero_lt_one).ne' hτ_qmp hcomp_Lp_conv hLp_conv
    (fun k ↦ hspan _ (hpSeq_mem k))

private lemma ae_boundaryLp_one_compPsiOmegaAlpha {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (f : Complex.DiskHardySpace 1) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      (Complex.DiskHardySpace.boundaryLp 1 (compPsiOmegaAlphaDiskHardyOne hω hα f) :
        AddCircle (1 : ℝ) → ℂ) θ =
        (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ)
          (circleAutAddCircle hω hα θ) :=
  ae_boundaryLp_one_op_eq_comp_of_span (compPsiOmegaAlphaDiskHardyOne hω hα)
    (quasiMeasurePreserving_circleAutAddCircle hω hα)
    (fun _ hp ↦ ae_boundaryLp_one_compPsiOmegaAlpha_span hω hα hp) f

/-- Precomposition with `psiOmegaAlpha ω α` preserves `PolydiscHardyCore.unitCircleMeasure`-a.e.
boundary modulus equality on `Complex.DiskHardySpace 1`. -/
theorem ae_norm_boundaryLp_one_compPsiOmegaAlpha_eq {ω α : ℂ}
    (hω : ω ∈ Metric.sphere (0 : ℂ) 1) (hα : α ∈ Metric.ball (0 : ℂ) 1)
    {f g : Complex.DiskHardySpace 1}
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(Complex.DiskHardySpace.boundaryLp 1 g : AddCircle (1 : ℝ) → ℂ) θ‖) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(Complex.DiskHardySpace.boundaryLp 1 (compPsiOmegaAlphaDiskHardyOne hω hα f) :
          AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(Complex.DiskHardySpace.boundaryLp 1 (compPsiOmegaAlphaDiskHardyOne hω hα g) :
          AddCircle (1 : ℝ) → ℂ) θ‖ := by
  have hτ_qmp := quasiMeasurePreserving_circleAutAddCircle hω hα
  filter_upwards [ae_boundaryLp_one_compPsiOmegaAlpha hω hα f,
    ae_boundaryLp_one_compPsiOmegaAlpha hω hα g, hτ_qmp.ae_eq_comp hbdry] with θ h1 h2 h3
  rw [h1, h2]
  exact h3

end HardyComposition

/-! ### Section 3: Euclidean Circles Inside $\mathbb{D}$ as $\Psi_{1, \alpha}(r\mathbb{T})$ -/

section CircleParametrization

/-- **Circle parametrization by $\Psi_{1, \alpha}$**: every Euclidean circle
`Metric.sphere c R` strictly inside `Metric.ball (0 : ℂ) 1` (`0 < R`, `‖c‖ + R < 1`) is the image
of a concentric circle `Metric.sphere (0 : ℂ) r` (`r ∈ Set.Ioo (0 : ℝ) 1`) under
`psiOmegaAlpha 1 α` for some `α ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_psiOmegaAlpha_image_sphere_eq_sphere {c : ℂ} {R : ℝ}
    (hR0 : 0 < R) (hcR : ‖c‖ + R < 1) :
    ∃ α ∈ Metric.ball (0 : ℂ) 1, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      psiOmegaAlpha 1 α '' Metric.sphere (0 : ℂ) r = Metric.sphere c R := by
  let d : ℝ := ‖c‖
  have hd0 : 0 ≤ d := norm_nonneg c
  let a : ℝ := d - R
  let b : ℝ := d + R
  have ha_gt : -1 < a := by dsimp [a, d]; linarith
  have hb_lt : b < 1 := hcR
  have hab : a < b := by dsimp [a, b]; linarith
  have ha_lt1 : a < 1 := hab.trans hb_lt
  have hb_gt : -1 < b := ha_gt.trans hab
  let A : ℝ := (1 - a) / (1 + a)
  let B : ℝ := (1 - b) / (1 + b)
  have hA_pos : 0 < A := div_pos (by linarith) (by linarith)
  have hB_pos : 0 < B := div_pos (by linarith) (by linarith)
  have hBA : B < A := by
    dsimp [A, B]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  let p : ℝ := Real.sqrt (A * B)
  let q : ℝ := Real.sqrt (A / B)
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (mul_pos hA_pos hB_pos)
  have hq_gt1 : 1 < q := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hB_pos).mpr hBA)
  let t : ℝ := (1 - p) / (1 + p)
  let r : ℝ := (q - 1) / (q + 1)
  have ht_abs : |t| < 1 := by
    rw [abs_lt]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hp_eq : (1 - t) / (1 + t) = p := by
    dsimp [t]; field_simp [(by linarith : (0 : ℝ) < 1 + p).ne']; ring
  have hq_eq : (1 + r) / (1 - r) = q := by
    dsimp [r]; field_simp [(by linarith : (0 : ℝ) < q + 1).ne']; ring
  have hpq_mul : p * q = A := by
    dsimp [p, q]
    rw [← Real.sqrt_mul (mul_nonneg hA_pos.le hB_pos.le),
      show A * B * (A / B) = A ^ 2 by field_simp [hB_pos.ne'],
      Real.sqrt_sq hA_pos.le]
  have hpq_div : p / q = B := by
    dsimp [p, q]
    rw [← Real.sqrt_div (mul_nonneg hA_pos.le hB_pos.le),
      show A * B / (A / B) = B ^ 2 by field_simp [hA_pos.ne', hB_pos.ne'],
      Real.sqrt_sq hB_pos.le]
  have h1tr_pos : 0 < 1 - t * r := by
    have : |t * r| < 1 := by
      rw [abs_mul, abs_of_pos hr_mem.1]
      nlinarith [abs_nonneg t, hr_mem.1, hr_mem.2]
    linarith [abs_lt.mp this]
  have h1tr_add_pos : 0 < 1 + t * r := by
    have : |t * r| < 1 := by
      rw [abs_mul, abs_of_pos hr_mem.1]
      nlinarith [abs_nonneg t, hr_mem.1, hr_mem.2]
    linarith [abs_lt.mp this]
  have ha_eq : (t - r) / (1 - t * r) = a := by
    have hnum : 1 - (t - r) / (1 - t * r) = ((1 - t) * (1 + r)) / (1 - t * r) := by
      field_simp [h1tr_pos.ne']; ring
    have hden : 1 + (t - r) / (1 - t * r) = ((1 + t) * (1 - r)) / (1 - t * r) := by
      field_simp [h1tr_pos.ne']; ring
    have hrel : (1 - a) / (1 + a) =
        (1 - (t - r) / (1 - t * r)) / (1 + (t - r) / (1 - t * r)) := by
      rw [hnum, hden, div_div_div_cancel_right₀ h1tr_pos.ne', ← div_mul_div_comm,
        hp_eq, hq_eq, hpq_mul]
    have hden2 : 0 < 1 + (t - r) / (1 - t * r) := by
      rw [hden]
      exact div_pos (mul_pos (by linarith [abs_lt.mp ht_abs]) (sub_pos.mpr hr_mem.2)) h1tr_pos
    rw [div_eq_div_iff (by linarith) hden2.ne'] at hrel
    linarith [show (1 - (t - r) / (1 - t * r)) * (1 + a) -
      (1 - a) * (1 + (t - r) / (1 - t * r)) = 2 * (a - (t - r) / (1 - t * r)) by ring]
  have hb_eq : (t + r) / (1 + t * r) = b := by
    have hnum : 1 - (t + r) / (1 + t * r) = ((1 - t) * (1 - r)) / (1 + t * r) := by
      field_simp [h1tr_add_pos.ne']; ring
    have hden : 1 + (t + r) / (1 + t * r) = ((1 + t) * (1 + r)) / (1 + t * r) := by
      field_simp [h1tr_add_pos.ne']; ring
    have halg : ((1 - t) * (1 - r)) / ((1 + t) * (1 + r)) =
        ((1 - t) / (1 + t)) / ((1 + r) / (1 - r)) := by
      field_simp [(by linarith [abs_lt.mp ht_abs] : 1 + t ≠ 0),
        (sub_ne_zero.mpr hr_mem.2.ne'), (by linarith [hr_mem.1] : 1 + r ≠ 0)]
    have hrel : (1 - b) / (1 + b) =
        (1 - (t + r) / (1 + t * r)) / (1 + (t + r) / (1 + t * r)) := by
      rw [hnum, hden, div_div_div_cancel_right₀ h1tr_add_pos.ne', halg,
        hp_eq, hq_eq, hpq_div]
    have hden2 : 0 < 1 + (t + r) / (1 + t * r) := by
      rw [hden]
      exact div_pos (mul_pos (by linarith [abs_lt.mp ht_abs]) (by linarith [hr_mem.1])) h1tr_add_pos
    rw [div_eq_div_iff (by linarith) hden2.ne'] at hrel
    linarith [show (1 - (t + r) / (1 + t * r)) * (1 + b) -
      (1 - b) * (1 + (t + r) / (1 + t * r)) = 2 * (b - (t + r) / (1 + t * r)) by ring]
  have h1t2r2_pos : 0 < 1 - t ^ 2 * r ^ 2 := by
    have : t ^ 2 * r ^ 2 < 1 := by
      have ht2 : t ^ 2 < 1 := by nlinarith [abs_lt.mp ht_abs]
      have hr2 : r ^ 2 < 1 := by nlinarith [hr_mem.1, hr_mem.2]
      nlinarith [sq_nonneg t, sq_nonneg r]
    linarith
  have hd_rel : t * (1 - r ^ 2) = d * (1 - t ^ 2 * r ^ 2) := by
    have hsum : (t - r) / (1 - t * r) + (t + r) / (1 + t * r) = a + b := by rw [ha_eq, hb_eq]
    have hab_sum : a + b = 2 * d := by dsimp [a, b]; ring
    rw [hab_sum] at hsum
    field_simp [h1tr_pos.ne', h1tr_add_pos.ne'] at hsum
    linarith [show (t - r) * (1 + t * r) + (1 - t * r) * (t + r) = 2 * (t * (1 - r ^ 2)) by ring,
      show (1 - t * r) * (1 + t * r) * 2 * d = 2 * (d * (1 - t ^ 2 * r ^ 2)) by ring]
  have hR_rel : r * (1 - t ^ 2) = R * (1 - t ^ 2 * r ^ 2) := by
    have hsub : (t + r) / (1 + t * r) - (t - r) / (1 - t * r) = b - a := by rw [ha_eq, hb_eq]
    have hab_sub : b - a = 2 * R := by dsimp [a, b]; ring
    rw [hab_sub] at hsub
    field_simp [h1tr_pos.ne', h1tr_add_pos.ne'] at hsub
    linarith [show (t + r) * (1 - t * r) - (1 + t * r) * (t - r) = 2 * (r * (1 - t ^ 2)) by ring,
      show (1 + t * r) * (1 - t * r) * 2 * R = 2 * (R * (1 - t ^ 2 * r ^ 2)) by ring]
  have hdR_sq_rel : t ^ 2 - r ^ 2 = (d ^ 2 - R ^ 2) * (1 - t ^ 2 * r ^ 2) := by
    apply mul_right_cancel₀ h1t2r2_pos.ne'
    have hdiff_sq : (d * (1 - t ^ 2 * r ^ 2)) ^ 2 - (R * (1 - t ^ 2 * r ^ 2)) ^ 2 =
        (t * (1 - r ^ 2)) ^ 2 - (r * (1 - t ^ 2)) ^ 2 := by
      rw [← hd_rel, ← hR_rel]
    have hid1 : (d * (1 - t ^ 2 * r ^ 2)) ^ 2 - (R * (1 - t ^ 2 * r ^ 2)) ^ 2 =
        ((d ^ 2 - R ^ 2) * (1 - t ^ 2 * r ^ 2)) * (1 - t ^ 2 * r ^ 2) := by ring
    have hid2 : (t * (1 - r ^ 2)) ^ 2 - (r * (1 - t ^ 2)) ^ 2 =
        (t ^ 2 - r ^ 2) * (1 - t ^ 2 * r ^ 2) := by ring
    linarith
  let u : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    split_ifs with hc0
    · exact norm_one
    · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg c), div_self (norm_ne_zero_iff.mpr hc0)]
  have hc_eq : c = (d : ℂ) * u := by
    dsimp only [u, d]
    split_ifs with hc0
    · simp [hc0]
    · have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      field_simp [hne]
  let α : ℂ := (t : ℂ) * u
  have hα_mem : α ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
    exact ht_abs
  refine ⟨α, hα_mem, r, hr_mem, ?_⟩
  have hiff_sphere : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      psiOmegaAlpha 1 α z ∈ Metric.sphere (0 : ℂ) r ↔ z ∈ Metric.sphere c R := by
    intro z hz
    have hden_ne : 1 - starRingEnd ℂ α * z ≠ 0 := one_sub_conj_mul_ne_zero_of_mem_ball hα_mem hz
    rw [mem_sphere_zero_iff_norm, mem_sphere_iff_norm, psiOmegaAlpha_apply, one_mul, norm_div,
      div_eq_iff (norm_ne_zero_iff.mpr hden_ne),
      ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr_mem.1.le (norm_nonneg _)),
      ← sq_eq_sq₀ (norm_nonneg _) hR0.le]
    let w : ℂ := z * starRingEnd ℂ u
    have hu_unit : u * starRingEnd ℂ u = 1 := by
      rw [Complex.mul_conj', hu_norm, Complex.ofReal_one]; norm_num
    have hstaru_unit : starRingEnd ℂ u * u = 1 := by
      rw [Complex.conj_mul', hu_norm, Complex.ofReal_one]; norm_num
    have hnorm1 : ‖α - z‖ ^ 2 = ‖(t : ℂ) - w‖ ^ 2 := by
      have heq : α - z = ((t : ℂ) - w) * u := by
        dsimp only [α, w]
        calc (t : ℂ) * u - z = (t : ℂ) * u - z * (starRingEnd ℂ u * u) := by
                rw [hstaru_unit, mul_one]
          _ = ((t : ℂ) - z * starRingEnd ℂ u) * u := by ring
      rw [heq, norm_mul, hu_norm, mul_one]
    have hnorm2 : ‖1 - starRingEnd ℂ α * z‖ ^ 2 = ‖1 - (t : ℂ) * w‖ ^ 2 := by
      dsimp only [α, w]
      rw [map_mul, Complex.conj_ofReal]
      congr 2; ring
    have hnorm3 : ‖z - c‖ ^ 2 = ‖w - (d : ℂ)‖ ^ 2 := by
      have heq : z - c = (w - (d : ℂ)) * u := by
        rw [hc_eq]
        dsimp only [w]
        calc z - (d : ℂ) * u = z * (starRingEnd ℂ u * u) - (d : ℂ) * u := by
                rw [hstaru_unit, mul_one]
          _ = (z * starRingEnd ℂ u - (d : ℂ)) * u := by ring
      rw [heq, norm_mul, hu_norm, mul_one]
    rw [hnorm1, mul_pow, hnorm2, hnorm3]
    have hsq_A : ‖(t : ℂ) - w‖ ^ 2 = t ^ 2 - 2 * t * w.re + Complex.normSq w := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
        Complex.normSq_apply]
      ring
    have hsq_B : ‖1 - (t : ℂ) * w‖ ^ 2 = 1 - 2 * t * w.re + t ^ 2 * Complex.normSq w := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_im,
        Complex.one_im, Complex.mul_im, Complex.ofReal_im, zero_sub, Complex.normSq_apply]
      ring
    have hsq_C : ‖w - (d : ℂ)‖ ^ 2 = Complex.normSq w - 2 * d * w.re + d ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
        Complex.normSq_apply]
      ring
    rw [hsq_A, hsq_B, hsq_C]
    have hpoly : (t ^ 2 - 2 * t * w.re + Complex.normSq w) -
        r ^ 2 * (1 - 2 * t * w.re + t ^ 2 * Complex.normSq w) =
        (1 - t ^ 2 * r ^ 2) * (Complex.normSq w - 2 * d * w.re + d ^ 2 - R ^ 2) := by
      calc (t ^ 2 - 2 * t * w.re + Complex.normSq w) -
            r ^ 2 * (1 - 2 * t * w.re + t ^ 2 * Complex.normSq w)
          = (1 - t ^ 2 * r ^ 2) * Complex.normSq w - 2 * (t * (1 - r ^ 2)) * w.re +
              (t ^ 2 - r ^ 2) := by ring
        _ = (1 - t ^ 2 * r ^ 2) * Complex.normSq w -
              2 * (d * (1 - t ^ 2 * r ^ 2)) * w.re +
              ((d ^ 2 - R ^ 2) * (1 - t ^ 2 * r ^ 2)) := by rw [hd_rel, hdR_sq_rel]
        _ = (1 - t ^ 2 * r ^ 2) * (Complex.normSq w - 2 * d * w.re + d ^ 2 - R ^ 2) := by ring
    constructor
    · intro h
      have h0 : (1 - t ^ 2 * r ^ 2) * (Complex.normSq w - 2 * d * w.re + d ^ 2 - R ^ 2) = 0 := by
        linarith
      have h0' := (mul_eq_zero.mp h0).resolve_left h1t2r2_pos.ne'
      linarith
    · intro h
      have h0 : (1 - t ^ 2 * r ^ 2) * (Complex.normSq w - 2 * d * w.re + d ^ 2 - R ^ 2) = 0 := by
        rw [show Complex.normSq w - 2 * d * w.re + d ^ 2 - R ^ 2 = 0 by linarith, mul_zero]
      linarith
  ext z
  simp only [mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw_cl : w ∈ Metric.closedBall (0 : ℂ) 1 :=
      Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (by
        rw [mem_sphere_zero_iff_norm.mp hw]; exact hr_mem.2))
    have h1 : psiOmegaAlpha 1 α (psiOmegaAlpha 1 α w) ∈ Metric.sphere (0 : ℂ) r := by
      rw [psiOmegaAlpha_one_involutive hα_mem hw_cl]; exact hw
    exact (hiff_sphere _ (mapsTo_psiOmegaAlpha_closedBall (by simp) hα_mem hw_cl)).mp h1
  · intro hz
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (by
        have htri := norm_add_le c (z - c)
        rw [add_sub_cancel, mem_sphere_iff_norm.mp hz] at htri
        linarith))
    refine ⟨psiOmegaAlpha 1 α z, (hiff_sphere z hz_cl).mpr hz,
      psiOmegaAlpha_one_involutive hα_mem hz_cl⟩

end CircleParametrization

end Papers.arxiv_2403_16255
