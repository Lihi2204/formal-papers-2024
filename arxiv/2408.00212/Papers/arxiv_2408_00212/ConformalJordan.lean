module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Koya Sakakibara, "Well-conditioned dipole-type method of fundamental solutions: derivation and its
mathematical analysis", arXiv:2408.00212 (2024-07-31), https://arxiv.org/abs/2408.00212v1. Original
paper copyright (c) 2024 Koya Sakakibara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2408_00212/README.md. -/

public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Conformal-Mapping DSM-QR Perturbation Identity and Jordan Domain Examples

This module formalizes Section 5.2 (Jordan regions) of Koya Sakakibara,
*Well-conditioned dipole-type method of fundamental solutions: derivation and its mathematical
analysis* (`arXiv:2408.00212`), covering the conformal perturbation decomposition of the dipole
kernel, the unit outward normal under a conformal map, and the two Jordan-region benchmark maps.

## Main declarations

- **Conformal perturbation identity and outward normal**:
  `jordanDipolePerturb`, `jordanDipolePerturb_def`, `jordanDipoleBasis`, `jordanDipoleBasis_def`,
  `jordanDipoleBasis_diskKernel`, `neg_re_div_eq_jordanDipolePerturb_add`,
  `fderiv_planarNewtonianKernel_sub_eq_re`, `fderiv_planarNewtonianKernel_perturb`,
  `fderiv_planarNewtonianKernel_perturb_polar`, `conformalOutwardNormal`,
  `conformalOutwardNormal_def`, `norm_conformalOutwardNormal`, `conformalOutwardNormal_id`.
- **Example 1 (polynomial conformal map)**:
  `jordanExample1Map`, `jordanExample1Map_def`, `differentiable_jordanExample1Map`,
  `deriv_jordanExample1Map`, `deriv_jordanExample1Map_ne_zero`, `injOn_jordanExample1Map`,
  `isJordanDomain_jordanExample1`, `disjoint_jordanExample1_closure_singular`,
  `norm_conformalOutwardNormal_jordanExample1`.
- **Example 2 (shifted Joukowski transformation)**:
  `jordanExample2Shift`, `jordanExample2Shift_def`, `jordanExample2Map`, `jordanExample2Map_def`,
  `norm_jordanExample2Shift_gt`, `differentiableOn_jordanExample2Map`, `deriv_jordanExample2Map`,
  `deriv_jordanExample2Map_ne_zero`, `injOn_jordanExample2Map`, `isJordanCurve_jordanExample2`,
  `isJordanDomain_jordanExample2`, `disjoint_jordanExample2_filledHull_singular`,
  `disjoint_jordanExample2_colloc_singular`, `norm_conformalOutwardNormal_jordanExample2`.

## Source correspondence

Corresponds to Section 5.2 of `main.tex` (`lines 990–1091`):
- Conformal kernel decomposition (`lines 1012–1018`): `jordanDipolePerturb`,
  `neg_re_div_eq_jordanDipolePerturb_add`, `fderiv_planarNewtonianKernel_perturb`,
  `conformalOutwardNormal`, `norm_conformalOutwardNormal`.
- Conformal DSM-QR modified basis (`lines 1019–1022`): `jordanDipoleBasis`.
- Example 1 (`\label{ex:Jordan_1}`, `lines 1026–1032`): `jordanExample1Map`,
  `differentiable_jordanExample1Map`, `deriv_jordanExample1Map`, `deriv_jordanExample1Map_ne_zero`,
  `injOn_jordanExample1Map`, `isJordanDomain_jordanExample1`.
- Example 2 (`\label{ex:Jordan_2}`, `lines 1058–1066`): `jordanExample2Shift`,
  `jordanExample2Map`, `norm_jordanExample2Shift_gt`, `differentiableOn_jordanExample2Map`,
  `injOn_jordanExample2Map`, `isJordanCurve_jordanExample2`, `isJordanDomain_jordanExample2`,
  `disjoint_jordanExample2_colloc_singular`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_00212

open Complex Metric Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ## Conformal perturbation identity and outward normal -/

/-- The conformal perturbation term of the dipole basis function, obtained by subtracting the
reference disk dipole kernel `-(νdisk / (z - w)).re` from the conformal image dipole kernel
`-(νζ / (Ψ z - ζ)).re`. -/
def jordanDipolePerturb (Ψ : ℂ → ℂ) (νζ νdisk z ζ w : ℂ) : ℝ :=
  -((νζ / (Ψ z - ζ) - νdisk / (z - w)).re)

/-- Defining equation for `Papers.arxiv_2408_00212.jordanDipolePerturb`. -/
theorem jordanDipolePerturb_def (Ψ : ℂ → ℂ) (νζ νdisk z ζ w : ℂ) :
    jordanDipolePerturb Ψ νζ νdisk z ζ w = -((νζ / (Ψ z - ζ) - νdisk / (z - w)).re) :=
  rfl

@[simp, grind =]
theorem jordanDipolePerturb_zero (Ψ : ℂ → ℂ) (z ζ w : ℂ) :
    jordanDipolePerturb Ψ 0 0 z ζ w = 0 := by
  simp [jordanDipolePerturb]

/-- The conformal DSM-QR modified basis function formed by adding the disk DSM-QR basis function
`ψ` to the conformal dipole perturbation `jordanDipolePerturb Ψ νζ νdisk z ζ w`. -/
def jordanDipoleBasis (Ψ : ℂ → ℂ) (νζ νdisk : ℂ) (ψ : ℝ) (z ζ w : ℂ) : ℝ :=
  jordanDipolePerturb Ψ νζ νdisk z ζ w + ψ

/-- Defining equation for `Papers.arxiv_2408_00212.jordanDipoleBasis`. -/
theorem jordanDipoleBasis_def (Ψ : ℂ → ℂ) (νζ νdisk : ℂ) (ψ : ℝ) (z ζ w : ℂ) :
    jordanDipoleBasis Ψ νζ νdisk ψ z ζ w = jordanDipolePerturb Ψ νζ νdisk z ζ w + ψ :=
  rfl

@[simp, grind =]
theorem jordanDipoleBasis_zero (Ψ : ℂ → ℂ) (νζ νdisk z ζ w : ℂ) :
    jordanDipoleBasis Ψ νζ νdisk 0 z ζ w = jordanDipolePerturb Ψ νζ νdisk z ζ w := by
  simp [jordanDipoleBasis]

/-- Algebraic conformal perturbation identity decomposing the image dipole kernel into the
perturbation term `jordanDipolePerturb Ψ νζ νdisk z ζ w` and the reference disk dipole kernel. -/
theorem neg_re_div_eq_jordanDipolePerturb_add (Ψ : ℂ → ℂ) (νζ νdisk z ζ w : ℂ) :
    -(νζ / (Ψ z - ζ)).re =
      jordanDipolePerturb Ψ νζ νdisk z ζ w + -(νdisk / (z - w)).re := by
  rw [jordanDipolePerturb_def, Complex.sub_re]
  ring

/-- Replacing the placeholder `ψ` in `jordanDipoleBasis` by the reference disk dipole kernel
`-(νdisk / (z - w)).re` recovers the target domain dipole kernel `-(νζ / (Ψ z - ζ)).re`. -/
theorem jordanDipoleBasis_diskKernel (Ψ : ℂ → ℂ) (νζ νdisk z ζ w : ℂ) :
    jordanDipoleBasis Ψ νζ νdisk (-(νdisk / (z - w)).re) z ζ w =
      -(νζ / (Ψ z - ζ)).re := by
  rw [jordanDipoleBasis_def, ← neg_re_div_eq_jordanDipolePerturb_add]

/-- Away from its pole `a`, the directional derivative of the translated planar Newtonian kernel
`p ↦ TauCeti.planarNewtonianKernel (p - a)` at `z` in direction `ν` equals
`(2 * Real.pi)⁻¹ * -(ν / (z - a)).re`. -/
theorem fderiv_planarNewtonianKernel_sub_eq_re {z a ν : ℂ} (hza : z ≠ a) :
    fderiv ℝ (fun p : ℂ ↦ TauCeti.planarNewtonianKernel (p - a)) z ν =
      (2 * Real.pi)⁻¹ * -(ν / (z - a)).re := by
  rw [TauCeti.fderiv_planarNewtonianKernel_sub_apply]
  have hnorm_sq : ‖z - a‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))
  have hinner : ⟪z - a, ν⟫_ℝ = ν.re * (z - a).re + ν.im * (z - a).im := by
    rw [real_inner_comm, Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hdiv : (ν / (z - a)).re * ‖z - a‖ ^ 2 = ⟪z - a, ν⟫_ℝ := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, add_mul, div_mul_cancel₀ _ hnorm_sq,
      div_mul_cancel₀ _ hnorm_sq, hinner]
  rw [(eq_mul_inv_iff_mul_eq₀ hnorm_sq).mpr hdiv]
  ring

/-- Normalized `(2π)⁻¹` conformal perturbation identity for the directional derivative of
`TauCeti.planarNewtonianKernel`, valid away from both singularities `Ψ z = ζ` and `z = w`. -/
theorem fderiv_planarNewtonianKernel_perturb {Ψ : ℂ → ℂ} {νζ νdisk z ζ w : ℂ}
    (hzζ : Ψ z ≠ ζ) (hzw : z ≠ w) :
    fderiv ℝ (fun p : ℂ ↦ TauCeti.planarNewtonianKernel (p - ζ)) (Ψ z) νζ =
      (2 * Real.pi)⁻¹ * jordanDipolePerturb Ψ νζ νdisk z ζ w +
        fderiv ℝ (fun p : ℂ ↦ TauCeti.planarNewtonianKernel (p - w)) z νdisk := by
  rw [fderiv_planarNewtonianKernel_sub_eq_re hzζ, fderiv_planarNewtonianKernel_sub_eq_re hzw,
    neg_re_div_eq_jordanDipolePerturb_add Ψ νζ νdisk z ζ w, mul_add]

/-- Candidate unit outward normal vector to the image curve `φ ↦ Ψ (R * exp (I * φ))` at angle
`φ`, obtained by normalizing `deriv Ψ (R * exp (I * φ)) * exp (I * φ)`. When the complex
derivative vanishes, division by zero in Lean yields `0`. -/
def conformalOutwardNormal (Ψ : ℂ → ℂ) (R φ : ℝ) : ℂ :=
  (deriv Ψ (R * Complex.exp (Complex.I * φ)) * Complex.exp (Complex.I * φ)) /
    ‖deriv Ψ (R * Complex.exp (Complex.I * φ))‖

/-- Defining equation for `Papers.arxiv_2408_00212.conformalOutwardNormal`. -/
theorem conformalOutwardNormal_def (Ψ : ℂ → ℂ) (R φ : ℝ) :
    conformalOutwardNormal Ψ R φ =
      (deriv Ψ (R * Complex.exp (Complex.I * φ)) * Complex.exp (Complex.I * φ)) /
        ‖deriv Ψ (R * Complex.exp (Complex.I * φ))‖ :=
  rfl

/-- Whenever `deriv Ψ (R * Complex.exp (Complex.I * φ)) ≠ 0`, `conformalOutwardNormal Ψ R φ`
is a unit complex vector. -/
theorem norm_conformalOutwardNormal {Ψ : ℂ → ℂ} {R φ : ℝ}
    (hderiv : deriv Ψ (R * Complex.exp (Complex.I * φ)) ≠ 0) :
    ‖conformalOutwardNormal Ψ R φ‖ = 1 := by
  rw [conformalOutwardNormal_def, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  have hexp : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hpos : 0 < ‖deriv Ψ (R * Complex.exp (Complex.I * φ))‖ := norm_pos_iff.mpr hderiv
  rw [hexp, mul_one, div_self hpos.ne']

@[simp, grind =]
theorem conformalOutwardNormal_id (R φ : ℝ) :
    conformalOutwardNormal id R φ = Complex.exp (Complex.I * φ) := by
  simp [conformalOutwardNormal_def]

/-- Polar-coordinate conformal perturbation identity specializing
`fderiv_planarNewtonianKernel_perturb` to `z = r * exp (I * θ)`, `w = R * exp (I * φ)`,
`ζ = Ψ (R * exp (I * φ))`, and the outward normals `conformalOutwardNormal Ψ R φ` and
`exp (I * φ)`. -/
theorem fderiv_planarNewtonianKernel_perturb_polar {Ψ : ℂ → ℂ} {r R θ φ : ℝ}
    (hΨ : Ψ (r * Complex.exp (Complex.I * θ)) ≠ Ψ (R * Complex.exp (Complex.I * φ)))
    (hz : (r : ℂ) * Complex.exp (Complex.I * θ) ≠ R * Complex.exp (Complex.I * φ)) :
    fderiv ℝ (fun p : ℂ ↦ TauCeti.planarNewtonianKernel (p - Ψ (R * Complex.exp (Complex.I * φ))))
        (Ψ (r * Complex.exp (Complex.I * θ))) (conformalOutwardNormal Ψ R φ) =
      (2 * Real.pi)⁻¹ * jordanDipolePerturb Ψ (conformalOutwardNormal Ψ R φ)
          (Complex.exp (Complex.I * φ)) (r * Complex.exp (Complex.I * θ))
          (Ψ (R * Complex.exp (Complex.I * φ))) (R * Complex.exp (Complex.I * φ)) +
        fderiv ℝ (fun p : ℂ ↦ TauCeti.planarNewtonianKernel (p - R * Complex.exp (Complex.I * φ)))
          (r * Complex.exp (Complex.I * θ)) (Complex.exp (Complex.I * φ)) :=
  fderiv_planarNewtonianKernel_perturb hΨ hz

/-! ## Example 1: polynomial conformal map -/

/-- The polynomial conformal map `Ψ(z) = (4/5) z + (1/10) z^5` from Example 1. -/
def jordanExample1Map (z : ℂ) : ℂ :=
  (4 / 5 : ℂ) * z + (1 / 10 : ℂ) * z ^ 5

/-- Defining equation for `Papers.arxiv_2408_00212.jordanExample1Map`. -/
theorem jordanExample1Map_def (z : ℂ) :
    jordanExample1Map z = (4 / 5 : ℂ) * z + (1 / 10 : ℂ) * z ^ 5 :=
  rfl

@[simp, grind =]
theorem jordanExample1Map_zero : jordanExample1Map 0 = 0 := by
  simp [jordanExample1Map]

@[simp, grind =]
theorem jordanExample1Map_neg (z : ℂ) :
    jordanExample1Map (-z) = -jordanExample1Map z := by
  simp only [jordanExample1Map]
  ring

/-- `jordanExample1Map` is entire (complex differentiable on all of `ℂ`). -/
theorem differentiable_jordanExample1Map : Differentiable ℂ jordanExample1Map := by
  unfold jordanExample1Map
  fun_prop

/-- The complex derivative of `jordanExample1Map` is `(4/5) + (1/2) z^4`. -/
@[simp]
theorem deriv_jordanExample1Map (z : ℂ) :
    deriv jordanExample1Map z = (4 / 5 : ℂ) + (1 / 2 : ℂ) * z ^ 4 := by
  have h1 := (hasDerivAt_id z).const_mul (4 / 5 : ℂ)
  have h2 := (hasDerivAt_pow 5 z).const_mul (1 / 10 : ℂ)
  have h3 := h1.add h2
  have hfn : ((fun x : ℂ ↦ (4 / 5 : ℂ) * id x) + fun x : ℂ ↦ (1 / 10 : ℂ) * x ^ 5) =
      jordanExample1Map := rfl
  rw [hfn] at h3
  rw [h3.deriv]
  norm_num
  ring

/-- On the closed disk `closedBall 0 (11 / 10)`, `deriv jordanExample1Map` never vanishes. -/
theorem deriv_jordanExample1Map_ne_zero {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (11 / 10 : ℝ)) :
    deriv jordanExample1Map z ≠ 0 := by
  rw [deriv_jordanExample1Map]
  have hz_norm : ‖z‖ ≤ 11 / 10 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hterm : ‖(1 / 2 : ℂ) * z ^ 4‖ < 4 / 5 := by
    calc ‖(1 / 2 : ℂ) * z ^ 4‖
        = (1 / 2 : ℝ) * ‖z‖ ^ 4 := by norm_num [norm_mul, norm_pow]
      _ ≤ (1 / 2 : ℝ) * (11 / 10 : ℝ) ^ 4 := by gcongr
      _ < 4 / 5 := by norm_num
  intro hzero
  have heq : -(4 / 5 : ℂ) = (1 / 2 : ℂ) * z ^ 4 := by
    linear_combination -hzero
  have hnorm : ‖-(4 / 5 : ℂ)‖ = ‖(1 / 2 : ℂ) * z ^ 4‖ := congrArg norm heq
  have hlhs : ‖-(4 / 5 : ℂ)‖ = (4 / 5 : ℝ) := by norm_num
  linarith

/-- `jordanExample1Map` is injective on `closedBall 0 (11 / 10)`. -/
theorem injOn_jordanExample1Map :
    Set.InjOn jordanExample1Map (Metric.closedBall (0 : ℂ) (11 / 10 : ℝ)) := by
  intro z hz w hw hzw
  by_contra hne
  have hz_norm : ‖z‖ ≤ 11 / 10 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hw_norm : ‖w‖ ≤ 11 / 10 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hdiff : jordanExample1Map z - jordanExample1Map w =
      (z - w) * ((4 / 5 : ℂ) + (1 / 10 : ℂ) *
        (z ^ 4 + z ^ 3 * w + z ^ 2 * w ^ 2 + z * w ^ 3 + w ^ 4)) := by
    simp only [jordanExample1Map_def]
    ring
  rw [hzw, sub_self] at hdiff
  rcases mul_eq_zero.mp hdiff.symm with hsub | hfac
  · exact hne (sub_eq_zero.mp hsub)
  · set S : ℂ := z ^ 4 + z ^ 3 * w + z ^ 2 * w ^ 2 + z * w ^ 3 + w ^ 4
    have hS : ‖S‖ ≤ 5 * (11 / 10 : ℝ) ^ 4 := by
      have h0 : ‖z ^ 4‖ ≤ (11 / 10 : ℝ) ^ 4 := by
        simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg z) hz_norm 4
      have h1 : ‖z ^ 3 * w‖ ≤ (11 / 10 : ℝ) ^ 4 := by
        calc ‖z ^ 3 * w‖ = ‖z‖ ^ 3 * ‖w‖ := by rw [norm_mul, norm_pow]
          _ ≤ (11 / 10 : ℝ) ^ 3 * (11 / 10 : ℝ) := by gcongr
          _ = (11 / 10 : ℝ) ^ 4 := by ring
      have h2 : ‖z ^ 2 * w ^ 2‖ ≤ (11 / 10 : ℝ) ^ 4 := by
        calc ‖z ^ 2 * w ^ 2‖ = ‖z‖ ^ 2 * ‖w‖ ^ 2 := by rw [norm_mul, norm_pow, norm_pow]
          _ ≤ (11 / 10 : ℝ) ^ 2 * (11 / 10 : ℝ) ^ 2 := by gcongr
          _ = (11 / 10 : ℝ) ^ 4 := by ring
      have h3 : ‖z * w ^ 3‖ ≤ (11 / 10 : ℝ) ^ 4 := by
        calc ‖z * w ^ 3‖ = ‖z‖ * ‖w‖ ^ 3 := by rw [norm_mul, norm_pow]
          _ ≤ (11 / 10 : ℝ) * (11 / 10 : ℝ) ^ 3 := by gcongr
          _ = (11 / 10 : ℝ) ^ 4 := by ring
      have h4 : ‖w ^ 4‖ ≤ (11 / 10 : ℝ) ^ 4 := by
        simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg w) hw_norm 4
      linarith [norm_add_le (z ^ 4 + z ^ 3 * w + z ^ 2 * w ^ 2 + z * w ^ 3) (w ^ 4),
        norm_add_le (z ^ 4 + z ^ 3 * w + z ^ 2 * w ^ 2) (z * w ^ 3),
        norm_add_le (z ^ 4 + z ^ 3 * w) (z ^ 2 * w ^ 2),
        norm_add_le (z ^ 4) (z ^ 3 * w), h0, h1, h2, h3, h4]
    have heq : -(4 / 5 : ℂ) = (1 / 10 : ℂ) * S := by linear_combination -hfac
    have hnorm : ‖-(4 / 5 : ℂ)‖ = ‖(1 / 10 : ℂ) * S‖ := congrArg norm heq
    have hlhs : ‖-(4 / 5 : ℂ)‖ = (4 / 5 : ℝ) := by norm_num
    have hrhs : ‖(1 / 10 : ℂ) * S‖ = (1 / 10 : ℝ) * ‖S‖ := by norm_num [norm_mul]
    linarith

/-- The image of the unit disk under `jordanExample1Map` is a Jordan domain. -/
theorem isJordanDomain_jordanExample1 :
    TauCeti.IsJordanDomain (jordanExample1Map '' Metric.ball (0 : ℂ) 1) := by
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) (11 / 10 : ℝ) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hball_sub : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) (11 / 10 : ℝ) :=
    Metric.ball_subset_closedBall.trans hsub
  have hinj_ball : Set.InjOn jordanExample1Map (Metric.ball (0 : ℂ) 1) :=
    injOn_jordanExample1Map.mono hball_sub
  have hopen : IsOpen (jordanExample1Map '' Metric.ball (0 : ℂ) 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      differentiable_jordanExample1Map.differentiableOn hinj_ball
  have hconn : IsConnected (jordanExample1Map '' Metric.ball (0 : ℂ) 1) :=
    ((convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr one_pos)).image _
      differentiable_jordanExample1Map.continuous.continuousOn
  have hbdd : Bornology.IsBounded (jordanExample1Map '' Metric.ball (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image
      differentiable_jordanExample1Map.continuous).isBounded.subset
      (Set.image_mono Metric.ball_subset_closedBall)
  have hfr : frontier (jordanExample1Map '' Metric.ball (0 : ℂ) 1) =
      jordanExample1Map '' Metric.sphere (0 : ℂ) 1 := by
    rw [← TauCeti.image_frontier_eq_frontier_image Metric.isOpen_ball Metric.isBounded_ball
      differentiable_jordanExample1Map.differentiableOn hinj_ball
      differentiable_jordanExample1Map.continuous.continuousOn (Set.eqOn_refl _ _),
      frontier_ball (0 : ℂ) one_ne_zero]
  have hJC : TauCeti.IsJordanCurve (frontier (jordanExample1Map '' Metric.ball (0 : ℂ) 1)) := by
    rw [hfr]
    exact (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos).image
      differentiable_jordanExample1Map.continuous.continuousOn
      (injOn_jordanExample1Map.mono (Metric.sphere_subset_closedBall.trans hsub))
  exact ⟨hopen, hconn, hbdd, hJC⟩

/-- In Example 1 (`R = 21 / 20`), the singular circle `jordanExample1Map '' sphere 0 (21 / 20)`
is disjoint from the closed Jordan domain `closure (jordanExample1Map '' ball 0 1)`. -/
theorem disjoint_jordanExample1_closure_singular :
    Disjoint (closure (jordanExample1Map '' Metric.ball (0 : ℂ) 1))
      (jordanExample1Map '' Metric.sphere (0 : ℂ) (21 / 20 : ℝ)) := by
  have hcl : closure (jordanExample1Map '' Metric.ball (0 : ℂ) 1) =
      jordanExample1Map '' Metric.closedBall (0 : ℂ) 1 := by
    rw [← closure_ball (0 : ℂ) one_ne_zero,
      TauCeti.image_closure_eq_closure_image Metric.isBounded_ball
        differentiable_jordanExample1Map.continuous.continuousOn (Set.eqOn_refl _ _)]
  rw [hcl, Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
  have hzd : z ∈ Metric.closedBall (0 : ℂ) (11 / 10 : ℝ) :=
    Metric.closedBall_subset_closedBall (by norm_num) hz
  have hwd : w ∈ Metric.closedBall (0 : ℂ) (11 / 10 : ℝ) :=
    Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)) hw
  have hzeqw : z = w := injOn_jordanExample1Map hzd hwd hzw.symm
  subst hzeqw
  have h1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have h2 : ‖z‖ = 21 / 20 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  linarith

/-- On the singular circle of radius `21 / 20` in Example 1, `conformalOutwardNormal` has unit
norm. -/
theorem norm_conformalOutwardNormal_jordanExample1 (φ : ℝ) :
    ‖conformalOutwardNormal jordanExample1Map (21 / 20) φ‖ = 1 := by
  refine norm_conformalOutwardNormal (deriv_jordanExample1Map_ne_zero ?_)
  have hnorm : ‖((21 / 20 : ℝ) : ℂ) * Complex.exp (Complex.I * φ)‖ = 21 / 20 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa [Metric.mem_closedBall, dist_zero_right, hnorm] using
    (by norm_num : (21 / 20 : ℝ) ≤ 11 / 10)

/-! ## Example 2: shifted Joukowski transformation -/

/-- The complex shift `w(z) = z - 1/5 + i/5` used in Example 2. -/
def jordanExample2Shift (z : ℂ) : ℂ :=
  z - 1 / 5 + Complex.I / 5

/-- Defining equation for `Papers.arxiv_2408_00212.jordanExample2Shift`. -/
theorem jordanExample2Shift_def (z : ℂ) :
    jordanExample2Shift z = z - 1 / 5 + Complex.I / 5 :=
  rfl

/-- Evaluating `jordanExample2Shift` at `1 / 5 - Complex.I / 5` gives `0`. -/
theorem jordanExample2Shift_center :
    jordanExample2Shift (1 / 5 - Complex.I / 5) = 0 := by
  simp [jordanExample2Shift]

/-- The shifted Joukowski conformal map `Ψ(z) = w + (2w)⁻¹` with `w = jordanExample2Shift z`
from Example 2. -/
def jordanExample2Map (z : ℂ) : ℂ :=
  jordanExample2Shift z + (2 * jordanExample2Shift z)⁻¹

/-- Defining equation for `Papers.arxiv_2408_00212.jordanExample2Map`. -/
theorem jordanExample2Map_def (z : ℂ) :
    jordanExample2Map z = jordanExample2Shift z + (2 * jordanExample2Shift z)⁻¹ :=
  rfl

private theorem norm_jordanExample2_offset :
    ‖(1 / 5 : ℂ) - Complex.I / 5‖ = Real.sqrt 2 / 5 := by
  have heq : (1 / 5 : ℂ) - Complex.I / 5 =
      ((1 / 5 : ℝ) : ℂ) + ((-1 / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_add_mul_I]
  have hnum : (1 / 5 : ℝ) ^ 2 + (-1 / 5 : ℝ) ^ 2 = 2 / 25 := by norm_num
  rw [hnum, Real.sqrt_div (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private theorem norm_sub_offset_le_jordanExample2Shift (z : ℂ) :
    ‖z‖ - Real.sqrt 2 / 5 ≤ ‖jordanExample2Shift z‖ := by
  have htri : ‖z‖ ≤ ‖jordanExample2Shift z‖ + ‖(1 / 5 : ℂ) - Complex.I / 5‖ := by
    calc ‖z‖ = ‖jordanExample2Shift z + ((1 / 5 : ℂ) - Complex.I / 5)‖ := by
          simp only [jordanExample2Shift_def]
          ring_nf
      _ ≤ ‖jordanExample2Shift z‖ + ‖(1 / 5 : ℂ) - Complex.I / 5‖ := norm_add_le _ _
  linarith [norm_jordanExample2_offset]

/-- For every `z` with `1 ≤ ‖z‖`, the shifted variable satisfies
`1 / Real.sqrt 2 < ‖jordanExample2Shift z‖`. -/
theorem norm_jordanExample2Shift_gt {z : ℂ} (hz : 1 ≤ ‖z‖) :
    1 / Real.sqrt 2 < ‖jordanExample2Shift z‖ := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsum_pos : 0 < Real.sqrt 2 / 5 + 1 / Real.sqrt 2 := by positivity
  have hsq : (Real.sqrt 2 / 5 + 1 / Real.sqrt 2) ^ 2 = 49 / 50 := by
    calc (Real.sqrt 2 / 5 + 1 / Real.sqrt 2) ^ 2
        = Real.sqrt 2 ^ 2 / 25 + 2 / 5 + 1 / Real.sqrt 2 ^ 2 := by
          field_simp
          ring
      _ = 2 / 25 + 2 / 5 + 1 / 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 49 / 50 := by norm_num
  have hlt_one : Real.sqrt 2 / 5 + 1 / Real.sqrt 2 < 1 := by
    nlinarith [sq_nonneg (1 - (Real.sqrt 2 / 5 + 1 / Real.sqrt 2)), hsq]
  linarith [norm_sub_offset_le_jordanExample2Shift z]

private theorem jordanExample2Shift_ne_zero {z : ℂ}
    (hz : 1 / Real.sqrt 2 < ‖jordanExample2Shift z‖) :
    jordanExample2Shift z ≠ 0 := by
  have hpos : 0 < 1 / Real.sqrt 2 := by positivity
  exact norm_pos_iff.mp (hpos.trans hz)

/-- `jordanExample2Map` is complex differentiable on the exterior domain
`{z : ℂ | 1 / Real.sqrt 2 < ‖jordanExample2Shift z‖}`. -/
theorem differentiableOn_jordanExample2Map :
    DifferentiableOn ℂ jordanExample2Map {z : ℂ | 1 / Real.sqrt 2 < ‖jordanExample2Shift z‖} := by
  intro z hz
  have hw0 : jordanExample2Shift z ≠ 0 := jordanExample2Shift_ne_zero hz
  have hshift : DifferentiableAt ℂ jordanExample2Shift z := by
    unfold jordanExample2Shift
    fun_prop
  have hinv : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * jordanExample2Shift w)⁻¹) z :=
    (hshift.const_mul 2).inv (mul_ne_zero two_ne_zero hw0)
  exact (hshift.add hinv).differentiableWithinAt

/-- Complex derivative of `jordanExample2Map` on its exterior domain of holomorphy. -/
theorem deriv_jordanExample2Map {z : ℂ} (hz : 1 / Real.sqrt 2 < ‖jordanExample2Shift z‖) :
    deriv jordanExample2Map z = 1 - (2 * jordanExample2Shift z ^ 2)⁻¹ := by
  have hw0 : jordanExample2Shift z ≠ 0 := jordanExample2Shift_ne_zero hz
  have hshift : HasDerivAt jordanExample2Shift 1 z :=
    ((hasDerivAt_id z).sub_const (1 / 5 : ℂ)).add_const (Complex.I / 5)
  have h2shift : HasDerivAt (fun w : ℂ ↦ 2 * jordanExample2Shift w) 2 z := by
    simpa using hshift.const_mul 2
  have hinv : HasDerivAt (fun w : ℂ ↦ (2 * jordanExample2Shift w)⁻¹)
      (-2 / (2 * jordanExample2Shift z) ^ 2) z :=
    h2shift.inv (mul_ne_zero two_ne_zero hw0)
  have hsum : HasDerivAt jordanExample2Map (1 + -2 / (2 * jordanExample2Shift z) ^ 2) z :=
    hshift.add hinv
  rw [hsum.deriv]
  field_simp
  ring

/-- On `{z : ℂ | 1 / Real.sqrt 2 < ‖jordanExample2Shift z‖}`, `deriv jordanExample2Map` never
vanishes. -/
theorem deriv_jordanExample2Map_ne_zero {z : ℂ}
    (hz : 1 / Real.sqrt 2 < ‖jordanExample2Shift z‖) :
    deriv jordanExample2Map z ≠ 0 := by
  rw [deriv_jordanExample2Map hz]
  have hw0 : jordanExample2Shift z ≠ 0 := jordanExample2Shift_ne_zero hz
  intro hzero
  have heq : 2 * jordanExample2Shift z ^ 2 = 1 := by
    have h1 : (2 * jordanExample2Shift z ^ 2)⁻¹ = (1 : ℂ) := by linear_combination -hzero
    have h2 : (2 * jordanExample2Shift z ^ 2) * (2 * jordanExample2Shift z ^ 2)⁻¹ =
        2 * jordanExample2Shift z ^ 2 := by rw [h1, mul_one]
    rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hw0))] at h2
    exact h2.symm
  have hnorm : 2 * ‖jordanExample2Shift z‖ ^ 2 = 1 := by
    have hn := congrArg norm heq
    simpa [norm_mul, norm_pow] using hn
  have hsq : (1 / Real.sqrt 2) ^ 2 < ‖jordanExample2Shift z‖ ^ 2 := by
    gcongr
  have hhalf : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- `jordanExample2Map` is injective on `{z : ℂ | 1 / Real.sqrt 2 < ‖jordanExample2Shift z‖}`. -/
theorem injOn_jordanExample2Map :
    Set.InjOn jordanExample2Map {z : ℂ | 1 / Real.sqrt 2 < ‖jordanExample2Shift z‖} := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hw₁ : jordanExample2Shift z₁ ≠ 0 := jordanExample2Shift_ne_zero hz₁
  have hw₂ : jordanExample2Shift z₂ ≠ 0 := jordanExample2Shift_ne_zero hz₂
  have hmul : (jordanExample2Shift z₁ - jordanExample2Shift z₂) *
      (2 * jordanExample2Shift z₁ * jordanExample2Shift z₂ - 1) = 0 := by
    have h0 : jordanExample2Shift z₁ + (2 * jordanExample2Shift z₁)⁻¹ =
        jordanExample2Shift z₂ + (2 * jordanExample2Shift z₂)⁻¹ := heq
    calc (jordanExample2Shift z₁ - jordanExample2Shift z₂) *
          (2 * jordanExample2Shift z₁ * jordanExample2Shift z₂ - 1)
        = (2 * jordanExample2Shift z₁ * jordanExample2Shift z₂) *
            ((jordanExample2Shift z₁ + (2 * jordanExample2Shift z₁)⁻¹) -
              (jordanExample2Shift z₂ + (2 * jordanExample2Shift z₂)⁻¹)) := by
            field_simp
            ring
      _ = 0 := by rw [h0, sub_self, mul_zero]
  rcases mul_eq_zero.mp hmul with hsub | hprod
  · have hshift : jordanExample2Shift z₁ = jordanExample2Shift z₂ := sub_eq_zero.mp hsub
    simpa only [jordanExample2Shift_def, add_left_inj, sub_left_inj] using hshift
  · exfalso
    have h2w : 2 * jordanExample2Shift z₁ * jordanExample2Shift z₂ = 1 := sub_eq_zero.mp hprod
    have hnorm : 2 * ‖jordanExample2Shift z₁‖ * ‖jordanExample2Shift z₂‖ = 1 := by
      have hn := congrArg norm h2w
      simpa [norm_mul, mul_assoc] using hn
    have hsqrt_pos : 0 < 1 / Real.sqrt 2 := by positivity
    have hprod_lt : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) <
        ‖jordanExample2Shift z₁‖ * ‖jordanExample2Shift z₂‖ :=
      mul_lt_mul hz₁ hz₂.le hsqrt_pos (norm_nonneg _)
    have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith

private theorem sphere_subset_jordanExample2Domain {r : ℝ} (hr : 1 ≤ r) :
    Metric.sphere (0 : ℂ) r ⊆ {z : ℂ | 1 / Real.sqrt 2 < ‖jordanExample2Shift z‖} := by
  intro z hz
  have hnorm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  exact norm_jordanExample2Shift_gt (hnorm ▸ hr)

/-- The image of the unit circle under `jordanExample2Map` is a Jordan curve. -/
theorem isJordanCurve_jordanExample2 :
    TauCeti.IsJordanCurve (jordanExample2Map '' Metric.sphere (0 : ℂ) 1) :=
  (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos).image
    (differentiableOn_jordanExample2Map.continuousOn.mono
      (sphere_subset_jordanExample2Domain le_rfl))
    (injOn_jordanExample2Map.mono (sphere_subset_jordanExample2Domain le_rfl))

/-- The interior `filledHull C \ C` bounded by `C = jordanExample2Map '' sphere 0 1` is a
Jordan domain. -/
theorem isJordanDomain_jordanExample2 :
    TauCeti.IsJordanDomain
      (TauCeti.filledHull (jordanExample2Map '' Metric.sphere (0 : ℂ) 1) \
        (jordanExample2Map '' Metric.sphere (0 : ℂ) 1)) :=
  isJordanCurve_jordanExample2.isJordanDomain_filledHull_sdiff

/-- The singular circle `jordanExample2Map '' sphere 0 (11 / 10)` of Example 2 lies strictly
outside the closed Jordan region `filledHull (jordanExample2Map '' sphere 0 1)`. -/
theorem disjoint_jordanExample2_filledHull_singular :
    Disjoint (TauCeti.filledHull (jordanExample2Map '' Metric.sphere (0 : ℂ) 1))
      (jordanExample2Map '' Metric.sphere (0 : ℂ) (11 / 10 : ℝ)) := by
  set C := jordanExample2Map '' Metric.sphere (0 : ℂ) 1
  set S := (Metric.closedBall (0 : ℂ) 1)ᶜ
  have hS_dom : S ⊆ {z : ℂ | 1 / Real.sqrt 2 < ‖jordanExample2Shift z‖} := by
    intro z hz
    have hz1 : 1 < ‖z‖ := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hz
    exact norm_jordanExample2Shift_gt hz1.le
  have hS_pre : IsPreconnected S := by
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      exact Cardinal.one_lt_two
    exact (TauCeti.isPathConnected_compl_closedBall hrank 0 1).isConnected.isPreconnected
  have hfS_pre : IsPreconnected (jordanExample2Map '' S) :=
    hS_pre.image _ (differentiableOn_jordanExample2Map.continuousOn.mono hS_dom)
  have hfS_disj : Disjoint (jordanExample2Map '' S) C := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hzS, rfl⟩ ⟨w, hwC, hzw⟩
    have hzw' : z = w :=
      injOn_jordanExample2Map (hS_dom hzS) (sphere_subset_jordanExample2Domain le_rfl hwC) hzw.symm
    subst hzw'
    have hz1 : 1 < ‖z‖ := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hzS
    have hz2 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hwC
    linarith
  have hS_unbdd : ¬ Bornology.IsBounded (jordanExample2Map '' S) := by
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    set z : ℂ := ((max R 0 + 3 : ℝ) : ℂ)
    have hz_norm : ‖z‖ = max R 0 + 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hzS : z ∈ S := by
      simp only [S, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      linarith [le_max_right R 0]
    have hmem : ‖jordanExample2Map z‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨z, hzS, rfl⟩
    have hsqrt_le : Real.sqrt 2 / 5 ≤ 1 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hshift_ge : ‖z‖ - 1 ≤ ‖jordanExample2Shift z‖ := by
      linarith [norm_sub_offset_le_jordanExample2Shift z]
    have hw_ge : 1 ≤ ‖jordanExample2Shift z‖ := by linarith [le_max_right R 0]
    have hinv_le : ‖(2 * jordanExample2Shift z)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hmap_ge : ‖jordanExample2Shift z‖ - 1 ≤ ‖jordanExample2Map z‖ := by
      have htri : ‖jordanExample2Shift z‖ ≤
          ‖jordanExample2Map z‖ + ‖(2 * jordanExample2Shift z)⁻¹‖ := by
        calc ‖jordanExample2Shift z‖
            = ‖jordanExample2Map z - (2 * jordanExample2Shift z)⁻¹‖ := by
              simp only [jordanExample2Map_def, add_sub_cancel_right]
          _ ≤ ‖jordanExample2Map z‖ + ‖(2 * jordanExample2Shift z)⁻¹‖ := norm_sub_le _ _
      linarith
    linarith [le_max_left R 0]
  have hdisj_S : Disjoint (TauCeti.filledHull C) (jordanExample2Map '' S) := by
    rw [Set.disjoint_left]
    intro y hyH hyS
    have hsub : jordanExample2Map '' S ⊆ TauCeti.filledHull C :=
      hfS_pre.subset_filledHull hfS_disj ⟨y, hyS, hyH⟩
    have hCbdd : Bornology.IsBounded (TauCeti.filledHull C) :=
      TauCeti.isBounded_filledHull.mpr isJordanCurve_jordanExample2.isCompact.isBounded
    exact hS_unbdd (hCbdd.subset hsub)
  have hsphere_sub : Metric.sphere (0 : ℂ) (11 / 10 : ℝ) ⊆ S := by
    intro z hz
    have hnorm : ‖z‖ = 11 / 10 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    simp only [S, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    linarith
  exact hdisj_S.mono_right (Set.image_mono hsphere_sub)

/-- In Example 2 (`R = 11 / 10`), the collocation circle `jordanExample2Map '' sphere 0 1`
and the singular circle `jordanExample2Map '' sphere 0 (11 / 10)` are disjoint. -/
theorem disjoint_jordanExample2_colloc_singular :
    Disjoint (jordanExample2Map '' Metric.sphere (0 : ℂ) 1)
      (jordanExample2Map '' Metric.sphere (0 : ℂ) (11 / 10 : ℝ)) :=
  disjoint_jordanExample2_filledHull_singular.mono_left TauCeti.subset_filledHull

/-- On the singular circle of radius `11 / 10` in Example 2, `conformalOutwardNormal` has unit
norm. -/
theorem norm_conformalOutwardNormal_jordanExample2 (φ : ℝ) :
    ‖conformalOutwardNormal jordanExample2Map (11 / 10) φ‖ = 1 := by
  refine norm_conformalOutwardNormal (deriv_jordanExample2Map_ne_zero ?_)
  refine norm_jordanExample2Shift_gt ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
    mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
  norm_num

end Papers.arxiv_2408_00212

end
